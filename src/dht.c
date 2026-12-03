/* dht.c - минимальный клиент BitTorrent DHT (BEP 5) только для поиска пиров.
 *
 * Зачем: у magnet-ссылок из индексатора часто нет ни одного tracker=, без DHT
 * метаданные взять не у кого. Нужен только путь "найти пиров по info hash":
 * bootstrap → find_node → get_peers, один поток, UDP, без обслуживания таблицы.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#include <errno.h>
#include <time.h>
#include <sys/socket.h>
#include <sys/poll.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <netdb.h>
#include <fcntl.h>

#include "dht.h"

#define MAXNODES 256
#define MAXQUERY 24

typedef struct {
    unsigned char id[20];
    struct sockaddr_in addr;
    int queried, replied;
    long long sent_ms;
    unsigned char token[32];
    int token_len;
} dnode_t;

static dnode_t nodes[MAXNODES];
static int nnodes;

static long long nowms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000LL + ts.tv_nsec / 1000000;
}

static void put_bstr(char **o, const unsigned char *s, int n) {
    *o += sprintf(*o, "%d:", n);
    memcpy(*o, s, (size_t)n);
    *o += n;
}

static void put_int(char **o, long long v) { *o += sprintf(*o, "i%llde", v); }

static void node_add(const unsigned char *id, const struct sockaddr_in *a) {
    for (int i = 0; i < nnodes; i++)
        if (nodes[i].addr.sin_addr.s_addr == a->sin_addr.s_addr && nodes[i].addr.sin_port == a->sin_port) return;
    /* выкидываем давно ответившие, если места нет */
    if (nnodes >= MAXNODES) {
        int worst = 0;
        for (int i = 1; i < MAXNODES; i++) if (nodes[i].replied < nodes[worst].replied) worst = i;
        memmove(&nodes[worst], &nodes[MAXNODES - 1], sizeof nodes[0]);
        nnodes--;
    }
    dnode_t *d = &nodes[nnodes++];
    memset(d, 0, sizeof *d);
    if (id) memcpy(d->id, id, 20);
    d->addr = *a;
}

/* компактный список узлов: 26 байт на узел */
static void parse_nodes(const unsigned char *p, int n, const struct sockaddr_in *from) {
    if (getenv("XTORR_DHT_DEBUG")) {
        fprintf(stderr, "parse_nodes: n=%d, первые 32 байта:", n);
        for (int k = 0; k < 32 && k < n; k++) fprintf(stderr, "%02x", p[k]);
        fprintf(stderr, "\n");
    }
    for (int i = 0; i + 26 <= n; i += 26) {
        struct sockaddr_in a;
        memset(&a, 0, sizeof a);
        a.sin_family = AF_INET;
        memcpy(&a.sin_addr.s_addr, p + i + 20, 4);
        memcpy(&a.sin_port, p + i + 24, 2);
        if (a.sin_addr.s_addr == 0 || a.sin_port == 0) continue;
        if (from && a.sin_addr.s_addr == from->sin_addr.s_addr && a.sin_port == from->sin_port) continue;
        node_add(p + i, &a);
        if (getenv("XTORR_DHT_DEBUG") && i < 52) {
            fprintf(stderr, "  node[%d] %s:%d  hex:", i / 26, inet_ntoa(a.sin_addr), ntohs(a.sin_port));
            for (int k = 0; k < 26 && i + k < n; k++) fprintf(stderr, "%02x", p[i + k]);
            fprintf(stderr, "\n");
        }
    }
}

/* --- разбор bencode-ответа без полноценного дерева --- */

static const unsigned char *bc_skip_val(const unsigned char *p, const unsigned char *e) {
    if (p >= e) return NULL;
    if (*p == 'i') {
        const unsigned char *q = memchr(p, 'e', (size_t)(e - p));
        return q ? q + 1 : NULL;
    }
    if (*p == 'l' || *p == 'd') {
        int depth = 0;
        while (p < e) {
            unsigned char c = *p;
            if (c == 'l' || c == 'd') { depth++; p++; continue; }
            if (c == 'e') { depth--; p++; if (!depth) return p; continue; }
            if (c == 'i') {
                const unsigned char *q = memchr(p, 'e', (size_t)(e - p));
                if (!q) return NULL;
                p = q + 1;
                continue;
            }
            if (c >= '0' && c <= '9') {
                long n = strtol((const char *)p, NULL, 10);
                const unsigned char *colon = memchr(p, ':', (size_t)(e - p));
                if (!colon || (long)(e - colon - 1) < n) return NULL;
                p = colon + 1 + n;
                continue;
            }
            return NULL;
        }
        return NULL;
    }
    if (*p >= '0' && *p <= '9') {
        long n = strtol((const char *)p, NULL, 10);
        const unsigned char *colon = memchr(p, ':', (size_t)(e - p));
        if (!colon || (long)(e - colon - 1) < n) return NULL;
        return colon + 1 + n;
    }
    return NULL;
}

static int as_str(const unsigned char *v, long vl, const unsigned char **s, long *n) {
    if (vl <= 0 || *v < '0' || *v > '9') return -1;
    long len = strtol((const char *)v, NULL, 10);
    const unsigned char *c = memchr(v, ':', (size_t)vl);
    if (!c || len < 0 || (long)(vl - (c + 1 - v)) < len) return -1;
    *s = c + 1;
    *n = len;
    return 0;
}

/* найти ключ в словаре: p указывает на 'd' */
static int dict_find(const unsigned char *p, const unsigned char *e, const char *key,
                     const unsigned char **val, long *vlen) {
    if (p >= e || *p != 'd') return -1;
    p++;
    size_t kl = strlen(key);
    while (p < e && *p != 'e') {
        const unsigned char *ks = NULL;
        long kn = 0;
        const unsigned char *colon = memchr(p, ':', (size_t)(e - p));
        if (!colon) return -1;
        kn = strtol((const char *)p, NULL, 10);
        ks = colon + 1;
        if (ks + kn > e) return -1;
        const unsigned char *v = ks + kn;
        const unsigned char *vend = bc_skip_val(v, e);
        if (!vend) return -1;
        if ((size_t)kn == kl && !memcmp(ks, key, kl)) {
            if (val) *val = v;
            if (vlen) *vlen = (long)(vend - v);
            return 0;
        }
        p = vend;
    }
    return -1;
}

static int send_query(int fd, const struct sockaddr_in *to, const char *t, const char *q,
                      const unsigned char *ih, const unsigned char *nid) {
    char buf[512], *o = buf;
    *o++ = 'd';
    put_bstr(&o, (const unsigned char *)"t", 1);
    put_bstr(&o, (const unsigned char *)t, (int)strlen(t));
    put_bstr(&o, (const unsigned char *)"y", 1);
    put_bstr(&o, (const unsigned char *)"q", 1);
    put_bstr(&o, (const unsigned char *)q, (int)strlen(q));
    put_bstr(&o, (const unsigned char *)"a", 1);
    *o++ = 'd';
    put_bstr(&o, (const unsigned char *)"id", 2);
    put_bstr(&o, nid, 20);
    if (!strcmp(q, "get_peers")) {
        put_bstr(&o, (const unsigned char *)"info_hash", 9);
        put_bstr(&o, ih, 20);
    } else {
        put_bstr(&o, (const unsigned char *)"target", 6);
        put_bstr(&o, ih ? ih : nid, 20);
    }
    *o++ = 'e';
    *o++ = 'e';
    ssize_t n = sendto(fd, buf, (size_t)(o - buf), 0, (const struct sockaddr *)to, sizeof *to);
    return n > 0 ? 0 : -1;
}

static int resolve_node(const char *host, int port, struct sockaddr_in *out) {
    struct addrinfo hints, *res = NULL;
    char ps[8];
    snprintf(ps, sizeof ps, "%d", port);
    memset(&hints, 0, sizeof hints);
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_DGRAM;
    if (getaddrinfo(host, ps, &hints, &res) || !res) return -1;
    memcpy(out, res->ai_addr, sizeof *out);
    freeaddrinfo(res);
    return 0;
}

int dht_get_peers(const unsigned char *ih, dht_peer_cb cb, void *ud, int timeout_ms, int verbose) {
    static const struct { const char *host; int port; } boot[] = {
        { "router.bittorrent.com", 6881 },
        { "dht.transmissionbt.com", 6881 },
        { "router.utorrent.com", 6881 },
        { "dht.libtorrent.org", 25401 },
    };
    int fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd < 0) return 0;
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) | O_NONBLOCK);

    unsigned char nid[20];
    srand((unsigned)(nowms() ^ (getpid() << 8)));
    for (int i = 0; i < 20; i++) nid[i] = (unsigned char)(rand() & 0xff);
    nnodes = 0;

    int booted = 0;
    for (size_t i = 0; i < sizeof boot / sizeof boot[0]; i++) {
        struct sockaddr_in a;
        if (resolve_node(boot[i].host, boot[i].port, &a)) continue;
        unsigned char qid[2] = { (unsigned char)('a' + i), 'a' };
        if (send_query(fd, &a, (const char *)qid, "find_node", NULL, nid) == 0) booted++;
    }
    if (!booted) { close(fd); return 0; }
    if (verbose) fprintf(stderr, "dht: bootstrap через %d узлов\n", booted);

    int found = 0, queries = 0;
    long long deadline = nowms() + timeout_ms;
    char tbuf[4];
    int tref = 0;
    int in_flight[64];
    memset(in_flight, 0, sizeof in_flight);

    while (nowms() < deadline && found < 40) {
        /* отправляем get_peers непрошеным узлам */
        for (int i = 0; i < nnodes && queries < MAXQUERY; i++) {
            if (nodes[i].queried) continue;
            nodes[i].queried = 1;
            snprintf(tbuf, sizeof tbuf, "%ca", 'a' + (tref++ % 20));
            if (send_query(fd, &nodes[i].addr, tbuf, "get_peers", ih, nid) == 0) {
                nodes[i].sent_ms = nowms();
                queries++;
            }
        }
        /* читаем ответы */
        struct pollfd pf = { fd, POLLIN, 0 };
        int pr = poll(&pf, 1, 200);
        if (pr <= 0) {
            if (queries >= MAXQUERY && nnodes < MAXNODES) break;
            continue;
        }
        unsigned char buf[2048];
        struct sockaddr_in from;
        socklen_t fl = sizeof from;
        ssize_t n = recvfrom(fd, buf, sizeof buf, 0, (struct sockaddr *)&from, &fl);
        if (n <= 0) continue;

        const unsigned char *e = buf + n, *v;
        long vl;
        if (verbose && !found && n > 8) {
            fprintf(stderr, "dht: ответ %d байт от %s: %.*s\n", (int)n, inet_ntoa(from.sin_addr), 60, buf);
        }
        const unsigned char *ys;
        long yn;
        if (dict_find(buf, e, "y", &v, &vl) || as_str(v, vl, &ys, &yn) || yn != 1 || *ys != 'r') continue;
        const unsigned char *r;
        long rl;
        if (dict_find(buf, e, "r", &r, &rl)) continue;
        const unsigned char *re = r + rl;

        if (dict_find(r, re, "values", &v, &vl) == 0) {
            /* список строк по 6 байт */
            const unsigned char *p = v;
            if (*p == 'l') {
                p++;
                while (p < re && *p != 'e') {
                    long bn = strtol((const char *)p, NULL, 10);
                    const unsigned char *colon = memchr(p, ':', (size_t)(re - p));
                    if (!colon) break;
                    const unsigned char *bs = colon + 1;
                    if (bn >= 6) {
                        char ip[32];
                        int port = (bs[4] << 8) | bs[5];
                        snprintf(ip, sizeof ip, "%u.%u.%u.%u", bs[0], bs[1], bs[2], bs[3]);
                        if (ip[0] != '0' && cb) { cb(ud, ip, port); found++; }
                    }
                    p = bs + bn;
                }
            }
        }
        const unsigned char *ns;
        long nn;
        if (dict_find(r, re, "nodes", &v, &vl) == 0 && as_str(v, vl, &ns, &nn) == 0 && nn > 0) {
            parse_nodes(ns, (int)nn, &from);
        }
        if (dict_find(r, re, "token", &v, &vl) == 0) {
            /* токен нужен только для announce_peer — нам он не нужен */
        }
    }
    close(fd);
    if (verbose) fprintf(stderr, "dht: узлов %d, запросов %d, пиров %d\n", nnodes, queries, found);
    return found;
}
