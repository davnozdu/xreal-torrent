/*
 * xtorr - сверхлёгкий BitTorrent-клиент для XREAL One Pro (aarch64, Linux 4.9, musl/glibc).
 *
 * Задача: отдать плееру очков фильм из торрента по HTTP, не занимая память.
 * Что есть: bencode, SHA1, HTTP- и UDP-трекеры, peer wire protocol,
 *           окно на диске (sparse + punch hole) и HTTP-сервер с Range.
 * Чего нет (сознательно): DHT, PEX, magnet, шифрование, TLS, отдача, веб-интерфейс.
 *
 *   xtorr --torrent film.torrent [--file N | --file-name подстрока]
 *         [--port 8090] [--workdir /usrdata/xtorr] [--window 48]
 *         [--peers 16] [--max-mb N] [--verbose]
 *
 * Плеер:  http://127.0.0.1:8090/stream
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <stdint.h>
#include <unistd.h>
#include <errno.h>
#include <ctype.h>
#include <fcntl.h>
#include <time.h>
#include <signal.h>
#include <dirent.h>
#include <sys/wait.h>
#include <utime.h>
#include <pthread.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <sys/time.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#include <sys/socket.h>
#include <sys/poll.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>
#include <netdb.h>

#include "tls.h"
#include "dht.h"
#include "mse.h"

#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

#if defined(__linux__)
#include <linux/falloc.h>
#endif
#ifndef FALLOC_FL_KEEP_SIZE
#define FALLOC_FL_KEEP_SIZE 0x01
#endif
#ifndef FALLOC_FL_PUNCH_HOLE
#define FALLOC_FL_PUNCH_HOLE 0x02
#endif

#define MAXPEERS      150
#define MAXCAND       1024
#define MAXTRK        16
#define BLK           16384
#define MAXREQ        96
#define PIECESLOTS    10
#define MAXPIECES     (1 << 21)

/* ------------------------------------------------------------------ utils */

static int g_verbose = 0;
static long long now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000LL + ts.tv_nsec / 1000000;
}

static void logf_(const char *fmt, ...) {
    char t[32];
    time_t now = time(NULL);
    struct tm tm;
    localtime_r(&now, &tm);
    strftime(t, sizeof t, "%H:%M:%S", &tm);
    fprintf(stderr, "%s ", t);
    va_list ap;
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    fflush(stderr);
}

/* ------------------------------------------------------------------- SHA1 */

typedef struct { uint32_t h[5]; uint64_t len; unsigned char buf[64]; size_t n; } sha1_t;

static uint32_t rol(uint32_t v, int n) { return (v << n) | (v >> (32 - n)); }

static void sha1_block(sha1_t *s, const unsigned char *p) {
    uint32_t w[80], a, b, c, d, e, t;
    for (int i = 0; i < 16; i++)
        w[i] = (uint32_t)p[i * 4] << 24 | (uint32_t)p[i * 4 + 1] << 16 |
               (uint32_t)p[i * 4 + 2] << 8 | p[i * 4 + 3];
    for (int i = 16; i < 80; i++) w[i] = rol(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16], 1);
    a = s->h[0]; b = s->h[1]; c = s->h[2]; d = s->h[3]; e = s->h[4];
    for (int i = 0; i < 80; i++) {
        uint32_t f, k;
        if (i < 20) { f = (b & c) | (~b & d); k = 0x5A827999; }
        else if (i < 40) { f = b ^ c ^ d; k = 0x6ED9EBA1; }
        else if (i < 60) { f = (b & c) | (b & d) | (c & d); k = 0x8F1BBCDC; }
        else { f = b ^ c ^ d; k = 0xCA62C1D6; }
        t = rol(a, 5) + f + e + k + w[i];
        e = d; d = c; c = rol(b, 30); b = a; a = t;
    }
    s->h[0] += a; s->h[1] += b; s->h[2] += c; s->h[3] += d; s->h[4] += e;
}

static void sha1_init(sha1_t *s) {
    s->h[0] = 0x67452301; s->h[1] = 0xEFCDAB89; s->h[2] = 0x98BADCFE;
    s->h[3] = 0x10325476; s->h[4] = 0xC3D2E1F0;
    s->len = 0; s->n = 0;
}

static void sha1_update(sha1_t *s, const void *data, size_t len) {
    const unsigned char *p = data;
    s->len += len;
    if (s->n) {
        size_t k = 64 - s->n;
        if (k > len) k = len;
        memcpy(s->buf + s->n, p, k);
        s->n += k; p += k; len -= k;
        if (s->n == 64) { sha1_block(s, s->buf); s->n = 0; }
    }
    while (len >= 64) { sha1_block(s, p); p += 64; len -= 64; }
    if (len) { memcpy(s->buf, p, len); s->n = len; }
}

static void sha1_final(sha1_t *s, unsigned char out[20]) {
    uint64_t bits = s->len * 8;
    unsigned char pad = 0x80;
    sha1_update(s, &pad, 1);
    unsigned char z = 0;
    while (s->n != 56) sha1_update(s, &z, 1);
    unsigned char lb[8];
    for (int i = 0; i < 8; i++) lb[i] = (unsigned char)(bits >> (56 - i * 8));
    sha1_update(s, lb, 8);
    for (int i = 0; i < 5; i++) {
        out[i * 4] = (unsigned char)(s->h[i] >> 24);
        out[i * 4 + 1] = (unsigned char)(s->h[i] >> 16);
        out[i * 4 + 2] = (unsigned char)(s->h[i] >> 8);
        out[i * 4 + 3] = (unsigned char)s->h[i];
    }
}

/* ---------------------------------------------------------------- bencode */

typedef struct { const unsigned char *p, *e; } bc_t;

static int bc_skip(bc_t *c) {
    if (c->p >= c->e) return -1;
    unsigned char ch = *c->p;
    if (ch == 'i') {
        const unsigned char *q = memchr(c->p, 'e', (size_t)(c->e - c->p));
        if (!q) return -1;
        c->p = q + 1;
        return 0;
    }
    if (ch == 'l' || ch == 'd') {
        int dict = (ch == 'd');
        c->p++;
        while (c->p < c->e && *c->p != 'e') {
            if (bc_skip(c)) return -1;
            if (dict && bc_skip(c)) return -1;
        }
        if (c->p >= c->e) return -1;
        c->p++;
        return 0;
    }
    if (ch < '0' || ch > '9') return -1;
    long n = 0;
    const unsigned char *q = c->p;
    while (q < c->e && *q >= '0' && *q <= '9') { n = n * 10 + (*q - '0'); q++; }
    if (q >= c->e || *q != ':' || n < 0 || (size_t)n > (size_t)(c->e - q - 1)) return -1;
    c->p = q + 1 + n;
    return 0;
}

/* out -> начало значения по ключу */
static int bc_get(bc_t *d, const char *key, bc_t *out) {
    if (d->p >= d->e || *d->p != 'd') return -1;
    bc_t c = *d;
    c.p++;
    size_t kl = strlen(key);
    while (c.p < c.e && *c.p != 'e') {
        bc_t k = c;
        if (bc_skip(&k)) return -1;
        const unsigned char *colon = memchr(c.p, ':', (size_t)(k.p - c.p));
        int match = 0;
        if (colon) {
            const unsigned char *kv = colon + 1;
            match = ((size_t)(k.p - kv) == kl && memcmp(kv, key, kl) == 0);
        }
        if (match) { *out = k; return 0; }
        bc_t v = k;
        if (bc_skip(&v)) return -1;
        c = v;
    }
    return -1;
}

static int bc_str(bc_t *c, const unsigned char **s, long *len) {
    if (c->p >= c->e) return -1;
    long n = 0;
    const unsigned char *q = c->p;
    while (q < c->e && *q >= '0' && *q <= '9') { n = n * 10 + (*q - '0'); q++; }
    if (q >= c->e || *q != ':') return -1;
    q++;
    if ((size_t)n > (size_t)(c->e - q)) return -1;
    *s = q;
    *len = n;
    c->p = q + n;
    return 0;
}

static long long bc_int(bc_t *c) {
    if (c->p >= c->e || *c->p != 'i') return -1;
    long long v = strtoll((const char *)c->p + 1, NULL, 10);
    bc_skip(c);
    return v;
}

/* ----------------------------------------------------------------- torrent */

typedef struct { char url[512]; int udp; } tracker_t;

typedef struct {
    char name[256];
    long long plen;
    long long tlen;
    int npieces;
    unsigned char ih[20];
    unsigned char *pieces;
    tracker_t trk[MAXTRK];
    int ntrk;
    int nfiles;
    struct tf { char path[400]; long long len, off; } *files;
    char peer_id[21];
} torrent_t;

static void add_trk_url(torrent_t *t, const char *url) {
    int udp = !strncmp(url, "udp://", 6);
    int http = !strncmp(url, "http://", 7);
    if (!udp && !http) return;
    /* .local tracker hosts are private to the uploader's LAN and cannot help
       a headset on mobile/Wi-Fi. */
    if (strstr(url, ".local/") || strstr(url, ".local?")) return;
    for (int i = 0; i < t->ntrk; i++)
        if (!strcmp(t->trk[i].url, url)) return;
    if (t->ntrk >= MAXTRK) return;
    strcpy(t->trk[t->ntrk].url, url);
    t->trk[t->ntrk].udp = udp;
    t->ntrk++;
}

static void add_trk(torrent_t *t, bc_t *v) {
    const unsigned char *s;
    long n;
    if (bc_str(v, &s, &n) || n <= 8 || n >= 500) return;
    char url[512];
    memcpy(url, s, (size_t)n);
    url[n] = 0;
    add_trk_url(t, url);
}

/* разбор info-словаря и подсчёт info hash; raw — байты info целиком (для SHA1) */
static int parse_info(bc_t info, const unsigned char *raw, long rawlen, torrent_t *t) {
    bc_t after = info;
    if (bc_skip(&after)) return -1;
    sha1_t sh;
    sha1_init(&sh);
    sha1_update(&sh, raw, (size_t)rawlen);
    sha1_final(&sh, t->ih);

    bc_t f;
    if (bc_get(&info, "piece length", &f) == 0) t->plen = bc_int(&f);
    if (t->plen <= 0 || t->plen > (32 << 20)) { logf_("torrent: piece length"); return -1; }

    const unsigned char *ps;
    long pslen;
    if (bc_get(&info, "pieces", &f) || bc_str(&f, &ps, &pslen) || pslen % 20 || pslen == 0) {
        logf_("torrent: pieces");
        return -1;
    }
    t->npieces = (int)(pslen / 20);
    free(t->pieces);
    t->pieces = malloc((size_t)pslen);
    if (!t->pieces) return -1;
    memcpy(t->pieces, ps, (size_t)pslen);

    const unsigned char *ns;
    long nsl;
    if (bc_get(&info, "name", &f) == 0 && bc_str(&f, &ns, &nsl) == 0 && nsl < 255) {
        memcpy(t->name, ns, (size_t)nsl);
        t->name[nsl] = 0;
    } else if (!t->name[0]) {
        strcpy(t->name, "torrent");
    }

    free(t->files);
    t->files = NULL;
    t->nfiles = 0;
    t->tlen = 0;

    if (bc_get(&info, "length", &f) == 0) {
        t->nfiles = 1;
        t->files = calloc(1, sizeof *t->files);
        t->files[0].len = bc_int(&f);
        t->files[0].off = 0;
        snprintf(t->files[0].path, sizeof t->files[0].path, "%s", t->name);
        t->tlen = t->files[0].len;
    } else if (bc_get(&info, "files", &f) == 0 && *f.p == 'l') {
        bc_t l = f;
        l.p++;
        int cap = 8;
        t->files = calloc((size_t)cap, sizeof *t->files);
        while (l.p < l.e && *l.p != 'e') {
            bc_t ent = l, fl, pl, pv;
            long long len = 0;
            if (bc_get(&ent, "length", &fl) == 0) len = bc_int(&fl);
            char pbuf[400];
            pbuf[0] = 0;
            if (bc_get(&ent, "path", &pl) == 0) {
                bc_t q = pl;
                if (*q.p == 'l') q.p++;
                size_t used = 0;
                while (q.p < q.e && *q.p != 'e') {
                    const unsigned char *s2;
                    long n2;
                    pv = q;
                    if (bc_str(&pv, &s2, &n2) == 0 && n2 > 0) {
                        size_t need = (size_t)n2 + 2;
                        if (used + need < sizeof pbuf) {
                            if (used) pbuf[used++] = '/';
                            memcpy(pbuf + used, s2, (size_t)n2);
                            used += (size_t)n2;
                            pbuf[used] = 0;
                        }
                    }
                    if (bc_skip(&q)) break;
                }
            }
            if (t->nfiles == cap) {
                cap *= 2;
                t->files = realloc(t->files, (size_t)cap * sizeof *t->files);
            }
            snprintf(t->files[t->nfiles].path, sizeof t->files[t->nfiles].path, "%s", pbuf);
            t->files[t->nfiles].len = len;
            t->files[t->nfiles].off = t->tlen;
            t->tlen += len;
            t->nfiles++;
            if (bc_skip(&l)) break;
        }
    } else {
        logf_("torrent: ни length, ни files");
        return -1;
    }
    if (t->nfiles == 0 || t->tlen <= 0) return -1;
    return 0;
}

static int torrent_load(const char *path, torrent_t *t) {
    memset(t, 0, sizeof *t);
    int fd = open(path, O_RDONLY);
    if (fd < 0) { logf_("torrent: %s: %s", path, strerror(errno)); return -1; }
    struct stat st;
    if (fstat(fd, &st) || st.st_size <= 0 || st.st_size > (1 << 22)) {
        close(fd);
        logf_("torrent: размер не тот");
        return -1;
    }
    size_t sz = (size_t)st.st_size;
    unsigned char *buf = malloc(sz);
    if (!buf) { close(fd); return -1; }
    ssize_t got = 0;
    while (got < (ssize_t)sz) {
        ssize_t r = read(fd, buf + got, sz - (size_t)got);
        if (r <= 0) { free(buf); close(fd); return -1; }
        got += r;
    }
    close(fd);

    bc_t top = { buf, buf + sz }, v, info;
    if (bc_get(&top, "announce", &v) == 0) add_trk(t, &v);
    if (bc_get(&top, "announce-list", &v) == 0 && *v.p == 'l') {
        bc_t tier = v;
        tier.p++;
        while (tier.p < tier.e && *tier.p != 'e') {
            if (*tier.p == 'l') {
                bc_t u = tier;
                u.p++;
                while (u.p < u.e && *u.p != 'e') {
                    bc_t one = u;
                    add_trk(t, &one);
                    if (bc_skip(&u)) break;
                }
            }
            if (bc_skip(&tier)) break;
        }
    }
    if (bc_get(&top, "info", &info)) { logf_("torrent: нет info"); free(buf); return -1; }
    bc_t after = info;
    if (bc_skip(&after)) { free(buf); return -1; }
    int rc = parse_info(info, info.p, (long)(after.p - info.p), t);
    free(buf);
    if (rc == 0 && t->ntrk == 0) logf_("torrent: трекеров нет (DHT нет, magnet не поедет)");
    return rc;
}

/* ------------------------------------------------------------- magnet links */

static int hexval2(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int b32decode(const char *s, int n, unsigned char *out) {
    static const char *al = "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567";
    int bits = 0, val = 0, o = 0;
    for (int i = 0; i < n; i++) {
        const char *p = strchr(al, s[i] >= 'a' && s[i] <= 'z' ? s[i] - 32 : s[i]);
        if (!p) return -1;
        val = (val << 5) | (int)(p - al);
        bits += 5;
        if (bits >= 8) { out[o++] = (unsigned char)((val >> (bits - 8)) & 0xff); bits -= 8; }
    }
    return o == 20 ? 0 : -1;
}

static void url_decode(const char *in, size_t n, char *out, size_t cap) {
    size_t o = 0;
    for (size_t i = 0; i < n && o + 1 < cap; i++) {
        if (in[i] == '%' && i + 2 < n && hexval2(in[i + 1]) >= 0 && hexval2(in[i + 2]) >= 0) {
            out[o++] = (char)(hexval2(in[i + 1]) * 16 + hexval2(in[i + 2]));
            i += 2;
        } else if (in[i] == '+') {
            out[o++] = ' ';
        } else {
            out[o++] = in[i];
        }
    }
    out[o] = 0;
}

/* magnet:?xt=urn:btih:<hash>&dn=...&tr=...&tr=... */
static int magnet_load(const char *uri, torrent_t *t) {
    memset(t, 0, sizeof *t);
    const char *xt = strstr(uri, "urn:btih:");
    if (!xt) { logf_("magnet: нет urn:btih"); return -1; }
    const char *h = xt + 9;
    size_t hl = strcspn(h, "&");
    int ok = 0;
    if (hl == 40) {
        for (int i = 0; i < 20; i++) {
            int a = hexval2(h[i * 2]), b = hexval2(h[i * 2 + 1]);
            if (a < 0 || b < 0) { ok = 0; break; }
            t->ih[i] = (unsigned char)(a * 16 + b);
            ok = 1;
        }
    } else if (hl == 32) {
        ok = b32decode(h, 32, t->ih) == 0;
    }
    if (!ok) { logf_("magnet: хеш не разобран (%zu символов)", hl); return -1; }

    /* Put known public HTTP trackers first so a long or stale tracker list
       cannot crowd them out of MAXTRK. Keep several trackers from JacRed too. */
    add_trk_url(t, "http://tracker.qu.ax:6969/announce");
    add_trk_url(t, "http://tracker.renfei.net:8080/announce");
    add_trk_url(t, "http://tracker.opentrackr.org:1337/announce");
    const char *p = uri;
    while ((p = strstr(p, "tr=")) != NULL) {
        p += 3;
        size_t n = strcspn(p, "&");
        char u[512];
        url_decode(p, n, u, sizeof u);
        add_trk_url(t, u);
        p += n;
    }
    const char *dn = strstr(uri, "&dn=");
    if (dn) {
        dn += 4;
        size_t n = strcspn(dn, "&");
        char name[256];
        url_decode(dn, n, name, sizeof name);
        for (char *q = name; *q; q++) if (*q == '/' || *q == '\\') *q = '_';
        snprintf(t->name, sizeof t->name, "%s", name);
    } else {
        strcpy(t->name, "magnet");
    }
    t->npieces = 0;     /* метаданные ещё надо вытянуть у пиров */
    t->plen = 0;
    t->tlen = 0;
    return 0;
}

/* ------------------------------------------------------------------- store */

typedef struct {
    char dfile[460];            /* только режим --download */
    int fd;
    int ram;                    /* 1 = кольцо в ОЗУ (поток), 0 = пишем файл */
    unsigned char *mem;
    long long memsize;          /* размер кольца, кратен plen */
    int *ring_piece;
    int *slot_of;              /* кусок -> слот в кэше, -1 если нет */
    int ring;                   /* сколько кусков влезает в кольцо */
    long long tlen, flen, foff, plen;
    int npieces;
    unsigned char *have, *busy;
    long long req_pos;
    long long win;
    long long verified_bytes, verified_n;
    pthread_mutex_t m;
    pthread_cond_t cv;
} store_t;

static int bit_has(const unsigned char *b, int i) { return (b[i >> 3] >> (i & 7)) & 1; }
static void bit_set(unsigned char *b, int i) { b[i >> 3] |= (unsigned char)(1 << (i & 7)); }
static void bit_clr(unsigned char *b, int i) { b[i >> 3] &= (unsigned char)~(1 << (i & 7)); }

static int piece_len_at(store_t *s, int p) {
    long long o = (long long)p * s->plen, e = o + s->plen;
    if (e > s->tlen) e = s->tlen;
    return (int)(e - o);
}

static torrent_t T;
static store_t S;
static pthread_mutex_t g_metadata_commit_m = PTHREAD_MUTEX_INITIALIZER;
static int g_metadata_ready;

static int metadata_ready(void) {
    pthread_mutex_lock(&g_metadata_commit_m);
    int ready = g_metadata_ready;
    pthread_mutex_unlock(&g_metadata_commit_m);
    return ready;
}

/* пересечение куска торрента с выбранным файлом */
static long long piece_file_overlap(store_t *s, int p, long long *foff_out) {
    long long a = (long long)p * s->plen, b = a + piece_len_at(s, p);
    long long fa = s->foff, fb = s->foff + s->flen;
    long long x = a > fa ? a : fa, y = b < fb ? b : fb;
    if (x >= y) return 0;
    *foff_out = x - fa;
    return y - x;
}

static int store_write_piece(store_t *s, int p, const unsigned char *data) {
    int len = piece_len_at(s, p);
    if (s->ram) {
        /* Кэш кусков, а не скользящее окно: любой кусок может лежать в любом
           слоте, вытесняется самый далёкий от текущего чтения. Так сик в хвост
           файла не выбрасывает уже скачанное начало. */
        int slot = s->slot_of[p];
        if (slot < 0) {
            for (int i = 0; i < s->ring; i++) if (s->ring_piece[i] < 0) { slot = i; break; }
            if (slot < 0) {
                long long cur = s->req_pos / s->plen, best = -1;
                for (int i = 0; i < s->ring; i++) {
                    long long d = (long long)s->ring_piece[i] - cur;
                    if (d < 0) d = -d;
                    if (d > best) { best = d; slot = i; }
                }
                int old = s->ring_piece[slot];
                if (old >= 0) { bit_clr(s->have, old); s->slot_of[old] = -1; }
            }
            s->ring_piece[slot] = p;
            s->slot_of[p] = slot;
        }
        memcpy(s->mem + (long long)slot * s->plen, data, (size_t)len);
        return 0;
    }
    long long foff;
    long long n = piece_file_overlap(s, p, &foff);
    if (n <= 0) return 0;
    long long a = (long long)p * s->plen;
    const unsigned char *src = data + (s->foff > a ? s->foff - a : 0);
    ssize_t w = pwrite(s->fd, src, (size_t)n, foff);
    return (w == (ssize_t)n) ? 0 : -1;
}

/* Куски вне окна кольца (хвост файла, куда ffmpeg лезет за индексом) держим
   в двух отдельных буферах: иначе окно уезжает к концу, начало выбрасывается,
   и плеер валится в таймаут при возврате на первую секунду. */
#define SPARE_N 2
static unsigned char *g_spare_mem;
static int g_spare_idx[SPARE_N];
static long long g_spare_plen;
static long long g_jump_pos = -1;

static int spare_find(int p) {
    for (int k = 0; k < SPARE_N; k++) if (g_spare_idx[k] == p) return k;
    return -1;
}

static int spare_put(int p, const unsigned char *data, int len) {
    if (!g_spare_mem || len > g_spare_plen) return -1;
    int si = spare_find(p);
    if (si < 0) {
        for (int k = 0; k < SPARE_N; k++) if (g_spare_idx[k] < 0) { si = k; break; }
        if (si < 0) si = 0;
    }
    memcpy(g_spare_mem + (long long)si * g_spare_plen, data, (size_t)len);
    g_spare_idx[si] = p;
    return 0;
}

static void spare_drop_all(void) {
    for (int k = 0; k < SPARE_N; k++) g_spare_idx[k] = -1;
    g_jump_pos = -1;
}

static int slot_partial_read(int p, long long in_piece, unsigned char *dst, long long len);

/* прочитать кусок файла из кольца (только режим потока) */
static int store_read(long long off, unsigned char *dst, long long n) {
    long long tor = S.foff + off;
    while (n > 0) {
        int p = (int)(tor / S.plen);
        long long in_piece = tor - (long long)p * S.plen;
        long long avail = piece_len_at(&S, p) - in_piece;
        if (avail <= 0) return -1;
        if (avail > n) avail = n;
        if (p < 0 || p >= S.npieces) return -1;
        if (!bit_has(S.have, p)) {
            if (slot_partial_read(p, in_piece, dst, avail) != 0) return -1;
            dst += avail; tor += avail; n -= avail;
            continue;
        }
        if (S.ram) {
            int slot = S.slot_of[p];
            if (slot < 0) {
                int si = spare_find(p);
                if (si < 0) return -1;
                memcpy(dst, g_spare_mem + (long long)si * g_spare_plen + in_piece, (size_t)avail);
            } else {
                memcpy(dst, S.mem + (long long)slot * S.plen + in_piece, (size_t)avail);
            }
        } else {
            memcpy(dst, S.mem + (long long)(p % S.ring) * S.plen + in_piece, (size_t)avail);
        }
        dst += avail;
        tor += avail;
        n -= avail;
    }
    return 0;
}

static void store_drop_piece(store_t *s, int p) {
    if (!s->ram) {
        long long foff;
        long long n = piece_file_overlap(s, p, &foff);
        (void)n;   /* файл режима --download не трогаем: он и есть результат */
    }
    bit_clr(s->have, p);
}

/* вызвать под замком: сдвинуть окно, выбросить ставшее ненужным */
static void store_set_pos(store_t *s, long long pos) {
    pos -= pos % s->plen;
    if (pos == s->req_pos) return;
    s->req_pos = pos;              /* только позиция чтения: кэш не трогаем */
}

/* первый нужный кусок в окне, который есть у этого пира (peerbits может быть NULL) */
static int store_pick_piece(store_t *s, const unsigned char *peerbits) {
    /* Порядок берём только от реальных чтений плеера: он первым делом читает
       начало файла, а в конец идёт за индексом. Любая «умная» предвыборка
       (хвост вперёд) отбирает канал у начала и даёт чёрный экран. */
    long long p0 = s->req_pos / s->plen;
    long long p1 = p0 + (s->ram ? s->ring : s->win / s->plen + 2);
    if (p1 > s->npieces) p1 = s->npieces;
    /* плееру нужен непрерывный кусок с текущей позиции: сначала добиваем ближайшие
       три куска, и только когда они готовы — двигаемся дальше. Иначе 80 пиров
       размазывают запросы по всему кольцу и ни один кусок не закрывается. */
    long long tight = p0 + 3;
    int all_near_ready = 1;
    for (long long p = p0; p < tight && p < p1; p++)
        if (!bit_has(s->have, (int)p)) { all_near_ready = 0; break; }
    if (!all_near_ready && tight < p1) p1 = tight;
    int first_free = -1;
    for (long long p = p0; p < p1; p++) {
        if (bit_has(s->have, (int)p) || bit_has(s->busy, (int)p)) continue;
        if (!peerbits) return (int)p;
        if (bit_has(peerbits, (int)p)) return (int)p;
        if (first_free < 0) first_free = (int)p;
    }
    /* Свободный канал отдаём хвосту: ffmpeg нужен индекс (moov/Cues) в конце
       файла, но только когда впереди уже всё скачано или запрошено — начало
       файла всегда приоритетнее. */
    for (long long tp = s->npieces - 1; tp >= 0 && tp >= s->npieces - 2; tp--) {
        if (bit_has(s->have, (int)tp) || bit_has(s->busy, (int)tp)) continue;
        if (!peerbits || bit_has(peerbits, (int)tp)) return (int)tp;
    }
    return -1;
}

/* ------------------------------------------------------------------- peers */

typedef struct { char ip[48]; int port; long long tried; int fails; } cand_t;
static _Thread_local int t_peer_ok;   /* рукопожатие прошло */

typedef struct {
    int idx, len, nblk, ngot, nreq;
    unsigned char *data;
    unsigned char *got;
    unsigned char *owner;   /* 0 = не запрошен, иначе slot+1 */
} slot_t;

static slot_t g_slots[PIECESLOTS];
static cand_t g_cand[MAXCAND];
static int g_ncand = 0;
static pthread_mutex_t g_cand_m = PTHREAD_MUTEX_INITIALIZER;
static int g_npeers = 0;              /* активных потоков */
static int g_peer_slot_busy[MAXPEERS];
static long long g_peer_data_ms[MAXPEERS];
static long long g_dl_bytes = 0;
static long long g_blocks_rx = 0, g_blocks_bad = 0, g_msg_seen = 0, g_req_sent = 0;
static volatile sig_atomic_t g_stop;
static int g_max_mb = 0;
static int g_download = 0;
static int g_probe = 1;         /* проверять кодек первых 4 МБ */
static int g_strict = 0;
static int g_portal = 0;
static int g_is_worker = 0;
static int g_net_timeout = 12000;
static char g_out[512];             /* куда положить готовый файл */
static int g_expect_h264;      /* в раздаче заявлен H.264: moov в конце файла не приговор */
static int g_time_sync;
static char g_time_url[300];
static unsigned int g_bind_addr = 0;    /* 0.0.0.0: на очках у lo вообще нет адреса */

static int file_complete(void) {
    long long first = S.foff / S.plen, last = (S.foff + S.flen) / S.plen;
    if (last >= S.npieces) last = S.npieces - 1;
    for (long long p = first; p <= last; p++)
        if (!bit_has(S.have, (int)p)) return 0;
    return 1;
}

static int copy_file(const char *src, const char *dst) {
    int in = open(src, O_RDONLY);
    if (in < 0) return -1;
    int out = open(dst, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (out < 0) { close(in); return -1; }
    unsigned char *buf = malloc(1 << 20);
    if (!buf) { close(in); close(out); return -1; }
    long long total = 0;
    for (;;) {
        ssize_t r = read(in, buf, 1 << 20);
        if (r < 0) { free(buf); close(in); close(out); return -1; }
        if (r == 0) break;
        ssize_t w = 0;
        while (w < r) {
            ssize_t k = write(out, buf + w, (size_t)(r - w));
            if (k <= 0) { free(buf); close(in); close(out); return -1; }
            w += k;
        }
        total += r;
    }
    fsync(out);
    free(buf);
    close(in);
    close(out);
    logf_("скопировано %lld МБ в %s", total >> 20, dst);
    return 0;
}


static void cand_add(const char *ip, int port);
static void cand_add(const char *ip, int port) {
    if (port <= 0 || port > 65535) return;
    pthread_mutex_lock(&g_cand_m);
    if (strchr(ip, ':')) return;          /* IPv6: у очков нет маршрута, только зря тратит слоты */
    for (int i = 0; i < g_ncand; i++)
        if (!strcmp(g_cand[i].ip, ip) && g_cand[i].port == port) { pthread_mutex_unlock(&g_cand_m); return; }
    if (g_ncand >= MAXCAND) { pthread_mutex_unlock(&g_cand_m); return; }
    snprintf(g_cand[g_ncand].ip, sizeof g_cand[0].ip, "%s", ip);
    g_cand[g_ncand].port = port;
    g_cand[g_ncand].tried = 0;
    g_cand[g_ncand].fails = 0;
    g_ncand++;
    pthread_mutex_unlock(&g_cand_m);
}

static int cand_count(void) {
    pthread_mutex_lock(&g_cand_m);
    int n = g_ncand;
    pthread_mutex_unlock(&g_cand_m);
    return n;
}

/* шифрование соединения пира (MSE/RC4): состояние живёт в потоке пира */
static _Thread_local int t_crypt_fd = -1;
static _Thread_local mse_t t_mse;
static _Thread_local int t_need_enc;   /* открытое соединение отвергли — пробуем MSE */

static int readn_to(int fd, void *buf, size_t n, int timeout_ms) {
    unsigned char *p = buf;
    long long deadline = now_ms() + timeout_ms;
    while (n) {
        long long left = deadline - now_ms();
        if (left <= 0) return 0;                     /* таймаут */
        struct pollfd pf = { fd, POLLIN, 0 };
        int pr = poll(&pf, 1, (int)left);
        if (pr == 0) return 0;
        if (pr < 0) { if (errno == EINTR) continue; return -1; }
        ssize_t r = recv(fd, p, n, 0);
        if (r == 0) return -1;
        if (r < 0) { if (errno == EINTR || errno == EAGAIN) continue; return -1; }
        if (fd == t_crypt_fd && t_mse.rc4) mse_crypt(&t_mse.dec, p, (size_t)r);
        p += r;
        n -= (size_t)r;
    }
    return 1;
}

static int send_all(int fd, const void *buf, size_t n) {
    if (fd == t_crypt_fd && t_mse.rc4) {
        const unsigned char *src = buf;
        while (n) {
            unsigned char tmp[1024];
            size_t k = n < sizeof tmp ? n : sizeof tmp;
            memcpy(tmp, src, k);
            mse_crypt(&t_mse.enc, tmp, k);
            const unsigned char *q = tmp;
            size_t left = k;
            while (left) {
                ssize_t w = send(fd, q, left, MSG_NOSIGNAL);
                if (w <= 0) { if (errno == EINTR) continue; return -1; }
                q += w; left -= (size_t)w;
            }
            src += k; n -= k;
        }
        return 0;
    }
    const unsigned char *p = buf;
    while (n) {
        ssize_t w = send(fd, p, n, MSG_NOSIGNAL);
        if (w <= 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        p += w;
        n -= (size_t)w;
    }
    return 0;
}

/* освободить блоки, запрошенные у умершего пира */
static pthread_mutex_t g_start_m = PTHREAD_MUTEX_INITIALIZER;

static void release_peer_blocks(int slot) {
    pthread_mutex_lock(&S.m);
    for (int i = 0; i < PIECESLOTS; i++) {
        slot_t *sl = &g_slots[i];
        if (sl->idx < 0 || !sl->owner) continue;
        for (int b = 0; b < sl->nblk; b++) {
            if (sl->owner[b] == slot + 1) { sl->owner[b] = 0; sl->nreq--; }
        }
    }
    pthread_mutex_unlock(&S.m);
}

static void finish_slot(int i, int ok);

/* взять блок под запрос; 0 = нет работы */
static int take_block(int slot, const unsigned char *peerbits, int *piece_out, int *off_out, int *len_out) {
    int res = 0;
    pthread_mutex_lock(&S.m);
    for (int i = 0; i < PIECESLOTS && !res; i++) {
        slot_t *sl = &g_slots[i];
        if (sl->idx < 0 || !peerbits) continue;
        long long start = S.req_pos / S.plen;
        if (S.ram && (sl->idx < start || sl->idx >= start + S.ring)) {
            finish_slot(i, 0);
            continue;
        }
        if (!bit_has(peerbits, sl->idx)) continue;
        for (int b = 0; b < sl->nblk; b++) {
            if (bit_has(sl->got, b) || sl->owner[b]) continue;
            sl->owner[b] = (unsigned char)(slot + 1);
            sl->nreq++;
            *piece_out = sl->idx;
            *off_out = b * BLK;
            *len_out = sl->len - b * BLK;
            if (*len_out > BLK) *len_out = BLK;
            res = 1;
            break;
        }
    }
    if (!res) {
        int p = store_pick_piece(&S, peerbits);
        if (p >= 0) {
            long long in_use = 0;
            for (int i = 0; i < PIECESLOTS; i++)
                if (g_slots[i].idx >= 0 && g_slots[i].data) in_use += g_slots[i].len;
            for (int i = 0; i < PIECESLOTS; i++) {
                slot_t *sl = &g_slots[i];
                if (sl->idx >= 0) continue;
                int len = piece_len_at(&S, p);
                if (in_use + len > S.memsize / 2) break;
                in_use += len;
                sl->idx = p;
                sl->len = len;
                sl->nblk = (len + BLK - 1) / BLK;
                sl->ngot = 0;
                sl->nreq = 0;
                sl->data = malloc((size_t)len);
                sl->got = calloc((size_t)(sl->nblk + 7) / 8 + 1, 1);
                sl->owner = calloc((size_t)sl->nblk + 1, 1);
                if (!sl->data || !sl->got || !sl->owner) {
                    free(sl->data); free(sl->got); free(sl->owner);
                    sl->idx = -1;
                    break;
                }
                bit_set(S.busy, p);
                sl->owner[0] = (unsigned char)(slot + 1);
                sl->nreq = 1;
                *piece_out = p;
                *off_out = 0;
                *len_out = len > BLK ? BLK : len;
                res = 1;
                break;
            }
        }
    }
    pthread_mutex_unlock(&S.m);
    return res;
}

static void finish_slot(int i, int ok) {
    slot_t *sl = &g_slots[i];
    if (ok) {
        S.verified_bytes += sl->len;
        S.verified_n++;
    } else {
        bit_clr(S.busy, sl->idx);
    }
    free(sl->data);
    free(sl->got);
    free(sl->owner);
    sl->idx = -1;
    sl->data = sl->got = sl->owner = NULL;
    pthread_cond_broadcast(&S.cv);
}

static void on_piece(int slot, int piece, int begin, const unsigned char *data, int len) {
    pthread_mutex_lock(&S.m);
    for (int i = 0; i < PIECESLOTS; i++) {
        slot_t *sl = &g_slots[i];
        if (sl->idx < 0 || sl->idx != piece) continue;
        int b = begin / BLK;
        if (b < 0 || b >= sl->nblk) break;
        int off = b * BLK, blen = sl->len - off;
        if (blen > BLK) blen = BLK;
        g_msg_seen++;
        if (begin != off || len != blen) { g_blocks_bad++; if (g_verbose) logf_("блок не тот: piece %d begin %d len %d (ждали off %d len %d)", piece, begin, len, off, blen); break; }
        if (!bit_has(sl->got, b)) {
            memcpy(sl->data + off, data, (size_t)len);
            bit_set(sl->got, b);
            sl->ngot++;
            g_blocks_rx++;
            __atomic_store_n(&g_peer_data_ms[slot], now_ms(), __ATOMIC_RELAXED);
            if (sl->owner[b]) sl->nreq--;
            sl->owner[b] = 0;
        }
        if (sl->ngot == sl->nblk) {
            unsigned char h[20];
            sha1_t sh;
            sha1_init(&sh);
            sha1_update(&sh, sl->data, (size_t)sl->len);
            sha1_final(&sh, h);
            int ok = !memcmp(h, T.pieces + piece * 20, 20);
            long long start = S.req_pos / S.plen;
            int inwin = !S.ram || (piece >= start && piece < start + S.ring);
            if (ok && !inwin && spare_put(piece, sl->data, sl->len) == 0) {
                bit_set(S.have, piece);
                if (g_jump_pos >= 0 && (long long)piece * S.plen >= g_jump_pos) g_jump_pos = -1;
                g_dl_bytes += sl->len;
                finish_slot(i, 1);
                bit_clr(S.busy, piece);
            } else if (ok && inwin && store_write_piece(&S, piece, sl->data) == 0) {
                bit_set(S.have, piece);
                g_dl_bytes += sl->len;
                finish_slot(i, 1);
                bit_clr(S.busy, piece);
            } else {
                if (!ok && g_verbose) {
                    logf_("кусок %d не сошёлся по SHA1 (len=%d nblk=%d ngot=%d)", piece, sl->len, sl->nblk, sl->ngot);
                    logf_("  got: %02x%02x  data: %02x%02x%02x%02x %02x%02x%02x%02x  hash: %02x%02x%02x%02x  ожид: %02x%02x%02x%02x",
                          sl->data[0], sl->data[1],
                          sl->data[0], sl->data[1], sl->data[2], sl->data[3],
                          sl->data[4], sl->data[5], sl->data[6], sl->data[7],
                          h[0], h[1], h[2], h[3],
                          T.pieces[piece * 20], T.pieces[piece * 20 + 1], T.pieces[piece * 20 + 2], T.pieces[piece * 20 + 3]);
                }
                finish_slot(i, 0);
            }
        }
        break;
    }
    pthread_mutex_unlock(&S.m);
}

static void handle_msg(int slot, unsigned char id, const unsigned char *p, int n) {
    switch (id) {
    case 0: case 1: {                     /* choke / unchoke */
        if (g_verbose) logf_("peer %d: %s", slot, id ? "unchoke" : "choke");
        if (id == 1) {
            /* разбудить цикл запросов: он и так крутится по таймауту чтения */
        }
        break;
    }
    case 5: break;                        /* bitfield: используем своей картой */
    case 7:                               /* piece */
        if (n >= 8) {
            int idx = (int)((uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]);
            int begin = (int)((uint32_t)p[4] << 24 | p[5] << 16 | p[6] << 8 | p[7]);
            on_piece(slot, idx, begin, p + 8, n - 8);
        }
        break;
    default: break;
    }
}

#define HS_LEN 68

typedef struct { int slot; char ip[48]; int port; } spawn_t;

static void peer_run(int slot, const char *ip, int port, int enc) {
    long long t0 = now_ms();
    t_crypt_fd = -1;
    t_mse.rc4 = 0;
    __atomic_store_n(&g_peer_data_ms[slot], t0, __ATOMIC_RELAXED);
    int fd = socket(AF_INET6, SOCK_STREAM, 0);
    struct sockaddr_in6 sa6;
    struct sockaddr_in sa4;
    int af6 = 1;
    if (strchr(ip, ':')) {
        memset(&sa6, 0, sizeof sa6);
        sa6.sin6_family = AF_INET6;
        sa6.sin6_port = htons((uint16_t)port);
        if (inet_pton(AF_INET6, ip, &sa6.sin6_addr) != 1) af6 = 0;
    } else {
        af6 = 0;
    }
    if (fd < 0) { logf_("peer %s:%d: socket failed", ip, port); return; }
    if (!af6) {
        close(fd);
        fd = socket(AF_INET, SOCK_STREAM, 0);
        if (fd < 0) { logf_("peer %s:%d: socket failed", ip, port); return; }
        memset(&sa4, 0, sizeof sa4);
        sa4.sin_family = AF_INET;
        sa4.sin_port = htons((uint16_t)port);
        if (inet_pton(AF_INET, ip, &sa4.sin_addr) != 1) { close(fd); logf_("peer %s:%d: invalid address", ip, port); return; }
    }
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) | O_NONBLOCK);
    int rc = connect(fd, af6 ? (struct sockaddr *)&sa6 : (struct sockaddr *)&sa4,
                     af6 ? sizeof sa6 : sizeof sa4);
    if (rc < 0 && errno == EINPROGRESS) {
        struct pollfd pf = { fd, POLLOUT, 0 };
        int pr = poll(&pf, 1, 4000);
        int err = 0;
        socklen_t el = sizeof err;
        getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &el);
        if (pr <= 0 || err) { close(fd); logf_("peer %s:%d: connect %s", ip, port, pr <= 0 ? "timeout" : strerror(err)); return; }
    } else if (rc < 0) {
        int err = errno;
        close(fd);
        logf_("peer %s:%d: connect %s", ip, port, strerror(err));
        return;
    }
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) & ~O_NONBLOCK);
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);

    if (enc) {
        if (mse_handshake(fd, T.ih, &t_mse, 6000) != 0) {
            close(fd);
            if (g_verbose) logf_("peer %s:%d: MSE не принят", ip, port);
            return;
        }
        t_crypt_fd = fd;
        if (g_verbose) logf_("peer %s:%d: MSE %s", ip, port, t_mse.rc4 ? "RC4" : "открытый поток");
    }

    unsigned char hs[HS_LEN];
    memset(hs, 0, sizeof hs);
    hs[0] = 19;
    memcpy(hs + 1, "BitTorrent protocol", 19);
    memcpy(hs + 28, T.ih, 20);
    memcpy(hs + 48, T.peer_id, 20);
    if (send_all(fd, hs, sizeof hs)) { close(fd); logf_("peer %s:%d: handshake send failed", ip, port); t_need_enc = !enc; return; }

    unsigned char rhs[HS_LEN];
    if (readn_to(fd, rhs, sizeof rhs, 3500) != 1) { close(fd); logf_("peer %s:%d: handshake timeout", ip, port); t_need_enc = !enc; return; }
    if (rhs[0] != 19 || memcmp(rhs + 1, "BitTorrent protocol", 19) || memcmp(rhs + 28, T.ih, 20)) {
        logf_("peer %s:%d: wrong info hash/handshake", ip, port);
        t_need_enc = !enc;
        close(fd);
        return;
    }

    t_peer_ok = 1;
    /* карта кусков пира */
    int nbytes = (T.npieces + 7) / 8;
    unsigned char *bits = calloc((size_t)nbytes + 1, 1);
    if (!bits) { close(fd); return; }
    int have_bits = 0;

    /* interested */
    unsigned char msg[9];
    uint32_t l = htonl(1);
    memcpy(msg, &l, 4);
    msg[4] = 2;
    send_all(fd, msg, 5);

    long long last_rx = now_ms(), last_ka = now_ms(), last_unchoke = now_ms();
    int got_any = 0;
    int choked = 1, alive = 1;
    int have_requests = 0;
    const char *why = "loop-ended";
    int maxreq = MAXREQ;

    while (alive && !g_stop) {
        if (!have_bits) {
            /* первое сообщение ожидаем bitfield/have, читаем как обычно */
        }
        uint32_t ml;
        int r = 0;
        {
            struct pollfd pf0 = { fd, POLLIN, 0 };
            int pr0 = poll(&pf0, 1, 300);
            if (pr0 < 0 && errno != EINTR) { why = "recv-4"; break; }
            if (pr0 > 0) {
                r = readn_to(fd, &ml, 4, 8000);   /* началось сообщение — дочитываем */
                if (r == 0) r = -1;
            }
        }
        if (r < 0) { why = "recv-4"; break; }
        if (r == 0) {
            /* таймаут: добить запросы и keepalive */
            if (now_ms() - last_ka > 110000) {
                uint32_t z = 0;
                send_all(fd, &z, 4);
                last_ka = now_ms();
            }
        } else {
            ml = ntohl(ml);
            last_rx = now_ms();
            got_any = 1;
            if (ml == 0) {
                /* keepalive */
            } else if (ml > 70000) {
                why = "msg-too-big";
                break;
            } else {
                unsigned char mbuf[70000];
                if (readn_to(fd, mbuf, ml, 8000) != 1) { why = "recv-body"; break; }
                unsigned char id = mbuf[0];
                if (id == 5 && ml > 1) {
                    int n = (int)(ml - 1);
                    if (n > nbytes) n = nbytes;
                    memcpy(bits, mbuf + 1, (size_t)n);
                    have_bits = 1;
                    if (g_verbose) {
                        int set = 0, first = 0;
                        for (int q = 0; q < n * 8 && q < (int)T.npieces; q++)
                            if (bit_has((const unsigned char *)mbuf + 1, q)) { set++; if (!first) first = q + 1; }
                        logf_("peer %d: bitfield %d байт, кусков %d/%d, первый %d", slot, n, set, (int)T.npieces, first);
                    }
                } else if (id == 4 && ml == 5) {
                    int idx = (int)((uint32_t)mbuf[1] << 24 | mbuf[2] << 16 | mbuf[3] << 8 | mbuf[4]);
                    if (idx >= 0 && idx < T.npieces) { bit_set(bits, idx); have_bits = 1; }
                } else if (id == 14 || id == 15) {
                    /* BEP 6: have all / have none вместо bitfield — так делают сиды */
                    if (id == 14) memset(bits, 0xff, (size_t)nbytes);
                    else memset(bits, 0, (size_t)nbytes);
                    have_bits = 1;
                } else if (id == 1) {
                    choked = 0;
                    last_unchoke = now_ms();
                } else if (id == 0) {
                    choked = 1;
                    last_unchoke = now_ms();
                } else {
                    handle_msg(slot, id, mbuf + 1, (int)ml - 1);
                }
            }
        }
        if (choked || !have_bits) continue;
        /* добить конвейер запросов */
        for (int i = 0; i < maxreq; i++) {
            int piece, off, len;
            if (!take_block(slot, bits, &piece, &off, &len)) break;
            unsigned char rq[17];
            uint32_t v = htonl(13);
            memcpy(rq, &v, 4);
            rq[4] = 6;
            v = htonl((uint32_t)piece);
            memcpy(rq + 5, &v, 4);
            v = htonl((uint32_t)off);
            memcpy(rq + 9, &v, 4);
            v = htonl((uint32_t)len);
            memcpy(rq + 13, &v, 4);
            if (send_all(fd, rq, sizeof rq)) { alive = 0; why = "send-request"; break; }
            g_req_sent++;
            have_requests = 1;
        }
        long long now = now_ms();
        if (!have_bits && now - t0 > 8000) { alive = 0; why = "no-bitfield-8s"; }
        if (have_bits && choked && now - last_unchoke > 7000) { alive = 0; why = "choked-7s"; }
        if (have_requests && now - __atomic_load_n(&g_peer_data_ms[slot], __ATOMIC_RELAXED) > 7000) {
            alive = 0; why = "no-piece-7s";
        }
        if (now - last_rx > 30000) { alive = 0; why = "idle-30s"; }
        if (g_max_mb && S.verified_bytes >= (long long)g_max_mb * 1024 * 1024) { alive = 0; why = "max-mb"; }
    }
    release_peer_blocks(slot);
    free(bits);
    close(fd);
    /* закрыли сразу после рукопожатия, не сказав ни слова — часто это «только шифрование» */
    if (!enc && !got_any && now_ms() - t0 < 5000 && g_ncand) t_need_enc = 1;
    logf_("peer %s:%d отключён (%lld c, %s)", ip, port, (now_ms() - t0) / 1000, why);
}

static void *peer_thread(void *arg) {
    spawn_t *sp = arg;
    int slot = sp->slot;
    char ip[48];
    int port = sp->port;
    snprintf(ip, sizeof ip, "%s", sp->ip);
    free(sp);
    t_peer_ok = 0;
    t_need_enc = 0;
    peer_run(slot, ip, port, 0);
    if (t_need_enc && !g_stop) {
        t_peer_ok = 0;
        peer_run(slot, ip, port, 1);
    }
    pthread_mutex_lock(&g_start_m);
    pthread_mutex_lock(&g_cand_m);
    for (int i = 0; i < g_ncand; i++)
        if (g_cand[i].port == port && !strcmp(g_cand[i].ip, ip)) {
            if (t_peer_ok) g_cand[i].fails = 0;
            else if (g_cand[i].fails < 5) g_cand[i].fails++;
            break;
        }
    pthread_mutex_unlock(&g_cand_m);
    g_peer_slot_busy[slot] = 0;
    g_npeers--;
    pthread_mutex_unlock(&g_start_m);
    return NULL;
}

/* ---------------------------------------------- метаданные по magnet (BEP 9/10) */

static int tracker_http(const char *url, int first);
static int tracker_udp(const char *url, int first);

static int tcp_connect(const char *ip, int port, int timeout_ms) {
    struct addrinfo hints, *res = NULL;
    char portstr[16];
    snprintf(portstr, sizeof portstr, "%d", port);
    memset(&hints, 0, sizeof hints);
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_family = AF_UNSPEC;
    if (getaddrinfo(ip, portstr, &hints, &res) || !res) return -1;
    int fd = -1;
    for (struct addrinfo *a = res; a; a = a->ai_next) {
        fd = socket(a->ai_family, SOCK_STREAM, 0);
        if (fd < 0) continue;
        fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) | O_NONBLOCK);
        int rc = connect(fd, a->ai_addr, a->ai_addrlen);
        if (rc < 0 && errno == EINPROGRESS) {
            struct pollfd pf = { fd, POLLOUT, 0 };
            int pr = poll(&pf, 1, timeout_ms);
            int err = 0;
            socklen_t el = sizeof err;
            getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &el);
            if (pr <= 0 || err) { close(fd); fd = -1; continue; }
        } else if (rc < 0) {
            close(fd);
            fd = -1;
            continue;
        }
        fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) & ~O_NONBLOCK);
        int one = 1;
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        break;
    }
    freeaddrinfo(res);
    return fd;
}

/* тянем info-словарь у одного пира; 0 = метаданные разобраны */
/* Метаданные торрента кладём на диск: второй запуск того же фильма
   не ждёт пиров и начинается сразу. Ключ — info hash. */
static void meta_cache_path(char *out, size_t cap) {
    const char *base = "/usrdata/xtorr/meta";
    if (access("/usrdata/xtorr", W_OK)) {
        const char *h = getenv("HOME");
        static char alt[220];
        snprintf(alt, sizeof alt, "%s/.xtorr/meta", h && *h ? h : "/tmp");
        base = alt;
    }
    snprintf(out, cap, "%s/%02x%02x%02x%02x%02x%02x%02x%02x.bin", base,
             T.ih[0], T.ih[1], T.ih[2], T.ih[3], T.ih[4], T.ih[5], T.ih[6], T.ih[7]);
}

static void meta_cache_save(const unsigned char *meta, long size) {
    char dir[200], path[240], tmp[260];
    const char *base = "/usrdata/xtorr/meta";
    if (access("/usrdata/xtorr", W_OK)) {
        const char *h = getenv("HOME");
        static char alt[200];
        snprintf(alt, sizeof alt, "%s/.xtorr/meta", h && *h ? h : "/tmp");
        base = alt;
    }
    snprintf(dir, sizeof dir, "%s", base);
    mkdir(dir, 0755);
    char parent[220];
    snprintf(parent, sizeof parent, "%s", dir);
    char *slash = strrchr(parent, '/');
    if (slash) { *slash = 0; mkdir(parent, 0755); }
    meta_cache_path(path, sizeof path);
    snprintf(tmp, sizeof tmp, "%s.part", path);
    FILE *f = fopen(tmp, "wb");
    if (!f) return;
    if (fwrite(meta, 1, (size_t)size, f) != (size_t)size) { fclose(f); unlink(tmp); return; }
    fclose(f);
    rename(tmp, path);
}

static int meta_cache_load(void) {
    char path[240];
    meta_cache_path(path, sizeof path);
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return -1; }
    long size = ftell(f);
    if (size <= 0 || size > (4 << 20)) { fclose(f); return -1; }
    rewind(f);
    unsigned char *meta = malloc((size_t)size);
    if (!meta) { fclose(f); return -1; }
    if (fread(meta, 1, (size_t)size, f) != (size_t)size) { fclose(f); free(meta); return -1; }
    fclose(f);
    unsigned char h[20];
    sha1_t sh;
    sha1_init(&sh);
    sha1_update(&sh, meta, (size_t)size);
    sha1_final(&sh, h);
    if (memcmp(h, T.ih, 20)) { free(meta); unlink(path); return -1; }
    bc_t info = { meta, meta + size };
    pthread_mutex_lock(&g_metadata_commit_m);
    int rc = g_metadata_ready ? 0 : parse_info(info, meta, size, &T);
    if (rc == 0) g_metadata_ready = 1;
    pthread_mutex_unlock(&g_metadata_commit_m);
    free(meta);
    if (rc == 0) logf_("metadata: взял из кэша %s", path);
    return rc;
}

static int metadata_try(const char *ip, int port, int enc) {
    t_crypt_fd = -1;
    t_mse.rc4 = 0;
    pthread_mutex_lock(&g_metadata_commit_m);
    int already_ready = g_metadata_ready;
    pthread_mutex_unlock(&g_metadata_commit_m);
    if (already_ready) return 0;
    int fd = tcp_connect(ip, port, 4000);
    if (fd < 0) { if (g_verbose) logf_("md %s:%d enc=%d: connect", ip, port, enc); return -1; }
    if (enc) {
        if (mse_handshake(fd, T.ih, &t_mse, 4000) != 0) { if (g_verbose) logf_("md %s:%d: mse-fail", ip, port); close(fd); return -1; }
        t_crypt_fd = fd;
    }

    unsigned char hs[HS_LEN];
    memset(hs, 0, sizeof hs);
    hs[0] = 19;
    memcpy(hs + 1, "BitTorrent protocol", 19);
    hs[25] = 0x10;                   /* extension protocol: reserved[5] */
    memcpy(hs + 28, T.ih, 20);
    memcpy(hs + 48, T.peer_id, 20);
    if (send_all(fd, hs, sizeof hs)) { if (g_verbose) logf_("md %s:%d enc=%d: hs-send", ip, port, enc); close(fd); t_need_enc = !enc; return -1; }
    unsigned char rhs[HS_LEN];
    { int rr = readn_to(fd, rhs, sizeof rhs, 3500); if (rr != 1) { if (g_verbose) logf_("md %s:%d enc=%d: hs-read %s", ip, port, enc, rr == 0 ? "timeout" : "closed"); close(fd); t_need_enc = !enc; return -1; } }
    if (rhs[0] != 19 || memcmp(rhs + 1, "BitTorrent protocol", 19) || memcmp(rhs + 28, T.ih, 20)) {
        close(fd);
        t_need_enc = !enc;
        return -1;
    }
    if (!(rhs[25] & 0x10)) { if (g_verbose) logf_("metadata: пир не умеет extension"); close(fd); return -1; }

    {
        /* bitfield не шлём: npieces ещё неизвестен, а длина bitfield строго
         * ceil(npieces/8) — короткий bitfield ломает разбор у пира */
        unsigned char i2[5] = {0, 0, 0, 1, 2};   /* interested */
        send_all(fd, i2, sizeof i2);
    }

    /* наш extended handshake: ut_metadata = 1 */
    static const char our_hs[] = "d1:md11:ut_metadatai1eee";
    unsigned char pkt[128];
    uint32_t l = htonl((uint32_t)(2 + sizeof our_hs - 1));
    memcpy(pkt, &l, 4);
    pkt[4] = 20;
    pkt[5] = 0;
    memcpy(pkt + 6, our_hs, sizeof our_hs - 1);
    if (send_all(fd, pkt, 6 + sizeof our_hs - 1)) { close(fd); return -1; }

    long long size = 0;
    int peer_ext = -1;
    unsigned char *meta = NULL;
    unsigned char *got = NULL;
    int nchunks = 0, ngot = 0;
    long long deadline = now_ms() + 5000;
    long long last_req = 0;
    int cur = 0;

    unsigned char mbuf[70000];
    while (now_ms() < deadline) {
        if (metadata_ready()) { close(fd); free(meta); free(got); return 0; }
        /* если пир молчит 4 с — просим кусок заново (некоторые клиенты роняют первый запрос) */
        if (meta && peer_ext > 0 && ngot < nchunks && now_ms() - last_req > 4000) {
            char req[96];
            int n3 = snprintf(req, sizeof req, "d8:msg_typei0e5:piecei%dee", cur);
            unsigned char rp[128];
            uint32_t rl = htonl((uint32_t)(2 + n3));
            memcpy(rp, &rl, 4);
            rp[4] = 20;
            rp[5] = (unsigned char)peer_ext;
            memcpy(rp + 6, req, (size_t)n3);
            send_all(fd, rp, (size_t)(6 + n3));
            last_req = now_ms();
            if (g_verbose) logf_("metadata: переспрашиваю кусок %d", cur);
        }
        uint32_t ml;
        int r = readn_to(fd, &ml, 4, 500);
        if (r < 0) { if (g_verbose) logf_("metadata: recv err"); break; }
        if (r == 0) continue;
        ml = ntohl(ml);
        if (ml == 0) continue;
        if (ml > 65536 + 64) break;
        if (readn_to(fd, mbuf, ml, 1800) != 1) { if (g_verbose) logf_("metadata: тело не пришло (ml=%u)", ml); break; }
        if (g_verbose) logf_("metadata: msg id=%d len=%u", mbuf[0], ml);
        if (mbuf[0] != 20 || ml < 2) continue;          /* только extension */
        int ext = mbuf[1];
        const unsigned char *pl = mbuf + 2;
        int pn = (int)ml - 2;

        bc_t c = { pl, pl + pn }, v;

        if (ext == 0) {
            if (g_verbose) {
                char dump[260];
                int dn = pn < 200 ? pn : 200;
                for (int k = 0; k < dn; k++) dump[k] = (pl[k] >= 32 && pl[k] < 127) ? (char)pl[k] : '.';
                dump[dn] = 0;
                logf_("metadata: ext handshake: %s", dump);
            }
            if (bc_get(&c, "metadata_size", &v) == 0) size = bc_int(&v);
            if (bc_get(&c, "m", &v) == 0 && bc_get(&v, "ut_metadata", &v) == 0) peer_ext = (int)bc_int(&v);
            if (g_verbose) logf_("metadata: size=%lld peer_ext=%d", size, peer_ext);
            if (size > 0 && size < (4 << 20) && !meta) {
                meta = malloc((size_t)size);
                nchunks = (int)((size + 16383) / 16384);
                got = calloc((size_t)nchunks + 1, 1);
                if (!meta || !got) break;
            }
            if (size > 0 && size < (4 << 20) && meta && peer_ext > 0) {
                char req[96];
                int n = snprintf(req, sizeof req, "d8:msg_typei0e5:piecei%dee", cur);
                unsigned char rp[128];
                uint32_t rl = htonl((uint32_t)(2 + n));
                memcpy(rp, &rl, 4);
                rp[4] = 20;
                rp[5] = (unsigned char)peer_ext;
                memcpy(rp + 6, req, (size_t)n);
                if (g_verbose) logf_("metadata: прошу кусок %d у ext %d (%d байт)", cur, peer_ext, n);
                if (send_all(fd, rp, (size_t)(6 + n))) break;
                last_req = now_ms();
            }
        } else if (meta && (ext == 1 || (peer_ext > 0 && ext == peer_ext))) {
            bc_t d = c;
            if (bc_skip(&d)) continue;
            long long piece = -1;
            if (bc_get(&c, "piece", &v) == 0) piece = bc_int(&v);
            if (piece < 0 || piece >= nchunks) continue;
            long long off = piece * 16384;
            long long len = size - off;
            if (len > 16384) len = 16384;
            if (d.e != d.p && (long long)(d.e - d.p) < len) continue;
            memcpy(meta + off, d.p, (size_t)len);
            if (!got[piece]) { got[piece] = 1; ngot++; }
            if (ngot == nchunks) break;
            /* просим следующий недостающий кусок */
            cur = -1;
            for (int i = 0; i < nchunks; i++) if (!got[i]) { cur = i; break; }
            if (cur < 0) break;
            char req[96];
            int n2 = snprintf(req, sizeof req, "d8:msg_typei0e5:piecei%dee", cur);
            unsigned char rp[128];
            uint32_t rl = htonl((uint32_t)(2 + n2));
            memcpy(rp, &rl, 4);
            rp[4] = 20;
            rp[5] = (unsigned char)peer_ext;
            memcpy(rp + 6, req, (size_t)n2);
            if (send_all(fd, rp, (size_t)(6 + n2))) break;
            last_req = now_ms();
        }
    }
    close(fd);
    if (!meta || ngot != nchunks) { free(meta); free(got); return -1; }

    unsigned char h[20];
    sha1_t sh;
    sha1_init(&sh);
    sha1_update(&sh, meta, (size_t)size);
    sha1_final(&sh, h);
    if (memcmp(h, T.ih, 20)) {
        logf_("metadata: SHA1 не сошёлся с info hash");
        free(meta);
        free(got);
        return -1;
    }
    bc_t info = { meta, meta + size };
    pthread_mutex_lock(&g_metadata_commit_m);
    int rc = g_metadata_ready ? 0 : parse_info(info, meta, (long)size, &T);
    if (rc == 0) g_metadata_ready = 1;
    pthread_mutex_unlock(&g_metadata_commit_m);
    if (rc == 0) meta_cache_save(meta, size);
    free(meta);
    free(got);
    return rc;
}

static int metadata_from_peer(const char *ip, int port) {
    t_need_enc = 0;
    int rc = metadata_try(ip, port, 0);
    if (rc != 0 && t_need_enc && !metadata_ready()) rc = metadata_try(ip, port, 1);
    t_crypt_fd = -1;
    t_mse.rc4 = 0;
    return rc;
}

/* перебор пиров из трекеров, пока не получим метаданные */
static void dht_cb(void *ud, const char *ip, int port) {
    (void)ud;
    cand_add(ip, port);
}

typedef struct { tracker_t tracker; int first; } announce_job_t;
static void *announce_job(void *arg) {
    announce_job_t *j = arg;
    if (j->tracker.udp) tracker_udp(j->tracker.url, j->first);
    else tracker_http(j->tracker.url, j->first);
    return NULL;
}

/* Announce at most ten trackers at once. Tracker timeouts are short, so one
   dead announce URL no longer delays all the useful ones behind it. */
static void announce_metadata_trackers(void) {
    for (int base = 0; base < T.ntrk && !g_stop; base += 10) {
        int n = T.ntrk - base;
        if (n > 10) n = 10;
        announce_job_t jobs[10]; pthread_t threads[10]; int started[10] = {0};
        for (int i = 0; i < n; i++) {
            jobs[i].tracker = T.trk[base + i]; jobs[i].first = base == 0;
            started[i] = pthread_create(&threads[i], NULL, announce_job, &jobs[i]) == 0;
            if (!started[i]) announce_job(&jobs[i]);
        }
        for (int i = 0; i < n; i++) if (started[i]) pthread_join(threads[i], NULL);
        if (cand_count() > 0) break;
    }
}

typedef struct { char ip[64]; int port, result; } metadata_job_t;
static void *metadata_job(void *arg) {
    metadata_job_t *j = arg;
    if (g_verbose) logf_("metadata: проверяю %s:%d", j->ip, j->port);
    j->result = metadata_from_peer(j->ip, j->port);
    if (j->result == 0) logf_("metadata: готово через %s:%d", j->ip, j->port);
    else if (g_verbose) logf_("metadata: пир %s:%d не подошёл", j->ip, j->port);
    return NULL;
}

static int metadata_fetch(void) {
    if (meta_cache_load() == 0) return 0;
    logf_("magnet: метаданных нет, спрашиваем у пиров");
    announce_metadata_trackers();
    int peers = cand_count();
    logf_("метаданные: трекеры дали %d пиров", peers);
    if (!peers && !g_stop) {
        logf_("метаданные: проверяю DHT (до 5 с)");
        int f = dht_get_peers(T.ih, dht_cb, NULL, 5000, g_verbose);
        peers = cand_count();
        logf_("DHT: найдено %d пиров, всего %d", f, peers);
    }
    /* перебираем ВСЕХ кандидатов, не первые 64: у мёртвых раздач живых пиров единицы.
     * Несколько кругов до дедлайна; между кругами снова трекеры и DHT. */
    long long md_deadline = now_ms() + 35000;
    for (int round = 0; round < 4 && !g_stop && !metadata_ready() && now_ms() < md_deadline; round++) {
        if (round > 0) {
            announce_metadata_trackers();
            if (!g_stop) dht_get_peers(T.ih, dht_cb, NULL, 5000, g_verbose);
        }
        int total = cand_count();
        for (int base = 0; base < total && !g_stop && !metadata_ready() && now_ms() < md_deadline; base += 24) {
            int limit = total - base;
            if (limit > 24) limit = 24;
            metadata_job_t jobs[24]; pthread_t threads[24]; int started[24] = {0};
            if (g_verbose || base == 0) logf_("metadata: круг %d, пиры %d-%d из %d", round + 1, base + 1, base + limit, total);
            for (int i = 0; i < limit; i++) {
                int idx = base + i;
                pthread_mutex_lock(&g_cand_m);
                snprintf(jobs[i].ip, sizeof jobs[i].ip, "%s", g_cand[idx].ip);
                jobs[i].port = g_cand[idx].port;
                pthread_mutex_unlock(&g_cand_m);
                jobs[i].result = -1;
                started[i] = pthread_create(&threads[i], NULL, metadata_job, &jobs[i]) == 0;
                if (!started[i]) metadata_job(&jobs[i]);
            }
            for (int i = 0; i < limit; i++) if (started[i]) pthread_join(threads[i], NULL);
            if (metadata_ready()) return 0;
        }
    }
    logf_("metadata: не удалось получить info; пиров %d, трекеров %d", peers, T.ntrk);
    return -1;
}


/* ------------------------------------------------------------ индексатор */

static void pct_encode(const unsigned char *in, int n, char *out);
static const char *indexer_base(void);
static const char *json_field(const char *obj, const char *key);

typedef struct {
    char title[300];
    char name[220];         /* clean, localized title from JacRed */
    char original[220];
    char magnet[900];
    char tracker[40];
    long long size;
    long long seeds;
    long long leechers;
    int quality;
    int year;
    int hdr;
    char codec[8];          /* "x264" / "h265" / "av1" / "?" */
} jres_t;

static const char *json_ws(const char *p) {
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    return p;
}

static const char *json_skip(const char *p) {
    p = json_ws(p);
    if (*p == '"') {
        p++;
        while (*p && *p != '"') { if (*p == '\\' && p[1]) p++; p++; }
        return *p ? p + 1 : p;
    }
    if (*p == '{' || *p == '[') {
        char open = *p, close = (open == '{') ? '}' : ']';
        int depth = 0;
        while (*p) {
            if (*p == '"') { p = json_skip(p); continue; }
            if (*p == open) depth++;
            else if (*p == close) { depth--; if (!depth) return p + 1; }
            p++;
        }
        return p;
    }
    while (*p && *p != ',' && *p != '}' && *p != ']') p++;
    return p;
}

static unsigned hex4(const char *p) {
    unsigned v = 0;
    for (int i = 0; i < 4; i++) {
        int c = p[i];
        v <<= 4;
        if (c >= '0' && c <= '9') v |= (unsigned)(c - '0');
        else if (c >= 'a' && c <= 'f') v |= (unsigned)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') v |= (unsigned)(c - 'A' + 10);
    }
    return v;
}

static size_t utf8_put(unsigned cp, char *out) {
    if (cp < 0x80) { out[0] = (char)cp; return 1; }
    if (cp < 0x800) {
        out[0] = (char)(0xC0 | (cp >> 6));
        out[1] = (char)(0x80 | (cp & 0x3F));
        return 2;
    }
    if (cp < 0x10000) {
        out[0] = (char)(0xE0 | (cp >> 12));
        out[1] = (char)(0x80 | ((cp >> 6) & 0x3F));
        out[2] = (char)(0x80 | (cp & 0x3F));
        return 3;
    }
    out[0] = (char)(0xF0 | (cp >> 18));
    out[1] = (char)(0x80 | ((cp >> 12) & 0x3F));
    out[2] = (char)(0x80 | ((cp >> 6) & 0x3F));
    out[3] = (char)(0x80 | (cp & 0x3F));
    return 4;
}

/* строка JSON -> UTF-8, с раскодированием \uXXXX (включая суррогатные пары) */
static int json_str(const char *p, char *out, size_t cap) {
    p = json_ws(p);
    if (*p != '"') return -1;
    p++;
    size_t o = 0;
    while (*p && *p != '"') {
        if (*p == '\\' && p[1]) {
            p++;
            char ch = *p++;
            if (ch == 'n' || ch == 'r' || ch == 't') out[o++] = ' ';
            else if (ch == 'u' && strlen(p) >= 4) {
                unsigned cp = hex4(p);
                p += 4;
                if (cp >= 0xD800 && cp <= 0xDBFF && p[0] == '\\' && p[1] == 'u') {
                    unsigned lo = hex4(p + 2);
                    if (lo >= 0xDC00 && lo <= 0xDFFF) {
                        cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                        p += 6;
                    }
                }
                if (o + 4 < cap) o += utf8_put(cp, out + o);
            } else if (ch == 'b' || ch == 'f') {
                /* управляющие символы — выкидываем */
            } else {
                out[o++] = ch;
            }
        } else {
            out[o++] = *p++;
        }
        if (o + 5 >= cap) break;
    }
    out[o] = 0;
    return 0;
}

static int codec_of(const char *s) {
    char low[400];
    size_t n = strlen(s), o = 0;
    for (size_t i = 0; i < n && o + 1 < sizeof low; i++) low[o++] = (char)((s[i] >= 'A' && s[i] <= 'Z') ? s[i] + 32 : s[i]);
    low[o] = 0;
    if (strstr(low, "hevc") || strstr(low, "x265") || strstr(low, "h.265") || strstr(low, "h265")) return 2;
    if (strstr(low, "av1") || strstr(low, "vp9")) return 3;
    if (strstr(low, "x264") || strstr(low, "h.264") || strstr(low, "h264") || strstr(low, "avc")) return 1;
    return 0;   /* неизвестно */
}

static int source_quality(int reported, const char *title) {
    if (strcasestr(title, "uhd") || strcasestr(title, "4k") || strcasestr(title, "8k"))
        return reported > 2160 ? reported : 2160;
    for (const char *p = title; *p; p++) {
        if (*p < '0' || *p > '9') continue;
        char *end;
        long value = strtol(p, &end, 10);
        if (value >= 120 && value <= 8640 && (*end == 'p' || *end == 'P' || *end == 'i' || *end == 'I')
            && !(end[1] >= '0' && end[1] <= '9') && value > reported) reported = (int)value;
        p = end - 1;
    }
    return reported;
}

static int codec_ok(int c, int allow_unknown) {
    if (c == 1) return 1;
    if (c == 0) return allow_unknown;
    return 0;
}

static int source_more_seeds(const void *a, const void *b);

/* разбор ответа jacred: массив объектов */
static int json_parse_results(const char *js, jres_t *out, int max, int *total) {
    const char *p = json_ws(js);
    if (*p != '[') return -1;
    p++;
    int n = 0;
    *total = 0;
    while (*p) {
        p = json_ws(p);
        if (*p == ']') return n;
        if (*p != '{') return -1;
        jres_t r;
        memset(&r, 0, sizeof r);
        const char *q = p + 1;
        while (*q) {
            q = json_ws(q);
            if (*q == '}') { q++; break; }
            char key[48];
            if (json_str(q, key, sizeof key)) break;
            const char *colon = strchr(q, ':');
            if (!colon) break;
            const char *v = json_ws(colon + 1);
            if (!strcmp(key, "title")) json_str(v, r.title, sizeof r.title);
            else if (!strcmp(key, "name")) json_str(v, r.name, sizeof r.name);
            else if (!strcmp(key, "originalname")) json_str(v, r.original, sizeof r.original);
            else if (!strcmp(key, "magnet")) json_str(v, r.magnet, sizeof r.magnet);
            else if (!strcmp(key, "tracker")) json_str(v, r.tracker, sizeof r.tracker);
            else if (!strcmp(key, "size")) r.size = atoll(v);
            else if (!strcmp(key, "quality")) r.quality = atoi(v);
            else if (!strcmp(key, "relased")) r.year = atoi(v);
        else if (!strcmp(key, "sid")) r.seeds = atoll(v);
        else if (!strcmp(key, "pir")) r.leechers = atoll(v);
            else if (!strcmp(key, "videotype")) {
                char vt[16];
                if (json_str(v, vt, sizeof vt) == 0) r.hdr = !strcmp(vt, "hdr");
            }
            q = json_skip(v);
            if (*q == ',') q++;
        }
        p = q;
        (*total)++;
        if (r.magnet[0] && r.title[0]) {
            r.quality = source_quality(r.quality, r.title);
            int c = codec_of(r.title);
            snprintf(r.codec, sizeof r.codec, "%s", c == 1 ? "x264" : c == 2 ? "h265" : c == 3 ? "av1" : "?");
            if (n < max) out[n++] = r;
        }
        if (*p == ',') p++;
    }
    return -1;
}

/* ищем и фильтруем по железу очков: <=1080p, H.264 */

/* ------------------------------------------------------------- кэш каталога
 *
 * Индексатор отдаёт 700–950 КБ JSON на каждый запрос и не умеет ни ETag, ни
 * пагинацию, поэтому держим готовый (уже отфильтрованный) список на диске:
 * открытие страницы — чтение 10–20 КБ вместо мегабайта и разбора 900 записей.
 * «Умность»: у каждой записи есть отпечаток содержимого; при обновлении
 * сравниваем отпечаток и, если ничего не поменялось, файл не перезаписываем.
 */

static unsigned long long fp_jres(const jres_t *r, int n) {
    unsigned long long h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        const char *fields[] = { r[i].magnet, r[i].title, r[i].name, r[i].original, r[i].tracker, r[i].codec };
        for (size_t j = 0; j < sizeof fields / sizeof fields[0]; j++) {
            for (const char *p = fields[j]; *p; p++) {
                h ^= (unsigned char)*p;
                h *= 1099511628211ULL;
            }
            h *= 1099511628211ULL;
        }
        const long long numbers[] = { r[i].size, r[i].quality, r[i].year, r[i].hdr, r[i].seeds, r[i].leechers };
        for (size_t j = 0; j < sizeof numbers / sizeof numbers[0]; j++) {
            h ^= (unsigned long long)numbers[j];
            h *= 1099511628211ULL;
        }
    }
    return h;
}

static void cache_dir(char *out, size_t cap) {
    if (!access("/usrdata/xtorr", W_OK)) { snprintf(out, cap, "/usrdata/xtorr/cache"); return; }
    mkdir("/usrdata/xtorr", 0755);
    if (!access("/usrdata/xtorr", W_OK)) { snprintf(out, cap, "/usrdata/xtorr/cache"); return; }
    const char *home = getenv("HOME");
    if (!home) home = "/tmp";
    snprintf(out, cap, "%s/.xtorr", home);
    mkdir(out, 0755);
    strncat(out, "/cache", cap - strlen(out) - 1);
}

static void cache_path(const char *query, char *out, size_t cap) {
    char dir[200];
    cache_dir(dir, sizeof dir);
    mkdir(dir, 0755);
    unsigned long long h = 1469598103934665603ULL;
    for (const char *s = query; *s; s++) { h ^= (unsigned char)*s; h *= 1099511628211ULL; }
    snprintf(out, cap, "%s/%016llx.tsv", dir, h);
}

#define CACHE_SOFT 3600

/* вернуть число записей из кэша; age_s > 0 — возраст файла */
static int cache_load(const char *query, jres_t *res, int max, long long *age_s) {
    char path[320];
    cache_path(query, path, sizeof path);
    FILE *f = fopen(path, "r");
    if (!f) return -1;
    struct stat st;
    if (fstat(fileno(f), &st) == 0) *age_s = (long long)time(NULL) - (long long)st.st_mtime;
    /* При неверных часах показываем кэш и запрашиваем фоновое обновление. */
    if (*age_s < -60 || *age_s > 30LL * 86400) {
        *age_s = CACHE_SOFT + 1;
    }
    char line[1900];
    if (!fgets(line, sizeof line, f)) { fclose(f); return -1; }
    int version = 0;
    if (sscanf(line, "#xtorr%d", &version) != 1 || version < 1 || version > 5) {
        fclose(f);
        return -1;
    }
    if (version < 5) *age_s = CACHE_SOFT + 1; /* refresh old rows with leechers */
    int n = 0;
    while (n < max && fgets(line, sizeof line, f)) {
        jres_t *r = &res[n];
        memset(r, 0, sizeof *r);
        r->leechers = -1;
        char *p = line;
        char *tab = strchr(p, '\t');
        if (!tab) break;
        *tab++ = 0;
        r->quality = atoi(p);
        p = tab;
        tab = strchr(p, '\t');
        if (!tab) break;
        *tab++ = 0;
        r->size = atoll(p);
        p = tab;
        tab = strchr(p, '\t');
        if (!tab) break;
        *tab++ = 0;
        snprintf(r->tracker, sizeof r->tracker, "%s", p);
        p = tab;
        tab = strchr(p, '\t');
        if (!tab) break;
        *tab++ = 0;
        snprintf(r->codec, sizeof r->codec, "%s", p);
        p = tab;
        tab = strchr(p, '\t');
        if (!tab) break;
        *tab++ = 0;
        if (version >= 3) {
            r->year = atoi(p);
            p = tab;
            tab = strchr(p, '\t');
            if (!tab) break;
            *tab++ = 0;
            r->hdr = atoi(p);
            p = tab;
            tab = strchr(p, '\t');
            if (!tab) break;
            *tab++ = 0;
        }
        if (version >= 2) {
            r->seeds = atoll(p);
            p = tab;
            tab = strchr(p, '\t');
            if (!tab) break;
            *tab++ = 0;
            if (version >= 5) {
                r->leechers = atoll(p);
                p = tab;
                tab = strchr(p, '\t');
                if (!tab) break;
                *tab++ = 0;
            }
            snprintf(r->name, sizeof r->name, "%s", p);
            p = tab;
            tab = strchr(p, '\t');
            if (!tab) break;
            *tab++ = 0;
        }
        if (version >= 4) {
            snprintf(r->original, sizeof r->original, "%s", p);
            p = tab;
            tab = strchr(p, '\t');
            if (!tab) break;
            *tab++ = 0;
        }
        snprintf(r->title, sizeof r->title, "%s", p);
        r->quality = source_quality(r->quality, r->title);
        if (!r->year) {
            const char *year = strchr(r->title, '(');
            if (year && year[1] >= '0' && year[1] <= '9') {
                char *end;
                long parsed = strtol(year + 1, &end, 10);
                if (end - (year + 1) == 4 && *end == ')' && parsed >= 1900 && parsed <= 2100)
                    r->year = (int)parsed;
            }
        }
        p = tab;
        p[strcspn(p, "\r\n")] = 0;
        snprintf(r->magnet, sizeof r->magnet, "%s", p);
        n++;
    }
    fclose(f);
    return n;
}

static void cache_store(const char *query, const jres_t *r, int n) {
    char path[320], tmp[340];
    cache_path(query, path, sizeof path);
    snprintf(tmp, sizeof tmp, "%s.tmp.XXXXXX", path);
    int fd = mkstemp(tmp);
    if (fd < 0) return;
    FILE *f = fdopen(fd, "w");
    if (!f) { close(fd); unlink(tmp); return; }
    fprintf(f, "#xtorr5\t%016llx\t%d\n", fp_jres(r, n), n);
    for (int i = 0; i < n; i++)
        fprintf(f, "%d\t%lld\t%s\t%s\t%d\t%d\t%lld\t%lld\t%s\t%s\t%s\t%s\n", r[i].quality, r[i].size,
                r[i].tracker, r[i].codec, r[i].year, r[i].hdr, r[i].seeds, r[i].leechers, r[i].name[0] ? r[i].name : r[i].title,
                r[i].original, r[i].title, r[i].magnet);
    int failed = ferror(f);
    if (fclose(f) != 0 || failed || rename(tmp, path) != 0) unlink(tmp);
}

/* возраст кэша, после которого начинаем обновлять в фоне */


static int indexer_fetch_one(const char *base, const char *query, jres_t *res, int max, int *total, int verbose, int timeout_ms) {
    char enc[1200], url[1600];
    pct_encode((const unsigned char *)query, (int)strlen(query), enc);
    snprintf(url, sizeof url, "%s/api/v1.0/torrents?search=%s", base, enc);

    static _Thread_local char body[4 << 20];
    int n = tls_https_get(url, body, sizeof body, timeout_ms > 0 ? timeout_ms : g_net_timeout, verbose);
    if (n <= 0) {
        logf_("индексатор: запрос не удался (%s)", url);
        return -1;
    }
    int out = json_parse_results(body, res, max, total);
    if (out < 0) logf_("индексатор: неверный ответ (%s)", url);
    return out;
}

static void indexer_save_active(const char *base) {
    mkdir("/usrdata/xtorr", 0755);
    FILE *f = fopen("/usrdata/xtorr/indexer.active.tmp", "w");
    if (!f) return;
    fprintf(f, "%s\n", base);
    if (fclose(f) == 0) rename("/usrdata/xtorr/indexer.active.tmp", "/usrdata/xtorr/indexer.active");
}

/* Последнее рабочее зеркало проверяется первым. Перебор включается только при ошибке. */
static int indexer_fetch(const char *query, jres_t *res, int max, int *total, int verbose) {
    static const char *fallback[] = {
        "https://jr.maxvol.pro", "https://jac.black", "https://jacred.su",
        "https://jac.red", "https://lampa.app", "https://jacred.freebie.tom.ru", "https://jac-red.ru"
    };
    char candidates[10][256];
    int count = 0;
    const char *primary = indexer_base();
    if (primary && *primary) snprintf(candidates[count++], sizeof candidates[0], "%s", primary);
    FILE *f = fopen("/usrdata/xtorr/indexer.active", "r");
    if (f) {
        char line[256];
        if (fgets(line, sizeof line, f)) {
            line[strcspn(line, "\r\n")] = 0;
            int dup = 0; for (int i = 0; i < count; i++) if (!strcmp(candidates[i], line)) dup = 1;
            if (*line && !dup && count < 10) snprintf(candidates[count++], sizeof candidates[0], "%s", line);
        }
        fclose(f);
    }
    f = fopen("/usrdata/xtorr/indexer-list.txt", "r");
    if (f) {
        char line[256];
        while (count < 10 && fgets(line, sizeof line, f)) {
            line[strcspn(line, "\r\n")] = 0;
            int dup = 0; for (int i = 0; i < count; i++) if (!strcmp(candidates[i], line)) dup = 1;
            if (*line && !dup) snprintf(candidates[count++], sizeof candidates[0], "%s", line);
        }
        fclose(f);
    }
    for (size_t j = 0; j < sizeof fallback / sizeof fallback[0] && count < 10; j++) {
        int dup = 0; for (int i = 0; i < count; i++) if (!strcmp(candidates[i], fallback[j])) dup = 1;
        if (!dup) snprintf(candidates[count++], sizeof candidates[0], "%s", fallback[j]);
    }
    for (int i = 0; i < count; i++) {
        int n = indexer_fetch_one(candidates[i], query, res, max, total, verbose, 0);
        if (n >= 0) {
            indexer_save_active(candidates[i]);
            if (i) logf_("индексатор: переключился на %s", candidates[i]);
            return n;
        }
    }
    return -1;
}

typedef struct { const char *base; int alive; } indexer_probe_t;
static void *indexer_probe_worker(void *arg) {
    indexer_probe_t *p = arg;
    jres_t sample[2]; int total = 0;
    int n = indexer_fetch_one(p->base, "matrix", sample, 2, &total, 0, 3500);
    p->alive = n >= 0 && total > 0;
    return NULL;
}

/* Rare, low-cost background health check: at most three concurrent requests. */
static void *indexer_health_daemon(void *unused) {
    (void)unused;
    static const char *servers[] = {
        "https://jr.maxvol.pro", "https://jac.black", "https://jacred.su",
        "https://jac.red", "https://lampa.app", "https://jacred.freebie.tom.ru", "https://jac-red.ru"
    };
    sleep(20);
    for (;;) {
        /* Refresh the community list only from this background thread. Keep the
           last good file on disk if the network is down. */
        char community[65536];
        if (tls_https_get("https://raw.githubusercontent.com/Steklorez/JacCollector/main/sources.json",
                          community, sizeof community, 6000, 0) > 0) {
            const char *arr = json_field(json_ws(community), "sources");
            if (arr && *arr == '[') {
                char tmp_path[] = "/usrdata/xtorr/indexer-list.tmp.XXXXXX";
                mkdir("/usrdata/xtorr", 0755);
                int fd = mkstemp(tmp_path);
                if (fd >= 0) {
                    FILE *out = fdopen(fd, "w"); int wrote = 0;
                    const char *p = arr + 1;
                    while (out && *p && *p != ']') {
                        p = json_ws(p);
                        if (*p == ',') { p++; continue; }
                        if (*p != '{') break;
                        const char *u = json_field(p, "url"); char url[256];
                        if (u && json_str(u, url, sizeof url) == 0 && !strncmp(url, "https://", 8)) {
                            size_t un = strlen(url); while (un > 8 && url[un - 1] == '/') url[--un] = 0;
                            fprintf(out, "%s\n", url); wrote++;
                        }
                        p = json_skip(p);
                    }
                    if (out) {
                        if (fclose(out) == 0 && wrote > 0) rename(tmp_path, "/usrdata/xtorr/indexer-list.txt");
                        else unlink(tmp_path);
                    } else { close(fd); unlink(tmp_path); }
                }
            }
        }
        indexer_probe_t p[3]; pthread_t th[3];
        for (size_t i = 0; i < sizeof servers / sizeof servers[0]; i += 3) {
            int n = (int)(sizeof servers / sizeof servers[0] - i);
            if (n > 3) n = 3;
            int started[3] = {0, 0, 0};
            for (int j = 0; j < n; j++) { p[j].base = servers[i + (size_t)j]; p[j].alive = 0; started[j] = pthread_create(&th[j], NULL, indexer_probe_worker, &p[j]) == 0; }
            for (int j = 0; j < n; j++) if (started[j]) pthread_join(th[j], NULL);
            for (int j = 0; j < n; j++) if (p[j].alive) {
                /* Only seed the active cache when it has no prior working choice. */
                if (access("/usrdata/xtorr/indexer.active", F_OK) != 0) indexer_save_active(p[j].base);
            }
            sleep(1);
        }
        sleep(6 * 3600);
    }
    return NULL;
}

/* --------------------------------------------------------------- трекеры */

static void pct_encode(const unsigned char *in, int n, char *out) {
    static const char *hx = "0123456789ABCDEF";
    int o = 0;
    for (int i = 0; i < n; i++) {
        unsigned char c = in[i];
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
            c == '-' || c == '_' || c == '.' || c == '~') {
            out[o++] = (char)c;
        } else {
            out[o++] = '%';
            out[o++] = hx[c >> 4];
            out[o++] = hx[c & 15];
        }
    }
    out[o] = 0;
}

static void parse_compact(const unsigned char *p, int n, int v6) {
    if (v6) {
        for (int i = 0; i + 18 <= n; i += 18) {
            char ip[64];
            if (inet_ntop(AF_INET6, p + i, ip, sizeof ip))
                cand_add(ip, (p[i + 16] << 8) | p[i + 17]);
        }
    } else {
        for (int i = 0; i + 6 <= n; i += 6) {
            char ip[32];
            snprintf(ip, sizeof ip, "%u.%u.%u.%u", p[i], p[i + 1], p[i + 2], p[i + 3]);
            cand_add(ip, (p[i + 4] << 8) | p[i + 5]);
        }
    }
}

static int tracker_http(const char *url, int first) {
    char ih[128], pid[128];
    pct_encode(T.ih, 20, ih);
    pct_encode((const unsigned char *)T.peer_id, 20, pid);
    /* Host и путь: трекер может быть не на 80 порту, поэтому собираем вручную, т.к. трекер может быть не на 80 порту */
    const char *host = strstr(url, "://");
    host = host ? host + 3 : url;
    char hosthdr[300];
    size_t hl = strcspn(host, "/");
    if (hl >= sizeof hosthdr) hl = sizeof hosthdr - 1;
    memcpy(hosthdr, host, hl);
    hosthdr[hl] = 0;

    char req2[1800];
    snprintf(req2, sizeof req2, "GET %s", host + hl);
    if (strlen(req2) <= 1) strcat(req2, "/");
    size_t l = strlen(req2);
    snprintf(req2 + l, sizeof req2 - l,
             "%sinfo_hash=%s&peer_id=%s&port=%d&uploaded=0&downloaded=%lld&left=%lld"
             "&compact=1&numwant=80&event=%s HTTP/1.0\r\nHost: %s\r\n"
             "User-Agent: xtorr/1.0\r\nConnection: close\r\n\r\n",
             strchr(req2, '?') ? "&" : "?", ih, pid, 6881,
             S.verified_bytes, T.tlen - S.verified_bytes > 0 ? T.tlen - S.verified_bytes : 1,
             first ? "started" : "", hosthdr);

    char hostonly[300];
    snprintf(hostonly, sizeof hostonly, "%s", hosthdr);
    char *colon = strrchr(hostonly, ':');
    int port = 80;
    if (colon) { *colon = 0; port = atoi(colon + 1); }

    int fd = tcp_connect(hostonly, port, 2500);
    if (fd < 0) {
        logf_("трекер HTTP: %s:%d недоступен", hostonly, port);
        return -1;
    }
    if (send_all(fd, req2, strlen(req2))) { close(fd); return -1; }

    static _Thread_local unsigned char rb[1 << 20];
    int n = 0;
    for (;;) {
        struct pollfd pf = { fd, POLLIN, 0 };
        if (poll(&pf, 1, 2000) <= 0) break;
        ssize_t r = recv(fd, rb + n, sizeof rb - 1 - (size_t)n, 0);
        if (r <= 0) break;
        n += (int)r;
        if (n > (int)sizeof rb - 2) break;
    }
    close(fd);
    rb[n] = 0;

    unsigned char *body = NULL;
    for (int i = 0; i + 3 < n; i++) {
        if (rb[i] == '\r' && rb[i + 1] == '\n' && rb[i + 2] == '\r' && rb[i + 3] == '\n') {
            body = rb + i + 4;
            break;
        }
    }
    if (!body) { logf_("трекер HTTP: %s:%d не вернул announce", hostonly, port); return -1; }
    bc_t c = { body, rb + n }, v;
    if (bc_get(&c, "failure reason", &v) == 0) {
        const unsigned char *s; long l2;
        if (bc_str(&v, &s, &l2) == 0) logf_("трекер отказал: %.*s", (int)l2, s);
        return -1;
    }
    int before = cand_count();
    if (bc_get(&c, "peers", &v) == 0) {
        const unsigned char *s;
        long l2;
        if (*v.p == 'd') {
            /* некомпактный список словарей — пропускаем */
        } else if (bc_str(&v, &s, &l2) == 0) {
            parse_compact(s, (int)l2, 0);
        }
    }
    if (bc_get(&c, "peers6", &v) == 0) {
        const unsigned char *s;
        long l2;
        if (bc_str(&v, &s, &l2) == 0) parse_compact(s, (int)l2, 1);
    }
    int after = cand_count();
    int added = after - before;
    logf_("трекер HTTP: %s:%d +%d пиров (всего %d)", hostonly, port, added, after);
    return added;
}

static int tracker_udp(const char *url, int first) {
    char hostp[300];
    snprintf(hostp, sizeof hostp, "%s", url + 6);   /* udp:// */
    char *slash = strchr(hostp, '/');
    if (slash) *slash = 0;
    char *colon = strrchr(hostp, ':');
    int port = 6969;
    if (colon) { *colon = 0; port = atoi(colon + 1); }

    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof hints);
    hints.ai_socktype = SOCK_DGRAM;
    hints.ai_family = AF_UNSPEC;
    if (getaddrinfo(hostp, NULL, &hints, &res) || !res) return -1;
    int fd = socket(res->ai_family, SOCK_DGRAM, 0);
    if (fd < 0) { freeaddrinfo(res); return -1; }
    if (res->ai_family == AF_INET6) ((struct sockaddr_in6 *)res->ai_addr)->sin6_port = htons((uint16_t)port);
    else ((struct sockaddr_in *)res->ai_addr)->sin_port = htons((uint16_t)port);

    unsigned char pkt[98];
    uint64_t conn = 0x41727101980ULL;
    uint32_t act = htonl(0), txid = htonl((uint32_t)(now_ms() & 0x7fffffff));
    memcpy(pkt, &conn, 8);
    memcpy(pkt + 8, &act, 4);
    memcpy(pkt + 12, &txid, 4);
    if (sendto(fd, pkt, 16, 0, res->ai_addr, res->ai_addrlen) < 0) {
        close(fd); freeaddrinfo(res); return -1;
    }
    struct pollfd pf = { fd, POLLIN, 0 };
    if (poll(&pf, 1, 1800) <= 0) { close(fd); freeaddrinfo(res); return -1; }
    unsigned char rsp[2048];
    socklen_t rl = sizeof rsp;
    ssize_t n = recvfrom(fd, rsp, sizeof rsp, 0, res->ai_addr, &rl);
    if (n < 16) { close(fd); freeaddrinfo(res); return -1; }
    uint32_t ract, rtx;
    memcpy(&ract, rsp, 4);
    memcpy(&rtx, rsp + 4, 4);
    if (ntohl(ract) != 0 || rtx != txid) { close(fd); freeaddrinfo(res); return -1; }
    uint64_t connid;
    memcpy(&connid, rsp + 8, 8);

    unsigned char a[98];
    int o = 0;
    memcpy(a + o, &connid, 8); o += 8;
    act = htonl(1);
    memcpy(a + o, &act, 4); o += 4;
    txid = htonl((uint32_t)(now_ms() & 0x7fffffff));
    memcpy(a + o, &txid, 4); o += 4;
    memcpy(a + o, T.ih, 20); o += 20;
    memcpy(a + o, T.peer_id, 20); o += 20;
    uint64_t z = 0;
    memcpy(a + o, &z, 8); o += 8;                    /* downloaded */
    long long leftv = T.tlen - S.verified_bytes;
    uint64_t left = (uint64_t)(leftv > 0 ? leftv : 1);   /* magnet: не притворяемся сидом */
    memcpy(a + o, &left, 8); o += 8;
    memcpy(a + o, &z, 8); o += 8;                    /* uploaded */
    uint32_t ev = htonl(first ? 2 : 0);
    memcpy(a + o, &ev, 4); o += 4;
    uint32_t key = htonl(0x5854);
    memcpy(a + o, &key, 4); o += 4;
    uint32_t nw = htonl(80);
    memcpy(a + o, &nw, 4); o += 4;
    uint16_t lp = htons(6881);
    memcpy(a + o, &lp, 2); o += 2;

    if (sendto(fd, a, (size_t)o, 0, res->ai_addr, res->ai_addrlen) < 0) {
        close(fd); freeaddrinfo(res); return -1;
    }
    if (poll(&pf, 1, 1800) <= 0) { close(fd); freeaddrinfo(res); return -1; }
    rl = sizeof rsp;
    n = recvfrom(fd, rsp, sizeof rsp, 0, res->ai_addr, &rl);
    close(fd);
    freeaddrinfo(res);
    if (n < 20) return -1;
    memcpy(&ract, rsp, 4);
    if (ntohl(ract) != 1) return -1;
    int before = cand_count();
    parse_compact(rsp + 20, (int)(n - 20), 0);
    int after = cand_count();
    logf_("трекер UDP: %s +%d пиров (всего %d)", hostp, after - before, after);
    return after - before;
}

static void *tracker_thread(void *arg) {
    (void)arg;
    int first = 1;
    while (!g_stop) {
        /* трекеры опрашиваем параллельно пачками: медленные не задерживают остальных */
        for (int base = 0; base < T.ntrk && !g_stop; base += 8) {
            int n = T.ntrk - base < 8 ? T.ntrk - base : 8;
            announce_job_t jobs[8]; pthread_t th[8]; int st[8] = {0};
            for (int i = 0; i < n; i++) {
                jobs[i].tracker = T.trk[base + i]; jobs[i].first = first;
                st[i] = pthread_create(&th[i], NULL, announce_job, &jobs[i]) == 0;
            }
            for (int i = 0; i < n; i++) if (st[i]) pthread_join(th[i], NULL);
        }
        first = 0;
        /* пиров мало — добираем из DHT */
        if (!g_stop && cand_count() < 150) {
            int f = dht_get_peers(T.ih, dht_cb, NULL, 6000, g_verbose);
            logf_("DHT: +%d пиров, всего %d", f, cand_count());
        }
        /* пока кандидатов мало — переспрашиваем чаще */
        int wait = cand_count() < 60 ? 30 : 120;
        for (int k = 0; k < wait && !g_stop; k++) usleep(1000000);
    }
    return NULL;
}


/* --------------------------------------------------- проверка кодека по данным */

/* ищем четыреcc в первых байтах потока: MP4 (avc1/hev1) и MKV (V_MPEG4/ISO/AVC) */
static int scan_codec(const unsigned char *b, long long n, int *hdr_bits) {
    static const char *avc[] = { "avc1", "avc3", "V_MPEG4/ISO/AVC", "H264", "x264", NULL };
    static const char *hev[] = { "hev1", "hvc1", "hvc2", "V_MPEGH/ISO/HEVC", "HEVC", NULL };
    for (int i = 0; avc[i]; i++) {
        if (memmem(b, (size_t)n, avc[i], strlen(avc[i]))) return 1;
    }
    for (int i = 0; hev[i]; i++) {
        if (memmem(b, (size_t)n, hev[i], strlen(hev[i]))) return 2;
    }
    if (hdr_bits) *hdr_bits = 0;
    return 0;
}

/* ждём первые n байт в кольце и смотрим кодек: 1 = H.264, 2 = HEVC, 0 = не поняли */
static int probe_codec(long long n, int timeout_ms) {
    if (n > S.flen) n = S.flen;
    if (n <= 0) return 0;
    unsigned char *sample = malloc((size_t)n);
    if (!sample) return 0;
    long long deadline = now_ms() + timeout_ms;
    int rc = 0;
    while (now_ms() < deadline && !g_stop) {
        pthread_mutex_lock(&S.m);
        int ready = store_read(0, sample, n) == 0;
        pthread_mutex_unlock(&S.m);
        if (ready) {
            rc = scan_codec(sample, n, NULL);
            break;
        }
        usleep(200000);
    }
    free(sample);
    return rc;
}

static _Atomic int g_probe_done;
static long long g_idle_exit = 600000;   /* 10 мин без запросов — выходим */
static _Atomic int g_probe_refused;

static int g_port = 8090;

static void *probe_thread(void *arg) {
    (void)arg;
    long long want = (1 << 20);
    if (want > S.memsize) want = S.memsize;
    logf_("проба кодека: жду первые %lld МБ", want >> 20);
    int c = probe_codec(want, 18000);
    if (c == 1) logf_("кодек: H.264 (avc) — очки это декодируют аппаратно");
    else if (c == 2) {
        logf_("кодек: HEVC/H.265 — аппаратный декодер очков его не тянет");
        if (g_strict) { logf_("--strict: отказываюсь"); g_probe_refused = 1; g_probe_done = 1; return NULL; }
    } else if (g_expect_h264) {
        /* MP4 с moov в конце: в первых мегабайтах нет avc1, но раздача помечена H.264 */
        logf_("кодек: в голове не видно (moov в конце), в названии H.264 — разрешаю");
    } else {
        logf_("кодек: не определился (moov в конце файла? разрешаю, если не --strict)");
        if (g_strict) { logf_("--strict: отказываюсь"); g_probe_refused = 1; g_probe_done = 1; return NULL; }
    }
    g_probe_done = 1;
    return NULL;
}

/* --------------------------------------------------------------- HTTP сервер */

/* Кусок ещё качается, но нужные блоки уже пришли: отдаём их сразу, не дожидаясь
   SHA1 всего куска. Плеер (ffmpeg) читает по 32 КБ, и на медленных раздачах
   ожидание целого 4-МБ куска — это ровно те таймауты, из-за которых чёрный экран. */
static int slot_partial_read(int p, long long in_piece, unsigned char *dst, long long len) {
    for (int i = 0; i < PIECESLOTS; i++) {
        slot_t *sl = &g_slots[i];
        if (sl->idx != p || !sl->data || !sl->got) continue;
        long long b0 = in_piece / BLK, b1 = (in_piece + len - 1) / BLK;
        if (b1 >= sl->nblk) return -1;
        for (long long b = b0; b <= b1; b++) if (!bit_has(sl->got, (int)b)) return -1;
        memcpy(dst, sl->data + in_piece, (size_t)len);
        return 0;
    }
    return -1;
}

static int store_wait_read(long long off, unsigned char *buf, long long len, int timeout_ms) {
    long long deadline = now_ms() + timeout_ms;
    while (!g_stop && now_ms() < deadline) {
        pthread_mutex_lock(&S.m);
        store_set_pos(&S, S.foff + off);
        if (store_read(off, buf, len) == 0) {
            pthread_mutex_unlock(&S.m);
            return 0;
        }
        struct timespec ts;
        clock_gettime(CLOCK_REALTIME, &ts);
        ts.tv_nsec += 200000000;
        if (ts.tv_nsec >= 1000000000) { ts.tv_sec++; ts.tv_nsec -= 1000000000; }
        pthread_cond_timedwait(&S.cv, &S.m, &ts);
        pthread_mutex_unlock(&S.m);
    }
    return -1;
}

static _Atomic long long g_last_req;

/* Read only complete headers. One deadline covers all fragments. */
static int read_http_header(int fd, char *buf, size_t cap, int timeout_ms) {
    long long deadline = now_ms() + timeout_ms;
    size_t n = 0;
    while (n + 1 < cap && !g_stop) {
        long long left = deadline - now_ms();
        if (left <= 0) break;
        struct pollfd p = { fd, POLLIN, 0 };
        int ready = poll(&p, 1, (int)left);
        if (ready < 0 && errno == EINTR) continue;
        if (ready <= 0) break;
        ssize_t r = recv(fd, buf + n, cap - n - 1, 0);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) break;
        size_t start = n > 3 ? n - 3 : 0;
        n += (size_t)r;
        buf[n] = 0;
        char *end = strstr(buf + start, "\r\n\r\n");
        if (end) { end[4] = 0; return 0; }
    }
    return -1;
}

static void *http_conn(void *arg) {
    int fd = (int)(intptr_t)arg;
    g_last_req = now_ms();
    char req[4096];
    if (read_http_header(fd, req, sizeof req, 5000) != 0) {
        close(fd);
        return NULL;
    }
    /* плеер подключается сразу, а проба кодека может идти ещё несколько секунд */
    /* Не ждём пробу кодека: она читает те же куски и на медленной раздаче
       съедает все 18 секунд до первого байта. Если проба успеет отказать —
       порвём отдачу ниже; если нет, плеер сам разберётся. */
    for (int w = 0; w < 15 && !g_probe_done && !g_stop; w++) usleep(100000);
    if (g_probe_refused) {
        const char *msg = "кодек не H.264 — очки это не декодируют\r\n";
        char h2[256];
        snprintf(h2, sizeof h2,
                 "HTTP/1.1 403 Forbidden\r\nContent-Type: text/plain; charset=utf-8\r\n"
                 "Content-Length: %zu\r\nConnection: close\r\n\r\n%s", strlen(msg), msg);
        send_all(fd, h2, strlen(h2));
        close(fd);
        return NULL;
    }
    int head = !strncmp(req, "HEAD ", 5);
    long long from = 0, to = S.flen - 1;
    const char *rg = strcasestr(req, "\r\nRange: bytes=");
    int partial = 0;
    if (rg) {
        rg += strlen("\r\nRange: bytes=");
        char *end;
        errno = 0;
        if (*rg == '-') {
            long long suffix = strtoll(rg + 1, &end, 10);
            if (errno || end == rg + 1 || suffix <= 0 || *end != '\r') from = S.flen;
            else from = suffix < S.flen ? S.flen - suffix : 0;
        } else {
            from = strtoll(rg, &end, 10);
            if (errno || end == rg || *end != '-' || from < 0) from = S.flen;
            else if (end[1] != '\r') {
                const char *last = end + 1;
                to = strtoll(last, &end, 10);
                if (errno || end == last || *end != '\r' || to < from) from = S.flen;
            }
        }
        if (to >= S.flen) to = S.flen - 1;
        partial = 1;
    }
    char hdr[512];
    if (from >= S.flen) {
        snprintf(hdr, sizeof hdr,
                 "HTTP/1.1 416 Range Not Satisfiable\r\nContent-Range: bytes */%lld\r\n"
                 "Content-Length: 0\r\nConnection: close\r\n\r\n", S.flen);
        send_all(fd, hdr, strlen(hdr));
        close(fd);
        return NULL;
    }
    if (partial) {
        snprintf(hdr, sizeof hdr,
                 "HTTP/1.1 206 Partial Content\r\nContent-Type: application/octet-stream\r\n"
                 "Accept-Ranges: bytes\r\nContent-Range: bytes %lld-%lld/%lld\r\n"
                 "Content-Length: %lld\r\nConnection: close\r\n\r\n",
                 from, to, S.flen, to - from + 1);
    } else {
        snprintf(hdr, sizeof hdr,
                 "HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\n"
                 "Accept-Ranges: bytes\r\nContent-Length: %lld\r\nConnection: close\r\n\r\n",
                 S.flen);
    }
    if (send_all(fd, hdr, strlen(hdr)) == 0 && !head) {
        unsigned char buf[32768];
        long long pos = from;
        while (pos <= to) {
            long long chunk = to - pos + 1;
            if (chunk > (long long)sizeof buf) chunk = (long long)sizeof buf;
            long long in_piece = (S.foff + pos) % S.plen;
            if (chunk > S.plen - in_piece) chunk = S.plen - in_piece;
            if (store_wait_read(pos, buf, chunk, 45000)) {
                if (g_verbose) logf_("http: таймаут на %lld", pos);
                break;
            }
            if (send_all(fd, buf, (size_t)chunk)) break;
            pos += chunk;
            if (g_max_mb && S.verified_bytes >= (long long)g_max_mb * 1024 * 1024) break;
        }
    }
    close(fd);
    return NULL;
}


/* На очках 244 МБ памяти: обычный 8-мегабайтный стек на каждый поток пира
   съедает адресное пространство и упирается в OOM. 128 КБ хватает с запасом. */
static int thread_small(void *(*fn)(void *), void *arg) {
    pthread_attr_t at;
    pthread_t th;
    if (pthread_attr_init(&at) != 0) return -1;
    pthread_attr_setstacksize(&at, 128 * 1024);
    int rc = pthread_create(&th, &at, fn, arg);
    pthread_attr_destroy(&at);
    if (rc == 0) pthread_detach(th);
    return rc;
}

static int http_listen(int port) {
    int ls = socket(AF_INET, SOCK_STREAM, 0);
    if (ls < 0) return -1;
    int one = 1;
    setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_port = htons((uint16_t)port);
    sa.sin_addr.s_addr = htonl(g_bind_addr);
    if (bind(ls, (struct sockaddr *)&sa, sizeof sa) < 0 || listen(ls, 8) < 0) {
        logf_("http: bind/listen %d: %s", port, strerror(errno));
        close(ls);
        return -1;
    }
    return ls;
}

static void *http_server(void *arg) {
    int ls = (int)(intptr_t)arg;
    int port = g_port;
    logf_("http: порт %d, поток http://169.254.1.1:%d/stream (и 127.0.0.1, если он есть)", port, port);
    if (!g_last_req) g_last_req = now_ms();
    while (!g_stop) {
        struct pollfd pf = { ls, POLLIN, 0 };
        int pr = poll(&pf, 1, 500);
        if (g_idle_exit && now_ms() - g_last_req > g_idle_exit) {
            logf_("http: простоя %lld с, закрываюсь", (now_ms() - g_last_req) / 1000);
            g_stop = 1;
            break;
        }
        if (pr <= 0) continue;
        int c = accept(ls, NULL, NULL);
        if (c < 0) continue;
        g_last_req = now_ms();
        if (thread_small(http_conn, (void *)(intptr_t)c) != 0)
            close(c);
    }
    close(ls);
    return NULL;
}

/* -------------------------------------------------------------------- main */

static void on_sig(int sig) { (void)sig; g_stop = 1; }

static void usage(void) {
    fprintf(stderr,
            "xtorr (--torrent FILE | --magnet URI) [--file N | --file-name STR] [--port 8090]\n"
            "      [--workdir DIR] [--window MB] [--peers N] [--max-mb N]\n"
            "      [--peer IP:PORT] [--bind-any] [--download [--out FILE]] [--verbose]\n"
            "      [--portal [--port 8120]] [--time-sync [URL]]\n"
            "\n"
            "  --time-sync  выставить часы по заголовку Date любого HTTPS-ответа\n"
            "               (у очков нет RTC, до появления интернета время уезжает)\n");
}



/* ---------------------------------------------------------- история просмотра
 *
 * Храним во внутренней памяти (/usrdata/xtorr/history.tsv), не больше 50
 * записей, ключ — info hash раздачи. Нужна для «продолжить с места» и
 * для подборки «Смотрели».
 */

#define HIST_MAX 50
#define HIST_PATH_DEF "/usrdata/xtorr/history.tsv"

typedef struct {
    char ih[48];          /* info hash, ключ записи */
    char title[280];
    char magnet[900];
    char codec[8];
    long long size;
    int quality;
    long long pos_ms, dur_ms;
    long long ts;         /* когда смотрели */
} hist_t;

static hist_t g_hist[HIST_MAX];
static int g_nhist;
static pthread_mutex_t g_hist_m = PTHREAD_MUTEX_INITIALIZER;
static char g_hist_path[256] = HIST_PATH_DEF;
static void hist_dir(void);
static _Thread_local char g_indexer[256];

static void magnet_ih(const char *magnet, char *out, size_t cap) {
    if (!cap) return;
    out[0] = 0;
    const char *p = strstr(magnet, "urn:btih:");
    if (!p || cap < 41) return;
    p += 9;
    size_t n = strcspn(p, "&");
    unsigned char hash[20];
    if (n == 32) {
        if (b32decode(p, (int)n, hash) != 0) return;
    } else if (n == 40) {
        for (int i = 0; i < 20; i++) {
            int hi = hexval2(p[i * 2]), lo = hexval2(p[i * 2 + 1]);
            if (hi < 0 || lo < 0) return;
            hash[i] = (unsigned char)(hi * 16 + lo);
        }
    } else {
        return;
    }
    static const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 20; i++) {
        out[i * 2] = hex[hash[i] >> 4];
        out[i * 2 + 1] = hex[hash[i] & 15];
    }
    out[40] = 0;
}

/* каталог под историю: /usrdata/xtorr на очках, иначе ~/.xtorr */
static void hist_dir(void) {
    if (!access("/usrdata/xtorr", W_OK)) { snprintf(g_hist_path, sizeof g_hist_path, "%s", HIST_PATH_DEF); return; }
    mkdir("/usrdata/xtorr", 0755);
    if (!access("/usrdata/xtorr", W_OK)) { snprintf(g_hist_path, sizeof g_hist_path, "%s", HIST_PATH_DEF); return; }
    const char *home = getenv("HOME");
    if (!home) home = "/tmp";
    snprintf(g_hist_path, sizeof g_hist_path, "%s/.xtorr", home);
    mkdir(g_hist_path, 0755);
    strncat(g_hist_path, "/history.tsv", sizeof g_hist_path - strlen(g_hist_path) - 1);
}

static void hist_save(void) {
    char tmp[sizeof g_hist_path + 8];
    snprintf(tmp, sizeof tmp, "%s.tmp", g_hist_path);
    FILE *f = fopen(tmp, "w");
    if (!f) { logf_("история: не пишется %s: %s", g_hist_path, strerror(errno)); return; }
    for (int i = 0; i < g_nhist; i++) {
        hist_t *h = &g_hist[i];
        fprintf(f, "%lld\t%lld\t%lld\t%d\t%lld\t%s\t%s\t%s\n", h->ts, h->pos_ms, h->dur_ms,
                h->quality, h->size, h->ih, h->title, h->magnet);
    }
    int failed = ferror(f);
    if (fclose(f) != 0 || failed || rename(tmp, g_hist_path) != 0) unlink(tmp);
}

static void hist_load(void) {
    FILE *f = fopen(g_hist_path, "r");
    if (!f) return;
    char line[2048];
    g_nhist = 0;
    while (g_nhist < HIST_MAX && fgets(line, sizeof line, f)) {
        hist_t *h = &g_hist[g_nhist];
        memset(h, 0, sizeof *h);
        int q = 0;
        long long sz = 0;
        char *ts = line, *pos = strchr(ts, '\t');
        if (!pos) continue;
        *pos++ = 0;
        char *dur = strchr(pos, '\t');
        if (!dur) continue;
        *dur++ = 0;
        char *qual = strchr(dur, '\t');
        if (!qual) continue;
        *qual++ = 0;
        char *siz = strchr(qual, '\t');
        if (!siz) continue;
        *siz++ = 0;
        char *ih = strchr(siz, '\t');
        if (!ih) continue;
        *ih++ = 0;
        char *ti = strchr(ih, '\t');
        if (!ti) continue;
        *ti++ = 0;
        char *mg = strchr(ti, '\t');
        if (!mg) continue;
        *mg++ = 0;
        mg[strcspn(mg, "\r\n")] = 0;
        h->ts = atoll(ts);
        h->pos_ms = atoll(pos);
        h->dur_ms = atoll(dur);
        q = atoi(qual);
        sz = atoll(siz);
        h->quality = q;
        h->size = sz;
        magnet_ih(mg, h->ih, sizeof h->ih);
        if (!h->ih[0]) continue;
        snprintf(h->title, sizeof h->title, "%s", ti);
        snprintf(h->magnet, sizeof h->magnet, "%s", mg);
        g_nhist++;
    }
    fclose(f);
    logf_("история: %d записей", g_nhist);
}

/* обновить/добавить запись; возвращает индекс */
static int hist_touch(const char *ih, const char *title, const char *magnet,
                      int quality, long long size, long long pos_ms, long long dur_ms) {
    int idx = -1;
    pthread_mutex_lock(&g_hist_m);
    for (int i = 0; i < g_nhist; i++)
        if (!strcmp(g_hist[i].ih, ih)) { idx = i; break; }
    if (idx < 0) {
        if (g_nhist < HIST_MAX) idx = g_nhist++;
        else {
            /* выкидываем самую старую */
            int oldest = 0;
            for (int i = 1; i < g_nhist; i++)
                if (g_hist[i].ts < g_hist[oldest].ts) oldest = i;
            idx = oldest;
        }
    }
    hist_t *h = &g_hist[idx];
    if (strcmp(h->ih, ih)) memset(h, 0, sizeof *h);
    snprintf(h->ih, sizeof h->ih, "%s", ih);
    snprintf(h->title, sizeof h->title, "%s", title);
    snprintf(h->magnet, sizeof h->magnet, "%s", magnet);
    for (char *p = h->title; *p; p++)
        if (*p == '\t' || *p == '\r' || *p == '\n') *p = ' ';
    h->quality = quality;
    h->size = size;
    if (pos_ms >= 0) h->pos_ms = pos_ms;
    if (dur_ms > 0) h->dur_ms = dur_ms;
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    h->ts = (long long)ts.tv_sec;
    /* свежие сверху */
    if (idx > 0) {
        hist_t tmp = g_hist[idx];
        for (int i = idx; i > 0; i--) g_hist[i] = g_hist[i - 1];
        g_hist[0] = tmp;
        idx = 0;
    }
    hist_save();
    pthread_mutex_unlock(&g_hist_m);
    return idx;
}

static int hist_index_of_ih(const char *ih) {
    for (int i = 0; i < g_nhist; i++)
        if (!strcmp(g_hist[i].ih, ih)) return i;
    return -1;
}

/* индекс выбранного сервера индексатора: /usrdata/xtorr/indexer.txt */
static const char *indexer_base(void) {
    g_indexer[0] = 0;
    const char *env = getenv("XTORR_INDEXER");
    if (env && *env) { snprintf(g_indexer, sizeof g_indexer, "%s", env); return g_indexer; }
    const char *active = "/usrdata/xtorr/indexer.active";
    FILE *af = fopen(active, "r");
    if (af) {
        char line[256] = "";
        if (fgets(line, sizeof line, af)) {
            line[strcspn(line, "\r\n")] = 0;
            if (line[0]) snprintf(g_indexer, sizeof g_indexer, "%s", line);
        }
        fclose(af);
    }
    const char *path = "/usrdata/xtorr/indexer.txt";
    FILE *f = fopen(path, "r");
    if (f) {
        char line[256] = "";
        if (fgets(line, sizeof line, f)) {
            line[strcspn(line, "\r\n")] = 0;
            if (line[0]) snprintf(g_indexer, sizeof g_indexer, "%s", line);
        }
        fclose(f);
    }
    if (!g_indexer[0]) snprintf(g_indexer, sizeof g_indexer, "%s", "https://jr.maxvol.pro");
    return g_indexer;
}


/* ---- обновление кэша в фоне: сеть не тормозит открытие страницы ---- */
static pthread_mutex_t g_ref_m = PTHREAD_MUTEX_INITIALIZER;
static char g_ref_q[8][256];
static long long g_ref_t[8];

static int ref_recently(const char *q) {
    int found = 0;
    pthread_mutex_lock(&g_ref_m);
    for (int i = 0; i < 8; i++)
        if (!strcmp(g_ref_q[i], q) && now_ms() - g_ref_t[i] < CACHE_SOFT * 1000LL) found = 1;
    pthread_mutex_unlock(&g_ref_m);
    return found;
}

static void ref_mark(const char *q) {
    int slot = 0;
    pthread_mutex_lock(&g_ref_m);
    for (int i = 0; i < 8; i++) if (g_ref_t[i] < g_ref_t[slot]) slot = i;
    snprintf(g_ref_q[slot], sizeof g_ref_q[slot], "%s", q);
    g_ref_t[slot] = now_ms();
    pthread_mutex_unlock(&g_ref_m);
}

static void *cache_refresh(void *arg) {
    char *q = arg;
    static jres_t fresh[256];
    static jres_t old[256];
    static pthread_mutex_t refresh = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&refresh);
    int total = 0;
    int n = indexer_fetch(q, fresh, 256, &total, 0);
    if (n >= 0) {
        long long age = 0;
        int on = cache_load(q, old, 256, &age);
        if (on == n && fp_jres(old, on) == fp_jres(fresh, n)) {
            char path[320];
            cache_path(q, path, sizeof path);
            utime(path, NULL);           /* ничего не изменилось — только свежесть */
        } else {
            cache_store(q, fresh, n);
            logf_("кэш: \"%s\" обновился (%d записей)", q, n);
        }
    }
    pthread_mutex_unlock(&refresh);
    free(q);
    return NULL;
}

static int indexer_search(const char *query, jres_t *res, int max, int *total,
                          int max_quality, int sdr_only, int allow_unknown, int verbose) {
    static jres_t cached[256];
    static pthread_mutex_t cm = PTHREAD_MUTEX_INITIALIZER;
    long long age = 0;
    pthread_mutex_lock(&cm);
    int cn = cache_load(query, cached, 256, &age);

    if (cn < 0) {
        cn = indexer_fetch(query, cached, 256, total, verbose);
        if (cn >= 0) cache_store(query, cached, cn);
    } else {
        *total = cn;
        if (age > CACHE_SOFT && !ref_recently(query)) {
            char *q = strdup(query);
            pthread_t th;
            if (q && pthread_create(&th, NULL, cache_refresh, q) == 0) {
                pthread_detach(th);
                ref_mark(query);
            } else {
                free(q);
            }
        }
        if (verbose) logf_("кэш: \"%s\" — %d записей, возраст %lld мин", query, cn, age / 60);
    }

    int out = 0;
    for (int i = 0; i < cn && out < max; i++) {
        if (cached[i].quality > max_quality) continue;
        if (sdr_only && cached[i].hdr) continue;
        if (!codec_ok(codec_of(cached[i].title), allow_unknown)) continue;
        res[out++] = cached[i];
    }
    pthread_mutex_unlock(&cm);
    return cn < 0 ? cn : out;
}

/* ------------------------------------------------------------------ portal */

#define CAT_MAX 240
typedef struct {
    char title[280], film[220], magnet[900], tracker[24], codec[8];
    long long size, seeds, leechers;
    int quality, year, group;
} cat_item_t;

typedef struct {
    int id, count, nfilms;
    cat_item_t items[CAT_MAX];
    struct { int first, count, quality; } films[CAT_MAX];
} catalogue_t;

static catalogue_t catalogues[6]; /* sections, active search and sources of the selected new movie */
#define NEW_MOVIE_MAX 50
typedef struct {
    char id[20], name[220], description[1300], released[11];
    int year;
    double popularity;
} new_movie_t;
static new_movie_t new_movies[NEW_MOVIE_MAX];
static int new_movie_count;
static int new_movie_sources_for = -1;
static int catalogue_id;
static cat_item_t test_sources[8];
static int test_count;
static char search_query[256];
static int g_stream_port;
static const char *g_argv0;
static pid_t g_worker;
static char g_portal_peer[64];

static void xml_esc(const char *in, char *out, size_t cap) {
    size_t o = 0;
    for (const char *p = in; *p && o + 8 < cap; p++) {
        const char *rep = NULL;
        switch (*p) {
        case '&': rep = "&amp;"; break;
        case '<': rep = "&lt;"; break;
        case '>': rep = "&gt;"; break;
        case '"': rep = "&quot;"; break;
        case '\'': rep = "&apos;"; break;
        default:
            if ((unsigned char)*p < 32 && *p != '\t' && *p != '\r' && *p != '\n') continue;
            out[o++] = *p;
            continue;
        }
        size_t n = strlen(rep);
        memcpy(out + o, rep, n);
        o += n;
    }
    out[o] = 0;
}

static int qs_get(const char *q, const char *key, char *out, size_t cap) {
    size_t kl = strlen(key);
    const char *p = q;
    while (p && *p) {
        if (!strncmp(p, key, kl) && p[kl] == '=') {
            const char *v = p + kl + 1;
            size_t n = strcspn(v, "& \r\n");
            url_decode(v, n, out, cap);
            return 1;
        }
        p = strchr(p, '&');
        if (p) p++;
    }
    return 0;
}

static const struct { const char *key; const char *title; const char *query; } SECTIONS[] = {
    { "trendy", "Новинки", NULL },
    { "movies", "Фильмы", "1080p" },
    { "recent", "Смотрели", NULL },
    { "series", "Сериалы", "1080p" },
};

/* один запрос на все разделы: индексатор отдаёт 340 записей по «1080p»,
 * дальше делим их по названию — вместо трёх походов в сеть на каждое открытие */
static int sec_match(int sec, const char *title) {
    char low[320];
    int j = 0;
    for (const char *s = title; *s && j < (int)sizeof low - 1; s++)
        low[j++] = (char)((*s >= 'A' && *s <= 'Z') ? *s + 32 : *s);
    low[j] = 0;
    switch (sec) {
    case 1: return (strstr(low, "bdrip") || strstr(low, "bdremux") || strstr(low, "web-dl") ||
                    strstr(low, "webrip") || strstr(low, "dvdrip")) ? 1 : 0;
    case 3: return (strstr(low, "сезон") || strstr(low, "сериал") || strstr(low, "s01") ||
                    strstr(low, "s02") || strstr(low, "s03")) ? 1 : 0;
    }
    return 1;
}

/* Часы: интернет на очках появляется позже загрузки, и время уезжает на год.
   Любой наш HTTPS-ответ несёт дату сервера — по ней и выставляем время. */
static int time_set_from(time_t srv, int quiet) {
    if (srv < 1600000000) return 0;         /* до 2020 — мусор */
    time_t now = time(NULL);
    long long d = (long long)srv - (long long)now;
    if (d > -120 && d < 120) return 0;      /* и так верно */
    struct timeval tv;
    tv.tv_sec = srv;
    tv.tv_usec = 0;
    if (settimeofday(&tv, NULL) != 0) return -1;
    if (!quiet) logf_("часы: подтянуты по серверу (%+lld с)", d);
    return 1;
}



static void catalogue_add(catalogue_t *cat, cat_item_t item) {
    int group = 0;
    for (; group < cat->nfilms; group++) {
        const cat_item_t *first = &cat->items[cat->films[group].first];
        if (item.year == first->year && !strcasecmp(item.film, first->film)) break;
    }
    if (group == cat->nfilms) {
        cat->films[group].first = cat->count;
        cat->nfilms++;
    }
    cat->films[group].count++;
    if (item.quality > cat->films[group].quality) cat->films[group].quality = item.quality;
    item.group = group;
    cat->items[cat->count++] = item;
}

static cat_item_t torrent_card(const jres_t *r) {
    cat_item_t item = { .quality = r->quality, .year = r->year, .size = r->size,
                        .seeds = r->seeds, .leechers = r->leechers };
    snprintf(item.title, sizeof item.title, "%s", r->title);
    snprintf(item.film, sizeof item.film, "%s", r->name[0] ? r->name : r->title);
    snprintf(item.magnet, sizeof item.magnet, "%s", r->magnet);
    snprintf(item.tracker, sizeof item.tracker, "%s", r->tracker);
    snprintf(item.codec, sizeof item.codec, "%s", r->codec);
    return item;
}

static int catalogue_load(catalogue_t *cat, const char *query, int section) {
    static jres_t results[256];
    int total = 0;
    int n = test_count ? 0 : indexer_search(query, results, 256, &total, 1080, 1, 1, 0);
    if (n < 0) return -1;
    qsort(results, (size_t)n, sizeof *results, source_more_seeds);
    memset(cat, 0, sizeof *cat);
    cat->id = ++catalogue_id;
    for (int i = 0; i < test_count; i++) catalogue_add(cat, test_sources[i]);
    for (int i = 0; i < n && cat->count < CAT_MAX; i++) {
        jres_t *r = &results[i];
        if (section >= 0 && !sec_match(section, r->title)) continue;
        catalogue_add(cat, torrent_card(r));
    }
    return 0;
}

static catalogue_t *catalogue_key(const char *key, char type, const char *suffix, int *index) {
    int id, used = 0;
    if (*key != type || sscanf(key + 1, "%8d.%3d%n", &id, index, &used) != 2 ||
        strcmp(key + 1 + used, suffix) || *index < 0) return NULL;
    for (size_t i = 0; i < sizeof catalogues / sizeof catalogues[0]; i++) {
        catalogue_t *cat = &catalogues[i];
        if (cat->id && cat->id == id && *index < (type == 'f' ? cat->nfilms : cat->count)) return cat;
    }
    return NULL;
}

static void worker_stop(void) {
    if (!g_worker) return;
    if (waitpid(g_worker, NULL, WNOHANG) == 0) {
        kill(g_worker, SIGTERM);
        for (int i = 0; i < 10; i++) {
            if (waitpid(g_worker, NULL, WNOHANG) != 0) { g_worker = 0; return; }
            usleep(20000);
        }
        kill(g_worker, SIGKILL);
        while (waitpid(g_worker, NULL, 0) < 0 && errno == EINTR) {}
    }
    g_worker = 0;
}

static int portal_disconnected(int fd) {
    char byte;
    ssize_t n = recv(fd, &byte, 1, MSG_PEEK | MSG_DONTWAIT);
    return n == 0 || (n < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR);
}


/* Воркер, оставшийся от прошлого запуска портала, продолжает держать порт
   потока. Новый не может забиндиться, worker_start сразу отдаёт 503, и плеер
   видит «нет совместимого потока» — при живом, казалось бы, портале. */
static void kill_stale_workers(void) {
    DIR *d = opendir("/proc");
    if (!d) return;
    struct dirent *e;
    int self = (int)getpid();
    while ((e = readdir(d))) {
        int pid = atoi(e->d_name);
        if (pid <= 0 || pid == self) continue;
        char path[64], buf[1024];
        snprintf(path, sizeof path, "/proc/%d/cmdline", pid);
        int fd = open(path, O_RDONLY);
        if (fd < 0) continue;
        int n = (int)read(fd, buf, sizeof buf - 1);
        close(fd);
        if (n <= 0) continue;
        buf[n] = 0;
        if (strstr(buf, "xtorr") && strstr(buf, "--magnet")) kill(pid, SIGKILL);
    }
    closedir(d);
}

static int worker_start(const char *magnet, int client, int expect_h264) {
    if (portal_disconnected(client)) return -1;
    worker_stop();
    kill_stale_workers();
    usleep(150000);
    char port[16];
    snprintf(port, sizeof port, "%d", g_stream_port);
    int log = open("/usrdata/xtorr/portal-worker.log", O_WRONLY | O_CREAT | O_APPEND, 0644);
    pid_t pid = fork();
    if (pid == 0) {
        if (log >= 0) { dup2(log, STDOUT_FILENO); dup2(log, STDERR_FILENO); close(log); }
        if (expect_h264)
            execlp(g_argv0, "xtorr", "--magnet", magnet, "--port", port, "--strict", "--worker",
                   "--expect-h264", "--bind-loopback",
                   g_portal_peer[0] ? "--peer" : NULL, g_portal_peer, (char *)NULL);
        else
            execlp(g_argv0, "xtorr", "--magnet", magnet, "--port", port, "--strict", "--worker",
                   "--bind-loopback", g_portal_peer[0] ? "--peer" : NULL,
                   g_portal_peer, (char *)NULL);
        _exit(127);
    }
    if (log >= 0) close(log);
    if (pid < 0) return -1;
    g_worker = pid;
    logf_("портал: воркер pid %d, поток на порту %d", (int)pid, g_stream_port);

    /* A listening socket alone does not mean the probe has accepted the video. */
    long long deadline = now_ms() + 110000;
    while (!g_stop && now_ms() < deadline && !portal_disconnected(client)) {
        if (waitpid(pid, NULL, WNOHANG) != 0) { g_worker = 0; break; }
        int fd = tcp_connect("127.0.0.1", g_stream_port, 200);
        if (fd < 0) { usleep(100000); continue; }
        const char request[] = "HEAD /stream HTTP/1.0\r\n\r\n";
        char response[12];
        int ready = 0;
        if (send_all(fd, request, sizeof request - 1) == 0) {
            struct pollfd poll_stream = { .fd = fd, .events = POLLIN };
            while (!g_stop && now_ms() < deadline && !portal_disconnected(client)) {
                if (poll(&poll_stream, 1, 200) <= 0) continue;
                ready = readn_to(fd, response, sizeof response, 500) == 1 &&
                        !memcmp(response, "HTTP/1.1 200", sizeof response);
                break;
            }
        }
        close(fd);
        if (ready && !g_stop && !portal_disconnected(client)) return 0;
        break;
    }
    if (portal_disconnected(client)) logf_("портал: подключение отменено");
    worker_stop();
    return -1;
}

#define PORTAL_BODY (64 * 1024)

static void portal_reply(int fd, int status, const char *body) {
    char hdr[256];
    const char *reason = status == 200 ? "OK" : status == 404 ? "Not Found" : "Service Unavailable";
    int n = snprintf(hdr, sizeof hdr,
                     "HTTP/1.1 %d %s\r\nContent-Type: text/xml; charset=utf-8\r\n"
                     "Content-Length: %zu\r\nConnection: close\r\n\r\n",
                     status, reason, strlen(body));
    if (send_all(fd, hdr, (size_t)n) == 0) send_all(fd, body, strlen(body));
}

static int page_arg(const char *query, const char *key, int fallback) {
    char value[24], *end;
    if (!qs_get(query, key, value, sizeof value)) return fallback;
    long n = strtol(value, &end, 10);
    return *end || n < 0 || n > CAT_MAX ? fallback : (int)n;
}

static const char xml_end[] = "</MediaContainer>\n";

static size_t page_begin(char *body, int start, int count, int total) {
    if (start > total) start = total;
    if (count > total - start) count = total - start;
    return (size_t)snprintf(body, PORTAL_BODY, "<MediaContainer size=\"%d\" totalSize=\"%d\">\n", count, total);
}

static void source_summary(const cat_item_t *item, char *out, size_t cap) {
    char quality[24];
    if (item->quality > 0) snprintf(quality, sizeof quality, "%dp", item->quality);
    else snprintf(quality, sizeof quality, "Разрешение ?");
    if (item->leechers >= 0)
        snprintf(out, cap, "%lld раздают · %lld качают · %s · %s · %.1f ГБ · %s",
                 item->seeds, item->leechers, quality,
                 !strcmp(item->codec, "x264") ? "H.264" : "кодек ?",
                 item->size / 1073741824.0, item->tracker[0] ? item->tracker : "Источник");
    else
        snprintf(out, cap, "%lld раздают · качающие неизвестны · %s · %s · %.1f ГБ · %s",
                 item->seeds, quality, !strcmp(item->codec, "x264") ? "H.264" : "кодек ?",
                 item->size / 1073741824.0, item->tracker[0] ? item->tracker : "Источник");
}

static void film_summary(const catalogue_t *cat, int group, char *out, size_t cap) {
    int quality = cat->films[group].quality;
    const char *codec = "";
    for (int i = 0; i < cat->count; i++)
        if (cat->items[i].group == group && !strcmp(cat->items[i].codec, "x264")) {
            codec = " · H.264";
            break;
        }
    int sources = cat->films[group].count;
    if (quality > 0) snprintf(out, cap, "%d источн. · до %dp%s", sources, quality, codec);
    else snprintf(out, cap, "%d источн.%s", sources, codec);
}

static void catalogue_xml(char *body, const catalogue_t *cat, int group, int start, int count) {
    int total = group < 0 ? cat->nfilms : cat->films[group].count;
    size_t off = page_begin(body, start, count, total);
    int seen = 0;
    for (int i = 0; i < (group < 0 ? cat->nfilms : cat->count) && count > 0; i++) {
        if (group >= 0 && cat->items[i].group != group) continue;
        if (seen++ < start) continue;

        char rk[24], title[300], escaped[1800], summary[192], esc_summary[1152];
        if (group < 0) {
            const cat_item_t *item = &cat->items[cat->films[i].first];
            snprintf(rk, sizeof rk, "f%d.%d", cat->id, i);
            if (item->year > 1900) snprintf(title, sizeof title, "%s (%d)", item->film, item->year);
            else snprintf(title, sizeof title, "%s", item->film);
            film_summary(cat, i, summary, sizeof summary);
        } else {
            const cat_item_t *item = &cat->items[i];
            snprintf(rk, sizeof rk, "x%d.%d", cat->id, i);
            snprintf(title, sizeof title, "%s", item->title);
            source_summary(item, summary, sizeof summary);
        }
        xml_esc(title, escaped, sizeof escaped);
        xml_esc(summary, esc_summary, sizeof esc_summary);
        off += (size_t)snprintf(body + off, PORTAL_BODY - off,
                               "<Video ratingKey=\"%s\" key=\"/library/metadata/%s%s\" type=\"%s\" "
                               "title=\"%s\" summary=\"%s\"/>\n", rk, rk, group < 0 ? "/children" : "",
                               group < 0 ? "show" : "movie", escaped, esc_summary);
        count--;
    }
    snprintf(body + off, PORTAL_BODY - off, "%s", xml_end);
}

static void history_xml(char *body, int start, int count) {
    size_t off = page_begin(body, start, count, g_nhist);
    for (int i = start; i < g_nhist && i - start < count; i++) {
        const hist_t *h = &g_hist[i];
        char title[1700];
        xml_esc(h->title, title, sizeof title);
        off += (size_t)snprintf(body + off, PORTAL_BODY - off,
                               "<Video ratingKey=\"h%s\" key=\"/library/metadata/h%s\" type=\"movie\" "
                               "title=\"%s\" viewOffset=\"%lld\" duration=\"%lld\"/>\n",
                               h->ih, h->ih, title, h->pos_ms, h->dur_ms);
    }
    snprintf(body + off, PORTAL_BODY - off, "%s", xml_end);
}

static int source_for_key(const char *key, cat_item_t *item, int *history) {
    int index;
    catalogue_t *cat = catalogue_key(key, 'x', "", &index);
    *history = -1;
    if (cat) {
        *item = cat->items[index];
        char ih[48];
        magnet_ih(item->magnet, ih, sizeof ih);
        *history = hist_index_of_ih(ih);
        return 0;
    }
    if (*key != 'h' || (*history = hist_index_of_ih(key + 1)) < 0) return -1;
    const hist_t *h = &g_hist[*history];
    snprintf(item->title, sizeof item->title, "%s", h->title);
    snprintf(item->magnet, sizeof item->magnet, "%s", h->magnet);
    snprintf(item->codec, sizeof item->codec, "%s", h->codec[0] ? h->codec : "x264");
    item->size = h->size;
    item->quality = h->quality;
    return 0;
}

static const char *json_field(const char *obj, const char *key) {
    if (!obj || *obj != '{') return NULL;
    const char *p = json_ws(obj + 1);
    while (*p == '"') {
        char name[48];
        json_str(p, name, sizeof name);
        p = json_ws(json_skip(p));
        if (*p != ':') return NULL;
        p = json_ws(p + 1);
        if (!strcmp(name, key)) return p;
        p = json_ws(json_skip(p));
        if (*p++ != ',') break;
        p = json_ws(p);
    }
    return NULL;
}

static int wiki_extract(const char *response, int year, char *out, size_t cap) {
    const char *query = json_field(json_ws(response), "query");
    const char *pages = json_field(query, "pages");
    if (!pages || *pages != '[') return 0;
    char year_text[16];
    snprintf(year_text, sizeof year_text, "%d", year);
    for (const char *p = json_ws(pages + 1); *p == '{'; p = json_ws(p + 1)) {
        const char *id = json_field(p, "pageid");
        const char *intro = json_field(p, "extract");
        const char *props = json_field(p, "pageprops");
        const char *categories = json_field(p, "categories");
        const char *category_year = categories && *categories == '[' ? strstr(categories, year_text) : NULL;
        int year_matches = category_year && category_year < json_skip(categories);
        if (id && intro && !json_field(props, "disambiguation") &&
            json_str(intro, out, cap) == 0 && out[0] &&
            (year <= 1900 || year_matches || strstr(out, year_text))) return atoi(id);
        p = json_ws(json_skip(p));
        if (*p != ',') break;
    }
    out[0] = 0;
    return 0;
}

/* Retrieve descriptions only when a film is opened. Cache this separately from
 * release lists so updating a section does not require refetching its descriptions. */
static int film_description(const cat_item_t *item, char *out, size_t cap) {
    out[0] = 0;
    if (test_count) {
        snprintf(out, cap, "Тестовое видео H.264 со звуком для проверки воспроизведения по BitTorrent.");
        return 0;
    }
    char key[260], path[320], summary_path[340];
    snprintf(key, sizeof key, "%s (%d)", item->film, item->year);
    cache_path(key, path, sizeof path);
    snprintf(summary_path, sizeof summary_path, "%s.summary", path);
    FILE *f = fopen(summary_path, "r");
    int id = 0;
    if (f) {
        struct stat st;
        long long age = fstat(fileno(f), &st) == 0 ? (long long)time(NULL) - st.st_mtime : 0;
        char line[24];
        int loaded = fgets(line, sizeof line, f) != NULL && fgets(out, (int)cap, f) != NULL;
        if (loaded) id = atoi(line);
        fclose(f);
        if (loaded && (id > 0 || (age >= 0 && age < 86400))) {
            out[strcspn(out, "\r\n")] = 0;
            return id;
        }
    }

    char encoded[660], url[1024];
    pct_encode((const unsigned char *)item->film, (int)strlen(item->film), encoded);
    const char film_suffix[] = "%20%28%D1%84%D0%B8%D0%BB%D1%8C%D0%BC";
    /* One request for (film, year), (film) and the plain title; omit long
     * unlikely alternatives rather than cutting a percent-encoded title. */
    const char api[] = "https://ru.wikipedia.org/w/api.php?action=query&format=json&formatversion=2"
                       "&prop=extracts%7Cpageprops%7Ccategories&cllimit=50&ppprop=disambiguation&exintro=1&explaintext=1"
                       "&exchars=500&exlimit=3&redirects=1&titles=";
    if (strlen(encoded) < 220 && item->year > 1900)
        snprintf(url, sizeof url, "%s%s%s%%2C%%20%d%%29%%7C%s%s%%29%%7C%s",
                 api, encoded, film_suffix, item->year, encoded, film_suffix, encoded);
    else if (strlen(encoded) < 320)
        snprintf(url, sizeof url, "%s%s%s%%29%%7C%s", api, encoded, film_suffix, encoded);
    else
        snprintf(url, sizeof url, "%s%s", api, encoded);
    char response[16384];
    int n = tls_https_get(url, response, sizeof response, 3000, 0);
    if (n <= 0 || !json_field(json_ws(response), "query")) { out[0] = 0; return 0; }
    id = wiki_extract(response, item->year, out, cap);
    char tmp[360];
    snprintf(tmp, sizeof tmp, "%s.tmp", summary_path);
    f = fopen(tmp, "w");
    if (f) {
        int ok = fprintf(f, "%d\n%s\n", id, out) >= 0;
        if (fclose(f) != 0 || !ok || rename(tmp, summary_path) != 0) unlink(tmp);
    }
    return id;
}

static void film_metadata_xml(char *body, const catalogue_t *cat, int group, const char *key) {
    const cat_item_t *item = &cat->items[cat->films[group].first];
    char title[1350], description[1300], escaped[7800], info[128], article[112] = "";
    xml_esc(item->film, title, sizeof title);
    int id = film_description(item, description, sizeof description);
    xml_esc(description[0] ? description : "Описание недоступно.", escaped, sizeof escaped);
    film_summary(cat, group, info, sizeof info);
    if (id > 0)
        snprintf(article, sizeof article, " source=\"https://ru.wikipedia.org/?curid=%d\"", id);
    snprintf(body, PORTAL_BODY,
             "<MediaContainer size=\"1\"><Video ratingKey=\"%s\" key=\"/library/metadata/%s/children\" "
             "type=\"show\" title=\"%s\" year=\"%d\" details=\"%s\" summary=\"%s\"%s/>%s",
             key, key, title, item->year, info, escaped, article, xml_end);
}

static int json_array_has(const char *p, const char *value) {
    if (!p || *p++ != '[') return 0;
    for (p = json_ws(p); *p == '"'; p = json_ws(p + 1)) {
        char item[40];
        if (json_str(p, item, sizeof item) == 0 && !strcmp(item, value)) return 1;
        p = json_ws(json_skip(p));
        if (*p != ',') break;
    }
    return 0;
}

static int movie_newer(const void *a, const void *b) {
    const new_movie_t *left = a, *right = b;
    if (left->popularity != right->popularity)
        return left->popularity < right->popularity ? 1 : -1;
    return strcmp(right->released, left->released);
}

static int movie_feed_parse(const char *body, int year, const char *today) {
    const char *p = json_field(json_ws(body), "metas");
    if (!p || *p++ != '[') return -1;
    int count = 0;
    for (p = json_ws(p); *p == '{' && count < NEW_MOVIE_MAX; p = json_ws(p + 1)) {
        new_movie_t item = {0};
        const char *id = json_field(p, "id"), *name = json_field(p, "name");
        const char *description = json_field(p, "description"), *date = json_field(p, "released");
        const char *genres = json_field(p, "genres"), *pop = json_field(p, "popularities");
        char stamp[40] = "";
        const char *pop_score = json_field(pop, "moviedb");
        if (!pop_score) pop_score = json_field(pop, "trakt");
        if (!pop_score) pop_score = json_field(pop, "stremio");
        if (date && json_str(date, stamp, sizeof stamp) == 0 && strlen(stamp) >= 10 &&
            stamp[4] == '-' && stamp[7] == '-' && atoi(stamp) == year &&
            strncmp(stamp, today, 10) <= 0 && !json_array_has(genres, "Documentary") &&
            !json_array_has(genres, "Sport") &&
            id && json_str(id, item.id, sizeof item.id) == 0 && !strncmp(item.id, "tt", 2) &&
            item.id[2] && strspn(item.id + 2, "0123456789") == strlen(item.id + 2) &&
            name && json_str(name, item.name, sizeof item.name) == 0 && item.name[0] &&
            description && json_str(description, item.description, sizeof item.description) == 0 && item.description[0]) {
            int duplicate = 0;
            for (int i = 0; i < count; i++) if (!strcmp(new_movies[i].id, item.id)) duplicate = 1;
            if (!duplicate) {
                memcpy(item.released, stamp, 10);
                item.year = year;
                item.popularity = pop_score ? atof(pop_score) : 0.0;
                new_movies[count++] = item;
            }
        }
        p = json_ws(json_skip(p));
        if (*p == ']') break;
        if (*p != ',') return -1;
    }
    if (!count && *p != ']') return -1;
    qsort(new_movies, (size_t)count, sizeof *new_movies, movie_newer);
    return count;
}

/* Cinemeta provides movie metadata. JacRed is only queried after selecting one. */
static int load_movie_year(int year, const char *today, int fetch) {
    static char body[256 * 1024];
    char dir[240], path[300], url[160];
    cache_dir(dir, sizeof dir);
    mkdir(dir, 0755);
    snprintf(path, sizeof path, "%s/new-movies-%d.json", dir, year);
    int cached = -1;
    FILE *f = fopen(path, "r");
    if (f) {
        size_t n = fread(body, 1, sizeof body - 1, f);
        body[n] = 0;
        cached = movie_feed_parse(body, year, today);
        struct stat st;
        int fresh = fstat(fileno(f), &st) == 0 && time(NULL) >= st.st_mtime &&
                    time(NULL) - st.st_mtime < CACHE_SOFT;
        fclose(f);
        if (cached >= 0 && (fresh || !fetch)) return cached;
    }
    if (!fetch) return cached;
    snprintf(url, sizeof url,
             "https://cinemeta-catalogs.strem.io/year/catalog/movie/year/genre=%d.json", year);
    int n = tls_https_get(url, body, sizeof body, 4500, 0);
    if (n <= 0) return cached;
    /* Parse into a temporary copy so a broken update cannot corrupt the cache. */
    new_movie_t *old = NULL;
    if (cached > 0) {
        old = malloc((size_t)cached * sizeof *old);
        if (!old) return cached;
        memcpy(old, new_movies, (size_t)cached * sizeof *old);
    }
    int count = movie_feed_parse(body, year, today);
    if (count < 0 && old) memcpy(new_movies, old, (size_t)cached * sizeof *old);
    free(old);
    if (count < 0) return cached;

    char temp[320];
    snprintf(temp, sizeof temp, "%s.tmp.XXXXXX", path);
    int fd = mkstemp(temp);
    if (fd >= 0) {
        FILE *out = fdopen(fd, "w");
        if (out) {
            int ok = fwrite(body, 1, (size_t)n, out) == (size_t)n;
            if (fclose(out) != 0 || !ok || rename(temp, path)) unlink(temp);
        } else {
            close(fd);
            unlink(temp);
        }
    }
    return count;
}

static int new_movies_xml(char *body, int start, int count) {
    if (!new_movie_count) {
        time_t now = time(NULL);
        struct tm date;
        if (!gmtime_r(&now, &date)) return 503;
        char today[16];
        strftime(today, sizeof today, "%Y-%m-%d", &date);
        int year = date.tm_year + 1900;
        /* An unsynced RTC can report January of the next year. In that case
         * prefer the last usable cached feed to a second blocked request. */
        int n = -1;
        if (date.tm_yday < 60 && access("/tmp/time.synced", F_OK) != 0) {
            n = load_movie_year(year, today, 0);
            if (n <= 0) n = load_movie_year(year - 1, today, 0);
        }
        if (n <= 0) n = load_movie_year(year, today, 1);
        if (n <= 0 && date.tm_yday < 60) n = load_movie_year(year - 1, today, 1);
        if (n < 0) return 503;
        new_movie_count = n;
    }

    size_t off = page_begin(body, start, count, new_movie_count);
    for (int i = start; i < new_movie_count && i - start < count; i++) {
        char title[1350];
        xml_esc(new_movies[i].name, title, sizeof title);
        off += (size_t)snprintf(body + off, PORTAL_BODY - off,
                               "<Video ratingKey=\"n%d\" key=\"/library/metadata/n%d/children\" "
                               "type=\"show\" title=\"%s\" year=\"%d\"/>\n", i, i, title, new_movies[i].year);
    }
    snprintf(body + off, PORTAL_BODY - off, "%s", xml_end);
    return 200;
}

static void new_movie_xml(char *body, int movie) {
    const new_movie_t *m = &new_movies[movie];
    char title[1350], summary[7800];
    xml_esc(m->name, title, sizeof title);
    xml_esc(m->description, summary, sizeof summary);
    snprintf(body, PORTAL_BODY,
             "<MediaContainer size=\"1\"><Video ratingKey=\"n%d\" key=\"/library/metadata/n%d/children\" "
             "type=\"show\" title=\"%s\" year=\"%d\" summary=\"%s\" source=\"https://www.imdb.com/title/%s/\"/>%s",
             movie, movie, title, m->year, summary, m->id, xml_end);
}

/* JacRed sometimes inserts punctuation into original titles. Ignore those
 * separators for matching, but keep the words and release year intact. */
static int same_movie_title(const char *a, const char *b) {
    for (;;) {
        while (*a && (unsigned char)*a < 128 && !isalnum((unsigned char)*a)) a++;
        while (*b && (unsigned char)*b < 128 && !isalnum((unsigned char)*b)) b++;
        if (tolower((unsigned char)*a) != tolower((unsigned char)*b)) return 0;
        if (!*a) return 1;
        a++;
        b++;
    }
}

static int source_more_seeds(const void *a, const void *b) {
    const jres_t *left = a, *right = b;
    if (left->seeds != right->seeds)
        return (right->seeds > left->seeds) - (right->seeds < left->seeds);
    return (left->leechers > right->leechers) - (left->leechers < right->leechers);
}

static int new_sources_xml(char *body, int movie, int start, int count) {
    catalogue_t *cat = &catalogues[5];
    if (new_movie_sources_for != movie || !cat->count) {
        const new_movie_t *m = &new_movies[movie];
        static jres_t results[256];
        int total = 0;
        int n = indexer_search(m->name, results, 256, &total, 1080, 1, 1, 0);
        if (n < 0) return 503;
        memset(cat, 0, sizeof *cat);
        cat->id = ++catalogue_id;
        new_movie_sources_for = movie;
        qsort(results, (size_t)n, sizeof *results, source_more_seeds);
        for (int i = 0; i < n && cat->count < CAT_MAX; i++) {
            const jres_t *r = &results[i];
            if (r->year != m->year ||
                (!same_movie_title(m->name, r->original) && !same_movie_title(m->name, r->name))) continue;
            cat_item_t item = torrent_card(r);
            item.group = 0;
            cat->items[cat->count++] = item;
        }
        cat->films[0].count = cat->count;
        cat->nfilms = 1;
    }
    catalogue_xml(body, cat, 0, start, count);
    return 200;
}

static int metadata_xml(char *body, const char *key, int play, int client) {
    cat_item_t item = {0};
    int history;
    if (source_for_key(key, &item, &history) < 0) return 404;
    if (play && worker_start(item.magnet, client, codec_of(item.title) == 1) < 0) return 503;
    char title[1700], summary[192], escaped[1152], part[160] = "";
    xml_esc(item.title, title, sizeof title);
    source_summary(&item, summary, sizeof summary);
    xml_esc(summary, escaped, sizeof escaped);
    if (play) snprintf(part, sizeof part, "<Media><Part id=\"1\" key=\"http://127.0.0.1:%d/stream\"/></Media>", g_stream_port);
    snprintf(body, PORTAL_BODY,
             "<MediaContainer size=\"1\"><Video ratingKey=\"%s\" type=\"movie\" "
             "title=\"%s\" duration=\"%lld\" viewOffset=\"%lld\" summary=\"%s\">%s</Video>%s",
             key, title, history < 0 ? 0 : g_hist[history].dur_ms,
             history < 0 ? 0 : g_hist[history].pos_ms, escaped, part, xml_end);
    return 200;
}

static int portal_dispatch(char *body, const char *path, const char *query, int client) {
    int start = page_arg(query, "X-Plex-Container-Start", 0);
    /* Worst-case XML escaping fits within PORTAL_BODY for 24 rows. */
    int count = page_arg(query, "X-Plex-Container-Size", 30);
    if (count > 24) count = 24;
    const char sections_path[] = "/library/sections";
    const char metadata_path[] = "/library/metadata/";
    strcpy(body, "<MediaContainer size=\"0\"/>\n");
    if (!strcmp(path, "/") || !strcmp(path, "/status") || !strcmp(path, "/identity")) {
        strcpy(body, "<MediaContainer machineIdentifier=\"xreal-xtorr\" signedIn=\"1\" configured=\"1\"/>\n");
    } else if (!strcmp(path, sections_path)) {
        size_t off = 0;
        off = (size_t)snprintf(body, PORTAL_BODY, "<MediaContainer size=\"%zu\">\n", sizeof SECTIONS / sizeof SECTIONS[0]);
        for (size_t i = 0; i < sizeof SECTIONS / sizeof SECTIONS[0]; i++)
            off += (size_t)snprintf(body + off, PORTAL_BODY - off,
                                    "<Directory key=\"%s\" type=\"movie\" title=\"%s\"/>\n",
                                    SECTIONS[i].key, SECTIONS[i].title);
        snprintf(body + off, PORTAL_BODY - off, "%s", xml_end);
    } else if (!strncmp(path, sections_path, sizeof sections_path - 1)) {
        for (size_t i = 0; i < sizeof SECTIONS / sizeof SECTIONS[0]; i++) {
            char section[64];
            snprintf(section, sizeof section, "%s/%s/all", sections_path, SECTIONS[i].key);
            if (strcmp(path, section)) continue;
            if (i == 0 && !test_count) return new_movies_xml(body, start, count);
            if (i == 2) history_xml(body, start, count);
            else {
                catalogue_t *cat = &catalogues[i];
                if (!cat->id && catalogue_load(cat, SECTIONS[i].query ? SECTIONS[i].query : "", (int)i) < 0)
                    return 503;
                catalogue_xml(body, cat, -1, start, count);
            }
            return 200;
        }
        return 404;
    } else if (!strcmp(path, "/hubs/search") || !strcmp(path, "/search")) {
        char term[sizeof search_query] = "";
        qs_get(query, "query", term, sizeof term);
        if (!term[0]) return 200;
        catalogue_t *cat = &catalogues[4];
        if (!cat->id || strcmp(term, search_query)) {
            if (catalogue_load(cat, term, -1) < 0) return 503;
            snprintf(search_query, sizeof search_query, "%s", term);
        }
        catalogue_xml(body, cat, -1, start, count);
    } else if (!strncmp(path, metadata_path, sizeof metadata_path - 1)) {
        const char *key = path + sizeof metadata_path - 1;
        if (*key == 'n') {
            char *end;
            long idx = strtol(key + 1, &end, 10);
            if (end == key + 1 || idx < 0 || idx >= new_movie_count) return 404;
            if (!strcmp(end, "/children")) return new_sources_xml(body, (int)idx, start, count);
            if (*end) return 404;
            new_movie_xml(body, (int)idx);
            return 200;
        }
        int idx;
        catalogue_t *cat = catalogue_key(key, 'f', "/children", &idx);
        if (cat) catalogue_xml(body, cat, idx, start, count);
        else if ((cat = catalogue_key(key, 'f', "", &idx)) != NULL) film_metadata_xml(body, cat, idx, key);
        else {
            char play[8] = "";
            qs_get(query, "play", play, sizeof play);
            return metadata_xml(body, key, !strcmp(play, "1"), client);
        }
    } else if (!strcmp(path, "/library/recentlyAdded") || !strcmp(path, "/hubs/continueWatching/items")) {
        history_xml(body, start, count);
    } else if (!strcmp(path, "/:/timeline")) {
        char key[96] = "", tbuf[32] = "", dbuf[32] = "", state[16] = "";
        qs_get(query, "key", key, sizeof key);
        if (!key[0]) qs_get(query, "ratingKey", key, sizeof key);
        qs_get(query, "time", tbuf, sizeof tbuf);
        qs_get(query, "duration", dbuf, sizeof dbuf);
        qs_get(query, "state", state, sizeof state);
        const char *slash = strrchr(key, '/');
        cat_item_t item = {0};
        int history;
        long long pos = atoll(tbuf);
        if (pos > 0 && (!strcmp(state, "paused") || !strcmp(state, "stopped")) &&
            source_for_key(slash ? slash + 1 : key, &item, &history) == 0) {
            char ih[48];
            magnet_ih(item.magnet, ih, sizeof ih);
            if (ih[0]) hist_touch(ih, item.title, item.magnet, item.quality, item.size, pos, atoll(dbuf));
        }
    } else if (!strcmp(path, "/video/:/transcode/universal/stop")) {
        worker_stop();
    } else {
        return 404;
    }
    return 200;
}

static void portal_request(int fd) {
    char req[8192], method[8], path[1024];
    if (read_http_header(fd, req, sizeof req, 2000) != 0) return;
    if (sscanf(req, "%7s %1023s", method, path) != 2 || strcmp(method, "GET")) return;
    char *query = strchr(path, '?');
    if (query) *query++ = 0;
    static char body[PORTAL_BODY];
    int status = portal_dispatch(body, path, query ? query : "", fd);
    portal_reply(fd, status, body);
}

static int portal_run(int port) {
    g_stream_port = port + 1;
    signal(SIGTERM, on_sig);
    signal(SIGINT, on_sig);
    hist_dir();
    hist_load();
    pthread_t ih;
    if (pthread_create(&ih, NULL, indexer_health_daemon, NULL) == 0) pthread_detach(ih);
    /* На очках lo поднят без адреса (qdisc noop): без 127.0.0.1 не работает
       ни портал, ни воркер (он биндится на loopback), ни плеер, который ходит
       на http://127.0.0.1:8121/stream. Поднимаем адрес сами. */
    if (system("busybox ip addr add 127.0.0.1/8 dev lo 2>/dev/null; "
               "busybox ip link set lo up 2>/dev/null") != 0)
        logf_("lo: не смог поднять 127.0.0.1, работаю как есть");
    int ls = socket(AF_INET, SOCK_STREAM, 0);
    if (ls < 0) return 1;
    fcntl(ls, F_SETFD, FD_CLOEXEC);
    int one = 1;
    setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    /* на очках у lo нет адреса: bind на 127.0.0.1 падает с EADDRNOTAVAIL,
       поэтому слушаем все интерфейсы (и 169.254.1.1, и телефон, и USB к Mac) */
    struct sockaddr_in sa = { .sin_family = AF_INET, .sin_port = htons((uint16_t)port),
                              .sin_addr.s_addr = htonl(INADDR_ANY) };
    if (bind(ls, (struct sockaddr *)&sa, sizeof sa) < 0 || listen(ls, 8) < 0) {
        logf_("портал: порт %d: %s", port, strerror(errno));
        close(ls);
        return 1;
    }
    logf_("портал: http://127.0.0.1:%d (поток на %d)", port, g_stream_port);
    while (!g_stop) {
        if (g_worker && waitpid(g_worker, NULL, WNOHANG) == g_worker) g_worker = 0;
        struct pollfd pf = { ls, POLLIN, 0 };
        if (poll(&pf, 1, 500) <= 0) continue;
        int fd = accept(ls, NULL, NULL);
        if (fd < 0) continue;
        fcntl(fd, F_SETFD, FD_CLOEXEC);
        struct timeval timeout = { .tv_sec = 2 };
        setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof timeout);
        portal_request(fd);
        close(fd);
    }
    worker_stop();
    close(ls);
    return 0;
}

int main(int argc, char **argv) {
    const char *torrent = NULL, *magnet = NULL, *fname = NULL, *workdir = "/usrdata/xtorr";
    const char *search = NULL;
    int pick = -1, maxq = 1080, sdr_only = 1, allow_unknown = 1;
    int port = -1, want_file = -1, want_peers = MAXPEERS;
    long long win_mb = 48;

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--torrent") && i + 1 < argc) torrent = argv[++i];
        else if (!strcmp(argv[i], "--magnet") && i + 1 < argc) magnet = argv[++i];
        else if (!strcmp(argv[i], "--search") && i + 1 < argc) search = argv[++i];
        else if (!strcmp(argv[i], "--pick") && i + 1 < argc) pick = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--quality") && i + 1 < argc) maxq = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--portal")) g_portal = 1;
        else if (!strcmp(argv[i], "--worker")) g_is_worker = 1;
        else if (!strcmp(argv[i], "--time-sync")) {
            /* разово: взять дату с сервера и выставить часы (зовётся из net.sh) */
            g_time_sync = 1;
            if (i + 1 < argc && argv[i + 1][0] != '-') snprintf(g_time_url, sizeof g_time_url, "%s", argv[++i]);
        }
        else if (!strcmp(argv[i], "--portal-peer") && i + 1 < argc) {
            snprintf(g_portal_peer, sizeof g_portal_peer, "%s", argv[++i]);
        } else if (!strcmp(argv[i], "--seed-magnet") && i + 1 < argc) {
            const char *seed = argv[++i];
            if (test_count >= (int)(sizeof test_sources / sizeof test_sources[0])) return 2;
            cat_item_t *item = &test_sources[test_count++];
            snprintf(item->title, sizeof item->title, "Тестовая раздача %d", test_count);
            snprintf(item->film, sizeof item->film, "Тестовое видео");
            snprintf(item->magnet, sizeof item->magnet, "%s", seed);
            snprintf(item->codec, sizeof item->codec, "x264");
            snprintf(item->tracker, sizeof item->tracker, "USB");
            item->quality = 1080;
        }
        else if (!strcmp(argv[i], "--expect-h264")) g_expect_h264 = 1;
        else if (!strcmp(argv[i], "--strict")) g_strict = 1;
        else if (!strcmp(argv[i], "--no-probe")) g_probe = 0;
        else if (!strcmp(argv[i], "--any-codec")) allow_unknown = 0;
        else if (!strcmp(argv[i], "--allow-any-quality")) maxq = 4096;
        else if (!strcmp(argv[i], "--file") && i + 1 < argc) want_file = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--file-name") && i + 1 < argc) fname = argv[++i];
        else if (!strcmp(argv[i], "--port") && i + 1 < argc) port = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--workdir") && i + 1 < argc) workdir = argv[++i];
        else if (!strcmp(argv[i], "--window") && i + 1 < argc) win_mb = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--peers") && i + 1 < argc) want_peers = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--max-mb") && i + 1 < argc) g_max_mb = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--peer") && i + 1 < argc) {
            char hp[64];
            snprintf(hp, sizeof hp, "%s", argv[++i]);
            char *c = strrchr(hp, ':');
            if (c) { *c = 0; cand_add(hp, atoi(c + 1)); }
        }
        else if (!strcmp(argv[i], "--download")) g_download = 1;
        else if (!strcmp(argv[i], "--out") && i + 1 < argc) snprintf(g_out, sizeof g_out, "%s", argv[++i]);
        else if (!strcmp(argv[i], "--bind-loopback")) g_bind_addr = 0x7f000001;
        else if (!strcmp(argv[i], "--verbose")) g_verbose = 1;
        else { usage(); return 2; }
    }
    g_argv0 = argv[0];
    setvbuf(stdout, NULL, _IOLBF, 0);
    signal(SIGPIPE, SIG_IGN);
    if (g_time_sync) {
        alarm(35);
        /* сначала пробуем адрес, который дали, потом индексатор, потом лёгкий чужой хост */
        char urls[3][320];
        int nu = 0;
        if (g_time_url[0]) snprintf(urls[nu++], sizeof urls[0], "%s", g_time_url);
        snprintf(urls[nu++], sizeof urls[0], "%s/", indexer_base());
        snprintf(urls[nu++], sizeof urls[0], "https://cloudflare.com/cdn-cgi/trace");
        char body[2048];
        for (int i = 0; i < nu; i++) {
            tls_https_get(urls[i], body, sizeof body, 8000, 0);
            if (tls_server_time() >= 1600000000) {
                int moved = time_set_from(tls_server_time(), 0);
                if (moved < 0) continue;
                printf("часы: %s, %s\n", moved ? "выставлены по серверу" : "уже верные",
                       urls[i]);
                return 0;
            }
        }
        printf("часы: сервер времени недоступен\n");
        return 1;
    }
    if (port == -1) port = g_portal ? 8120 : 8090;
    if (port <= 0 || port > 65535 || (g_portal && port == 65535)) return 2;
    if (g_portal) return portal_run(port);
    if (!torrent && !magnet && !search) { usage(); return 2; }
    g_port = port;
    if (win_mb <= 0 || win_mb > 1024) return 2;
    if (want_peers > MAXPEERS) want_peers = MAXPEERS;

    signal(SIGINT, on_sig);
    signal(SIGTERM, on_sig);

    if (search) {
        jres_t res[64];
        int total = 0;
        int n = indexer_search(search, res, 64, &total, maxq, sdr_only, allow_unknown, g_verbose);
        if (n <= 0) {
            logf_("индексатор: подходящего нет (всего найдено %d)", total);
            return 1;
        }
        printf("\n  #   кач.  размер   сиды  кодек  название\n");
        printf("  --- ----- -------- ----- ------ ---------------------------------------------\n");
        for (int i = 0; i < n; i++) {
            printf("  %2d  %4dp %6.2f ГБ %5lld %6s  %s\n", i, res[i].quality,
                   res[i].size / 1073741824.0, res[i].seeds, res[i].codec, res[i].title);
        }
        printf("\n  всего у индексатора: %d, прошло фильтр (<=%dp, H.264): %d\n", total, maxq, n);
        if (pick < 0) {
            printf("  чтобы смотреть: --pick N\n\n");
            return 0;
        }
        if (pick >= n) { logf_("--pick %d вне списка", pick); return 1; }
        static char chosen[900];
        snprintf(chosen, sizeof chosen, "%s", res[pick].magnet);
        magnet = chosen;
        printf("\n  выбрано: %s\n", res[pick].title);
    }
    if (magnet) {
        if (magnet_load(magnet, &T)) return 1;
    } else if (torrent_load(torrent, &T)) {
        return 1;
    }

    unsigned int rnd = (unsigned int)(now_ms() ^ (getpid() << 16) ^ (unsigned)time(NULL));
    snprintf(T.peer_id, sizeof T.peer_id, "-XT0100-%012llx", (unsigned long long)(rnd & 0xffffffffffffULL));

    char ihx[41];
    for (int i = 0; i < 20; i++) snprintf(ihx + i * 2, 3, "%02x", T.ih[i]);
    if (T.npieces == 0) {                    /* magnet: сначала метаданные */
        logf_("magnet: %s, трекеров %d, info hash %s", T.name, T.ntrk, "…");
        if (metadata_fetch() != 0) {
            logf_("magnet: метаданные получить не удалось");
            return 1;
        }
        logf_("magnet: метаданные получены");
    }
    logf_("торрент: %s, %d файлов, %lld МБ, кусок %lld КБ, %d кусков",
          T.name, T.nfiles, T.tlen >> 20, T.plen >> 10, T.npieces);
    if (g_verbose) {
        for (int i = 0; i < T.nfiles && i < 40; i++)
            logf_("  [%d] %8lld МБ  %s", i, T.files[i].len >> 20, T.files[i].path);
        logf_("  info hash %s, трекеров %d", ihx, T.ntrk);
    }

    /* выбрать файл: по умолчанию самый большой */
    int sel = 0;
    if (want_file >= 0 && want_file < T.nfiles) sel = want_file;
    else if (fname) {
        int found = -1;
        for (int i = 0; i < T.nfiles; i++)
            if (strstr(T.files[i].path, fname)) { found = i; break; }
        if (found < 0) {
            logf_("файл с «%s» не найден", fname);
            return 1;
        }
        sel = found;
    } else {
        for (int i = 1; i < T.nfiles; i++)
            if (T.files[i].len > T.files[sel].len) sel = i;
    }
    logf_("файл: %s (%lld МБ)", T.files[sel].path, T.files[sel].len >> 20);

    memset(&S, 0, sizeof S);
    S.tlen = T.tlen;
    S.plen = T.plen;
    S.npieces = T.npieces;
    S.flen = T.files[sel].len;
    S.foff = T.files[sel].off;
    S.req_pos = S.foff - S.foff % S.plen;
    if (g_download) win_mb = 1 << 20;          /* окно не режем: качаем целиком */
    S.win = g_download ? (1LL << 40) : (win_mb << 20);
    S.have = calloc((size_t)(T.npieces / 8 + 2), 1);
    S.busy = calloc((size_t)(T.npieces / 8 + 2), 1);
    if (!S.have || !S.busy) { logf_("нет памяти на карты кусков"); return 1; }
    pthread_mutex_init(&S.m, NULL);
    pthread_cond_init(&S.cv, NULL);

    for (int i = 0; i < PIECESLOTS; i++) g_slots[i].idx = -1;

    if (g_download) {
        const char *out = g_out[0] ? g_out : T.files[sel].path;
        const char *base = strrchr(out, '/');
        base = base ? base + 1 : out;
        if (strchr(out, '/')) snprintf(S.dfile, sizeof S.dfile, "%s", out);
        else snprintf(S.dfile, sizeof S.dfile, "%s/%s", workdir, base);
        S.fd = open(S.dfile, O_RDWR | O_CREAT | O_TRUNC, 0644);
        if (S.fd < 0) { logf_("не открыть %s: %s", S.dfile, strerror(errno)); return 1; }
        if (ftruncate(S.fd, S.flen) < 0) logf_("ftruncate: %s", strerror(errno));
        S.ram = 0;
        logf_("качаем в файл: %s", S.dfile);
    } else {
        long long want = win_mb << 20;
        if (want < T.plen * 4) want = T.plen * 4;
        /* BDRemux идёт кусками по 8 МБ: 4 куска = 32 МБ, очкам это по силам,
         * но на 150 МБ свободных лучше 6 кусков запаса, чем 4 */
        if (T.plen > (4 << 20) && want < T.plen * 6) want = T.plen * 6;
        S.ring = (int)(want / T.plen);
        S.memsize = (long long)S.ring * T.plen;
        S.mem = malloc((size_t)S.memsize);
        S.ring_piece = malloc((size_t)S.ring * sizeof *S.ring_piece);
        S.slot_of = malloc((size_t)S.npieces * sizeof *S.slot_of);
        if (!S.slot_of) { logf_("нет памяти под таблицу кусков"); return 1; }
        for (int i = 0; i < S.npieces; i++) S.slot_of[i] = -1;
        g_spare_plen = (long long)S.plen;
        g_spare_mem = calloc(SPARE_N, (size_t)S.plen);
        spare_drop_all();
        if (!S.mem || !S.ring_piece) { logf_("нет %lld МБ под буфер", S.memsize >> 20); return 1; }
        for (int i = 0; i < S.ring; i++) S.ring_piece[i] = -1;
        S.ram = 1;
        logf_("буфер: %.0f МБ в ОЗУ, %d кусков вперёд", S.memsize / 1048576.0, S.ring);
    }

    pthread_t th;
    if (pthread_create(&th, NULL, tracker_thread, NULL) == 0) pthread_detach(th);
    else { logf_("tracker: thread creation failed"); return 1; }

    /* кодек проверяем в отдельном потоке: пиры качают только после того,
     * как основной цикл их поднимет, — иначе проба сидит на пустом буфере */
    if (!g_download) {
        if (g_probe) {
            pthread_t pt;
            if (pthread_create(&pt, NULL, probe_thread, NULL) == 0) pthread_detach(pt);
            else { g_probe_refused = g_strict; g_probe_done = 1; }
        } else {
            g_probe_done = 1;
        }
        /* порт занимаем сразу: плеер подключается, пока идёт проба, и ждёт в
         * обработчике, а не получает отказ в соединении */
        pthread_t hs;
        int ls = http_listen(g_port);
        if (ls < 0) return 1;
        if (pthread_create(&hs, NULL, http_server, (void *)(intptr_t)ls) != 0) {
            close(ls);
            logf_("http: thread creation failed");
            return 1;
        }
        pthread_detach(hs);
    }

    long long last_report = now_ms(), last_bytes = 0;
    pid_t parent_pid = getppid();
    while (!g_stop) {
        usleep(300000);
        /* воркер портала: родитель умер — выходим, чтобы не осталось копий */
        if (g_is_worker && getppid() != parent_pid) {
            logf_("воркер: портал закрылся, выхожу");
            break;
        }
        pthread_mutex_lock(&g_start_m);
        while (g_npeers < want_peers) {
            int best = -1;
            long long best_t = 0;
            for (int c = 0; c < g_ncand; c++) {
                if (g_cand[c].tried && now_ms() - g_cand[c].tried < (5000LL << (g_cand[c].fails > 3 ? 3 : g_cand[c].fails))) continue;
                if (best < 0 || g_cand[c].tried < best_t) { best = c; best_t = g_cand[c].tried; }
            }
            if (best < 0) break;
            int slot = -1;
            for (int i = 0; i < MAXPEERS; i++) if (!g_peer_slot_busy[i]) { slot = i; break; }
            if (slot < 0) break;
            spawn_t *sp = calloc(1, sizeof *sp);
            if (!sp) break;
            sp->slot = slot;
            snprintf(sp->ip, sizeof sp->ip, "%s", g_cand[best].ip);
            sp->port = g_cand[best].port;
            g_cand[best].tried = now_ms();
            g_peer_slot_busy[slot] = 1;
            g_npeers++;
            /* thread_small() already detaches the thread it starts. */
            if (thread_small(peer_thread, sp) != 0) {
                free(sp);
                g_peer_slot_busy[slot] = 0;
                g_npeers--;
                break;
            }
        }
        pthread_mutex_unlock(&g_start_m);



        if (now_ms() - last_report > 5000) {
            long long db = S.verified_bytes - last_bytes;
            int ahead = 0;
            long long pos = S.req_pos / S.plen;
            for (int p = (int)pos; p < S.npieces && p < pos + 200; p++)
                if (bit_has(S.have, p)) ahead++;
            logf_("%lld/%lld МБ · %lld КБ/с · пиры %d/%d · впереди %d кусков · блоков %lld, не тех %lld, вызовов %lld, запросов %lld",
                  S.verified_bytes >> 20, S.flen >> 20,
                  (db / 5) >> 10, g_npeers, g_ncand, ahead, g_blocks_rx, g_blocks_bad, g_msg_seen, g_req_sent);
            last_report = now_ms();
            last_bytes = S.verified_bytes;
            if (g_max_mb && S.verified_bytes >= (long long)g_max_mb * 1024 * 1024) {
                logf_("достигнут лимит --max-mb, выходим");
                g_stop = 1;
            }
            if (g_download && file_complete()) {
                logf_("файл собран целиком");
                g_stop = 1;
            }
        }
    }
    if (g_download && file_complete() && g_out[0]) {
        if (copy_file(S.dfile, g_out) == 0) unlink(S.dfile);
    }
    logf_("выход");
    return 0;
}
