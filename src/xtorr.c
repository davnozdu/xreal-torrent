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
#include <fcntl.h>
#include <time.h>
#include <signal.h>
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

#define MAXPEERS      16
#define MAXCAND       1024
#define MAXTRK        8
#define BLK           16384
#define MAXREQ        32
#define PIECESLOTS    6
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
        /* кольцо: слот = p % ring; старый кусок с этим слотом приезжает ровно на ring вперёд */
        int slot = p % s->ring;
        memcpy(s->mem + (long long)slot * s->plen, data, (size_t)len);
        int old = p - s->ring;
        if (old >= 0) bit_clr(s->have, old);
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

/* прочитать кусок файла из кольца (только режим потока) */
static int store_read(long long off, unsigned char *dst, long long n) {
    long long tor = S.foff + off;
    while (n > 0) {
        int p = (int)(tor / S.plen);
        long long in_piece = tor - (long long)p * S.plen;
        long long avail = piece_len_at(&S, p) - in_piece;
        if (avail <= 0) return -1;
        if (avail > n) avail = n;
        if (p < 0 || p >= S.npieces || !bit_has(S.have, p)) return -1;
        memcpy(dst, S.mem + (long long)(p % S.ring) * S.plen + in_piece, (size_t)avail);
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
    s->req_pos = pos;
    int p0 = (int)(pos / s->plen);
    int p1 = p0 + (s->ram ? s->ring : (int)(s->win / s->plen));
    for (int p = 0; p < s->npieces; p++) {
        if (!bit_has(s->have, p)) continue;
        if (p < p0 - 1 || p > p1) store_drop_piece(s, p);
    }
}

/* первый нужный кусок в окне, который есть у этого пира (peerbits может быть NULL) */
static int store_pick_piece(store_t *s, const unsigned char *peerbits) {
    long long p0 = s->req_pos / s->plen;
    long long p1 = (s->req_pos + s->win) / s->plen + 2;
    if (p1 > s->npieces) p1 = s->npieces;
    int first_free = -1;
    for (long long p = p0; p < p1; p++) {
        if (bit_has(s->have, (int)p) || bit_has(s->busy, (int)p)) continue;
        if (!peerbits) return (int)p;
        if (bit_has(peerbits, (int)p)) return (int)p;
        if (first_free < 0) first_free = (int)p;
    }
    return -1;
}

/* ------------------------------------------------------------------- peers */

typedef struct { char ip[48]; int port; long long tried; } cand_t;

typedef struct {
    int idx, len, nblk, ngot, nreq;
    unsigned char *data;
    unsigned char *got;
    unsigned char *owner;   /* 0 = не запрошен, иначе slot+1 */
} slot_t;

static slot_t g_slots[PIECESLOTS];
static cand_t g_cand[MAXCAND];
static int g_ncand = 0;
static int g_npeers = 0;              /* активных потоков */
static int g_peer_slot_busy[MAXPEERS];
static long long g_dl_bytes = 0;
static long long g_blocks_rx = 0, g_blocks_bad = 0, g_msg_seen = 0, g_req_sent = 0;
static int g_stop = 0;
static int g_max_mb = 0;
static int g_download = 0;
static int g_probe = 1;         /* проверять кодек первых 4 МБ */
static int g_strict = 0;
static int g_portal = 0;
static int g_is_worker = 0;
static int g_net_timeout = 12000;   /* сколько ждём индексатор; портал ставит 3000 */        /* отказ, если кодек не H.264 */          /* качать целиком, без HTTP-сервера */
static char g_out[512];             /* куда положить готовый файл */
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
    for (int i = 0; i < g_ncand; i++)
        if (!strcmp(g_cand[i].ip, ip) && g_cand[i].port == port) return;
    if (g_ncand >= MAXCAND) return;
    snprintf(g_cand[g_ncand].ip, sizeof g_cand[0].ip, "%s", ip);
    g_cand[g_ncand].port = port;
    g_cand[g_ncand].tried = 0;
    g_ncand++;
}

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
        p += r;
        n -= (size_t)r;
    }
    return 1;
}

static int send_all(int fd, const void *buf, size_t n) {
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

/* взять блок под запрос; 0 = нет работы */
static int take_block(int slot, const unsigned char *peerbits, int *piece_out, int *off_out, int *len_out) {
    int res = 0;
    pthread_mutex_lock(&S.m);
    for (int i = 0; i < PIECESLOTS && !res; i++) {
        slot_t *sl = &g_slots[i];
        if (sl->idx < 0 || !peerbits) continue;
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
            for (int i = 0; i < PIECESLOTS; i++) {
                slot_t *sl = &g_slots[i];
                if (sl->idx >= 0) continue;
                int len = piece_len_at(&S, p);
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
        if (sl->idx != piece) continue;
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
            if (ok && store_write_piece(&S, piece, sl->data) == 0) {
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

static void peer_run(int slot, const char *ip, int port) {
    long long t0 = now_ms();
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
    if (fd < 0) return;
    if (!af6) {
        close(fd);
        fd = socket(AF_INET, SOCK_STREAM, 0);
        if (fd < 0) return;
        memset(&sa4, 0, sizeof sa4);
        sa4.sin_family = AF_INET;
        sa4.sin_port = htons((uint16_t)port);
        if (inet_pton(AF_INET, ip, &sa4.sin_addr) != 1) { close(fd); return; }
    }
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) | O_NONBLOCK);
    int rc = connect(fd, af6 ? (struct sockaddr *)&sa6 : (struct sockaddr *)&sa4,
                     af6 ? sizeof sa6 : sizeof sa4);
    if (rc < 0 && errno == EINPROGRESS) {
        struct pollfd pf = { fd, POLLOUT, 0 };
        int pr = poll(&pf, 1, 5000);
        int err = 0;
        socklen_t el = sizeof err;
        getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &el);
        if (pr <= 0 || err) { close(fd); return; }
    } else if (rc < 0) {
        close(fd);
        return;
    }
    fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) & ~O_NONBLOCK);
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);

    unsigned char hs[HS_LEN];
    memset(hs, 0, sizeof hs);
    hs[0] = 19;
    memcpy(hs + 1, "BitTorrent protocol", 19);
    memcpy(hs + 28, T.ih, 20);
    memcpy(hs + 48, T.peer_id, 20);
    if (send_all(fd, hs, sizeof hs)) { close(fd); return; }

    unsigned char rhs[HS_LEN];
    if (readn_to(fd, rhs, sizeof rhs, 8000) != 1) { close(fd); return; }
    if (rhs[0] != 19 || memcmp(rhs + 1, "BitTorrent protocol", 19) || memcmp(rhs + 28, T.ih, 20)) {
        if (g_verbose) logf_("peer %s:%d: handshake не тот", ip, port);
        close(fd);
        return;
    }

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

    long long last_rx = now_ms(), last_ka = now_ms();
    int choked = 1, alive = 1;
    const char *why = "loop-ended";
    int maxreq = MAXREQ;

    while (alive && !g_stop) {
        if (!have_bits) {
            /* первое сообщение ожидаем bitfield/have, читаем как обычно */
        }
        uint32_t ml;
        int r = readn_to(fd, &ml, 4, 300);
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
                } else if (id == 4 && ml == 5) {
                    int idx = (int)((uint32_t)mbuf[1] << 24 | mbuf[2] << 16 | mbuf[3] << 8 | mbuf[4]);
                    if (idx >= 0 && idx < T.npieces) { bit_set(bits, idx); have_bits = 1; }
                } else if (id == 1) {
                    choked = 0;
                } else if (id == 0) {
                    choked = 1;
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
        }
        if (now_ms() - last_rx > 90000) { alive = 0; why = "idle-90s"; }
        if (g_max_mb && S.verified_bytes >= (long long)g_max_mb * 1024 * 1024) { alive = 0; why = "max-mb"; }
    }
    release_peer_blocks(slot);
    free(bits);
    close(fd);
    if (g_verbose) logf_("peer %s:%d закрыт (%lld c, причина %s)", ip, port, (now_ms() - t0) / 1000, why);
}

static void *peer_thread(void *arg) {
    spawn_t *sp = arg;
    int slot = sp->slot;
    char ip[48];
    int port = sp->port;
    snprintf(ip, sizeof ip, "%s", sp->ip);
    free(sp);
    peer_run(slot, ip, port);
    pthread_mutex_lock(&g_start_m);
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
static int metadata_from_peer(const char *ip, int port) {
    int fd = tcp_connect(ip, port, 6000);
    if (fd < 0) return -1;

    unsigned char hs[HS_LEN];
    memset(hs, 0, sizeof hs);
    hs[0] = 19;
    memcpy(hs + 1, "BitTorrent protocol", 19);
    hs[25] = 0x10;                   /* extension protocol: reserved[5] */
    memcpy(hs + 28, T.ih, 20);
    memcpy(hs + 48, T.peer_id, 20);
    if (send_all(fd, hs, sizeof hs)) { close(fd); return -1; }
    unsigned char rhs[HS_LEN];
    if (readn_to(fd, rhs, sizeof rhs, 8000) != 1) { close(fd); return -1; }
    if (rhs[0] != 19 || memcmp(rhs + 1, "BitTorrent protocol", 19) || memcmp(rhs + 28, T.ih, 20)) {
        close(fd);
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
    long long deadline = now_ms() + 30000;
    long long last_req = 0;
    int cur = 0;

    unsigned char mbuf[70000];
    while (now_ms() < deadline) {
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
        if (readn_to(fd, mbuf, ml, 6000) != 1) { if (g_verbose) logf_("metadata: тело не пришло (ml=%u)", ml); break; }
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
            }
        } else if (meta && ext == 1) {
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
    int rc = parse_info(info, meta, (long)size, &T);
    free(meta);
    free(got);
    return rc;
}

/* перебор пиров из трекеров, пока не получим метаданные */
static void dht_cb(void *ud, const char *ip, int port) {
    (void)ud;
    cand_add(ip, port);
}

static int metadata_fetch(void) {
    logf_("magnet: метаданных нет, спрашиваем у пиров");
    for (int round = 0; round < 40 && !g_stop; round++) {
        if (g_ncand == 0) {
            for (int i = 0; i < T.ntrk && !g_stop; i++) {
                if (T.trk[i].udp) tracker_udp(T.trk[i].url, round == 0);
                else tracker_http(T.trk[i].url, round == 0);
            }
            if (g_ncand == 0) {
                logf_("трекеры пиров не дали, иду в DHT");
                int f = dht_get_peers(T.ih, dht_cb, NULL, 25000, g_verbose);
                logf_("DHT: пиров %d", f);
                if (g_ncand == 0) { usleep(300000); continue; }
            }
        }
        for (int i = 0; i < g_ncand && !g_stop; i++) {
            if (metadata_from_peer(g_cand[i].ip, g_cand[i].port) == 0) return 0;
            if (i > 24) break;
        }
        usleep(300000);
    }
    return -1;
}


/* ------------------------------------------------------------ индексатор */

static void pct_encode(const unsigned char *in, int n, char *out);
static const char *indexer_base(void);

typedef struct {
    char title[300];
    char name[220];         /* чистое название фильма от jacred — по нему группируем раздачи */
    char magnet[900];
    char tracker[40];
    long long size;
    long long seeds;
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

static int codec_ok(int c, int allow_unknown) {
    if (c == 1) return 1;
    if (c == 0) return allow_unknown;
    return 0;
}

/* разбор ответа jacred: массив объектов */
static int json_parse_results(const char *js, jres_t *out, int max, int *total) {
    const char *p = strchr(js, '[');
    if (!p) return 0;
    p++;
    int n = 0;
    *total = 0;
    while (*p) {
        p = json_ws(p);
        if (*p == ']') break;
        if (*p != '{') { p = json_skip(p); if (*p == ',') p++; continue; }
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
            else if (!strcmp(key, "magnet")) json_str(v, r.magnet, sizeof r.magnet);
            else if (!strcmp(key, "tracker")) json_str(v, r.tracker, sizeof r.tracker);
            else if (!strcmp(key, "size")) r.size = atoll(v);
            else if (!strcmp(key, "quality")) r.quality = atoi(v);
            else if (!strcmp(key, "relased")) r.year = atoi(v);
            else if (!strcmp(key, "pir")) r.seeds = atoll(v);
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
            int c = codec_of(r.title);
            snprintf(r.codec, sizeof r.codec, "%s", c == 1 ? "x264" : c == 2 ? "h265" : c == 3 ? "av1" : "?");
            if (n < max) out[n++] = r;
        }
        if (*p == ',') p++;
    }
    return n;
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

typedef struct {
    char title[280];
    char magnet[900];
    char tracker[24];
    char codec[8];
    long long size;
    int quality;
} cache_row_t;

static unsigned long long fp_rows(const cache_row_t *rows, int n) {
    unsigned long long h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        const char *s = rows[i].magnet;
        while (*s) { h ^= (unsigned char)*s++; h *= 1099511628211ULL; }
        s = rows[i].title;
        while (*s) { h ^= (unsigned char)*s++; h *= 1099511628211ULL; }
    }
    return h;
}

static unsigned long long fp_jres(const jres_t *r, int n) {
    unsigned long long h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        const char *s = r[i].magnet;
        while (*s) { h ^= (unsigned char)*s++; h *= 1099511628211ULL; }
        s = r[i].title;
        while (*s) { h ^= (unsigned char)*s++; h *= 1099511628211ULL; }
    }
    return h;
}

static void cache_dir(char *out, size_t cap) {
    if (!access("/usrdata/xtorr", W_OK)) { snprintf(out, cap, "/usrdata/xtorr/cache"); return; }
    mkdir("/usrdata/xtorr", 0755);
    if (!access("/usrdata/xtorr", W_OK)) { snprintf(out, cap, "/usrdata/xtorr/cache"); return; }
    const char *home = getenv("HOME");
    if (!home) home = "/tmp";
    snprintf(out, cap, "%s/.xtorr/cache", home);
}

static void cache_path(const char *query, char *out, size_t cap) {
    char dir[200];
    cache_dir(dir, sizeof dir);
    mkdir(dir, 0755);
    unsigned long long h = 1469598103934665603ULL;
    for (const char *s = query; *s; s++) { h ^= (unsigned char)*s; h *= 1099511628211ULL; }
    snprintf(out, cap, "%s/%016llx.tsv", dir, h);
}

/* вернуть число записей из кэша; age_s > 0 — возраст файла */
static int cache_load(const char *query, jres_t *res, int max, long long *age_s) {
    char path[320];
    cache_path(query, path, sizeof path);
    FILE *f = fopen(path, "r");
    if (!f) return -1;
    struct stat st;
    if (fstat(fileno(f), &st) == 0) *age_s = (long long)time(NULL) - (long long)st.st_mtime;
    /* на очках часы уезжают на год вперёд (нет RTC): такой «возраст» не про кэш */
    if (*age_s < -60 || *age_s > 30LL * 86400) {
        *age_s = 0;
        utime(path, NULL);
    }
    char line[1600];
    if (!fgets(line, sizeof line, f)) { fclose(f); return -1; }
    int v2 = !strncmp(line, "#xtorr2", 7);
    if (!v2 && strncmp(line, "#xtorr1", 7)) { fclose(f); return -1; }
    int n = 0;
    while (n < max && fgets(line, sizeof line, f)) {
        jres_t *r = &res[n];
        memset(r, 0, sizeof *r);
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
        if (v2) {   /* seeds, film, title */
            r->seeds = atoll(p);
            p = tab;
            tab = strchr(p, '\t');
            if (!tab) break;
            *tab++ = 0;
            snprintf(r->name, sizeof r->name, "%s", p);
            p = tab;
            tab = strchr(p, '\t');
            if (!tab) break;
            *tab++ = 0;
        }
        snprintf(r->title, sizeof r->title, "%s", p);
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
    snprintf(tmp, sizeof tmp, "%s.tmp", path);
    FILE *f = fopen(tmp, "w");
    if (!f) return;
    fprintf(f, "#xtorr2\t%016llx\t%d\n", fp_jres(r, n), n);
    for (int i = 0; i < n; i++)
        fprintf(f, "%d\t%lld\t%s\t%s\t%lld\t%s\t%s\t%s\n", r[i].quality, r[i].size,
                r[i].tracker, r[i].codec, r[i].seeds, r[i].name[0] ? r[i].name : r[i].title,
                r[i].title, r[i].magnet);
    fclose(f);
    rename(tmp, path);
}

/* возраст кэша, после которого начинаем обновлять в фоне */
#define CACHE_TTL 86400
#define CACHE_SOFT 3600

static void time_sync_from_server(int quiet);

static int indexer_fetch(const char *query, jres_t *res, int max, int *total,
                         int max_quality, int sdr_only, int allow_unknown, int verbose) {
    char enc[1200], url[1600];
    pct_encode((const unsigned char *)query, (int)strlen(query), enc);
    const char *base = indexer_base();
    snprintf(url, sizeof url, "%s/api/v1.0/torrents?search=%s", base, enc);

    static char body[4 << 20];
    int n = tls_https_get(url, body, sizeof body, g_net_timeout, verbose);
    if (n <= 0) {
        logf_("индексатор: запрос не удался (%s)", url);
        return -1;
    }
    time_sync_from_server(0);
    static jres_t all[256];
    static pthread_mutex_t sm = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&sm);
    int got = json_parse_results(body, all, 256, total);
    int out = 0;
    for (int i = 0; i < got && out < max; i++) {
        if (all[i].quality > max_quality) continue;
        if (sdr_only && all[i].hdr) continue;      /* HDR на этих очках не отрендерить */
        if (!codec_ok(codec_of(all[i].title), allow_unknown)) continue;
        res[out++] = all[i];
    }
    pthread_mutex_unlock(&sm);
    return out;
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

    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof hints);
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_family = AF_UNSPEC;
    if (getaddrinfo(hostonly, NULL, &hints, &res) || !res) {
        if (g_verbose) logf_("трекер: не разрешился %s", hostonly);
        return -1;
    }
    int fd = socket(res->ai_family, SOCK_STREAM, 0);
    if (fd < 0) { freeaddrinfo(res); return -1; }
    if (res->ai_family == AF_INET6) ((struct sockaddr_in6 *)res->ai_addr)->sin6_port = htons((uint16_t)port);
    else ((struct sockaddr_in *)res->ai_addr)->sin_port = htons((uint16_t)port);
    if (connect(fd, res->ai_addr, res->ai_addrlen) < 0) {
        if (g_verbose) logf_("трекер: connect %s:%d: %s", hostonly, port, strerror(errno));
        close(fd); freeaddrinfo(res); return -1;
    }
    freeaddrinfo(res);
    if (send_all(fd, req2, strlen(req2))) { close(fd); return -1; }

    static unsigned char rb[1 << 20];
    int n = 0;
    for (;;) {
        struct pollfd pf = { fd, POLLIN, 0 };
        if (poll(&pf, 1, 8000) <= 0) break;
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
    if (!body) return -1;
    bc_t c = { body, rb + n }, v;
    if (bc_get(&c, "failure reason", &v) == 0) {
        const unsigned char *s; long l2;
        if (bc_str(&v, &s, &l2) == 0) logf_("трекер отказал: %.*s", (int)l2, s);
        return -1;
    }
    int added = 0, before = g_ncand;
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
    added = g_ncand - before;
    logf_("трекер: +%d пиров (всего %d)", added, g_ncand);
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
    if (poll(&pf, 1, 5000) <= 0) { close(fd); freeaddrinfo(res); return -1; }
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
    if (poll(&pf, 1, 5000) <= 0) { close(fd); freeaddrinfo(res); return -1; }
    rl = sizeof rsp;
    n = recvfrom(fd, rsp, sizeof rsp, 0, res->ai_addr, &rl);
    close(fd);
    freeaddrinfo(res);
    if (n < 20) return -1;
    memcpy(&ract, rsp, 4);
    if (ntohl(ract) != 1) return -1;
    int before = g_ncand;
    parse_compact(rsp + 20, (int)(n - 20), 0);
    logf_("трекер udp: +%d пиров (всего %d)", g_ncand - before, g_ncand);
    return g_ncand - before;
}

static void *tracker_thread(void *arg) {
    (void)arg;
    int first = 1;
    while (!g_stop) {
        for (int i = 0; i < T.ntrk && !g_stop; i++) {
            if (T.trk[i].udp) tracker_udp(T.trk[i].url, first);
            else tracker_http(T.trk[i].url, first);
        }
        first = 0;
        for (int k = 0; k < 120 && !g_stop; k++) usleep(1000000);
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
    if (n > S.memsize) n = S.memsize;
    long long deadline = now_ms() + timeout_ms;
    while (now_ms() < deadline && !g_stop) {
        int ready = 1;
        for (long long off = 0; off < n; off += S.plen) {
            pthread_mutex_lock(&S.m);
            int p = (int)((S.foff + off) / S.plen);
            int have = (p < S.npieces) && bit_has(S.have, p);
            pthread_mutex_unlock(&S.m);
            if (!have) { ready = 0; break; }
        }
        if (ready) break;
        usleep(200000);
    }
    pthread_mutex_lock(&S.m);
    int rc = scan_codec(S.mem, n, NULL);
    pthread_mutex_unlock(&S.m);
    return rc;
}

static volatile int g_probe_done = 0;
static long long g_idle_exit = 600000;   /* 10 мин без запросов — выходим */
static volatile int g_probe_refused = 0;
static volatile int g_http_started = 0;
static int g_port = 8090;

static void *probe_thread(void *arg) {
    (void)arg;
    long long want = S.plen > (1 << 20) ? S.plen : (1 << 20);
    if (want > S.memsize) want = S.memsize;
    logf_("проба кодека: жду первые %lld МБ", want >> 20);
    int c = probe_codec(want, 45000);
    if (c == 1) logf_("кодек: H.264 (avc) — очки это декодируют аппаратно");
    else if (c == 2) {
        logf_("кодек: HEVC/H.265 — аппаратный декодер очков его не тянет");
        if (g_strict) { logf_("--strict: отказываюсь"); g_probe_refused = 1; g_probe_done = 1; return NULL; }
    } else {
        logf_("кодек: не определился (moov в конце файла? разрешаю, если не --strict)");
        if (g_strict) { logf_("--strict: отказываюсь"); g_probe_refused = 1; g_probe_done = 1; return NULL; }
    }
    g_probe_done = 1;
    return NULL;
}

/* --------------------------------------------------------------- HTTP сервер */

static long long wall_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    return ts.tv_sec * 1000LL + ts.tv_nsec / 1000000;
}

static int store_wait_ready(long long off, int timeout_ms) {
    long long deadline = wall_ms() + timeout_ms;
    for (;;) {
        pthread_mutex_lock(&S.m);
        int p = (int)(off / S.plen);
        store_set_pos(&S, off);
        if (p < S.npieces && bit_has(S.have, p)) {
            pthread_mutex_unlock(&S.m);
            return 0;
        }
        struct timespec ts;
        clock_gettime(CLOCK_REALTIME, &ts);
        ts.tv_nsec += 200000000;
        if (ts.tv_nsec >= 1000000000) { ts.tv_sec++; ts.tv_nsec -= 1000000000; }
        pthread_cond_timedwait(&S.cv, &S.m, &ts);
        pthread_mutex_unlock(&S.m);
        if (wall_ms() > deadline) return -1;
    }
}

static volatile long long g_last_req;

static void *http_conn(void *arg) {
    int fd = (int)(intptr_t)arg;
    g_last_req = now_ms();
    char req[4096];
    int n = 0;
    while (n < (int)sizeof req - 1) {
        if (readn_to(fd, req + n, 1, 5000) != 1) break;
        if (req[n] == '\n' && n >= 3 && req[n - 1] == '\r' && req[n - 2] == '\n' && req[n - 3] == '\r') break;
        n++;
    }
    req[n] = 0;
    /* плеер подключается сразу, а проба кодека может идти ещё несколько секунд */
    for (int w = 0; w < 300 && !g_probe_done && !g_stop; w++) usleep(200000);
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
        rg += 15;
        from = strtoll(rg, NULL, 10);
        const char *dash = strchr(rg, '-');
        if (dash && dash[1] >= '0' && dash[1] <= '9') to = strtoll(dash + 1, NULL, 10);
        if (to >= S.flen) to = S.flen - 1;
        if (from < 0) from = 0;
        partial = 1;
    }
    char hdr[512];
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
            if (store_wait_ready(pos, 45000)) {
                if (g_verbose) logf_("http: таймаут на %lld", pos);
                break;
            }
            long long chunk = to - pos + 1;
            if (chunk > (long long)sizeof buf) chunk = (long long)sizeof buf;
            long long piece_end = (pos / S.plen + 1) * S.plen;
            if (pos + chunk > piece_end) chunk = piece_end - pos;
            if (chunk <= 0) break;
            if (store_read(pos, buf, chunk)) break;
            if (send_all(fd, buf, (size_t)chunk)) break;
            pos += chunk;
            if (g_max_mb && S.verified_bytes >= (long long)g_max_mb * 1024 * 1024) break;
        }
    }
    close(fd);
    return NULL;
}

static void *http_server(void *arg) {
    int port = (int)(intptr_t)arg;
    int ls = socket(AF_INET, SOCK_STREAM, 0);
    int one = 1;
    setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_port = htons((uint16_t)port);
    sa.sin_addr.s_addr = htonl(g_bind_addr);
    if (bind(ls, (struct sockaddr *)&sa, sizeof sa) < 0) {
        logf_("http: bind %d: %s", port, strerror(errno));
        return NULL;
    }
    listen(ls, 8);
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
        pthread_t th;
        if (pthread_create(&th, NULL, http_conn, (void *)(intptr_t)c) == 0)
            pthread_detach(th);
        else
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
static char g_indexer[256];

static void magnet_ih(const char *magnet, char *out, size_t cap) {
    out[0] = 0;
    const char *p = strstr(magnet, "urn:btih:");
    if (!p) return;
    p += 9;
    size_t n = strcspn(p, "&");
    if (n >= cap) n = cap - 1;
    memcpy(out, p, n);
    out[n] = 0;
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
    FILE *f = fopen(g_hist_path, "w");
    if (!f) { logf_("история: не пишется %s: %s", g_hist_path, strerror(errno)); return; }
    for (int i = 0; i < g_nhist; i++) {
        hist_t *h = &g_hist[i];
        fprintf(f, "%lld\t%lld\t%lld\t%d\t%lld\t%s\t%s\t%s\n", h->ts, h->pos_ms, h->dur_ms,
                h->quality, h->size, h->ih, h->title, h->magnet);
    }
    fclose(f);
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
        snprintf(h->ih, sizeof h->ih, "%s", ih);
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
    snprintf(h->ih, sizeof h->ih, "%s", ih);
    snprintf(h->title, sizeof h->title, "%s", title);
    snprintf(h->magnet, sizeof h->magnet, "%s", magnet);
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
    if (g_indexer[0]) return g_indexer;
    const char *env = getenv("XTORR_INDEXER");
    if (env && *env) { snprintf(g_indexer, sizeof g_indexer, "%s", env); return g_indexer; }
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
    if (!g_indexer[0]) snprintf(g_indexer, sizeof g_indexer, "%s", "https://jacred.su");
    return g_indexer;
}


/* ---- обновление кэша в фоне: сеть не тормозит открытие страницы ---- */
static pthread_mutex_t g_ref_m = PTHREAD_MUTEX_INITIALIZER;
static char g_ref_q[8][128];
static long long g_ref_t[8];

static int ref_recently(const char *q) {
    int found = 0;
    pthread_mutex_lock(&g_ref_m);
    for (int i = 0; i < 8; i++)
        if (!strcmp(g_ref_q[i], q) && time(NULL) - g_ref_t[i] < CACHE_SOFT) found = 1;
    pthread_mutex_unlock(&g_ref_m);
    return found;
}

static void ref_mark(const char *q) {
    int slot = 0;
    pthread_mutex_lock(&g_ref_m);
    for (int i = 0; i < 8; i++) if (g_ref_t[i] < g_ref_t[slot]) slot = i;
    snprintf(g_ref_q[slot], sizeof g_ref_q[slot], "%s", q);
    g_ref_t[slot] = time(NULL);
    pthread_mutex_unlock(&g_ref_m);
}

static void *cache_refresh(void *arg) {
    char *q = arg;
    static jres_t fresh[256];
    static jres_t old[256];
    int total = 0;
    int n = indexer_fetch(q, fresh, 256, &total, 1080, 1, 1, 0);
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
    pthread_mutex_unlock(&cm);

    if (cn >= 0 && age < CACHE_TTL) {
        int out = 0;
        for (int i = 0; i < cn && out < max; i++) {
            if (cached[i].quality > max_quality) continue;
            if (sdr_only && cached[i].hdr) continue;
            if (!codec_ok(codec_of(cached[i].title), allow_unknown)) continue;
            res[out++] = cached[i];
        }
        *total = out;
        if (age > CACHE_SOFT && !ref_recently(query)) {
            char *q = malloc(strlen(query) + 1);
            if (q) {
                strcpy(q, query);
                pthread_t th;
                if (pthread_create(&th, NULL, cache_refresh, q) == 0) { pthread_detach(th); ref_mark(query); }
                else free(q);
            }
        }
        if (verbose) logf_("кэш: \"%s\" — %d записей, возраст %lld мин", query, out, age / 60);
        return out;
    }

    int n = indexer_fetch(query, res, max, total, max_quality, sdr_only, allow_unknown, verbose);
    if (n > 0) cache_store(query, res, n);
    return n;
}

/* ------------------------------------------------------- портал для xreal-plex
 *
 * Отвечаем теми же путями, что xreal-bridge в режиме torsher, только вместо
 * контейнера с постерами — список из индексатора и поток прямо из xtorr.
 * Метка ratingKey = "x<N>", N — позиция в кэше каталога этого процесса.
 */

#define CAT_MAX 240
typedef struct {
    char title[280];
    char film[220];         /* название фильма без качества и трекера */
    char magnet[900];
    char tracker[24];
    char codec[8];
    long long size;
    long long seeds;
    int quality;
    int year;
} cat_item_t;

/* фильм = карточка в разделе, раздачи одного фильма = список источников */
#define FILM_MAX CAT_MAX
typedef struct {
    char title[240];
    char low[200];
    int first, count, bestq;
} film_t;

static film_t g_films[FILM_MAX];
static int g_nfilms;

static cat_item_t g_cat[CAT_MAX];
static int g_ncat;
static pthread_mutex_t g_cat_m = PTHREAD_MUTEX_INITIALIZER;
static int g_stream_port;
static const char *g_argv0 = "xtorr";
static pid_t g_worker;
static char g_worker_mag[900];
static char g_portal_peer[64];   /* --portal-peer: пир напрямую, для тестов по USB-линку */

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
        default: out[o++] = *p; continue;
        }
        size_t n = strlen(rep);
        memcpy(out + o, rep, n);
        o += n;
    }
    out[o] = 0;
}

/* положить результаты поиска в каталог, вернуть сколько положили */
static int cat_fill(const char *query, int maxq, int64_t start, int64_t size) {
    static jres_t res[64];
    static pthread_mutex_t rm = PTHREAD_MUTEX_INITIALIZER;
    int total = 0;
    pthread_mutex_lock(&rm);
    int n = indexer_search(query, res, 64, &total, maxq, 1, 1, 0);
    pthread_mutex_lock(&g_cat_m);
    g_ncat = 0;
    for (int i = 0; i < n && g_ncat < CAT_MAX; i++) {
        cat_item_t *c = &g_cat[g_ncat++];
        snprintf(c->title, sizeof c->title, "%s", res[i].title);
        snprintf(c->film, sizeof c->film, "%s", res[i].name[0] ? res[i].name : res[i].title);
        snprintf(c->magnet, sizeof c->magnet, "%s", res[i].magnet);
        snprintf(c->tracker, sizeof c->tracker, "%s", res[i].tracker);
        snprintf(c->codec, sizeof c->codec, "%s", res[i].codec);
        c->size = res[i].size;
        c->seeds = res[i].seeds;
        c->year = res[i].year;
        c->quality = res[i].quality;
    }
    int have = g_ncat;
    pthread_mutex_unlock(&g_cat_m);
    pthread_mutex_unlock(&rm);
    (void)start; (void)size;
    return have;
}

static void item_xml(char *out, size_t cap, const char *rk, const char *title,
                     int quality, long long size, const char *codec,
                     long long pos_ms, long long dur_ms) {
    char t2[600];
    xml_esc(title, t2, sizeof t2);
    char extra[160] = "";
    if (dur_ms > 0) snprintf(extra, sizeof extra, " duration=\"%lld\"", dur_ms);
    char off[64] = "";
    if (pos_ms > 0) snprintf(off, sizeof off, " viewOffset=\"%lld\"", pos_ms);
    snprintf(out, cap,
             "<Video ratingKey=\"%s\" key=\"/library/metadata/%s\" type=\"movie\" "
             "title=\"%s\"%s%s summary=\"%dp · %.1f ГБ · %s\"/>",
             rk, rk, t2, extra, off, quality, size / 1073741824.0, codec);
}

static void cat_item_xml(char *out, size_t cap, int idx) {
    char rk[16];
    snprintf(rk, sizeof rk, "x%d", idx);
    pthread_mutex_lock(&g_cat_m);
    item_xml(out, cap, rk, g_cat[idx].title, g_cat[idx].quality, g_cat[idx].size,
             g_cat[idx].codec, 0, 0);
    pthread_mutex_unlock(&g_cat_m);
}

static void hist_item_xml(char *out, size_t cap, int idx) {
    char rk[16];
    snprintf(rk, sizeof rk, "h%d", idx);
    pthread_mutex_lock(&g_hist_m);
    item_xml(out, cap, rk, g_hist[idx].title, g_hist[idx].quality, g_hist[idx].size,
             g_hist[idx].codec[0] ? g_hist[idx].codec : "x264",
             g_hist[idx].pos_ms, g_hist[idx].dur_ms);
    pthread_mutex_unlock(&g_hist_m);
}

/* воркер: отдельный процесс xtorr, который держит поток на своём порту */
static void worker_start(const char *magnet) {
    if (g_worker && !strcmp(g_worker_mag, magnet)) return;
    if (g_worker) {
        kill(g_worker, SIGTERM);
        usleep(300000);
        kill(g_worker, SIGKILL);
        waitpid(g_worker, NULL, WNOHANG);
        g_worker = 0;
    }
    pid_t p = fork();
    if (p < 0) { logf_("портал: fork: %s", strerror(errno)); return; }
    if (p == 0) {
        int fd = open("/usrdata/xtorr/portal-worker.log", O_WRONLY | O_CREAT | O_APPEND, 0644);
        if (fd < 0) fd = open("/tmp/xtorr-worker.log", O_WRONLY | O_CREAT | O_APPEND, 0644);
        if (fd >= 0) { dup2(fd, 1); dup2(fd, 2); close(fd); }
        char sp[16];
        snprintf(sp, sizeof sp, "%d", g_stream_port);
        if (g_portal_peer[0])
            execl(g_argv0, "xtorr", "--magnet", magnet, "--port", sp, "--strict", "--worker",
                  "--peer", g_portal_peer, (char *)NULL);
        execl(g_argv0, "xtorr", "--magnet", magnet, "--port", sp, "--strict", "--worker", (char *)NULL);
        _exit(127);
    }
    g_worker = p;
    snprintf(g_worker_mag, sizeof g_worker_mag, "%s", magnet);
    logf_("портал: воркер pid %d, поток на порту %d", (int)p, g_stream_port);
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

static void portal_reply(int fd, const char *body) {
    char hdr[256];
    int n = snprintf(hdr, sizeof hdr,
                     "HTTP/1.1 200 OK\r\nContent-Type: text/xml; charset=utf-8\r\n"
                     "Content-Length: %zu\r\nConnection: close\r\n\r\n",
                     strlen(body));
    send_all(fd, hdr, (size_t)n);
    send_all(fd, body, strlen(body));
}

/* история как готовый XML-блок (hist_item_xml сам берёт мьютекс) */
static size_t hist_all_xml(char *body, size_t cap) {
    int have = g_nhist;
    size_t o = (size_t)snprintf(body, cap, "<MediaContainer size=\"%d\" totalSize=\"%d\">\n", have, have);
    for (int i = 0; i < have && o < cap - 1024; i++) {
        char item[1024];
        hist_item_xml(item, sizeof item, i);
        o += (size_t)snprintf(body + o, cap - o, "%s\n", item);
    }
    return o;
}

/* разделы: запросы-заготовки, реальная работа — поиск */
static const struct { const char *key; const char *title; const char *query; } SECTIONS[] = {
    { "trendy", "Новинки", "1080p" },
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
    case 0: return strstr(low, "2025") || strstr(low, "2026") ? 1 : 0;
    case 1: return (strstr(low, "bdrip") || strstr(low, "bdremux") || strstr(low, "web-dl") ||
                    strstr(low, "webrip") || strstr(low, "dvdrip")) ? 1 : 0;
    case 3: return (strstr(low, "сезон") || strstr(low, "сериал") || strstr(low, "s01") ||
                    strstr(low, "s02") || strstr(low, "s03")) ? 1 : 0;
    }
    return 1;
}

static int low_eq(const char *a, const char *b) {
    for (;; a++, b++) {
        unsigned char ca = (unsigned char)((*a >= 'A' && *a <= 'Z') ? *a + 32 : *a);
        unsigned char cb = (unsigned char)((*b >= 'A' && *b <= 'Z') ? *b + 32 : *b);
        if (ca != cb) return 0;
        if (!ca) return 1;
    }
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
    if (settimeofday(&tv, NULL) != 0) return 0;
    if (!quiet) logf_("часы: подтянуты по серверу (%+lld с)", d);
    return 1;
}

static void time_sync_from_server(int quiet) {
    time_set_from(tls_server_time(), quiet);
}

static void lower_copy(const char *src, char *dst, size_t cap) {
    size_t j = 0;
    for (const char *s = src; *s && j + 1 < cap; s++)
        dst[j++] = (char)((*s >= 'A' && *s <= 'Z') ? *s + 32 : *s);
    dst[j] = 0;
}

/* раздачи одного фильма — одна карточка, а сами раздачи станут списком источников */
static void films_build(void) {
    g_nfilms = 0;
    for (int i = 0; i < g_ncat && g_nfilms < FILM_MAX; i++) {
        char low[200];
        lower_copy(g_cat[i].film, low, sizeof low);
        int f = -1;
        for (int k = 0; k < g_nfilms; k++)
            if (!strcmp(g_films[k].low, low)) { f = k; break; }
        if (f < 0) {
            f = g_nfilms++;
            memset(&g_films[f], 0, sizeof g_films[f]);
            snprintf(g_films[f].low, sizeof g_films[f].low, "%s", low);
            if (g_cat[i].year > 1900)
                snprintf(g_films[f].title, sizeof g_films[f].title, "%s (%d)", g_cat[i].film, g_cat[i].year);
            else
                snprintf(g_films[f].title, sizeof g_films[f].title, "%s", g_cat[i].film);
            g_films[f].first = i;
        }
        g_films[f].count++;
        if (g_cat[i].quality > g_films[f].bestq) g_films[f].bestq = g_cat[i].quality;
    }
}

static int cat_fill_sec(int sec, const char *query) {
    static jres_t res[256];
    static pthread_mutex_t rm = PTHREAD_MUTEX_INITIALIZER;
    int total = 0;
    pthread_mutex_lock(&rm);
    int n = indexer_search(query, res, 256, &total, 1080, 1, 1, 0);
    pthread_mutex_lock(&g_cat_m);
    g_ncat = 0;
    for (int i = 0; i < n && g_ncat < CAT_MAX; i++) {
        if (!sec_match(sec, res[i].title)) continue;
        cat_item_t *c = &g_cat[g_ncat++];
        snprintf(c->title, sizeof c->title, "%s", res[i].title);
        snprintf(c->film, sizeof c->film, "%s", res[i].name[0] ? res[i].name : res[i].title);
        snprintf(c->magnet, sizeof c->magnet, "%s", res[i].magnet);
        snprintf(c->tracker, sizeof c->tracker, "%s", res[i].tracker);
        snprintf(c->codec, sizeof c->codec, "%s", res[i].codec);
        c->size = res[i].size;
        c->seeds = res[i].seeds;
        c->year = res[i].year;
        c->quality = res[i].quality;
    }
    films_build();
    int have = g_ncat;
    pthread_mutex_unlock(&g_cat_m);
    pthread_mutex_unlock(&rm);
    return have;
}

static void portal_request(int fd) {
    char req[8192];
    int n = 0;
    while (n < (int)sizeof req - 1) {
        if (readn_to(fd, req + n, 1, 5000) != 1) break;
        if (req[n] == '\n' && n >= 3 && req[n - 1] == '\r' && req[n - 2] == '\n' && req[n - 3] == '\r') break;
        n++;
    }
    req[n] = 0;

    char path[1024] = "";
    if (sscanf(req, "%*s %1023s", path) != 1) { close(fd); return; }
    char *q = strchr(path, '?');
    if (q) *q++ = 0;
    else q = "";

    static char body[64 * 1024];
    static pthread_mutex_t bm = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&bm);
    body[0] = 0;

    if (!strcmp(path, "/") || !strcmp(path, "/status") || !strcmp(path, "/identity")) {
        snprintf(body, sizeof body,
                 "<MediaContainer machineIdentifier=\"xreal-xtorr\" signedIn=\"1\" configured=\"1\"/>\n");
    } else if (!strcmp(path, "/library/sections")) {
        size_t o = 0;
        o += (size_t)snprintf(body + o, sizeof body - o, "<MediaContainer size=\"%zu\">\n",
                              sizeof SECTIONS / sizeof SECTIONS[0]);
        for (size_t i = 0; i < sizeof SECTIONS / sizeof SECTIONS[0]; i++)
            o += (size_t)snprintf(body + o, sizeof body - o,
                                  "<Directory key=\"%s\" type=\"movie\" title=\"%s\"/>\n",
                                  SECTIONS[i].key, SECTIONS[i].title);
        snprintf(body + o, sizeof body - o, "</MediaContainer>\n");
    } else if (!strncmp(path, "/library/sections/", 18) && !strcmp(path + strlen(path) - 4, "/all")) {
        char sec[32] = "";
        sscanf(path + 18, "%31[^/]", sec);
        const char *query = NULL;
        int is_recent = 0, secidx = -1;
        for (size_t i = 0; i < sizeof SECTIONS / sizeof SECTIONS[0]; i++)
            if (!strcmp(sec, SECTIONS[i].key)) {
                query = SECTIONS[i].query;
                is_recent = (query == NULL);
                secidx = (int)i;
            }
        if (is_recent) {
            size_t o = hist_all_xml(body, sizeof body);
            snprintf(body + o, sizeof body - o, "</MediaContainer>\n");
            portal_reply(fd, body);
            pthread_mutex_unlock(&bm);
            close(fd);
            return;
        }
        int have = 0;
        if (query) have = cat_fill_sec(secidx, query);
        if (have == 0 && g_nhist > 0) {
            size_t ho = hist_all_xml(body, sizeof body);
            snprintf(body + ho, sizeof body - ho, "</MediaContainer>\n");
            portal_reply(fd, body);
            pthread_mutex_unlock(&bm);
            close(fd);
            return;
        }
        /* карточка — фильм; раздачи одного фильма клиент увидит после нажатия */
        size_t o = (size_t)snprintf(body, sizeof body, "<MediaContainer size=\"%d\" totalSize=\"%d\">\n",
                                    g_nfilms, g_nfilms);
        for (int i = 0; i < g_nfilms && o < sizeof body - 1024; i++) {
            char esc[600];
            xml_esc(g_films[i].title, esc, sizeof esc);
            char sum[96];
            int c = g_films[i].count, m10 = c % 10, m100 = c % 100;
            const char *word = "источников";
            if (m10 == 1 && m100 != 11) word = "источник";
            else if (m10 >= 2 && m10 <= 4 && (m100 < 12 || m100 > 14)) word = "источника";
            if (c > 1) snprintf(sum, sizeof sum, "%d %s · до %dp", c, word, g_films[i].bestq);
            else snprintf(sum, sizeof sum, "1080p · один источник");
            o += (size_t)snprintf(body + o, sizeof body - o,
                                  "<Video ratingKey=\"f%d\" key=\"/library/metadata/f%d/children\" type=\"show\" "
                                  "title=\"%s\" summary=\"%s\"/>\n", i, i, esc, sum);
        }
        snprintf(body + o, sizeof body - o, "</MediaContainer>\n");
    } else if (!strcmp(path, "/hubs/search") || !strcmp(path, "/search")) {
        char query[256] = "";
        qs_get(q, "query", query, sizeof query);
        int have = query[0] ? cat_fill(query, 1080, 0, 40) : 0;
        logf_("портал: поиск \"%s\" -> %d", query, have);
        size_t o = (size_t)snprintf(body, sizeof body, "<MediaContainer size=\"%d\" totalSize=\"%d\">\n", have, have);
        for (int i = 0; i < have && o < sizeof body - 1024; i++) {
            char item[1024];
            cat_item_xml(item, sizeof item, i);
            o += (size_t)snprintf(body + o, sizeof body - o, "%s\n", item);
        }
        snprintf(body + o, sizeof body - o, "</MediaContainer>\n");
    } else if (!strncmp(path, "/library/metadata/f", 19) && strstr(path, "/children")) {
        /* источники выбранного фильма: каждая раздача — отдельная строка */
        int fi = atoi(path + 19);
        size_t o;
        pthread_mutex_lock(&g_cat_m);
        if (fi < 0 || fi >= g_nfilms) {
            o = (size_t)snprintf(body, sizeof body, "<MediaContainer size=\"0\"/>\n");
        } else {
            o = (size_t)snprintf(body, sizeof body, "<MediaContainer size=\"%d\">\n", g_films[fi].count);
            for (int i = 0; i < g_ncat && o + 1600 < sizeof body; i++) {
                if (!low_eq(g_cat[i].film, g_films[fi].low)) continue;
                char esc[600];
                xml_esc(g_cat[i].title, esc, sizeof esc);
                char tt[96], sum[200];
                snprintf(tt, sizeof tt, "%dp · %s · %s", g_cat[i].quality,
                         g_cat[i].codec[0] ? g_cat[i].codec : "?", g_cat[i].tracker);
                if (g_cat[i].seeds > 0)
                    snprintf(sum, sizeof sum, "%.1f ГБ · сидов %lld · %s", g_cat[i].size / 1073741824.0,
                             g_cat[i].seeds, esc);
                else
                    snprintf(sum, sizeof sum, "%.1f ГБ · %s", g_cat[i].size / 1073741824.0, esc);
                o += (size_t)snprintf(body + o, sizeof body - o,
                                      "<Video ratingKey=\"x%d\" key=\"/library/metadata/x%d\" type=\"movie\" "
                                      "title=\"%s\" summary=\"%s\"/>\n", i, i, tt, sum);
            }
        }
        pthread_mutex_unlock(&g_cat_m);
        if (body) snprintf(body + o, sizeof body - o, "</MediaContainer>\n");
    } else if (!strncmp(path, "/library/metadata/", 18)) {
        int idx = atoi(path + 19);
        int is_hist = path[18] == 'h';
        if (path[18] == 'f') {
            /* карточка фильма: клиент сразу попросит /children со списком источников */
            int ok = 0;
            char esc[600] = "";
            int cnt = 0, bq = 0;
            pthread_mutex_lock(&g_cat_m);
            if (idx >= 0 && idx < g_nfilms) {
                ok = 1;
                xml_esc(g_films[idx].title, esc, sizeof esc);
                cnt = g_films[idx].count;
                bq = g_films[idx].bestq;
            }
            pthread_mutex_unlock(&g_cat_m);
            if (!ok) snprintf(body, sizeof body, "<MediaContainer size=\"0\"/>\n");
            else snprintf(body, sizeof body,
                          "<MediaContainer size=\"1\">\n"
                          "<Video ratingKey=\"f%d\" key=\"/library/metadata/f%d\" type=\"show\" title=\"%s\" "
                          "summary=\"%d источников · до %dp\"/>\n</MediaContainer>\n", idx, idx, esc, cnt, bq);
            if (!body) {}
            goto meta_done;
        }
        char title[600] = "", mag[900] = "", cc[8] = "?";
        int ok = 0, cq = 0;
        long long pos = 0, dur = 0, cs = 0;
        if (is_hist) {
            pthread_mutex_lock(&g_hist_m);
            if (idx >= 0 && idx < g_nhist) {
                ok = 1;
                xml_esc(g_hist[idx].title, title, sizeof title);
                snprintf(mag, sizeof mag, "%s", g_hist[idx].magnet);
                pos = g_hist[idx].pos_ms;
                dur = g_hist[idx].dur_ms;
                cq = g_hist[idx].quality;
                cs = g_hist[idx].size;
                snprintf(cc, sizeof cc, "%s", g_hist[idx].codec);
            }
            pthread_mutex_unlock(&g_hist_m);
        } else {
            pthread_mutex_lock(&g_cat_m);
            if (idx >= 0 && idx < g_ncat) {
                ok = 1;
                xml_esc(g_cat[idx].title, title, sizeof title);
                snprintf(mag, sizeof mag, "%s", g_cat[idx].magnet);
                cq = g_cat[idx].quality;
                cs = g_cat[idx].size;
                snprintf(cc, sizeof cc, "%s", g_cat[idx].codec);
            }
            pthread_mutex_unlock(&g_cat_m);
        }
        if (!ok) {
            snprintf(body, sizeof body, "<MediaContainer size=\"0\"/>\n");
        } else {
            worker_start(mag);
            char stream[128];
            snprintf(stream, sizeof stream, "http://127.0.0.1:%d/stream", g_stream_port);
            char rk[16];
            snprintf(rk, sizeof rk, "%c%d", is_hist ? 'h' : (path[18] == 's' ? 's' : 'x'), idx);
            snprintf(body, sizeof body,
                     "<MediaContainer size=\"1\">\n"
                     "<Video ratingKey=\"%s\" key=\"/library/metadata/%s\" type=\"movie\" title=\"%s\""
                     " duration=\"%lld\" viewOffset=\"%lld\" summary=\"%dp · %.1f ГБ · %s\">\n"
                     "<Media id=\"1\" duration=\"%lld\"><Part id=\"1\" key=\"%s\" file=\"%s\"/></Media>\n"
                     "</Video>\n</MediaContainer>\n",
                     rk, rk, title, dur, pos, cq, cs / 1073741824.0, cc, dur, stream, title);
        }
    } else if (!strcmp(path, "/library/recentlyAdded") || !strcmp(path, "/hubs/continueWatching/items")) {
        int have = g_nhist;
        size_t o = (size_t)snprintf(body, sizeof body, "<MediaContainer size=\"%d\" totalSize=\"%d\">\n", have, have);
        for (int i = 0; i < have && o < sizeof body - 1024; i++) {
            char item[1024];
            hist_item_xml(item, sizeof item, i);
            o += (size_t)snprintf(body + o, sizeof body - o, "%s\n", item);
        }
        snprintf(body + o, sizeof body - o, "</MediaContainer>\n");
    meta_done:
        ;
    } else if (!strcmp(path, "/:/timeline") || !strcmp(path, "/:/scrobble")) {
        char key[96] = "", tbuf[32] = "", dbuf[32] = "";
        qs_get(q, "key", key, sizeof key);
        if (!key[0]) qs_get(q, "ratingKey", key, sizeof key);
        qs_get(q, "time", tbuf, sizeof tbuf);
        qs_get(q, "duration", dbuf, sizeof dbuf);
        long long pos = atoll(tbuf), dur = atoll(dbuf);
        /* xreal-plex присылает key=/library/metadata/x3, бывает и просто x3 */
        char *slash = strrchr(key, '/');
        if (slash) memmove(key, slash + 1, strlen(slash + 1) + 1);
        int idx = atoi(key + 1);
        if (key[0] == 'x') {
            pthread_mutex_lock(&g_cat_m);
            if (idx >= 0 && idx < g_ncat) {
                char ih[64];
                magnet_ih(g_cat[idx].magnet, ih, sizeof ih);
                pthread_mutex_unlock(&g_cat_m);
                hist_touch(ih, g_cat[idx].title, g_cat[idx].magnet, g_cat[idx].quality,
                           g_cat[idx].size, pos, dur);
            } else {
                pthread_mutex_unlock(&g_cat_m);
            }
        } else if (key[0] == 'h') {
            pthread_mutex_lock(&g_hist_m);
            if (idx >= 0 && idx < g_nhist) {
                hist_t *h = &g_hist[idx];
                char title[280], mag[900], ih[64];
                snprintf(title, sizeof title, "%s", h->title);
                snprintf(mag, sizeof mag, "%s", h->magnet);
                snprintf(ih, sizeof ih, "%s", h->ih);
                int qual = h->quality;
                long long sz = h->size;
                pthread_mutex_unlock(&g_hist_m);
                hist_touch(ih, title, mag, qual, sz, pos, dur);
            } else {
                pthread_mutex_unlock(&g_hist_m);
            }
        }
        logf_("портал: отметка %s pos=%lld dur=%lld", key, pos, dur);
        snprintf(body, sizeof body, "<MediaContainer size=\"0\"/>\n");
    } else if (!strcmp(path, "/video/:/transcode/universal/decision")) {
        snprintf(body, sizeof body, "<MediaContainer generalDecisionCode=\"1000\" size=\"0\"/>\n");
    } else if (!strcmp(path, "/:/scrobble") || !strcmp(path, "/:/timeline")) {
        snprintf(body, sizeof body, "<MediaContainer size=\"0\"/>\n");
    } else if (!strncmp(path, "/photo/", 7)) {
        snprintf(body, sizeof body, "<MediaContainer size=\"0\"/>\n");
    } else {
        snprintf(body, sizeof body, "<MediaContainer size=\"0\"/>\n");
    }

    portal_reply(fd, body);
    pthread_mutex_unlock(&bm);
    close(fd);
}

static void *portal_conn(void *arg) {
    portal_request((int)(intptr_t)arg);
    return NULL;
}

static void portal_signal(int sig) {
    (void)sig;
    if (g_worker) { kill(g_worker, SIGTERM); usleep(200000); kill(g_worker, SIGKILL); }
    _exit(0);
}

static int portal_run(int port) {
    g_stream_port = port + 1;
    signal(SIGTERM, portal_signal);
    signal(SIGINT, portal_signal);
    indexer_base();
    hist_dir();
    hist_load();
    int ls = socket(AF_INET, SOCK_STREAM, 0);
    int one = 1;
    setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_port = htons((uint16_t)port);
    sa.sin_addr.s_addr = htonl(g_bind_addr);
    if (bind(ls, (struct sockaddr *)&sa, sizeof sa) < 0) {
        logf_("портал: bind %d: %s", port, strerror(errno));
        return 1;
    }
    listen(ls, 8);
    logf_("портал: http://169.254.1.1:%d (поток на %d)", port, g_stream_port);
    while (!g_stop) {
        struct pollfd pf = { ls, POLLIN, 0 };
        if (poll(&pf, 1, 500) <= 0) continue;
        int c = accept(ls, NULL, NULL);
        if (c < 0) continue;
        pthread_t th;
        pthread_attr_t at;
        pthread_attr_init(&at);
        pthread_attr_setstacksize(&at, 512 * 1024);
        if (pthread_create(&th, &at, portal_conn, (void *)(intptr_t)c) == 0) pthread_detach(th);
        else close(c);
        pthread_attr_destroy(&at);
    }
    return 0;
}

int main(int argc, char **argv) {
    const char *torrent = NULL, *magnet = NULL, *fname = NULL, *workdir = "/usrdata/xtorr";
    const char *search = NULL;
    int pick = -1, maxq = 1080, sdr_only = 1, allow_unknown = 1;
    int port = 8090, want_file = -1, want_peers = MAXPEERS;
    long long win_mb = 48;

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--torrent") && i + 1 < argc) torrent = argv[++i];
        else if (!strcmp(argv[i], "--magnet") && i + 1 < argc) magnet = argv[++i];
        else if (!strcmp(argv[i], "--search") && i + 1 < argc) search = argv[++i];
        else if (!strcmp(argv[i], "--pick") && i + 1 < argc) pick = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--quality") && i + 1 < argc) maxq = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--portal")) { g_portal = 1; g_net_timeout = 3000; }
        else if (!strcmp(argv[i], "--worker")) g_is_worker = 1;
        else if (!strcmp(argv[i], "--time-sync")) {
            /* разово: взять дату с сервера и выставить часы (зовётся из net.sh) */
            g_time_sync = 1;
            if (i + 1 < argc && argv[i + 1][0] != '-') snprintf(g_time_url, sizeof g_time_url, "%s", argv[++i]);
        }
        else if (!strcmp(argv[i], "--portal-peer") && i + 1 < argc) {
            snprintf(g_portal_peer, sizeof g_portal_peer, "%s", argv[++i]);
        } else if (!strcmp(argv[i], "--seed-magnet") && i + 1 < argc) {
            /* тестовая запись в каталоге: проверить портал без интернета */
            if (g_ncat < CAT_MAX) {
                cat_item_t *c = &g_cat[g_ncat];
                snprintf(c->title, sizeof c->title, "тестовая раздача %d", g_ncat);
                snprintf(c->magnet, sizeof c->magnet, "%s", argv[++i]);
                snprintf(c->codec, sizeof c->codec, "%s", "x264");
                c->quality = 1080;
                g_ncat++;
            } else {
                i++;
            }
        }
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
    if (g_time_sync) {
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
                printf("часы: %s, %s\n", moved ? "выставлены по серверу" : "уже верные",
                       urls[i]);
                return 0;
            }
        }
        printf("часы: сервер времени недоступен\n");
        return 1;
    }
    if (g_portal) return portal_run(port);
    if (!torrent && !magnet && !search) { usage(); return 2; }
    g_port = port;
    if (want_peers > MAXPEERS) want_peers = MAXPEERS;

    signal(SIGPIPE, SIG_IGN);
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
        if (!S.mem) { logf_("нет %lld МБ под буфер", S.memsize >> 20); return 1; }
        S.ram = 1;
        logf_("буфер: %.0f МБ в ОЗУ, %d кусков вперёд", S.memsize / 1048576.0, S.ring);
    }

    pthread_t th;
    pthread_create(&th, NULL, tracker_thread, NULL);
    pthread_detach(th);

    /* кодек проверяем в отдельном потоке: пиры качают только после того,
     * как основной цикл их поднимет, — иначе проба сидит на пустом буфере */
    if (!g_download) {
        if (g_probe) {
            pthread_t pt;
            if (pthread_create(&pt, NULL, probe_thread, NULL) == 0) pthread_detach(pt);
            else g_probe_done = 1;
        } else {
            g_probe_done = 1;
        }
        /* порт занимаем сразу: плеер подключается, пока идёт проба, и ждёт в
         * обработчике, а не получает отказ в соединении */
        pthread_t hs;
        if (pthread_create(&hs, NULL, http_server, (void *)(intptr_t)g_port) == 0) pthread_detach(hs);
        g_http_started = 1;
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
                if (g_cand[c].tried && now_ms() - g_cand[c].tried < 15000) continue;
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
            pthread_t pth;
            if (pthread_create(&pth, NULL, peer_thread, sp) == 0) {
                pthread_detach(pth);
            } else {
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
