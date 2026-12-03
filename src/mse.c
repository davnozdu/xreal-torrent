/* Message Stream Encryption: DH-768 + RC4, сторона инициатора. */
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <unistd.h>
#include <fcntl.h>
#include <poll.h>
#include <errno.h>
#include <time.h>
#include <sys/socket.h>

#include "bearssl.h"
#include "inner.h"
#include "mse.h"

#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

static const unsigned char DH_P[96] = {
    0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xFF,0xC9,0x0F,0xDA,0xA2,0x21,0x68,0xC2,0x34,
    0xC4,0xC6,0x62,0x8B,0x80,0xDC,0x1C,0xD1,0x29,0x02,0x4E,0x08,0x8A,0x67,0xCC,0x74,
    0x02,0x0B,0xBE,0xA6,0x3B,0x13,0x9B,0x22,0x51,0x4A,0x08,0x79,0x8E,0x34,0x04,0xDD,
    0xEF,0x95,0x19,0xB3,0xCD,0x3A,0x43,0x1B,0x30,0x2B,0x0A,0x6D,0xF2,0x5F,0x14,0x37,
    0x4F,0xE1,0x35,0x6D,0x6D,0x51,0xC2,0x45,0xE4,0x85,0xB5,0x76,0x62,0x5E,0x7E,0xC6,
    0xF4,0x4C,0x42,0xE9,0xA6,0x3A,0x36,0x21,0x00,0x00,0x00,0x00,0x00,0x09,0x05,0x63
};

static void rnd(void *buf, size_t n) {
    int fd = open("/dev/urandom", O_RDONLY);
    size_t got = 0;
    if (fd >= 0) {
        while (got < n) {
            ssize_t r = read(fd, (unsigned char *)buf + got, n - got);
            if (r <= 0) break;
            got += (size_t)r;
        }
        close(fd);
    }
    if (got < n) {                       /* запасной вариант: время + rand */
        srand((unsigned)time(NULL) ^ (unsigned)getpid());
        for (; got < n; got++) ((unsigned char *)buf)[got] = (unsigned char)rand();
    }
}

static void rc4_init(mse_rc4_t *r, const unsigned char *key, size_t klen) {
    for (int i = 0; i < 256; i++) r->s[i] = (unsigned char)i;
    unsigned char j = 0;
    for (int i = 0; i < 256; i++) {
        j = (unsigned char)(j + r->s[i] + key[i % klen]);
        unsigned char t = r->s[i]; r->s[i] = r->s[j]; r->s[j] = t;
    }
    r->i = r->j = 0;
    unsigned char dump[1024];
    memset(dump, 0, sizeof dump);
    mse_crypt(r, dump, sizeof dump);     /* отбрасываем первые 1024 байта */
}

void mse_crypt(mse_rc4_t *r, unsigned char *buf, size_t n) {
    unsigned char i = r->i, j = r->j;
    for (size_t k = 0; k < n; k++) {
        i = (unsigned char)(i + 1);
        j = (unsigned char)(j + r->s[i]);
        unsigned char t = r->s[i]; r->s[i] = r->s[j]; r->s[j] = t;
        buf[k] ^= r->s[(unsigned char)(r->s[i] + r->s[j])];
    }
    r->i = i; r->j = j;
}

static void sha1_cat(unsigned char out[20], const void *a, size_t al,
                     const void *b, size_t bl, const void *c, size_t cl) {
    br_sha1_context cx;
    br_sha1_init(&cx);
    br_sha1_update(&cx, a, al);
    if (b) br_sha1_update(&cx, b, bl);
    if (c) br_sha1_update(&cx, c, cl);
    br_sha1_out(&cx, out);
}

static int send_n(int fd, const void *buf, size_t n) {
    const unsigned char *p = buf;
    while (n) {
        ssize_t w = send(fd, p, n, MSG_NOSIGNAL);
        if (w <= 0) { if (errno == EINTR) continue; return -1; }
        p += w; n -= (size_t)w;
    }
    return 0;
}

static long long mono_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000LL + ts.tv_nsec / 1000000;
}

/* прочитать ровно n байт до дедлайна */
static int recv_n(int fd, void *buf, size_t n, long long deadline) {
    unsigned char *p = buf;
    while (n) {
        long long left = deadline - mono_ms();
        if (left <= 0) return -1;
        struct pollfd pf = { fd, POLLIN, 0 };
        int pr = poll(&pf, 1, (int)left);
        if (pr == 0) return -1;
        if (pr < 0) { if (errno == EINTR) continue; return -1; }
        ssize_t r = recv(fd, p, n, 0);
        if (r <= 0) { if (r < 0 && (errno == EINTR || errno == EAGAIN)) continue; return -1; }
        p += r; n -= (size_t)r;
    }
    return 0;
}

int mse_handshake(int fd, const unsigned char ih[20], mse_t *m, int timeout_ms) {
    long long deadline = mono_ms() + timeout_ms;
    uint32_t P[32], X[32], T1[32], T2[32];
    unsigned char xa[20], ya[96], yb[96], S[96];

    br_i31_decode(P, DH_P, sizeof DH_P);
    uint32_t m0i = br_i31_ninv31(P[1]);

    /* Ya = 2^Xa mod P */
    rnd(xa, sizeof xa);
    xa[0] |= 0x80;
    {
        unsigned char two = 2;
        br_i31_decode_reduce(X, &two, 1, P);
        br_i31_modpow(X, xa, sizeof xa, P, m0i, T1, T2);
        br_i31_encode(ya, sizeof ya, X);
    }
    unsigned char out[96 + 512];
    unsigned char rb[2];
    rnd(rb, 2);
    size_t padlen = (size_t)(((rb[0] << 8) | rb[1]) % 513);
    memcpy(out, ya, 96);
    rnd(out + 96, padlen);
    if (send_n(fd, out, 96 + padlen)) return -1;

    /* Yb → общий секрет S = Yb^Xa mod P */
    if (recv_n(fd, yb, sizeof yb, deadline)) return -1;
    br_i31_decode_reduce(X, yb, sizeof yb, P);
    br_i31_modpow(X, xa, sizeof xa, P, m0i, T1, T2);
    br_i31_encode(S, sizeof S, X);

    /* req1, req2^req3, ENCRYPT(VC, provide, padC, IA) */
    unsigned char h1[20], h2[20], h3[20], key[20];
    sha1_cat(h1, "req1", 4, S, 96, NULL, 0);
    sha1_cat(h2, "req2", 4, ih, 20, NULL, 0);
    sha1_cat(h3, "req3", 4, S, 96, NULL, 0);
    for (int i = 0; i < 20; i++) h2[i] ^= h3[i];

    sha1_cat(key, "keyA", 4, S, 96, ih, 20);
    rc4_init(&m->enc, key, 20);
    sha1_cat(key, "keyB", 4, S, 96, ih, 20);
    rc4_init(&m->dec, key, 20);

    unsigned char msg[20 + 20 + 8 + 4 + 2 + 2];
    memcpy(msg, h1, 20);
    memcpy(msg + 20, h2, 20);
    unsigned char *e = msg + 40;
    memset(e, 0, 8);                        /* VC */
    e[8] = 0; e[9] = 0; e[10] = 0; e[11] = 3;   /* crypto_provide: plaintext | RC4 */
    e[12] = 0; e[13] = 0;                   /* len(PadC) */
    e[14] = 0; e[15] = 0;                   /* len(IA) */
    mse_crypt(&m->enc, e, 16);
    if (send_n(fd, msg, 56)) return -1;

    /* ищем ENCRYPT(VC) в потоке пира: сначала идёт PadB до 512 байт */
    unsigned char vc[8];
    {
        mse_rc4_t probe = m->dec;
        memset(vc, 0, 8);
        mse_crypt(&probe, vc, 8);          /* ожидаемые 8 байт шифртекста для нулевого VC */
    }
    unsigned char win[8];
    if (recv_n(fd, win, 8, deadline)) return -1;
    int found = 0;
    for (int skipped = 0; skipped <= 512; skipped++) {
        if (!memcmp(win, vc, 8)) { found = 1; break; }
        unsigned char c;
        if (recv_n(fd, &c, 1, deadline)) return -1;
        memmove(win, win + 1, 7);
        win[7] = c;
    }
    if (!found) return -1;
    mse_crypt(&m->dec, win, 8);            /* продвигаем поток дешифровки за VC */

    unsigned char tail[6];
    if (recv_n(fd, tail, 6, deadline)) return -1;
    mse_crypt(&m->dec, tail, 6);
    uint32_t sel = (uint32_t)tail[0] << 24 | (uint32_t)tail[1] << 16 | (uint32_t)tail[2] << 8 | tail[3];
    unsigned padd = (unsigned)tail[4] << 8 | tail[5];
    if (padd > 512) return -1;
    if (padd) {
        unsigned char pd[512];
        if (recv_n(fd, pd, padd, deadline)) return -1;
        mse_crypt(&m->dec, pd, padd);
    }
    if (sel == 2) m->rc4 = 1;
    else if (sel == 1) m->rc4 = 0;
    else return -1;
    return 0;
}
