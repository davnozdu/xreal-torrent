/*
 * xtseed - тестовый сид для xtorr: отдаёт один файл по BitTorrent-протоколу.
 * Не нужен в очках; живёт на Mac/NAS, чтобы проверять клиент без интернета.
 *
 *   xtseed --meta file.mp4.torrent.meta [--port 6881] [--throttle KB/s]
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>

#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif

static int send_all(int fd, const void *buf, size_t n) {
    const unsigned char *p = buf;
    while (n) {
        ssize_t w = send(fd, p, n, MSG_NOSIGNAL);
        if (w <= 0) { if (errno == EINTR) continue; return -1; }
        p += w; n -= (size_t)w;
    }
    return 0;
}

static int readn(int fd, void *buf, size_t n) {
    unsigned char *p = buf;
    while (n) {
        ssize_t r = recv(fd, p, n, 0);
        if (r <= 0) { if (errno == EINTR) continue; return -1; }
        p += r; n -= (size_t)r;
    }
    return 0;
}

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

int main(int argc, char **argv) {
    const char *meta = NULL, *file = NULL, *torrent = NULL;
    int port = 6881, throttle_kb = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--meta") && i + 1 < argc) meta = argv[++i];
        else if (!strcmp(argv[i], "--file") && i + 1 < argc) file = argv[++i];
        else if (!strcmp(argv[i], "--torrent") && i + 1 < argc) torrent = argv[++i];
        else if (!strcmp(argv[i], "--port") && i + 1 < argc) port = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--throttle") && i + 1 < argc) throttle_kb = atoi(argv[++i]);
    }
    if (!meta) { fprintf(stderr, "usage: xtseed --meta f.meta [--port 6881] [--throttle KB/s]\n"); return 2; }

    unsigned char ih[20] = {0};
    long long plen = 0, len = 0, npieces = 0;
    char filebuf[512] = {0};
    FILE *m = fopen(meta, "r");
    if (!m) { perror("meta"); return 1; }
    char line[600];
    while (fgets(line, sizeof line, m)) {
        if (!strncmp(line, "IH=", 3)) {
            for (int i = 0; i < 20; i++) ih[i] = (unsigned char)(hexval(line[3 + i * 2]) * 16 + hexval(line[4 + i * 2]));
        } else if (!strncmp(line, "PLEN=", 5)) plen = atoll(line + 5);
        else if (!strncmp(line, "LEN=", 4)) len = atoll(line + 4);
        else if (!strncmp(line, "FILE=", 5)) { snprintf(filebuf, sizeof filebuf, "%s", line + 5); filebuf[strcspn(filebuf, "\r\n")] = 0; }
    }
    fclose(m);
    if (!file) file = filebuf;
    if (!plen || !len || !file[0]) { fprintf(stderr, "meta: неполный\n"); return 1; }
    npieces = (len + plen - 1) / plen;

    int fd = open(file, O_RDONLY);
    if (fd < 0) { perror(file); return 1; }

    /* метаданные для ut_metadata: сырой info-словарь из .torrent */
    unsigned char *md = NULL;
    long mdlen = 0;
    if (torrent) {
        FILE *tf = fopen(torrent, "rb");
        if (tf) {
            static unsigned char tbuf[1 << 22];
            size_t tn = fread(tbuf, 1, sizeof tbuf, tf);
            fclose(tf);
            unsigned char *p = memmem(tbuf, tn, "4:infod", 7);
            if (p) {
                unsigned char *q = p + 6;      /* на 'd' */
                int depth = 0;
                unsigned char *r = q;
                while (r < tbuf + tn) {
                    if (*r == 'd' || *r == 'l') depth++;
                    else if (*r == 'e') { if (--depth == 0) { r++; break; } }
                    else if (*r == 'i') { while (r < tbuf + tn && *r != 'e') r++; }
                    else if (*r >= '0' && *r <= '9') {
                        char *colon = memchr(r, ':', (size_t)(tbuf + tn - r));
                        if (!colon) break;
                        r = (unsigned char *)colon + 1 + strtol((char *)r, NULL, 10);
                        continue;
                    }
                    r++;
                }
                md = q;
                mdlen = (long)(r - q);
                fprintf(stderr, "xtseed: метаданные %ld байт\n", mdlen);
            }
        }
    }

    int ls = socket(AF_INET, SOCK_STREAM, 0);
    int one = 1;
    setsockopt(ls, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    struct sockaddr_in sa;
    memset(&sa, 0, sizeof sa);
    sa.sin_family = AF_INET;
    sa.sin_port = htons((uint16_t)port);
    sa.sin_addr.s_addr = INADDR_ANY;
    if (bind(ls, (struct sockaddr *)&sa, sizeof sa) < 0) { perror("bind"); return 1; }
    listen(ls, 8);
    fprintf(stderr, "xtseed: %s, %lld Б, кусок %lld, %lld кусков, порт %d\n", file, len, plen, npieces, port);
    fflush(stderr);

    for (;;) {
        int c = accept(ls, NULL, NULL);
        if (c < 0) continue;
        setsockopt(c, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);

        unsigned char hs[68];
        if (readn(c, hs, sizeof hs)) { close(c); continue; }
        if (hs[0] != 19 || memcmp(hs + 1, "BitTorrent protocol", 19) || memcmp(hs + 28, ih, 20)) {
            fprintf(stderr, "xtseed: чужой handshake\n");
            close(c);
            continue;
        }
        unsigned char rhs[68];
        memset(rhs, 0, sizeof rhs);
        rhs[0] = 19;
        memcpy(rhs + 1, "BitTorrent protocol", 19);
        memcpy(rhs + 28, ih, 20);
        memcpy(rhs + 48, "-XS0100-seedseedseed", 20);
        if (md) rhs[25] = 0x10;         /* extension protocol: reserved[5] */
        if (send_all(c, rhs, sizeof rhs)) { close(c); continue; }

        /* bitfield: все куски свои */
        int nbytes = (int)((npieces + 7) / 8);
        unsigned char *bf = calloc((size_t)nbytes + 5, 1);
        memset(bf + 5, 0xff, (size_t)nbytes);   /* данные идут после 4+1 заголовка */
        uint32_t l = htonl((uint32_t)nbytes + 1);
        memcpy(bf, &l, 4);
        bf[4] = 5;
        if (send_all(c, bf, (size_t)nbytes + 5)) { free(bf); close(c); continue; }
        free(bf);
        fprintf(stderr, "xtseed: клиент подключился, раздаю\n");
        fflush(stderr);

        int interested = 0;
        unsigned char *pbuf = malloc(65536 + 13);
        long long served = 0;
        for (;;) {
            uint32_t ml;
            if (readn(c, &ml, 4)) break;
            ml = ntohl(ml);
            if (ml == 0) continue;
            if (ml > 65536 + 13) break;
            if (readn(c, pbuf, ml)) break;
            unsigned char id = pbuf[0];
            if (id == 2) {                       /* interested -> unchoke */
                interested = 1;
                unsigned char u[5] = {0, 0, 0, 1, 1};
                if (send_all(c, u, 5)) break;
            } else if (id == 6 && ml == 13) {    /* request */
                int idx = (int)((uint32_t)pbuf[1] << 24 | pbuf[2] << 16 | pbuf[3] << 8 | pbuf[4]);
                int off = (int)((uint32_t)pbuf[5] << 24 | pbuf[6] << 16 | pbuf[7] << 8 | pbuf[8]);
                int blen = (int)((uint32_t)pbuf[9] << 24 | pbuf[10] << 16 | pbuf[11] << 8 | pbuf[12]);
                long long abs = (long long)idx * plen + off;
                if (blen <= 0 || blen > 65536 || abs + blen > len) continue;
                unsigned char *out = malloc((size_t)blen + 13);
                uint32_t v = htonl((uint32_t)blen + 9);
                memcpy(out, &v, 4);
                out[4] = 7;
                v = htonl((uint32_t)idx);
                memcpy(out + 5, &v, 4);
                v = htonl((uint32_t)off);
                memcpy(out + 9, &v, 4);
                ssize_t r = pread(fd, out + 13, (size_t)blen, abs);
                if (r != blen) { free(out); break; }
                if (send_all(c, out, (size_t)blen + 13)) { free(out); break; }
                free(out);
                served += blen;
                if (throttle_kb > 0) usleep((useconds_t)((long long)blen * 1000000 / (throttle_kb * 1024)));
            } else if (id == 3) {
                interested = 0;
            } else if (id == 20 && ml >= 2 && md) {
                unsigned char ext = pbuf[1];
                unsigned char *pl = pbuf + 2;
                int pn = (int)ml - 2;
                if (ext == 0) {
                    /* их handshake — отвечаем своим с ut_metadata=1 */
                    char hs[160];
                    int hsn = snprintf(hs, sizeof hs,
                        "d1:md11:ut_metadatai1:ee13:metadata_sizei%lde1:v12:xtseed/1.0e", mdlen);
                    unsigned char out[200];
                    uint32_t v = htonl((uint32_t)(2 + hsn));
                    memcpy(out, &v, 4);
                    out[4] = 20;
                    out[5] = 0;
                    memcpy(out + 6, hs, (size_t)hsn);
                    if (send_all(c, out, (size_t)(6 + hsn))) break;
                    fprintf(stderr, "xtseed: отдал ext handshake\n");
                } else if (ext == 1 && pn > 4) {
                    /* {"msg_type":0,"piece":N} */
                    long piece = -1;
                    char *pk = memmem(pl, (size_t)pn, "5:piecei", 8);
                    if (pk) piece = strtol(pk + 8, NULL, 10);
                    if (piece < 0) continue;
                    long off = piece * 16384, len = mdlen - off;
                    if (len <= 0) continue;
                    if (len > 16384) len = 16384;
                    char hdr[120];
                    int hn = snprintf(hdr, sizeof hdr,
                        "d8:msg_typei1e5:piecei%lde10:total_sizei%ldee", piece, mdlen);
                    unsigned char *out = malloc((size_t)(6 + hn + len));
                    uint32_t v = htonl((uint32_t)(2 + hn + len));
                    memcpy(out, &v, 4);
                    out[4] = 20;
                    out[5] = 1;
                    memcpy(out + 6, hdr, (size_t)hn);
                    memcpy(out + 6 + hn, md + off, (size_t)len);
                    int rc2 = send_all(c, out, (size_t)(6 + hn + len));
                    free(out);
                    if (rc2) break;
                    fprintf(stderr, "xtseed: метаданные кусок %ld (%ld байт)\n", piece, len);
                }
            }
            (void)interested;
        }
        fprintf(stderr, "xtseed: отдано %.1f МБ\n", served / 1048576.0);
        fflush(stderr);
        free(pbuf);
        close(c);
    }
    return 0;
}
