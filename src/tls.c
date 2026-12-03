/* tls.c - минимальный HTTPS-клиент на BearSSL (только GET, только TLS 1.2).
 *
 * Зачем: индексатор (jacred) живёт только на https, а на очках нет ни libssl,
 * ни libgnutls. BearSSL компилируется в статический бинарник (~120 КБ) и даёт
 * проверку цепочки сертификатов по вшитым корням (ISRG Root X1/X2).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#include <errno.h>
#include <time.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <netdb.h>

#include "bearssl.h"
#include "tls.h"

/* корни, сгенерированные brssl ta isrgrootx1.pem isrg-root-x2.pem */
#include "trust_anchors.h"

static int sock_read(void *ctx, unsigned char *buf, size_t len) {
    int fd = *(int *)ctx;
    ssize_t r = recv(fd, buf, len, 0);
    if (r < 0) return (errno == EINTR || errno == EAGAIN) ? 0 : -1;
    return (int)r;
}

static int sock_write(void *ctx, const unsigned char *buf, size_t len) {
    int fd = *(int *)ctx;
    ssize_t w = send(fd, buf, len, 0);
    if (w < 0) return (errno == EINTR || errno == EAGAIN) ? 0 : -1;
    return (int)w;
}

static long long ms_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000LL + ts.tv_nsec / 1000000;
}

static int parse_url(const char *url, char *host, size_t hcap, int *port, char *path, size_t pcap) {
    if (strncmp(url, "https://", 8)) return -1;
    const char *p = url + 8;
    size_t hl = strcspn(p, ":/");
    if (hl == 0 || hl >= hcap) return -1;
    memcpy(host, p, hl);
    host[hl] = 0;
    p += hl;
    *port = 443;
    if (*p == ':') {
        *port = atoi(p + 1);
        p = strchr(p, '/');
        if (!p) p = "/";
    }
    if (*p != '/') p = "/";
    snprintf(path, pcap, "%s", p);
    return 0;
}

/* GET https://host/path -> тело ответа в out (строка, NUL в конце) */
/* ---------------------------------------------------------------- дата сервера */
static time_t g_srv_time;

time_t tls_server_time(void) { return g_srv_time; }

/* "Thu, 03 Dec 2026 15:45:27 GMT" -> time_t (UTC) */
static time_t http_date_parse(const char *s) {
    static const char *mon[] = {"Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"};
    char wd[8], mo[8];
    int d = 0, y = 0, hh = 0, mm = 0, ss = 0;
    if (sscanf(s, "%3[a-zA-Z], %d %3[a-zA-Z] %d %d:%d:%d", wd, &d, mo, &y, &hh, &mm, &ss) != 7) return 0;
    int m = -1;
    for (int i = 0; i < 12; i++) if (!strcmp(mo, mon[i])) { m = i; break; }
    if (m < 0 || y < 2000 || d < 1 || d > 31) return 0;
    struct tm tm;
    memset(&tm, 0, sizeof tm);
    tm.tm_year = y - 1900; tm.tm_mon = m; tm.tm_mday = d;
    tm.tm_hour = hh; tm.tm_min = mm; tm.tm_sec = ss;
    return timegm(&tm);
}

static void grab_server_date(const char *head) {
    const char *p = head;
    while (p && *p) {
        const char *e = strstr(p, "\r\n");
        const char *line = p;
        size_t n = e ? (size_t)(e - p) : strlen(p);
        if (n > 5 && !strncasecmp(line, "date:", 5)) {
            const char *v = line + 5;
            while (*v == ' ') v++;
            time_t tt = http_date_parse(v);
            if (tt) g_srv_time = tt;
            return;
        }
        if (!e) break;
        p = e + 2;
    }
}

int tls_https_get(const char *url, char *out, size_t cap, int timeout_ms, int verbose) {
    char host[256], path[1024];
    int port = 443;
    if (parse_url(url, host, sizeof host, &port, path, sizeof path)) return -1;

    struct addrinfo hints, *res = NULL;
    char portstr[16];
    snprintf(portstr, sizeof portstr, "%d", port);
    memset(&hints, 0, sizeof hints);
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_family = AF_UNSPEC;
    if (getaddrinfo(host, portstr, &hints, &res) || !res) {
        if (verbose) fprintf(stderr, "tls: %s не разрешился\n", host);
        return -1;
    }
    int fd = -1;
    for (struct addrinfo *a = res; a; a = a->ai_next) {
        fd = socket(a->ai_family, SOCK_STREAM, 0);
        if (fd < 0) continue;
        if (connect(fd, a->ai_addr, a->ai_addrlen) == 0) break;
        close(fd);
        fd = -1;
    }
    freeaddrinfo(res);
    if (fd < 0) return -1;
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    struct timeval tv;
    tv.tv_sec = timeout_ms / 1000;
    tv.tv_usec = (timeout_ms % 1000) * 1000;
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv);

    br_ssl_client_context sc;
    br_x509_minimal_context xc;
    unsigned char iobuf[BR_SSL_BUFSIZE_BIDI];
    br_sslio_context ioc;

    br_ssl_client_init_full(&sc, &xc, TAs, TAs_NUM);
    br_ssl_engine_set_buffer(&sc.eng, iobuf, sizeof iobuf, 1);
    br_x509_minimal_set_rsa(&xc, br_ssl_engine_get_rsavrfy(&sc.eng));
    br_x509_minimal_set_ecdsa(&xc, br_ssl_engine_get_ec(&sc.eng), br_ssl_engine_get_ecdsa(&sc.eng));
    br_ssl_client_reset(&sc, host, 0);
    br_sslio_init(&ioc, &sc.eng, sock_read, &fd, sock_write, &fd);

    char req[1400];
    int rn = snprintf(req, sizeof req,
                      "GET %s HTTP/1.1\r\nHost: %s\r\nUser-Agent: xtorr/1.0\r\n"
                      "Accept: application/json\r\nConnection: close\r\n\r\n",
                      path, host);
    if (br_sslio_write_all(&ioc, req, (size_t)rn) < 0 || br_sslio_flush(&ioc) < 0) {
        close(fd);
        return -1;
    }

    /* читаем всё в out; заголовки отрезаем после */
    size_t total = 0;
    long long deadline = ms_now() + timeout_ms;
    for (;;) {
        if (total + 1 >= cap) break;
        int r = br_sslio_read(&ioc, out + total, cap - 1 - total);
        if (r < 0) break;
        if (r == 0) break;
        total += (size_t)r;
        if (ms_now() > deadline) break;
    }
    out[total] = 0;

    int bad = br_ssl_engine_last_error(&sc.eng);
    close(fd);
    if (bad != 0) {
        if (verbose) fprintf(stderr, "tls: ошибка движка %d\n", bad);
        return -1;
    }
    /* дата сервера — источник времени, если у устройства часы уехали */
    char *hdr_end = strstr(out, "\r\n\r\n");
    if (hdr_end) {
        char save = *hdr_end;
        *hdr_end = 0;
        grab_server_date(out);
        *hdr_end = save;
    }

    /* срезаем заголовки */
    char *body = strstr(out, "\r\n\r\n");
    if (!body) return -1;
    body += 4;
    size_t blen = total - (size_t)(body - out);
    memmove(out, body, blen);
    out[blen] = 0;
    return (int)blen;
}
