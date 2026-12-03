#ifndef XTORR_TLS_H
#define XTORR_TLS_H
#include <stddef.h>
#include <time.h>

/* GET https://host/path; тело ответа в out (NUL-terminated). Возврат: длина тела или -1 */
time_t tls_server_time(void);
int tls_https_get(const char *url, char *out, size_t cap, int timeout_ms, int verbose);

#endif
