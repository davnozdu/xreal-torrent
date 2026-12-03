#ifndef XTORR_DHT_H
#define XTORR_DHT_H

/* колбэк найденного пира */
typedef void (*dht_peer_cb)(void *ud, const char *ip, int port);

/* найти пиров по info hash через публичный DHT; возврат: сколько нашлось */
int dht_get_peers(const unsigned char *ih, dht_peer_cb cb, void *ud, int timeout_ms, int verbose);

#endif
