#ifndef XTORR_MSE_H
#define XTORR_MSE_H

#include <stddef.h>

/* Message Stream Encryption (BEP 8 / "Protocol Encryption"), сторона инициатора. */

typedef struct { unsigned char s[256]; unsigned char i, j; } mse_rc4_t;
typedef struct { mse_rc4_t enc, dec; int rc4; } mse_t;   /* rc4 = 0: после рукопожатия открытый поток */

/* fd — уже подключённый блокирующий сокет. 0 = готово, -1 = пир не принял. */
int mse_handshake(int fd, const unsigned char ih[20], mse_t *m, int timeout_ms);
void mse_crypt(mse_rc4_t *r, unsigned char *buf, size_t n);

#endif
