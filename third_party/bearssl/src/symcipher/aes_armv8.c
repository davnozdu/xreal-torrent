/*
 * AES (CTR, CBC) and GHASH on the ARMv8 crypto instructions, for BearSSL.
 *
 * The contexts reuse the br_aes_x86ni_*_keys layouts: they hold plain round
 * keys, and they are already part of the br_aes_gen_*_keys unions that the
 * SSL engine allocates, so no public structure changes.
 *
 * Added for the XREAL glasses (Cortex-A53); same licence as BearSSL (MIT).
 */

#include "inner.h"

#if defined __aarch64__ && defined __clang__ && !defined __ARM_BIG_ENDIAN

#include <arm_neon.h>
#if defined __linux__
#include <sys/auxv.h>
#endif

#define HW   __attribute__((target("aes")))

/* Bits 3 (AES) and 4 (PMULL) of AT_HWCAP. */
static int
armv8_supported(void)
{
#if defined __linux__
	return (getauxval(AT_HWCAP) & 0x18) == 0x18;
#else
	return 1;
#endif
}

/* SubWord(): with four equal columns ShiftRows changes nothing. */
HW static uint32_t
subword(uint32_t x)
{
	return vgetq_lane_u32(vreinterpretq_u32_u8(
		vaeseq_u8(vreinterpretq_u8_u32(vdupq_n_u32(x)), vdupq_n_u8(0))), 0);
}

HW static unsigned
keysched_enc(unsigned char *sk, const void *key, size_t len)
{
	uint32_t w[60];
	unsigned nk = (unsigned)(len >> 2), rounds = nk + 6, u;
	uint32_t rcon = 1;

	memcpy(w, key, len);
	for (u = nk; u < (rounds + 1) << 2; u ++) {
		uint32_t t = w[u - 1];
		if (u % nk == 0) {
			t = subword((t >> 8) | (t << 24)) ^ rcon;
			rcon = (rcon << 1) ^ ((rcon >> 7) * 0x11B);
		} else if (nk > 6 && u % nk == 4) {
			t = subword(t);
		}
		w[u] = w[u - nk] ^ t;
	}
	memcpy(sk, w, (rounds + 1) << 4);
	return rounds;
}

HW static unsigned
keysched_dec(unsigned char *sk, const void *key, size_t len)
{
	unsigned char ek[16 * 15];
	unsigned rounds = keysched_enc(ek, key, len), u;

	memcpy(sk, ek + (rounds << 4), 16);
	for (u = 1; u < rounds; u ++) {
		vst1q_u8(sk + (u << 4), vaesimcq_u8(vld1q_u8(ek + ((rounds - u) << 4))));
	}
	memcpy(sk + (rounds << 4), ek, 16);
	return rounds;
}

HW static inline uint8x16_t
enc1(uint8x16_t b, const uint8x16_t *k, unsigned nr)
{
	unsigned r;
	for (r = 0; r < nr - 1; r ++) {
		b = vaesmcq_u8(vaeseq_u8(b, k[r]));
	}
	return veorq_u8(vaeseq_u8(b, k[nr - 1]), k[nr]);
}

HW static inline uint8x16_t
dec1(uint8x16_t b, const uint8x16_t *k, unsigned nr)
{
	unsigned r;
	for (r = 0; r < nr - 1; r ++) {
		b = vaesimcq_u8(vaesdq_u8(b, k[r]));
	}
	return veorq_u8(vaesdq_u8(b, k[nr - 1]), k[nr]);
}

static inline void
load_keys(uint8x16_t *k, const unsigned char *sk, unsigned nr)
{
	unsigned u;
	for (u = 0; u <= nr; u ++) {
		k[u] = vld1q_u8(sk + (u << 4));
	}
}

/* ---- CTR ---- */

static const br_block_ctr_class ctr_vtable;

static void
ctr_init(br_aes_x86ni_ctr_keys *ctx, const void *key, size_t len)
{
	ctx->vtable = &ctr_vtable;
	ctx->num_rounds = keysched_enc(ctx->skey.skni, key, len);
}

HW static uint32_t
ctr_run(const br_aes_x86ni_ctr_keys *ctx,
	const void *iv, uint32_t cc, void *data, size_t len)
{
	unsigned char *buf = data, ivb[16];
	uint8x16_t k[15];
	uint32x4_t c;
	unsigned nr = ctx->num_rounds, r;

	load_keys(k, ctx->skey.skni, nr);
	memcpy(ivb, iv, 12);
	memset(ivb + 12, 0, 4);
	c = vreinterpretq_u32_u8(vld1q_u8(ivb));
#define CTRBLK(n)   vreinterpretq_u8_u32(vsetq_lane_u32(__builtin_bswap32(cc + (n)), c, 3))
	while (len >= 64) {
		uint8x16_t a0 = CTRBLK(0), a1 = CTRBLK(1), a2 = CTRBLK(2), a3 = CTRBLK(3);
		for (r = 0; r < nr - 1; r ++) {
			a0 = vaesmcq_u8(vaeseq_u8(a0, k[r]));
			a1 = vaesmcq_u8(vaeseq_u8(a1, k[r]));
			a2 = vaesmcq_u8(vaeseq_u8(a2, k[r]));
			a3 = vaesmcq_u8(vaeseq_u8(a3, k[r]));
		}
		a0 = veorq_u8(vaeseq_u8(a0, k[nr - 1]), k[nr]);
		a1 = veorq_u8(vaeseq_u8(a1, k[nr - 1]), k[nr]);
		a2 = veorq_u8(vaeseq_u8(a2, k[nr - 1]), k[nr]);
		a3 = veorq_u8(vaeseq_u8(a3, k[nr - 1]), k[nr]);
		vst1q_u8(buf,      veorq_u8(vld1q_u8(buf), a0));
		vst1q_u8(buf + 16, veorq_u8(vld1q_u8(buf + 16), a1));
		vst1q_u8(buf + 32, veorq_u8(vld1q_u8(buf + 32), a2));
		vst1q_u8(buf + 48, veorq_u8(vld1q_u8(buf + 48), a3));
		buf += 64; len -= 64; cc += 4;
	}
	while (len > 0) {
		unsigned char tmp[16];
		size_t n = len < 16 ? len : 16, u;
		vst1q_u8(tmp, enc1(CTRBLK(0), k, nr));
		for (u = 0; u < n; u ++) {
			buf[u] ^= tmp[u];
		}
		buf += n; len -= n; cc ++;
	}
#undef CTRBLK
	return cc;
}

static const br_block_ctr_class ctr_vtable = {
	sizeof(br_aes_x86ni_ctr_keys), 16, 4,
	(void (*)(const br_block_ctr_class **, const void *, size_t))&ctr_init,
	(uint32_t (*)(const br_block_ctr_class *const *,
		const void *, uint32_t, void *, size_t))&ctr_run
};

/* ---- CBC ---- */

static const br_block_cbcenc_class cbcenc_vtable;
static const br_block_cbcdec_class cbcdec_vtable;

static void
cbcenc_init(br_aes_x86ni_cbcenc_keys *ctx, const void *key, size_t len)
{
	ctx->vtable = &cbcenc_vtable;
	ctx->num_rounds = keysched_enc(ctx->skey.skni, key, len);
}

static void
cbcdec_init(br_aes_x86ni_cbcdec_keys *ctx, const void *key, size_t len)
{
	ctx->vtable = &cbcdec_vtable;
	ctx->num_rounds = keysched_dec(ctx->skey.skni, key, len);
}

HW static void
cbcenc_run(const br_aes_x86ni_cbcenc_keys *ctx, void *iv, void *data, size_t len)
{
	unsigned char *buf = data;
	uint8x16_t k[15], v = vld1q_u8(iv);

	load_keys(k, ctx->skey.skni, ctx->num_rounds);
	for (; len >= 16; buf += 16, len -= 16) {
		v = enc1(veorq_u8(v, vld1q_u8(buf)), k, ctx->num_rounds);
		vst1q_u8(buf, v);
	}
	vst1q_u8(iv, v);
}

HW static void
cbcdec_run(const br_aes_x86ni_cbcdec_keys *ctx, void *iv, void *data, size_t len)
{
	unsigned char *buf = data;
	uint8x16_t k[15], v = vld1q_u8(iv);
	unsigned nr = ctx->num_rounds, r;

	load_keys(k, ctx->skey.skni, nr);
	while (len >= 64) {
		uint8x16_t c0 = vld1q_u8(buf), c1 = vld1q_u8(buf + 16);
		uint8x16_t c2 = vld1q_u8(buf + 32), c3 = vld1q_u8(buf + 48);
		uint8x16_t a0 = c0, a1 = c1, a2 = c2, a3 = c3;
		for (r = 0; r < nr - 1; r ++) {
			a0 = vaesimcq_u8(vaesdq_u8(a0, k[r]));
			a1 = vaesimcq_u8(vaesdq_u8(a1, k[r]));
			a2 = vaesimcq_u8(vaesdq_u8(a2, k[r]));
			a3 = vaesimcq_u8(vaesdq_u8(a3, k[r]));
		}
		a0 = veorq_u8(vaesdq_u8(a0, k[nr - 1]), k[nr]);
		a1 = veorq_u8(vaesdq_u8(a1, k[nr - 1]), k[nr]);
		a2 = veorq_u8(vaesdq_u8(a2, k[nr - 1]), k[nr]);
		a3 = veorq_u8(vaesdq_u8(a3, k[nr - 1]), k[nr]);
		vst1q_u8(buf,      veorq_u8(a0, v));
		vst1q_u8(buf + 16, veorq_u8(a1, c0));
		vst1q_u8(buf + 32, veorq_u8(a2, c1));
		vst1q_u8(buf + 48, veorq_u8(a3, c2));
		v = c3;
		buf += 64; len -= 64;
	}
	for (; len >= 16; buf += 16, len -= 16) {
		uint8x16_t c = vld1q_u8(buf);
		vst1q_u8(buf, veorq_u8(dec1(c, k, nr), v));
		v = c;
	}
	vst1q_u8(iv, v);
}

static const br_block_cbcenc_class cbcenc_vtable = {
	sizeof(br_aes_x86ni_cbcenc_keys), 16, 4,
	(void (*)(const br_block_cbcenc_class **, const void *, size_t))&cbcenc_init,
	(void (*)(const br_block_cbcenc_class *const *,
		void *, void *, size_t))&cbcenc_run
};

static const br_block_cbcdec_class cbcdec_vtable = {
	sizeof(br_aes_x86ni_cbcdec_keys), 16, 4,
	(void (*)(const br_block_cbcdec_class **, const void *, size_t))&cbcdec_init,
	(void (*)(const br_block_cbcdec_class *const *,
		void *, void *, size_t))&cbcdec_run
};

/* ---- GHASH ----
 * With the bits of every byte reversed a block is a plain little-endian
 * polynomial, so the field is x^128 = x^7 + x^2 + x + 1 (0x87).
 */

typedef struct { uint64x2_t lo, mid, hi; } acc;

HW static inline uint64x2_t
pm(uint64_t a, uint64_t b)
{
	return vreinterpretq_u64_p128(vmull_p64((poly64_t)a, (poly64_t)b));
}

HW static inline uint64x2_t
pm_hi(uint64x2_t a, uint64x2_t b)
{
	return vreinterpretq_u64_p128(vmull_high_p64(
		vreinterpretq_p64_u64(a), vreinterpretq_p64_u64(b)));
}

HW static inline void
mul_add(acc *s, uint64x2_t a, uint64x2_t b)
{
	uint64x2_t bx = vextq_u64(b, b, 1);
	s->lo = veorq_u64(s->lo, pm(vgetq_lane_u64(a, 0), vgetq_lane_u64(b, 0)));
	s->hi = veorq_u64(s->hi, pm_hi(a, b));
	s->mid = veorq_u64(s->mid, veorq_u64(
		pm(vgetq_lane_u64(a, 0), vgetq_lane_u64(bx, 0)), pm_hi(a, bx)));
}

HW static inline uint64x2_t
reduce(acc s)
{
	const uint64x2_t z = vdupq_n_u64(0), p = vdupq_n_u64(0x87);
	uint64x2_t lo = veorq_u64(s.lo, vextq_u64(z, s.mid, 1));
	uint64x2_t hi = veorq_u64(s.hi, vextq_u64(s.mid, z, 1));
	uint64x2_t t = pm_hi(hi, p);              /* bits 192..255 -> 64..199 */
	lo = veorq_u64(lo, vextq_u64(z, t, 1));
	hi = veorq_u64(hi, vextq_u64(t, z, 1));
	return veorq_u64(lo, pm(vgetq_lane_u64(hi, 0), 0x87));
}

HW static inline uint64x2_t
load_block(const unsigned char *p)
{
	return vreinterpretq_u64_u8(vrbitq_u8(vld1q_u8(p)));
}

HW static inline uint64x2_t
mul(uint64x2_t a, uint64x2_t b)
{
	acc s = { vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0) };
	mul_add(&s, a, b);
	return reduce(s);
}

HW static void
ghash_run(void *y, const void *h, const void *data, size_t len)
{
	const unsigned char *buf = data;
	uint64x2_t h1 = load_block(h), v = load_block(y);

	if (len >= 64) {
		uint64x2_t h2 = mul(h1, h1), h3 = mul(h2, h1), h4 = mul(h2, h2);
		do {
			acc s = { vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0) };
			mul_add(&s, veorq_u64(v, load_block(buf)), h4);
			mul_add(&s, load_block(buf + 16), h3);
			mul_add(&s, load_block(buf + 32), h2);
			mul_add(&s, load_block(buf + 48), h1);
			v = reduce(s);
			buf += 64; len -= 64;
		} while (len >= 64);
	}
	while (len > 0) {
		unsigned char tmp[16];
		size_t n = len < 16 ? len : 16;
		memset(tmp, 0, sizeof tmp);
		memcpy(tmp, buf, n);
		v = mul(veorq_u64(v, load_block(tmp)), h1);
		buf += n; len -= n;
	}
	vst1q_u8(y, vrbitq_u8(vreinterpretq_u8_u64(v)));
}

/* see inner.h */
const br_block_ctr_class *
br_aes_armv8_ctr_get_vtable(void)
{
	return armv8_supported() ? &ctr_vtable : NULL;
}

/* see inner.h */
const br_block_cbcenc_class *
br_aes_armv8_cbcenc_get_vtable(void)
{
	return armv8_supported() ? &cbcenc_vtable : NULL;
}

/* see inner.h */
const br_block_cbcdec_class *
br_aes_armv8_cbcdec_get_vtable(void)
{
	return armv8_supported() ? &cbcdec_vtable : NULL;
}

/* see inner.h */
br_ghash
br_ghash_armv8_get(void)
{
	return armv8_supported() ? &ghash_run : (br_ghash)0;
}

#else

const br_block_ctr_class *br_aes_armv8_ctr_get_vtable(void) { return NULL; }
const br_block_cbcenc_class *br_aes_armv8_cbcenc_get_vtable(void) { return NULL; }
const br_block_cbcdec_class *br_aes_armv8_cbcdec_get_vtable(void) { return NULL; }
br_ghash br_ghash_armv8_get(void) { return (br_ghash)0; }

#endif
