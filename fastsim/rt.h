/* SPDX-License-Identifier: Apache-2.0 */
/* Run-time helpers of the translated code, written with functions of AVX-512 (F, BW, DQ, VL); without it avx2.h gives them, with the same bits.
 * The caller sets the processor to read and write subnormals as zeros (fz_enter, below): the core does so too.
 *
 * A lane is 32 bits: a number in single precision as the core stores it. An operation is done in single precision, cut toward zero. That is the
 * core's result unless a product or a sum reaches 2^128, or an operand has exponent 255 (for the core an ordinary number, for the processor an
 * infinity or no number). Both show: some step then gives a magnitude of 0x7f7fffff or more, and the operation is done again in double
 * precision, by the core's rules. */
#ifndef FASTSIM_RT_H
#define FASTSIM_RT_H
#ifdef __AVX512F__
#include <immintrin.h>
#define FZ 0x8040u              /* subnormals are zeros, in and out */
#else
#include "avx2.h"
#define FZ 0xE040u              /* and results are cut toward zero: AVX2 cannot say so in the instruction */
#endif
#include <stdint.h>
#include <string.h>

typedef struct State State;
struct State {
    uint32_t a[20], g[12];
    uint32_t sp, flags;         /* flags: bit 0 zero, 1 borrow, 2 negative, 3 overflow */
    uint32_t loopn, pc;         /* count of the last set.loop; out: the byte address of the bundle where the run ended */
    uint32_t bad, mem_end;      /* out: the byte address outside of the data memory (E_MEM); the size of the data memory in bytes */
    uint8_t *mem;               /* the data memory, a word little-endian; a half-word address of the core is half its byte address */
    uint64_t cycles, limit;     /* cycles so far; at the first jump backwards with cycles >= limit the host's `event` runs */
    uint64_t now;               /* the cycle of the bundle that calls io */
    int (*io)(State *, int write, uint32_t reg, uint32_t value, uint32_t mask, uint32_t *got);      /* IP registers; 0: done, else the run ends */
    int (*event)(State *);      /* sets a new limit and gives 0, or a code that ends the run; without one the run ends with E_LIMIT */
    int (*wake)(State *);       /* the core sleeps (done): 0: a go came, it goes on at address 0; else a code that ends the run */
    void (*trace)(State *, uint32_t bundle, uint64_t cycle);    /* the state before a bundle, in a traced build */
    void *host;                 /* for io and trace */
    uint32_t oddst;             /* a store at an odd half-word address has happened (vector.py, split loads); 0 at the start */
    uint32_t vra[8][32] __attribute__((aligned(64)));
    uint8_t pipe[64 * 512] __attribute__((aligned(64)));        /* what is under way at a call or a return, between the units */
};

enum { E_OK, E_MEM, E_JUMP, E_LIMIT, E_REFUSED, E_IO, E_DONE, E_LOOP };

#define INL static inline __attribute__((always_inline))
#define RZ (_MM_FROUND_TO_ZERO | _MM_FROUND_NO_EXC)
INL uint32_t rd32(const uint8_t *p) { uint32_t x; memcpy(&x, p, 4); return x; }
INL uint32_t rd16(const uint8_t *p) { uint16_t x; memcpy(&x, p, 2); return x; }
INL uint32_t rd16s(const uint8_t *p) { int16_t x; memcpy(&x, p, 2); return (uint32_t)(int32_t)x; }
INL void wr32(uint8_t *p, uint32_t x) { memcpy(p, &x, 4); }
INL void wr16(uint8_t *p, uint32_t x) { uint16_t y = (uint16_t)x; memcpy(p, &y, 2); }
INL uint32_t compare(uint32_t x, uint32_t y)
{
    uint32_t d = x - y;
    return (d == 0) | (x < y) << 1 | (d >> 31) << 2 | (((x ^ y) & (x ^ d)) >> 31) << 3;
}
INL uint32_t compare_address(uint32_t x, uint32_t y) { return (x == y) | (x < y) << 1 | (x < y) << 2; }
INL uint32_t bit_test(uint32_t fl, uint32_t x, int k)
{
    uint32_t b = x & (1u << k);
    return (fl & 10u) | (b == 0) | (b >> 31) << 2;
}
INL uint32_t s_div(uint32_t x, uint32_t y)
{
    if (!y) return x >> 31 ? 1u : 0xFFFFFFFFu;
    if (y == 0xFFFFFFFFu) return 0u - x;
    return (uint32_t)((int32_t)x / (int32_t)y);
}
INL uint32_t s_mod(uint32_t x, uint32_t y) { return !y ? x : y == 0xFFFFFFFFu ? 0u : (uint32_t)((int32_t)x % (int32_t)y); }

INL uint32_t fz_enter(void) { uint32_t old = _mm_getcsr(); _mm_setcsr(old | FZ); return old; }
INL void fz_leave(uint32_t old) { _mm_setcsr(old); }

typedef struct { __m512i lo, hi; } V;              /* a vector register: 64 half-words, 32 words */
typedef struct { __m512i l[4]; } L;                /* 64 lanes */
#define ALL4(i) for (int i = 0; i < 4; ++i)

INL V v_load(const void *p) { V r = { _mm512_loadu_si512(p), _mm512_loadu_si512((const char *)p + 64) }; return r; }
INL void v_store(void *p, V v) { _mm512_storeu_si512(p, v.lo); _mm512_storeu_si512((char *)p + 64, v.hi); }
INL V v_fill(uint32_t x) { V r = { _mm512_set1_epi32((int)x), _mm512_set1_epi32((int)x) }; return r; }
INL uint32_t v_word(V v, int i)
{
    __m512i x = i < 16 ? v.lo : v.hi;
    return (uint32_t)_mm512_cvtsi512_si32(_mm512_permutexvar_epi32(_mm512_set1_epi32(i & 15), x));
}
INL uint32_t v_hword(V v, int i) { return v_word(v, i >> 1) >> (i & 1) * 16 & 0xFFFFu; }
INL V v_put_word(V v, int i, uint32_t x)
{
    if (i < 16) v.lo = _mm512_mask_set1_epi32(v.lo, (__mmask16)(1u << i), (int)x);
    else v.hi = _mm512_mask_set1_epi32(v.hi, (__mmask16)(1u << (i - 16)), (int)x);
    return v;
}
INL V v_fill4(uint32_t a, uint32_t b, uint32_t c, uint32_t d)
{
    __m512i x = _mm512_broadcast_i32x4(_mm_setr_epi32((int)a, (int)b, (int)c, (int)d));
    V r = { x, x };
    return r;
}
INL V v_both(__m512i x) { V r = { x, x }; return r; }
INL V v_put_hword(V v, int i, uint32_t x)
{
    if (i < 32) v.lo = _mm512_mask_set1_epi16(v.lo, (__mmask32)(1u << i), (short)x);
    else v.hi = _mm512_mask_set1_epi16(v.hi, (__mmask32)(1u << (i - 32)), (short)x);
    return v;
}
/* rotations by n half-words: ror, the new x is x followed by y from its half-word n on; rol, the last n of y and then x */
#define IOTA16 _mm512_set_epi16(31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0)
INL V v_rotr(V x, V y, int n)
{
    __m512i j = _mm512_add_epi16(IOTA16, _mm512_set1_epi16((short)n));
    V r = { _mm512_permutex2var_epi16(x.lo, j, x.hi), _mm512_permutex2var_epi16(x.hi, j, y.lo) };
    return r;
}
INL V v_rotl(V x, V y, int n)
{
    __m512i j = _mm512_add_epi16(IOTA16, _mm512_set1_epi16((short)(32 - n)));
    V r = { _mm512_permutex2var_epi16(y.hi, j, x.lo), _mm512_permutex2var_epi16(x.lo, j, x.hi) };
    return r;
}
/* the split loads, at word k (0..31) of the line x; the other words stay as in old. h2l: the words of x from k on, to the start. l2h: the
 * words of x before k, to the end. h2h, l2l: from k on and before k, in their places */
INL __m512i iota32(int first) { return _mm512_add_epi32(_mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15), _mm512_set1_epi32(first)); }
INL V v_split(V old, V x, uint32_t k, int rotate, int below)
{
    V o;
    __m512i kk = _mm512_set1_epi32((int)k), n = _mm512_set1_epi32(32);
    __m512i j0 = iota32(0), j1 = iota32(16);
    __m512i a = x.lo, b = x.hi;
    __mmask16 m0, m1;
    if (rotate) {
        a = _mm512_permutex2var_epi32(x.lo, _mm512_add_epi32(j0, kk), x.hi);
        b = _mm512_permutex2var_epi32(x.lo, _mm512_add_epi32(j1, kk), x.hi);
        m0 = _mm512_cmplt_epi32_mask(_mm512_add_epi32(j0, kk), n);
        m1 = _mm512_cmplt_epi32_mask(_mm512_add_epi32(j1, kk), n);
    } else {
        m0 = _mm512_cmpge_epi32_mask(j0, kk);
        m1 = _mm512_cmpge_epi32_mask(j1, kk);
    }
    if (below) m0 = (__mmask16)~m0, m1 = (__mmask16)~m1;
    o.lo = _mm512_mask_mov_epi32(old.lo, m0, a);
    o.hi = _mm512_mask_mov_epi32(old.hi, m1, b);
    return o;
}
INL V v_h2l(V old, V x, uint32_t k) { return v_split(old, x, k, 1, 0); }
INL V v_l2h(V old, V x, uint32_t k) { return v_split(old, x, k, 1, 1); }
INL V v_h2h(V old, V x, uint32_t k) { return v_split(old, x, k, 0, 0); }
INL V v_l2l(V old, V x, uint32_t k) { return v_split(old, x, k, 0, 1); }
/* quarter k of a line (16 half-words) is new */
INL V v_quarter(V old, __m256i q, int k)
{
    __m512i *p = k < 2 ? &old.lo : &old.hi;
    *p = k & 1 ? _mm512_inserti64x4(*p, q, 1) : _mm512_inserti64x4(*p, q, 0);
    return old;
}
/* bits 1 .. m of the half-word address a mirrored (st.w.br) */
INL uint32_t s_brev(uint32_t a, int m)
{
    uint32_t f = a >> 1, r = 0;
    for (int i = 0; i < m; ++i) r = r << 1 | (f >> i & 1u);
    return (a >> (m + 1) << (m + 1)) | r << 1 | (a & 1u);
}
/* ror: x followed by y, by one word: the new x */
INL V v_rotate(V x, V y) { V r = { _mm512_alignr_epi32(x.hi, x.lo, 1), _mm512_alignr_epi32(y.lo, x.hi, 1) }; return r; }
/* the half-words of y in the order idx */
INL V v_order(V y, const uint16_t *idx)
{
    V i = v_load(idx);
    V o = { _mm512_permutex2var_epi16(y.lo, i.lo, y.hi), _mm512_permutex2var_epi16(y.lo, i.hi, y.hi) };
    return o;
}

/* ── sources ── */
INL L l_const(uint32_t x) { L o; ALL4(i) o.l[i] = _mm512_set1_epi32((int)x); return o; }
/* a source in single: the words of two registers */
INL L l_words(V a, V b) { L o = { { a.lo, a.hi, b.lo, b.hi } }; return o; }
INL L l_order(L a, const uint32_t *idx)
{
    L o;
    ALL4(i) {
        __m512i j = _mm512_loadu_si512(idx + 16 * i);
        o.l[i] = _mm512_mask_blend_epi32(_mm512_test_epi32_mask(j, _mm512_set1_epi32(32)), _mm512_permutex2var_epi32(a.l[0], j, a.l[1]),
                                         _mm512_permutex2var_epi32(a.l[2], j, a.l[3]));
    }
    return o;
}
/* 16 half_fixed numbers, a sign and 15 bits behind the point (not two's complement); the sign of a zero stays */
INL __m512i f_fixed(__m512i q)
{
    __m512 m = _mm512_mul_ps(_mm512_cvtepi32_ps(_mm512_and_si512(q, _mm512_set1_epi32(0x7FFF))), _mm512_set1_ps(0x1p-15f));
    return _mm512_or_si512(_mm512_castps_si512(m), _mm512_slli_epi32(_mm512_srli_epi32(q, 15), 31));
}
/* 16 halves: exponent 0 is a zero with its sign, exponent 31 is +-2^128 whatever the fraction */
INL __m512i f_half(__m512i q)
{
    __m512i e = _mm512_and_si512(q, _mm512_set1_epi32(0x7C00));
    __m512i mag = _mm512_add_epi32(_mm512_slli_epi32(_mm512_and_si512(q, _mm512_set1_epi32(0x7FFF)), 13), _mm512_set1_epi32(112 << 23));
    mag = _mm512_mask_mov_epi32(mag, _mm512_cmpeq_epi32_mask(e, _mm512_set1_epi32(0x7C00)), _mm512_set1_epi32(0x7F800000));
    mag = _mm512_maskz_mov_epi32(_mm512_test_epi32_mask(e, e), mag);
    return _mm512_or_si512(mag, _mm512_slli_epi32(_mm512_srli_epi32(q, 15), 31));
}
#define HALVES(name, conv)                                                                                   \
    INL L l_##name(V r)                                                                                      \
    {                                                                                                        \
        L o = { { conv(_mm512_cvtepu16_epi32(_mm512_castsi512_si256(r.lo))),                                 \
                  conv(_mm512_cvtepu16_epi32(_mm512_extracti64x4_epi64(r.lo, 1))),                           \
                  conv(_mm512_cvtepu16_epi32(_mm512_castsi512_si256(r.hi))),                                 \
                  conv(_mm512_cvtepu16_epi32(_mm512_extracti64x4_epi64(r.hi, 1))) } };                       \
        return o;                                                                                            \
    }                                                                                                        \
    INL L l_##name##1(uint32_t h) { __m512i x = conv(_mm512_set1_epi32((int)h)); L o = { { x, x, x, x } }; return o; }
HALVES(fixed, f_fixed)
HALVES(half, f_half)
/* the constant x in the lanes of m; the sign turned in the lanes of m; the sign cleared */
INL L l_put(L a, uint64_t m, uint32_t x) { ALL4(i) a.l[i] = _mm512_mask_set1_epi32(a.l[i], (__mmask16)(m >> 16 * i), (int)x); return a; }
INL L l_neg(L a, uint64_t m)
{
    __m512i s = _mm512_set1_epi32((int)0x80000000u);
    ALL4(i) a.l[i] = _mm512_mask_xor_epi32(a.l[i], (__mmask16)(m >> 16 * i), a.l[i], s);
    return a;
}
INL L l_abs(L a) { ALL4(i) a.l[i] = _mm512_and_si512(a.l[i], _mm512_set1_epi32(0x7FFFFFFF)); return a; }

/* ── the slow way, in double precision: every number of the core is exact there, and a sum cut to 53 and then to 24 bits is the sum cut
 * to 24 bits ── */
INL __m512d d_in(__m256i s)
{
    __m512i q = _mm512_cvtepu32_epi64(s);
    __m512i sign = _mm512_slli_epi64(_mm512_and_si512(q, _mm512_set1_epi64(0x80000000LL)), 32);
    __m512i mag = _mm512_add_epi64(_mm512_slli_epi64(_mm512_and_si512(q, _mm512_set1_epi64(0x7FFFFFFF)), 29), _mm512_set1_epi64(896LL << 52));
    mag = _mm512_maskz_mov_epi64(_mm512_test_epi64_mask(q, _mm512_set1_epi64(0x7F800000)), mag);
    return _mm512_castsi512_pd(_mm512_or_si512(sign, mag));
}
/* cut to 24 bits; 2^128 and above become 2^128, below 2^-126 a zero; the sign stays */
INL __m512d d_cut(__m512d d)
{
    __m512i q = _mm512_and_si512(_mm512_castpd_si512(d), _mm512_set1_epi64(~0x1FFFFFFFLL));
    __m512i sign = _mm512_and_si512(q, _mm512_set1_epi64((long long)(1ULL << 63)));
    __m512i mag = _mm512_xor_si512(q, sign);
    mag = _mm512_min_epu64(mag, _mm512_set1_epi64(1151LL << 52));
    mag = _mm512_maskz_mov_epi64(_mm512_cmpge_epu64_mask(mag, _mm512_set1_epi64(897LL << 52)), mag);
    return _mm512_castsi512_pd(_mm512_or_si512(sign, mag));
}
INL __m256i d_out(__m512d d)
{
    __m512i q = _mm512_castpd_si512(d);
    __m512i sign = _mm512_slli_epi64(_mm512_srli_epi64(q, 63), 31);
    __m512i mag = _mm512_and_si512(q, _mm512_set1_epi64(0x7FFFFFFFFFFFFFFFLL));
    mag = _mm512_maskz_sub_epi64(_mm512_test_epi64_mask(mag, mag), _mm512_srli_epi64(mag, 29), _mm512_set1_epi64(896LL << 23));
    return _mm512_cvtepi64_epi32(_mm512_or_si512(sign, mag));
}
INL __m512d d_mul(__m512d a, __m512d b) { return d_cut(_mm512_mul_round_pd(a, b, RZ)); }
INL __m512d d_add(__m512d a, __m512d b) { return d_cut(_mm512_add_round_pd(a, b, RZ)); }
#define PART(x, i) d_in((i) & 1 ? _mm512_extracti64x4_epi64((x).l[(i) >> 1], 1) : _mm512_castsi512_si256((x).l[(i) >> 1]))
enum { OP_RMAD, OP_CMAD, OP_MADS };
static __attribute__((noinline, unused, cold)) void l_slow(L *o, const L *a, const L *b, const L *c, int op)
{
    L r;
    for (int i = 0; i < 8; ++i) {
        __m512d p = d_mul(PART(*a, i), PART(*b, i)), z = PART(*c, i);
        if (op == OP_CMAD) p = _mm512_maskz_mov_pd(0x55, d_add(p, _mm512_permute_pd(p, 0x55))), z = _mm512_maskz_mov_pd(0x55, z);
        if (op == OP_MADS)
            z = _mm512_castsi512_pd(_mm512_xor_si512(_mm512_castpd_si512(z), _mm512_and_si512(_mm512_castpd_si512(p), _mm512_set1_epi64((long long)(1ULL << 63)))));
        __m256i x = d_out(d_add(p, z));
        r.l[i >> 1] = i & 1 ? _mm512_inserti64x4(r.l[i >> 1], x, 1) : _mm512_castsi256_si512(x);
    }
    *o = r;
}

/* ── AU operations ── */
#define PS(x) _mm512_castsi512_ps(x)
#define SI(x) _mm512_castps_si512(x)
/* the lanes whose magnitude is 0x7f7fffff or more */
INL __mmask16 f_big(__m512 x) { return _mm512_cmpgt_epi32_mask(_mm512_and_si512(SI(x), _mm512_set1_epi32(0x7FFFFFFF)), _mm512_set1_epi32(0x7F7FFFFE)); }
INL L l_rmad(L a, L b, L c)
{
    L o;
    unsigned big = 0;
    ALL4(i) {
        __m512 p = _mm512_mul_round_ps(PS(a.l[i]), PS(b.l[i]), RZ), s = _mm512_add_round_ps(p, PS(c.l[i]), RZ);
        big |= f_big(p) | f_big(s);
        o.l[i] = SI(s);
    }
    if (__builtin_expect(big, 0)) l_slow(&o, &a, &b, &c, OP_RMAD);
    return o;
}
INL L l_mads(L a, L b, L c)
{
    L o;
    unsigned big = 0;
    ALL4(i) {
        __m512 p = _mm512_mul_round_ps(PS(a.l[i]), PS(b.l[i]), RZ);
        __m512i z = _mm512_xor_si512(c.l[i], _mm512_and_si512(SI(p), _mm512_set1_epi32((int)0x80000000u)));
        __m512 s = _mm512_add_round_ps(p, PS(z), RZ);
        big |= f_big(p) | f_big(s);
        o.l[i] = SI(s);
    }
    if (__builtin_expect(big, 0)) l_slow(&o, &a, &b, &c, OP_MADS);
    return o;
}
/* the even lanes: a[i] b[i] + a[i+1] b[i+1], then + c[i]. The odd ones are zeros here; what the core has there is not known */
INL L l_cmad(L a, L b, L c)
{
    L o;
    unsigned big = 0;
    ALL4(i) {
        __m512 p = _mm512_mul_round_ps(PS(a.l[i]), PS(b.l[i]), RZ);
        __m512 q = _mm512_maskz_add_round_ps(0x5555, p, _mm512_permute_ps(p, 0xB1), RZ);
        __m512 s = _mm512_maskz_add_round_ps(0x5555, q, PS(c.l[i]), RZ);
        big |= f_big(p) | f_big(q) | f_big(s);
        o.l[i] = SI(s);
    }
    if (__builtin_expect(big, 0)) l_slow(&o, &a, &b, &c, OP_CMAD);
    return o;
}

/* ── wr ── */
/* the even lanes, in the first half and again in the second */
INL L l_even(L a)
{
    __m512i j = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
    __m512i x = _mm512_permutex2var_epi32(a.l[0], j, a.l[1]), y = _mm512_permutex2var_epi32(a.l[2], j, a.l[3]);
    L o = { { x, y, x, y } };
    return o;
}
INL V v_from_single(L a) { V r = { a.l[0], a.l[1] }; return r; }
/* half_fixed: a sign and 15 bits of magnitude in units of 2^-15, cut toward zero, at most 32767 */
INL __m256i h_fixed(__m512i x)
{
    __m512 m = _mm512_min_ps(_mm512_mul_ps(PS(_mm512_and_si512(x, _mm512_set1_epi32(0x7FFFFFFF))), _mm512_set1_ps(32768.0f)), _mm512_set1_ps(32767.0f));
    return _mm512_cvtepi32_epi16(_mm512_or_si512(_mm512_cvttps_epi32(m), _mm512_slli_epi32(_mm512_srli_epi32(x, 31), 15)));
}
/* half: cut to 11 bits, zero below 2^-14, 0x7C00 from 2^16 on */
INL __m256i h_half(__m512i x)
{
    __m512i m = _mm512_and_si512(x, _mm512_set1_epi32(0x7FFFFFFF)), low = _mm512_set1_epi32(113 << 23);
    __m512i h = _mm512_srli_epi32(_mm512_sub_epi32(m, _mm512_set1_epi32(112 << 23)), 13);
    h = _mm512_min_epi32(h, _mm512_set1_epi32(0x7C00));
    h = _mm512_maskz_mov_epi32(_mm512_cmpge_epi32_mask(m, low), h);
    return _mm512_cvtepi32_epi16(_mm512_or_si512(h, _mm512_slli_epi32(_mm512_srli_epi32(x, 31), 15)));
}
#define TO_HALVES(name, conv)                                                                                              \
    INL V name(L a)                                                                                                        \
    {                                                                                                                      \
        V r = { _mm512_inserti64x4(_mm512_castsi256_si512(conv(a.l[0])), conv(a.l[1]), 1),                                 \
                _mm512_inserti64x4(_mm512_castsi256_si512(conv(a.l[2])), conv(a.l[3]), 1) };                               \
        return r;                                                                                                          \
    }
TO_HALVES(v_from_half_fixed, h_fixed)
TO_HALVES(v_from_half, h_half)
/* half `up` of a line is new */
INL V v_half_line(V old, V x, int up) { if (up) old.hi = x.lo; else old.lo = x.lo; return old; }
#endif
