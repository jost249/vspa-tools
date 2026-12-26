/* SPDX-License-Identifier: Apache-2.0 */
/* Every function of avx2.h against the AVX-512 instruction whose name it has, on random and special numbers: the same bits. For a processor
 * with AVX-512; bench/own.py compiles and runs it. The rounding is the control register's, as in translated code. */
#define A2_NO_NAMES
#include "avx2.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef union { __m512i i; __m512 s; __m512d d; a2_i ai; a2_s as; a2_d ad; __m256i h; __m128i q; uint32_t w[16]; uint16_t e[32]; } X;
static uint64_t state = 88172645463325252ull;
static uint32_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return (uint32_t)(state >> 16); }
static const uint32_t SPECIAL[] = { 0, 0x80000000u, 1, 0x7FFFFFFF, 0xFFFFFFFF, 0x7F800000, 0xFF800000, 0x7F7FFFFF, 0x00800000, 0x007FFFFF, 0x3F800000,
                                    0x3F7FFFFF, 0x4B000000, 0x7F7FFFFE, 0x7C00, 0x7FFF, 0x8000, 0xFFFF };
static X some(void)
{
    X x;
    uint32_t kind = rnd() % 4;
    for (int i = 0; i < 16; ++i)
        x.w[i] = kind == 0 || rnd() % 4 == 0 ? SPECIAL[rnd() % (sizeof SPECIAL / 4)]
                 : kind == 1 ? (rnd() & 0x80FFFFFFu) | (100 + rnd() % 56) << 23 /* numbers near 1 */ : rnd();
    return x;
}
static int wrong;
static long compared;
static void bits(const char *name, const void *want, const void *got, size_t n)
{
    ++compared;
    if (memcmp(want, got, n) && wrong++ < 20) printf("WRONG: %s\n", name);
}
#define ONE(name, m, wide, a, b) do { X p_, q_; p_.i = _mm512_setzero_si512(); q_.i = p_.i; p_.m = (wide); q_.a = (b); bits(name, &p_, &q_, 64); } while (0)
/* The bits of a result that is no number may depend on the order in which the compiler gives the operands; the translated code repeats such lanes in
 * double precision (rt.h). So there it is enough that both are none. */
static void none(X *p, X *q, int d)
{
    for (int i = 0; i < 16; i += 1 + d) {
        const uint32_t *a = p->w + i, *b = q->w + i;
        int na = d ? (a[1] & 0x7FFFFFFF) + (a[0] != 0) > 0x7FF00000u : (a[0] & 0x7FFFFFFF) > 0x7F800000u;
        int nb = d ? (b[1] & 0x7FFFFFFF) + (b[0] != 0) > 0x7FF00000u : (b[0] & 0x7FFFFFFF) > 0x7F800000u;
        if (na && nb) memcpy(q->w + i, p->w + i, 4 + 4 * d);
    }
}
#define NUM(name, m, wide, a, b, d) do { X p_, q_; p_.m = (wide); q_.a = (b); none(&p_, &q_, d); bits(name, &p_, &q_, 64); } while (0)
#define I2(n) ONE(#n, i, _mm512_##n(x.i, y.i), ai, a2_##n(x.ai, y.ai));
#define S2(n) NUM(#n, s, _mm512_##n(x.s, y.s), as, a2_##n(x.as, y.as), 0);
#define SR(n) NUM(#n, s, _mm512_##n(x.s, y.s, RZ), as, a2_##n(x.as, y.as, RZ), 0);
#define DR(n) NUM(#n, d, _mm512_##n(x.d, y.d, RZ), ad, a2_##n(x.ad, y.ad, RZ), 1);
#define SH(n, k) ONE(#n, i, _mm512_##n(x.i, k), ai, a2_##n(x.ai, k));
#define CMP(n) do { uint32_t p_ = _mm512_##n(x.i, y.i), q_ = a2_##n(x.ai, y.ai); bits(#n, &p_, &q_, 4); } while (0);
#define RZ (_MM_FROUND_TO_ZERO | _MM_FROUND_NO_EXC)

int main(void)
{
    _mm_setcsr(_mm_getcsr() | 0xE040u);
    for (int r = 0; r < 20000; ++r) {
        X x = some(), y = rnd() % 4 ? some() : x, z = some(), t;
        uint32_t m = rnd(), n = rnd();
        I2(and_si512) I2(or_si512) I2(xor_si512) I2(add_epi32) I2(add_epi16) I2(add_epi64) I2(sub_epi32) I2(min_epi32) I2(min_epu64)
        S2(mul_ps) S2(min_ps) SR(mul_round_ps) SR(add_round_ps) DR(mul_round_pd) DR(add_round_pd)
        SH(srli_epi32, 15) SH(srli_epi32, 31) SH(srli_epi32, 13) SH(slli_epi32, 31) SH(slli_epi32, 13) SH(srli_epi64, 29) SH(srli_epi64, 63) SH(slli_epi64, 32) SH(slli_epi64, 31)
        CMP(cmpgt_epi32_mask) CMP(cmplt_epi32_mask) CMP(cmpge_epi32_mask) CMP(cmpeq_epi32_mask) CMP(test_epi32_mask) CMP(cmpge_epu64_mask) CMP(test_epi64_mask)
        ONE("set1_epi32", i, _mm512_set1_epi32((int)n), ai, a2_set1_epi32((int)n));
        ONE("set1_epi16", i, _mm512_set1_epi16((short)n), ai, a2_set1_epi16((short)n));
        ONE("set1_epi64", i, _mm512_set1_epi64((long long)n << 21), ai, a2_set1_epi64((long long)n << 21));
        ONE("set1_ps", s, _mm512_set1_ps((float)n), as, a2_set1_ps((float)n));
        ONE("castsi512_ps", s, _mm512_castsi512_ps(x.i), as, a2_castsi512_ps(x.ai));
        ONE("castps_si512", i, _mm512_castps_si512(x.s), ai, a2_castps_si512(x.as));
        ONE("castsi512_pd", d, _mm512_castsi512_pd(x.i), ad, a2_castsi512_pd(x.ai));
        ONE("castpd_si512", i, _mm512_castpd_si512(x.d), ai, a2_castpd_si512(x.ad));
        ONE("castsi512_si256", h, _mm512_castsi512_si256(x.i), h, a2_castsi512_si256(x.ai));
        ONE("castsi256_si512", h, _mm512_castsi512_si256(_mm512_castsi256_si512(x.h)), h, a2_castsi256_si512(x.h).a);       /* the upper half is undefined */
        ONE("extracti64x4 0", h, _mm512_extracti64x4_epi64(x.i, 0), h, a2_extracti64x4_epi64(x.ai, 0));
        ONE("extracti64x4 1", h, _mm512_extracti64x4_epi64(x.i, 1), h, a2_extracti64x4_epi64(x.ai, 1));
        ONE("inserti64x4 0", i, _mm512_inserti64x4(x.i, y.h, 0), ai, a2_inserti64x4(x.ai, y.h, 0));
        ONE("inserti64x4 1", i, _mm512_inserti64x4(x.i, y.h, 1), ai, a2_inserti64x4(x.ai, y.h, 1));
        ONE("loadu_si512", i, _mm512_loadu_si512(&x), ai, a2_loadu_si512(&x));
        a2_storeu_si512(&t, x.ai); bits("storeu_si512", &x, &t, 64);
        { int p = _mm512_cvtsi512_si32(x.i), q = a2_cvtsi512_si32(x.ai); bits("cvtsi512_si32", &p, &q, 4); }
        ONE("broadcast_i32x4", i, _mm512_broadcast_i32x4(x.q), ai, a2_broadcast_i32x4(x.q));
#define W(k) (int)x.w[k]
        ONE("setr_epi32", i, _mm512_setr_epi32(W(0), W(1), W(2), W(3), W(4), W(5), W(6), W(7), W(8), W(9), W(10), W(11), W(12), W(13), W(14), W(15)),
            ai, a2_setr_epi32(W(0), W(1), W(2), W(3), W(4), W(5), W(6), W(7), W(8), W(9), W(10), W(11), W(12), W(13), W(14), W(15)));
#define E8(k) (short)x.e[k], (short)x.e[k + 1], (short)x.e[k + 2], (short)x.e[k + 3], (short)x.e[k + 4], (short)x.e[k + 5], (short)x.e[k + 6], (short)x.e[k + 7]
#define PASS(f, ...) f(__VA_ARGS__)
        ONE("set_epi16", i, PASS(_mm512_set_epi16, E8(0), E8(8), E8(16), E8(24)), ai, PASS(a2_set_epi16, E8(0), E8(8), E8(16), E8(24)));
        ONE("cvtepu16_epi32", i, _mm512_cvtepu16_epi32(x.h), ai, a2_cvtepu16_epi32(x.h));
        ONE("cvtepu32_epi64", i, _mm512_cvtepu32_epi64(x.h), ai, a2_cvtepu32_epi64(x.h));
        ONE("cvtepi32_ps", s, _mm512_cvtepi32_ps(x.i), as, a2_cvtepi32_ps(x.ai));
        ONE("cvttps_epi32", i, _mm512_cvttps_epi32(x.s), ai, a2_cvttps_epi32(x.as));
        ONE("cvtepi32_epi16", h, _mm512_cvtepi32_epi16(x.i), h, a2_cvtepi32_epi16(x.ai));
        ONE("cvtepi64_epi32", h, _mm512_cvtepi64_epi32(x.i), h, a2_cvtepi64_epi32(x.ai));
        ONE("permute_ps", s, _mm512_permute_ps(x.s, 0xB1), as, a2_permute_ps(x.as, 0xB1));
        ONE("permute_pd", d, _mm512_permute_pd(x.d, 0x55), ad, a2_permute_pd(x.ad, 0x55));
        ONE("mask_mov_epi32", i, _mm512_mask_mov_epi32(x.i, (__mmask16)m, y.i), ai, a2_mask_mov_epi32(x.ai, m & 0xFFFF, y.ai));
        ONE("mask_blend_epi32", i, _mm512_mask_blend_epi32((__mmask16)m, x.i, y.i), ai, a2_mask_blend_epi32(m & 0xFFFF, x.ai, y.ai));
        ONE("mask_set1_epi32", i, _mm512_mask_set1_epi32(x.i, (__mmask16)m, (int)n), ai, a2_mask_set1_epi32(x.ai, m & 0xFFFF, (int)n));
        ONE("mask_set1_epi16", i, _mm512_mask_set1_epi16(x.i, m, (short)n), ai, a2_mask_set1_epi16(x.ai, m, (short)n));
        ONE("mask_xor_epi32", i, _mm512_mask_xor_epi32(x.i, (__mmask16)m, y.i, z.i), ai, a2_mask_xor_epi32(x.ai, m & 0xFFFF, y.ai, z.ai));
        ONE("maskz_mov_epi32", i, _mm512_maskz_mov_epi32((__mmask16)m, x.i), ai, a2_maskz_mov_epi32(m & 0xFFFF, x.ai));
        ONE("maskz_mov_epi64", i, _mm512_maskz_mov_epi64((__mmask8)m, x.i), ai, a2_maskz_mov_epi64(m & 0xFF, x.ai));
        ONE("maskz_mov_pd", d, _mm512_maskz_mov_pd((__mmask8)m, x.d), ad, a2_maskz_mov_pd(m & 0xFF, x.ad));
        ONE("maskz_sub_epi64", i, _mm512_maskz_sub_epi64((__mmask8)m, x.i, y.i), ai, a2_maskz_sub_epi64(m & 0xFF, x.ai, y.ai));
        NUM("maskz_add_round_ps", s, _mm512_maskz_add_round_ps((__mmask16)m, x.s, y.s, RZ), as, a2_maskz_add_round_ps(m & 0xFFFF, x.as, y.as, RZ), 0);
        ONE("permutex2var_epi32", i, _mm512_permutex2var_epi32(x.i, z.i, y.i), ai, a2_permutex2var_epi32(x.ai, z.ai, y.ai));
        ONE("permutexvar_epi32", i, _mm512_permutexvar_epi32(z.i, x.i), ai, a2_permutexvar_epi32(z.ai, x.ai));
        ONE("permutex2var_epi16", i, _mm512_permutex2var_epi16(x.i, z.i, y.i), ai, a2_permutex2var_epi16(x.ai, z.ai, y.ai));
        ONE("alignr_epi32", i, _mm512_alignr_epi32(x.i, y.i, 1), ai, a2_alignr_epi32(x.ai, y.ai, 1));
    }
    printf("%ld comparisons, %d wrong\n", compared, wrong);
    return wrong != 0;
}
