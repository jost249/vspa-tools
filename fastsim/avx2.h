/* SPDX-License-Identifier: Apache-2.0 */
/* The AVX-512 functions that rt.h uses, for a processor with AVX2 only: a vector of 512 bits is a pair of 256, a mask a number. Each function gives
 * the bits that the instruction of the same name gives. Operations with RZ round as the control register says, so fz_enter also sets it to cut. */
#ifndef FASTSIM_AVX2_H
#define FASTSIM_AVX2_H
#include <immintrin.h>
#include <stdint.h>
#define A2 static inline __attribute__((always_inline))
typedef struct { __m256i a, b; } a2_i;
typedef struct { __m256 a, b; } a2_s;
typedef struct { __m256d a, b; } a2_d;
A2 a2_i a2_pair(__m256i a, __m256i b) { a2_i r = { a, b }; return r; }
/* a mask as lanes of ones and zeros */
A2 __m256i a2_m32(uint32_t m) { __m256i k = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128); return
    _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((int)m), k), k); }
A2 a2_i a2_mask32(uint32_t m) { return a2_pair(a2_m32(m), a2_m32(m >> 8)); }
A2 __m256i a2_m64(uint32_t m) { __m256i k = _mm256_setr_epi64x(1, 2, 4, 8); return _mm256_cmpeq_epi64(_mm256_and_si256(_mm256_set1_epi64x(m), k),
    k); }
A2 a2_i a2_mask64(uint32_t m) { return a2_pair(a2_m64(m), a2_m64(m >> 4)); }
A2 __m256i a2_m16(uint32_t m)
{
    __m256i k = _mm256_setr_epi16(1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, (short)0x8000);
    return _mm256_cmpeq_epi16(_mm256_and_si256(_mm256_set1_epi16((short)m), k), k);
}
A2 uint32_t a2_bits32(a2_i x) { return (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(x.a)) |
    (uint32_t)_mm256_movemask_ps(_mm256_castsi256_ps(x.b)) << 8; }
A2 uint32_t a2_bits64(a2_i x) { return (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(x.a)) |
    (uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(x.b)) << 4; }
A2 a2_i a2_blend(a2_i x, a2_i y, a2_i m) { return a2_pair(_mm256_blendv_epi8(x.a, y.a, m.a), _mm256_blendv_epi8(x.b, y.b, m.b)); }
A2 a2_i a2_and_si512(a2_i x, a2_i y) { return a2_pair(_mm256_and_si256(x.a, y.a), _mm256_and_si256(x.b, y.b)); }
A2 a2_i a2_or_si512(a2_i x, a2_i y) { return a2_pair(_mm256_or_si256(x.a, y.a), _mm256_or_si256(x.b, y.b)); }
A2 a2_i a2_xor_si512(a2_i x, a2_i y) { return a2_pair(_mm256_xor_si256(x.a, y.a), _mm256_xor_si256(x.b, y.b)); }
A2 a2_i a2_add_epi32(a2_i x, a2_i y) { return a2_pair(_mm256_add_epi32(x.a, y.a), _mm256_add_epi32(x.b, y.b)); }
A2 a2_i a2_add_epi16(a2_i x, a2_i y) { return a2_pair(_mm256_add_epi16(x.a, y.a), _mm256_add_epi16(x.b, y.b)); }
A2 a2_i a2_add_epi64(a2_i x, a2_i y) { return a2_pair(_mm256_add_epi64(x.a, y.a), _mm256_add_epi64(x.b, y.b)); }
A2 a2_i a2_sub_epi32(a2_i x, a2_i y) { return a2_pair(_mm256_sub_epi32(x.a, y.a), _mm256_sub_epi32(x.b, y.b)); }
A2 a2_i a2_min_epi32(a2_i x, a2_i y) { return a2_pair(_mm256_min_epi32(x.a, y.a), _mm256_min_epi32(x.b, y.b)); }
A2 a2_i a2_srli_epi32(a2_i x, int n) { return a2_pair(_mm256_srli_epi32(x.a, n), _mm256_srli_epi32(x.b, n)); }
A2 a2_i a2_slli_epi32(a2_i x, int n) { return a2_pair(_mm256_slli_epi32(x.a, n), _mm256_slli_epi32(x.b, n)); }
A2 a2_i a2_srli_epi64(a2_i x, int n) { return a2_pair(_mm256_srli_epi64(x.a, n), _mm256_srli_epi64(x.b, n)); }
A2 a2_i a2_slli_epi64(a2_i x, int n) { return a2_pair(_mm256_slli_epi64(x.a, n), _mm256_slli_epi64(x.b, n)); }
A2 a2_i a2_set1_epi32(int x) { __m256i v = _mm256_set1_epi32(x); return a2_pair(v, v); }
A2 a2_i a2_set1_epi16(short x) { __m256i v = _mm256_set1_epi16(x); return a2_pair(v, v); }
A2 a2_i a2_set1_epi64(long long x) { __m256i v = _mm256_set1_epi64x(x); return a2_pair(v, v); }
A2 a2_s a2_set1_ps(float x) { a2_s r = { _mm256_set1_ps(x), _mm256_set1_ps(x) }; return r; }
A2 a2_s a2_mul_ps(a2_s x, a2_s y) { a2_s r = { _mm256_mul_ps(x.a, y.a), _mm256_mul_ps(x.b, y.b) }; return r; }
A2 a2_s a2_min_ps(a2_s x, a2_s y) { a2_s r = { _mm256_min_ps(x.a, y.a), _mm256_min_ps(x.b, y.b) }; return r; }
A2 a2_s a2_mul_round_ps(a2_s x, a2_s y, int rz) { (void)rz; a2_s r = { _mm256_mul_ps(x.a, y.a), _mm256_mul_ps(x.b, y.b) }; return r; }
A2 a2_d a2_mul_round_pd(a2_d x, a2_d y, int rz) { (void)rz; a2_d r = { _mm256_mul_pd(x.a, y.a), _mm256_mul_pd(x.b, y.b) }; return r; }
A2 a2_s a2_add_round_ps(a2_s x, a2_s y, int rz) { (void)rz; a2_s r = { _mm256_add_ps(x.a, y.a), _mm256_add_ps(x.b, y.b) }; return r; }
A2 a2_d a2_add_round_pd(a2_d x, a2_d y, int rz) { (void)rz; a2_d r = { _mm256_add_pd(x.a, y.a), _mm256_add_pd(x.b, y.b) }; return r; }
/* a view of the same bits as another type */
A2 a2_s a2_castsi512_ps(a2_i x) { a2_s r = { _mm256_castsi256_ps(x.a), _mm256_castsi256_ps(x.b) }; return r; }
A2 a2_i a2_castps_si512(a2_s x) { a2_i r = { _mm256_castps_si256(x.a), _mm256_castps_si256(x.b) }; return r; }
A2 a2_d a2_castsi512_pd(a2_i x) { a2_d r = { _mm256_castsi256_pd(x.a), _mm256_castsi256_pd(x.b) }; return r; }
A2 a2_i a2_castpd_si512(a2_d x) { a2_i r = { _mm256_castpd_si256(x.a), _mm256_castpd_si256(x.b) }; return r; }
A2 __m256i a2_castsi512_si256(a2_i x) { return x.a; }
A2 a2_i a2_castsi256_si512(__m256i x) { return a2_pair(x, _mm256_setzero_si256()); }
A2 __m256i a2_extracti64x4_epi64(a2_i x, int k) { return k ? x.b : x.a; }
A2 a2_i a2_inserti64x4(a2_i x, __m256i y, int k) { if (k) x.b = y; else x.a = y; return x; }
A2 a2_i a2_loadu_si512(const void *p) { return a2_pair(_mm256_loadu_si256((const __m256i *)p), _mm256_loadu_si256((const __m256i *)p + 1)); }
A2 void a2_storeu_si512(void *p, a2_i x) { _mm256_storeu_si256((__m256i *)p, x.a); _mm256_storeu_si256((__m256i *)p + 1, x.b); }
A2 int a2_cvtsi512_si32(a2_i x) { return _mm256_cvtsi256_si32(x.a); }
A2 a2_i a2_broadcast_i32x4(__m128i x) { __m256i v = _mm256_broadcastsi128_si256(x); return a2_pair(v, v); }
A2 a2_i a2_setr_epi32(int x0, int x1, int x2, int x3, int x4, int x5, int x6, int x7, int x8, int x9, int x10, int x11, int x12, int x13, int x14,
    int x15) { return a2_pair(_mm256_setr_epi32(x0, x1, x2, x3, x4, x5, x6, x7), _mm256_setr_epi32(x8, x9, x10, x11, x12, x13, x14, x15)); }
A2 a2_i a2_set_epi16(short x31, short x30, short x29, short x28, short x27, short x26, short x25, short x24, short x23, short x22, short x21,
    short x20, short x19, short x18, short x17, short x16, short x15, short x14, short x13, short x12, short x11, short x10, short x9, short x8,
    short x7, short x6, short x5, short x4, short x3, short x2, short x1, short x0) { return a2_pair(_mm256_set_epi16(x15, x14, x13, x12, x11,
    x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, x0), _mm256_set_epi16(x31, x30, x29, x28, x27, x26, x25, x24, x23, x22, x21, x20, x19, x18, x17,
    x16)); }
A2 a2_i a2_cvtepu16_epi32(__m256i x) { return a2_pair(_mm256_cvtepu16_epi32(_mm256_castsi256_si128(x)),
    _mm256_cvtepu16_epi32(_mm256_extracti128_si256(x, 1))); }
A2 a2_i a2_cvtepu32_epi64(__m256i x) { return a2_pair(_mm256_cvtepu32_epi64(_mm256_castsi256_si128(x)),
    _mm256_cvtepu32_epi64(_mm256_extracti128_si256(x, 1))); }
A2 a2_s a2_cvtepi32_ps(a2_i x) { a2_s r = { _mm256_cvtepi32_ps(x.a), _mm256_cvtepi32_ps(x.b) }; return r; }
A2 a2_i a2_cvttps_epi32(a2_s x) { return a2_pair(_mm256_cvttps_epi32(x.a), _mm256_cvttps_epi32(x.b)); }
A2 __m256i a2_cvtepi32_epi16(a2_i x) { __m256i k = _mm256_set1_epi32(0xFFFF); return
    _mm256_permute4x64_epi64(_mm256_packus_epi32(_mm256_and_si256(x.a, k), _mm256_and_si256(x.b, k)), 0xD8); }
A2 __m256i a2_cvtepi64_epi32(a2_i x) { __m256i j = _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6); return
    _mm256_blend_epi32(_mm256_permutevar8x32_epi32(x.a, j), _mm256_permutevar8x32_epi32(x.b, j), 0xF0); }
A2 a2_s a2_permute_ps(a2_s x, int k) { (void)k; a2_s r = { _mm256_permute_ps(x.a, 0xB1), _mm256_permute_ps(x.b, 0xB1) }; return r;        /* only
    0xB1 is used */ }
A2 a2_d a2_permute_pd(a2_d x, int k) { (void)k; a2_d r = { _mm256_permute_pd(x.a, 5), _mm256_permute_pd(x.b, 5) }; return r;              /* only
    0x55 is used */ }
/* comparisons to masks */
A2 uint32_t a2_cmpgt_epi32_mask(a2_i x, a2_i y) { return a2_bits32(a2_pair(_mm256_cmpgt_epi32(x.a, y.a), _mm256_cmpgt_epi32(x.b, y.b))); }
A2 uint32_t a2_cmplt_epi32_mask(a2_i x, a2_i y) { return a2_cmpgt_epi32_mask(y, x); }
A2 uint32_t a2_cmpge_epi32_mask(a2_i x, a2_i y) { return a2_cmpgt_epi32_mask(y, x) ^ 0xFFFFu; }
A2 uint32_t a2_cmpeq_epi32_mask(a2_i x, a2_i y) { return a2_bits32(a2_pair(_mm256_cmpeq_epi32(x.a, y.a), _mm256_cmpeq_epi32(x.b, y.b))); }
A2 uint32_t a2_test_epi32_mask(a2_i x, a2_i y) { return a2_cmpeq_epi32_mask(a2_and_si512(x, y), a2_set1_epi32(0)) ^ 0xFFFFu; }
A2 __m256i a2_less64(__m256i x, __m256i y) { __m256i s = _mm256_set1_epi64x((long long)(1ULL << 63)); return
    _mm256_cmpgt_epi64(_mm256_xor_si256(y, s), _mm256_xor_si256(x, s)); }      /* unsigned */
A2 uint32_t a2_cmpge_epu64_mask(a2_i x, a2_i y) { return a2_bits64(a2_pair(a2_less64(x.a, y.a), a2_less64(x.b, y.b))) ^ 0xFFu; }
A2 a2_i a2_min_epu64(a2_i x, a2_i y) { return a2_blend(y, x, a2_pair(a2_less64(x.a, y.a), a2_less64(x.b, y.b))); }
A2 uint32_t a2_test_epi64_mask(a2_i x, a2_i y) { __m256i o = _mm256_setzero_si256(); x = a2_and_si512(x, y); return
    a2_bits64(a2_pair(_mm256_cmpeq_epi64(x.a, o), _mm256_cmpeq_epi64(x.b, o))) ^ 0xFFu; }
/* with a mask: the lanes outside keep the old value (mask) or are zeros (maskz) */
A2 a2_i a2_mask_mov_epi32(a2_i x, uint32_t m, a2_i y) { return a2_blend(x, y, a2_mask32(m)); }
A2 a2_i a2_mask_blend_epi32(uint32_t m, a2_i x, a2_i y) { return a2_blend(x, y, a2_mask32(m)); }
A2 a2_i a2_mask_set1_epi32(a2_i x, uint32_t m, int v) { return a2_blend(x, a2_set1_epi32(v), a2_mask32(m)); }
A2 a2_i a2_mask_set1_epi16(a2_i x, uint32_t m, short v) { return a2_blend(x, a2_set1_epi16(v), a2_pair(a2_m16(m), a2_m16(m >> 16))); }
A2 a2_i a2_mask_xor_epi32(a2_i x, uint32_t m, a2_i y, a2_i z) { return a2_blend(x, a2_xor_si512(y, z), a2_mask32(m)); }
A2 a2_i a2_maskz_mov_epi32(uint32_t m, a2_i x) { return a2_and_si512(x, a2_mask32(m)); }
A2 a2_i a2_maskz_mov_epi64(uint32_t m, a2_i x) { return a2_and_si512(x, a2_mask64(m)); }
A2 a2_d a2_maskz_mov_pd(uint32_t m, a2_d x) { return a2_castsi512_pd(a2_and_si512(a2_castpd_si512(x), a2_mask64(m))); }
A2 a2_i a2_maskz_sub_epi64(uint32_t m, a2_i x, a2_i y) { return a2_and_si512(a2_pair(_mm256_sub_epi64(x.a, y.a), _mm256_sub_epi64(x.b, y.b)),
    a2_mask64(m)); }
A2 a2_s a2_maskz_add_round_ps(uint32_t m, a2_s x, a2_s y, int rz) { return a2_castsi512_ps(a2_and_si512(a2_castps_si512(a2_add_round_ps(x, y,
    rz)), a2_mask32(m))); }
/* lanes in any order. A word: bits 0 to 2 of its index name it in one of four vectors, bits 3 and 4 the vector */
A2 __m256i a2_pick32(__m256i j, a2_i x, a2_i y)
{
    __m256 u = _mm256_castsi256_ps(_mm256_slli_epi32(j, 28)), v = _mm256_castsi256_ps(_mm256_slli_epi32(j, 27));
#define W(z) _mm256_castsi256_ps(_mm256_permutevar8x32_epi32(z, j))
    return _mm256_castps_si256(_mm256_blendv_ps(_mm256_blendv_ps(W(x.a), W(x.b), u), _mm256_blendv_ps(W(y.a), W(y.b), u), v));
#undef W
}
A2 a2_i a2_permutex2var_epi32(a2_i x, a2_i j, a2_i y) { return a2_pair(a2_pick32(j.a, x, y), a2_pick32(j.b, x, y)); }
A2 a2_i a2_permutexvar_epi32(a2_i j, a2_i x) { return a2_permutex2var_epi32(x, j, x); }
A2 a2_i a2_alignr_epi32(a2_i x, a2_i y, int n) { return a2_permutex2var_epi32(y, a2_add_epi32(a2_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
    12, 13, 14, 15), a2_set1_epi32(n)), x); }
/* A half-word: the word it is in, by the function above, and then the right half of it */
A2 __m256i a2_pick16(__m256i j, a2_i x, a2_i y)
{
    __m256i even = a2_pick32(_mm256_srli_epi32(_mm256_and_si256(j, _mm256_set1_epi32(0xFFFF)), 1), x, y), odd = a2_pick32(_mm256_srli_epi32(j,
    17), x, y);
    __m256i up = _mm256_set1_epi32(16), one = _mm256_set1_epi32(1);
    even = _mm256_srlv_epi32(even, _mm256_mullo_epi32(_mm256_and_si256(j, one), up));
    odd = _mm256_srlv_epi32(odd, _mm256_mullo_epi32(_mm256_and_si256(_mm256_srli_epi32(j, 16), one), up));
    return _mm256_blend_epi16(even, _mm256_slli_epi32(odd, 16), 0xAA);
}
A2 a2_i a2_permutex2var_epi16(a2_i x, a2_i j, a2_i y) { return a2_pair(a2_pick16(j.a, x, y), a2_pick16(j.b, x, y)); }

#ifndef A2_NO_NAMES
#undef __m512i
#undef __m512
#undef __m512d
#undef __mmask16
#undef __mmask32
#define __m512i a2_i
#define __m512 a2_s
#define __m512d a2_d
#define __mmask16 uint16_t
#define __mmask32 uint32_t
#undef _mm512_and_si512
#define _mm512_and_si512 a2_and_si512
#undef _mm512_or_si512
#define _mm512_or_si512 a2_or_si512
#undef _mm512_xor_si512
#define _mm512_xor_si512 a2_xor_si512
#undef _mm512_add_epi32
#define _mm512_add_epi32 a2_add_epi32
#undef _mm512_add_epi16
#define _mm512_add_epi16 a2_add_epi16
#undef _mm512_add_epi64
#define _mm512_add_epi64 a2_add_epi64
#undef _mm512_sub_epi32
#define _mm512_sub_epi32 a2_sub_epi32
#undef _mm512_min_epi32
#define _mm512_min_epi32 a2_min_epi32
#undef _mm512_srli_epi32
#define _mm512_srli_epi32 a2_srli_epi32
#undef _mm512_slli_epi32
#define _mm512_slli_epi32 a2_slli_epi32
#undef _mm512_srli_epi64
#define _mm512_srli_epi64 a2_srli_epi64
#undef _mm512_slli_epi64
#define _mm512_slli_epi64 a2_slli_epi64
#undef _mm512_set1_epi32
#define _mm512_set1_epi32 a2_set1_epi32
#undef _mm512_set1_epi16
#define _mm512_set1_epi16 a2_set1_epi16
#undef _mm512_set1_epi64
#define _mm512_set1_epi64 a2_set1_epi64
#undef _mm512_set1_ps
#define _mm512_set1_ps a2_set1_ps
#undef _mm512_mul_ps
#define _mm512_mul_ps a2_mul_ps
#undef _mm512_min_ps
#define _mm512_min_ps a2_min_ps
#undef _mm512_mul_round_ps
#define _mm512_mul_round_ps a2_mul_round_ps
#undef _mm512_mul_round_pd
#define _mm512_mul_round_pd a2_mul_round_pd
#undef _mm512_add_round_ps
#define _mm512_add_round_ps a2_add_round_ps
#undef _mm512_add_round_pd
#define _mm512_add_round_pd a2_add_round_pd
#undef _mm512_castsi512_ps
#define _mm512_castsi512_ps a2_castsi512_ps
#undef _mm512_castps_si512
#define _mm512_castps_si512 a2_castps_si512
#undef _mm512_castsi512_pd
#define _mm512_castsi512_pd a2_castsi512_pd
#undef _mm512_castpd_si512
#define _mm512_castpd_si512 a2_castpd_si512
#undef _mm512_castsi512_si256
#define _mm512_castsi512_si256 a2_castsi512_si256
#undef _mm512_castsi256_si512
#define _mm512_castsi256_si512 a2_castsi256_si512
#undef _mm512_extracti64x4_epi64
#define _mm512_extracti64x4_epi64 a2_extracti64x4_epi64
#undef _mm512_inserti64x4
#define _mm512_inserti64x4 a2_inserti64x4
#undef _mm512_loadu_si512
#define _mm512_loadu_si512 a2_loadu_si512
#undef _mm512_storeu_si512
#define _mm512_storeu_si512 a2_storeu_si512
#undef _mm512_cvtsi512_si32
#define _mm512_cvtsi512_si32 a2_cvtsi512_si32
#undef _mm512_broadcast_i32x4
#define _mm512_broadcast_i32x4 a2_broadcast_i32x4
#undef _mm512_setr_epi32
#define _mm512_setr_epi32 a2_setr_epi32
#undef _mm512_set_epi16
#define _mm512_set_epi16 a2_set_epi16
#undef _mm512_cvtepu16_epi32
#define _mm512_cvtepu16_epi32 a2_cvtepu16_epi32
#undef _mm512_cvtepu32_epi64
#define _mm512_cvtepu32_epi64 a2_cvtepu32_epi64
#undef _mm512_cvtepi32_ps
#define _mm512_cvtepi32_ps a2_cvtepi32_ps
#undef _mm512_cvttps_epi32
#define _mm512_cvttps_epi32 a2_cvttps_epi32
#undef _mm512_cvtepi32_epi16
#define _mm512_cvtepi32_epi16 a2_cvtepi32_epi16
#undef _mm512_cvtepi64_epi32
#define _mm512_cvtepi64_epi32 a2_cvtepi64_epi32
#undef _mm512_permute_ps
#define _mm512_permute_ps a2_permute_ps
#undef _mm512_permute_pd
#define _mm512_permute_pd a2_permute_pd
#undef _mm512_cmpgt_epi32_mask
#define _mm512_cmpgt_epi32_mask a2_cmpgt_epi32_mask
#undef _mm512_cmplt_epi32_mask
#define _mm512_cmplt_epi32_mask a2_cmplt_epi32_mask
#undef _mm512_cmpge_epi32_mask
#define _mm512_cmpge_epi32_mask a2_cmpge_epi32_mask
#undef _mm512_cmpeq_epi32_mask
#define _mm512_cmpeq_epi32_mask a2_cmpeq_epi32_mask
#undef _mm512_test_epi32_mask
#define _mm512_test_epi32_mask a2_test_epi32_mask
#undef _mm512_cmpge_epu64_mask
#define _mm512_cmpge_epu64_mask a2_cmpge_epu64_mask
#undef _mm512_min_epu64
#define _mm512_min_epu64 a2_min_epu64
#undef _mm512_test_epi64_mask
#define _mm512_test_epi64_mask a2_test_epi64_mask
#undef _mm512_mask_mov_epi32
#define _mm512_mask_mov_epi32 a2_mask_mov_epi32
#undef _mm512_mask_blend_epi32
#define _mm512_mask_blend_epi32 a2_mask_blend_epi32
#undef _mm512_mask_set1_epi32
#define _mm512_mask_set1_epi32 a2_mask_set1_epi32
#undef _mm512_mask_set1_epi16
#define _mm512_mask_set1_epi16 a2_mask_set1_epi16
#undef _mm512_mask_xor_epi32
#define _mm512_mask_xor_epi32 a2_mask_xor_epi32
#undef _mm512_maskz_mov_epi32
#define _mm512_maskz_mov_epi32 a2_maskz_mov_epi32
#undef _mm512_maskz_mov_epi64
#define _mm512_maskz_mov_epi64 a2_maskz_mov_epi64
#undef _mm512_maskz_mov_pd
#define _mm512_maskz_mov_pd a2_maskz_mov_pd
#undef _mm512_maskz_sub_epi64
#define _mm512_maskz_sub_epi64 a2_maskz_sub_epi64
#undef _mm512_maskz_add_round_ps
#define _mm512_maskz_add_round_ps a2_maskz_add_round_ps
#undef _mm512_permutex2var_epi32
#define _mm512_permutex2var_epi32 a2_permutex2var_epi32
#undef _mm512_permutexvar_epi32
#define _mm512_permutexvar_epi32 a2_permutexvar_epi32
#undef _mm512_alignr_epi32
#define _mm512_alignr_epi32 a2_alignr_epi32
#undef _mm512_permutex2var_epi16
#define _mm512_permutex2var_epi16 a2_permutex2var_epi16
#endif
#endif
