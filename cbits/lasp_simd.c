#include <lean/lean.h>
#include <stdint.h>
#include <stddef.h>

#if defined(__x86_64__) || defined(_M_X64)
#include <immintrin.h>

static int lasp_avx2_enabled = 0;

__attribute__((constructor))
static void lasp_detect_cpu(void) {
#if defined(__GNUC__) || defined(__clang__)
  __builtin_cpu_init();
  lasp_avx2_enabled = __builtin_cpu_supports("avx2") ? 1 : 0;
#endif
}

__attribute__((target("avx2")))
static size_t scan_until1_avx2(const uint8_t *base, size_t i, size_t end, uint8_t c0) {
  const __m256i v0 = _mm256_set1_epi8((char)c0);
  while (i + 32 <= end) {
    __m256i v = _mm256_loadu_si256((const __m256i *)(base + i));
    uint32_t m = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, v0));
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 32;
  }
  const __m128i s0 = _mm_set1_epi8((char)c0);
  if (i + 16 <= end) {
    __m128i v = _mm_loadu_si128((const __m128i *)(base + i));
    uint32_t m = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(v, s0));
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 16;
  }
  while (i < end) {
    if (base[i] == c0) return i;
    i++;
  }
  return i;
}

__attribute__((target("avx2")))
static size_t scan_until2_avx2(const uint8_t *base, size_t i, size_t end, uint8_t c0, uint8_t c1) {
  const __m256i v0 = _mm256_set1_epi8((char)c0);
  const __m256i v1 = _mm256_set1_epi8((char)c1);
  while (i + 32 <= end) {
    __m256i v = _mm256_loadu_si256((const __m256i *)(base + i));
    __m256i eq = _mm256_or_si256(_mm256_cmpeq_epi8(v, v0), _mm256_cmpeq_epi8(v, v1));
    uint32_t m = (uint32_t)_mm256_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 32;
  }
  const __m128i s0 = _mm_set1_epi8((char)c0);
  const __m128i s1 = _mm_set1_epi8((char)c1);
  if (i + 16 <= end) {
    __m128i v = _mm_loadu_si128((const __m128i *)(base + i));
    __m128i eq = _mm_or_si128(_mm_cmpeq_epi8(v, s0), _mm_cmpeq_epi8(v, s1));
    uint32_t m = (uint32_t)_mm_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 16;
  }
  while (i < end) {
    uint8_t b = base[i];
    if (b == c0 || b == c1) return i;
    i++;
  }
  return i;
}

__attribute__((target("avx2")))
static size_t scan_until3_avx2(const uint8_t *base, size_t i, size_t end,
                               uint8_t c0, uint8_t c1, uint8_t c2) {
  const __m256i v0 = _mm256_set1_epi8((char)c0);
  const __m256i v1 = _mm256_set1_epi8((char)c1);
  const __m256i v2 = _mm256_set1_epi8((char)c2);
  while (i + 32 <= end) {
    __m256i v = _mm256_loadu_si256((const __m256i *)(base + i));
    __m256i eq = _mm256_or_si256(
        _mm256_or_si256(_mm256_cmpeq_epi8(v, v0), _mm256_cmpeq_epi8(v, v1)),
        _mm256_cmpeq_epi8(v, v2));
    uint32_t m = (uint32_t)_mm256_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 32;
  }
  const __m128i s0 = _mm_set1_epi8((char)c0);
  const __m128i s1 = _mm_set1_epi8((char)c1);
  const __m128i s2 = _mm_set1_epi8((char)c2);
  if (i + 16 <= end) {
    __m128i v = _mm_loadu_si128((const __m128i *)(base + i));
    __m128i eq = _mm_or_si128(
        _mm_or_si128(_mm_cmpeq_epi8(v, s0), _mm_cmpeq_epi8(v, s1)),
        _mm_cmpeq_epi8(v, s2));
    uint32_t m = (uint32_t)_mm_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 16;
  }
  while (i < end) {
    uint8_t b = base[i];
    if (b == c0 || b == c1 || b == c2) return i;
    i++;
  }
  return i;
}

__attribute__((target("avx2")))
static size_t scan_until4_avx2(const uint8_t *base, size_t i, size_t end,
                               uint8_t c0, uint8_t c1, uint8_t c2, uint8_t c3) {
  const __m256i v0 = _mm256_set1_epi8((char)c0);
  const __m256i v1 = _mm256_set1_epi8((char)c1);
  const __m256i v2 = _mm256_set1_epi8((char)c2);
  const __m256i v3 = _mm256_set1_epi8((char)c3);
  while (i + 32 <= end) {
    __m256i v = _mm256_loadu_si256((const __m256i *)(base + i));
    __m256i eq = _mm256_or_si256(
        _mm256_or_si256(_mm256_cmpeq_epi8(v, v0), _mm256_cmpeq_epi8(v, v1)),
        _mm256_or_si256(_mm256_cmpeq_epi8(v, v2), _mm256_cmpeq_epi8(v, v3)));
    uint32_t m = (uint32_t)_mm256_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 32;
  }
  const __m128i s0 = _mm_set1_epi8((char)c0);
  const __m128i s1 = _mm_set1_epi8((char)c1);
  const __m128i s2 = _mm_set1_epi8((char)c2);
  const __m128i s3 = _mm_set1_epi8((char)c3);
  if (i + 16 <= end) {
    __m128i v = _mm_loadu_si128((const __m128i *)(base + i));
    __m128i eq = _mm_or_si128(
        _mm_or_si128(_mm_cmpeq_epi8(v, s0), _mm_cmpeq_epi8(v, s1)),
        _mm_or_si128(_mm_cmpeq_epi8(v, s2), _mm_cmpeq_epi8(v, s3)));
    uint32_t m = (uint32_t)_mm_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 16;
  }
  while (i < end) {
    uint8_t b = base[i];
    if (b == c0 || b == c1 || b == c2 || b == c3) return i;
    i++;
  }
  return i;
}

__attribute__((target("avx2")))
static size_t scan_while_range_avx2(const uint8_t *base, size_t i, size_t end,
                                    uint8_t lo, uint8_t hi) {
  const uint8_t span = (uint8_t)(hi - lo);
  const __m256i vlo = _mm256_set1_epi8((char)lo);
  const __m256i vbias = _mm256_set1_epi8((char)0x80);
  const __m256i vlim = _mm256_set1_epi8((char)(span ^ 0x80));
  while (i + 32 <= end) {
    __m256i v = _mm256_loadu_si256((const __m256i *)(base + i));
    __m256i adj = _mm256_xor_si256(_mm256_sub_epi8(v, vlo), vbias);
    __m256i out = _mm256_cmpgt_epi8(adj, vlim);
    uint32_t m = (uint32_t)_mm256_movemask_epi8(out);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 32;
  }
  while (i < end) {
    if ((uint8_t)(base[i] - lo) > span) return i;
    i++;
  }
  return i;
}

__attribute__((target("avx2")))
static size_t scan_while_ascii_lut_avx2(const uint8_t *base, size_t i, size_t end,
                                        const uint8_t *lo16) {
  const __m128i lo128 = _mm_loadu_si128((const __m128i *)lo16);
  const __m256i lo_lut = _mm256_broadcastsi128_si256(lo128);
  const __m128i hi128 = _mm_setr_epi8(1, 2, 4, 8, 16, 32, 64, (char)128, 0, 0, 0, 0, 0, 0, 0, 0);
  const __m256i hi_lut = _mm256_broadcastsi128_si256(hi128);
  const __m256i mask0f = _mm256_set1_epi8(0x0F);
  const __m256i zero = _mm256_setzero_si256();
  while (i + 32 <= end) {
    __m256i v = _mm256_loadu_si256((const __m256i *)(base + i));
    __m256i lo = _mm256_shuffle_epi8(lo_lut, _mm256_and_si256(v, mask0f));
    __m256i hi = _mm256_shuffle_epi8(hi_lut, _mm256_and_si256(_mm256_srli_epi16(v, 4), mask0f));
    __m256i hit = _mm256_and_si256(lo, hi);
    uint32_t m = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(hit, zero));
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 32;
  }
  while (i < end) {
    uint8_t b = base[i];
    if (b >= 128 || !(lo16[b & 0x0F] & (uint8_t)(1u << (b >> 4)))) return i;
    i++;
  }
  return i;
}

static size_t scan_until1_sse2(const uint8_t *base, size_t i, size_t end, uint8_t c0) {
  const __m128i s0 = _mm_set1_epi8((char)c0);
  while (i + 16 <= end) {
    __m128i v = _mm_loadu_si128((const __m128i *)(base + i));
    uint32_t m = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(v, s0));
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 16;
  }
  while (i < end) {
    if (base[i] == c0) return i;
    i++;
  }
  return i;
}

static size_t scan_until2_sse2(const uint8_t *base, size_t i, size_t end, uint8_t c0, uint8_t c1) {
  const __m128i s0 = _mm_set1_epi8((char)c0);
  const __m128i s1 = _mm_set1_epi8((char)c1);
  while (i + 16 <= end) {
    __m128i v = _mm_loadu_si128((const __m128i *)(base + i));
    __m128i eq = _mm_or_si128(_mm_cmpeq_epi8(v, s0), _mm_cmpeq_epi8(v, s1));
    uint32_t m = (uint32_t)_mm_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 16;
  }
  while (i < end) {
    uint8_t b = base[i];
    if (b == c0 || b == c1) return i;
    i++;
  }
  return i;
}

static size_t scan_until3_sse2(const uint8_t *base, size_t i, size_t end,
                               uint8_t c0, uint8_t c1, uint8_t c2) {
  const __m128i s0 = _mm_set1_epi8((char)c0);
  const __m128i s1 = _mm_set1_epi8((char)c1);
  const __m128i s2 = _mm_set1_epi8((char)c2);
  while (i + 16 <= end) {
    __m128i v = _mm_loadu_si128((const __m128i *)(base + i));
    __m128i eq = _mm_or_si128(
        _mm_or_si128(_mm_cmpeq_epi8(v, s0), _mm_cmpeq_epi8(v, s1)),
        _mm_cmpeq_epi8(v, s2));
    uint32_t m = (uint32_t)_mm_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 16;
  }
  while (i < end) {
    uint8_t b = base[i];
    if (b == c0 || b == c1 || b == c2) return i;
    i++;
  }
  return i;
}

static size_t scan_until4_sse2(const uint8_t *base, size_t i, size_t end,
                               uint8_t c0, uint8_t c1, uint8_t c2, uint8_t c3) {
  const __m128i s0 = _mm_set1_epi8((char)c0);
  const __m128i s1 = _mm_set1_epi8((char)c1);
  const __m128i s2 = _mm_set1_epi8((char)c2);
  const __m128i s3 = _mm_set1_epi8((char)c3);
  while (i + 16 <= end) {
    __m128i v = _mm_loadu_si128((const __m128i *)(base + i));
    __m128i eq = _mm_or_si128(
        _mm_or_si128(_mm_cmpeq_epi8(v, s0), _mm_cmpeq_epi8(v, s1)),
        _mm_or_si128(_mm_cmpeq_epi8(v, s2), _mm_cmpeq_epi8(v, s3)));
    uint32_t m = (uint32_t)_mm_movemask_epi8(eq);
    if (m != 0) return i + (size_t)__builtin_ctz(m);
    i += 16;
  }
  while (i < end) {
    uint8_t b = base[i];
    if (b == c0 || b == c1 || b == c2 || b == c3) return i;
    i++;
  }
  return i;
}
#endif

LEAN_EXPORT size_t lasp_scan_until1(b_lean_obj_arg bs, size_t len, size_t pos, uint8_t c0) {
  if (pos >= len) return pos;
  const uint8_t *base = lean_sarray_cptr(bs);
#if defined(__x86_64__) || defined(_M_X64)
  if (__builtin_expect(lasp_avx2_enabled, 1))
    return scan_until1_avx2(base, pos, len, c0);
  return scan_until1_sse2(base, pos, len, c0);
#else
  while (pos < len) {
    if (base[pos] == c0) return pos;
    pos++;
  }
  return pos;
#endif
}

LEAN_EXPORT size_t lasp_scan_until2(b_lean_obj_arg bs, size_t len, size_t pos,
                                    uint8_t c0, uint8_t c1) {
  if (pos >= len) return pos;
  const uint8_t *base = lean_sarray_cptr(bs);
#if defined(__x86_64__) || defined(_M_X64)
  if (__builtin_expect(lasp_avx2_enabled, 1))
    return scan_until2_avx2(base, pos, len, c0, c1);
  return scan_until2_sse2(base, pos, len, c0, c1);
#else
  while (pos < len) {
    uint8_t b = base[pos];
    if (b == c0 || b == c1) return pos;
    pos++;
  }
  return pos;
#endif
}

LEAN_EXPORT size_t lasp_scan_until3(b_lean_obj_arg bs, size_t len, size_t pos,
                                    uint8_t c0, uint8_t c1, uint8_t c2) {
  if (pos >= len) return pos;
  const uint8_t *base = lean_sarray_cptr(bs);
#if defined(__x86_64__) || defined(_M_X64)
  if (__builtin_expect(lasp_avx2_enabled, 1))
    return scan_until3_avx2(base, pos, len, c0, c1, c2);
  return scan_until3_sse2(base, pos, len, c0, c1, c2);
#else
  while (pos < len) {
    uint8_t b = base[pos];
    if (b == c0 || b == c1 || b == c2) return pos;
    pos++;
  }
  return pos;
#endif
}

LEAN_EXPORT size_t lasp_scan_until4(b_lean_obj_arg bs, size_t len, size_t pos,
                                    uint8_t c0, uint8_t c1, uint8_t c2, uint8_t c3) {
  if (pos >= len) return pos;
  const uint8_t *base = lean_sarray_cptr(bs);
#if defined(__x86_64__) || defined(_M_X64)
  if (__builtin_expect(lasp_avx2_enabled, 1))
    return scan_until4_avx2(base, pos, len, c0, c1, c2, c3);
  return scan_until4_sse2(base, pos, len, c0, c1, c2, c3);
#else
  while (pos < len) {
    uint8_t b = base[pos];
    if (b == c0 || b == c1 || b == c2 || b == c3) return pos;
    pos++;
  }
  return pos;
#endif
}

LEAN_EXPORT size_t lasp_scan_while_range(b_lean_obj_arg bs, size_t len, size_t pos,
                                         uint8_t lo, uint8_t hi) {
  if (pos >= len || lo > hi) return pos;
  const uint8_t *base = lean_sarray_cptr(bs);
  const uint8_t span = (uint8_t)(hi - lo);
  /* Short-run fast path (0..3 bytes, e.g., PPM RGB 0..255 or short numbers) */
  if ((uint8_t)(base[pos] - lo) > span) return pos;
  pos++;
  if (pos < len && (uint8_t)(base[pos] - lo) <= span) {
    pos++;
    if (pos < len && (uint8_t)(base[pos] - lo) <= span) {
      pos++;
    } else {
      return pos;
    }
  } else {
    return pos;
  }
#if defined(__x86_64__) || defined(_M_X64)
  if (__builtin_expect(lasp_avx2_enabled, 1) && pos + 32 <= len)
    return scan_while_range_avx2(base, pos, len, lo, hi);
#endif
  while (pos < len && (uint8_t)(base[pos] - lo) <= span) pos++;
  return pos;
}

LEAN_EXPORT size_t lasp_scan_while_ascii_lut(b_lean_obj_arg bs, size_t len, size_t pos,
                                             b_lean_obj_arg lo16_arr) {
  if (pos >= len) return pos;
  const uint8_t *base = lean_sarray_cptr(bs);
  const uint8_t *lo16 = lean_sarray_cptr(lo16_arr);
  /* 8-byte scalar fast path avoids YMM setup on short 1-8 byte atoms/moves/keys */
  size_t lim = pos + 8;
  if (lim > len) lim = len;
  while (pos < lim) {
    uint8_t b = base[pos];
    if (b >= 128 || !(lo16[b & 0x0F] & (uint8_t)(1u << (b >> 4)))) return pos;
    pos++;
  }
  if (pos >= len) return pos;
#if defined(__x86_64__) || defined(_M_X64)
  if (__builtin_expect(lasp_avx2_enabled, 1) && pos + 32 <= len)
    return scan_while_ascii_lut_avx2(base, pos, len, lo16);
#endif
  while (pos < len) {
    uint8_t b = base[pos];
    if (b >= 128 || !(lo16[b & 0x0F] & (uint8_t)(1u << (b >> 4)))) return pos;
    pos++;
  }
  return pos;
}

LEAN_EXPORT size_t lasp_scan_ws_comment(b_lean_obj_arg bs, size_t len, size_t pos,
                                        uint8_t ws_base, uint64_t ws_mask,
                                        uint8_t comment_byte) {
  const uint8_t *base = lean_sarray_cptr(bs);
  while (pos < len) {
    uint8_t b = base[pos];
    uint64_t d = (uint64_t)b - (uint64_t)ws_base;
    if (d < 64 && ((ws_mask >> d) & 1ULL)) {
      pos++;
    } else if (b == comment_byte) {
      pos++;
#if defined(__x86_64__) || defined(_M_X64)
      if (__builtin_expect(lasp_avx2_enabled, 1))
        pos = scan_until2_avx2(base, pos, len, 10, 13);
      else
        pos = scan_until2_sse2(base, pos, len, 10, 13);
#else
      while (pos < len && base[pos] != 10 && base[pos] != 13) pos++;
#endif
    } else {
      break;
    }
  }
  return pos;
}

LEAN_EXPORT lean_obj_res lasp_parse_ascii_int(b_lean_obj_arg bs, size_t len,
                                              size_t start, size_t stop) {
  if (stop > len) stop = len;
  if (start >= stop) return lean_int64_to_int(0);
  const uint8_t *p = lean_sarray_cptr(bs) + start;
  size_t n = stop - start;
  uint64_t acc = 0;
  if (n == 1) {
    acc = (uint64_t)(p[0] - 48);
  } else if (n == 2) {
    acc = (uint64_t)(p[0] - 48) * 10ULL + (uint64_t)(p[1] - 48);
  } else if (n == 3) {
    acc = (uint64_t)(p[0] - 48) * 100ULL + (uint64_t)(p[1] - 48) * 10ULL + (uint64_t)(p[2] - 48);
  } else {
    for (size_t i = 0; i < n; i++) {
      acc = acc * 10ULL + (uint64_t)(p[i] - 48);
    }
  }
  if (__builtin_expect(acc <= 0x7FFFFFFFULL, 1)) {
    return lean_int64_to_int((int64_t)acc);
  }
  return lean_nat_to_int(lean_uint64_to_nat(acc));
}

LEAN_EXPORT lean_obj_res lasp_bytes_to_string(b_lean_obj_arg bs, size_t start, size_t stop) {
  size_t len = lean_sarray_size(bs);
  if (stop > len) stop = len;
  if (start >= stop) return lean_mk_string_from_bytes("", 0);
  const char *p = (const char *)(lean_sarray_cptr(bs) + start);
  return lean_mk_string_from_bytes(p, stop - start);
}

LEAN_EXPORT uint8_t lasp_span_contains_byte(b_lean_obj_arg bs, size_t start, size_t stop, uint8_t needle) {
  size_t len = lean_sarray_size(bs);
  if (stop > len) stop = len;
  if (start >= stop) return 0;
  const uint8_t *base = lean_sarray_cptr(bs);
#if defined(__x86_64__) || defined(_M_X64)
  size_t found;
  if (__builtin_expect(lasp_avx2_enabled, 1))
    found = scan_until1_avx2(base, start, stop, needle);
  else
    found = scan_until1_sse2(base, start, stop, needle);
  return found < stop ? 1 : 0;
#else
  for (size_t i = start; i < stop; i++) {
    if (base[i] == needle) return 1;
  }
  return 0;
#endif
}
