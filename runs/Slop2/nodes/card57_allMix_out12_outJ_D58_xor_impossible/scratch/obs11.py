#!/usr/bin/env python3
"""
Exhaustive mathematical verification and adversarial testing for card57_allMix_impossible.
1. Verifies the exact Xoroshiro128++ decorationObs(1, 1) on seed64 satisfies all DecObsProps11
   and all derived barriers used in card57_allMix_impossible.
2. Verifies every boolean identity and case split in Cases (0,1), (0,2), (1,2) (both alpha0 in J
   and alpha0 not in J, both D <= 58 and all-ones forcing) by exhaustive truth-table / symbolic check.
3. Tests small-dimensional toy models (n=3, 4 bits) to confirm no hidden gap in the wire-support
   or cardinality arguments (including D = 57 vs D = 58 vs D >= 59, c.size = 2 vs c.size = 3).
"""

MASK64 = (1 << 64) - 1

def rotl64(x, k):
    return ((x << k) | (x >> (64 - k))) & MASK64

def mix64(z):
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK64
    return (z ^ (z >> 31)) & MASK64

def xSetSeed(seed):
    s0 = (seed ^ 0x6a09e667f3bcc909) & MASK64
    s1 = (s0 - 0x61c8864680b583eb) & MASK64
    return mix64(s0), mix64(s1)

def next64(lo, hi):
    res = (rotl64((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    new_lo = (rotl64(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    new_hi = rotl64(h, 28)
    return res, new_lo, new_hi

def sign_extend_32_to_64(x32):
    x32 &= 0xffffffff
    if x32 & 0x80000000:
        return x32 | 0xffffffff00000000
    return x32

def nextLongJ(lo, hi):
    v1, lo, hi = next64(lo, hi)
    v2, lo, hi = next64(lo, hi)
    hi32 = (v1 >> 32) & 0xffffffff
    lo32 = (v2 >> 32) & 0xffffffff
    res = (((sign_extend_32_to_64(hi32) << 32) & MASK64) + sign_extend_32_to_64(lo32)) & MASK64
    return res, lo, hi

def decorationObs11(w):
    lo, hi = xSetSeed(w)
    x1, lo, hi = nextLongJ(lo, hi)
    x2, lo, hi = nextLongJ(lo, hi)
    a = x1 | 1
    b = x2 | 1
    return (((16 * 1 * a + 16 * 1 * b) & MASK64) ^ w) & MASK64

def bit(x, k):
    return (x >> k) & 1

# Build seed64, B0, B1
B0 = [r for r in range(32)]
B1 = [MASK64 ^ r for r in range(32)]
seed64 = B0 + B1
