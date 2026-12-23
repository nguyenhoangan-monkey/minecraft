import random
from analyze_decor import (
    MASK64, kSilver, kGolden, kMix1, kMix2,
    mix64, xSetSeed, next64, nextLongJ, rngPair, decorationSeed
)

# 1. Check exact bit-invariance of lo, hi, a, b, decorationSeed under single-bit flips w ^ (1 << bit)
N = 2000
rng = random.Random(42)
ws = [rng.getrandbits(64) for _ in range(N)]

print("=== Testing single-bit flips w ^ (1 << k) for k in 0..63 ===")
for k in range(64):
    diff_lo_or = 0
    diff_lo_and = MASK64
    diff_hi_or = 0
    diff_hi_and = MASK64
    diff_a_or = 0
    diff_a_and = MASK64
    diff_b_or = 0
    diff_b_and = MASK64
    diff_d10_or = 0
    diff_d10_and = MASK64
    for w in ws[:200]:
        w2 = w ^ (1 << k)
        lo1, hi1 = xSetSeed(w)
        lo2, hi2 = xSetSeed(w2)
        dlo = lo1 ^ lo2
        dhi = hi1 ^ hi2
        diff_lo_or |= dlo
        diff_lo_and &= dlo
        diff_hi_or |= dhi
        diff_hi_and &= dhi
        a1, b1 = rngPair(w)
        a2, b2 = rngPair(w2)
        da = a1 ^ a2
        db = b1 ^ b2
        diff_a_or |= da
        diff_a_and &= da
        diff_b_or |= db
        diff_b_and &= db
        d1 = decorationSeed(w, 1, 0) ^ decorationSeed(w2, 1, 0)
        diff_d10_or |= d1
        diff_d10_and &= d1
    # Check if any bit is ALWAYS 0 or ALWAYS 1 in the diff
    inv_lo = (MASK64 ^ diff_lo_or) | diff_lo_and
    inv_hi = (MASK64 ^ diff_hi_or) | diff_hi_and
    inv_a = ((MASK64 ^ diff_a_or) | diff_a_and) & ~1 # ignore bit 0
    inv_b = ((MASK64 ^ diff_b_or) | diff_b_and) & ~1
    inv_d10 = ((MASK64 ^ diff_d10_or) | diff_d10_and) & ~0x1f # ignore bits 0..4
    if inv_lo or inv_hi or inv_a or inv_b or inv_d10:
        print(f"k={k:2d}: inv_lo={hex(inv_lo)} inv_hi={hex(inv_hi)} inv_a={hex(inv_a)} inv_b={hex(inv_b)} inv_d10={hex(inv_d10)}")

# 2. Check bias of bits of a(w), b(w), a(w)^b(w), and (a(w) ^ (w>>4))
print("\n=== Checking biases of a(w) and b(w) over 20000 random seeds ===")
M = 20000
counts_a = [0]*64
counts_b = [0]*64
counts_ab = [0]*64
counts_aw = [0]*64
for _ in range(M):
    w = rng.getrandbits(64)
    a, b = rngPair(w)
    for i in range(64):
        if (a >> i) & 1: counts_a[i] += 1
        if (b >> i) & 1: counts_b[i] += 1
        if ((a ^ b) >> i) & 1: counts_ab[i] += 1
        if (((a >> 1) ^ (w >> 5)) >> i) & 1: counts_aw[i] += 1

max_dev_a = max(abs(c - M/2) for c in counts_a[1:])
max_dev_b = max(abs(c - M/2) for c in counts_b[1:])
max_dev_ab = max(abs(c - M/2) for c in counts_ab[1:])
max_dev_aw = max(abs(c - M/2) for c in counts_aw[:59])
print(f"Max dev from {M/2} (sigma={0.5*M**0.5:.1f}): a={max_dev_a}, b={max_dev_b}, a^b={max_dev_ab}, (a>>1)^(w>>5)={max_dev_aw}")

# 3. Check correlations between w_5 and (a_1, b_1) or between D_5 and w_5
c_w5_a1 = sum(((w >> 5) & 1) == ((rngPair(w)[0] >> 1) & 1) for w in ws)
c_w5_b1 = sum(((w >> 5) & 1) == ((rngPair(w)[1] >> 1) & 1) for w in ws)
print(f"w5 == a1: {c_w5_a1}/{N}, w5 == b1: {c_w5_b1}/{N}")
