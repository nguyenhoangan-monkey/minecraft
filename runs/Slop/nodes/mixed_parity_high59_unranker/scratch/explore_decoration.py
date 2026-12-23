import random
from collections import Counter

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1

kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = (s ^ kSilver) & MASK64
    return mix64(s), mix64((s + kGolden) & MASK64)

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)
    hi2 = rotl(h, 28)
    return res, lo2, hi2

def sign_extend_32(x):
    x &= MASK32
    if x & (1 << 31):
        return x | (MASK32 << 32)
    return x

def nextLongJ(lo, hi):
    r1, lo, hi = next64(lo, hi)
    r2, lo, hi = next64(lo, hi)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    res = (((sign_extend_32(hi32) << 32) & MASK64) + sign_extend_32(lo32)) & MASK64
    return res, lo, hi, r1, r2

def decorationMultipliers(w):
    lo, hi = xSetSeed(w)
    a0, lo, hi, r1, r2 = nextLongJ(lo, hi)
    b0, lo, hi, r3, r4 = nextLongJ(lo, hi)
    return (a0 | 1), (b0 | 1), (r1, r2, r3, r4)

def decorationSeed(w, cx, cz):
    a, b, _ = decorationMultipliers(w)
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

# 1. Verify against hTab in Naive.lean
hTab = [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4, 14, 2, 12, 8, 4, 18, 16, 10, 2, 2, 28, 0, 2, 0, 0, 2]
for i in range(32):
    a1, b1, _ = decorationMultipliers(i + 32 * hTab[i])
    a2, b2, _ = decorationMultipliers(i + 32 * (hTab[i] + 1))
    assert a1 % 4 == a2 % 4 and b1 % 4 == b2 % 4, f"Mismatch at {i}"
print("[OK] Exact match with all 32 entries of Naive.lean hTab!")

# 2. Check L30^-1 masks: L30(x) = x ^ (x >> 30)
def L30_inv(y):
    x = y
    x ^= (x >> 30)
    x ^= (x >> 60)
    return x & MASK64

for k in range(64):
    y = 1 << k
    x = L30_inv(y)
    assert (x ^ (x >> 30)) == y

print("\n--- Testing L30^-1(1 << k) differentials on (1, 0) ---")
rng = random.Random(42)
samples = [rng.getrandbits(64) for _ in range(10000)]

for k in [59, 60, 61, 62, 63, 58, 57, 50, 40, 35]:
    delta = L30_inv(1 << k)
    low5_zero = (delta & 31) == 0
    # Check bit correlations in lo, hi, r1, r2, a, D
    lo_same = [0]*64
    r1_same = [0]*64
    r2_same = [0]*64
    a_same  = [0]*64
    D_same  = [0]*64
    for w in samples:
        lo1, hi1 = xSetSeed(w)
        lo2, hi2 = xSetSeed(w ^ delta)
        a1, b1, (r11, r21, _, _) = decorationMultipliers(w)
        a2, b2, (r12, r22, _, _) = decorationMultipliers(w ^ delta)
        D1 = ((16 * a1) & MASK64) ^ w
        D2 = ((16 * a2) & MASK64) ^ (w ^ delta)
        dlo = lo1 ^ lo2
        dr1 = r11 ^ r12
        dr2 = r21 ^ r22
        da  = a1 ^ a2
        dD  = D1 ^ D2
        for j in range(64):
            if not ((dlo >> j) & 1): lo_same[j] += 1
            if not ((dr1 >> j) & 1): r1_same[j] += 1
            if not ((dr2 >> j) & 1): r2_same[j] += 1
            if not ((da  >> j) & 1): a_same[j]  += 1
            if not ((dD  >> j) & 1): D_same[j]  += 1
    max_lo = max(abs(c/len(samples) - 0.5) for c in lo_same)
    max_r1 = max(abs(c/len(samples) - 0.5) for c in r1_same)
    max_r2 = max(abs(c/len(samples) - 0.5) for c in r2_same)
    max_a  = max(abs(c/len(samples) - 0.5) for c in a_same[1:]) # bit 0 is always 1
    max_D  = max(abs(c/len(samples) - 0.5) for c in D_same[5:]) # bits 0..4 deterministic
    best_lo_bit = max(range(64), key=lambda j: abs(lo_same[j]/len(samples) - 0.5))
    best_r1_bit = max(range(64), key=lambda j: abs(r1_same[j]/len(samples) - 0.5))
    best_r2_bit = max(range(64), key=lambda j: abs(r2_same[j]/len(samples) - 0.5))
    best_a_bit  = max(range(1, 64), key=lambda j: abs(a_same[j]/len(samples) - 0.5))
    best_D_bit  = max(range(5, 64), key=lambda j: abs(D_same[j]/len(samples) - 0.5))
    print(f"k={k:2d} delta={delta:#018x} low5=0:{str(low5_zero):5s} | "
          f"lo[{best_lo_bit:2d}]:{max_lo:.4f} r1[{best_r1_bit:2d}]:{max_r1:.4f} "
          f"r2[{best_r2_bit:2d}]:{max_r2:.4f} a[{best_a_bit:2d}]:{max_a:.4f} D[{best_D_bit:2d}]:{max_D:.4f}")
