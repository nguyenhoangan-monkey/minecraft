import random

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

def L30_inv(y):
    x = y
    x ^= (x >> 30)
    x ^= (x >> 60)
    return x & MASK64

# Print exact zero-diff bits in lo for L30_inv(1<<k)
rng = random.Random(123)
samples = [rng.getrandbits(64) for _ in range(5000)]
for k in range(55, 64):
    delta = L30_inv(1 << k)
    or_dlo = 0
    or_dhi = 0
    or_dr1 = 0
    or_da = 0
    # Also check when carry-free in s + kGolden
    or_dhi_cf = 0
    or_dr1_cf = 0
    or_da_cf = 0
    n_cf = 0
    for w in samples:
        s1 = w ^ kSilver
        s2 = (w ^ delta) ^ kSilver
        lo1, hi1 = mix64(s1), mix64((s1 + kGolden) & MASK64)
        lo2, hi2 = mix64(s2), mix64((s2 + kGolden) & MASK64)
        or_dlo |= (lo1 ^ lo2)
        or_dhi |= (hi1 ^ hi2)
        a1, _, (r11, r21, _, _) = decorationMultipliers(w)
        a2, _, (r12, r22, _, _) = decorationMultipliers(w ^ delta)
        or_dr1 |= (r11 ^ r12)
        or_da |= (a1 ^ a2)
        # Check if (s1 + kGolden) ^ (s2 + kGolden) == delta
        if (((s1 + kGolden) & MASK64) ^ ((s2 + kGolden) & MASK64)) == delta:
            n_cf += 1
            or_dhi_cf |= (hi1 ^ hi2)
            or_dr1_cf |= (r11 ^ r12)
            or_da_cf |= (a1 ^ a2)
    z_lo = [j for j in range(64) if not ((or_dlo >> j) & 1)]
    z_r1_cf = [j for j in range(64) if not ((or_dr1_cf >> j) & 1)]
    z_a_cf  = [j for j in range(64) if not ((or_da_cf >> j) & 1)]
    print(f"k={k} (low5=0:{(delta&31)==0}) n_cf={n_cf}/{len(samples)}:")
    print(f"  always-0 bits of dlo:    {z_lo}")
    print(f"  cf-0 bits of dr1:        {z_r1_cf}")
    print(f"  cf-0 bits of da (bit0=0):{z_a_cf}")
