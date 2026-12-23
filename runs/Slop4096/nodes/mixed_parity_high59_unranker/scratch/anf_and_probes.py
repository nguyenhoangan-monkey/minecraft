import random
from math import gcd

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
    return res, lo, hi

def decorationMultipliers(w):
    lo, hi = xSetSeed(w)
    a0, lo, hi = nextLongJ(lo, hi)
    b0, lo, hi = nextLongJ(lo, hi)
    return (a0 | 1), (b0 | 1)

def decorationSeed(w, cx, cz):
    a, b = decorationMultipliers(w)
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

# 1. Check ANF (Algebraic Normal Form / Mobius transform = Mahler/Lucas mod 2) of a(w)[1] on a 16-bit slice
def mobius_transform(f):
    """Exact GF(2) ANF via Mobius transform on length 2^n array."""
    a = f[:]
    n = len(a).bit_length() - 1
    for i in range(n):
        step = 1 << i
        for j in range(0, len(a), 2 * step):
            for k in range(step):
                a[j + step + k] ^= a[j + k]
    return a

n_vars = 16
base = 0x123456789abcdef0 & ~((1 << (5 + n_vars)) - 1)
# Test both low slice w[5..20] and high slice w[48..63] and L30^-1 slice
for label, map_fn in [
    ("w[5..20]", lambda u: base | (u << 5)),
    ("w[48..63]", lambda u: (base & ((1<<48)-1)) | (u << 48)),
    ("L30^-1(u<<44)", lambda u: base ^ ((u << 44) ^ (u << 14))),
]:
    bits_a1 = []
    bits_D5 = []
    bits_D55 = []
    for u in range(1 << n_vars):
        w = map_fn(u) & MASK64
        a, b = decorationMultipliers(w)
        D = (((16 * a) & MASK64) ^ w) & MASK64
        bits_a1.append((a >> 1) & 1)
        bits_D5.append((D >> 5) & 1)
        bits_D55.append((D >> 55) & 1)
    anf_a1 = mobius_transform(bits_a1)
    anf_D55 = mobius_transform(bits_D55)
    deg_a1 = max(bin(i).count('1') for i, v in enumerate(anf_a1) if v)
    cnt_a1 = sum(anf_a1)
    deg_D55 = max(bin(i).count('1') for i, v in enumerate(anf_D55) if v)
    cnt_D55 = sum(anf_D55)
    # Count degree <= 2 terms
    low_deg_a1 = sum(v for i, v in enumerate(anf_a1) if bin(i).count('1') <= 2)
    print(f"ANF on {label:14s}: a[1] deg={deg_a1:2d}/{n_vars} terms={cnt_a1:5d}/{1<<n_vars} (deg<=2: {low_deg_a1}), "
          f"D[55] deg={deg_D55:2d}/{n_vars} terms={cnt_D55:5d}/{1<<n_vars}")

# 2. Check correlation between lo and a, and between lo and hi
rng = random.Random(777)
N = 20000
lo_hi_same = [0]*64
lo_a_same = [0]*64
for _ in range(N):
    w = rng.getrandbits(64)
    lo, hi = xSetSeed(w)
    a, b = decorationMultipliers(w)
    d1 = lo ^ hi
    d2 = lo ^ a
    for j in range(64):
        if not ((d1 >> j) & 1): lo_hi_same[j] += 1
        if not ((d2 >> j) & 1): lo_a_same[j] += 1
print(f"\nMax bit bias lo^hi: {max(abs(c/N - 0.5) for c in lo_hi_same):.5f} (expected random ~0.011)")
print(f"Max bit bias lo^a (j>=1): {max(abs(c/N - 0.5) for c in lo_a_same[1:]):.5f}")

# 3. Check degenerate mixed-parity (chunkX, chunkZ) values!
print("\n--- Degenerate mixed-parity (chunkX, chunkZ) checks ---")
for cx, cz in [(1, 0), (0, 1), (1, 1 << 60), ((1 << 60) + 1, 0), ((1 << 63) + 1, 2), (0xffffffffffffffff, 0), (1, 0xfffffffffffffffe)]:
    # Verify low 5 bits and check bit 5 variability on w = 0..1023 (step 32)
    mask = (16 * cx + 16 * cz) & MASK64
    b5_diffs = 0
    for k in range(32):
        w = 32 * k
        D = decorationSeed(w, cx, cz)
        assert ((D ^ mask) & 31) == (w & 31), f"Low 5 mismatch for {cx}, {cz}"
        if ((D ^ mask) >> 5) & 1 != (w >> 5) & 1:
            b5_diffs += 1
    print(f"({cx:#x}, {cz:#x}): mask[4]={(mask>>4)&1}, bit5 differs from w[5] in {b5_diffs}/32 samples")

# 4. Check kMix1, kMix2 small prime factors (just in case!)
def small_factors(n):
    facs = []
    d = 2
    while d * d <= n and d < 100000:
        while n % d == 0:
            facs.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    return facs

print("\nSmall factors of constants:")
for name, c in [("kMix1", kMix1), ("kMix2", kMix2), ("kSilver", kSilver), ("kGolden", kGolden)]:
    print(f"  {name} = {c} -> {small_factors(c)}")
