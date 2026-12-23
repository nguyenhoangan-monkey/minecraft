#!/usr/bin/env python3
import random
from collections import Counter

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1

kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) & MASK64) | (x >> (64 - r))

def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = (s ^ kSilver) & MASK64
    lo = mix64(s)
    hi = mix64((s + kGolden) & MASK64)
    return lo, hi

def next64(state):
    lo, hi = state
    result = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl(h, 28)
    return result, (lo2, hi2)

def sext32_to_64(x32):
    x32 &= MASK32
    return (x32 | 0xffffffff00000000) if (x32 & (1 << 31)) else x32

def nextLongJ(state):
    r1, state = next64(state)
    r2, state = next64(state)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    val = (((sext32_to_64(hi32) << 32) & MASK64) + sext32_to_64(lo32)) & MASK64
    return val, state

def decorationMultipliers(w):
    st = xSetSeed(w)
    a, st = nextLongJ(st)
    b, st = nextLongJ(st)
    return (a | 1), (b | 1)

def naf(n):
    digits = []
    while n > 0:
        if n & 1:
            d = 2 - (n & 3)
            n -= d
            digits.append(d)
        else:
            digits.append(0)
        n >>= 1
    return digits

for name, c in [("kMix1", kMix1), ("kMix2", kMix2), ("kSilver", kSilver), ("kGolden", kGolden)]:
    n = naf(c)
    nz = sum(1 for d in n if d != 0)
    print(f"{name} = {hex(c)}: popcount={c.bit_count()}, NAF nonzero={nz}")

# Check modular correlations for m in {3, 5, 7, 9, 15, 17}
rng = random.Random(2026)
N = 100000
samples = []
for _ in range(N):
    w = rng.getrandbits(64)
    a, b = decorationMultipliers(w)
    d10 = ((16 * a) ^ w) & MASK64
    d11 = ((16 * (a + b)) ^ w) & MASK64
    samples.append((w, a, b, d10, d11))

for m in [3, 5, 7, 9, 15, 17]:
    # Check joint distribution of (w % m, d10 % m)
    cnt = Counter((w % m, d10 % m) for w, a, b, d10, d11 in samples)
    expected = N / (m * m)
    chi2 = sum((cnt[(i, j)] - expected)**2 / expected for i in range(m) for j in range(m))
    df = m * m - 1
    print(f"mod {m:2d}: chi2(w%m, D(w,1,0)%m) = {chi2:7.2f} (df={df:3d}, expected~{df})")

# Check joint distribution of (a[1], a[2], b[1], b[2], w[5], w[6]) = 6 bits (64 buckets)
cnt6 = Counter((((a>>1)&3) | (((b>>1)&3)<<2) | (((w>>5)&3)<<4)) for w, a, b, _, _ in samples)
exp6 = N / 64
chi2_6 = sum((cnt6[i] - exp6)**2 / exp6 for i in range(64))
print(f"6-bit joint (a[1..2], b[1..2], w[5..6]): chi2 = {chi2_6:.2f} (df=63)")

# Check pairwise bit biases of D(w, 1, 0)[5..20] ^ w[5..20] = a[1..16] and D(w, 1, 1)[5..20]
# Check if any 2-bit or 3-bit XOR of (w[5..12], D10[5..12]) has bias
# Already did full 14-bit WHT on (w[5..11], a[1..7]); now check (w[57..63], a[53..59]) (TOP bits!)
hist_top = [0] * (1 << 14)
for w, a, b, d10, d11 in samples:
    idx = ((w >> 57) & 0x7f) | (((a >> 53) & 0x7f) << 7)
    hist_top[idx] += 1
f = hist_top[:]
h = 1
while h < len(f):
    for i in range(0, len(f), h * 2):
        for j in range(i, i + h):
            x, y = f[j], f[j + h]
            f[j], f[j + h] = x + y, x - y
    h *= 2
max_top = max(abs(f[m]) / N for m in range(1, len(f)))
print(f"Max WHT bias on TOP bits (w[57..63], a[53..59]) (N={N}): {max_top:.5f} (expected random ~ {(2*9.7/N)**0.5:.5f})")

# Check if D(w, 1, 0) has any fixed points or near-fixed points?
# Note D(w, 1, 0) = (16 * a(w)) ^ w; bit 4 ALWAYS flips (since a is odd), so D(w, 1, 0) != w ALWAYS!
# Wait: what about D(w, 1, 1) = (16 * (a+b)) ^ w? Here bit 4 NEVER flips (a+b is even)!
# Does D(w, 1, 0) ^ w ever equal 16 (i.e. a[1..59] == 0)? Prob 2^-59.
# Check min Hamming weight of a[1..59] in our sample:
min_hw = min(((a >> 1) & ((1 << 59) - 1)).bit_count() for _, a, _, _, _ in samples)
print(f"Min Hamming weight of a[1..59] in {N} samples: {min_hw} (expected ~12-14)")
