#!/usr/bin/env python3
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
    if x32 & (1 << 31):
        return x32 | 0xffffffff00000000
    return x32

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

def decorationSeed(w, cx, cz):
    a, b = decorationMultipliers(w)
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

# Cross-check against hTab from Naive.lean!
hTab = [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4, 14, 2, 12, 8, 4, 18, 16, 10, 2, 2,
        28, 0, 2, 0, 0, 2]

ok = True
for i in range(32):
    a0, b0 = decorationMultipliers(i + 32 * hTab[i])
    a1, b1 = decorationMultipliers(i + 32 * (hTab[i] + 1))
    if (a0 % 4 != a1 % 4) or (b0 % 4 != b1 % 4):
        print(f"MISMATCH at i={i}: ({a0%4},{b0%4}) vs ({a1%4},{b1%4})")
        ok = False
print("hTab cross-check:", "PASSED" if ok else "FAILED")

# Check basic statistics of a, b, and D = decorationSeed(w, 1, 0)
import random
rng = random.Random(42)
N = 200000
bit_counts_a = [0]*64
bit_counts_b = [0]*64
bit_counts_d = [0]*64
xor_w_a = [0]*64
for _ in range(N):
    w = rng.getrandbits(64)
    a, b = decorationMultipliers(w)
    d = ((16 * a) ^ w) & MASK64
    for j in range(64):
        if (a >> j) & 1: bit_counts_a[j] += 1
        if (b >> j) & 1: bit_counts_b[j] += 1
        if (d >> j) & 1: bit_counts_d[j] += 1
        if ((w ^ (16*a)) >> j) & 1: xor_w_a[j] += 1

print("a bit deviations from 0.5 (bits 1..63):",
      max(abs(c/N - 0.5) for c in bit_counts_a[1:]))
print("b bit deviations from 0.5 (bits 1..63):",
      max(abs(c/N - 0.5) for c in bit_counts_b[1:]))
print("d bit deviations from 0.5 (bits 0..63):",
      max(abs(c/N - 0.5) for c in bit_counts_d))

# Check if bit 1 of a has any correlation with w bits or o bits
# Wait: check a[j] vs w[k] for all j,k!
corr_max = 0
corr_best = None
ws = [rng.getrandbits(64) for _ in range(50000)]
as_ = []
bs_ = []
ds_ = []
for w in ws:
    a, b = decorationMultipliers(w)
    as_.append(a)
    bs_.append(b)
    ds_.append(((16 * a) ^ w) & MASK64)

for j in range(1, 64):
    for k in range(64):
        cnt = sum(((as_[i] >> j) ^ (ws[i] >> k)) & 1 for i in range(len(ws)))
        dev = abs(cnt / len(ws) - 0.5)
        if dev > corr_max:
            corr_max = dev
            corr_best = (j, k)
print(f"Max single-bit corr between a[j] and w[k]: {corr_max:.5f} at {corr_best}")

corr_max2 = 0
corr_best2 = None
for j in range(64):
    for k in range(64):
        if j < 5 and k == j: continue
        cnt = sum(((ds_[i] >> j) ^ (ws[i] >> k)) & 1 for i in range(len(ws)))
        dev = abs(cnt / len(ws) - 0.5)
        if dev > corr_max2:
            corr_max2 = dev
            corr_best2 = (j, k)
print(f"Max single-bit corr between d[j] and w[k] (excl j=k<5): {corr_max2:.5f} at {corr_best2}")
