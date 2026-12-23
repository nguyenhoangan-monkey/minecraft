#!/usr/bin/env python3
import random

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

def decorationSeed(w, cx, cz):
    a, b = decorationMultipliers(w)
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

rng = random.Random(12345)

# 1. Avalanche test: flip each bit i of w, check distribution of (a(w) ^ a(w ^ 2^i))
N = 4000
min_p = 1.0
max_p = 0.0
worst = None
ws = [rng.getrandbits(64) for _ in range(N)]
base_a = [decorationMultipliers(w)[0] for w in ws]
for i in range(64):
    bit = 1 << i
    counts = [0]*64
    for idx, w in enumerate(ws):
        a2 = decorationMultipliers(w ^ bit)[0]
        diff = base_a[idx] ^ a2
        for j in range(1, 64):
            if (diff >> j) & 1:
                counts[j] += 1
    for j in range(1, 64):
        p = counts[j] / N
        if p < min_p:
            min_p = p
            worst = ('min', i, j, p)
        if p > max_p:
            max_p = p
            worst = ('max', i, j, p)

print(f"Avalanche w -> a(w) across all 64x63 pairs (N={N}): min_p={min_p:.4f}, max_p={max_p:.4f}, worst={worst}")

# 2. Check all 2^12 combinations of (w[0..5], D[5..10]) for chunkX=1, chunkZ=0
seen = set()
M = 50000
for _ in range(M):
    w = rng.getrandbits(64)
    d = decorationSeed(w, 1, 0)
    # w[0..4] = (d ^ 16)[0..4], so independent bits are w[0..5] (6 bits) and d[5..10] (6 bits) = 12 bits -> 4096 combos
    key = (w & 0x3f) | (((d >> 5) & 0x3f) << 6)
    seen.add(key)
print(f"Distinct (w[0..5], D[5..10]) tuples seen in {M} samples: {len(seen)} / 4096")

# 3. Check all 2^12 combinations of (w[5..10], a[1..6]) for fixed L = 0
seen2 = set()
for _ in range(M):
    w = rng.getrandbits(59) << 5
    a, b = decorationMultipliers(w)
    key = ((w >> 5) & 0x3f) | (((a >> 1) & 0x3f) << 6)
    seen2.add(key)
print(f"Distinct (w[5..10], a[1..6]) tuples for L=0 seen in {M} samples: {len(seen2)} / 4096")

# 4. Check (a[31], a[32], b[31], b[32], w[35], w[36], D[35], D[36]) near the 32-bit sign-extend boundary
seen3 = set()
for _ in range(M):
    w = rng.getrandbits(64)
    a, b = decorationMultipliers(w)
    key = (((a >> 30) & 0xf) | (((b >> 30) & 0xf) << 4) | (((w >> 34) & 0xf) << 8))
    seen3.add(key)
print(f"Distinct sign-extend boundary 12-bit tuples seen in {M} samples: {len(seen3)} / 4096")

# 5. Check (lo, hi) = xSetSeed(w) correlations: lo[j] ^ hi[k] for all j,k
N2 = 20000
ws2 = [rng.getrandbits(64) for _ in range(N2)]
los = []
his = []
for w in ws2:
    lo, hi = xSetSeed(w)
    los.append(lo)
    his.append(hi)
max_lh = 0
best_lh = None
for j in range(64):
    for k in range(64):
        c = sum(((los[t] >> j) ^ (his[t] >> k)) & 1 for t in range(N2))
        dev = abs(c / N2 - 0.5)
        if dev > max_lh:
            max_lh = dev
            best_lh = (j, k)
print(f"Max single-bit corr between lo[j] and hi[k] (N={N2}): {max_lh:.5f} at {best_lh}")

# 6. Check if a(w) has any bias mod 2^k, or if w ^ (16*a) has any modular/algebraic invariant
# Check popcount parity of a, b, w, D
for name, fn in [
    ("parity(a)", lambda w, a, b, d: a.bit_count() & 1),
    ("parity(b)", lambda w, a, b, d: b.bit_count() & 1),
    ("parity(a^w)", lambda w, a, b, d: (a ^ w).bit_count() & 1),
    ("parity(d)", lambda w, a, b, d: d.bit_count() & 1),
    ("a[1]^b[1]", lambda w, a, b, d: ((a >> 1) ^ (b >> 1)) & 1),
    ("a[1]^w[5]", lambda w, a, b, d: ((a >> 1) ^ (w >> 5)) & 1),
]:
    cnt = 0
    for w in ws2:
        a, b = decorationMultipliers(w)
        d = ((16 * a) ^ w) & MASK64
        cnt += fn(w, a, b, d)
    print(f"  {name}: {cnt/N2:.5f}")
