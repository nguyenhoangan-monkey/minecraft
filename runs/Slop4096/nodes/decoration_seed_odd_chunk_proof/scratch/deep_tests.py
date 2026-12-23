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

rng = random.Random(9999)
N = 200000
cnt_pa = 0
cnt_pb = 0
for _ in range(N):
    w = rng.getrandbits(64)
    a, b = decorationMultipliers(w)
    cnt_pa += a.bit_count() & 1
    cnt_pb += b.bit_count() & 1
print(f"N={N}: parity(a)={cnt_pa/N:.5f}, parity(b)={cnt_pb/N:.5f}")

# Check Walsh-Hadamard transform on low 14 bits: (w[5..11], a[1..7]) for fixed L=0
# That's 2^14 = 16384 masks, checking ALL linear combinations of 7 bits of w and 7 bits of a!
M = 200000
hist = [0] * (1 << 14)
for _ in range(M):
    w = rng.getrandbits(59) << 5
    a, _ = decorationMultipliers(w)
    idx = ((w >> 5) & 0x7f) | (((a >> 1) & 0x7f) << 7)
    hist[idx] += 1

# Fast Walsh-Hadamard Transform
f = hist[:]
h = 1
while h < len(f):
    for i in range(0, len(f), h * 2):
        for j in range(i, i + h):
            x = f[j]
            y = f[j + h]
            f[j] = x + y
            f[j + h] = x - y
    h *= 2

max_wht = 0
best_mask = 0
for mask in range(1, len(f)):
    val = abs(f[mask]) / M
    if val > max_wht:
        max_wht = val
        best_mask = mask
print(f"Max WHT bias over all 16383 nonzero masks of (w[5..11], a[1..7]) (M={M}): {max_wht:.5f} at mask={bin(best_mask)}")
print(f"  (Expected random max ~ sqrt(2*ln(16384)/M) = {(2*9.7/M)**0.5:.5f})")

# Also check complementation / negation / simple bit-flip symmetries on a(w)
for name, transform in [
    ("~w", lambda w: w ^ MASK64),
    ("-w", lambda w: (-w) & MASK64),
    ("w ^ 32", lambda w: w ^ 32),
    ("w ^ (1<<63)", lambda w: w ^ (1 << 63)),
    ("w + 32", lambda w: (w + 32) & MASK64),
    ("w ^ kSilver", lambda w: w ^ kSilver),
]:
    a_xors = [0]*64
    K = 10000
    for _ in range(K):
        w = rng.getrandbits(64)
        a1, _ = decorationMultipliers(w)
        a2, _ = decorationMultipliers(transform(w))
        diff = a1 ^ a2
        for j in range(1, 64):
            a_xors[j] += (diff >> j) & 1
    max_dev = max(abs(c/K - 0.5) for c in a_xors[1:])
    print(f"Symmetry test {name:12s}: max bit dev of a(w)^a(T(w)) from 0.5 = {max_dev:.4f}")
