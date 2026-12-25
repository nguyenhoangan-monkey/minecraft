#!/usr/bin/env python3
"""
Exact Python implementation of Minecraft/Reference.lean's decorationSeed
for (chunkX, chunkZ) = (1, 1), cross-checked against Naive.lean constants,
plus exploration of observation properties for the 3-gate lower bound.
"""

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1

kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

def rotl(x, r):
    x &= MASK64
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x &= MASK64
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = (s ^ kSilver) & MASK64
    lo = mix64(s)
    hi = mix64((s + kGolden) & MASK64)
    return (lo, hi)

def next64(state):
    lo, hi = state
    result = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    new_lo = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    new_hi = rotl(h, 28)
    return result, (new_lo, new_hi)

def signExtend32to64(x32):
    x32 &= MASK32
    if x32 & (1 << 31):
        return x32 | (MASK32 << 32)
    return x32

def nextLongJ(state):
    r1, state = next64(state)
    r2, state = next64(state)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    res = (((signExtend32to64(hi32) << 32) & MASK64) + signExtend32to64(lo32)) & MASK64
    return res, state

def decorationSeed(world, chunkX=1, chunkZ=1):
    st = xSetSeed(world)
    a, st = nextLongJ(st)
    a |= 1
    b, st = nextLongJ(st)
    b |= 1
    return ((16 * chunkX * a + 16 * chunkZ * b) & MASK64) ^ (world & MASK64)

# Cross-check against Naive.lean missMaskVal!
hTab = [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4, 14, 2, 12, 8, 4, 18, 16, 10, 2, 2,
        28, 0, 2, 0, 0, 2]
expected_missMaskVal = {
    (0, 0): 0x00000000, (0, 1): 0xf4a96d9f, (0, 2): 0xffffffff, (0, 3): 0x0b569260,
    (1, 0): 0x3e00ec83, (1, 1): 0x35567ee3, (1, 2): 0xc1ff137c, (1, 3): 0xcaa9811c,
}
for (rx, rz), exp in expected_missMaskVal.items():
    val = 0
    for L in range(32):
        d = decorationSeed(L + 32 * hTab[L], rx, rz)
        if (d >> 5) & 1:
            val |= (1 << L)
    assert val == exp, f"Mismatch for ({rx},{rz}): got {hex(val)}, expected {hex(exp)}"
print("ALL 8 missMaskVal cross-checks PASSED EXACTLY!")

# Now check W_top = {0xffffffffffffffe0 | k : k in 0..31}
W_top = [0xffffffffffffffe0 | k for k in range(32)]
O_top = [decorationSeed(w, 1, 1) for w in W_top]

# Verify low 5 bits match
for w, o in zip(W_top, O_top):
    assert (o & 31) == (w & 31)
print("Low 5 bits match on all 32 seeds of W_top!")

# Check: on W_top, how do obs bits behave?
# 1. Is any single bit o_i constant on W_top?
const_bits = []
for i in range(64):
    vals = set((o >> i) & 1 for o in O_top)
    if len(vals) < 2:
        const_bits.append((i, vals))
print(f"Constant bits on W_top (32 seeds): {const_bits}")

# 2. On each of the 5 subcubes of size 16 (w_b = 1 for b in 0..4), is any o_i constant?
for b in range(5):
    sub = [o for w, o in zip(W_top, O_top) if (w >> b) & 1]
    assert len(sub) == 16
    c = [i for i in range(64) if len(set((o >> i) & 1 for o in sub)) < 2]
    print(f"Constant bits on W_top[w_{b}=1] (16 seeds): {c}")

# 3. For pairs (i, j) with i < j, does (o_i, o_j) hit ALL 4 values in {0,1}^2 on W_top?
missing_pairs = []
for i in range(64):
    for j in range(i + 1, 64):
        vals = set((((o >> i) & 1), ((o >> j) & 1)) for o in O_top)
        if len(vals) < 4:
            missing_pairs.append((i, j, vals))
print(f"Pairs (o_i, o_j) missing a value on W_top (32 seeds): {len(missing_pairs)} -> {missing_pairs[:10]}")

# 4. For triples (i, j, k) with i < j < k, is o_i ^ o_j ^ o_k EVER constant on W_top?
const_triples = []
for i in range(64):
    for j in range(i + 1, 64):
        for k in range(j + 1, 64):
            vals = set((((o >> i) ^ (o >> j) ^ (o >> k)) & 1) for o in O_top)
            if len(vals) < 2:
                const_triples.append((i, j, k, vals))
print(f"Triples with o_i ^ o_j ^ o_k constant on W_top (32 seeds): {len(const_triples)} -> {const_triples[:10]}")

# 5. For 4-tuples (i, j, k, l), could any 3-gate formula on W_top be constant?
# Actually wait: for obs-pure outputs w_t (t >= 5), we don't have to restrict to W_top!
# On W_top, w_t = 1 for all t >= 5, so ANY obs-pure formula computing w_t MUST be constant 1 on W_top,
# Wait: a 3-gate formula on 4 obs bits can be constant 1 on W_top ONLY if some 4-tuple (o_i, o_j, o_k, o_l)
# misses at least one pattern? No! Even better: on W_top, let's check if ANY non-trivial 3-gate formula
# of obs bits is constant on W_top! Wait: e.g. o_i & o_j = 0 if (1,1) is missed!
# Let's check for triples (i,j,k) whether ALL 8 values in {0,1}^3 are hit on W_top:
missing_triples_8 = 0
for i in range(64):
    for j in range(i + 1, 64):
        for k in range(j + 1, 64):
            vals = set((((o >> i) & 1) | (((o >> j) & 1) << 1) | (((o >> k) & 1) << 2)) for o in O_top)
            if len(vals) < 8:
                missing_triples_8 += 1
print(f"Triples (o_i, o_j, o_k) missing at least 1 of 8 patterns on W_top (32 seeds): {missing_triples_8} / {64*63*62//6}")
