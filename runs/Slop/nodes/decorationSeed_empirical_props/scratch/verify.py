"""Independent verification of all data and table facts for decorationSeed_empirical_props.
Bit convention: bit r of a u64 x is (x >> r) & 1 (= BitVec.getLsbD x r)."""
M = (1 << 64) - 1
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb

def rotl(x, r): return ((x << r) | (x >> (64 - r))) & M
def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & M
    x = ((x ^ (x >> 27)) * kMix2) & M
    return x ^ (x >> 31)
def xSetSeed(s):
    s ^= kSilver
    return [mix64(s), mix64((s + kGolden) & M)]
def next64(st):
    lo, hi = st
    res = (rotl((lo + hi) & M, 17) + lo) & M
    h = hi ^ lo
    st[0] = rotl(lo, 49) ^ h ^ ((h << 21) & M)
    st[1] = rotl(h, 28)
    return res
def sext32(x):
    return x | (0xffffffff << 32) if x & 0x80000000 else x
def nextLongJ(st):
    hi32 = (next64(st) >> 32) & 0xffffffff
    lo32 = (next64(st) >> 32) & 0xffffffff
    return (((sext32(hi32) << 32) & M) + sext32(lo32)) & M
def decorationSeed(w, X, Z):
    st = xSetSeed(w)
    a = nextLongJ(st) | 1
    b = nextLongJ(st) | 1
    return ((16 * X * a + 16 * Z * b) & M) ^ w

def seed64(r): return r if r < 32 else M ^ (r - 32)
def bit(x, i): return (x >> i) & 1
def dot(u, v): return bin(u & v).count("1") & 1

import re
src = open("/Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Slop.lean").read()
def vec(name):
    blk = src.split("def " + name)[1].split("]")[0]
    return [int(h, 16) for h in re.findall(r"0x([0-9a-f]+)#64", blk)]
obsTable = vec("obsTable"); dualRows = vec("dualRows")
u62 = 0x213b40f2cde1868a; u65 = 0xfdfbb20107d94f3c
assert len(obsTable) == 64 and len(dualRows) == 64

# (E1) obsTable_eq
O = [decorationSeed(seed64(r), 1, 0) for r in range(64)]
assert O == obsTable, "obsTable mismatch"
print("E1 obsTable_eq: all 64 entries match decorationSeed(seed64 r, 1, 0)")

# (E2) low bits on random seeds + table
import random
for _ in range(2000):
    w = random.getrandbits(64); o = decorationSeed(w, 1, 0)
    assert (o ^ w) & 31 == 16
print("E2 low bits: (o ^ w) mod 32 == 16 on 2000 random seeds")

# (E3) dual certificate in rowComb form
def rowComb(d, k=64):
    acc = 0
    for r in range(k):
        if bit(d, r): acc ^= O[r]
    return acc
def P(j):
    return (1 << j) if j < 62 else ((1 << 63) if j == 62 else 0)
ALL = M; VHI = 0xffffffff00000000
for j in range(64):
    d = dualRows[j]
    assert rowComb(d) == P(j) ^ ((1 << 62) if bit(u62, j) else 0), j
    assert dot(d, ALL) == (1 if j == 63 else 0), j
    assert dot(d, VHI) == bit(u65, j), j
print("E3 C1/C2/C3 dual certificate checks hold for all 64 j")
print("  popcounts u62,u65,u62^u65:", bin(u62).count("1"), bin(u65).count("1"), bin(u62 ^ u65).count("1"))

# (E4) brute-force cross check: nullspace of 64x66 matrix
cols = [sum(bit(O[r], c) << r for r in range(64)) for c in range(64)] + [ALL, VHI]
# Gaussian elimination over GF(2) to get nullspace
import itertools
basis = {}  # pivot bit -> (vector, combo)
null = []
for c, v in enumerate(cols):
    combo = 1 << c
    while v:
        p = v.bit_length() - 1
        if p in basis:
            bv, bc = basis[p]; v ^= bv; combo ^= bc
        else:
            basis[p] = (v, combo); break
    if v == 0: null.append(combo)
print("E4 rank", len(basis), "nullity", len(null))
ws = []
for s in range(1, 1 << len(null)):
    comb = 0
    for t in range(len(null)):
        if s >> t & 1: comb ^= null[t]
    ws.append(bin(comb).count("1"))
print("  nonzero nullspace weights:", sorted(ws))

# (E5) table facts
def chk(name, ok): print(name, "OK" if ok else "FAIL"); assert ok
chk("TF not_zero_B0_16", all(any(bit(O[r], i) for r in range(16)) for i in range(64)))
chk("TF not_one_B1_16", all(any(not bit(O[32 + r], i) for r in range(16)) for i in range(64)))
chk("TF not_one_B0_hi16", all(any(not bit(O[16 + r], i) for r in range(16)) for i in range(64)))
chk("TF ne_w4_B0", all(any(bit(O[r], i) != bit(r, 4) for r in range(32)) for i in range(64)))
hi = lambda r: 1 if r >= 32 else 0
chk("TF pair_not_imp_hi", all(any((bit(O[r], l) ^ hi(r)) == 1 and bit(O[r], i) == 0 for r in range(64)) for l in range(64) for i in range(64)))
chk("TF pair_not_imp_w4", all(any((bit(O[r], l) ^ bit(seed64(r), 4)) == 1 and bit(O[r], i) == 0 for r in range(64)) for l in range(64) for i in range(64)))
chk("TF pair_and_not_zero_B0", all(any(bit(O[r], i) and bit(O[r], j) for r in range(32)) for i in range(64) for j in range(64)))
# seed64 bit identity
assert all(bit(seed64(r), k) == hi(r) for r in range(64) for k in range(5, 64))

# worst-case search length for existential witnesses (kernel cost estimate)
def firstwit(pred, n):
    for r in range(n):
        if pred(r): return r + 1
    return None
mx = max(firstwit(lambda r: (bit(O[r], l) ^ hi(r)) == 1 and bit(O[r], i) == 0, 64) for l in range(64) for i in range(64))
mx2 = max(firstwit(lambda r: (bit(O[r], l) ^ bit(seed64(r), 4)) == 1 and bit(O[r], i) == 0, 64) for l in range(64) for i in range(64))
mx3 = max(firstwit(lambda r: bit(O[r], i) and bit(O[r], j), 32) for i in range(64) for j in range(64))
print("max first-witness index (pair_hi, pair_w4, pair_and):", mx, mx2, mx3)

# (E6) seven witness indices j<62 for each nonzero case
for name, u in [("TF", u62), ("FT", u65), ("TT", u62 ^ u65)]:
    js = [j for j in range(62) if bit(u, j)]
    print("case", name, "set bits below 62:", len(js), "first 7:", js[:7])

# (E7) weight-<=6 brute force on a sample: no dependency among <=3 columns (sanity)
cnt = 0
for k in range(1, 4):
    for S in itertools.combinations(range(66), k):
        v = 0
        for c in S: v ^= cols[c]
        if v == 0: cnt += 1
print("E7 dependencies among <=3 of 66 columns:", cnt)
