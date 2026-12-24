"""Numerical checks for the synth_lo3 blueprint (revision 1).

Checks, with all words as Python ints:
  * mix64_lo_shared  (C6): mix64 (x0 ^ v0World d) = Lexpr(a0, bLow, P2, d), all d in 0..3
  * mul_append_split (C7): (H ++ Lo) * K = (P[s..s+m) + H*K mod 2^m) ++ P[0..s), P = Lo*K
  * xor_shr30_v0World (C8)   and   append_xor_shr27 (C9), free variables independent
  * NAF constants and synth costs
"""
import random

random.seed(20261224)
M64 = (1 << 64) - 1
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb


def mask(w):
    return (1 << w) - 1


def ext(x, s, w):  # BitVec.extractLsb' s w x
    return (x >> s) & mask(w)


def app(hi, lo, wlo):  # hi ++ lo  (lo has width wlo)
    return (hi << wlo) | (lo & mask(wlo))


def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & M64
    x = ((x ^ (x >> 27)) * kMix2) & M64
    return x ^ (x >> 31)


def v0World(d):
    return ((d << 28) | (d << 58)) & M64


def Lexpr(a0, bLow, P2, d):
    bTop = (ext(bLow, 58, 6) + ((ext(a0, 58, 6) ^ d) * (kMix1 & 63))) & 63
    cTop = app(app(bTop, ext(bLow, 37, 21), 21), ext(bLow, 31, 6) ^ bTop, 6)  # 33 bits
    dd = app((ext(P2, 31, 33) + cTop * (kMix2 & mask(33))) & mask(33), ext(P2, 0, 31), 31)
    return dd ^ (dd >> 31)


def shared(x0):
    a0 = x0 ^ (x0 >> 30)
    bLow = (ext(a0, 0, 58) * kMix1) & M64          # (0#6 ++ a0[0..58)) * kMix1
    cBase = bLow ^ (bLow >> 27)
    P2 = (ext(cBase, 0, 31) * kMix2) & M64          # (0#33 ++ cBase[0..31)) * kMix2
    return a0, bLow, P2


bad = {"C6": 0, "C7": 0, "C8": 0, "C9": 0}
N = 100000
for t in range(N):
    x0 = random.getrandbits(64)
    if t < 64:
        x0 = [0, M64, 1 << 63, 1 << 58, (1 << 28) | (1 << 29), 3 << 58][t % 6] ^ (t // 6)
    d = random.randrange(4)
    a0, bLow, P2 = shared(x0)
    bad["C6"] += mix64(x0 ^ v0World(d)) != Lexpr(a0, bLow, P2, d)
    # C7, random widths
    m = random.randrange(0, 12)
    s = random.randrange(0, 12)
    w = m + s
    H = random.getrandbits(m) if m else 0
    Lo = random.getrandbits(s) if s else 0
    K = random.getrandbits(w) if w else 0
    P = (Lo * K) & mask(w)
    lhs = (app(H, Lo, s) * K) & mask(w)
    rhs = app((ext(P, s, m) + H * (K & mask(m))) & mask(m), ext(P, 0, s), s)
    bad["C7"] += lhs != rhs
    # C8: (x0 ^ v) ^ ((x0 ^ v) >> 30) = (a0[58..64) ^ d) ++ a0[0..58)
    y = x0 ^ v0World(d)
    bad["C8"] += (y ^ (y >> 30)) != app(ext(a0, 58, 6) ^ d, ext(a0, 0, 58), 58)
    # C9: b = bTop ++ bLow[0..58);  b ^ (b >> 27) = cTop ++ (bLow ^ bLow>>27)[0..31)
    bTop = random.getrandbits(6)
    bL = random.getrandbits(64)
    b = app(bTop, ext(bL, 0, 58), 58)
    cTop = app(app(bTop, ext(bL, 37, 21), 21), ext(bL, 31, 6) ^ bTop, 6)
    bad["C9"] += (b ^ (b >> 27)) != app(cTop, ext(bL ^ (bL >> 27), 0, 31), 31)
print("failures out of", N, ":", bad)


# NAF chains: shiftSum (1#w) p0 ps - shiftSum (1#w) q0 qs = K, and shiftSumCost
def shiftSum(X, p0, ps, w):
    acc = (X << p0) & mask(w)
    for p in ps:
        acc = (acc + ((X << p) & mask(w))) & mask(w)
    return acc


def cost(w, ps):
    return sum(5 * max(w - p, 0) for p in ps)


rows = [
    ("kMix1/64", 64, kMix1, 0, [11, 16, 18, 24, 29, 32, 43, 46], 3,
     [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62]),
    ("kMix2/64", 64, kMix2, 9, [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63], 0,
     [2, 4, 20, 24, 32, 34, 38, 54]),
    ("kMix2/33", 33, kMix2 & mask(33), 9, [12, 16, 22, 26, 28, 32], 0, [2, 4, 20, 24]),
    ("kMix1/6", 6, kMix1 & 63, 0, [], 3, []),
]
total = {}
for name, w, K, p0, ps, q0, qs in rows:
    v = (shiftSum(1, p0, ps, w) - shiftSum(1, q0, qs, w)) & mask(w)
    c = cost(w, ps) + cost(w, qs) + 6 * w
    total[name] = c
    print(f"{name}: K={K:#x} chain={v:#x} ok={v == K} cost={c}")

perDelta = 6 + total["kMix1/6"] + 5 * 6 + 6 + total["kMix2/33"] + 5 * 33 + 64
sharedCost = 64 + total["kMix1/64"] + 64 + total["kMix2/64"]
print("per-delta", perDelta, "shared", sharedCost, "total", sharedCost + 3 * perDelta,
      "with per-delta bound 1300:", sharedCost + 3 * 1300)
