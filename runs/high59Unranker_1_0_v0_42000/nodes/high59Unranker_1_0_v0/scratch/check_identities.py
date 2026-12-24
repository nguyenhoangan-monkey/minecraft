"""Numerical check of every algebraic identity the blueprint relies on.

Mirrors Minecraft/Reference.lean and Minecraft/Decoration/TwoOfFour.lean bit for bit.
"""
import random

M64 = (1 << 64) - 1
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb


def mask(w):
    return (1 << w) - 1


def ext(x, s, w):  # extractLsb' s w
    return (x >> s) & mask(w)


def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & M64


def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & M64
    x = ((x ^ (x >> 27)) * kMix2) & M64
    return x ^ (x >> 31)


def xSetSeed(s):
    s ^= kSilver
    return mix64(s), mix64((s + kGolden) & M64)


def next64(st):
    lo, hi = st
    result = (rotl((lo + hi) & M64, 17) + lo) & M64
    h = hi ^ lo
    lo2 = rotl(lo, 49) ^ h ^ ((h << 21) & M64)
    hi2 = rotl(h, 28)
    return result, (lo2, hi2)


def signExtend32(v):
    return v | (0xFFFFFFFF00000000 if v >> 31 else 0)


def nextLongJ(st):
    r1, st = next64(st)
    r2, st = next64(st)
    hi32 = (r1 >> 32) & mask(32)
    lo32 = (r2 >> 32) & mask(32)
    return ((signExtend32(hi32) << 32) + signExtend32(lo32)) & M64, st


def decorationSeed(w, cx, cz):
    st = xSetSeed(w)
    a, st = nextLongJ(st)
    a |= 1
    b, st = nextLongJ(st)
    b |= 1
    return ((16 * cx * a + 16 * cz * b) & M64) ^ w


# ---- TwoOfFour definitions ----
def v0Target(d):
    return (d << 23) | (d << 53)


def cosetRep(c):
    return (c & mask(23)) | (3 << 23) | ((c >> 23) << 25)


def candidate(c, d):
    return cosetRep(c) ^ v0Target(d)


def worldOf(o, x):
    return ((x << 5) & M64) | ((o ^ 16) & 31)


def v0World(d):
    return (d << 28) | (d << 58)


def consistent(o, x):
    return decorationSeed(worldOf(o, x), 1, 0) == o


def pick(p, t):
    lst = [d for d in [1, 2, 3] if p(d)] + [0]
    i = 1 if t else 0
    return lst[i] if i < len(lst) else 0


def twoOfFour(o, c, t):
    return candidate(c, pick(lambda d: consistent(o, candidate(c, d)), t))


# ---- blueprint definitions ----
def xoroOut(lo, hi):
    return (rotl((lo + hi) & M64, 17) + lo) & M64


def multHi59(lo, hi):
    r1 = xoroOut(lo, hi)
    h = hi ^ lo
    r2 = xoroOut(rotl(lo, 49) ^ h ^ ((h << 21) & M64), rotl(h, 28))
    hiAdj = (ext(r1, 32, 28) - ((r2 >> 63) & 1)) & mask(28)
    return (hiAdj << 31) | ext(r2, 33, 31)


def x0Of(o, c):
    return worldOf(o, cosetRep(c)) ^ kSilver


def rawWorld(o, c):
    return ((cosetRep(c) << 5) & M64) | (o & 31)


def pick3(m1, m2, m3, t):
    return pick(lambda d: m1 if d == 1 else (m2 if d == 2 else m3), t)


# L sharing (the L child's internal design)
m58 = mask(58)
m31 = mask(31)
m28 = mask(28)
mC = M64 ^ ((63 << 31) | (63 << 58))
mA = M64 ^ ((63 << 28) | (63 << 58))


def loFast(x0, d):
    a0 = x0 ^ (x0 >> 30)
    bLow = ((a0 & m58) * kMix1) & M64
    aHi = ext(a0, 58, 6) ^ d
    u = (aHi * (kMix1 & 63)) & 63
    bTop = (ext(bLow, 58, 6) + u) & 63
    cBase = bLow ^ (bLow >> 27)
    dMask = ((cBase & mC) * kMix2) & M64
    cMid = ext(bLow, 31, 6) ^ bTop
    z = (bTop << 27) | cMid
    wz = (z * (kMix2 & mask(33))) & mask(33)
    dTop = (ext(dMask, 31, 33) + wz) & mask(33)
    dd = (dTop << 31) | (dMask & m31)
    return dd ^ (dd >> 31)


def hiFast(x0, d):
    # S : 59-bit sum of the low 58 bits of x(1) and of kGolden
    S = ((((x0 ^ (1 << 28)) & m58) + (kGolden & m58)) & mask(59))
    X28 = (ext(S, 28, 2) + (d - 1)) & 3
    XHi = (((ext(x0, 58, 6) ^ d) + ext(kGolden, 58, 6) + ((S >> 58) & 1)) & 63)
    S64 = S  # zero-extended
    ABase = S64 ^ (S64 >> 30)
    AMask = ABase & mA
    BMask = (AMask * kMix1) & M64
    AMid = ((ext(S, 30, 4) << 2) | X28) ^ XHi
    z = (XHi << 30) | AMid
    wz = (z * (kMix1 & mask(36))) & mask(36)
    BTop = (ext(BMask, 28, 36) + wz) & mask(36)
    B = (BTop << 28) | (BMask & m28)
    C = B ^ (B >> 27)
    D = (C * kMix2) & M64
    return D ^ (D >> 31)


def Xfast(x0, d):
    S = ((((x0 ^ (1 << 28)) & m58) + (kGolden & m58)) & mask(59))
    X28 = (ext(S, 28, 2) + (d - 1)) & 3
    XHi = (((ext(x0, 58, 6) ^ d) + ext(kGolden, 58, 6) + ((S >> 58) & 1)) & 63)
    return (XHi << 58) | (ext(S, 30, 28) << 30) | (X28 << 28) | ext(S, 0, 28)


def fastTwoOfFour(o, c, t):
    x0 = x0Of(o, c)
    ms = []
    for d in [1, 2, 3]:
        x = x0 ^ v0World(d)
        T = candidate(c, d) ^ ext(o, 5, 59)
        ms.append(multHi59(mix64(x), mix64((x + kGolden) & M64)) == T)
    return candidate(c, pick3(ms[0], ms[1], ms[2], t))


random.seed(12345)
N = 20000
bad = 0
for _ in range(N):
    x0 = random.getrandbits(64)
    for d in range(4):
        if loFast(x0, d) != mix64(x0 ^ v0World(d)):
            bad += 1
print("L sharing (all x0, all delta):", "OK" if bad == 0 else f"FAIL {bad}")

bad = 0
badX = 0
for _ in range(N):
    x0 = random.getrandbits(64) & ~(3 << 28)
    for d in [1, 2, 3]:
        X = ((x0 ^ v0World(d)) + kGolden) & M64
        if Xfast(x0, d) != X:
            badX += 1
        if hiFast(x0, d) != mix64(X):
            bad += 1
print("X(delta) carry identity (pinned x0, delta in 1..3):", "OK" if badX == 0 else f"FAIL {badX}")
print("H sharing (pinned x0, delta in 1..3):", "OK" if bad == 0 else f"FAIL {bad}")

# H sharing must FAIL for delta = 0 or unpinned x0 (documents the hypotheses are needed)
fails0 = sum(hiFast(x0, 0) != mix64(((x0 ^ v0World(0)) + kGolden) & M64)
             for x0 in (random.getrandbits(64) & ~(3 << 28) for _ in range(2000)))
failsUnpinned = sum(hiFast(x0, 1) != mix64(((x0 ^ v0World(1)) + kGolden) & M64)
                    for x0 in (random.getrandbits(64) | (1 << 28) for _ in range(2000)))
print("H sharing at delta=0 fails in", fails0, "/2000; with x0[28]=1 fails in", failsUnpinned, "/2000")

# x0 pinned bits and the rawWorld rewriting
bad = 0
for _ in range(N):
    o = random.getrandbits(64)
    c = random.getrandbits(57)
    x0 = x0Of(o, c)
    if ext(x0, 28, 2) != 0:
        bad += 1
    if x0 != rawWorld(o, c) ^ (kSilver ^ 16):
        bad += 1
    for d in range(4):
        if worldOf(o, candidate(c, d)) ^ kSilver != x0 ^ v0World(d):
            bad += 1
print("x0 pinned / rawWorld / worldOf_candidate:", "OK" if bad == 0 else f"FAIL {bad}")

# consistency identity: positive instances from real worlds, negative from random targets
bad = 0
pos = 0
for _ in range(4000):
    w = random.getrandbits(64)
    o = decorationSeed(w, 1, 0)
    x = ext(w, 5, 59)
    s = worldOf(o, x) ^ kSilver
    lhs = consistent(o, x)
    rhs = multHi59(mix64(s), mix64((s + kGolden) & M64)) == (x ^ ext(o, 5, 59))
    pos += lhs
    bad += lhs != rhs
    x2 = random.getrandbits(59)
    s2 = worldOf(o, x2) ^ kSilver
    lhs2 = consistent(o, x2)
    rhs2 = multHi59(mix64(s2), mix64((s2 + kGolden) & M64)) == (x2 ^ ext(o, 5, 59))
    bad += lhs2 != rhs2
print("consistency identity:", "OK" if bad == 0 else f"FAIL {bad}", "positives", pos)

# pick3 agrees with pick on all 16 inputs; explicit bit formulas for the mux
bad = 0
for m1 in [0, 1]:
    for m2 in [0, 1]:
        for m3 in [0, 1]:
            for t in [0, 1]:
                p = lambda d: [None, m1, m2, m3][d] if d else random.choice([0, 1])
                v = pick(p, t)
                if v != pick3(m1, m2, m3, t):
                    bad += 1
                f0 = (m1 | ((1 - m2) & m3)) if not t else (m3 & (m1 ^ m2))
                f1 = ((1 - m1) & (m2 | m3)) if not t else ((m1 & m2) | (m3 & (m1 ^ m2)))
                if v != (f0 | (f1 << 1)):
                    bad += 1
print("pick3 / mux bit formulas:", "OK" if bad == 0 else f"FAIL {bad}")

# end to end on worlds: the true target is reached by some guess (NoV0Triple assumed)
bad = 0
for _ in range(300):
    w = random.getrandbits(64)
    o = decorationSeed(w, 1, 0)
    for c in [random.getrandbits(57)]:
        for t in [False, True]:
            if fastTwoOfFour(o, c, t) != twoOfFour(o, c, t):
                bad += 1
    # the world's own coset
    tgt = ext(w, 5, 59)
    sel = (ext(tgt, 23, 2) ^ 3)
    r = tgt ^ v0Target(sel)
    cidx = (r & mask(23)) | ((r >> 25) << 23)
    assert candidate(cidx, sel) == tgt
    for t in [False, True]:
        if fastTwoOfFour(o, cidx, t) != twoOfFour(o, cidx, t):
            bad += 1
    if tgt not in (twoOfFour(o, cidx, False), twoOfFour(o, cidx, True)):
        print("  coverage miss (would contradict NoV0Triple) for world", hex(w))
print("fastTwoOfFour == twoOfFour:", "OK" if bad == 0 else f"FAIL {bad}")
