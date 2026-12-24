"""Bit-sliced gate-level simulation of the blueprint circuit.

Every wire is a Python int holding one bit per sample (NS samples at once).  Gates are the only
way to create new wires, and every gadget below spends exactly the gates its blueprint lemma
charges (or fewer).  Words are lists of wires, LSB first.  Free operations (shift, rotate,
extract, append, constant masks) only reorder existing wires or insert the constant wires.

Checks: (1) the circuit output equals twoOfFour on every sample; (2) per-stage gate counts are
within the budgets stated in the blueprint; (3) the total is <= 42000.
"""
import random
import runpy

ref = runpy.run_path("scratch/check_identities.py", run_name="lib")

NS = 64
FULL = (1 << NS) - 1


class Ctr:
    def __init__(self):
        self.n = 0


G = Ctr()


def XOR(a, b):
    G.n += 1
    return a ^ b


def AND(a, b):
    G.n += 1
    return a & b


ZERO = 0
ONE = FULL  # the two constant wires (2 gates, charged once below)


def const_word(k, w):
    return [ONE if (k >> i) & 1 else ZERO for i in range(w)]


# ---------------- gadgets (cost = blueprint bound) ----------------
def g_xor(A, B):  # G1: w gates
    assert len(A) == len(B)
    return [XOR(a, b) for a, b in zip(A, B)]


def g_xorc(A, k):  # G2: <= w gates
    return [XOR(a, ONE) if (k >> i) & 1 else a for i, a in enumerate(A)]


def g_adc(A, B, cin):  # G3: 5 gates per bit
    assert len(A) == len(B)
    c = cin
    out = []
    for a, b in zip(A, B):
        t = XOR(a, b)
        out.append(XOR(t, c))
        c = XOR(AND(a, b), AND(t, c))
    return out


def g_add(A, B):
    return g_adc(A, B, ZERO)


def g_sub(A, B):  # G6: 6 gates per bit
    return g_adc(A, g_xorc(B, (1 << len(B)) - 1), ONE)


def g_eq(A, B):  # G4: <= 3w gates
    if not A:
        return ONE
    e = [XOR(XOR(a, b), ONE) for a, b in zip(A, B)]
    acc = e[0]
    for x in e[1:]:
        acc = AND(acc, x)
    return acc


def shl(A, p):
    w = len(A)
    return [ZERO] * min(p, w) + A[: max(w - p, 0)]


def shr(A, p):
    w = len(A)
    return A[p:] + [ZERO] * min(p, w)


def rotl(A, r):
    return A[-r:] + A[:-r]


def ext(A, s, m):
    return (A + [ZERO] * (s + m))[s: s + m]


def setw(A, m):
    return (A + [ZERO] * m)[:m]


def andc(A, k):
    return [a if (k >> i) & 1 else ZERO for i, a in enumerate(A)]


def shift_sum(X, p0, ps):  # SA + G3: 5*(w-p) gates per added term
    w = len(X)
    acc = shl(X, p0)
    for p in ps:
        if p >= w:
            continue
        hi = g_add(acc[p:], X[: w - p])
        acc = acc[:p] + hi
    return acc


MUL = {
    (64, "k1"): (0, [11, 16, 18, 24, 29, 32, 43, 46], 3, [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62]),
    (64, "k2"): (9, [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63], 0, [2, 4, 20, 24, 32, 34, 38, 54]),
    (33, "k2"): (9, [12, 16, 22, 26, 28, 32], 0, [2, 4, 20, 24]),
    (36, "k1"): (0, [11, 16, 18, 24, 29, 32], 3, [6, 9, 13, 21, 26, 34]),
    (6, "k1"): (0, [], 3, []),
}


def g_mul(X, which):  # G5
    p0, ps, q0, qs = MUL[(len(X), which)]
    return g_sub(shift_sum(X, p0, ps), shift_sum(X, q0, qs))


kGolden = ref["kGolden"]
kSilver = ref["kSilver"]
M64 = ref["M64"]


def mixE_D_C(B):  # C = B ^ (B>>27); D = C*kMix2; H = D ^ (D>>31)
    C = g_xor(B, shr(B, 27))
    D = g_mul(C, "k2")
    return g_xor(D, shr(D, 31))


def stage_L(X0):
    a0 = g_xor(X0, shr(X0, 30))
    bLow = g_mul(andc(a0, (1 << 58) - 1), "k1")
    cBase = g_xor(bLow, shr(bLow, 27))
    mC = M64 ^ ((63 << 31) | (63 << 58))
    dMask = g_mul(andc(cBase, mC), "k2")
    out = {}
    for d in (1, 2, 3):
        aHi = g_xorc(ext(a0, 58, 6), d)
        u = g_mul(aHi, "k1")
        bTop = g_add(ext(bLow, 58, 6), u)
        cMid = g_xor(ext(bLow, 31, 6), bTop)
        z = cMid + [ZERO] * 21 + bTop  # 33 bits: cMid at 0..5, bTop at 27..32
        wz = g_mul(z, "k2")
        dTop = g_add(ext(dMask, 31, 33), wz)
        dd = dMask[:31] + dTop
        out[d] = g_xor(dd, shr(dd, 31))
    return out


def stage_H(X0):
    x1 = g_xorc(X0, 1 << 28)
    S = g_add(setw(andc(x1, (1 << 58) - 1), 59), setw(const_word(kGolden & ((1 << 58) - 1), 64), 59))
    S64 = setw(S, 64)
    ABase = g_xor(S64, shr(S64, 30))
    mA = M64 ^ ((63 << 28) | (63 << 58))
    BMask = g_mul(andc(ABase, mA), "k1")
    out = {}
    for d in (1, 2, 3):
        X28 = g_add(ext(S, 28, 2), const_word((d - 1) & 3, 2))
        xh = g_xorc(ext(X0, 58, 6), d)
        XHi = g_adc(xh, const_word(kGolden >> 58, 6), S[58])
        AMid = g_xor(X28 + ext(S, 30, 4), XHi)
        z = AMid + [ZERO] * 24 + XHi  # 36 bits
        wz = g_mul(z, "k1")
        BTop = g_add(ext(BMask, 28, 36), wz)
        B = BMask[:28] + BTop
        out[d] = mixE_D_C(B)
    return out


def stage_N(LO, HI, T):
    s1 = g_add(LO, HI)
    r1 = g_add(rotl(s1, 17), LO)
    h = g_xor(HI, LO)
    lo2 = g_xor(g_xor(rotl(LO, 49), h), shl(h, 21))
    s2 = g_add(lo2, rotl(h, 28))
    r2 = g_add(rotl(s2, 17), lo2)
    hiAdj = g_sub(ext(r1, 32, 28), [r2[63]] + [ZERO] * 27)
    m59 = ext(r2, 33, 31) + hiAdj
    return g_eq(m59, T)


def OR(a, b):
    return XOR(XOR(a, b), AND(a, b))


def stage_MX(cw, m1, m2, m3, t):
    x12 = XOR(m1, m2)
    t1b0 = AND(m3, x12)
    t1b1 = XOR(AND(m1, m2), t1b0)
    t0b0 = OR(m1, XOR(m3, AND(m2, m3)))
    y = OR(m2, m3)
    t0b1 = XOR(y, AND(m1, y))
    d0 = XOR(t0b0, AND(t, XOR(t0b0, t1b0)))
    d1 = XOR(t0b1, AND(t, XOR(t0b1, t1b1)))
    rep = cw[:23] + [ONE, ONE] + cw[23:]
    out = list(rep)
    out[23] = XOR(rep[23], d0)
    out[24] = XOR(rep[24], d1)
    out[53] = XOR(rep[53], d0)
    out[54] = XOR(rep[54], d1)
    return out


def to_word(vals, w):
    return [sum(((v >> i) & 1) << s for s, v in enumerate(vals)) for i in range(w)]


def from_word(W, s):
    return sum(((W[i] >> s) & 1) << i for i in range(len(W)))


def run(samples):
    os_ = [o for o, c, t in samples]
    cs = [c for o, c, t in samples]
    ts = [t for o, c, t in samples]
    O = to_word(os_, 64)
    Cw = to_word(cs, 57)
    Tsel = to_word([int(t) for t in ts], 1)[0]
    costs = {}
    G.n = 2  # the two constant gates
    costs["consts"] = 2
    n0 = G.n
    rep = Cw[:23] + [ONE, ONE] + Cw[23:]
    rawW = O[:5] + rep
    X0 = g_xorc(rawW, kSilver ^ 16)
    costs["X0"] = G.n - n0
    n0 = G.n
    L = stage_L(X0)
    costs["L"] = G.n - n0
    n0 = G.n
    H = stage_H(X0)
    costs["H"] = G.n - n0
    n0 = G.n
    TB = g_xor(rep, ext(O, 5, 59))
    T = {d: g_xorc(TB, ref["v0Target"](d)) for d in (1, 2, 3)}
    costs["T"] = G.n - n0
    ms = {}
    for d in (1, 2, 3):
        n0 = G.n
        ms[d] = stage_N(L[d], H[d], T[d])
        costs[f"N{d}"] = G.n - n0
    n0 = G.n
    out = stage_MX(Cw, ms[1], ms[2], ms[3], Tsel)
    costs["MX"] = G.n - n0
    costs["TOTAL"] = G.n
    bad = 0
    for s, (o, c, t) in enumerate(samples):
        if from_word(out, s) != ref["twoOfFour"](o, c, t):
            bad += 1
    return costs, bad


random.seed(2024)
samples = []
for _ in range(NS):
    if random.random() < 0.5:
        w = random.getrandbits(64)
        o = ref["decorationSeed"](w, 1, 0)
        tgt = (w >> 5) & ((1 << 59) - 1)
        sel = ((tgt >> 23) & 3) ^ 3
        r = tgt ^ ref["v0Target"](sel)
        c = (r & ((1 << 23) - 1)) | ((r >> 25) << 23)
    else:
        o = random.getrandbits(64)
        c = random.getrandbits(57)
    samples.append((o, c, random.random() < 0.5))
costs, bad = run(samples)
print("output mismatches vs twoOfFour:", bad, "of", NS)
budget = {"L": 12600, "H": 21900, "N1": 2150, "N2": 2150, "N3": 2150, "MX": 80}
for k, v in costs.items():
    b = budget.get(k)
    print(f"{k:6s} {v:6d}" + (f"   budget {b}  slack {b - v}" if b else ""))
print("42000 - TOTAL =", 42000 - costs["TOTAL"])
