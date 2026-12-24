"""Numerical checks for the synth_hi3 blueprint (revision 1).

Every word is a Python int; widths are explicit.  Mirrors the Lean expressions
of the blueprint literally (append = hi << width(lo) | lo, extractLsb' s w = (v >> s) mod 2^w).
"""
import random

M64 = (1 << 64) - 1
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb


def mask(w):
    return (1 << w) - 1


def ext(v, s, w):  # extractLsb' s w
    return (v >> s) & mask(w)


def app(hi, lo, wlo):  # hi ++ lo, lo of width wlo
    return (hi << wlo) | lo


def bit(v, i):
    return (v >> i) & 1


def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & M64
    x = ((x ^ (x >> 27)) * kMix2) & M64
    return x ^ (x >> 31)


def mixTail(b):
    c = ((b ^ (b >> 27)) * kMix2) & M64
    return c ^ (c >> 31)


def v0World(d):
    return ((d << 28) | (d << 58)) & M64


def shiftSum(X, w, p0, ps):
    acc = (X << p0) & mask(w)
    for p in ps:
        acc = (acc + ((X << p) & mask(w))) & mask(w)
    return acc


def shiftSumCost(w, ps):
    return sum(5 * max(w - p, 0) for p in ps)


def fast(x0, d):
    """The blueprint's shared design, pointwise.  Returns (S, BM, B, H)."""
    x1lo = app(ext(x0, 30, 28), app(1, ext(x0, 0, 28), 28), 30)        # BitVec 58
    S = (x1lo + (kGolden & mask(58))) & mask(59)                          # BitVec 59
    Plo = ext(S, 0, 28) ^ ext(S, 30, 28)                                  # BitVec 28
    P = app(0, app(ext(S, 34, 24), app(0, Plo, 28), 34), 58)              # u64
    BM = (P * kMix1) & M64
    X28 = (ext(S, 28, 2) + ((d - 1) & 3)) & 3
    xh = ext(x0, 58, 6) ^ d
    XHi = (xh + ext(kGolden, 58, 6) + bit(S, 58)) & 63
    AMid = app(ext(S, 30, 4), X28, 2) ^ XHi
    z = app(XHi, app(0, AMid, 6), 30)                                     # BitVec 36
    wz = (z * (kMix1 & mask(36))) & mask(36)
    BTop = (ext(BM, 28, 36) + wz) & mask(36)
    B = app(BTop, ext(BM, 0, 28), 28)
    return S, BM, B, mixTail(B), X28, XHi, AMid, z, P


def pinned(x0):
    return ext(x0, 28, 2) == 0


def main():
    rng = random.Random(20261224)
    # 0. mix64 = mixTail(first product), definitional shape
    for _ in range(2000):
        y = rng.getrandbits(64)
        assert mix64(y) == mixTail(((y ^ (y >> 30)) * kMix1) & M64)
    print("mix64 = mixTail o firstProduct: OK 2000")

    # 1. hi_firstProduct_eq and the full H identity, pinned x0, delta in 1..3
    ok = 0
    for _ in range(60000):
        x0 = rng.getrandbits(64) & ~(3 << 28)
        d = rng.choice([1, 2, 3])
        S, BM, B, H, X28, XHi, AMid, z, P = fast(x0, d)
        y = x0 ^ v0World(d)
        X = (y + kGolden) & M64
        A = X ^ (X >> 30)
        assert ((A * kMix1) & M64) == B, (hex(x0), d)
        assert H == mix64(X)
        ok += 1
    print("hi_firstProduct_eq + mix64 match, pinned, d in 1..3:", ok, "OK")

    # 1b. edge x0 values
    edges = [0, M64 & ~(3 << 28), (1 << 28) - 1, ((1 << 58) - 1) & ~(3 << 28),
             M64 ^ (3 << 28) ^ (1 << 63), 1 << 30, (mask(28) << 30)]
    for x0 in edges:
        for d in (1, 2, 3):
            S, BM, B, H, *_ = fast(x0, d)
            X = ((x0 ^ v0World(d)) + kGolden) & M64
            assert H == mix64(X)
            assert ((X ^ (X >> 30)) * kMix1) & M64 == B
    print("edge x0 values: OK", len(edges) * 3)

    # 2. carry identity H1 (F1+F3) and xorshift split (F4) separately
    for _ in range(50000):
        x0 = rng.getrandbits(64) & ~(3 << 28)
        d = rng.choice([1, 2, 3])
        S, BM, B, H, X28, XHi, AMid, z, P = fast(x0, d)
        X = ((x0 ^ v0World(d)) + kGolden) & M64
        Xfast = app(XHi, app(ext(S, 30, 28), app(X28, ext(S, 0, 28), 28), 30), 58)
        assert X == Xfast
        # F1 field decomposition of y
        y = x0 ^ v0World(d)
        yf = app(ext(x0, 58, 6) ^ d, app(ext(x0, 30, 28), app(d, ext(x0, 0, 28), 28), 30), 58)
        assert y == yf
    print("H1 (F1, F3): OK 50000")

    # F4 in free variables
    for _ in range(50000):
        S = rng.getrandbits(59)
        X28 = rng.getrandbits(2)
        XHi = rng.getrandbits(6)
        X = app(XHi, app(ext(S, 30, 28), app(X28, ext(S, 0, 28), 28), 30), 58)
        Plo = ext(S, 0, 28) ^ ext(S, 30, 28)
        P = app(0, app(ext(S, 34, 24), app(0, Plo, 28), 34), 58)
        AMid = app(ext(S, 30, 4), X28, 2) ^ XHi
        z = app(XHi, app(0, AMid, 6), 30)
        Q = (z << 28) & M64
        assert P & Q == 0
        assert (X ^ (X >> 30)) == (P | Q) == ((P + Q) & M64)
    print("F4 xorshift split, free S/X28/XHi: OK 50000")

    # F5/F6 (s10 and s9 instances) in free variables
    for _ in range(20000):
        z = rng.getrandbits(36)
        BM = rng.getrandbits(64)
        lhs = (((z << 28) & M64) * kMix1) & M64
        wz = (z * (kMix1 & mask(36))) & mask(36)
        assert lhs == (wz << 28) & M64
        B = (BM + ((wz << 28) & M64)) & M64
        assert B == app((ext(BM, 28, 36) + wz) & mask(36), ext(BM, 0, 28), 28)
    print("F5 (s10, m=36,s=28), F6 (s9): OK 20000")

    # 3. hK constants for synth_mulConst instances
    inst = [
        ("kMix1/64", kMix1, 64, 0, [11, 16, 18, 24, 29, 32, 43, 46], 3,
         [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62]),
        ("kMix2/64", kMix2, 64, 9, [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63], 0,
         [2, 4, 20, 24, 32, 34, 38, 54]),
        ("kMix1/36", kMix1 & mask(36), 36, 0, [11, 16, 18, 24, 29, 32], 3,
         [6, 9, 13, 21, 26, 34]),
    ]
    costs = {}
    for name, K, w, p0, ps, q0, qs in inst:
        val = (shiftSum(1, w, p0, ps) - shiftSum(1, w, q0, qs)) & mask(w)
        assert val == K, name
        c = shiftSumCost(w, ps) + shiftSumCost(w, qs) + 6 * w
        costs[name] = c
        for _ in range(2000):
            X = rng.getrandbits(w)
            assert (shiftSum(X, w, p0, ps) - shiftSum(X, w, q0, qs)) & mask(w) == (X * K) & mask(w)
        print(f"hK {name}: K={hex(K)} OK, cost {c}")

    # 4. budget
    shared = 5 * 59 + 28 + costs["kMix1/64"]
    tail = 64 + costs["kMix2/64"] + 64
    per = 5 * 2 + 6 + 5 * 6 + 6 + costs["kMix1/36"] + 5 * 36 + tail
    total = shared + 3 * per
    print("mixTail cost", tail, "per-delta", per, "shared", shared, "total", total, "<= 21900:", total <= 21900)

    # 5. falsification: delta = 0 and unpinned x0
    fails0 = 0
    for _ in range(4000):
        x0 = rng.getrandbits(64) & ~(3 << 28)
        S, BM, B, H, *_ = fast(x0, 0)
        if H != mix64(((x0 ^ v0World(0)) + kGolden) & M64):
            fails0 += 1
    print("delta=0 pinned failures:", fails0, "/4000")
    for top in (1, 2, 3):
        for d in (1, 2, 3):
            f = 0
            for _ in range(2000):
                x0 = (rng.getrandbits(64) & ~(3 << 28)) | (top << 28)
                S, BM, B, H, *_ = fast(x0, d)
                if H != mix64(((x0 ^ v0World(d)) + kGolden) & M64):
                    f += 1
            print(f"unpinned x0[28..29]={top}, d={d}: failures {f}/2000")


if __name__ == "__main__":
    main()
