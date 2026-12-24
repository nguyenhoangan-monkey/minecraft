"""Checks of the individual bv_decide-style step identities L1, L4, H1, H2 (multiplication-free)
with all free variables independent and random, plus the CI bit identity (d) and (e)."""
import random

random.seed(4242)
M64 = (1 << 64) - 1
kGolden = 0x9e3779b97f4a7c15


def mask(w):
    return (1 << w) - 1


def ext(x, s, w):
    return (x >> s) & mask(w)


def v0World(d):
    return (d << 28) | (d << 58)


m58 = mask(58)
mC = M64 ^ ((63 << 31) | (63 << 58))
mA = M64 ^ ((63 << 28) | (63 << 58))

bad = {"L1": 0, "L4": 0, "H1": 0, "H2": 0, "CId": 0, "CIe": 0}
for _ in range(50000):
    # L1: (x0^v)^((x0^v)>>30) = (a0 & m58) + (aHi << 58), aHi = a0[58..63] ^ d
    x0 = random.getrandbits(64)
    d = random.randrange(4)
    y = x0 ^ v0World(d)
    a0 = x0 ^ (x0 >> 30)
    aHi = ext(a0, 58, 6) ^ d
    bad["L1"] += (y ^ (y >> 30)) != (((a0 & m58) + (aHi << 58)) & M64)
    # L4: b = bTop ++ bLow[0..57]; b ^ (b>>27) = (cBase & mC) + (z << 31)
    bTop = random.getrandbits(6)
    bLow = random.getrandbits(64)
    b = (bTop << 58) | (bLow & m58)
    cBase = bLow ^ (bLow >> 27)
    cMid = ext(bLow, 31, 6) ^ bTop
    z = (bTop << 27) | cMid
    bad["L4"] += (b ^ (b >> 27)) != (((cBase & mC) + (z << 31)) & M64)
    # H1: carry identity, x0[28..29] = 0, d in {1,2,3}
    x0p = x0 & ~(3 << 28)
    dd = random.randrange(1, 4)
    S = (((x0p ^ (1 << 28)) & m58) + (kGolden & m58)) & mask(59)
    X28 = (ext(S, 28, 2) + dd - 1) & 3
    XHi = ((ext(x0p, 58, 6) ^ dd) + ext(kGolden, 58, 6) + ((S >> 58) & 1)) & 63
    X = (XHi << 58) | (ext(S, 30, 28) << 30) | (X28 << 28) | ext(S, 0, 28)
    bad["H1"] += X != (((x0p ^ v0World(dd)) + kGolden) & M64)
    # H2: pure bit identity in independent S (59 bits), X28 (2), XHi (6)
    S = random.getrandbits(59)
    X28 = random.getrandbits(2)
    XHi = random.getrandbits(6)
    X = (XHi << 58) | (ext(S, 30, 28) << 30) | (X28 << 28) | ext(S, 0, 28)
    S64 = S
    ABase = S64 ^ (S64 >> 30)
    AMid = ((ext(S, 30, 4) << 2) | X28) ^ XHi
    zz = (XHi << 30) | AMid
    bad["H2"] += (X ^ (X >> 30)) != (((ABase & mA) + (zz << 28)) & M64)
    # CI (d): nextLongJ bit identity for arbitrary r1 r2
    r1 = random.getrandbits(64)
    r2 = random.getrandbits(64)
    hi32 = r1 >> 32
    lo32 = r2 >> 32
    se = lambda v: v | (0xFFFFFFFF00000000 if v >> 31 else 0)
    a = (((se(hi32) << 32) + se(lo32)) & M64) | 1
    rhs = ((((ext(r1, 32, 28) - (r2 >> 63)) & mask(28)) << 31) | ext(r2, 33, 31))
    bad["CId"] += ext(a, 1, 59) != rhs
    # CI (e): ((A|1) << 4) ^ worldOf o x == o  <->  (A|1)[1..59] == x ^ o[5..63]
    A = random.getrandbits(64) | 1
    o = random.getrandbits(64)
    if random.random() < 0.5:
        x = ext(A, 1, 59) ^ ext(o, 5, 59)  # make it consistent half the time
    else:
        x = random.getrandbits(59)
    w = ((x << 5) & M64) | ((o ^ 16) & 31)
    lhs = ((((A << 4) & M64) ^ w) == o)
    bad["CIe"] += lhs != (ext(A, 1, 59) == (x ^ ext(o, 5, 59)))
for k, v in bad.items():
    print(k, "OK" if v == 0 else f"FAIL {v}")
