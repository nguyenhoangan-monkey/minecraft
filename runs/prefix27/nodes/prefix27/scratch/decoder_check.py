# Check the decoder identity exactly in the form used by step s10 of the blueprint:
#   d &&& 0x3FE                 = decode decLoMasks (observe (J d, J D))
#   (D ^^^ (d &&& 1)) &&& 0x3FF = decode decHiMasks (observe (J d, J D))
# where decode ms y = XOR over (p, wl, wh) in ms of (twoPow 64 p if parity(wl & y.1) ^ parity(wh & y.2)).
import random
MASK = (1 << 64) - 1
LO_MASK, HI_MASK = 0x07FD000003FE0001, 0xFEBFE03FFC7FD01F
def rotl(x, r): return ((x << r) | (x >> (64 - r))) & MASK
def J(z): return z ^ (z >> 31)
def stateUpdate(lo, hi):
    h = hi ^ lo
    return (rotl(lo, 49) ^ h ^ ((h << 21) & MASK), rotl(h, 28))
def observe(lo, hi):
    a, b = stateUpdate(lo, hi)
    return a & LO_MASK, b & HI_MASK
def par(x): return bin(x).count("1") & 1
decLoMasks = [
    (1, 0x0005000000020000, 0x0280200000005000),
    (2, 0x0008000000040000, 0x0400400000008000),
    (3, 0x0010000000080000, 0x0800800000010000),
    (4, 0x0020000000100000, 0x1001000000020000),
    (5, 0x0040000000200000, 0x2002000010040000),
    (6, 0x0080000000400000, 0x4004000020080000),
    (7, 0x0100000000800000, 0x8008000040100000),
    (8, 0x0200000001000000, 0x0010000080200001),
    (9, 0x0400000002000000, 0x0020000100400002),
]
decHiMasks = [
    (0, 0x0000000000000000, 0x0800000014000000),
    (1, 0x0005000000020000, 0x1280200028005000),
    (2, 0x0008000000040000, 0x2400400040008000),
    (3, 0x0010000000080000, 0x4800800080010000),
    (4, 0x0020000000100000, 0x9001000100020000),
    (5, 0x0040000000200000, 0x2002000210040001),
    (6, 0x0080000000400000, 0x4004000420080002),
    (7, 0x0100000000800000, 0x8008000840100004),
    (8, 0x0200000001000000, 0x0010001080200009),
    (9, 0x0400000002000000, 0x0020002100400012),
]
def decode(ms, y):
    acc = 0
    for (p, wl, wh) in ms:
        if par(wl & y[0]) ^ par(wh & y[1]): acc ^= 1 << p
    return acc
def ok(d, D):
    y = observe(J(d), J(D))
    return (d & 0x3FE) == decode(decLoMasks, y) and ((D ^ (d & 1)) & 0x3FF) == decode(decHiMasks, y)
units = [(1 << k, 0) for k in range(64)] + [(0, 1 << k) for k in range(64)]
print("unit vectors OK:", all(ok(d, D) for d, D in units))
random.seed(11)
print("random (d, D) OK:", all(ok(random.getrandbits(64), random.getrandbits(64)) for _ in range(100000)))
# Fiber check: the observation of (d, D) and of (d ^ k, D ^ k') for random kernel elements.
# Build kernel vectors from the linear map and confirm low-bit projections are 0 or (1, 1).
cols = [observe(J(d), J(D)) for d, D in units]
# additivity spot check
for _ in range(2000):
    d1, D1, d2, D2 = (random.getrandbits(64) for _ in range(4))
    o1, o2, o3 = observe(J(d1), J(D1)), observe(J(d2), J(D2)), observe(J(d1 ^ d2), J(D1 ^ D2))
    assert o3 == (o1[0] ^ o2[0], o1[1] ^ o2[1])
print("observe o (J x J) is additive on 2000 random pairs")
# masks inside observed bits
assert all((wl & ~LO_MASK) == 0 and (wh & ~HI_MASK) == 0 for _, wl, wh in decLoMasks + decHiMasks)
print("all masks lie inside loMask/hiMask")
# consequence: for any y, the set {(d mod 2^10, D mod 2^10)} has <= 2 elements: sample fibers
# by adding random kernel vectors (solve Q z = 0 via the certificate's consequence).
