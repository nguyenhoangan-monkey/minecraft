"""Random and exhaustive checks of the generic BitVec lemmas SA, HW, the gadget identities, and the
shift-chain decompositions of the five constants used by the multiplier gadget."""
import random

random.seed(99)


def mask(w):
    return (1 << w) - 1


def getbit(x, i):
    return (x >> i) & 1


def setWidth(x, w):
    return x & mask(w)


def shl(x, s, w):
    return (x << s) & mask(w)


def ext(x, s, m):
    return (x >> s) & mask(m)


# SA: (M + (Y.setWidth w <<< s)).getLsbD i = if i < s then M[i] else (M.extractLsb' s m + Y)[i - s]
bad = 0
for _ in range(20000):
    m = random.randint(0, 12)
    s = random.randint(0, 12)
    w = s + m
    M = random.getrandbits(w) if w else 0
    Y = random.getrandbits(m) if m else 0
    lhs = (M + shl(setWidth(Y, w), s, w)) & mask(w)
    for i in range(w):
        rhs = getbit(M, i) if i < s else getbit((ext(M, s, m) + Y) & mask(m), i - s)
        bad += getbit(lhs, i) != rhs
print("SA shifted-add split:", "OK" if bad == 0 else f"FAIL {bad}")

# HW: (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s, with s + m = w
bad = 0
for _ in range(20000):
    m = random.randint(0, 12)
    s = random.randint(0, 12)
    w = s + m
    h = random.getrandbits(m) if m else 0
    K = random.getrandbits(w) if w else 0
    lhs = (shl(setWidth(h, w), s, w) * K) & mask(w)
    rhs = shl(setWidth((h * setWidth(K, m)) & mask(m), w), s, w)
    bad += lhs != rhs
print("HW high-window multiply:", "OK" if bad == 0 else f"FAIL {bad}")

# HW fails without s + m = w (s + m < w): documents the hypothesis is needed
bad = 0
for _ in range(2000):
    m, s, w = 3, 2, 8
    h = random.getrandbits(m)
    K = random.getrandbits(w)
    bad += ((shl(h, s, w) * K) & mask(w)) != shl((h * setWidth(K, m)) & mask(m), s, w)
print("HW with s+m<w fails on", bad, "/2000 samples (hypothesis needed)")

# G3 adder: per-bit full adder formulas, carry = (a&b) ^ (c&(a^b)) equals atLeastTwo
for a in (0, 1):
    for b in (0, 1):
        for c in (0, 1):
            assert ((a & b) ^ (c & (a ^ b))) == int(a + b + c >= 2)
print("majority-as-xor identity: OK")

# G6: A - B = A + ~B + 1 (mod 2^w), including w = 0
bad = 0
for _ in range(5000):
    w = random.randint(0, 16)
    A = random.getrandbits(w) if w else 0
    B = random.getrandbits(w) if w else 0
    bad += ((A - B) & mask(w)) != ((A + (B ^ mask(w)) + (1 & mask(w) if w else 0)) & mask(w))
print("sub = add not + 1:", "OK" if bad == 0 else f"FAIL {bad}")

# shiftSum: X * (shiftSum 1 p0 ps) = shiftSum X p0 ps, and the five (P, Q) decompositions
def shiftSum(X, p0, ps, w):
    acc = shl(X, p0, w)
    for p in ps:
        acc = (acc + shl(X, p, w)) & mask(w)
    return acc


kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb
inst = [
    ("kMix1", 64, kMix1, 0, [11, 16, 18, 24, 29, 32, 43, 46], 3, [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62]),
    ("kMix2", 64, kMix2, 9, [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63], 0, [2, 4, 20, 24, 32, 34, 38, 54]),
    ("kMix2.setWidth 33", 33, kMix2 & mask(33), 9, [12, 16, 22, 26, 28, 32], 0, [2, 4, 20, 24]),
    ("kMix1.setWidth 36", 36, kMix1 & mask(36), 0, [11, 16, 18, 24, 29, 32], 3, [6, 9, 13, 21, 26, 34]),
    ("kMix1.setWidth 6", 6, kMix1 & mask(6), 0, [], 3, []),
]
for name, w, K, p0, ps, q0, qs in inst:
    ok = (shiftSum(1, p0, ps, w) - shiftSum(1, q0, qs, w)) & mask(w) == K
    cost = sum(5 * max(w - p, 0) for p in ps) + sum(5 * max(w - q, 0) for q in qs) + 6 * w
    bad = 0
    for _ in range(2000):
        X = random.getrandbits(w)
        bad += (shiftSum(X, p0, ps, w) - shiftSum(X, q0, qs, w)) & mask(w) != (X * K) & mask(w)
    print(f"{name:18s} w={w:2d} K={K:#x} hK={'OK' if ok else 'FAIL'} chain-eval={'OK' if bad == 0 else 'FAIL'} cost={cost}")
