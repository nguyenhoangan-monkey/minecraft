"""Brute-force checks for digitBits_allOnes_forcing and its sub-lemmas.

digitBits rs g : list of bools, head digit first (positions 0..c0-1 are bits of
g // prod(rs[1:]) LSB-first), then recursively digitBits rs[1:] (g % prod(rs[1:])).
"""
from itertools import product, combinations
from math import prod


def clog2(r):
    c = 0
    while (1 << c) < r:
        c += 1
    return c


def width(rs):
    return sum(clog2(r) for r in rs)


def digit_bits(rs, g):
    if not rs:
        return []
    rest = prod(rs[1:])
    d = g // rest
    c = clog2(rs[0])
    return [bool((d >> i) & 1) for i in range(c)] + digit_bits(rs[1:], g % rest)


def popcount_low(d, c):
    return sum((d >> i) & 1 for i in range(c))


# s1: 2^{popcount_low(d,c)} <= d % 2^c + 1
bad = 0
for c in range(0, 9):
    for d in range(0, 600):
        k = popcount_low(d, c)
        if not (2 ** k <= d % (2 ** c) + 1 and k <= c):
            bad += 1
print("s1 popcount violations:", bad)

# s2: k < clog2 r -> 2^k < r
bad = 0
for r in range(0, 300):
    for k in range(0, 12):
        if k < clog2(r) and not (2 ** k < r):
            bad += 1
print("s2 clog violations:", bad)

# s3: digit bound: d < r, k = popcount_low(d, clog r): 2^k <= r and (k < clog r -> 2^k < r)
bad = 0
for r in range(1, 300):
    c = clog2(r)
    for d in range(r):
        k = popcount_low(d, c)
        if not (2 ** k <= r and (k >= c or 2 ** k < r)):
            bad += 1
print("s3 digit violations:", bad)

# s4: support bound over lists
radices = range(1, 10)
cnt = 0
bad = 0
for L in range(0, 4):
    for rs in product(radices, repeat=L):
        rs = list(rs)
        P = prod(rs)
        W = width(rs)
        for g in range(P):
            bits = digit_bits(rs, g)
            assert len(bits) == W
            s = sum(bits)
            cnt += 1
            if not (2 ** s <= P and (s >= W or 2 ** s < P)):
                bad += 1
                print("s4 VIOLATION", rs, g, bits)
print("s4 instances:", cnt, "violations:", bad)

# Target without surjectivity or an explicit positivity hypothesis:
cnt = 0
bad = 0
nontriv = 0
for L in range(0, 4):
    for rs in product(range(1, 18), repeat=L):
        rs = list(rs)
        P = prod(rs)
        W = width(rs)
        if W > 7:
            continue
        allbits = [digit_bits(rs, g) for g in range(P)]
        for M in range(0, W + 1):
            if P > 2 ** (M + 1):
                continue
            if W <= M + 1:
                continue
            for J in combinations(range(W), M):
                Js = set(J)
                for bits in allbits:
                    if all(bits[j] for j in J):
                        cnt += 1
                        nontriv += 1
                        if any(bits[e] for e in range(W) if e not in Js):
                            bad += 1
                            print("TARGET VIOLATION", rs, M, J, bits)
print("target nontrivial (W>=M+2, all-ones g) instances:", nontriv, "violations:", bad)
