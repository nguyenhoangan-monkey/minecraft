"""Sanity checks for card56_final_count.

1. Mixed-radix model of digitBits (head digit = (g // tail.prod).testBit i for
   i < clog2 r, tail recursively on g % tail.prod).  Analog of L1: if prod <= 2^M
   and D >= M+1, no g has >= M true bits.  (L1 is the case M = 58.)
2. L3 surjectivity witness: for both x = a and x = b, every (y, e1, e2) is hit.
3. L3 collision: on a lower seed (bits >= 5 zero) all 58 coordinates vanish.
"""
import itertools
from math import prod


def clog2(r):
    k = 0
    while (1 << k) < r:
        k += 1
    return k


def width(rs):
    return sum(clog2(r) for r in rs)


def digit_bits(rs, g):
    if not rs:
        return []
    r, tail = rs[0], rs[1:]
    tp = prod(tail) if tail else 1
    head = g // tp
    return [((head >> i) & 1) == 1 for i in range(clog2(r))] + digit_bits(tail, g % tp)


def check_capacity():
    lists = []
    for n in range(1, 4):
        for rs in itertools.product(range(1, 10), repeat=n):
            lists.append(list(rs))
    viol = 0
    fibres = 0
    for rs in lists:
        P = prod(rs)
        D = width(rs)
        for M in range(0, 12):
            if P <= 2 ** M and D >= M + 1:
                fibres += 1
                for g in range(P):
                    if sum(digit_bits(rs, g)) >= M:
                        viol += 1
    print(f"capacity analog: {fibres} (rs, M) pairs, violations = {viol}")


def check_surj():
    # 3 Sg bits (toy), a,b,e outside.
    bad = 0
    for x in ("a", "b"):
        for y in itertools.product([False, True], repeat=3):
            for e1 in (False, True):
                for e2 in (False, True):
                    e2p = e2 if x == "a" else (e2 ^ e1)
                    wS, wa, wb, we = list(y), False, e1, e2p
                    wx = wa if x == "a" else wb
                    img = (tuple(wS), wb ^ wa, we ^ wx)
                    if img != (y, e1, e2):
                        bad += 1
    print(f"surjectivity witness failures = {bad}")


def check_lower():
    bad = 0
    for r in range(32):
        for k in range(5, 64):
            if (r >> k) & 1:
                bad += 1
            if (((2 ** 64 - 1) ^ r) >> k) & 1 != 1:
                bad += 1
    print(f"seed-fact failures (lower zero / upper one at k>=5) = {bad}")


if __name__ == "__main__":
    check_capacity()
    check_surj()
    check_lower()
