"""Exhaustive small-case checks for mixed_radix_bounds and its proposed children.

Semantics mirror Minecraft/Computability/Unranker.lean exactly:
  digitWidth []        = 0
  digitWidth (r :: rs) = clog2 r + digitWidth rs
  digitBits (r :: rs) g = append (i |-> testBit (g / prod rs) i  for i < clog2 r)
                                 (digitBits rs (g % prod rs))
"""
import itertools
from math import prod


def clog2(n):
    # Mathlib Nat.clog 2 n : least k with n <= 2^k  (clog 2 0 = clog 2 1 = 0)
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def digit_width(rs):
    return sum(clog2(r) for r in rs)


def digit_bits(rs, g):
    if not rs:
        return []
    r, tail = rs[0], rs[1:]
    P = prod(tail)
    head = [((g // P) >> i) & 1 == 1 for i in range(clog2(r))]
    return head + digit_bits(tail, g % P)


def true_bits_card(rs, g):
    return sum(digit_bits(rs, g))


def check_part1(rs):
    """rs.prod = 2^M -> digitWidth rs = M."""
    P = prod(rs)
    for M in range(0, 40):
        if P == 2 ** M:
            assert digit_width(rs) == M, (rs, M)
            return True
    return False


def check_part2(rs):
    P = prod(rs)
    D = digit_width(rs)
    for g in range(P):
        bits = digit_bits(rs, g)
        assert len(bits) == D
        k = sum(bits)
        assert 2 ** k <= P, ("le", rs, g, k)
        if k < D:
            assert 2 ** k < P, ("lt", rs, g, k, D)
    return P


def check_s2(cmax=10, dmax=1 << 12):
    """two_pow_card_testBit_le: 2^#{i<c | testBit d i} <= d % 2^c + 1."""
    n = 0
    for c in range(cmax + 1):
        for d in range(dmax):
            k = sum(1 for i in range(c) if (d >> i) & 1)
            assert 2 ** k <= d % (2 ** c) + 1, (c, d, k)
            n += 1
    return n


def check_digit_bound(rmax=200):
    """digit bound: d < r -> 2^k <= r, and k < clog2 r -> 2^k < r."""
    n = 0
    for r in range(0, rmax):
        c = clog2(r)
        for d in range(r):
            k = sum(1 for i in range(c) if (d >> i) & 1)
            assert 2 ** k <= r
            if k < c:
                assert 2 ** k < r
            n += 1
    return n


def check_s3(rs):
    """card split: |trueBits (r::rs) g| = #{i<clog r | testBit (g/prod rs) i} + |trueBits rs (g % prod rs)|."""
    r, tail = rs[0], rs[1:]
    P = prod(tail)
    for g in range(prod(rs)):
        lhs = true_bits_card(rs, g)
        kh = sum(1 for i in range(clog2(r)) if ((g // P) >> i) & 1)
        assert lhs == kh + true_bits_card(tail, g % P)


if __name__ == "__main__":
    base_values = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16]
    n_lists = 0
    n_part1 = 0
    total_g = 0
    for length in range(0, 4):
        for rs in itertools.product(base_values, repeat=length):
            rs = list(rs)
            n_lists += 1
            if check_part1(rs):
                n_part1 += 1
            total_g += check_part2(rs)
            if rs:
                check_s3(rs)
    print(f"[part1+part2+s3] lists checked: {n_lists}, power-of-two products: {n_part1}, (rs,g) pairs: {total_g}")
    print(f"[s2] (c,d) pairs checked: {check_s2()}")
    print(f"[digit bound] (r,d) pairs checked: {check_digit_bound()}")

    # Named adversarial lists from the parent blueprint and extra edge cases
    named = [[], [1], [0], [1, 0, 3], [1, 3, 5, 1], [3, 5], [3, 3, 3, 3], [2, 2, 2],
             [4, 1, 2], [1, 1, 1], [7, 9], [2 ** 5, 3], [3, 2 ** 5], [6, 10]]
    for rs in named:
        P = prod(rs)
        print(f"rs={rs!s:<16} prod={P:<5} digitWidth={digit_width(rs):<3} "
              f"part1_applies={check_part1(rs)!s:<5} maxcard={max((true_bits_card(rs, g) for g in range(P)), default=None)}")
        check_part2(rs)

    # Large-ish product near the downstream regime: rs=[3, 5, 2^54] -> spot-check g values
    rs = [3, 5, 2 ** 54]
    P = prod(rs)
    D = digit_width(rs)
    import random
    random.seed(1)
    for g in [0, 1, P - 1, P // 2] + [random.randrange(P) for _ in range(20000)]:
        bits = digit_bits(rs, g)
        k = sum(bits)
        assert 2 ** k <= P and (k >= D or 2 ** k < P)
    print(f"rs=[3,5,2^54]: prod={P}, digitWidth={D}, 20004 sampled g values OK")

    # Downstream shape: prod <= 2^58 does NOT bound digitWidth (e.g. [3]*36 has prod 3^36 < 2^58, width 72)
    rs = [3] * 36
    print(f"rs=[3]*36: prod={prod(rs)} <= 2^58: {prod(rs) <= 2 ** 58}, digitWidth={digit_width(rs)}")
    print("ALL CHECKS PASSED")
