#!/usr/bin/env python3
"""Generate concrete numerical evidence tables for Section 4 of blueprint.md."""

from analyze_1_1 import decorationSeed, seed64, MASK64

obs11 = [decorationSeed(seed64(r), 1, 1) for r in range(64)]

print("=== Table 1: Concrete evaluations of decorationObs 1 1 (seed64 r) ===")
for r in [0, 1, 2, 3, 15, 16, 31, 32, 33, 47, 48, 63]:
    w = seed64(r)
    o = obs11[r]
    print(f"r={r:2d} | w=0x{w:016x} | obs=0x{o:016x} | w[0..4]={w&31:05b} | obs[0..4]={o&31:05b}")

print("\n=== Table 2: Generalized digitBits_allOnes_forcing small cases ===")
import math
def clog2(r):
    return 0 if r <= 1 else (r - 1).bit_length()

def digit_width(rs):
    return sum(clog2(r) for r in rs)

def digit_bits(rs, g):
    bits = []
    rem = g
    for i, r in enumerate(rs):
        tail_prod = 1
        for r2 in rs[i+1:]:
            tail_prod *= r2
        d = rem // tail_prod
        rem %= tail_prod
        for b in range(clog2(r)):
            bits.append((d >> b) & 1)
    return bits

# Check for rs = [3, 2] (prod = 6 <= 2^3, width = 3), M=1, q=2: width = 3 <= M+2
# Check for rs = [3, 3] (prod = 9 <= 2^4, width = 4), M=1, q=3
# Check for rs = [3, 3, 3] (prod = 27 <= 2^5, width = 6 = M+3 with M=3, q=2):
#   rs.prod = 27 <= 2^(3+2) = 32, digitWidth = 6 >= 3+3!
#   Any g with all 3 bits of J set can have AT MOST 1 bit outside J set!
rs = [3, 3, 3]
prod = 27
D = digit_width(rs)
print(f"rs={rs}, prod={prod} <= 2^(3+2)=32, digitWidth={D} >= 3+3=6")
for J in [{0, 2, 4}, {0, 1, 2}, {1, 3, 5}]:
    max_extra_ones = -1
    count_matching = 0
    for g in range(prod):
        bits = digit_bits(rs, g)
        if all(bits[j] == 1 for j in J):
            count_matching += 1
            extra_ones = sum(bits[e] for e in range(D) if e not in J)
            max_extra_ones = max(max_extra_ones, extra_ones)
    print(f"  J={sorted(J)}: matching g count={count_matching}, max extra 1-bits={max_extra_ones} (bound <= 1)")

# Also test rs = [5, 3] (prod = 15 <= 2^4, D = 5, M = 2, rs.prod <= 2^(M+2) = 16, D = M+3 = 5)
rs2 = [5, 3]
prod2 = 15
D2 = digit_width(rs2)
print(f"rs={rs2}, prod={prod2} <= 2^(2+2)=16, digitWidth={D2} >= 2+3=5")
for J in [{0, 1}, {0, 3}, {1, 4}, {2, 3}]:
    max_extra_ones = -1
    count_matching = 0
    for g in range(prod2):
        bits = digit_bits(rs2, g)
        if all(bits[j] == 1 for j in J):
            count_matching += 1
            extra_ones = sum(bits[e] for e in range(D2) if e not in J)
            max_extra_ones = max(max_extra_ones, extra_ones)
    print(f"  J={sorted(J)}: matching g count={count_matching}, max extra 1-bits={max_extra_ones} (bound <= 1)")
