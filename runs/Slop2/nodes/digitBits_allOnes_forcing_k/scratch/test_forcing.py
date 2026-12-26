import math
from itertools import combinations, product

def clog2(r: int) -> int:
    # Mathlib Nat.clog 2 r: smallest k such that r <= 2^k (for r=0,1 returns 0)
    if r <= 1:
        return 0
    return (r - 1).bit_length()

def digitWidth(rs):
    return sum(clog2(r) for r in rs)

def digitBits(rs, g):
    # returns list of bools of length digitWidth(rs)
    if not rs:
        return []
    r, rest = rs[0], rs[1:]
    P = 1
    for x in rest:
        P *= x
    d = g // P
    rem = g % P
    c = clog2(r)
    head = [bool((d >> i) & 1) for i in range(c)]
    return head + digitBits(rest, rem)

def prod(rs):
    p = 1
    for r in rs:
        p *= r
    return p

# Test 1: Verify two_pow_card_testBit_le for c in 0..6, d in 0..100
for c in range(7):
    for d in range(100):
        ones = sum(1 for i in range(c) if (d >> i) & 1)
        assert (1 << ones) <= (d % (1 << c)) + 1, f"Fail testBit_le: c={c}, d={d}"
print("PASS Test 1: two_pow_card_testBit_le for c=0..6, d=0..99")

# Test 2: Verify digit_two_pow_card_testBit_bound for r in 1..40, d in 0..r-1
for r in range(1, 41):
    c = clog2(r)
    for d in range(r):
        ones = sum(1 for i in range(c) if (d >> i) & 1)
        assert (1 << ones) <= r
        if ones < c:
            assert (1 << ones) < r
print("PASS Test 2: digit_two_pow_card_testBit_bound for r=1..40")

# Test 3: Verify digitBits_support_bound and digitBits_allOnes_forcing_k exhaustively
# across diverse rs lists including edge cases ([], [0], [1], [1,1], [2], [3], [3,5], [3,3], [5,5], [3,7], [2,3,5], [3,3,3], [1,3,5,1], [0,3,5])
test_lists = [
    [], [0], [1], [1, 1], [2], [3], [4], [5], [6], [7], [8],
    [1, 3], [3, 1], [2, 3], [3, 3], [3, 4], [3, 5], [5, 3], [3, 7], [5, 5], [5, 6],
    [2, 2, 3], [2, 3, 3], [3, 3, 3], [2, 3, 5], [1, 3, 5, 1], [0, 3, 5], [3, 0, 5]
]

total_checks = 0
tight_examples = []

for rs in test_lists:
    P = prod(rs)
    W = digitWidth(rs)
    # Check support bound for all g in range(P)
    for g in range(P):
        bits = digitBits(rs, g)
        assert len(bits) == W
        s = sum(bits)
        assert (1 << s) <= P, f"Fail support_bound le: rs={rs}, g={g}, s={s}, P={P}"
        if s < W:
            assert (1 << s) < P, f"Fail support_bound lt: rs={rs}, g={g}, s={s}, W={W}, P={P}"

    # Check digitBits_allOnes_forcing_k for all M <= W, all k in 0..4, all J of size M
    for M in range(W + 1):
        for k in range(5):
            if P <= (1 << (M + k)):
                for J in combinations(range(W), M):
                    Jset = set(J)
                    total_checks += 1
                    lhs = (W <= M + k)
                    rhs = True
                    max_extra = -1
                    for g in range(P):
                        bits = digitBits(rs, g)
                        if all(bits[j] for j in Jset):
                            extra = sum(1 for e in range(W) if e not in Jset and bits[e])
                            if extra > max_extra:
                                max_extra = extra
                            if not (extra < k):
                                rhs = False
                    assert lhs or rhs, f"COUNTEREXAMPLE: rs={rs}, M={M}, k={k}, J={J}"
                    if (not lhs) and rhs and max_extra >= 0 and len(tight_examples) < 15:
                        tight_examples.append((rs, P, W, M, k, J, max_extra))

print(f"PASS Test 3: {total_checks} exhaustive (rs, M, k, J) instances checked with 0 counterexamples")
print("\nSample nontrivial instances where W > M + k and some g satisfies all-ones on J:")
for ex in tight_examples:
    rs, P, W, M, k, J, max_extra = ex
    print(f"  rs={rs}, prod={P}, width={W}, M={M}, k={k}, 2^(M+k)={1<<(M+k)}, J={J}, max_extra_ones={max_extra} (< {k})")

# Print detailed table for concrete small cases for blueprint Section 4
print("\n=== Detailed Table: rs=[3, 5] (prod=15, width=5) ===")
rs = [3, 5]
for g in range(prod(rs)):
    bits = digitBits(rs, g)
    d1, d2 = g // 5, g % 5
    bstr = "".join("1" if b else "0" for b in bits)
    s = sum(bits)
    print(f"  g={g:2d}: d1={d1} ({bstr[:2]}), d2={d2} ({bstr[2:]}), |S|={s}, 2^|S|={1<<s:2d} {'<' if s < 5 else '<='} 15")

print("\n=== Detailed Table: rs=[3, 3, 3] (prod=27, width=6) ===")
rs = [3, 3, 3]
for g in range(prod(rs)):
    bits = digitBits(rs, g)
    s = sum(bits)
    if s >= 3:
        bstr = "".join("1" if b else "0" for b in bits)
        print(f"  g={g:2d}: bits={bstr}, |S|={s}, 2^|S|={1<<s} < 27")
