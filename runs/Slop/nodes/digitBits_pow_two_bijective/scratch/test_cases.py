import math

def clog2(r: int) -> int:
    """Exact match to Mathlib's Nat.clog 2 r: smallest k such that r <= 2^k."""
    if r <= 1:
        return 0
    return (r - 1).bit_length()

def prod(rs: list[int]) -> int:
    p = 1
    for r in rs:
        p *= r
    return p

def digit_width(rs: list[int]) -> int:
    return sum(clog2(r) for r in rs)

def digit_bits(rs: list[int], g: int) -> tuple[bool, ...]:
    if not rs:
        assert g == 0
        return ()
    r, tail = rs[0], rs[1:]
    tp = prod(tail)
    q, rem = divmod(g, tp)
    w = clog2(r)
    head_bits = tuple(bool((q >> i) & 1) for i in range(w))
    return head_bits + digit_bits(tail, rem)

def digits_fit(rs: list[int], t: tuple[bool, ...]) -> bool:
    if not rs:
        return True
    r, tail = rs[0], rs[1:]
    w = clog2(r)
    head_val = sum((1 << i) for i in range(w) if t[i])
    return (head_val < r) and digits_fit(tail, t[w:])

def check_pow2_case(rs: list[int], M: int):
    P = prod(rs)
    assert P == (1 << M), f"prod({rs})={P} != 2^{M}"
    W = digit_width(rs)
    assert W == M, f"width({rs})={W} != {M}"
    images = [digit_bits(rs, g) for g in range(P)]
    all_tuples = [tuple(bool((x >> i) & 1) for i in range(W)) for x in range(1 << W)]
    # Check DigitsFit for all bitstrings
    for t in all_tuples:
        assert digits_fit(rs, t), f"DigitsFit failed on rs={rs}, t={t}"
    # Check bijectivity
    assert len(set(images)) == P, f"Not injective on rs={rs}"
    assert set(images) == set(all_tuples), f"Not surjective on rs={rs}"
    return (rs, M, P, W, images if P <= 8 else f"bijection of size {P}")

print("=== Positive test cases (rs.prod = 2^M) ===")
test_cases = [
    ([], 0),
    ([1], 0),
    ([1, 1], 0),
    ([1, 1, 1], 0),
    ([2], 1),
    ([1, 2], 1),
    ([2, 1], 1),
    ([1, 2, 1], 1),
    ([4], 2),
    ([2, 2], 2),
    ([1, 2, 1, 2, 1], 2),
    ([8], 3),
    ([2, 4], 3),
    ([4, 2], 3),
    ([2, 2, 2], 3),
    ([1, 4, 1, 2], 3),
    ([16], 4),
    ([2, 8], 4),
    ([4, 4], 4),
    ([2, 2, 4], 4),
    ([1, 2, 2, 1, 2, 2], 4),
]
for rs, M in test_cases:
    res = check_pow2_case(rs, M)
    print(f"PASS rs={res[0]}, M={res[1]}, prod={res[2]}, width={res[3]}, img={res[4]}")

print("\n=== Explicit tables for small nontrivial cases ===")
for rs in [[], [1], [2], [2, 2], [2, 4], [4, 2], [1, 2, 1, 4]]:
    P = prod(rs)
    W = digit_width(rs)
    print(f"\nrs = {rs} (prod = {P}, digitWidth = {W}):")
    for g in range(P):
        bits = digit_bits(rs, g)
        bits_str = "".join("1" if b else "0" for b in bits)
        print(f"  g = {g} -> ({bits_str})")

print("\n=== Adversarial / non-power-of-two checks ===")
non_pow2 = [[0], [2, 0], [3], [5], [6], [2, 3], [3, 2], [3, 3], [1, 3, 2]]
for rs in non_pow2:
    P = prod(rs)
    W = digit_width(rs)
    images = [digit_bits(rs, g) for g in range(P)]
    inj = (len(set(images)) == P)
    surj = (len(set(images)) == (1 << W))
    print(f"rs={rs}: prod={P}, width={W}, 2^width={1<<W}, inj={inj}, surj={surj}, bij={inj and surj}")
    assert inj, f"Injectivity failed unexpectedly on {rs}"
    assert not surj, f"Surjectivity held unexpectedly on non-pow2 {rs}"
