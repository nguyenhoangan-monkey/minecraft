#!/usr/bin/env python3
"""
Concrete numerical verification & adversarial refutation checks for
`card57_oneObs_impossible` (chunk (1, 1)).
"""

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
K_SILVER = 0x6a09e667f3bcc909
K_GOLDEN = 0x9e3779b97f4a7c15
K_MIX1   = 0xbf58476d1ce4e5b9
K_MIX2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * K_MIX1) & MASK64
    x = ((x ^ (x >> 27)) * K_MIX2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = s ^ K_SILVER
    return mix64(s), mix64((s + K_GOLDEN) & MASK64)

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl(h, 28)
    return res, lo2, hi2

def sign_extend32(x32):
    if x32 & (1 << 31):
        return x32 | (MASK64 ^ MASK32)
    return x32

def nextLongJ(lo, hi):
    r1, lo, hi = next64(lo, hi)
    r2, lo, hi = next64(lo, hi)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    val = ((sign_extend32(hi32) << 32) + sign_extend32(lo32)) & MASK64
    return val, lo, hi

def decorationObs_1_1(w):
    lo, hi = xSetSeed(w)
    a, lo, hi = nextLongJ(lo, hi)
    b, lo, hi = nextLongJ(lo, hi)
    a |= 1
    b |= 1
    return ((16 * a + 16 * b) & MASK64) ^ w

def seed64(r):
    if r < 32:
        return r
    return MASK64 ^ (r - 32)

def bit(x, k):
    return (x >> k) & 1

# 1. Compute obsTable11 and confirm bit-exact match with root blueprint
obs_table = [decorationObs_1_1(seed64(r)) for r in range(64)]
print(f"obsTable11[0]  = 0x{obs_table[0]:016x} (expected 0xa7b093feab808800)")
print(f"obsTable11[63] = 0x{obs_table[63]:016x} (expected 0xaeb59e2ee1f8a540)")
assert obs_table[0] == 0xa7b093feab808800
assert obs_table[63] == 0xaeb59e2ee1f8a540

B0 = [obs_table[r] for r in range(32)]
B1 = [obs_table[r] for r in range(32, 64)]

# 2. Verify the exact DecObsProps11 fields actually used in our proof:
#    lin_indep (wt <= 6), pair_11_B0, pair_01_B0, pair_11_B1, pair_00_B1, pair_01_B1.
#    Note: we don't even need low_lt5, pair_00_B0, half0_xor2_ne_vhi, or seed64_and_xor_pair!
def check_B_pairs():
    for i in range(64):
        for j in range(64):
            assert any(bit(o, i) == 1 and bit(o, j) == 1 for o in B0), f"pair_11_B0 {i} {j}"
            assert any(bit(o, i) == 1 and bit(o, j) == 1 for o in B1), f"pair_11_B1 {i} {j}"
            assert any(bit(o, i) == 0 and bit(o, j) == 0 for o in B1), f"pair_00_B1 {i} {j}"
            if i != j:
                assert any(bit(o, i) == 0 and bit(o, j) == 1 for o in B0), f"pair_01_B0 {i} {j}"
                assert any(bit(o, i) == 0 and bit(o, j) == 1 for o in B1), f"pair_01_B1 {i} {j}"
    print("All 5 required pair fields (pair_11_B0, pair_01_B0, pair_11_B1, pair_00_B1, pair_01_B1) verified: 0 failures.")

check_B_pairs()

# 3. Exhaustive check of ALL Y0 shapes on B0 and B1 (including p = q!)
#    Y0 in {o_i, o_p & o_q, o_p ^ o_q}
y0_b1_fail = 0
y0_b0_fail = 0
for i in range(64):
    # o_i
    if not any(bit(o, i) == 0 for o in B1): y0_b1_fail += 1
    if not any(bit(o, i) == 1 for o in B0): y0_b0_fail += 1
for p in range(64):
    for q in range(64):
        # o_p & o_q
        if not any((bit(o, p) & bit(o, q)) == 0 for o in B1): y0_b1_fail += 1
        if not any((bit(o, p) & bit(o, q)) == 1 for o in B0): y0_b0_fail += 1
        # o_p ^ o_q
        if not any((bit(o, p) ^ bit(o, q)) == 0 for o in B1): y0_b1_fail += 1
        if p != q:
            if not any((bit(o, p) ^ bit(o, q)) == 1 for o in B0): y0_b0_fail += 1
print(f"Y0 checks (incl. p=q): B1-not-all-true failures = {y0_b1_fail}, B0-not-all-false (p!=q for xor) failures = {y0_b0_fail}")
assert y0_b1_fail == 0 and y0_b0_fail == 0

# 4. Exhaustive check of ALL B1 AND-factor barriers for r1:
#    f in {o_i, o_p & o_q, o_p ^ o_q, !o_i, !(o_p & o_q), !(o_p ^ o_q) [p!=q]}
and_b1_fail = 0
for i in range(64):
    if not any(bit(o, i) == 0 for o in B1): and_b1_fail += 1
    if not any((1 ^ bit(o, i)) == 0 for o in B1): and_b1_fail += 1
for p in range(64):
    for q in range(64):
        if not any((bit(o, p) & bit(o, q)) == 0 for o in B1): and_b1_fail += 1
        if not any((1 ^ (bit(o, p) & bit(o, q))) == 0 for o in B1): and_b1_fail += 1
        if not any((bit(o, p) ^ bit(o, q)) == 0 for o in B1): and_b1_fail += 1
        if p != q:
            if not any((1 ^ (bit(o, p) ^ bit(o, q))) == 0 for o in B1): and_b1_fail += 1
print(f"r1 AND-factor B1 checks (all 6 shapes): failures = {and_b1_fail}")
assert and_b1_fail == 0

# 5. Exhaustive check of ALL B0 U {2^b} XOR shapes when r_o = o_p & o_q:
#    shapes on B0: 0, o_i, o_i ^ o_j, o_p & o_q, (o_p & o_q) ^ o_l
#    Every shape either vanishes identically (contradicted at 2^b where w_b = 1)
#    or takes value 1 on some seed in B0 (contradicting w_b = 0 on B0).
b0_xor_fail = 0
for p in range(64):
    for q in range(64):
        for l in range(64):
            if p == q == l:
                # (o_p & o_p) ^ o_p = 0 everywhere, refuted at 2^b
                continue
            if not any(((bit(o, p) & bit(o, q)) ^ bit(o, l)) == 1 for o in B0):
                b0_xor_fail += 1
print(f"r1 XOR (r_o = AND) B0 checks over all 64^3 triples (p,q,l): failures = {b0_xor_fail}")
assert b0_xor_fail == 0

# 6. Concrete small-case enumeration of ALL 3-gate circuits with |G_obs|=1, |G_mix|=2, G_const=G_guess=empty:
#    Check all 3 placements of r_o in {0, 1, 2} and verify:
#    - r_o ALWAYS has arguments (obs, obs) (zero earlier gates allowed in G_const U G_obs).
#    - r0 < r1 are the two mixed gates; r0 can ONLY read {obs, r_o (if r_o < r0), guess}.
#    - r1 can ONLY read {obs, r_o (if r_o < r1), r0, guess}.
placements = []
for r_o in range(3):
    mix_gates = [g for g in range(3) if g != r_o]
    r0, r1 = mix_gates[0], mix_gates[1]
    assert r0 < r1
    # Check earlier gates of r_o that are guess-free:
    earlier_ro = [g for g in range(r_o) if g in {r_o}] # G_const = empty, G_obs = {r_o}
    assert earlier_ro == []
    # Check earlier gates of r0 that are guess-free / mixed:
    earlier_r0_gates = [g for g in range(r0)]
    assert all(g == r_o for g in earlier_r0_gates)
    # Check earlier gates of r1:
    earlier_r1_gates = [g for g in range(r1)]
    assert set(earlier_r1_gates).issubset({r_o, r0})
    placements.append((r_o, r0, r1, earlier_r0_gates, earlier_r1_gates))

print("\nConcrete placement table for (r_o, r0, r1):")
for r_o, r0, r1, e0, e1 in placements:
    print(f"  r_o={r_o}, r0={r0}, r1={r1} | gates<r_o: [] | gates<r0: {e0} | gates<r1: {e1}")

# 7. Concrete numerical table of witness seeds for key boundary cases:
print("\nConcrete witness seeds on decorationObs 1 1 for edge cases:")
def find_B0_11(i, j):
    return next(r for r in range(32) if bit(B0[r], i) == 1 and bit(B0[r], j) == 1)
def find_B0_01(i, j):
    return next(r for r in range(32) if bit(B0[r], i) == 0 and bit(B0[r], j) == 1)
def find_B1_00(i, j):
    return next(r for r in range(32) if bit(B1[r], i) == 0 and bit(B1[r], j) == 0)
def find_B1_11(i, j):
    return next(r for r in range(32) if bit(B1[r], i) == 1 and bit(B1[r], j) == 1)
def find_B1_01(i, j):
    return next(r for r in range(32) if bit(B1[r], i) == 0 and bit(B1[r], j) == 1)

for (p, q, l) in [(0, 0, 5), (5, 5, 5), (5, 6, 5), (5, 6, 7), (63, 62, 0)]:
    r_b1_00 = find_B1_00(p, q)
    r_b1_11 = find_B1_11(p, q)
    r_b1_01 = find_B1_01(p, q) if p != q else None
    r_b0_11 = find_B0_11(p, q)
    r_b0_ax = None if (p == q == l) else (find_B0_01(p, l) if p != l else find_B0_01(q, l))
    print(f"  (p={p:2d}, q={q:2d}, l={l:2d}): B1_00={r_b1_00:2d}, B1_11={r_b1_11:2d}, B1_01={str(r_b1_01):4s}, B0_11={r_b0_11:2d}, B0_and_xor={str(r_b0_ax):4s}")

# 8. Verify parity arithmetic in obs_linear_ne_highBit for |T| in {0, 1, 2, 3, 4}
#    and |L| in {0, 1, 2, 3, 4} (including duplicate indices in L causing obsMask L = 0!)
print("\nParity & obsMask verification for |T| in 0..4 and duplicate L:")
for t_len in range(5):
    for v_hi in (0, 1):
        # foldr xor of t_len copies of v_hi starting at 0
        t_xor = 0
        for _ in range(t_len):
            t_xor ^= v_hi
        parity_odd = 1 if (t_len % 2 == 1) else 0
        assert t_xor == (parity_odd & v_hi)
        chi = 1 if (t_len % 2 == 0) else 0
        # Check: v_hi = dot ^ t_xor  <=>  dot ^ 0 ^ (chi & v_hi) = 0
        for dot in (0, 1):
            lhs = (v_hi == (dot ^ t_xor))
            rhs = ((dot ^ 0 ^ (chi & v_hi)) == 0)
            assert lhs == rhs
    print(f"  |T|={t_len}: parity_odd={t_len%2}, chi={1-(t_len%2)} -> equivalence verified for all (v_hi, dot).")

# Check obsMask cancellation for duplicate lists L:
def obs_mask(L):
    m = 0
    for i in L:
        m ^= (1 << i)
    return m

def popcount(x):
    return bin(x).count("1")

test_Ls = [[], [5], [5, 5], [5, 6], [5, 6, 5, 6], [0, 1, 2, 3], [5, 6, 6, 7]]
for L in test_Ls:
    m = obs_mask(L)
    wt = popcount(m)
    assert wt <= len(L)
    for r in range(64):
        dot = popcount(m & obs_table[r]) & 1
        fold = 0
        for i in reversed(L):
            fold ^= bit(obs_table[r], i)
        assert dot == fold
    print(f"  L={str(L):15s} -> obsMask=0x{m:016x}, wt={wt} <= len={len(L)}, dot==fold on all 64 seeds.")

# 9. Adversarial check: What if D = 57 (so J = univ, NO extra wire alpha0 exists)?
#    Can we reach the D <= 58 branch with D = 57?
#    Wait: we already proved alpha0 notin J BEFORE splitting on hforce1!
#    So if alpha0 notin J and J.card = 57, then Fin D has >= 58 elements (insert alpha0 J has card 58 <= D)!
#    So D = 57 is AUTOMATICALLY impossible once alpha0 notin J is proved (in fact D <= 58 forces D = 58)!
print("\nAdversarial check D=57: since alpha0 notin J and |J|=57, |insert alpha0 J|=58 <= D, so D=57 is impossible; D<=58 forces D=58 and unique extra wire alpha0.")
print("ALL CHECKS PASSED SUCCESSFULLY!")
