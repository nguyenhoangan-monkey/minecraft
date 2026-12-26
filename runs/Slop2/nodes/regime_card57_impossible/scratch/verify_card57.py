import itertools

# Exact 64-bit Minecraft Xoroshiro128++ decorationSeed(w, cx, cz) from Minecraft/Reference.lean
MASK64 = (1 << 64) - 1
K_SILVER = 0x6a09e667f3bcc909
K_GOLDEN = 0x9e3779b97f4a7c15
K_MIX1   = 0xbf58476d1ce4e5b9
K_MIX2   = 0x94d049bb133111eb

def rotl(x, r):
    return (((x << r) | (x >> (64 - r))) & MASK64)

def mix64(x):
    x = ((x ^ (x >> 30)) * K_MIX1) & MASK64
    x = ((x ^ (x >> 27)) * K_MIX2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def x_set_seed(s):
    s = (s ^ K_SILVER) & MASK64
    return mix64(s), mix64((s + K_GOLDEN) & MASK64)

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = (hi ^ lo) & MASK64
    nlo = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    nhi = rotl(h, 28)
    return nlo, nhi, res

def sign_extend32(x):
    x &= 0xFFFFFFFF
    if x >= 0x80000000:
        return x | 0xFFFFFFFF00000000
    return x

def next_long_j(lo, hi):
    lo, hi, r1 = next64(lo, hi)
    lo, hi, r2 = next64(lo, hi)
    hi32 = sign_extend32(r1 >> 32)
    lo32 = sign_extend32(r2 >> 32)
    return lo, hi, (((hi32 << 32) + lo32) & MASK64)

def decoration_obs(cx, cz, w):
    lo, hi = x_set_seed(w)
    lo, hi, a = next_long_j(lo, hi)
    lo, hi, b = next_long_j(lo, hi)
    a = (a | 1) & MASK64
    b = (b | 1) & MASK64
    pop = ((cx * 16 * a) + (cz * 16 * b)) & MASK64
    return (pop ^ w) & MASK64

def seed64(r):
    if r < 32:
        return r
    else:
        return MASK64 ^ (r - 32)

# Sanity check against Example_1_0.lean obsTable[0], obsTable[1], obsTable[32], obsTable[63]
assert decoration_obs(1, 0, seed64(0)) == 0xa2ca487ccbc22d70
assert decoration_obs(1, 0, seed64(1)) == 0x1a7acb25988f2031
assert decoration_obs(1, 0, seed64(32)) == 0x86924210c0dd642f
assert decoration_obs(1, 0, seed64(63)) == 0xff8ff0aedf20a330
print("[OK] decoration_obs matches Example_1_0.lean bit-for-bit.")

obs11 = [decoration_obs(1, 1, seed64(r)) for r in range(64)]
assert obs11[0] == 0xa7b093feab808800
assert obs11[63] == 0xaeb59e2ee1f8a540
print("[OK] obs11 matches parent blueprint Table 1.")

# Extract 64-bit column vectors (bit r = bit i of obs11[r])
cols = [0] * 64
for i in range(64):
    c = 0
    for r in range(64):
        if (obs11[r] >> i) & 1:
            c |= (1 << r)
    cols[i] = c

B0_MASK = (1 << 32) - 1
B1_MASK = MASK64 ^ B0_MASK

# 1. Verify B0_twoPow_obs_shape_impossible on all 64^3 triples (i, j, l)
# Every (o_i & o_j) ^ o_l with not (i == j == l) must be nonzero on B0
b0_cols = [c & B0_MASK for c in cols]
b1_cols = [(c >> 32) & B0_MASK for c in cols]

fail_b0_single = sum(1 for i in range(64) if b0_cols[i] == 0)
fail_b0_xor2 = sum(1 for i in range(64) for j in range(64) if i != j and (b0_cols[i] ^ b0_cols[j]) == 0)
fail_b0_and2 = sum(1 for i in range(64) for j in range(64) if (b0_cols[i] & b0_cols[j]) == 0)
fail_b0_and_xor = sum(
    1 for i in range(64) for j in range(64) for l in range(64)
    if not (i == j == l) and (((b0_cols[i] & b0_cols[j]) ^ b0_cols[l]) == 0)
)
print(f"[EVIDENCE] B0 non-vanishing checks: single={fail_b0_single}, xor2={fail_b0_xor2}, and2={fail_b0_and2}, and_xor={fail_b0_and_xor}")
assert fail_b0_single == 0 and fail_b0_xor2 == 0 and fail_b0_and2 == 0 and fail_b0_and_xor == 0

# 2. Verify B1 AND-factor non-allOnes checks on all 64^2 pairs
# Each candidate factor X must take value 0 on some seed in B1 (i.e. X_b1 != B0_MASK)
fail_b1_o = sum(1 for i in range(64) if b1_cols[i] == B0_MASK)
fail_b1_not_o = sum(1 for i in range(64) if (B0_MASK ^ b1_cols[i]) == B0_MASK)
fail_b1_xor = sum(1 for i in range(64) for j in range(64) if (b1_cols[i] ^ b1_cols[j]) == B0_MASK)
fail_b1_not_xor = sum(1 for i in range(64) for j in range(64) if i != j and (B0_MASK ^ (b1_cols[i] ^ b1_cols[j])) == B0_MASK)
fail_b1_and = sum(1 for i in range(64) for j in range(64) if (b1_cols[i] & b1_cols[j]) == B0_MASK)
fail_b1_not_and = sum(1 for i in range(64) for j in range(64) if (B0_MASK ^ (b1_cols[i] & b1_cols[j])) == B0_MASK)
print(f"[EVIDENCE] B1 AND-factor checks: o={fail_b1_o}, !o={fail_b1_not_o}, xor={fail_b1_xor}, !xor(i!=j)={fail_b1_not_xor}, and={fail_b1_and}, !and={fail_b1_not_and}")
assert all(x == 0 for x in [fail_b1_o, fail_b1_not_o, fail_b1_xor, fail_b1_not_xor, fail_b1_and, fail_b1_not_and])

# 3. Verify Case 5A-i half-B1 check: for all i0 != l0 (l0 < 5), exists w in B1 with o_{l0}(w) = 1 and o_{i0}(w) = 0
fail_5Ai_half = 0
for l0 in range(5):
    for i0 in range(64):
        if i0 == l0:
            continue
        # w in B1 with o_l0 = 1 and o_i0 = 0
        mask = b1_cols[l0] & (B0_MASK ^ b1_cols[i0])
        if mask == 0:
            fail_5Ai_half += 1
print(f"[EVIDENCE] Case 5A-i (i0 != l0) half-B1 witness failures: {fail_5Ai_half}")
assert fail_5Ai_half == 0

# Verify adversarial collision i0 == l0 on B1: indeed mask == 0, confirming algebraic w* = allOnes ^ 2^a0 is REQUIRED!
coll_5Ai = sum(1 for l0 in range(5) if (b1_cols[l0] & (B0_MASK ^ b1_cols[l0])) == 0)
print(f"[FALSIFY] Case 5A-i (i0 == l0) has {coll_5Ai}/5 empty half-B1 masks (handled algebraically by allOnes ^ 2^a0).")

# 4. Verify digitBits_allOnes_forcing_k for k = 0, 1, 2 on concrete mixed-radix lists
def clog2(r):
    if r <= 1:
        return 0
    return (r - 1).bit_length()

def digit_width(rs):
    return sum(clog2(r) for r in rs)

def digit_bits(rs, g):
    bits = []
    rem = g
    # Matches digitBits_cons_castAdd / natAdd: head digit is g / prod(tail), tail is g % prod(tail)
    for idx, r in enumerate(rs):
        tail_prod = 1
        for x in rs[idx + 1:]:
            tail_prod *= x
        d = rem // tail_prod
        rem = rem % tail_prod
        w = clog2(r)
        for b in range(w):
            bits.append((d >> b) & 1)
    return bits

test_cases = [
    ([3], 1, 1),          # prod=3 <= 2^2, D=2 <= 2
    ([3, 3], 3, 1),       # prod=9 <= 2^4, D=4 <= 4
    ([3, 3, 3], 4, 1),    # prod=27 <= 2^5, D=6 > 5 -> max extra 1-bits < 1 (=0)
    ([3, 3, 3], 3, 2),    # prod=27 <= 2^5, D=6 > 5 -> max extra 1-bits < 2 (<=1)
    ([5, 3], 3, 1),       # prod=15 <= 2^4, D=5 > 4 -> max extra 1-bits = 0
    ([5, 3], 2, 2),       # prod=15 <= 2^4, D=5 > 4 -> max extra 1-bits <= 1
    ([5, 3], 4, 0),       # prod=15 <= 2^4, D=5 > 4, k=0 -> NO matching g!
    ([1, 5, 3, 1], 3, 1), # with 1s in rs!
    ([6, 3], 4, 1),       # prod=18 <= 2^5, D=5 <= 5
    ([7, 3], 4, 1),       # prod=21 <= 2^5, D=5 <= 5
    ([5, 5], 4, 1),       # prod=25 <= 2^5, D=6 > 5 -> max extra 1-bits = 0
    ([5, 5], 3, 2),       # prod=25 <= 2^5, D=6 > 5 -> max extra 1-bits <= 1
    ([3, 5, 2], 4, 1),    # prod=30 <= 2^5, D=6 > 5 -> max extra 1-bits = 0
    ([3, 5, 2], 3, 2),    # prod=30 <= 2^5, D=6 > 5 -> max extra 1-bits <= 1
]

print("\n[EVIDENCE] Testing digitBits_allOnes_forcing_k:")
for rs, M, k in test_cases:
    prod = 1
    for r in rs: prod *= r
    D = digit_width(rs)
    assert prod <= (1 << (M + k))
    if D <= M + k:
        print(f"  rs={rs}, prod={prod}, D={D}, M={M}, k={k} -> D <= M+k (left disjunct)")
    else:
        max_extra = -1
        total_matching = 0
        for J in itertools.combinations(range(D), M):
            Jset = set(J)
            for g in range(prod):
                bits = digit_bits(rs, g)
                if all(bits[j] == 1 for j in J):
                    total_matching += 1
                    extra = sum(bits[e] for e in range(D) if e not in Jset)
                    if extra > max_extra:
                        max_extra = extra
                    assert extra < k, f"Counterexample! rs={rs}, M={M}, k={k}, J={J}, g={g}, extra={extra}"
        print(f"  rs={rs}, prod={prod}, D={D}, M={M}, k={k} -> D > M+k: {total_matching} (J,g) matches, max_extra={max_extra} < {k} PASS")

# 5. Verify algebraic witness points for Case 5B-1 (1,2)-B and Case 5B-4b Form (2)
# Check 5B-1 (1,2)-B: r0 = o_i0 & alpha0 = w_a ^ w_m, alpha0 = w_b ^ u
# At w = 2^a ^ 2^b (a, b, m distinct): w_a=1, w_b=1, w_m=0 -> u in {w_a, w_a^w_m} gives alpha0 = 1^1 = 0, r0 = 0 != 1 = w_a ^ w_m!
for o_i0 in [0, 1]:
    wa, wb, wm = 1, 1, 0
    for u_val in [wa, wa ^ wm]:
        alpha0 = wb ^ u_val
        lhs = o_i0 & alpha0
        rhs = wa ^ wm
        assert lhs != rhs
print("[EVIDENCE] Case 5B-1 (1,2)-B algebraic refutation at 2^a ^ 2^b verified for all o_i0 in {0,1}.")

# Check 5B-4b Form (2): alpha1 = w_b ^ w_a, beta = w_{k0} ^ w_m (a, b, k0, m all distinct, m in J)
# At w* = allOnes ^ 2^a ^ 2^{k0}: w*_a=0, w*_{k0}=0, w*_b=1, w*_m=1 -> alpha1 = 1^0 = 1, beta = 0^1 = 1, and every j in J has w*_j = 1!
wa, wb, wk0, wm = 0, 1, 0, 1
assert (wb ^ wa) == 1 and (wk0 ^ wm) == 1
print("[EVIDENCE] Case 5B-4b Form (2) algebraic refutation at allOnes ^ 2^a ^ 2^{k0} verified.")

print("\nALL CHECKS PASSED!")
