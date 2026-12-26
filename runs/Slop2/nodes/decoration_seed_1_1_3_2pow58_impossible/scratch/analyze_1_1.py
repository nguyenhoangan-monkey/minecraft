#!/usr/bin/env python3
"""Verify exact decorationSeed implementation against Example_1_0.lean and analyze (1, 1)."""

MASK64 = (1 << 64) - 1
K_SILVER = 0x6a09e667f3bcc909
K_GOLDEN = 0x9e3779b97f4a7c15
K_MIX1   = 0xbf58476d1ce4e5b9
K_MIX2   = 0x94d049bb133111eb

def rotl64(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * K_MIX1) & MASK64
    x = ((x ^ (x >> 27)) * K_MIX2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = (s ^ K_SILVER) & MASK64
    lo = mix64(s)
    hi = mix64((s + K_GOLDEN) & MASK64)
    return lo, hi

def next64(lo, hi):
    result = (rotl64((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl64(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl64(h, 28)
    return result, (lo2, hi2)

def sign_extend_32_to_64(x32):
    x32 &= 0xFFFFFFFF
    if x32 & 0x80000000:
        return x32 | 0xFFFFFFFF00000000
    return x32

def nextLongJ(state):
    r1, state = next64(*state)
    r2, state = next64(*state)
    hi32 = (r1 >> 32) & 0xFFFFFFFF
    lo32 = (r2 >> 32) & 0xFFFFFFFF
    val = (((sign_extend_32_to_64(hi32) << 32) & MASK64) + sign_extend_32_to_64(lo32)) & MASK64
    return val, state

def decorationSeed(worldSeed, chunkX, chunkZ):
    st = xSetSeed(worldSeed)
    a, st = nextLongJ(st)
    a |= 1
    b, st = nextLongJ(st)
    b |= 1
    return (((16 * chunkX * a + 16 * chunkZ * b) & MASK64) ^ worldSeed) & MASK64

def seed64(r):
    if r < 32:
        return r
    else:
        return MASK64 ^ (r - 32)

# Verify against Example_1_0.lean obsTable (first 4 and last 4 entries)
expected_1_0 = {
    0: 0xa2ca487ccbc22d70,
    1: 0x1a7acb25988f2031,
    2: 0xb9029ab86e03caf2,
    3: 0x3244ef938e0877d3,
    31: 0x6ea258fc642f320f,
    32: 0x86924210c0dd642f,
    63: 0xff8ff0aedf20a330,
}
for r, exp in expected_1_0.items():
    got = decorationSeed(seed64(r), 1, 0)
    assert got == exp, f"Mismatch at r={r}: got {hex(got)}, exp {hex(exp)}"
print("Verified exact match with Example_1_0.lean!")

# Now compute obsTable for (1, 1) on seed64
obs11 = [decorationSeed(seed64(r), 1, 1) for r in range(64)]

# Check low 5 bits match seed64
for r in range(64):
    w = seed64(r)
    assert (obs11[r] & 0x1F) == (w & 0x1F), f"Low 5 bits mismatch at r={r}"
print("Verified bits 0..4 of decorationSeed(w, 1, 1) equal bits 0..4 of w on all seed64!")

# Build 64 x 66 GF(2) matrix: columns 0..63 = obs11 bits, col 64 = 1, col 65 = v_hi (r >= 32)
# Check rank and minimum weight of nullspace!
cols = []
for i in range(64):
    col = 0
    for r in range(64):
        if (obs11[r] >> i) & 1:
            col |= (1 << r)
    cols.append(col)
cols.append(MASK64) # col 64 = all ones
cols.append(0xFFFFFFFF00000000) # col 65 = v_hi

# Gaussian elimination to find nullspace of 64 x 66 matrix (rows = 64 seeds, cols = 66)
# Represent each row as 66-bit integer
rows = []
for r in range(64):
    row = obs11[r] | (1 << 64) | ((1 if r >= 32 else 0) << 65)
    rows.append(row)

pivots = []
row_idx = 0
R = rows[:]
for c in range(66):
    found = None
    for i in range(row_idx, 64):
        if (R[i] >> c) & 1:
            found = i
            break
    if found is None:
        continue
    R[row_idx], R[found] = R[found], R[row_idx]
    for i in range(64):
        if i != row_idx and ((R[i] >> c) & 1):
            R[i] ^= R[row_idx]
    pivots.append(c)
    row_idx += 1

print(f"Rank of 64x66 matrix for (1, 1): {len(pivots)}")
non_pivots = [c for c in range(66) if c not in pivots]
print(f"Non-pivot columns: {non_pivots}")

# Extract nullspace basis vectors
null_basis = []
for np in non_pivots:
    v = 1 << np
    for idx, p in enumerate(pivots):
        if (R[idx] >> np) & 1:
            v |= (1 << p)
    null_basis.append(v)

# Check weights of all nonzero linear combinations of null_basis
for mask in range(1, 1 << len(null_basis)):
    v = 0
    for b in range(len(null_basis)):
        if (mask >> b) & 1:
            v ^= null_basis[b]
    wt = bin(v).count('1')
    wt_obs = bin(v & MASK64).count('1')
    print(f"Nullspace vector mask={mask}: total weight={wt}, obs weight={wt_obs}, c1={(v>>64)&1}, chi={(v>>65)&1}")

# Also check basic properties on B0 (0..31) and B1 (32..63)
# 1. Every bit i is 1 somewhere on B0 (0..31)
or_B0 = 0
for r in range(32):
    or_B0 |= obs11[r]
print(f"OR over B0 (0..31) == allOnes? {or_B0 == MASK64}")

# 2. Every bit i is 0 somewhere on B1 (32..63)
or_not_B1 = 0
for r in range(32, 64):
    or_not_B1 |= (MASK64 ^ obs11[r])
print(f"OR of ~obs over B1 (32..63) == allOnes? {or_not_B1 == MASK64}")

# 3. Every pair (i, j) with i != j has obs_i == obs_j somewhere on B1 (32..63)
#    (for killing (o_i ^ o_j) & Y = w_k on B1)
pair_eq_B1_ok = True
for i in range(64):
    for j in range(64):
        if i == j:
            continue
        if not any(((obs11[r] >> i) & 1) == ((obs11[r] >> j) & 1) for r in range(32, 64)):
            pair_eq_B1_ok = False
            print(f"FAIL pair_eq_B1: ({i}, {j})")
print(f"All pairs i!=j have o_i == o_j on some r in B1? {pair_eq_B1_ok}")

# 4. Every pair (i, j) has o_i == 0 and o_j == 0 somewhere on B1 (32..63)
pair_00_B1_ok = True
for i in range(64):
    for j in range(64):
        if not any(((obs11[r] >> i) & 1) == 0 and ((obs11[r] >> j) & 1) == 0 for r in range(32, 64)):
            pair_00_B1_ok = False
            print(f"FAIL pair_00_B1: ({i}, {j})")
print(f"All pairs (i, j) have o_i=0, o_j=0 on some r in B1? {pair_00_B1_ok}")

# 5. Every pair (i, j) has o_i == 1 and o_j == 1 somewhere on B0 (0..31)
pair_11_B0_ok = True
for i in range(64):
    for j in range(64):
        if not any(((obs11[r] >> i) & 1) == 1 and ((obs11[r] >> j) & 1) == 1 for r in range(32)):
            pair_11_B0_ok = False
            print(f"FAIL pair_11_B0: ({i}, {j})")
print(f"All pairs (i, j) have o_i=1, o_j=1 on some r in B0? {pair_11_B0_ok}")

# 6. For every i, check minimum weight of (o_l ^ o_m ^ c1 ^ chi*v_hi) on {r : o_i(r) == 0}
#    Specifically, can o_l ^ o_m ^ c1 == v_hi on all r where o_i(r) == 0?
#    Or o_l ^ c1 == v_hi on all r where o_i(r) == 0?
half_indep_ok = True
for i in range(64):
    zero_rows = [r for r in range(64) if ((obs11[r] >> i) & 1) == 0]
    # Check if any 0, 1, or 2 obs bits + c1 equals v_hi on zero_rows
    vhi_vec = sum(((1 if r >= 32 else 0) << idx) for idx, r in enumerate(zero_rows))
    all1_vec = (1 << len(zero_rows)) - 1
    obs_vecs = [sum((((obs11[r] >> j) & 1) << idx) for idx, r in enumerate(zero_rows)) for j in range(64)]
    # Check len 0, 1, 2
    s1 = set(obs_vecs)
    # len 0
    if vhi_vec == 0 or vhi_vec == all1_vec:
        half_indep_ok = False
        print(f"FAIL half len0 at i={i}")
    # len 1
    for l in range(64):
        if obs_vecs[l] == vhi_vec or (obs_vecs[l] ^ all1_vec) == vhi_vec:
            half_indep_ok = False
            print(f"FAIL half len1 at i={i}, l={l}")
    # len 2
    for l in range(64):
        t1 = obs_vecs[l] ^ vhi_vec
        t2 = t1 ^ all1_vec
        if t1 in s1 or t2 in s1:
            half_indep_ok = False
            print(f"FAIL half len2 at i={i}, l={l}")
print(f"On every half-table {{o_i = 0}}, no (<=2 obs bits + c1) equals v_hi? {half_indep_ok}")

# 7. Also check on {o_i = 1}: no (<=1 obs bit + c1) equals v_hi?
half1_indep_ok = True
for i in range(64):
    one_rows = [r for r in range(64) if ((obs11[r] >> i) & 1) == 1]
    vhi_vec = sum(((1 if r >= 32 else 0) << idx) for idx, r in enumerate(one_rows))
    all1_vec = (1 << len(one_rows)) - 1
    obs_vecs = [sum((((obs11[r] >> j) & 1) << idx) for idx, r in enumerate(one_rows)) for j in range(64)]
    if vhi_vec == 0 or vhi_vec == all1_vec:
        half1_indep_ok = False
        print(f"FAIL half1 len0 at i={i}")
    for l in range(64):
        if obs_vecs[l] == vhi_vec or (obs_vecs[l] ^ all1_vec) == vhi_vec:
            half1_indep_ok = False
            print(f"FAIL half1 len1 at i={i}, l={l}")
print(f"On every half-table {{o_i = 1}}, no (<=1 obs bit + c1) equals v_hi? {half1_indep_ok}")
