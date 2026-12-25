MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = (s ^ kSilver) & MASK64
    return mix64(s), mix64((s + kGolden) & MASK64)

def next64(lo, hi):
    result = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    return result, ((rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64, rotl(h, 28))

def signExtend32to64(v32):
    v32 &= MASK32
    return (v32 | (MASK64 ^ MASK32)) & MASK64 if (v32 & (1 << 31)) else v32

def nextLongJ(state):
    r1, state = next64(*state)
    r2, state = next64(*state)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    return (((signExtend32to64(hi32) << 32) & MASK64) + signExtend32to64(lo32)) & MASK64, state

def decorationSeed(world, chunkX, chunkZ):
    st = xSetSeed(world)
    a, st = nextLongJ(st)
    b, st = nextLongJ(st)
    return (((16 * chunkX * (a | 1) + 16 * chunkZ * (b | 1)) & MASK64) ^ world) & MASK64

B0 = list(range(32))
B1 = [MASK64 ^ t for t in range(32)]
B = B0 + B1 # 64 seeds
O = [decorationSeed(w, 1, 0) for w in B]

# Check GF(2) rank of 64x64 matrix M[r][i] = bit i of O[r]
def gf2_inv(rows):
    n = len(rows)
    # rows[r] is bitmask of row r
    A = [rows[r] for r in range(n)]
    I = [1 << r for r in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if (A[r] >> col) & 1:
                piv = r
                break
        if piv is None:
            return None, col
        A[col], A[piv] = A[piv], A[col]
        I[col], I[piv] = I[piv], I[col]
        for r in range(n):
            if r != col and ((A[r] >> col) & 1):
                A[r] ^= A[col]
                I[r] ^= I[col]
    return I, n

# Note: rows of M are O[r] (r=0..63), cols are i=0..63.
# Wait: columns of M are V[i] (truth table of o_i on B)!
# Wait: M * c = v means sum_i c_i * col_i = v, i.e., for each r, dot(O[r], c) = v[r].
# Let's invert M!
invM, rank = gf2_inv(O)
print(f"Rank of 64x64 matrix M on B0 U B1: {rank}")

if invM is None:
    # Let's check rank of M^T or see which rows are dependent
    cols = [sum((((O[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
    # Wait: why might rank < 64? Because o_0..o_4 on B0 U B1 are affine functions of (w_0..w_4, z)!
    # Let's compute actual rank!
    A = list(O)
    r = 0
    for col in range(64):
        piv = None
        for i in range(r, 64):
            if (A[i] >> col) & 1:
                piv = i; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(64):
            if i != r and ((A[i] >> col) & 1):
                A[i] ^= A[r]
        r += 1
    print(f"Exact GF(2) rank of M on B0 U B1: {r}")

# Let's find the exact linear dependencies among {o_0..o_63, 1, v_hi} on B0 U B1!
cols = [sum((((O[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
v_one = (1 << 64) - 1
v_hi  = ((1 << 32) - 1) << 32

# Check if {o_0..o_63, 1, v_hi} has ANY linear dependency of weight <= 6!
# Even better: compute the FULL nullspace of the 66-column matrix [o_0..o_63, 1, v_hi]!
# Columns are 64-bit ints (64 rows).
# Find basis of nullspace of 66 columns over GF(2):
C = cols + [v_one, v_hi] # 66 vectors in GF(2)^64
# Gaussian elimination on columns to find nullspace:
basis = {} # pivot_row -> (vec, coeff_mask_66)
nullspace = []
for idx, vec in enumerate(C):
    v = vec
    mask = 1 << idx
    while v:
        p = v.bit_length() - 1
        if p in basis:
            bv, bm = basis[p]
            v ^= bv
            mask ^= bm
        else:
            basis[p] = (v, mask)
            break
    else:
        nullspace.append(mask)

print(f"Number of independent columns among 66: {len(basis)}, nullspace dim: {len(nullspace)}")
for k, nm in enumerate(nullspace):
    bits = [i for i in range(66) if (nm >> i) & 1]
    print(f"  null vec {k}: weight={len(bits)}, indices={bits}")

# Check minimum nonzero weight in nullspace!
min_wt = 999
min_vec = None
for comb in range(1, 1 << len(nullspace)):
    m = 0
    for k in range(len(nullspace)):
        if (comb >> k) & 1:
            m ^= nullspace[k]
    wt = m.bit_count()
    if wt < min_wt:
        min_wt = wt
        min_vec = [i for i in range(66) if (m >> i) & 1]
print(f"MINIMUM nonzero linear dependency weight among {{o_0..o_63, 1, v_hi}} on B0 U B1: {min_wt}")
print(f"  witness indices: {min_vec}")

# Also check pairwise implication o_l => o_i on B0, and (o_l != w_4) => o_i on B0 U B1!
V0 = [sum((((O[r] >> i) & 1) << r) for r in range(32)) for i in range(64)]
V1 = [sum((((O[32+r] >> i) & 1) << r) for r in range(32)) for i in range(64)]
W0_4 = sum((((r >> 4) & 1) << r) for r in range(32))
W1_4 = sum((((1 ^ ((r >> 4) & 1)) << r) for r in range(32)))

# Check o_l(w) => o_i(w) for ALL w in B0 (l != i):
imp_B0 = [(l, i) for l in range(64) for i in range(64) if l != i and (V0[l] & ~V0[i]) == 0]
print(f"Pairs (l != i) with o_l => o_i on B0: {imp_B0}")
imp_B0B1 = [(l, i) for l in range(64) for i in range(64) if l != i and (cols[l] & ~cols[i]) == 0]
print(f"Pairs (l != i) with o_l => o_i on B0 U B1: {imp_B0B1}")

# Check (o_l(w) != w_4(w)) => o_i(w) on B0 U B1:
w4_col = W0_4 | (W1_4 << 32)
imp_w4 = [(l, i) for l in range(64) for i in range(64)
          if ((cols[l] ^ w4_col) & ~cols[i]) == 0]
print(f"Pairs (l, i) with (o_l != w_4) => o_i on B0 U B1: {imp_w4}")
# Note: when l = 4, o_4 != w_4 is ALWAYS true (all 64 bits), so (o_4 != w_4) => o_i means o_i == 1 everywhere (impossible!).
# Also check (o_l == w_4) => ... wait: for (o_i & o_j) ^ o_l == w_4, we need (o_l ^ w_4) == o_i & o_j,
# so (o_l ^ w_4) => o_i AND (o_l ^ w_4) => o_j! If ZERO pairs (l, i) satisfy (o_l ^ w_4) => o_i, then NO (o_i & o_j) ^ o_l == w_4 exists!
