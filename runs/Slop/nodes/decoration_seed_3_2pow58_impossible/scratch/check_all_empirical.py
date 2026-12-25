MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

def rotl(x, r): return ((x << r) | (x >> (64 - r))) & MASK64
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
B = B0 + B1
O = [decorationSeed(w, 1, 0) for w in B]

cols = [sum((((O[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
v_one = (1 << 64) - 1
v_hi  = ((1 << 32) - 1) << 32
v_w4  = cols[4] ^ v_one

# Paranoia Check A: (o_l ^ v_hi) => o_i on B0 U B1 (for ALL l, i in 0..63)
imp_hi = [(l, i) for l in range(64) for i in range(64) if ((cols[l] ^ v_hi) & ~cols[i]) == 0]
print("1. Pairs (l, i) with (o_l ^ v_hi) => o_i on B0 U B1:", imp_hi)

# Check (o_l ^ v_w4) => o_i on B0 U B1 (for ALL l, i in 0..63)
imp_w4 = [(l, i) for l in range(64) for i in range(64) if ((cols[l] ^ v_w4) & ~cols[i]) == 0]
print("2. Pairs (l, i) with (o_l ^ w_4) => o_i on B0 U B1:", imp_w4)

# Check ALL empirical facts we need in the ENTIRE proof:
# Fact E1: Linear independence of {o_0..o_63, 1, v_hi} up to weight 6 (actually weight 28!)
# Let's explicitly find the 64x64 invertible submatrix (drop cols 62 and 65) and verify M0^-1!
keep = [c for c in range(66) if c not in (62, 65)]
C = cols + [v_one, v_hi]
M0 = [C[c] for c in keep] # 64 columns, each a 64-bit int (row r is bit r)
# Build row-major of M0 so M0_rows[r] has bit j = bit r of M0[j]
M0_rows = [sum((((M0[j] >> r) & 1) << j) for j in range(64)) for r in range(64)]

def invert_64(rows):
    A = list(rows)
    I = [1 << r for r in range(64)]
    for col in range(64):
        piv = next((r for r in range(col, 64) if (A[r] >> col) & 1), None)
        assert piv is not None, f"Singular at col {col}"
        A[col], A[piv] = A[piv], A[col]
        I[col], I[piv] = I[piv], I[col]
        for r in range(64):
            if r != col and ((A[r] >> col) & 1):
                A[r] ^= A[col]
                I[r] ^= I[col]
    return I

M0_inv = invert_64(M0_rows)
# Verify M0_inv * M0_rows == I_64
def matmul_vec(rows, v):
    # rows[r] is dot-product mask for row r
    res = 0
    for r in range(64):
        if (rows[r] & v).bit_count() & 1:
            res |= (1 << r)
    return res

for j in range(64):
    assert matmul_vec(M0_inv, M0[j]) == (1 << j)
u62 = matmul_vec(M0_inv, C[62])
u65 = matmul_vec(M0_inv, C[65])
print(f"3. Matrix M0 invertible! wt(u62)+1 = {u62.bit_count()+1}, wt(u65)+1 = {u65.bit_count()+1}, wt(u62^u65)+2 = {(u62^u65).bit_count()+2}")

# Fact E2: On B0 (32 seeds): no o_i == 0, no o_i == w_4, no o_i == 0 on B0[:16]
V0 = [cols[i] & ((1 << 32) - 1) for i in range(64)]
V1 = [cols[i] >> 32 for i in range(64)]
W0_4 = v_w4 & ((1 << 32) - 1)
W1_4 = v_w4 >> 32
ALL32 = (1 << 32) - 1
ALL16 = (1 << 16) - 1

e2_b0_zero = [i for i in range(64) if V0[i] == 0]
e2_b0_w4   = [i for i in range(64) if V0[i] == W0_4]
e2_b0_16   = [i for i in range(64) if (V0[i] & ALL16) == 0]
e2_b1_16   = [i for i in range(64) if (V1[i] & ALL16) == ALL16]
e2_b1_all1 = [i for i in range(64) if V1[i] == ALL32]
e2_w4_imp  = [i for i in range(64) if (v_w4 & ~cols[i]) == 0]
print("4. Check B0/B1 single-bit checks:",
      {"b0_zero": e2_b0_zero, "b0_w4": e2_b0_w4, "b0_16_zero": e2_b0_16,
       "b1_16_one": e2_b1_16, "b1_all1": e2_b1_all1, "w4_imp_oi": e2_w4_imp})

# Fact E3: Pairwise AND checks on B0 (used ONLY in Branch II(1) subcase H = o_i && o_j, where a >= 4, m >= 4, a != m!):
# Wait: remember in Branch II(1) with g_obs = 1, S_obs = {0, 1, 2, 3}, so BOTH a >= 4 AND m >= 4!!
# So on B0, w_a ^ w_m is ONLY EVER `0` (if a,m >= 5) OR `w_4` (if one is 4 and one >= 5)!!
# Wait: check if o_i & o_j == 0 on B0, OR o_i & o_j == w_4 on B0!
and_b0_zero = [(i, j) for i in range(64) for j in range(64) if (V0[i] & V0[j]) == 0]
and_b0_w4   = [(i, j) for i in range(64) for j in range(64) if (V0[i] & V0[j]) == W0_4]
print("5. Pairwise AND on B0: (o_i & o_j == 0):", and_b0_zero, "(o_i & o_j == w_4):", and_b0_w4)
# Wait: notice (o_i & o_j == w_4) ALREADY follows from w4_imp_oi (since o_i & o_j == w_4 => (w_4 => o_i))!!
# And (o_i & o_j == 0 on B0): just a 64x64 check (only 4096 pairs, instantaneous!)!

print("\n=== SUMMARY OF ALL EMPIRICAL CHECKS NEEDED IN LEAN ===")
print("A. 64 seeds B0 U B1 -> O[0..63] (just 64 evaluations of decorationSeed!)")
print("B. Linear independence certificate (64x64 matrix inverse M0_inv): kills ALL linear/affine identities up to weight 28!")
print("C. 64-element single-bit checks:")
print("   - forall i < 64, exists r < 16, o_i(B0[r]) = true  (implies o_i != 0 on B0 and on B0[:16])")
print("   - forall i < 64, exists r < 16, o_i(B1[r]) = false (implies o_i != 1 on B1 and on B1[:16], and w_4=1 => o_i=1 is false since w_4=1 on B1[:16]!!)")
print("   - forall i < 64, exists r < 32, o_i(B0[r]) != w_4(B0[r])")
print("D. 64x64 pairwise checks (4096 pairs each, trivial O(4096) bitwise checks on 64-bit ints!):")
print("   - forall l i < 64, (cols[l] ^ v_hi) & ~cols[i] != 0  (kills (o_i & o_j) ^ o_l = w_k for k>=5)")
print("   - forall l i < 64, (cols[l] ^ v_w4) & ~cols[i] != 0  (kills (o_i & o_j) ^ o_l = w_4)")
print("   - forall i j < 64, (V0[i] & V0[j]) != 0              (kills o_i & o_j = 0 on B0)")
