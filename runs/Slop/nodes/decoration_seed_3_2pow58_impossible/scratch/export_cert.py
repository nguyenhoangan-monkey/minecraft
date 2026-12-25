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

def gf2_dot(a, b):
    return (a & b).bit_count() & 1

B0 = list(range(32))
B1 = [MASK64 ^ t for t in range(32)]
B = B0 + B1
O = [decorationSeed(w, 1, 0) for w in B]

# Column convention:
# We have 64 seeds r = 0..63, and 66 boolean functions f_0..f_65 on r:
#   f_i(r) = bit i of O[r]     for i = 0..63
#   f_64(r) = 1                for all r
#   f_65(r) = (r >= 32)
# Choose pivot index map piv : Fin 64 -> Fin 66:
#   piv(j) = j           for j < 62
#   piv(62) = 63         (i.e. o_63)
#   piv(63) = 64         (i.e. constant 1)
# Non-pivot columns are 62 (o_62) and 65 (v_hi).
# Define col_vec[c] : u64 whose bit r is f_c(r).
cols = [sum((((O[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
v_one = (1 << 64) - 1
v_hi  = ((1 << 32) - 1) << 32
C = cols + [v_one, v_hi]

piv_idx = list(range(62)) + [63, 64]
M_cols = [C[c] for c in piv_idx] # M_cols[j] has bit r = f_{piv(j)}(r)

# We want 64 dual vectors D[0..63] : u64 such that:
#   forall j, k in 0..63, gf2_dot(D[j], M_cols[k]) = (1 if j == k else 0)!!
# Notice: if (sum_{k=0}^{63} a_k * M_cols[k]) ^ (a_62 * C[62]) ^ (a_65 * C[65]) == 0 (as a 64-bit word over r=0..63),
# then taking gf2_dot(D[j], ·) of both sides IMMEDIATELY gives:
#   a_j = (a_62 & gf2_dot(D[j], C[62])) ^ (a_65 & gf2_dot(D[j], C[65])) !!
# OH!! HOW CLEAN IS THAT?! Literally ONE linearity step with gf2Dot_xor!!
# Let's compute D[0..63] (note D[j] is row j of M_0^{-1} where M_0[r, k] = bit r of M_cols[k]!)
M_rows = [sum((((M_cols[k] >> r) & 1) << k) for k in range(64)) for r in range(64)]
# Invert M_rows:
A = list(M_rows)
I = [1 << r for r in range(64)]
for col in range(64):
    piv = next(r for r in range(col, 64) if (A[r] >> col) & 1)
    A[col], A[piv] = A[piv], A[col]
    I[col], I[piv] = I[piv], I[col]
    for r in range(64):
        if r != col and ((A[r] >> col) & 1):
            A[r] ^= A[col]
            I[r] ^= I[col]
D = I # D[j] has bit r = (M_0^{-1})_{j, r}

# Verify gf2_dot(D[j], M_cols[k]) == (j == k)
for j in range(64):
    for k in range(64):
        assert gf2_dot(D[j], M_cols[k]) == (1 if j == k else 0)

u62 = sum((gf2_dot(D[j], C[62]) << j) for j in range(64))
u65 = sum((gf2_dot(D[j], C[65]) << j) for j in range(64))
print("Verified gf2_dot(D[j], M_cols[k]) == delta(j, k) for all 64x64 pairs!")
print(f"u62 = {hex(u62)} (popcount {u62.bit_count()}, +1 = {u62.bit_count()+1})")
print(f"u65 = {hex(u65)} (popcount {u65.bit_count()}, +1 = {u65.bit_count()+1})")
print(f"u62^u65 = {hex(u62^u65)} (popcount {(u62^u65).bit_count()}, +2 = {(u62^u65).bit_count()+2})")

print("\nobsTable (64 x u64, r=0..63):")
for row in range(0, 64, 4):
    print("  " + ", ".join(f"0x{O[row+k]:016x}" for k in range(4)) + ("," if row < 60 else ""))

print("\ndualRows D (64 x u64, j=0..63):")
for row in range(0, 64, 4):
    print("  " + ", ".join(f"0x{D[row+k]:016x}" for k in range(4)) + ("," if row < 60 else ""))
