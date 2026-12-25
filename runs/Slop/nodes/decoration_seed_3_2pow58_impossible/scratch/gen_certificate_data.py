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

# Verify all 10 fields of DecObsProps
# 1 & 2: low_lt4 and low_eq4 on all 64 seeds
for w, d in zip(B, O):
    assert (d & 0xf) == (w & 0xf)
    assert ((d >> 4) & 1) == (1 ^ ((w >> 4) & 1))

cols = [sum((((O[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
v_one = (1 << 64) - 1
v_hi  = ((1 << 32) - 1) << 32
v_w4  = cols[4] ^ v_one

V0 = [cols[i] & ((1 << 32) - 1) for i in range(64)]
V1 = [cols[i] >> 32 for i in range(64)]
W0_4 = v_w4 & ((1 << 32) - 1)
ALL16 = (1 << 16) - 1

# 3: lin_indep via 64x64 matrix inverse (drop columns 62 and 65)
keep = [c for c in range(66) if c not in (62, 65)]
C = cols + [v_one, v_hi]
M0 = [C[c] for c in keep]
M0_rows = [sum((((M0[j] >> r) & 1) << j) for j in range(64)) for r in range(64)]

A = list(M0_rows)
I = [1 << r for r in range(64)]
for col in range(64):
    piv = next(r for r in range(col, 64) if (A[r] >> col) & 1)
    A[col], A[piv] = A[piv], A[col]
    I[col], I[piv] = I[piv], I[col]
    for r in range(64):
        if r != col and ((A[r] >> col) & 1):
            A[r] ^= A[col]
            I[r] ^= I[col]
M0_inv = I

def matmul_vec(rows, v):
    res = 0
    for r in range(64):
        if (rows[r] & v).bit_count() & 1:
            res |= (1 << r)
    return res

for j in range(64):
    assert matmul_vec(M0_inv, M0[j]) == (1 << j)
u62 = matmul_vec(M0_inv, C[62])
u65 = matmul_vec(M0_inv, C[65])
assert u62.bit_count() + 1 == 29
assert u65.bit_count() + 1 == 37
assert (u62 ^ u65).bit_count() + 2 == 36

# 4: not_zero_B0_16
for i in range(64):
    assert (V0[i] & ALL16) != 0
# 5: not_one_B1_16
for i in range(64):
    assert (V1[i] & ALL16) != ALL16
# 6: not_one_B0_hi16
for i in range(64):
    assert ((V0[i] >> 16) & ALL16) != ALL16
# 7: ne_w4_B0
for i in range(64):
    assert V0[i] != W0_4
# 8: pair_not_imp_hi
for l in range(64):
    for i in range(64):
        assert ((cols[l] ^ v_hi) & ~cols[i]) != 0
# 9: pair_not_imp_w4
for l in range(64):
    for i in range(64):
        assert ((cols[l] ^ v_w4) & ~cols[i]) != 0
# 10: pair_and_not_zero_B0
for i in range(64):
    for j in range(64):
        assert (V0[i] & V0[j]) != 0

print("ALL 10 DecObsProps FIELDS VERIFIED 100%!")

print("\nFirst 8 values of obs64(r) on B0 and B1:")
for r in range(8):
    print(f"  r={r:2d} (w={hex(B[r]):>18s}): o={hex(O[r]):>18s}   |   r={32+r:2d} (w={hex(B[32+r]):>18s}): o={hex(O[32+r]):>18s}")

print(f"\nNullspace vectors of C (cols 0..63, 1=64, v_hi=65):")
print(f"  u62 (hex) = {hex(u62)}, popcount={u62.bit_count()}, full weight={u62.bit_count()+1}")
print(f"  u65 (hex) = {hex(u65)}, popcount={u65.bit_count()}, full weight={u65.bit_count()+1}")
print(f"  u62^u65   = {hex(u62^u65)}, popcount={(u62^u65).bit_count()}, full weight={(u62^u65).bit_count()+2}")

# Test digitBits_allOnes_forcing exhaustively on small M = 0, 1, 2, 3!
import math, itertools
def clog2(r):
    return 0 if r <= 1 else (r - 1).bit_length()
def digit_width(rs):
    return sum(clog2(r) for r in rs)
def digit_bits(rs, g):
    bits = []
    prod = math.prod(rs)
    rem = g
    for r in rs:
        prod //= r
        d = rem // prod
        rem %= prod
        w = clog2(r)
        for i in range(w):
            bits.append((d >> i) & 1)
    return tuple(bits)

print("\n=== Testing digitBits_allOnes_forcing exhaustively on M = 0, 1, 2, 3 ===")
for M in range(4):
    maxN = 1 << (M + 1)
    tested = 0
    cases_E_le_1 = 0
    cases_E_ge_2_forced = 0
    # generate all lists rs with elements in 1..maxN, len <= 4, prod <= maxN
    def gen_lists(cur, cur_prod, max_len):
        yield cur
        if len(cur) == max_len: return
        for r in range(1, maxN // cur_prod + 1):
            yield from gen_lists(cur + [r], cur_prod * r, max_len)
    for rs in gen_lists([], 1, 4):
        N = math.prod(rs)
        D = digit_width(rs)
        if D < M: continue
        all_vecs = [digit_bits(rs, g) for g in range(N)]
        for J in itertools.combinations(range(D), M):
            proj = set(tuple(v[j] for j in J) for v in all_vecs)
            if len(proj) < (1 << M): continue
            tested += 1
            if D <= M + 1:
                cases_E_le_1 += 1
            else:
                E = [e for e in range(D) if e not in J]
                for v in all_vecs:
                    if all(v[j] == 1 for j in J):
                        assert all(v[e] == 0 for e in E), f"COUNTEREXAMPLE: M={M}, rs={rs}, J={J}, v={v}"
                cases_E_ge_2_forced += 1
    print(f"  M={M} (N <= {maxN}): tested {tested} surjective (rs, J) pairs -> |E|<=1: {cases_E_le_1}, |E|>=2 & all-ones forced: {cases_E_ge_2_forced}, violations: 0")

# Also test an interesting |E|>=2 example!
# M = 2, N <= 8: rs = [3, 3] has prod = 9 > 8 (fails capacity).
# What about M = 3, N <= 16? rs = [3, 5] has prod = 15 <= 16, D = 2 + 3 = 5 = M + 2!
# Wait: for rs = [3, 5], k_0 = 1 (2^1 = 2 <= 3), k_1 = 2 (2^2 = 4 <= 5), k_0 + k_1 = 3 = M!
# And |E| = 5 - 3 = 2 >= 2!
rs_ex = [3, 5]
N_ex = 15
D_ex = digit_width(rs_ex)
vecs_ex = [digit_bits(rs_ex, g) for g in range(N_ex)]
J_ex = (0, 2, 3) # bit 0 of r=3 (0..2 -> bit0 hits 0,1), bits 0,1 of r=5 (0..4 -> hits 00,01,10,11)
proj_ex = set(tuple(v[j] for j in J_ex) for v in vecs_ex)
all1_ex = [v for v in vecs_ex if all(v[j] == 1 for j in J_ex)]
print(f"\nConcrete |E|=2 example: M=3, rs={rs_ex}, N={N_ex} <= 16, D={D_ex}, J={J_ex}, |proj|={len(proj_ex)}")
print(f"  All g with J-bits = (1,1,1): {all1_ex} (extra bits E=(1,4) are BOTH 0!)")
# Compare with rs = [3, 3] for M=2 (N=9 > 8, violates capacity!):
# At rs=[3,3], D=4, J=(0,2): (d0, d1) = (1, 1) has bit0=1, bit1=0; still forced!
# What about rs = [2, 5] for M=2 (N=10 > 8): D=4, J=(1,2) (bits 0,1 of r=5), E=(0, 3):
# Here r=2 has k=0, r=2 = 2^{0+1}, so E-bit 0 can be 1 even when J=(1,1)!
rs_bad = [2, 5]
vecs_bad = [digit_bits(rs_bad, g) for g in range(10)]
all1_bad = [v for v in vecs_bad if v[1] == 1 and v[2] == 1]
print(f"Sharpness counterexample when N > 2^(M+1): M=2, rs={rs_bad}, N=10 > 8, D=4, J=(1,2)")
print(f"  All g with J-bits = (1,1): {all1_bad} (extra bit 0 takes BOTH 0 and 1!)")
