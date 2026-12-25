#!/usr/bin/env python3
"""
Check the exact matrix V and V^{-1} on W_64, and compute minimum Hamming weight of
((v_a & v_b) ^ T) * V^{-1} over ALL 2016 pairs (a, b)!
Also check if W_64 + W_extra covers EVERY SINGLE CASE of the entire proof!
"""
from verify_dec import decorationSeed

W_bot = [k for k in range(32)]
W_top = [0xffffffffffffffe0 | k for k in range(32)]
W_64 = W_bot + W_top
O_64 = [decorationSeed(w, 1, 1) for w in W_64]

# V[i] = 64-bit truth vector of obs bit i on W_64 (row i of V)
V = [0] * 64
for s, o in enumerate(O_64):
    for i in range(64):
        if (o >> i) & 1:
            V[i] |= (1 << s)

ALL1 = (1 << 64) - 1
T_VEC = ((1 << 32) - 1) << 32

# Compute V_inv such that for every x (64-bit row vector),
# sum_{i : x_i = 1} V[i] = y  <==>  sum_{s : y_s = 1} V_inv[s] = x !!
# That is: V_inv[s] (row s of V^{-1}) satisfies:
# for all i in 0..63: (XOR over s where V[i]_s = 1 of V_inv[s]) == (1 << i) !
# Compute via Gauss-Jordan on [V | I]:
aug = [(V[i], 1 << i) for i in range(64)]
for col in range(64):
    # find pivot with bit `col` set
    piv = None
    for r in range(col, 64):
        if (aug[r][0] >> col) & 1:
            piv = r
            break
    assert piv is not None, f"Singular at col {col}!"
    aug[col], aug[piv] = aug[piv], aug[col]
    for r in range(64):
        if r != col and ((aug[r][0] >> col) & 1):
            aug[r] = (aug[r][0] ^ aug[col][0], aug[r][1] ^ aug[col][1])

V_inv = [aug[s][1] for s in range(64)]

# Verify: mul(y, V_inv) := XOR over s where (y >> s) & 1 of V_inv[s]
def mul_Vinv(y):
    acc = 0
    for s in range(64):
        if (y >> s) & 1:
            acc ^= V_inv[s]
    return acc

for i in range(64):
    assert mul_Vinv(V[i]) == (1 << i), f"Inverse check failed at row {i}"
print("V * V_inv == I_64 VERIFIED EXACTLY!")

# Check weights of T, T^1, 1:
for name, vec in [("T", T_VEC), ("T^1", T_VEC ^ ALL1), ("1", ALL1)]:
    x = mul_Vinv(vec)
    print(f"  {name} * V_inv = {hex(x)}, popcount = {x.bit_count()}")

# Check min weight of ((V[a] & V[b]) ^ T) * V_inv and ((V[a] & V[b]) ^ T ^ 1) * V_inv over all a < b!
T_inv = mul_Vinv(T_VEC)
T1_inv = mul_Vinv(T_VEC ^ ALL1)
min_w_T = 65
min_w_T1 = 65
for a in range(64):
    for b in range(a + 1, 64):
        ab_inv = mul_Vinv(V[a] & V[b])
        wT = (ab_inv ^ T_inv).bit_count()
        wT1 = (ab_inv ^ T1_inv).bit_count()
        if wT < min_w_T: min_w_T = wT
        if wT1 < min_w_T1: min_w_T1 = wT1
print(f"Min popcount of ((V[a] & V[b]) ^ T) * V_inv over all 2016 pairs: {min_w_T}")
print(f"Min popcount of ((V[a] & V[b]) ^ ~T) * V_inv over all 2016 pairs: {min_w_T1}")

# Wait! Even cooler: for each pair (a, b), to show popcount(((V[a] & V[b]) ^ T) * V_inv) >= 3,
# we only need THREE columns of V_inv (i.e. three witness indices c1, c2, c3 in Fin 64)
# where bit c_k of ((V[a] & V[b]) ^ T) * V_inv is 1!
# Wait: computing dot product (y & col_k).popcount() % 2 is just gf2InnerProduct!
# How fast is computing ALL 64 bits? With 2016 pairs, if we just want to show
# ((V[a] & V[b]) ^ T) != V[c] ^ V[d] for all a, b, c, d:
# Even simpler: check how many bits we need from V_inv!
# Actually if we transpose V_inv into columns W_col[c] (so bit c of mul_Vinv(y) is parity(y & W_col[c])),
# then for each pair (a, b), finding THREE distinct indices c1, c2, c3 with parity(((V[a]&V[b])^T) & W_col[c_k]) == 1
# takes ONLY 3 dot products per pair = 6,048 dot products total!!
W_col = [0] * 64
for c in range(64):
    for s in range(64):
        if (V_inv[s] >> c) & 1:
            W_col[c] |= (1 << s)

# Check that W_col[c] has parity(V[i] & W_col[c]) == (i == c)!
for i in range(64):
    for c in range(64):
        assert (V[i] & W_col[c]).bit_count() % 2 == (1 if i == c else 0)
print("Dual basis W_col[0..63] verified: <V[i], W_col[c]> = delta_{i,c}!")

# EVEN BETTER! Can a SMALL subset of dual basis vectors (say just 12 dual vectors W_col[0..11]!)
# already have weight >= 3 for EVERY SINGLE pair (a, b)?! Let's check!!
for k in range(3, 30):
    ok = True
    for a in range(64):
        for b in range(a + 1, 64):
            y = (V[a] & V[b]) ^ T_VEC
            cnt = sum((y & W_col[c]).bit_count() & 1 for c in range(k))
            if cnt < 3:
                ok = False
                break
        if not ok:
            break
    if ok:
        print(f"ONLY THE FIRST {k} DUAL VECTORS W_col[0..{k-1}] ALREADY GIVE WEIGHT >= 3 FOR ALL 2016 PAIRS (a, b)!!")
        break
