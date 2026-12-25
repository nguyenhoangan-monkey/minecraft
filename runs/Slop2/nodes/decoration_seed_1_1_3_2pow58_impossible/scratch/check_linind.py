#!/usr/bin/env python3
"""
Check linear independence (rank over GF(2)) of obs bits on W_64 = W_bot U W_top,
and check ALL 31 canonical 3-gate GF(2) functions!
"""
from verify_dec import decorationSeed

W_bot = [k for k in range(32)]
W_top = [0xffffffffffffffe0 | k for k in range(32)]
W_64 = W_bot + W_top
O_64 = [decorationSeed(w, 1, 1) for w in W_64]

# Build v[i] = 64-bit truth vector of o_i on W_64 (bit s is (O_64[s] >> i) & 1)
v = [0] * 64
for s, o in enumerate(O_64):
    for i in range(64):
        if (o >> i) & 1:
            v[i] |= (1 << s)

ALL1 = (1 << 64) - 1
T_VEC = ((1 << 32) - 1) << 32  # 0 on W_bot (bits 0..31), 1 on W_top (bits 32..63)

# Gaussian elimination over GF(2) on the 64 rows v[0..63]
def gf2_rank_and_kernel(rows):
    n = len(rows)
    # Track linear combination of original rows for each row
    mat = [(rows[i], 1 << i) for i in range(n)]
    pivots = {}
    kernel = []
    for val, comb in mat:
        while val:
            b = val.bit_length() - 1
            if b in pivots:
                pval, pcomb = pivots[b]
                val ^= pval
                comb ^= pcomb
            else:
                pivots[b] = (val, comb)
                break
        else:
            kernel.append(comb)
    return len(pivots), pivots, kernel

rank, pivots, kernel = gf2_rank_and_kernel(v)
print(f"Rank of v[0..63] on W_64: {rank} / 64")
print(f"Kernel dimension: {len(kernel)}")
for k in kernel:
    print(f"  Kernel vector popcount = {k.bit_count()}, mask = {hex(k)}")

def solve_gf2(pivots, target):
    val = target
    comb = 0
    while val:
        b = val.bit_length() - 1
        if b in pivots:
            pval, pcomb = pivots[b]
            val ^= pval
            comb ^= pcomb
        else:
            return None
    return comb

for name, tgt in [("T", T_VEC), ("T^1", T_VEC ^ ALL1), ("1", ALL1)]:
    sol = solve_gf2(pivots, tgt)
    if sol is None:
        print(f"Target {name}: NOT in span of v[0..63]!! (INSTANT PROOF for ALL arities!)")
    else:
        # Check minimum popcount over sol + kernel
        min_w = min((sol ^ k).bit_count() for k in [0] + kernel)
        # Wait: all subsets of kernel
        from itertools import product
        min_w = 65
        for bits in product([0, 1], repeat=len(kernel)):
            c = sol
            for bit, kv in zip(bits, kernel):
                if bit:
                    c ^= kv
            min_w = min(min_w, c.bit_count())
        print(f"Target {name}: IN span, min weight over affine coset = {min_w}")

# Now check ALL 3-variable conditions on W_top and W_bot!
# Specifically, for (x0 & x1) ^ x2 ^ x3 = T:
# On W_top (bits 32..63): x0 = 0 => x2 ^ x3 = 1  (i.e. (~x0_top) & ~(x2_top ^ x3_top) == 0)
# On W_bot (bits 0..31):  x0 = 0 => x2 ^ x3 = 0  (i.e. (~x0_bot) & (x2_bot ^ x3_bot) == 0)
# Combined on W_64: (~v[a]) & (v[c] ^ v[d] ^ T) == 0 !!
v_top = [x >> 32 for x in v]
v_bot = [x & ((1 << 32) - 1) for x in v]
M32 = (1 << 32) - 1

bad_3var_top = []
bad_3var_64 = []
for a in range(64):
    na_top = (~v_top[a]) & M32
    na_64 = (~v[a]) & ALL1
    for c in range(64):
        for d in range(c + 1, 64):
            if c == a or d == a:
                continue
            # Check on W_top: (~v_top[a]) & ~(v_top[c] ^ v_top[d]) == 0
            if (na_top & (~(v_top[c] ^ v_top[d]) & M32)) == 0:
                bad_3var_top.append((a, c, d))
            if (na_64 & (v[c] ^ v[d] ^ T_VEC)) == 0:
                bad_3var_64.append((a, c, d))

print(f"Triples (a, c, d) with (o_a=0 => o_c^o_d=1) on W_top (32 seeds): {len(bad_3var_top)} -> {bad_3var_top[:5]}")
print(f"Triples (a, c, d) with (o_a=0 => o_c^o_d=T) on W_64 (64 seeds): {len(bad_3var_64)} -> {bad_3var_64[:5]}")

# Also check ALL 3-variable implications on W_64:
# Wait: what about (x0 = 1 => x2 ^ x3 = T) or (x0 = 0 => x2 ^ x3 = T ^ 1)?
bad_3var_any = 0
for a in range(64):
    for pol_a in (0, 1):
        mask_a = v[a] if pol_a else ((~v[a]) & ALL1)
        for c in range(64):
            for d in range(c + 1, 64):
                if c == a or d == a:
                    continue
                for tgt in (T_VEC, T_VEC ^ ALL1, 0, ALL1):
                    if (mask_a & (v[c] ^ v[d] ^ tgt)) == 0:
                        bad_3var_any += 1
print(f"ANY 3-var implication (o_a=pol => o_c^o_d in {{T, ~T, 0, 1}}) on W_64: {bad_3var_any}")
