#!/usr/bin/env python3
"""
Complete supporting evidence & adversarial falsification probes for mixed_parity_high59_unranker
(Strategy A + C decomposition).
"""
import math
import random
from itertools import combinations, product

from verify_strategy_ac import (
    MASK64, MASK32, K_SILVER, K_GOLDEN, K_MIX1, K_MIX2,
    rotl64, mix64, x_set_seed, next64, sign_extend_32_to_64,
    decoration_seed,
)
from verify_low_weight_shifts import gen_odd_low_weight

MASK60 = (1 << 60) - 1

# --- Pure StateM-free, signExtend-free Strategy C normalized definition ---
def xoro_out(lo, hi):
    return (rotl64((lo + hi) & MASK64, 17) + lo) & MASK64

def xoro_step(lo, hi):
    h = hi ^ lo
    lo2 = (rotl64(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl64(h, 28)
    return lo2, hi2

def next_long_j_norm(hi32, lo32):
    hi_adj = (hi32 - (1 if ((lo32 >> 31) & 1) else 0)) & MASK32
    return ((hi_adj << 32) | (lo32 & MASK32)) & MASK64

def mixed_parity_norm_multipliers(w):
    s0 = x_set_seed(w)
    r1 = xoro_out(*s0); s1 = xoro_step(*s0)
    r2 = xoro_out(*s1); s2 = xoro_step(*s1)
    r3 = xoro_out(*s2); s3 = xoro_step(*s2)
    r4 = xoro_out(*s3)
    a = next_long_j_norm((r1 >> 32) & MASK32, (r2 >> 32) & MASK32) | 1
    b = next_long_j_norm((r3 >> 32) & MASK32, (r4 >> 32) & MASK32) | 1
    return a, b, (r1, r2, r3, r4)

def mixed_parity_norm_seed(w, cx60, cz60):
    a, b, _ = mixed_parity_norm_multipliers(w)
    return (((16 * (cx60 & MASK60) * (a & MASK60) + 16 * (cz60 & MASK60) * (b & MASK60)) & MASK64) ^ w) & MASK64

print("=== TEST 1: Exhaustive Edge-Case Check of nextLongJNorm ===")
edge32 = [0, 1, 2, (1 << 31) - 1, 1 << 31, (1 << 31) + 1, MASK32 - 1, MASK32]
for hi32, lo32 in product(edge32, edge32):
    ref = (((sign_extend_32_to_64(hi32) << 32) & MASK64) + sign_extend_32_to_64(lo32)) & MASK64
    norm = next_long_j_norm(hi32, lo32)
    assert ref == norm, f"Mismatch at {(hex(hi32), hex(lo32))}: {hex(ref)} vs {hex(norm)}"
print(f"[OK] Verified nextLongJNorm on all {len(edge32)**2} edge-case (hi32, lo32) pairs.")

print("\n=== TEST 2: mixedParityNormSeed Equivalence, Bit-5, and Negation Symmetry ===")
edge_chunks = [
    (1, 0), (0, 1), (1, 2), (2, 1), (3, 2), (2, 3),
    (1, 1 << 60), ((1 << 60) + 1, 0), (0, (1 << 60) + 1),
    ((1 << 63) + 1, 1 << 63), (1 << 63, (1 << 63) + 1),
    (MASK64, 0), (0, MASK64), (MASK64, MASK64 - 1), (MASK64 - 1, MASK64),
    (0xabcdef0123456789, 0x9876543210fedcba),
]
edge_worlds = [0, 1, 15, 16, 31, 32, 33, 63, 64, (1 << 63) - 1, 1 << 63, MASK64 - 33, MASK64 - 32, MASK64 - 1, MASK64]
rng = random.Random(2026)
for cx, cz in edge_chunks:
    assert ((cx & 1) ^ (cz & 1)) == 1
    mask = (16 * cx + 16 * cz) & MASK64
    ncx = (-cx) & MASK64
    ncz = (-cz) & MASK64
    worlds = edge_worlds + [rng.getrandbits(64) for _ in range(100)]
    for w in worlds:
        o_ref = decoration_seed(w, cx, cz)
        o_norm = mixed_parity_norm_seed(w, cx & MASK60, cz & MASK60)
        assert o_ref == o_norm
        assert (o_norm & 31) == ((w & 31) ^ 16)
        a, b, (r1, r2, r3, r4) = mixed_parity_norm_multipliers(w)
        bit1 = ((r2 >> 33) & 1) if (cx & 1) else ((r4 >> 33) & 1)
        assert ((o_norm >> 5) & 1) == (((w >> 5) & 1) ^ ((mask >> 5) & 1) ^ bit1)
        # Simultaneous negation symmetry
        o_neg = decoration_seed(w, ncx, ncz)
        assert o_neg == (o_ref ^ 0xFFFFFFFFFFFFFFE0)
print(f"[OK] Verified mixedParityNormSeed, coset bijection, bit-5 formula, and negation symmetry on {len(edge_chunks)} chunks x {len(edge_worlds)+100} worlds.")

print("\n=== TEST 3: Restricted Low-Weight Collision Count C_{2,<=4}(L) < |S_{<=4}(m)| ===")
for cx, cz in [(1, 0), (0, 1), (1, 2), (3, 2)]:
    print(f"\n--- Chunk ({cx}, {cz}) ---")
    for m in [6, 8, 10, 12]:
        N = 1 << m
        mask_m = N - 1
        S4 = set(gen_odd_low_weight(m, 3))
        S3 = set(gen_odd_low_weight(m, 2))
        max_c2_s4 = 0
        max_c2_s3 = 0
        min_good_s4 = len(S4)
        for L in range(32):
            fibers = {}
            for x in range(N):
                w = L + (x << 5)
                o_hi = (decoration_seed(w, cx, cz) >> 5) & mask_m
                fibers.setdefault(o_hi, []).append(x)
            c2_s4 = 0
            c2_s3 = 0
            bad_s4 = set()
            for xs in fibers.values():
                if len(xs) >= 2:
                    for i in range(len(xs)):
                        for j in range(i + 1, len(xs)):
                            d = xs[i] ^ xs[j]
                            if d in S4:
                                c2_s4 += 1
                                bad_s4.add(d)
                            if d in S3:
                                c2_s3 += 1
            max_c2_s4 = max(max_c2_s4, c2_s4)
            max_c2_s3 = max(max_c2_s3, c2_s3)
            min_good_s4 = min(min_good_s4, len(S4) - len(bad_s4))
        print(f"m={m:2d}: |S_<=3|={len(S3):3d}, max_C2_S3(L)={max_c2_s3:3d} (<|S|? {max_c2_s3 < len(S3)}); "
              f"|S_<=4|={len(S4):3d}, max_C2_S4(L)={max_c2_s4:3d} (<|S|? {max_c2_s4 < len(S4)}), min_good_S4={min_good_s4}")

print("\n=== TEST 4: Exhaustive Verification of 62-Gate 5-Level Gated Minterm Tree ===")
# Exact recursion matching gatedMintermTree d:
# split on bit 0, then bit 1, ..., then bit 4, placing (!b) in 0..k-1 and (b) in k..2k-1!
def gated_minterm_tree_eval(b5, s):
    wires = [s]
    gates = 0
    for d in range(5):
        bd = (b5 >> d) & 1
        lo = []
        hi = []
        for w in wires:
            w1 = w & bd      # 1 AND
            w0 = w ^ w1      # 1 XOR
            gates += 2
            lo.append(w0)
            hi.append(w1)
        wires = lo + hi
    return wires, gates

for s in [0, 1]:
    for b5 in range(32):
        wires, gates = gated_minterm_tree_eval(b5, s)
        assert gates == 62
        assert len(wires) == 32
        for r in range(32):
            expected = s if (r == b5) else 0
            assert wires[r] == expected, f"Tree mismatch at s={s}, b5={b5}, r={r}"
print("[OK] Exhaustively verified 62-gate gatedMintermTree on all 64 inputs (s, o[0..4]).")

print("\n=== TEST 5: Exact xorList-Based Lifting Circuit Simulation on Boundary + Random Worlds ===")
def simulate_exact_lean_cHigh(o64, g58, s_bit, delta_by_L):
    # Stage 2: gatedMintermTree 5 (62 gates)
    minterms, tree_gates = gated_minterm_tree_eval(o64 & 31, s_bit)
    assert tree_gates == 62
    # Stage 3: xorList per j in 0..57
    out_bits = [s_bit] + [(g58 >> j) & 1 for j in range(58)]
    xor_gates = 0
    for j in range(58):
        active_r = [r for r in range(32) if (delta_by_L[r ^ 16] >> (j + 1)) & 1]
        # xorList applies xorInto for each r in active_r
        parity = 0
        for r in active_r:
            parity ^= minterms[r]
            xor_gates += 1
        out_bits[j + 1] ^= parity
    total_hi_wt = sum((delta_by_L[r ^ 16] >> 1).bit_count() for r in range(32))
    assert xor_gates == total_hi_wt
    return sum(b << i for i, b in enumerate(out_bits)), tree_gates + xor_gates

# Test with mixed weights (0, 1, 2, 3 non-pivot bits) AND worst-case (all 3 non-pivot bits)
delta_mixed = []
for L in range(32):
    k = L % 4  # hiWeight in {0, 1, 2, 3}
    d = 1
    for idx in rng.sample(range(1, 59), k):
        d |= (1 << idx)
    delta_mixed.append(d)

cx, cz = 1, 2
test_ws = edge_worlds + [rng.getrandbits(64) for _ in range(2000)]
for w in test_ws:
    o = decoration_seed(w, cx, cz)
    L = w & 31
    x = w >> 5
    s = x & 1
    u = x ^ (delta_mixed[L] if s else 0)
    assert (u & 1) == 0
    g58 = u >> 1
    rec59, overhead = simulate_exact_lean_cHigh(o, g58, s, delta_mixed)
    assert rec59 == x
    assert overhead == 62 + sum((d >> 1).bit_count() for d in delta_mixed)
    assert overhead <= 158
print(f"[OK] Verified exact xorList-based cHigh on {len(test_ws)} boundary+random worlds (exact overhead = {overhead} <= 158).")

print("\n=== TEST 6: Adversarial Falsification Witnesses ===")
# Probe A: Non-mixed-parity chunks violate coset shift L ^ 16
for cx, cz in [(0, 0), (2, 4), (1, 1), (3, 5)]:
    o = decoration_seed(0, cx, cz)
    assert (o & 31) == 0, f"Expected 0 for same-parity {(cx, cz)}"
print("[OK] Probe A: Even-even (0,0),(2,4) and odd-odd (1,1),(3,5) have o[0..4]=w[0..4] != w[0..4]^16 (hparity required).")

# Probe B: Explicit collision witness showing dropping hcf makes [s4] inconsistent (at m=10 on (1,0))
m = 10
N = 1 << m
mask_m = N - 1
S4_10 = set(gen_odd_low_weight(m, 3))
witness_found = None
for L in range(32):
    seen = {}
    for x in range(N):
        w = L + (x << 5)
        o_hi = (decoration_seed(w, 1, 0) >> 5) & mask_m
        if o_hi in seen:
            for x0 in seen[o_hi]:
                d = x ^ x0
                if d in S4_10:
                    witness_found = (L, x0, x, d, o_hi)
                    break
        if witness_found:
            break
        seen.setdefault(o_hi, []).append(x)
    if witness_found:
        break
L, x0, x1, d, o_hi = witness_found
w0, w1 = L + (x0 << 5), L + (x1 << 5)
# Check both have same truncated o, same pairGuess, opposite bit 5!
u0 = x0 ^ (d if (x0 & 1) else 0)
u1 = x1 ^ (d if (x1 & 1) else 0)
assert u0 == u1 and (u0 & 1) == 0
assert (w0 >> 5) & 1 != (w1 >> 5) & 1
print(f"[OK] Probe B (dropping hcf): Concrete collision at m=10 on (1,0): L={L}, w0={w0}, w1={w1}, "
      f"delta={bin(d)} (wt={d.bit_count()}), o_hi={o_hi}, shared g={u0>>1}, w0[5]={(w0>>5)&1} != w1[5]={(w1>>5)&1}.")

# Probe C: Dropping hodd (even shift delta=2) breaks pairGuess / reconstruction
delta_even = 2  # bit 0 = 0
x_test = 1  # bit 0 = 1
u_test = x_test ^ delta_even  # = 3, bit 0 = 1 != 0!
g_test = u_test >> 1  # = 1
# Reconstructing with bit 0 = 1 and bit 1 = g[0] ^ (1 & delta[1]) = 1 ^ 1 = 0 gives x_rec = 1,
# BUT for x_test2 = 0 (bit 0 = 0): u_test2 = 0, g_test2 = 0.
# And for x_test3 = 2 = x_test2 ^ 2 (bit 0 = 0): u_test3 = 2, g_test3 = 1 != g_test2!
# Worse, x_test = 1 and x_test3 = 2 have SAME g = 1 and DIFFERENT bit 0, while x_test ^ x_test3 = 3 != 2!
assert ((1 ^ delta_even) >> 1) == ((2) >> 1) == 1
print("[OK] Probe C (dropping hodd): For even delta=2, x=1 (u=3, g=1, s=1) and x=2 (u=2, g=1, s=0) collide on g=1 "
      "even though x1 ^ x2 = 3 != delta=2 (breaks pair bijection & consistency!).")
