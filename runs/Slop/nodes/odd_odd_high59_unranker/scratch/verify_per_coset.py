#!/usr/bin/env python3
"""
Empirical verification & falsification for Per-Coset Fixed-Pivot Low-Weight Shifts Δ_L
+ 62-gate Gated 5-to-32 Demux + Strategy C Odd-Odd Bit-5 Normalization.
"""
import math
import random

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
MASK59 = (1 << 59) - 1
MASK58 = (1 << 58) - 1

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

def x_set_seed(s):
    s = (s ^ K_SILVER) & MASK64
    return mix64(s), mix64((s + K_GOLDEN) & MASK64)

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl(h, 28)
    return res, lo2, hi2

def sign_extend32_to_64(x32):
    x32 &= MASK32
    return (x32 | (MASK64 ^ MASK32)) if (x32 & (1 << 31)) else x32

def next_long_j_raw(lo, hi):
    r0, lo, hi = next64(lo, hi)
    r1, lo, hi = next64(lo, hi)
    hi32 = (r0 >> 32) & MASK32
    lo32 = (r1 >> 32) & MASK32
    val = (((sign_extend32_to_64(hi32) << 32) & MASK64) + sign_extend32_to_64(lo32)) & MASK64
    return val, lo, hi, r0, r1

def decoration_full(w, cx, cz):
    lo, hi = x_set_seed(w)
    a_raw, lo, hi, r0, r1 = next_long_j_raw(lo, hi)
    b_raw, lo, hi, r2, r3 = next_long_j_raw(lo, hi)
    a, b = a_raw | 1, b_raw | 1
    M = (16 * cx * a + 16 * cz * b) & MASK64
    return M ^ w, M, a, b, (r0, r1, r2, r3)

def decoration_seed(w, cx, cz):
    return decoration_full(w, cx, cz)[0]

# 1. All-32-coset empirical sweep at m in {6, 8, 10, 12} on 3 odd-odd chunks
print("=== 1. Full 32-Coset Sweep on Odd-Odd Chunks (m = 6, 8, 10, 12) ===")
chunks = [
    ("(1, 1)", 1, 1),
    ("(1, 2^64-1)", 1, MASK64),
    ("(3, 5)", 3, 5),
]
for cname, cx, cz in chunks:
    print(f"\nChunk {cname}:")
    for m in [6, 8, 10, 12]:
        N = 1 << m
        mask_m = N - 1
        num_odd = N >> 1
        global_bad_odd = bytearray(num_odd)
        global_bad_all = bytearray(N)
        max_c2_all = 0
        max_c2_cross = 0
        min_good_odd = num_odd
        min_good_wt3 = 10**9
        min_good_wt4 = 10**9
        total_min_nonpivot_bits = 0
        max_min_wt = 0
        # Precompute odd shifts by weight
        odd_wt_le3 = [d for d in range(1, N, 2) if bin(d).count("1") <= 3]
        odd_wt_le4 = [d for d in range(1, N, 2) if bin(d).count("1") <= 4]
        for L in range(32):
            fibers = {}
            for x in range(N):
                w = L + (x << 5)
                y = (decoration_seed(w, cx, cz) >> 5) & mask_m
                fibers.setdefault(y, []).append(x)
            c2_all = 0
            c2_cross = 0
            local_bad_odd = bytearray(num_odd)
            for xs in fibers.values():
                k = len(xs)
                if k >= 2:
                    c2_all += k * (k - 1) // 2
                    for i in range(k):
                        for j in range(i + 1, k):
                            d = xs[i] ^ xs[j]
                            global_bad_all[d] = 1
                            if d & 1:
                                c2_cross += 1
                                local_bad_odd[d >> 1] = 1
                                global_bad_odd[d >> 1] = 1
            max_c2_all = max(max_c2_all, c2_all)
            max_c2_cross = max(max_c2_cross, c2_cross)
            good_odd = num_odd - sum(local_bad_odd)
            min_good_odd = min(min_good_odd, good_odd)
            g_wt3 = sum(1 for d in odd_wt_le3 if local_bad_odd[d >> 1] == 0)
            g_wt4 = sum(1 for d in odd_wt_le4 if local_bad_odd[d >> 1] == 0)
            min_good_wt3 = min(min_good_wt3, g_wt3)
            min_good_wt4 = min(min_good_wt4, g_wt4)
            # Find minimum-weight valid odd shift for this coset
            best_wt = min(bin(d).count("1") for d in range(1, N, 2) if local_bad_odd[d >> 1] == 0)
            total_min_nonpivot_bits += (best_wt - 1)
            max_min_wt = max(max_min_wt, best_wt)
        global_good_all = (N - 1) - sum(global_bad_all[1:])
        global_good_odd = num_odd - sum(global_bad_odd)
        print(f"  m={m:2d}: global_good(all/odd)={global_good_all}/{global_good_odd}, "
              f"max_C2/2^m={max_c2_all/N:.3f}, max_C_cross/2^(m-1)={max_c2_cross/num_odd:.3f}, "
              f"min_good_odd/2^(m-1)={min_good_odd/num_odd:.4f}, "
              f"min_wt≤3={min_good_wt3}/{len(odd_wt_le3)}, min_wt≤4={min_good_wt4}/{len(odd_wt_le4)}, "
              f"sum(min_wt-1)={total_min_nonpivot_bits:2d} (max_wt={max_min_wt})")

# 2. Exact Simulation of the 62-Gate Gated 5-to-32 Demux + Per-Coset Shift Circuit!
print("\n=== 2. Exact Gate-Level Simulation of Gated 5-to-32 Demux + Per-Coset Shift Lifting ===")
def gated_demux_5(o_bits_5, s):
    """Exact gate-level simulation of recursive gatedDemux 5 using ONLY (AND, XOR)."""
    wires = [s & 1]
    gates = 0
    for d in range(5):
        b = o_bits_5[d] & 1
        new_wires = []
        for x in wires:
            x1 = x & b         # 1 AND gate
            x0 = x ^ x1        # 1 XOR gate
            gates += 2
            new_wires.append(x0)  # bit d == 0
            new_wires.append(x1)  # bit d == 1
        wires = new_wires
    # Check indexing: in this ordering, wire index has bit (4-d) = o[d] (MSB-first),
    # OR if we place x0 at 0..2^d-1 and x1 at 2^d..2^(d+1)-1, wire index = bitsToNat(o[0..4])!
    return wires, gates

def gated_demux_lsb(o_bits_5, s):
    """LSB-indexed gatedDemux 5: output wire L equals (s && (bitsToNat o_bits_5 == L))."""
    wires = [s & 1]
    gates = 0
    for d in range(5):
        b = o_bits_5[d] & 1
        lows = []
        highs = []
        for x in wires:
            x1 = x & b     # 1 AND gate
            x0 = x ^ x1    # 1 XOR gate
            gates += 2
            lows.append(x0)
            highs.append(x1)
        wires = lows + highs
    return wires, gates

# Verify gated_demux_lsb exhaustively on all 32 x 2 = 64 inputs!
for L in range(32):
    o_bits = [(L >> d) & 1 for d in range(5)]
    for s in [0, 1]:
        m_wires, g_demux = gated_demux_lsb(o_bits, s)
        assert g_demux == 62
        assert len(m_wires) == 32
        for idx in range(32):
            expected = s if idx == L else 0
            assert m_wires[idx] == expected, f"Mismatch at L={L}, s={s}, idx={idx}"
print("gatedDemux 5 exhaustive check: 64/64 inputs EXACT MATCH, exact gate count = 62 (31 AND + 31 XOR)")

def shift5(delta59):
    return (delta59 & MASK59) << 5

def per_coset_rep(deltas, w):
    L = w & 31
    return (w ^ shift5(deltas[L])) if ((w >> 5) & 1) else w

def per_coset_guess(deltas, w):
    return per_coset_rep(deltas, w) >> 6

def per_coset_pairs(deltas):
    pairs = []
    for L in range(32):
        for j in range(58):
            if (deltas[L] >> (j + 1)) & 1:
                pairs.append((L, j + 1))
    return pairs

def simulate_full_cHigh(deltas, mask5, o, g, par):
    # Step A: Strategy C bit-5 norm: s = o[5] ^ mask5 ^ par (1 or 3 gates)
    s = ((o >> 5) & 1) ^ par
    norm_gates = 1
    if mask5:
        s ^= 1
        norm_gates += 2  # const true + xor
    # Step B: gatedDemux 5 on (o[0..4], s) -> 62 gates
    o_bits5 = [(o >> d) & 1 for d in range(5)]
    m_wires, demux_gates = gated_demux_lsb(o_bits5, s)
    # Step C: Initialize 59 output wires: [s, g_0, ..., g_57]
    out_wires = [s] + [((g >> j) & 1) for j in range(58)]
    # Step D: Fold xorInto over per_coset_pairs(deltas) -> 1 XOR gate per pair
    pairs = per_coset_pairs(deltas)
    xor_gates = 0
    for (L, k) in pairs:
        out_wires[k] ^= m_wires[L]
        xor_gates += 1
    out59 = sum(bit << i for i, bit in enumerate(out_wires))
    total_overhead = norm_gates + demux_gates + xor_gates
    return out59, total_overhead, (norm_gates, demux_gates, xor_gates)

rng = random.Random(2026)
# Construct concrete test per-coset families:
# (a) wt <= 3 worst-case (every coset has weight 3 -> 64 pairs)
deltas_wt3_max = [1 | (1 << (1 + (2*L) % 58)) | (1 << (1 + (2*L + 1) % 58)) for L in range(32)]
# (b) wt <= 4 worst-case (every coset has weight 4 -> 96 pairs)
deltas_wt4_max = [1 | (1 << (1 + (3*L) % 58)) | (1 << (1 + (3*L + 1) % 58)) | (1 << (1 + (3*L + 2) % 58)) for L in range(32)]
# (c) mixed realistic (19 cosets wt 1, 12 cosets wt 2, 1 coset wt 3 -> 14 pairs)
deltas_realistic = [1 if L < 19 else (1 | (1 << (L - 18)) if L < 31 else (1 | (1 << 5) | (1 << 58))) for L in range(32)]
# (d) support in {0..8} random (up to 8 non-pivot bits per coset)
deltas_low9 = [((rng.getrandbits(9) | 1) & MASK59) for _ in range(32)]

edge_worlds = [0, 1, 15, 16, 31, 32, 33, 63, 64, (1 << 63) - 1, 1 << 63, MASK64 - 1, MASK64]
test_worlds = edge_worlds + [rng.getrandbits(64) for _ in range(200)]

for name, deltas in [
    ("realistic (19 wt1, 12 wt2, 1 wt3)", deltas_realistic),
    ("wt <= 3 worst-case (all 32 wt3)", deltas_wt3_max),
    ("wt <= 4 worst-case (all 32 wt4)", deltas_wt4_max),
    ("support in {0..8} (random low9)", deltas_low9),
]:
    for cx, cz in [(1, 1), (1, 3), (1, MASK64)]:
        mask5 = 1 ^ ((cx >> 1) & 1) ^ ((cz >> 1) & 1)
        for w in test_worlds:
            L = w & 31
            w_pair = w ^ shift5(deltas[L])
            g = per_coset_guess(deltas, w)
            assert 0 <= g < (1 << 58)
            assert g == per_coset_guess(deltas, w_pair)  # involution invariance
            D, _, _, _, (_, r1, _, r3) = decoration_full(w, cx, cz)
            par = ((r1 >> 33) & 1) ^ ((r3 >> 33) & 1)
            out59, ovh, (ng, dg, xg) = simulate_full_cHigh(deltas, mask5, D, g, par)
            assert out59 == (w >> 5)
    p_len = len(per_coset_pairs(deltas))
    print(f"  {name:35s}: pairs={p_len:3d}, overhead(mask5=0/1)={62+p_len+1:3d}/{62+p_len+3:3d}, "
          f"cPar budget={4096-(62+p_len+1):4d}/{4096-(62+p_len+3):4d} [ALL OK]")

# 3. Exact 64-bit Theoretical Table for Per-Coset Fixed-Pivot Shifts (m=59, C=32)
print("\n=== 3. Exact 64-Bit Counting Table for Per-Coset Fixed-Pivot Shifts (m=59, C=32) ===")
p_fail_one = 1.0 - math.exp(-0.5)
for label, pool, max_pairs in [
    ("Per-coset wt ≤ 2 odd shifts", 1 + 58, 32),
    ("Per-coset wt ≤ 3 odd shifts", 1 + 58 + math.comb(58, 2), 64),
    ("Per-coset wt ≤ 4 odd shifts", 1 + 58 + math.comb(58, 2) + math.comb(58, 3), 96),
    ("Per-coset support in {0..8}", 1 << 8, 256),
    ("Per-coset unrestricted odd", 1 << 58, 1856),
]:
    exp_per_coset = pool * math.exp(-0.5)
    log2_fail_one_coset = pool * math.log2(p_fail_one)
    log2_fail_all_131 = 131.0 + log2_fail_one_coset
    ovh_max = 62 + max_pairs + 3
    print(f"  {label:30s}: pool={pool:10.3e}, E[good/coset]={exp_per_coset:10.3e}, "
          f"log2(2^131*P_fail)={log2_fail_all_131:+9.1f}, max_ovh={ovh_max:4d}, cPar_budget={4096-ovh_max:4d}")
