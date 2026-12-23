#!/usr/bin/env python3
"""
Verify low-weight per-coset odd shifts (wt <= 2, 3, 4) and exact 158-gate LUTCircuit lifting
(62-gate 5-level gated minterm tree + <= 96-gate sparse xorInto layer).
"""
import math
import random
from itertools import combinations

from verify_strategy_ac import decoration_seed, MASK64

def gen_odd_low_weight(m, max_hi_wt):
    """All odd m-bit shifts (bit 0 = 1) with at most max_hi_wt set bits in 1..m-1."""
    res = [1]
    for w in range(1, min(max_hi_wt, m - 1) + 1):
        for idxs in combinations(range(1, m), w):
            val = 1
            for idx in idxs:
                val |= (1 << idx)
            res.append(val)
    return res

print("=== 1. Candidate Counts & Theoretical Failure Probabilities at m = 59 ===")
q = 1.0 - math.exp(-0.5)  # prob a single odd shift has >= 1 collision in one coset
for max_wt in [2, 3, 4, 5]:
    hi_wt = max_wt - 1
    cands = sum(math.comb(58, k) for k in range(hi_wt + 1))
    # log10(32 * q^cands)
    log10_fail_32 = math.log10(32) + cands * math.log10(q)
    # log10(2^127 * 32 * q^cands) union-bounded over all 2^127 mixed-parity chunks
    log10_fail_all = 127 * math.log10(2) + log10_fail_32
    overhead = 62 + 32 * hi_wt
    rem = 4094 - overhead
    print(f"wt <= {max_wt} (hi_wt <= {hi_wt}): cands/coset = {cands:7d}, "
          f"overhead = {overhead:3d}g, cSel budget = {rem:4d}g, "
          f"log10(fail_32) = {log10_fail_32:9.1f}, log10(fail_all_chunks) = {log10_fail_all:9.1f}")

print("\n=== 2. Reduced-Width Empirical Check of Low-Weight Odd Shifts (wt <= 2, 3, 4) ===")
for cx, cz in [(1, 0), (0, 1), (1, 2), (3, 2), ((1 << 60) + 1, 0), (MASK64, 0)]:
    print(f"\n--- Chunk ({hex(cx)}, {hex(cz)}) ---")
    for m in [6, 8, 10, 12]:
        N = 1 << m
        mask_m = N - 1
        cands_by_wt = {w: gen_odd_low_weight(m, w - 1) for w in [2, 3, 4]}
        min_good = {w: 10**9 for w in [2, 3, 4]}
        min_needed_hi_wt = 0
        for L in range(32):
            fibers = {}
            for x in range(N):
                w = L + (x << 5)
                o_hi = (decoration_seed(w, cx, cz) >> 5) & mask_m
                fibers.setdefault(o_hi, []).append(x)
            bad_odd = set()
            for xs in fibers.values():
                if len(xs) >= 2:
                    for i in range(len(xs)):
                        for j in range(i + 1, len(xs)):
                            d = xs[i] ^ xs[j]
                            if d & 1:
                                bad_odd.add(d)
            for wt in [2, 3, 4]:
                good = sum(1 for d in cands_by_wt[wt] if d not in bad_odd)
                min_good[wt] = min(min_good[wt], good)
            # Smallest hi_wt that has a valid shift in coset L
            found_wt = None
            for wt in [1, 2, 3, 4]:
                if any(d not in bad_odd for d in gen_odd_low_weight(m, wt - 1)):
                    found_wt = wt - 1
                    break
            min_needed_hi_wt = max(min_needed_hi_wt, found_wt if found_wt is not None else 99)
        print(f"m={m:2d}: min_good(wt<=2)={min_good[2]:3d}/{len(cands_by_wt[2]):3d}, "
              f"min_good(wt<=3)={min_good[3]:4d}/{len(cands_by_wt[3]):4d}, "
              f"min_good(wt<=4)={min_good[4]:4d}/{len(cands_by_wt[4]):4d}, "
              f"max_min_hi_wt_needed={min_needed_hi_wt}")

print("\n=== 3. Exact Gate-Level Simulation of the 158-Gate Sparse Per-Coset Lifting Circuit ===")
def simulate_sparse_lut_circuit(o64, g58, s_bit, delta_by_L):
    """
    Exact GF(2) gate-level simulation of the sparse per-coset lifting circuit for
    delta_by_L : dict/list mapping L in 0..31 to 59-bit odd shift with popcount <= 4.
    Counts every AND and XOR gate explicitly (wiring = 0 gates).
    """
    gates = 0
    # Stage 2: 5-level gated minterm tree computing m[r] = s_bit & [o[0..4] == r]
    # Process bit 4 down to bit 0 so index r equals o[0..4] in standard binary!
    wires = [s_bit]
    for d in range(5):
        bit_pos = 4 - d
        ob = (o64 >> bit_pos) & 1
        nxt = []
        for w in wires:
            w1 = w & ob       # 1 AND gate
            w0 = w ^ w1       # 1 XOR gate
            gates += 2
            nxt.append(w0)
            nxt.append(w1)
        wires = nxt
    assert len(wires) == 32
    assert gates == 62

    # Check exact minterm invariant
    o_low5 = o64 & 31
    for r in range(32):
        assert wires[r] == (s_bit if r == o_low5 else 0)

    # Stage 3: Sparse xorInto layer over (r, j) where (delta_by_L[r ^ 16] >> (j+1)) & 1 == 1
    out_bits = [s_bit] + [(g58 >> j) & 1 for j in range(58)]
    xor_gates = 0
    for r in range(32):
        L = r ^ 16  # mixed-parity coset relation: w[0..4] = o[0..4] ^ 16
        delta = delta_by_L[L]
        assert (delta & 1) == 1
        for j in range(58):
            if (delta >> (j + 1)) & 1:
                out_bits[j + 1] ^= wires[r]  # 1 XOR gate (xorInto)
                xor_gates += 1
    gates += xor_gates
    out59 = sum((b << i) for i, b in enumerate(out_bits))
    return out59, gates, xor_gates

rng = random.Random(12345)
# Build 32 worst-case weight-4 odd shifts (3 high bits each -> exact 96 XOR gates)
delta_wt4 = []
for L in range(32):
    idxs = rng.sample(range(1, 59), 3)
    d = 1
    for idx in idxs:
        d |= (1 << idx)
    delta_wt4.append(d)

cx, cz = 1, 0
for trial in range(1000):
    w = rng.getrandbits(64)
    o = decoration_seed(w, cx, cz)
    L = w & 31
    x = w >> 5
    s = x & 1
    u = x ^ (delta_wt4[L] if s else 0)
    assert (u & 1) == 0
    g58 = u >> 1
    rec59, total_gates, xor_gates = simulate_sparse_lut_circuit(o, g58, s, delta_wt4)
    assert rec59 == x, f"Mismatch at trial {trial}: {rec59} != {x}"
    assert xor_gates == 96
    assert total_gates == 158
print("[OK] Exact gate-level simulation verified 1000/1000 worlds at 64-bit width: 62 tree + 96 XOR = 158 gates exactly!")
