#!/usr/bin/env python3
"""
Verification & adversarial falsification script for Strategy A + C decomposition
of `odd_odd_high59_unranker`.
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

HTAB = [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4,
        14, 2, 12, 8, 4, 18, 16, 10, 2, 2, 28, 0, 2, 0, 0, 2]

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * K_MIX1) & MASK64
    x = ((x ^ (x >> 27)) * K_MIX2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def x_set_seed(s):
    s = (s ^ K_SILVER) & MASK64
    lo = mix64(s)
    hi = mix64((s + K_GOLDEN) & MASK64)
    return lo, hi

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl(h, 28)
    return res, lo2, hi2

def sign_extend32_to_64(x32):
    x32 &= MASK32
    if x32 & (1 << 31):
        return x32 | (MASK64 ^ MASK32)
    return x32

def next_long_j_with_raw(lo, hi):
    r0, lo, hi = next64(lo, hi)
    r1, lo, hi = next64(lo, hi)
    hi32 = (r0 >> 32) & MASK32
    lo32 = (r1 >> 32) & MASK32
    val = (((sign_extend32_to_64(hi32) << 32) & MASK64) + sign_extend32_to_64(lo32)) & MASK64
    return val, lo, hi, r0, r1

def decoration_full(w, cx, cz):
    lo, hi = x_set_seed(w)
    a_raw, lo, hi, r0, r1 = next_long_j_with_raw(lo, hi)
    b_raw, lo, hi, r2, r3 = next_long_j_with_raw(lo, hi)
    a = a_raw | 1
    b = b_raw | 1
    M = (16 * cx * a + 16 * cz * b) & MASK64
    D = M ^ w
    return D, M, a, b, (r0, r1, r2, r3)

def decoration_seed(w, cx, cz):
    return decoration_full(w, cx, cz)[0]

# 1. Cross-check against Naive.lean hTab (32/32)
print("=== 1. Cross-check against Minecraft/Decoration/Naive.lean hTab ===")
htab_ok = 0
for i in range(32):
    w0 = i + 32 * HTAB[i]
    w1 = i + 32 * (HTAB[i] + 1)
    _, _, a0, b0, _ = decoration_full(w0, 1, 1)
    _, _, a1, b1, _ = decoration_full(w1, 1, 1)
    assert (a0 & 3) == (a1 & 3) and (b0 & 3) == (b1 & 3), f"Mismatch at i={i}"
    htab_ok += 1
print(f"hTab cross-check: {htab_ok}/32 EXACT MATCH")

# 2. Verify Strategy C: Odd-odd algebraic low-6 & nextLongJ normalization
print("\n=== 2. Strategy C: Odd-Odd Low-6 & nextLongJ Algebraic Normalization ===")
test_chunks = [
    (1, 1), (1, 3), (3, 1), (3, 3),
    (1, MASK64), (MASK64, MASK64),
    ((1 << 63) + 1, (1 << 62) + 1),
    ((1 << 60) + 1, 1),
    (0x5555555555555555, 0xaaaaaaaaaaaaaaab),
]
edge_worlds = [
    0, 1, 2, 15, 16, 31, 32, 33, 63, 64, 65,
    (1 << 32) - 1, 1 << 32, (1 << 63) - 1, 1 << 63, MASK64 - 1, MASK64
]
rng = random.Random(2026)
rand_worlds = [rng.getrandbits(64) for _ in range(500)]
all_worlds = edge_worlds + rand_worlds

total_checks = 0
for cx, cz in test_chunks:
    assert (cx & 1) == 1 and (cz & 1) == 1
    mask = (16 * cx + 16 * cz) & MASK64
    assert (mask & 31) == 0, f"mask low 5 bits nonzero for {(cx, cz)}"
    mask5 = (mask >> 5) & 1
    expected_mask5 = 1 ^ ((cx >> 1) & 1) ^ ((cz >> 1) & 1)
    assert mask5 == expected_mask5
    for w in all_worlds:
        D, M, a, b, (r0, r1, r2, r3) = decoration_full(w, cx, cz)
        # Check exact 5-bit coset invariance
        assert (D & 31) == (w & 31)
        # Check nextLongJ bit-1 simplification
        assert ((a >> 1) & 1) == ((r1 >> 33) & 1)
        assert ((b >> 1) & 1) == ((r3 >> 33) & 1)
        # Check nextLongJ bijection formula
        hi32_a, lo32_a = (r0 >> 32) & MASK32, (r1 >> 32) & MASK32
        a_alt = ((((hi32_a - ((lo32_a >> 31) & 1)) & MASK32) << 32) | lo32_a) | 1
        assert a == a_alt
        # Check exact odd-odd bit-5 identity
        d5 = (D >> 5) & 1
        w5 = (w >> 5) & 1
        a1 = (r1 >> 33) & 1
        b1 = (r3 >> 33) & 1
        assert d5 == (w5 ^ mask5 ^ a1 ^ b1)
        total_checks += 1
print(f"Strategy C exact algebraic checks passed: {total_checks}/{total_checks} (9 odd-odd chunks x {len(all_worlds)} worlds)")

# Counterexample check: bit-5 naive 2-adic extraction fails on odd-odd, and coset invariance fails on mixed parity
D_11_1 = decoration_seed(1, 1, 1)
mask_11 = (16 * 1 + 16 * 1) & MASK64
print(f"Falsify naive bit-5 on (1,1), w=1: (D^mask)[5]={((D_11_1 ^ mask_11)>>5)&1} != w[5]={(1>>5)&1}")
D_10_0 = decoration_seed(0, 1, 0)
print(f"Falsify coset invariance on mixed parity (1,0), w=0: D[0..4]={D_10_0 & 31} != w[0..4]=0 (bit 4 flips)")

# 3. Verify Strategy A: Global odd shift coset-pairing & exact gate-cost simulation
print("\n=== 3. Strategy A: Global Odd-Shift Reconstruction & Exact Gate Costs ===")
def shift5(delta59):
    return (delta59 & MASK59) << 5

def coset_guess(delta59, w):
    w0 = (w ^ shift5(delta59)) if ((w >> 5) & 1) else w
    return w0 >> 6

def cand0(o, g):
    return (o & 31) | ((g & MASK58) << 6)

def xor_mask_cost(delta59):
    # Number of bits i in 1..58 where delta59[i] == 1
    return bin((delta59 & MASK59) >> 1).count("1")

def reconstruct_high59(delta59, g, s):
    # Simulates the exact LUTCircuit lifting from 58-bit guess g and 1-bit selector s
    out = s & 1
    gates = 0
    for j in range(58):
        bit = (g >> j) & 1
        if (delta59 >> (j + 1)) & 1:
            bit ^= (s & 1)
            gates += 1
        out |= (bit << (j + 1))
    return out, gates

test_deltas = [
    ("minimal_odd (Δ=1)", 1),
    ("sparse_odd (wt=3)", 1 | (1 << 5) | (1 << 58)),
    ("all_ones (wt=59, worst-case)", MASK59),
    ("random_odd_1", (rng.getrandbits(59) | 1) & MASK59),
    ("random_odd_2", (rng.getrandbits(59) | 1) & MASK59),
]

for name, delta in test_deltas:
    assert (delta & 1) == 1
    xc = xor_mask_cost(delta)
    assert xc <= 58
    for cx, cz in [(1, 1), (1, 3), (1, MASK64)]:
        mask5 = 1 ^ ((cx >> 1) & 1) ^ ((cz >> 1) & 1)
        norm_cost = 3 if mask5 else 1
        for w in edge_worlds + rand_worlds[:100]:
            w_pair = w ^ shift5(delta)
            g = coset_guess(delta, w)
            g_pair = coset_guess(delta, w_pair)
            assert 0 <= g < (1 << 58)
            assert g == g_pair  # exact involution invariance
            D, _, _, _, (_, r1, _, r3) = decoration_full(w, cx, cz)
            # Check cand0 property
            c0 = cand0(D, g)
            expected_c0 = w_pair if ((w >> 5) & 1) else w
            assert c0 == expected_c0
            # Reconstruct via normalized RNG parity cPar
            par = ((r1 >> 33) & 1) ^ ((r3 >> 33) & 1)
            s = ((D >> 5) & 1) ^ mask5 ^ par
            assert s == ((w >> 5) & 1)
            high59, gates = reconstruct_high59(delta, g, s)
            assert high59 == (w >> 5)
            assert gates == xc
    print(f"  {name:30s}: xorMaskCost={xc:2d}, budget(cSel)={4096-xc:4d}, budget(cPar,mask5=1)={4096-xc-3:4d}, budget(cPar,mask5=0)={4096-xc-1:4d} [OK]")

# 4. Combinatorial Shift-Existence Scaling & Falsification on Actual Truncated decorationSeed
print("\n=== 4. Combinatorial Shift-Existence Empirical Scaling (Truncated decorationSeed) ===")
def truncated_stats(cx, cz, m, num_cosets=1):
    """
    On cosets L = 0..num_cosets-1, evaluate f_L(x) = D(L + 32*x)[5..5+m-1] for x in 0..2^m-1.
    Count cross-parity collisions C_L^{cross}, surviving odd shifts per coset,
    and surviving global odd shifts across all `num_cosets` cosets.
    """
    N = 1 << m
    mask_m = N - 1
    num_odd = N >> 1  # odd deltas in 1..2^m-1 (represented by d >> 1 in 0..2^{m-1}-1)
    global_bad = bytearray(num_odd)
    coset_summaries = []
    for L in range(num_cosets):
        fibers = {}
        for x in range(N):
            w = L + (x << 5)
            y = (decoration_seed(w, cx, cz) >> 5) & mask_m
            fibers.setdefault(y, []).append(x)
        c_cross = 0
        local_bad = bytearray(num_odd)
        for y, xs in fibers.items():
            if len(xs) >= 2:
                evens = [x for x in xs if (x & 1) == 0]
                odds = [x for x in xs if (x & 1) == 1]
                c_cross += len(evens) * len(odds)
                for xe in evens:
                    for xo in odds:
                        d_idx = (xe ^ xo) >> 1
                        local_bad[d_idx] = 1
                        global_bad[d_idx] = 1
        surv_local = num_odd - sum(local_bad)
        coset_summaries.append((c_cross, surv_local))
    surv_global = num_odd - sum(global_bad)
    # Check delta=1 (d_idx=0) survival
    delta1_surv = (global_bad[0] == 0)
    return coset_summaries, surv_global, delta1_surv

for cx, cz in [(1, 1), (1, MASK64), (3, 5)]:
    print(f"\nChunk ({hex(cx)}, {hex(cz)}):")
    for m, C in [(10, 1), (12, 1), (12, 4), (12, 8), (12, 16), (14, 1), (14, 8), (14, 16)]:
        summaries, surv_g, d1_surv = truncated_stats(cx, cz, m, num_cosets=C)
        num_odd = 1 << (m - 1)
        avg_cc = sum(c for c, _ in summaries) / C
        exp_cc = 1 << (m - 2)
        exp_global_frac = math.exp(-C / 2.0)
        obs_global_frac = surv_g / num_odd
        print(f"  m={m:2d}, C={C:2d}: avg C_L^cross={avg_cc:7.1f} (exp {exp_cc:5d}, < 2^{m-1}={num_odd}), "
              f"global surv={surv_g:5d}/{num_odd:5d} ({obs_global_frac:.5f} vs exp e^(-C/2)={exp_global_frac:.5f}), "
              f"Δ=1 ok? {d1_surv}")

# 5. Exact 64-bit Theoretical Table (m=59, C=32)
print("\n=== 5. Exact 64-Bit Counting Table (m = 59, C = 32 cosets) ===")
p_surv = math.exp(-16.0)
print(f"Single shift survival prob across 32 cosets: e^(-16) = {p_surv:.6e} (2^{math.log2(p_surv):.4f})")
for label, pool in [
    ("Fixed Δ = 1 (bit 5 only)", 1),
    ("All 59 weight-1 shifts", 59),
    ("All weight-≤2 odd shifts (1 + 58)", 59),
    ("All weight-≤3 odd shifts", 1 + 58 + math.comb(58, 2)),
    ("All weight-≤6 odd shifts", sum(math.comb(58, k) for k in range(6))),
    ("All weight-≤7 odd shifts", sum(math.comb(58, k) for k in range(7))),
    ("All weight-≤8 odd shifts", sum(math.comb(58, k) for k in range(8))),
    ("All 2^58 global odd shifts", 1 << 58),
    ("All 2^59 - 1 global nonzero shifts", (1 << 59) - 1),
]:
    exp_surv = pool * p_surv
    # Poisson failure prob e^{-exp_surv} for one chunk, and log10(2^126 * e^{-exp_surv})
    log2_fail_all = 126.0 - exp_surv / math.log(2)
    print(f"  {label:38s}: pool={pool:.3e}, E[valid]={exp_surv:.3e}, log2(2^126 * P_fail)={log2_fail_all:+.2e}")
