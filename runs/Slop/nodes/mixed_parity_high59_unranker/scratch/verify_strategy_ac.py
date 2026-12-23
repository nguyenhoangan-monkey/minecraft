#!/usr/bin/env python3
"""
Exploratory & falsification verification for Strategy A + C on mixed_parity_high59_unranker.
Implements exact Minecraft/Reference.lean semantics (cross-checked against Naive.lean hTab).
"""
import math
import random
from collections import Counter

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
K_SILVER = 0x6a09e667f3bcc909
K_GOLDEN = 0x9e3779b97f4a7c15
K_MIX1   = 0xbf58476d1ce4e5b9
K_MIX2   = 0x94d049bb133111eb

def rotl64(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * K_MIX1) & MASK64
    x = ((x ^ (x >> 27)) * K_MIX2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def x_set_seed(s):
    s = (s ^ K_SILVER) & MASK64
    return mix64(s), mix64((s + K_GOLDEN) & MASK64)

def next64(lo, hi):
    res = (rotl64((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl64(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl64(h, 28)
    return res, lo2, hi2

def sign_extend_32_to_64(x32):
    x32 &= MASK32
    if x32 & (1 << 31):
        return x32 | (MASK32 << 32)
    return x32

def next_long_j(lo, hi):
    r1, lo, hi = next64(lo, hi)
    r2, lo, hi = next64(lo, hi)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    val = (((sign_extend_32_to_64(hi32) << 32) & MASK64) + sign_extend_32_to_64(lo32)) & MASK64
    return val, lo, hi, r1, r2

def decoration_multipliers(w):
    lo, hi = x_set_seed(w)
    a0, lo, hi, r1, r2 = next_long_j(lo, hi)
    b0, lo, hi, r3, r4 = next_long_j(lo, hi)
    return (a0 | 1), (b0 | 1), (r1, r2, r3, r4)

def decoration_seed(w, cx, cz):
    a, b, _ = decoration_multipliers(w)
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

# 0. Sanity cross-check against Minecraft/Decoration/Naive.lean hTab
HTAB = [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4, 14, 2, 12, 8, 4, 18, 16, 10, 2, 2,
        28, 0, 2, 0, 0, 2]
for i in range(32):
    a1, b1, _ = decoration_multipliers(i + 32 * HTAB[i])
    a2, b2, _ = decoration_multipliers(i + 32 * (HTAB[i] + 1))
    assert (a1 % 4 == a2 % 4) and (b1 % 4 == b2 % 4), f"hTab mismatch at {i}"
print("[OK] Cross-checked 32/32 hTab entries against Minecraft/Decoration/Naive.lean.")

# 1. Verify Strategy C algebraic normalizations on mixed-parity chunks
print("\n=== 1. Strategy C Algebraic Normalizations ===")
test_chunks = [
    (1, 0), (0, 1), (1, 2), (3, 2), (2, 3),
    ((1 << 60) + 1, 0), (1, 1 << 60),
    ((1 << 63) + 1, 1 << 63), (MASK64, 0), (0, MASK64 - 1 + 1), # (0, 2^64-1)
    (MASK64, MASK64 - 1), (MASK64 - 1, MASK64),
    (0x123456789abcdef1, 0xfedcba9876543210),
    (0x123456789abcdef0, 0xfedcba9876543211),
]
rng = random.Random(42)
for cx, cz in test_chunks:
    cx &= MASK64
    cz &= MASK64
    assert ((cx & 1) ^ (cz & 1)) == 1, f"Not mixed parity: {cx}, {cz}"
    mask = (16 * cx + 16 * cz) & MASK64
    assert (mask & 0x1F) == 16, f"mask low5 != 16 for {(cx, cz)}"
    for _ in range(200):
        w = rng.getrandbits(64)
        a, b, (r1, r2, r3, r4) = decoration_multipliers(w)
        o = (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64
        # (C1) Coset bijection on low 5 bits: o[0..4] = w[0..4] ^ 16
        assert (o & 31) == ((w & 31) ^ 16)
        # (C2) Exact bit-5 formula
        active_bit1 = ((a >> 1) & 1) if (cx & 1) else ((b >> 1) & 1)
        assert ((o >> 5) & 1) == (((w >> 5) & 1) ^ ((mask >> 5) & 1) ^ active_bit1)
        # (C3) nextLongJ sign-extension normalization:
        #      a[1] == r2[33] and b[1] == r4[33]
        assert ((a >> 1) & 1) == ((r2 >> 33) & 1)
        assert ((b >> 1) & 1) == ((r4 >> 33) & 1)
        # Full nextLongJ formula: ((hi32 - lo32[31]) << 32) | lo32
        hi32_a, lo32_a = (r1 >> 32) & MASK32, (r2 >> 32) & MASK32
        a_norm = ((((hi32_a - (lo32_a >> 31)) & MASK32) << 32) | lo32_a) | 1
        assert a == a_norm
        hi32_b, lo32_b = (r3 >> 32) & MASK32, (r4 >> 32) & MASK32
        b_norm = ((((hi32_b - (lo32_b >> 31)) & MASK32) << 32) | lo32_b) | 1
        assert b == b_norm
        # (C4) 60-bit truncation invariance of 16*cx*a + 16*cz*b
        m60 = (16 * (cx & ((1 << 60) - 1)) * (a & ((1 << 60) - 1)) +
               16 * (cz & ((1 << 60) - 1)) * (b & ((1 << 60) - 1))) & MASK64
        assert (m60 ^ w) == o
print(f"[OK] Verified C1-C4 on {len(test_chunks)} mixed-parity chunk pairs x 200 seeds = {len(test_chunks)*200} cases.")

# 2. Verify Strategy A1 (Global Shift Lifting) and A2 (Per-Coset Fixed-Pivot Shift Lifting)
print("\n=== 2. Strategy A Lifting Bijections & Exact Gate Overhead ===")

def embed_drop_bit(g58, p, width=59):
    """Embed (width-1)-bit g into width-bit vector with bit p = 0."""
    low = g58 & ((1 << p) - 1)
    high = (g58 >> p) << (p + 1)
    return low | high

def extract_drop_bit(u, p, width=59):
    """Drop bit p from width-bit vector u."""
    low = u & ((1 << p) - 1)
    high = (u >> (p + 1)) << p
    return low | high

def lift_global_shift(g58, s_bit, delta, p, width=59):
    """Simulates the exact GF(2) lifting circuit for a global shift delta with delta[p] = 1."""
    out = 0
    gates = 0
    for i in range(width):
        if i == p:
            bit = s_bit
        else:
            gi = (g58 >> (i if i < p else i - 1)) & 1
            if (delta >> i) & 1:
                bit = gi ^ s_bit
                gates += 1
            else:
                bit = gi
        out |= (bit << i)
    return out, gates

# Exhaustive test for width=6 (all nonzero deltas, all pivots, all x in 0..63)
for delta in range(1, 64):
    pivots = [p for p in range(6) if (delta >> p) & 1]
    for p in pivots:
        seen = set()
        for x in range(64):
            b = (x >> p) & 1
            u = x ^ (delta if b else 0)
            assert ((u >> p) & 1) == 0
            g = extract_drop_bit(u, p, width=6)
            rec, gates = lift_global_shift(g, b, delta, p, width=6)
            assert rec == x
            assert gates == delta.bit_count() - 1
            seen.add((g, b))
        assert len(seen) == 64
print("[OK] Exhaustive verification of global-shift lifting bijection & gate count (wt(Delta)-1) at width=6.")

# Random test at width=59
for trial in range(500):
    delta = rng.randrange(1, 1 << 59)
    p = (delta & -delta).bit_length() - 1  # lowest set bit
    assert (delta >> p) & 1
    x = rng.getrandbits(59)
    b = (x >> p) & 1
    u = x ^ (delta if b else 0)
    assert ((u >> p) & 1) == 0
    g = extract_drop_bit(u, p, width=59)
    rec, gates = lift_global_shift(g, b, delta, p, width=59)
    assert rec == x
    assert gates == delta.bit_count() - 1
    assert gates <= 58
print("[OK] Verified global-shift lifting at width=59 over 500 random (Delta, x) instances (gates <= 58).")

# Verify Per-Coset Fixed-Pivot (p=0) Lifting using shared 5-to-32 gated minterm tree
def gated_minterms_5(o_low5, s_bit):
    """Exact binary tree computing m[L] = s_bit & [o_low5 == L] in 62 GF(2) gates (31 AND + 31 XOR)."""
    wires = [s_bit]
    gates = 0
    for bit_idx in range(5):
        b = (o_low5 >> bit_idx) & 1
        nxt = []
        for w in wires:
            w1 = w & b      # 1 AND
            w0 = w ^ w1     # 1 XOR
            gates += 2
            nxt.append(w0)
            nxt.append(w1)
        wires = nxt
    # Wait: check indexing order!
    # After bit_idx=0: [w & !b0, w & b0]
    # After bit_idx=1: [(!b0&!b1), (!b0&b1), (b0&!b1), (b0&b1)] -> bit-reversed index!
    # Re-index cleanly by processing bit_idx from 4 down to 0 or reading index directly:
    assert gates == 62
    # Actually let's check which index equals 1 when s_bit=1:
    return wires, gates

def lift_per_coset_fixed_pivot(o_low5, g58, s_bit, delta_table):
    """
    delta_table: list of 32 ints in [0, 2^59), each with bit 0 = 1, indexed by o_low5 = o[0..4].
    Uses 62-gate gated minterm tree + complement-optimized XOR per output bit i=1..58.
    """
    # Build tree MSB-first (bit 4 down to 0) so wires[idx] == (s_bit & [o_low5 == idx])!
    wires = [s_bit]
    gates = 0
    for bit_idx in range(4, -1, -1):
        b = (o_low5 >> bit_idx) & 1
        nxt = []
        for w in wires:
            w1 = w & b
            w0 = w ^ w1
            gates += 2
            nxt.append(w0)
            nxt.append(w1)
        wires = nxt
    assert gates == 62
    for idx in range(32):
        assert wires[idx] == (s_bit if idx == o_low5 else 0)
    out = s_bit  # bit 0 = s_bit (0 gates!)
    for i in range(1, 59):
        gi = (g58 >> (i - 1)) & 1
        ones = [idx for idx in range(32) if (delta_table[idx] >> i) & 1]
        zeros = [idx for idx in range(32) if not ((delta_table[idx] >> i) & 1)]
        if len(ones) <= 16:
            acc = gi
            for idx in ones:
                acc ^= wires[idx]
                gates += 1
        else:
            # s_bit & Δ(o_low5)[i] = s_bit ^ XOR_{idx in zeros} wires[idx]
            acc = gi ^ s_bit
            gates += 1
            for idx in zeros:
                acc ^= wires[idx]
                gates += 1
        out |= (acc << i)
    return out, gates

# Test per-coset fixed-pivot lifting on 32 random odd 59-bit shifts
delta_tbl = [(rng.getrandbits(58) << 1) | 1 for _ in range(32)]
max_gates_seen = 0
for o_low5 in range(32):
    for _ in range(30):
        x = rng.getrandbits(59)
        b = x & 1
        u = x ^ (delta_tbl[o_low5] if b else 0)
        assert (u & 1) == 0
        g = u >> 1
        rec, gates = lift_per_coset_fixed_pivot(o_low5, g, b, delta_tbl)
        assert rec == x
        max_gates_seen = max(max_gates_seen, gates)
# Worst-case gate count: 62 + 58 * 16 = 990 (since min(len(ones), 1 + len(zeros)) <= 16; wait if len(ones)=16 -> 16 gates; if len(ones)=17 -> 1+15=16 gates!)
print(f"[OK] Verified per-coset fixed-pivot lifting (32 x 30 cases): measured gates={max_gates_seen}, exact worst-case bound=62+58*16=990.")

# 3. Combinatorial Collision & Shift Existence Tests at Reduced Widths m = 6, 8, 10, 12
print("\n=== 3. Reduced-Width Combinatorial Collision & Shift Existence (Truncated decorationSeed) ===")
for cx, cz in [(1, 0), (0, 1), (1, 2)]:
    print(f"\n--- Chunk ({cx}, {cz}) ---")
    for m in [6, 8, 10, 12]:
        N = 1 << m
        mask_m = N - 1
        max_c2 = 0
        max_c2_odd = 0
        min_good_all = N
        min_good_odd = N // 2
        global_bad = set()
        for L in range(32):
            fibers = {}
            for x in range(N):
                w = L + (x << 5)
                o_hi = (decoration_seed(w, cx, cz) >> 5) & mask_m
                fibers.setdefault(o_hi, []).append(x)
            c2 = 0
            c2_odd = 0
            bad_L = set()
            for xs in fibers.values():
                k = len(xs)
                if k >= 2:
                    c2 += k * (k - 1) // 2
                    n0 = sum(1 for x in xs if (x & 1) == 0)
                    n1 = k - n0
                    c2_odd += n0 * n1
                    for i in range(k):
                        for j in range(i + 1, k):
                            bad_L.add(xs[i] ^ xs[j])
            max_c2 = max(max_c2, c2)
            max_c2_odd = max(max_c2_odd, c2_odd)
            good_all = (N - 1) - len(bad_L)
            bad_odd = sum(1 for d in bad_L if (d & 1) == 1)
            good_odd = (N // 2) - bad_odd
            min_good_all = min(min_good_all, good_all)
            min_good_odd = min(min_good_odd, good_odd)
            global_bad |= bad_L
        global_good = (N - 1) - len(global_bad)
        exp_global = (N - 1) * math.exp(-16)
        print(f"m={m:2d} (2^m={N:5d}): max_C2(L)={max_c2:4d}/{N-1} (<thresh? {max_c2 < N-1}), "
              f"max_C2_odd(L)={max_c2_odd:4d}/{N//2} (<thresh? {max_c2_odd < N//2}), "
              f"min_good_all={min_good_all:4d}, min_good_odd={min_good_odd:4d}, "
              f"global_good={global_good:4d} (exp={exp_global:.4f})")
