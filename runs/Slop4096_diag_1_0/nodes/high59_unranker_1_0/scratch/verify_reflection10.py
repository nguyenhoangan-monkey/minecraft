import numpy as np
import random
import time

MASK64 = (1 << 64) - 1
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb

def rotl64(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return x ^ (x >> 31)

def xsetseed(s):
    s = s ^ kSilver
    lo = mix64(s)
    hi = mix64((s + kGolden) & MASK64)
    return lo, hi

def xoro_out(st):
    lo, hi = st
    return (rotl64((lo + hi) & MASK64, 17) + lo) & MASK64

def xoro_step(st):
    lo, hi = st
    h = hi ^ lo
    return (rotl64(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64, rotl64(h, 28)

def next_long_j_norm(hi32, lo32):
    hiAdj = (hi32 - (1 if ((lo32 >> 31) & 1) else 0)) & 0xFFFFFFFF
    return ((hiAdj << 32) | lo32) & MASK64

def mult_a10_ref(w):
    s0 = xsetseed(w)
    r1 = xoro_out(s0)
    s1 = xoro_step(s0)
    r2 = xoro_out(s1)
    a = next_long_j_norm((r1 >> 32) & 0xFFFFFFFF, (r2 >> 32) & 0xFFFFFFFF) | 1
    return a, r1, r2

def a10_direct(w):
    # Direct Java/C++ nextLongJ semantics: (hi32.signExtend << 32) + lo32.signExtend
    s0 = xsetseed(w)
    r1 = xoro_out(s0)
    s1 = xoro_step(s0)
    r2 = xoro_out(s1)
    hi32 = (r1 >> 32) & 0xFFFFFFFF
    lo32 = (r2 >> 32) & 0xFFFFFFFF
    hi_se = hi32 if hi32 < (1 << 31) else hi32 - (1 << 32)
    lo_se = lo32 if lo32 < (1 << 31) else lo32 - (1 << 32)
    nl = (((hi_se << 32) + lo_se) & MASK64)
    return (nl | 1) & MASK64, r1, r2

def D10(w):
    a, _, _ = mult_a10_ref(w)
    return ((16 * a) & MASK64) ^ w

# 1. Verify normal form and bit formulas on 20,000 random + edge worlds
rng = random.Random(20261224)
edge_ws = [0, 1, 15, 16, 31, 32, 63, (1 << 63) - 1, 1 << 63, MASK64, MASK64 - 31]
test_ws = edge_ws + [rng.getrandbits(64) for _ in range(20000)]
for w in test_ws:
    a, r1, r2 = mult_a10_ref(w)
    a_dir, _, _ = a10_direct(w)
    assert a == a_dir
    d = ((16 * a) & MASK64) ^ w
    assert (d & 31) == ((w & 31) ^ 16)
    assert (d & 15) == (w & 15)
    assert ((d >> 4) & 1) == (1 ^ ((w >> 4) & 1))
    assert (a & 1) == 1
    for k in range(1, 32):
        assert ((a >> k) & 1) == ((r2 >> (k + 32)) & 1)
    # a[32] = r1[32] ^ r2[63]: bit 0 of hiAdj = hi32[0] - borrow (mod 2) = r1[32] ^ r2[63]
    assert ((a >> 32) & 1) == (((r1 >> 32) & 1) ^ ((r2 >> 63) & 1))
    # 60-bit truncation identity
    a60 = a & ((1 << 60) - 1)
    assert d == ((((16 * a60) & ((1 << 60) - 1)) << 0) & MASK64) ^ w
print("[OK] 1. Normal form & bit-exact formulas verified on", len(test_ws), "worlds")

# 2. w <-> (L, u) part bijection
for w in test_ws[:5000]:
    L = w & 31
    u = w >> 5
    w2 = L | (u << 5)
    assert w2 == w and (w2 & 31) == L and (w2 >> 5) == u
    o = D10(w)
    o_re = ((L ^ 16) | (((o >> 5) << 5)))
    assert o_re == o
print("[OK] 2. Coset assembly bijection w = L | (u << 5) verified")

# 3. Reflection involution properties for odd C
M59 = (1 << 59) - 1
for _ in range(1000):
    C = rng.getrandbits(59) | 1
    for _ in range(100):
        u = rng.getrandbits(59)
        refl = (C - u) & M59
        assert refl != u  # fixed-point-free
        assert ((C - refl) & M59) == u  # involution
        assert (refl & 1) == (1 ^ (u & 1))  # bit 0 always flipped
# Exhaustive on 10-bit width
for C in range(1, 1 << 10, 2):
    reps = set()
    for u in range(1 << 10):
        v = (C - u) & ((1 << 10) - 1)
        assert v != u
        if (u & 1) == 0:
            assert (v & 1) == 1
            reps.add(v)
    assert len(reps) == (1 << 9)
print("[OK] 3. Odd-C arithmetic reflection involution fixed-point-free, bit-0 flip, transversal verified")

# 4. Gate-level simulation of candidate generator overhead and exact worst-case cost
# Components:
# - const true (1 gate) + const false (1 gate) = 2 gates
# - gatedMintermTree 5 on o[0..4] with control = const true: 62 gates
# - demux 58 bits (bits 1..58 of C_r; bit 0 of C_r is 1 = one wire): <= 58*16 = 928 XOR gates
# - subtractor C_demux - u_rep where u_rep[0]=0: bits 1..58, 6 gates/bit = 348 gates
# - output mux (59 bits): <= 3*59 = 177 gates
# Total <= 2 + 62 + 928 + 348 + 177 = 1517 gates; use clean bound 1520 -> cSel budget 2574.

def full_demux_and_candidate_sim(o_low5_obs, u_rep, C_table, b_sel):
    # Compute exact parity over chosen minterms, then subtract, then mux
    Cval = C_table[o_low5_obs]
    assert (Cval & 1) == 1
    cand1 = (Cval - u_rep) & ((1 << 59) - 1)
    # mux: u_rep ^ (b_sel & (u_rep ^ cand1))
    u_out = u_rep ^ (b_sel & (u_rep ^ cand1))
    # demux gate cost for bits 1..58
    xor_cnt = 0
    for j in range(1, 59):
        ones = sum(1 for r in range(32) if (C_table[r] >> j) & 1)
        zeros = 32 - ones
        cost_j = min(ones, 1 + zeros)
        assert cost_j <= 16
        xor_cnt += cost_j
    return u_out, 2 + 62 + xor_cnt + 348 + 177

# Verify candidate correctness on reflection pairing for random C_table and worlds
for _ in range(20000):
    C_table = [rng.getrandbits(59) | 1 for _ in range(32)]
    w = rng.getrandbits(64)
    L = w & 31
    u = w >> 5
    C = C_table[L ^ 16]  # indexed by o_low5 = L ^ 16
    u_partner = (C - u) & M59  # reflC(u)
    # encode r (transversal representative, bit 0 = 0):
    if (u & 1) == 0:
        r = u  # u itself has bit 0 = 0; u = r
        b_sel = 0  # cand0 = u_rep = r
    else:
        r = u_partner  # r has bit 0 = 1 ^ 1 = 0
        b_sel = 1  # u = C - r = cand1
    assert (r & 1) == 0
    # guess g encodes r's high 58 bits: g = r >> 1 (so u_rep = (g << 1) & M59 = r)
    g = r >> 1
    u_rep = (g << 1) & M59
    assert u_rep == r
    # cSel target is b_sel = u[0] = bit 5 of w
    assert b_sel == ((w >> 5) & 1)
    u_out, gates = full_demux_and_candidate_sim(L ^ 16, u_rep, C_table, b_sel)
    assert u_out == u
    assert gates <= 1517
print("[OK] 4. Non-XOR reflection candidate generator: 20,000 worlds 100% recovered, max overhead", gates, "<= 1517 (cSel budget >= 2577; clean 1520 -> 2574)")

# 5. Reduced-width 2-collision-free odd reflection C_L existence on REAL D10 truncated to m bits
# Domain on coset L: u in [0, 2^m), w = L + 32*u, y_m = (D10(w) >> 5) & (2^m - 1).
# Reflection on m-bit u: u' = (C_L - u) mod 2^m for odd C_L in [0, 2^m).
# Count for each coset L the number of odd C_L with ZERO collisions f_L(u) != f_L(u') for all u,
# and check per-coset distribution + how many C_L survive on ALL 32 cosets simultaneously (not needed, per-coset C_L only).
print("\n[EVIDENCE] Reduced-width per-coset odd reflection C_L existence on real D10:")
for m in [6, 8, 10, 12, 14]:
    t0 = time.time()
    N = 1 << m
    Mm = N - 1
    min_good = N
    max_coll_pairs = 0
    total_good_sum = 0
    min_odd_good = N
    for L in range(32):
        f = np.empty(N, dtype=np.int64)
        # vectorize mix64 per coset in chunks
        us = np.arange(N, dtype=np.uint64)
        ws = (np.uint64(L) + (us << np.uint64(5)))
        # compute a10 on N worlds vectorized
        s = (ws ^ np.uint64(kSilver)).astype(np.uint64)
        lo = (((s ^ (s >> np.uint64(30))) * np.uint64(kMix1)) & np.uint64(MASK64))
        lo = (((lo ^ (lo >> np.uint64(27))) * np.uint64(kMix2)) & np.uint64(MASK64))
        lo = lo ^ (lo >> np.uint64(31))
        s2 = (s + np.uint64(kGolden)).astype(np.uint64)
        hi = (((s2 ^ (s2 >> np.uint64(30))) * np.uint64(kMix1)) & np.uint64(MASK64))
        hi = (((hi ^ (hi >> np.uint64(27))) * np.uint64(kMix2)) & np.uint64(MASK64))
        hi = hi ^ (hi >> np.uint64(31))
        # step and outputs r1, r2
        # xoro_out(st) = rotl(lo+hi,17) + lo
        def vrotl(x, r):
            return (x << np.uint64(r)) | (x >> np.uint64(64 - r))
        r1 = vrotl(lo + hi, 17) + lo
        h = hi ^ lo
        nlo = vrotl(lo, 49) ^ h ^ (h << np.uint64(21))
        nhi = vrotl(h, 28)
        r2 = vrotl(nlo + nhi, 17) + nlo
        hi32 = (r1 >> np.uint64(32)).astype(np.uint64) & np.uint64(0xFFFFFFFF)
        lo32 = (r2 >> np.uint64(32)).astype(np.uint64) & np.uint64(0xFFFFFFFF)
        hiAdj = (hi32 - ((lo32 >> np.uint64(31)) & np.uint64(1))) & np.uint64(0xFFFFFFFF)
        a = ((hiAdj << np.uint64(32)) | lo32) | np.uint64(1)
        d = ((np.uint64(16) * a) ^ ws)
        f = ((d >> np.uint64(5)) & np.uint64(Mm)).astype(np.int64)
        good_cnt = 0
        odd_C_list = list(range(1, N, 2))
        for C in odd_C_list:
            partner = (C - us.astype(np.int64)) & Mm
            # count colliding pairs {u, partner}: each pair counted twice in sum over all u of (f(u)==f(partner)) except no fixed points so divisible by 2
            coll_pairs = int(np.sum(f == f[partner])) // 2
            max_coll_pairs = max(max_coll_pairs, coll_pairs)
            if coll_pairs == 0:
                good_cnt += 1
        min_good = min(min_good, good_cnt)
        total_good_sum += good_cnt
    print(f"  m={m:2d}: per-coset odd C_L candidates = {N//2}, min over 32 cosets of good C_L count = {min_good} (avg {total_good_sum/32:.1f}), min ratio = {min_good/(N/2):.4f}, time {time.time()-t0:.1f}s")

# 6. Collision-bias check for reflection pairs on real D10 using k-bit prefix collisions (k=16)
# Compare reflection pairs {u, C-u} vs random pairs on same coset: expected collision prob ~ 2^-16 on a random pairing.
N16 = 1 << 16
cnt_total = 0
coll_refl = 0
coll_rand = 0
for L in [0, 7, 16, 31]:
    # sample 200000 pairs u, C fixed per L random
    C = rng.getrandbits(59) | 1
    us = [rng.getrandbits(59) for _ in range(50000)]
    for u in us:
        up = (C - u) & M59
        w1 = L | (u << 5)
        w2 = L | (up << 5)
        y1 = (D10(w1) >> 5) & 0xFFFF
        y2 = (D10(w2) >> 5) & 0xFFFF
        cnt_total += 1
        if y1 == y2:
            coll_refl += 1
    # random control
    for _ in range(50000):
        u1 = rng.getrandbits(59)
        u2 = rng.getrandbits(59)
        y1 = (D10(L | (u1 << 5)) >> 5) & 0xFFFF
        y2 = (D10(L | (u2 << 5)) >> 5) & 0xFFFF
        if y1 == y2:
            coll_rand += 1
print(f"\n[EVIDENCE] 16-bit prefix collision count (N={cnt_total} pairs per family, expected {cnt_total/65536:.2f}): reflection={coll_refl}, random-pair control={coll_rand}")
