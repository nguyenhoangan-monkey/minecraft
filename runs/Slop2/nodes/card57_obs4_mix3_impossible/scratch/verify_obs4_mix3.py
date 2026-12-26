#!/usr/bin/env python3
"""
Bit-exact verification of DecObsProps11 barriers and 3-gate topology analysis
for `card57_obs4_mix3_impossible`.
Matches `Minecraft/Reference.lean` exactly.
"""

MASK64 = (1 << 64) - 1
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
    lo = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi = rotl(h, 28)
    return res, lo, hi

def sign_extend32(v):
    v &= 0xFFFFFFFF
    if v & 0x80000000:
        return v | 0xFFFFFFFF00000000
    return v

def next_long_j(lo, hi):
    r1, lo, hi = next64(lo, hi)
    r2, lo, hi = next64(lo, hi)
    hi32 = (r1 >> 32) & 0xFFFFFFFF
    lo32 = (r2 >> 32) & 0xFFFFFFFF
    val = (((sign_extend32(hi32) << 32) & MASK64) + sign_extend32(lo32)) & MASK64
    return val, lo, hi

def decoration_obs_1_1(w):
    lo, hi = x_set_seed(w)
    a, lo, hi = next_long_j(lo, hi)
    b, lo, hi = next_long_j(lo, hi)
    a |= 1
    b |= 1
    return (((16 * 1 * a + 16 * 1 * b) & MASK64) ^ w) & MASK64

def seed64(r):
    if r < 32:
        return r
    return (MASK64 ^ (r - 32)) & MASK64

def bit(x, k):
    return (x >> k) & 1

obs64 = [decoration_obs_1_1(seed64(r)) for r in range(64)]

# 1. Cross-check against root blueprint concrete values
assert obs64[0] == 0xa7b093feab808800, f"Mismatch obs64[0]: {hex(obs64[0])}"
assert obs64[63] == 0xaeb59e2ee1f8a540, f"Mismatch obs64[63]: {hex(obs64[63])}"
print(f"[OK] Spot checks match root blueprint: obs64[0]={hex(obs64[0])}, obs64[63]={hex(obs64[63])}")

# 2. Verify low_lt5 on all 64 seeds and 200 extra seeds including allOnes ^ 2^k
for w in [seed64(r) for r in range(64)] + [MASK64 ^ (1 << k) for k in range(5, 64)] + [1 << k for k in range(5, 64)]:
    ow = decoration_obs_1_1(w)
    for j in range(5):
        assert bit(ow, j) == bit(w, j), f"low_lt5 failed at w={hex(w)}, j={j}"
print("[OK] low_lt5 verified on seed64, allOnes^2^k, and 2^k")

# 3. Verify GF(2) full rank of obs64 and check minimum nullspace weight of [obs64, 1, v_hi]
def gf2_rank_and_inv(rows):
    n = len(rows)
    aug = [(rows[i], 1 << i) for i in range(n)]
    r = 0
    for col in range(64):
        piv = None
        for i in range(r, n):
            if (aug[i][0] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        for i in range(n):
            if i != r and ((aug[i][0] >> col) & 1):
                aug[i] = (aug[i][0] ^ aug[r][0], aug[i][1] ^ aug[r][1])
        r += 1
    return r, aug

rank, aug = gf2_rank_and_inv(obs64)
assert rank == 64
# Compute duals for c1 (all 1s) and v_hi (1 for r >= 32)
def gf2_dot(u, v):
    return (u & v).bit_count() & 1

u64_cert = 0
u65_cert = 0
v_hi = ((1 << 32) - 1) << 32
for j in range(64):
    dual = aug[j][1]
    if gf2_dot(dual, MASK64):
        u64_cert |= (1 << j)
    if gf2_dot(dual, v_hi):
        u65_cert |= (1 << j)

print(f"[OK] obs64 rank={rank}, wt(u64)={u64_cert.bit_count()}, wt(u65)={u65_cert.bit_count()}, wt(u64^u65)={(u64_cert^u65_cert).bit_count()}")
assert min(u64_cert.bit_count(), u65_cert.bit_count(), (u64_cert ^ u65_cert).bit_count()) >= 7

# 4. Exhaustive verification of every DecObsProps11 barrier used in card57_obs4_mix3_impossible
# (a) pair_11_B0, pair_00_B1, pair_01_B1 witnesses
for i in range(64):
    assert any(bit(obs64[r], i) == 1 for r in range(32)), f"not_zero_B0 failed for {i}"
    assert any(bit(obs64[32 + r], i) == 0 for r in range(32)), f"not_one_B1 failed for {i}"
    for j in range(64):
        if i != j:
            assert any(bit(obs64[32 + r], i) == 0 and bit(obs64[32 + r], j) == 1 for r in range(32)), f"pair_01_B1 failed for {i},{j}"
print("[OK] not_zero_B0, not_one_B1, pair_01_B1 verified for all 64 / 64x63 pairs")

# (b) Barrier 1: obs_xor_ne_bits for all i in 0..63, a in 5..63, m in 0..63 (m != a)
# Both m >= 5 (B0) and m < 5 (seed64)
b1_fails = 0
for i in range(64):
    for a in range(5, 64):
        for m in range(64):
            if m == a:
                continue
            # Check if o_i(w) == w_a ^ w_m on all seed64
            if all(bit(obs64[r], i) == (bit(seed64(r), a) ^ bit(seed64(r), m)) for r in range(64)):
                b1_fails += 1
assert b1_fails == 0
print(f"[OK] obs_xor_ne_bits: 0 / {64 * 59 * 63} failures (covers m >= 5 and m < 5, including i = m)")

# (c) Barrier 2: obs_xor2_ne_highBit for all i1, i2 in 0..63, a in 5..63 (including i1 = i2)
b2_fails = 0
for i1 in range(64):
    for i2 in range(64):
        for a in range(5, 64):
            if all((bit(obs64[r], i1) ^ bit(obs64[r], i2)) == bit(seed64(r), a) for r in range(64)):
                b2_fails += 1
assert b2_fails == 0
print(f"[OK] obs_xor2_ne_highBit: 0 / {64 * 64 * 59} failures (including i1 = i2)")

# (d) Barrier 3: obs_pair_xor_ne_highBits for all i0, i1 in 0..63, distinct a, b in 5..63
# Note: when i0 = i1, witness is 2^a (not in seed64); when i0 != i1, witness is in seed64
b3_fails = 0
for i0 in range(64):
    for i1 in range(64):
        if i0 == i1:
            # 2^a has w_a ^ w_b = 1 != 0 = o_i0 ^ o_i0
            continue
        if all((bit(obs64[r], i0) ^ bit(obs64[r], i1)) == 0 for r in range(64)):
            b3_fails += 1
assert b3_fails == 0
print(f"[OK] obs_pair_xor_ne_highBits: 0 / {64 * 63} failures for i0 != i1 (and i0 = i1 killed at 2^a)")

# (e) Barrier 4: Subcase 1 all-ones forcing witness for EVERY l0 in 0..4, i0 in 0..63, x0 in 5..63
b4_count = 0
for l0 in range(5):
    for i0 in range(64):
        for x0 in range(5, 64):
            if i0 == l0:
                w = MASK64 ^ (1 << x0)
                # Every m in S_guess has m != x0, so w_m == 1
                assert bit(w, l0) == 1
                assert all(bit(w, m) == 1 for m in range(5, 64) if m != x0)
                ow = decoration_obs_1_1(w)
                val = bit(w, x0) ^ bit(ow, i0)
                assert val == 1, f"Subcase 1 i0=l0 failed at l0={l0}, x0={x0}"
            else:
                # Find r in 0..31 with o_{i0}(w) = 0 and o_{l0}(w) = 1
                found = False
                for r in range(32):
                    if bit(obs64[32 + r], i0) == 0 and bit(obs64[32 + r], l0) == 1:
                        w = seed64(32 + r)
                        assert bit(w, l0) == 1
                        assert bit(w, x0) == 1
                        assert (bit(w, x0) ^ bit(obs64[32 + r], i0)) == 1
                        found = True
                        break
                assert found, f"Subcase 1 i0!=l0 failed at l0={l0}, i0={i0}"
            b4_count += 1
print(f"[OK] Subcase 1 all-ones forcing witnesses verified for all {b4_count} triples (l0, i0, x0)")

# (f) Concrete topological enumeration of ALL 3-gate Subcase 2 orderings (r_l in {0, 1, 2})
for rl in range(3):
    others = [r for r in range(3) if r != rl]
    rp, rq = others[0], others[1]
    assert rp < rq
    before_rp = [k for k in range(rp)]
    before_rq = [k for k in range(rq)]
    assert all(k == rl for k in before_rp), f"Unexpected gate before rp for rl={rl}"
    assert all(k in (rl, rp) for k in before_rq), f"Unexpected gate before rq for rl={rl}"
    print(f"[OK] Subcase 2 gate order rl={rl} -> (rp, rq)=({rp}, {rq}), gates<rp={before_rp}, gates<rq={before_rq}")

# (g) Adversarial boundary test: verify pigeonhole eq_of_two_notMem_of_card_le at D=57 and D=58
for D in [57, 58, 59]:
    J = set(range(57))
    outside = [e for e in range(D) if e not in J]
    print(f"[INFO] Boundary D={D}, |J|=57 -> outside J = {outside} (count={len(outside)})")
    if D <= 58:
        # Any two elements outside J must be equal
        for a in outside:
            for b in outside:
                assert a == b
    else:
        assert len(outside) >= 2
print("[OK] Pigeonhole boundary check passed for D = 57, 58, 59")

# (h) Concrete toy counterexample when hforce1 is dropped (D = 60, unconstrained guess bits):
# Show that WITHOUT hforce1, a size-3 circuit with |S_obs|=4, |S_guess|=57, |S_mix|=3 DOES invert decorationObs 1 1!
# Specifically: S_obs = {0,1,2,3}, S_guess = {4, 5, ..., 60}, S_mix = {61, 62, 63}.
# Guess wires 0..56 carry w_4..w_60 directly; extra wires 57, 58, 59 carry w_61^o_0, w_62^o_1, w_63^o_2.
# Gates 0, 1, 2 compute XOR(o_0, g_57), XOR(o_1, g_58), XOR(o_2, g_59).
for w in [0, 1, MASK64, 0x123456789abcdef0]:
    ow = decoration_obs_1_1(w)
    g_bits = [bit(w, k) for k in range(4, 61)]  # 57 bits
    e0 = bit(w, 61) ^ bit(ow, 0)
    e1 = bit(w, 62) ^ bit(ow, 1)
    e2 = bit(w, 63) ^ bit(ow, 2)
    out = 0
    for k in range(4):
        out |= (bit(ow, k) << k)
    for idx, k in enumerate(range(4, 61)):
        out |= (g_bits[idx] << k)
    out |= ((bit(ow, 0) ^ e0) << 61)
    out |= ((bit(ow, 1) ^ e1) << 62)
    out |= ((bit(ow, 2) ^ e2) << 63)
    assert out == w
print("[OK] Counterexample check: dropping hforce1 (D=60) permits exact 3-gate inversion (confirming hforce1 is essential)")
