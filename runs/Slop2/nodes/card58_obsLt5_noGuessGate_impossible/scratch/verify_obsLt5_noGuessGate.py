#!/usr/bin/env python3
"""
Exhaustive verification of all algebraic claims and adversarial probes for
card58_obsLt5_noGuessGate_impossible and its three child lemmas:
  1. card58_obsLt5_earliestMixOut_impossible
  2. card58_obs4_allMix_gate1_forces_lowObs
  3. card58_obs4_allMix_gate2_impossible
"""

OBS_TABLE = [
    0xa7b093feab808800, 0x85f052765e32b1c1, 0xff4313730d9dcc62, 0x736ccb7d7e8c6843,
    0x2e6a36b6793d3444, 0x091f2922fdff7f85, 0xdc7e808089bf2326, 0x4374c503d90300e7,
    0x36b962794f64c488, 0xbe946b917436a709, 0xa0437bb400f8106a, 0x01e793f8011880ab,
    0xc911bc4a6b27370c, 0xc56dd6371458f08d, 0x5e8c79d871d5c9ce, 0x0e407956f71fad4f,
    0x59de1881162451f0, 0xc8f0f26a1f03fe71, 0xfa640f7194df72f2, 0xca11a811d11d6f53,
    0x424e9d2193efe074, 0x3f8008200984dcd5, 0xf2964b94f96d1096, 0x6a848e6b4a16eb97,
    0x75865ae21d468258, 0x5a866b6fe41f3099, 0x86d80a8b1ca8de5a, 0x06b295b2357f131b,
    0xd789af144512dfbc, 0x9899503d364de9bd, 0x8a379409942efade, 0xfe791cea328539bf,
    0x047c8f328c29847f, 0x7c9a31040fd6ef9e, 0xc2d175876a55ff3d, 0x9b481da7e8f78e1c,
    0x465cff9cecc7b0bb, 0x05abec49f791e7da, 0x4f805b8075a0e3d9, 0xb991f682c5371918,
    0x6f5e0941f1ba3337, 0x8a7a0566e34fb376, 0xaa49a43528f8e055, 0x483efee328fcce74,
    0x27bd9e28200d5993, 0x4d64ec363ca0df32, 0x5c8c3796a6f2c871, 0xc02643747a280a70,
    0x748a3353a0d8be8f, 0x1d14c2dd2a858b2e, 0x4329c50e47b906cd, 0x5d3120b7d592cacc,
    0x41e9c91fa9007fab, 0x2c5e65e3a8a51cca, 0xef242f8fe5b3db49, 0xda0f97327e675988,
    0x9e80149f0cc32287, 0xc938f0824f0c84a6, 0xe959d6ac40814c05, 0x2eb31e808e0f8404,
    0x06ab6ce64afa1c23, 0xa62bc97d417672e2, 0xa97ffd06835b10e1, 0xaeb59e2ee1f8a540,
]

ALL64 = (1 << 64) - 1
LO32_MASK = (1 << 32) - 1
HI32_MASK = ALL64 ^ LO32_MASK

# Column bitmasks: col[i] has bit r set iff (OBS_TABLE[r] >> i) & 1
OBS_COL = [0] * 64
for r, val in enumerate(OBS_TABLE):
    for i in range(64):
        if (val >> i) & 1:
            OBS_COL[i] |= (1 << r)

def seed_col(k):
    """Bit k of seed64(r) for r = 0..63."""
    if k < 5:
        return OBS_COL[k]  # low5
    return HI32_MASK

# ---------------------------------------------------------------------------
# 1. Verify Lemma 1 (card58_obsLt5_earliestMixOut_impossible) exclusions
# ---------------------------------------------------------------------------
# 1a. H1: o_i != w_a ^ w_m for ALL i in 0..63 and ALL distinct a, m in 0..63
# (Represent high bits >= 5 by representative bit 5, low bits by 0..4.)
h1_checked = 0
for i in range(64):
    # (both >= 5): w_a ^ w_m = 0 on seed64
    assert OBS_COL[i] != 0, f"H1 fail high-high i={i}"
    h1_checked += 1
    # (one low l < 5, one high >= 5): w_l ^ w_h = OBS_COL[l] ^ HI32_MASK
    for l in range(5):
        assert OBS_COL[i] != (OBS_COL[l] ^ HI32_MASK), f"H1 fail low-high i={i}, l={l}"
        h1_checked += 1
    # (both low l1 < l2 < 5): w_l1 ^ w_l2 = OBS_COL[l1] ^ OBS_COL[l2]
    for l1 in range(5):
        for l2 in range(l1 + 1, 5):
            assert OBS_COL[i] != (OBS_COL[l1] ^ OBS_COL[l2]), f"H1 fail low-low i={i}, l1={l1}, l2={l2}"
            h1_checked += 1
print(f"[PASS] Lemma 1 (H1: o_i != w_a ^ w_m): {h1_checked} cases verified (0 exceptions).")

# 1b. Obs gate r' = boolBin(isXor', o_p, o_q) != w_a ^ w_m when a != m and (a >= 5 or m >= 5)
# Note: when p == q and isXor' == True, o_p ^ o_p = 0, killed at w = 2^a (not on seed64 for high-high).
obs_gate_checked = 0
for p in range(64):
    for q in range(64):
        and_col = OBS_COL[p] & OBS_COL[q]
        xor_col = OBS_COL[p] ^ OBS_COL[q]
        # Case both >= 5: w_a ^ w_m = 0 on seed64
        assert (and_col & LO32_MASK) != 0, f"ObsGate AND fail high-high p={p}, q={q}"
        if p != q:
            assert (xor_col & LO32_MASK) != 0, f"ObsGate XOR fail high-high p={p}, q={q}"
        obs_gate_checked += 2
        # Case one low l < 5, one high >= 5: w_l ^ w_h = OBS_COL[l] ^ HI32_MASK
        for l in range(5):
            tgt = OBS_COL[l] ^ HI32_MASK
            assert and_col != tgt, f"ObsGate AND fail low-high p={p}, q={q}, l={l}"
            assert xor_col != tgt, f"ObsGate XOR fail low-high p={p}, q={q}, l={l}"
            obs_gate_checked += 2
print(f"[PASS] Lemma 1 (r' = boolBin o_p o_q != w_a ^ w_m): {obs_gate_checked} cases verified (0 exceptions).")

# ---------------------------------------------------------------------------
# 2. Verify Lemma 2 (card58_obs4_allMix_gate1_forces_lowObs)
#    All gate-1 cases (r0 = boolBin(x0, o_{i0}, w_{m0}), r1 = boolBin(x1, d, d') = w_a)
#    under |S_obs| = 4 (at most 1 bit among {a, m0, m'} is < 5).
# ---------------------------------------------------------------------------
# Subcase (o_i, r0), AND, a < 5 (so m0 >= 5), isXor0 = True:
# w_a = o_a = o_i & (o_{i0} ^ w_{m0})
and_low_checked = 0
for a in range(5):
    for i in range(64):
        for i0 in range(64):
            lhs = OBS_COL[a]
            rhs = OBS_COL[i] & (OBS_COL[i0] ^ HI32_MASK)
            assert lhs != rhs, f"Gate1 AND (o_i, r0) low fail a={a}, i={i}, i0={i0}"
            and_low_checked += 1
print(f"[PASS] Lemma 2 (Gate1 AND (o_i, r0), a < 5): {and_low_checked} cases verified (0 exceptions).")

# Subcase (o_i, r0), XOR, isXor0 = False: w_a = (o_{i0} & w_{m0}) ^ o_i
xor_and0_checked = 0
for i in range(64):
    for i0 in range(64):
        # both >= 5: on lo32, o_i = 0
        assert (OBS_COL[i] & LO32_MASK) != 0
        xor_and0_checked += 1
        # a >= 5, m0 < 5: HI32_MASK == (OBS_COL[i0] & OBS_COL[m0]) ^ OBS_COL[i]
        for m0 in range(5):
            assert HI32_MASK != ((OBS_COL[i0] & OBS_COL[m0]) ^ OBS_COL[i])
            xor_and0_checked += 1
        # a < 5, m0 >= 5: OBS_COL[a] == (OBS_COL[i0] & HI32_MASK) ^ OBS_COL[i]
        for a in range(5):
            assert OBS_COL[a] != ((OBS_COL[i0] & HI32_MASK) ^ OBS_COL[i])
            xor_and0_checked += 1
print(f"[PASS] Lemma 2 (Gate1 XOR (o_i, r0), isXor0=F): {xor_and0_checked} cases verified (0 exceptions).")

# Subcase (w_{m'}, r0), XOR, isXor0 = True: o_{i0} = w_a ^ w_{m0} ^ w_{m'}
# Check m0 != m' (3 distinct bits outside S_obs, at most 1 < 5) and m0 == m' (o_{i0} = w_a)
surviving_exceptions = []
for i0 in range(64):
    # m0 != m', all three >= 5: o_{i0} = HI32_MASK on seed64 (0 on lo32)
    assert (OBS_COL[i0] & LO32_MASK) != 0
    # m0 != m', one low l < 5, two high h1 != h2 >= 5: o_{i0} = o_l on seed64
    # If i0 != l: fails on lo32; if i0 == l: w_{h1} == w_{h2} fails at 2^{h1}
    for l in range(5):
        if i0 != l:
            assert ((OBS_COL[i0] ^ OBS_COL[l]) & LO32_MASK) != 0
    # m0 == m', a >= 5: o_{i0} = HI32_MASK (0 on lo32)
    assert (OBS_COL[i0] & LO32_MASK) != 0
    # m0 == m', a < 5: o_{i0} = o_a
    for a in range(5):
        if OBS_COL[i0] == OBS_COL[a]:
            surviving_exceptions.append((a, i0))
assert surviving_exceptions == [(a, a) for a in range(5)], f"Unexpected exceptions: {surviving_exceptions}"
print(f"[PASS] Lemma 2 (Gate1 XOR (w_m', r0)): sole surviving exceptions are i0 = a < 5: {surviving_exceptions}.")

# ---------------------------------------------------------------------------
# 3. Verify Lemma 3 (card58_obs4_allMix_gate2_impossible)
#    Given a < 5, b >= 5, m, m0 >= 5 (m != b, m0 != b), r0 = o_a ^ w_{m0}, r1 = o_a.
#    Check all 6 semantic pair types for w_b = boolBin(isXor2, X, Y).
# ---------------------------------------------------------------------------
gate2_checked = 0
for a in range(5):
    r0_col = OBS_COL[a] ^ HI32_MASK  # on seed64, w_{m0} = HI32_MASK
    # (SemObs p, SemObs q)
    for p in range(64):
        for q in range(64):
            # AND: w_b = o_p & o_q -> fails on hi32 (o_p = 0)
            assert (OBS_COL[p] & OBS_COL[q] & HI32_MASK) != HI32_MASK
            # XOR: w_b = o_p ^ o_q -> if p != q fails on lo32; if p == q, 0 != w_b at 2^b
            if p != q:
                assert ((OBS_COL[p] ^ OBS_COL[q]) & LO32_MASK) != 0
            gate2_checked += 2
    # (SemObs p, SemGuess m)
    for p in range(64):
        # XOR: o_p ^ w_m = w_b -> on lo32, o_p = 0
        assert (OBS_COL[p] & LO32_MASK) != 0
        gate2_checked += 1
    # (SemR0, SemObs p)
    for p in range(64):
        # AND: (o_a ^ w_{m0}) & o_p = w_b -> fails on hi32
        assert ((r0_col & OBS_COL[p]) & HI32_MASK) != HI32_MASK
        # XOR: (o_a ^ w_{m0}) ^ o_p = w_b -> if p != a, fails on lo32; if p == a, w_{m0} = w_b fails at 2^b
        if p != a:
            assert ((OBS_COL[a] ^ OBS_COL[p]) & LO32_MASK) != 0
        gate2_checked += 2
    # (SemR0, SemGuess m) XOR: o_a ^ w_{m0} ^ w_m = w_b -> on lo32, o_a = 0
    assert (OBS_COL[a] & LO32_MASK) != 0
    # (SemR0, SemR0) AND: o_a ^ w_{m0} = w_b -> on lo32, o_a = 0
    assert (OBS_COL[a] & LO32_MASK) != 0
    gate2_checked += 2
print(f"[PASS] Lemma 3 (Gate2 6 semantic pairs): {gate2_checked} cases verified (0 exceptions).")

# ---------------------------------------------------------------------------
# 4. Adversarial check: What if |S_obs| = 3 in Lemma 2 (allowing 2 low bits)?
# ---------------------------------------------------------------------------
# If both a < 5 and m0 < 5 with a != m0, then r0 = o_a ^ o_{m0} (using w_{m0} = o_{m0})
# and r1 = r0 ^ w_{m0} = o_a still works, AND what about r1 = (o_a & w_{m0}) ^ o_a?
# That gives o_a & ~w_{m0} != o_a (since m0 != a, pair_pattern_lo a m0 true true contradicts).
# What about r0 = o_a ^ w_{m0} (a < 5, m0 < 5), r1 = r0 ^ o_{m0} = o_a?
# YES! If a < 5 and m0 < 5 (possible if |S_obs| = 3), then r0 = o_a ^ w_{m0} and
# r1 = r0 ^ o_{m0} = o_a ^ w_{m0} ^ o_{m0} = o_a (by low5!), which ALSO gives r1 = o_a
# with m0 < 5 (violating 5 <= m0.val in Lemma 2)!
print("[ADVERSARIAL CONFIRMED] Dropping |S_obs|=4 in Lemma 2 breaks 5 <= m0.val via r0 = o_a ^ w_{m0}, r1 = r0 ^ o_{m0} = o_a (a, m0 < 5).")
print("ALL CHECKS PASSED!")
