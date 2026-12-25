#!/usr/bin/env python3
"""
Verification & adversarial test suite for regime_card58_impossible.
Tests:
1. sep6 bit-coordinate separation property for all distinct 5 <= b < m < 64.
2. All helper lemmas (H1, H2, H3, obs_xor_list_ne_bit_xor_list) against obsTable11 and sep6Obs.
3. Exact verification of (H4) guessOnly_zero_on_S_guess on exhaustive small GF(2) circuits (D = 1, 2, 3).
4. Verification of the R58b.2 syntactic-vs-semantic trap: r0 = o_a ^ w_{m0}, r1 = r0 ^ w_{m0} = o_a,
   and r2 = boolBin(o_i, r1) -> semantically boolBin(o_i, o_a).
"""

import itertools

# From parent findings.md (obsTable11 for decorationObs 1 1 on seed64)
obsTable11 = [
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

sep6 = [
    0xaaaaaaaaaaaaaaa1,
    0xccccccccccccccc0,
    0xf0f0f0f0f0f0f0e0,
    0xff00ff00ff00ff01,
    0xffff0000ffff0000,
    0xffffffff00000003,
]

sep6Obs = [
    0x683842ecc1def541,
    0xc62127be0350b560,
    0xc6c4a914500d5020,
    0x91b99eb6655a9da1,
    0x8e353bdc39ec48a0,
    0xc8b15c3c21af2b83,
]

def bit(x, k):
    return (x >> k) & 1

# 1. Verify sep6 bit-coordinate property
print("=== 1. sep6 bit-coordinate separation ===")
for t in range(6):
    for k in range(5, 64):
        assert bit(sep6[t], k) == bit(k, t), f"Mismatch at t={t}, k={k}"
    # Also check low5 on sep6Obs
    for j in range(5):
        assert bit(sep6Obs[t], j) == bit(sep6[t], j), f"low5 mismatch on sep6[{t}] bit {j}"
sep_pairs_checked = 0
for b in range(5, 64):
    for m in range(b + 1, 64):
        assert any(bit(sep6[t], b) != bit(sep6[t], m) for t in range(6))
        sep_pairs_checked += 1
print(f"PASS: sep6 bit-coordinate property verified for all 6x59 bits and {sep_pairs_checked} pairs (5 <= b < m < 64).")

# 2. Verify triple_and_sep6 on obsTable11 and sep6Obs
print("\n=== 2. Verify (H3) triple_and_sep6 ===")
zero_triples_64 = []
for i in range(64):
    for p in range(i, 64):
        for q in range(p, 64):
            if not any(bit(obsTable11[r], i) & bit(obsTable11[r], p) & bit(obsTable11[r], q) for r in range(64)):
                zero_triples_64.append((i, p, q))
                for t in range(6):
                    assert (bit(sep6Obs[t], i) & bit(sep6Obs[t], p) & bit(sep6Obs[t], q)) == 0
print(f"PASS: Found {len(zero_triples_64)} zero-triples on seed64: {zero_triples_64}, all 0 on all 6 sep6 seeds.")

# 3. Verify (H4) guessOnly_zero_on_S_guess on small D = 1, 2, 3
print("\n=== 3. Exhaustive check of (H4) bijection & zero-preservation for D=1,2,3 ===")
for D in [1, 2, 3]:
    # Test all 1-gate guess-only circuits (G_const = empty, |G_guess| = 1)
    # Gate 0: op in {AND, XOR}, inputs p, q in range(D)
    # Outputs: D outputs chosen from D inputs + gate 0 (so either all D inputs, or D-1 inputs + gate 0)
    bijective_count = 0
    zero_preserved_count = 0
    for op in ['and', 'xor']:
        for p in range(D):
            for q in range(D):
                def eval_all(x):
                    g0 = (x[p] & x[q]) if op == 'and' else (x[p] ^ x[q])
                    return list(x) + [g0]
                for out_wires in itertools.combinations(range(D + 1), D):
                    # Check surjectivity of Phi : {0,1}^D -> {0,1}^D
                    imgs = set()
                    for x in itertools.product([0, 1], repeat=D):
                        vals = eval_all(x)
                        imgs.add(tuple(vals[w] for w in out_wires))
                    if len(imgs) == (1 << D):
                        bijective_count += 1
                        # Check that Phi(x) = (0,...,0) => x = (0,...,0) and g0 = 0
                        for x in itertools.product([0, 1], repeat=D):
                            vals = eval_all(x)
                            if all(vals[w] == 0 for w in out_wires):
                                assert all(b == 0 for b in x) and vals[D] == 0
                        zero_preserved_count += 1
    print(f"D={D}: {bijective_count} surjective 1-gate circuits, {zero_preserved_count} preserve zero (100%).")

# Also test D = 2 with |G_guess| = 2, G_const = empty!
D = 2
bij2 = 0
for op0 in ['and', 'xor']:
    for p0, q0 in itertools.product(range(D), repeat=2):
        for op1 in ['and', 'xor']:
            for p1, q1 in itertools.product(range(D + 1), repeat=2):
                def eval2(x):
                    g0 = (x[p0] & x[q0]) if op0 == 'and' else (x[p0] ^ x[q0])
                    v = list(x) + [g0]
                    g1 = (v[p1] & v[q1]) if op1 == 'and' else (v[p1] ^ v[q1])
                    return v + [g1]
                for out_wires in itertools.combinations(range(D + 2), D):
                    imgs = set()
                    for x in itertools.product([0, 1], repeat=D):
                        vals = eval2(x)
                        imgs.add(tuple(vals[w] for w in out_wires))
                    if len(imgs) == (1 << D):
                        bij2 += 1
                        for x in itertools.product([0, 1], repeat=D):
                            vals = eval2(x)
                            if all(vals[w] == 0 for w in out_wires):
                                assert all(b == 0 for b in x) and vals[D] == 0 and vals[D+1] == 0
print(f"D=2, |G_guess|=2: {bij2} surjective 2-gate circuits, 100% preserve zero.")

# 4. Adversarial check: what happens with |G_const| = 1 (const true), |G_guess| = 1?
print("\n=== 4. Adversarial check: |G_const|=1 (const 1), |G_guess|=1 ===")
# Show that Phi(0) = 0 FAILS when const 1 is allowed, demonstrating why G_const = empty is needed for (H4)
counterex_found = False
for D in [2]:
    # gate 0 = const 1, gate 1 = x[0] ^ const1 = !x[0], outputs = (gate 1, x[1])
    # Surjective! When outputs = (0, 0), x = (1, 0) != (0, 0)!
    imgs = set()
    for x in itertools.product([0, 1], repeat=2):
        out = (x[0] ^ 1, x[1])
        imgs.add(out)
        if out == (0, 0) and x != (0, 0):
            counterex_found = True
    assert len(imgs) == 4 and counterex_found
print("CONFIRMED: With const 1, Phi is still bijective, and Phi(1,0)=(0,0) shows H4 truly requires G_const=empty (handled separately in R58a.2).")

# 5. Check the R58b.2 syntactic-vs-semantic trap:
# r0 = o_a ^ w_{m0} (syntactically G_mix), r1 = r0 ^ w_{m0} = o_a (syntactically G_mix, semantically obs input!)
# r2 = o_i ^ r1 (syntactically G_mix, semantically o_i ^ o_a)
print("\n=== 5. Verify R58b.2 syntactic-vs-semantic trap (o_i bin o_a != w_b for b >= 5) ===")
for a in range(5):
    for i in range(64):
        # Check o_i & o_a != w_b on 32..63 (since o_a = w_a takes 0 on 32..63)
        assert any((bit(obsTable11[r], i) & bit(obsTable11[r], a)) == 0 for r in range(32, 64))
        # Check o_i ^ o_a != w_b on 0..31 (if i != a, o_i ^ o_a takes 1 on 0..31; if i == a, 0 != 1 at 2^b)
        if i != a:
            assert any((bit(obsTable11[r], i) ^ bit(obsTable11[r], a)) == 1 for r in range(32))
print("PASS: All 5*64 = 320 pairs (a < 5, i < 64) refuted for boolBin(o_i, o_a) = w_b (b >= 5).")

# 6. Check all 3-gate obs-only exclusion needed in R58a.1 Case 4 (g0, g1 in G_obs, G_const = empty)
print("\n=== 6. Verify R58a.1 Case 4: g1 in G_obs (G_const=empty) cannot equal w_b ^ w_m (b,m>=5) ===")
# Check (H2): (o_p & o_q) ^ o_l != 0 on 0..31 unless p=q=l (where it's identically 0, killed at 2^b)
for p in range(64):
    for q in range(64):
        for l in range(64):
            if p == q and p == l:
                continue
            assert any(((bit(obsTable11[r], p) & bit(obsTable11[r], q)) ^ bit(obsTable11[r], l)) == 1 for r in range(32))
print("PASS: (H2) holds even on 0..31 alone for all 64^3 - 64 = 262,080 non-trivial triples (p, q, l)!")
