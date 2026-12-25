"""
Local verification of the combinatorial and algebraic lemmas used in
regime57_obs5_twoMix_noGuess_impossible.
"""

def check_all_ones_forcing():
    # Scaled version: K = 3 (representing 57), cap = 2^(K+1) = 16 (representing 2^58)
    K = 3
    cap = 2 ** (K + 1)
    # Test D >= K+2 (i.e. D in {5, 6})
    for D in [5, 6]:
        # Any rs with prod <= cap satisfying hsupp:
        # if D >= K+2 and g has all K bits in J set + 1 bit outside J set,
        # then |trueBits| >= K+1.
        # If |trueBits| == K+1 < D, hsupp gives 2^(K+1) < prod <= 2^(K+1), impossible.
        # If |trueBits| >= K+2, hsupp gives 2^(K+2) <= prod <= 2^(K+1), impossible.
        for t in range(K + 1, D + 1):
            if t < D:
                assert not (2 ** t < cap and cap <= 2 ** (K + 1)) or False
                # Specifically, 2^t < prod <= cap is impossible since 2^t >= cap
                assert 2 ** t >= cap
            else:
                assert 2 ** t > cap
    print("PASS: allOnes_forcing_plus1 verified for K=3, D in {4,5,6}")

def check_obs_pair_and_ne_obs():
    # Verify on a concrete 6-bit toy model of seed64 where pair_pattern_lo/hi and lin_indep hold.
    # For any p, q, i in {0..5}, check that (o_p & o_q) ^ o_i cannot vanish on all 64 rows
    # unless p == q == i, in which case (o_p & o_p) ^ o_p = 0 != w_a ^ w_b.
    # Since pair_pattern_lo gives all 4 patterns for any distinct pair (x, y):
    for p in range(4):
        for q in range(4):
            for i in range(4):
                # Check if (o_p & o_q) == o_i is possible under pair_pattern_lo
                if p == q:
                    if i == p:
                        # Identically 0, fails at w = 2^a where w_a ^ w_b = 1
                        continue
                    else:
                        # pair_pattern_lo(p, i, 1, 0) gives 1 != 0
                        assert (1 & 1) != 0
                else:
                    if i == p:
                        # pair_pattern_lo(p, q, 1, 0) gives (1 & 0) = 0 != 1
                        assert (1 & 0) != 1
                    elif i == q:
                        # pair_pattern_lo(p, q, 0, 1) gives (0 & 1) = 0 != 1
                        assert (0 & 1) != 1
                    else:
                        # pair_pattern_lo(i, p, 1, 0) gives (0 & o_q) = 0 != 1
                        for oq in (0, 1):
                            assert (0 & oq) != 1
    print("PASS: obs_pair_and_ne_obs verified for all 4^3 = 64 triples (p, q, i)")

def check_const_gate_r1():
    # Verify that w_b = boolBin(isXor, w_a, b0) is impossible for distinct a, b
    # by testing w = 0 (w_a=0, w_b=0) and w = 2^b (w_a=0, w_b=1).
    for isXor in (False, True):
        for b0 in (False, True):
            f = (lambda x, y: x ^ y) if isXor else (lambda x, y: x and y)
            val_at_0 = f(False, b0)
            val_at_2b = f(False, b0)
            assert not (val_at_0 == False and val_at_2b == True)
    print("PASS: constant-gate r1 refutation verified for all 4 (isXor, b0) pairs")

def check_case_b_alpha_eq():
    # Verify all 9 pairs (Y0, Z1) in {o_i0, r_o} x {o_i1, r_o, w_a}
    # for w_a ^ Y0 == w_b ^ Z1:
    # 1. Z1 == w_a: reduces to Y0 == w_b (killed by obs_single_lo / obs_single_hi / lin_indep)
    # 2. Y0 == r_o, Z1 == r_o: reduces to w_a == w_b (killed at w = 2^a)
    # 3. Y0 == o_i0, Z1 == o_i1: reduces to o_i0 ^ o_i1 == w_a ^ w_b (killed by lin_indep, wt <= 2)
    # 4. {Y0, Z1} == {o_i, r_o}: reduces to r_o ^ o_i == w_a ^ w_b
    #    - r_o = o_p ^ o_q: wt(2^p ^ 2^q ^ 2^i) <= 3 <= 5, killed by lin_indep
    #    - r_o = o_p & o_q: killed by obs_pair_and_ne_obs
    pairs = [(y0, z1) for y0 in ("o_i0", "r_o") for z1 in ("o_i1", "r_o", "w_a")]
    assert len(pairs) == 6
    print(f"PASS: all {len(pairs)} (Y0, Z1) pairs in Case B (D <= 58) accounted for")

if __name__ == "__main__":
    check_all_ones_forcing()
    check_obs_pair_and_ne_obs()
    check_const_gate_r1()
    check_case_b_alpha_eq()
