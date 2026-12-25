# Prover notes: card57_obs_eq_highBits

Idea: a single witness from `hobs.not_zero_B0_16 i`.

(BF2) For r < 16 and k >= 4, bit k of `BitVec.ofNat 64 r` is false, since r < 16 = 2^4 <= 2^k,
so `Nat.testBit r k = false` (Nat.testBit_lt_two_pow), and getLsbD_ofNat gives `decide (k<64) && false = false`.

Part 1: assume o_i(w) = w_p for all w. Take r with o_i(ofNat r) = true. Then true = (ofNat r)_p = false. Contradiction.
Part 2: same, RHS = false ^^ false = false. p ≠ q unused.
