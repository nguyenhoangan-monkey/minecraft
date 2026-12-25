# Prover notes: card57_obs_and_highBit

Idea: specialize the universal identity at one witness.

Suppose h : ∀ w, (o_i(w) && Y w) = w_x with 4 ≤ x < 64.
Take r : Fin 16 from hobs.not_one_B1_16 i, so o_i(w) = false for w := allOnes 64 ^^^ ofNat 64 r.
Then LHS = false && Y w = false.
RHS: w_x = allOnes_x xor (ofNat r)_x = true xor (x < 64 && r.testBit x) = true xor false = true,
since r < 16 = 2^4 ≤ 2^x gives r.testBit x = false.
So false = true, contradiction. Closed.
