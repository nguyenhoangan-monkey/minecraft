# Prover notes: oneObs_r1_and_impossible

Idea: monotonicity of AND (w_b = f && g ⇒ f = true wherever w_b = true), test points
u r := allOnes ^^^ ofNat r (r < 32; all bits ≥ 5 set) and e := twoPow 64 b (only bit b set).

- s1: (u r).getLsbD j = true for 5 ≤ j < 64 (r < 32 < 2^j so testBit false).
- s2: e.getLsbD b = true, e.getLsbD m = false for m ≠ b.
- s3: f (u r) = true for all r; f e = true.
- Cases on hf:
  1. f = o_i: pair_00_B1 i i gives r with o_i(u r) = false. Contradiction.
  2. f = boolBin isXor_o o_p o_q: pair_00_B1 p q; boolBin _ false false = false.
  3. f = w_m, m ≠ b: f e = false.
  4. f = w_a ^^ Y₀: on u r, w_a = true, so Y₀(u r) = false for all r.
     a. Y₀ = o_{i₀}: pair_11_B1 i₀ i₀ → true. Contra.
     b. Y₀ = boolBin: AND: pair_11_B1 p q → true. XOR, p ≠ q: pair_01_B1 → false^^true = true.
        XOR, p = q: Y₀ ≡ false, f = w_a, f e = false since a ≠ b.
Closed.
