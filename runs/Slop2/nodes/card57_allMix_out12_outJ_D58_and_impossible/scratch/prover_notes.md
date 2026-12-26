# Prover notes: card57_allMix_out12_outJ_D58_and_impossible

Notation: w_k = w.getLsbD k, o_i = (obs w).getLsbD i, U = W.digit w α₀, J = guessInIndices c.
Test words: B0 r = ofNat r (high bits 0), B1 r = allOnes ^^^ ofNat r (high bits 1),
2^t = twoPow t, ab = 2^a ^^^ 2^b. "b-low" word: every bit s >= 5, s != b is 0 (B0 r and 2^b are b-low).

Idea: classify every wire feeding gates 1 and 2 into a function class, pin U down via gate 1,
then refute gate 2 by test-word evaluation (same as blueprint s1-s5; done inline, no subgoals).

0. Pigeonhole: J has 57 elements, α₀ ∉ J, D <= 58, so every e ∉ J equals α₀.
   Input wires: o_i, or a J digit = w_m (m>=5, m != a, b), or U.
   Gate-1 inputs (index < 1): o_i, w_m, U, G0 = o_{i₀} && U. An obs-using one is o_i or G0.
   Gate-2 inputs (index < 2): the above or gate 1 = w_a.

1. Gate 1 = w_a = P op V, P obs-using.
   AND: P vanishes on a B1 word (pair_00_B1 i i or i₀ i₀) while w_a = 1. Contradiction.
   XOR (all on B1 words where w_a = w_m = 1):
   (o_i,o_j): pair_00_B1 i j: 1 = 0^0.   (o_i,w_m): pair_11_B1 i i: 1 = 1^1.
   (o_i,U): case α: U = w_a ^ o_i.        (o_i,G0): pair_00_B1 i₀ i: 1 = 0^(0&&U).
   (G0,o_j): pair_00_B1 i₀ j.             (G0,w_m): case β: o_{i₀}&&U = w_a ^ w_m.
   (G0,U): pair_11_B1 i₀ i₀: 1 = U^U.     (G0,G0): pair_00_B1 i₀ i₀: 1 = 0^0.

2. Shape lemma (b-low words). If on b-low words F,G each equal one of {0, o_p, o_{i₀}&&o_{i₁}}
   and w_b = F ^ G everywhere, contradiction: at B0 r, F^G = 0; at 2^b, F^G = 1.
   (0,0),(Q,Q): 0 at 2^b. (0,o_p): pair_11_B0 p p. (0,Q): pair_11_B0 i₀ i₁.
   (o_p,o_q): p=q -> 0 at 2^b; else pair_01_B0 p q.
   (o_p,Q): p != i₀: pair_01_B0 i₀ p; p = i₀, i₁ != i₀: pair_01_B0 i₁ i₀; p=i₀=i₁: 0 at 2^b.
   Symmetric cases identical.

3. Case α (U = w_a ^ o_{i₁}). Each gate-2 class F has (shape) and (factor: some w with w_b = 1, F w = 0):
   o_i: shape o_i; B1 of pair_00_B1 i i.   w_m (m != b), w_a: shape 0; 2^b.
   U: shape o_{i₁} (w_a = 0 on b-low); B1 of pair_11_B1 i₁ i₁ (U = 1^1 = 0).
   G0: shape o_{i₀}&&o_{i₁}; B1 of pair_00_B1 i₀ i₀.
   AND: factor of first input. XOR: shape lemma.

4. Case β (o_{i₀}&&U = w_a ^ w_m, m >= 5, m != a, b). So G0 = w_a ^ w_m. Each gate-2 class is U or
   non-U with (shape in {0, o_p}), (factor), (kill: some w with (o_{i₀} && (w_b ^ F)) != w_a ^ w_m):
   o_i: shape o_i; B1; kill at B0 of pair_11_B0 i₀ i: 1&&(0^1) = 1 != 0.
   w_{m'} (m' != a,b): shape 0; 2^b; kill at 2^a: o&&(0^0) = 0 != 1.
   G0 = w_a^w_m: shape 0; 2^b; kill at ab: o&&(1^(1^0)) = 0 != 1.
   w_a: shape 0; 2^b; kill at ab: o&&(1^1) = 0 != 1.
   AND: if some input non-U, its factor. (U,U): w_b = U, so U(2^a) = 0; hβ at 2^a: 0 = 1^0.
   XOR: both non-U -> shape lemma (i₁ := i₀). (U,U): w_b = 0 at 2^b. One U, other F non-U:
   U = w_b ^ F; substituting in hβ at F's kill word gives the contradiction.
