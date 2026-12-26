# Prover notes: card57_oneConst_impossible

Notation: w_k = seed bit k, o_i = obs bit i, v(r) = decide (32 ≤ r) (= w_m(seed64 r) for m ≥ 5).

1. Topology. |S_mix| = 2 ≤ |G_mix| (mixed outputs are gates in G_mix, injectivity),
   |G_const| = 1, size ≤ 3 and the 4-class partition of gates give size = 3, |G_mix| = 2,
   G_obs = G_guess = ∅. Write G_mix = {p, q}, p ≠ q; WLOG r₀ < r₁ (main argument stated for any
   ordered pair, applied in both orders). Every gate k ∉ G_mix lies in G_const, hence has empty
   wire support, hence (trace_congr) evaluates to a constant.
2. Outputs. (S_mix).image outputs ⊆ (G_mix).image gate, equal cardinality 2, so equal: there are
   a, b ∈ S_mix with outputs a = gate r₀, outputs b = gate r₁; a ≠ b. S_obs = {0..4} and the
   output classes are disjoint so a, b ≥ 5 and every m ∈ S_guess has m ≥ 5, m ≠ a, m ≠ b.
   J = guessInIndices c has |J| = 57 and each j ∈ J has digit j = w_m with m ∈ S_guess.
3. Gate r₀ = boolBin(x, y) with x, y inputs or gates k < r₀ (k ∉ G_mix → empty support).
   Support of r₀ = supp x ∪ supp y uses obs and guess, singletons/empties force x, y inputs, one
   obs (i₀) and one guess (α₀) (commute if needed). AND: w_a = o_{i₀} ∧ _, refuted on B1 seed with
   o_{i₀} = 0 (pair_00_B1). XOR: digit α₀ = w_a ⊕ o_{i₀}. If α₀ ∈ J, digit α₀ = w_m (m ≥ 5):
   on B0 seed with o_{i₀} = 1 (pair_11_B0) all high bits are 0: 0 = 0 ⊕ 1. So α₀ ∉ J.
4. hforce1 J: forcing branch: B1 seed with o_{i₀} = 0: all J digits = 1 (high bits 1), so
   digit α₀ = 0, but = w_a ⊕ o_{i₀} = 1. Else digitWidth ≤ 58, insert α₀ J has 58 elements so
   is univ: every digit index is in J or equals α₀.
5. Gate r₁ = boolBin(u, v), each arg z is: obs input o_i; guess input (j∈J → w_m; j = α₀ →
   w_a ⊕ o_{i₀}); gate r₀ → w_a; gate k ∉ G_mix → constant d.
   Affine predicate Aff n f: f = dot(M, obs w) ⊕ s(w) ⊕ d, wt M ≤ n, s(seed64 r) = e ∧ v(r),
   s(2^b) = 0. Closed under ⊕ (weights add). Each arg is Aff 1.
   Barrier: Aff n (w_b), n ≤ 4, impossible: on seed64, dot(M,obs) ⊕ d ⊕ (¬e ∧ v) = 0, weight
   ≤ 4+1+1 = 6, lin_indep gives M = 0, d = 0, e = 1; at w = 2^b: 1 = 0 ⊕ 0 ⊕ 0.
   XOR: w_b is Aff 2: contradiction. AND: each arg is "killable" (∃ w, w_b = 1 ∧ z = 0) or
   identically true: o_i (pair_00_B1), w_m/w_a (2^b), w_a ⊕ o_{i₀} (pair_11_B1: 1 ⊕ 1),
   const false (2^b), const true (identically true). If one killable → 1 = 0; both identically
   true → w_b ≡ 1, false at w = 0.
