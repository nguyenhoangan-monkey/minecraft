# Prover notes: oneObs_r1_xor_linear_impossible

Idea: representation change (linear normal form over GF(2)) + one call to `hobs.lin_indep`.

1. Normal form. Every admissible wire h satisfies, for some M : u64 with wt M ≤ 2, e : Bool,
   m : Fin 64 with 5 ≤ m, m ≠ b:  h w = ⟨M, obs w⟩ ⊕ (e ∧ w_m) for all w.
   - h = o_i: M = 2^i, e = false, m = a (a ≥ 5, a ≠ b). wt ≤ 1.
   - h = o_p ⊕ o_q: M = 2^p ⊕ 2^q, e = false, m = a. wt ≤ 2 (support ⊆ {p,q}).
   - h = w_m: M = 0, e = true. wt = 0.
   - h = w_a ⊕ o_{i0}: M = 2^{i0}, e = true, m = a.
   - h = w_a ⊕ o_p ⊕ o_q: M = 2^p ⊕ 2^q, e = true, m = a.
   Uses gf2Dot_unit, gf2Dot_xor, gf2Dot_zero.
2. Combine: w_b = ⟨M1 ⊕ M2, obs w⟩ ⊕ (e1 ∧ w_{m1}) ⊕ (e2 ∧ w_{m2}); wt(M1⊕M2) ≤ wt M1 + wt M2 ≤ 4
   since supp(M1⊕M2) ⊆ supp M1 ∪ supp M2.
3. On seed64 r, every bit k with 5 ≤ k < 64 equals v := [32 ≤ r]. (r<32: ofNat r has no bit ≥ 5
   since r < 32 ≤ 2^k; r ≥ 32: allOnes ⊕ ofNat(r-32), bit k = true ⊕ false.)
   So v = X ⊕ (e1∧v) ⊕ (e2∧v), X := ⟨M, obs(seed64 r)⟩. Truth table: X ⊕ false ⊕ (¬(e1⊕e2) ∧ v) = false.
   Weight wt M + 0 + χ.toNat ≤ 4 + 0 + 1 ≤ 6. lin_indep ⇒ M = 0.
4. With M = 0, evaluate at w = 2^b: LHS bit b of 2^b = true; RHS = false ⊕ (e1 ∧ false) ⊕ (e2 ∧ false)
   = false since m1, m2 ≠ b. Contradiction.
Closed.
