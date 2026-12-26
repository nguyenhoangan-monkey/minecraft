# Findings: card57_allMix_out12_outJ_D58_and_impossible

## Informal plan, Revision 1
1. Target is true. Bit-exact `decorationObs 1 1` check (`scratch/real_obs_check.py`, U arbitrary
   pointwise, T = B0 ∪ B1 ∪ {2^a, 2^b, 2^a⊕2^b}) finds 0 realisable (gate 1, gate 2) pairs, even with
   no mixing constraint on gate 2.
2. Gate 1 (= w_a) dichotomy, valid for ANY obs with DecObsProps11 (all refutations on B1 words):
   either (α) U = w_a ⊕ o_{i₁} (gate 1 = o_{i₁} ⊕ U) or (β) o_{i₀} ∧ U = w_a ⊕ w_m (gate 1 = g0 ⊕ w_m).
   Needs only that one input of gate 1 is o_i or gate 0 (gate-1 mixing); without it, (w_m, U) XOR and
   (U, U) AND survive pointwise.
3. `lin_indep` is NOT needed: every XOR-linear gate-2 case dies on S_b = B0 ∪ {2^b} (shapes 0, o_p,
   o_p⊕o_q, o_{i₀}∧o_{i₁}, (o_{i₀}∧o_{i₁})⊕o_l refuted by pair_11_B0 / pair_01_B0 / 2^b).
4. Case β, one-U XOR at gate 2: f = o_{i₂} → B0 (pair_11_B0 i₀ i₂); f = w_{m'} → 2^a (needs m' ≠ a);
   f = w_a or gate 0 → 2^a ⊕ 2^b. (U, U) AND → 2^a via hβ.
5. Plan: s1 plumbing [ELEM] (compiled haves in parent proof_scaffold.lean), three circuit-free
   [LEMMA]s: andOut12_gate1_dichotomy, andOut12_alpha_gate2_impossible, andOut12_beta_gate2_impossible.
   Source: parent blueprint nodes/card57_allMix_impossible/scratch/blueprint.md step s6 (simplified).

## Formal proof (prover, attempt 1): PROVED DIRECTLY, empty subgoal block
- Divergence: blueprint [LEMMA]s s2/s3/s4 were not split out; they are discharged inline in
  `-- [START_PROOF]` as `hA` (s2, gate-1 dichotomy on B1 words), `hshape` (b-low-word shape lemma,
  shapes 0 / o_p / o_{i₀}&&o_{i₁}, shared by s3 XOR and s4 XOR), `hclsα` (s3: shape + "vanishes where
  w_b = 1" per class) and `hclsβ` (s4: U, or shape + vanish word + a word refuting U = w_b ^^ input).
  No [CRUX] was tagged; all case work lives in those four `have`s.
- Compiled first try; axioms: propext, Classical.choice, Quot.sound.
