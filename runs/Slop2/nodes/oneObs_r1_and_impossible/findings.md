# Findings: oneObs_r1_and_impossible

## Informal phase (Revision 1)
- Target is true and elementary; planned with no decomposition (all [ELEM], see scratch/blueprint.md).
- Mechanism: `w_b = f ∧ g` forces `f = true` wherever `w_b = true`; test points are
  B_1 = {allOnes ^^^ ofNat 64 r : r < 32} (all bits ≥ 5 set) and `twoPow 64 b`.
  - f = o_i: `pair_00_B1 i i`. f = boolBin isXor_o o_p o_q: `pair_00_B1 p q` (p = q allowed).
  - f = w_m (m ≠ b): evaluate at 2^b.
  - f = w_a ^^ Y₀: on B_1, w_a = true so Y₀ = false on B_1; refuted by `pair_11_B1 i₀ i₀`,
    `pair_11_B1 p q` (AND), `pair_01_B1 p q` (XOR, p ≠ q); XOR with p = q gives f = w_a, refuted
    at 2^b using `hab` (essential: without it f = g = w_b is a model).
- `g`, `low_lt5`, `lin_indep`, B_0 fields are not needed.
- Probe-confirmed names: BitVec.getLsbD_xor/allOnes/ofNat/twoPow, Nat.testBit_lt_two_pow,
  Nat.pow_le_pow_right, Fin.val_ne_of_ne, Bool.{xor_self,xor_false,true_xor,and_eq_true}.
- Example_1_0.lean helpers (allOnes_xor_ofNat_getLsbD_true, twoPow_getLsbD_self/ne) are private;
  re-derive inline.
- Source: parent blueprint nodes/card57_oneObs_impossible/scratch/blueprint.md step s4.

## Formal phase
- PROVED directly (no subgoals), following the blueprint exactly; no divergence.
- Tactic notes for siblings: `simp [b.isLt]` closes `(twoPow 64 b).getLsbD b = true` (getLsbD_twoPow is
  a simp lemma); for `m ≠ b`, `simp [Fin.val_ne_of_ne hmb]` (orientation `m.val ≠ b.val` matters).
  B_1 high bits: `rw [getLsbD_xor, getLsbD_allOnes, getLsbD_ofNat, Nat.testBit_lt_two_pow hlt]; simp [h64]`.
