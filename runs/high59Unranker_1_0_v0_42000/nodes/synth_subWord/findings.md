# Findings: synth_subWord

## Revision 1 (informal planner)

- Route: `A - B = A + (B ^^^ allOnes w) + (ofBool true).setWidth w` (two's complement; exhaustively
  checked for w ≤ 8 in `scratch/check.py`, 0 mismatches, includes w = 0). Then
  `synth_xorConstWord B (allOnes w)` (w gates) + `synth_adc A NB (fun _ => true)` (5w gates),
  composed with `Synthesis.trans`, `w + 5w ≤ 6w`. Source root blueprint step s8.
- Lean names confirmed by `#check`: `BitVec.sub_eq_add_neg`, `BitVec.neg_eq_not_add`
  (`-x = ~~~x + 1#w`), `BitVec.xor_allOnes`, `BitVec.add_assoc`, `BitVec.toNat_setWidth`,
  `BitVec.toNat_ofBool`, `BitVec.toNat_ofNat`, `Synthesis.trans`.
- `(ofBool true).setWidth w = 1#w` holds also at w = 0; prove via `toNat` (`1 % 2^w` both sides),
  not via `setWidth_ofNat_one_eq_ofNat_one_of_lt` (needs `0 < v`).
- Child: `synth_adc` (shared live node, statement verbatim) — dependency edge only.

## Formal prover (attempt 1)

- Glue compiles (verifier valid). Identity proof that works:
  `rw [BitVec.xor_allOnes, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp`.
- Proved nodes (e.g. `synth_xorConstWord`) are NOT in the immutable header; to cite one, redeclare it
  verbatim in the subgoal block (edge to the proved node).
- Reduction (blueprint-planned, single content-bearing child): subtraction of words is reduced to
  addition with carry-in via two's complement. Subgoal block: `synth_xorConstWord` (already proved,
  reused by name) and `synth_adc` (existing shared node, verbatim). The `[LEMMA]` s3 = `synth_adc`;
  there is no `[CRUX]` on this node — all of s1, s2, s4, s5 are discharged inline in `-- [START_PROOF]`.
  No divergence from the blueprint.
