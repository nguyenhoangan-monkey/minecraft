# Findings: oneObs_r1_xor_obsAnd_impossible

## Informal phase, Revision 1
1. The target is TRUE and reduces to the test set B₀ ∪ {2^b} (B₀ = {ofNat 64 r | r : Fin 32}). There, every seed bit k ≥ 5 with k ≠ b is 0, so each wire collapses to 0, o_i, or o_p ∧ o_q, where (p, q) is the same for every occurrence.
2. A 3×3 case table using only `pair_11_B0`, `pair_01_B0`, and self-cancellation at the extra point refutes `f ⊕ g = 0 on B₀, = 1 at t`. This holds for an ARBITRARY extra point t, not just 2^b.
3. Hypotheses are essential:
   - Without `pair_01_B0`, a random model check finds satisfying configurations.
   - `hab` is needed: if a = b, then f = w_b ⊕ Y₀ and g = Y₀ satisfy hval.
   - `hb` is needed for hB0.
4. Degenerate p = q = l: (o_l ∧ o_l) ⊕ o_l ≡ 0, so it cannot be refuted on B₀ and must be killed at 2^b.
5. Plan: two children.
   - `obsAnd_wire_collapse` does the bit evaluation and uses no obs axioms.
   - `obsAnd_xor_table_impossible` is the pure DecObsProps11 table with a generic point t.
   - The glue is [ELEM].
6. Source: step s6 of the parent blueprint `nodes/card57_oneObs_impossible/scratch/blueprint.md`, checked and split.

## Formal phase
- PROVED directly (empty subgoal block). Axioms: propext, Classical.choice, Quot.sound.
- Divergence: the blueprint's two children `obsAnd_wire_collapse` (s1) and `obsAnd_xor_table_impossible` (s2) were not spawned. s1 is the local `hcol` and s2 is the 9-leaf `rcases` table at the end of the proof. No [CRUX] was tagged; everything is discharged in `-- [START_PROOF]`.
- Lean tip: `simp` rewrites `BitVec.getLsbD` to `getElem` (`x[i]`), so pair-witness facts `hr : (obs X).getLsbD i = …` must be applied with `rw` before `simp`.
