# Findings: obsGate_cone_output_four

## Revision 1 (informal planning)
1. The target splits into an obs-free syntactic shape lemma and circuit-free semantic lemmas.
   `obsGate_small_cone_shapes`: an obs-only gate `r` with at most one earlier `G_const ∪ G_obs`
   gate computes, as a function of an arbitrary input vector `x`, one of
   (S-aff) `x_{i₁} ⊕ … ⊕ x_{i_m} ⊕ b` with `m ≤ 3` and `b = true` only if some `G_const` gate
   precedes `r`; (S-and) `x_i ∧ Y x`; (S-ax) `(x_i ∧ x_j) ⊕ x_l`, where `x_i = x (Fin.castAdd D i)`.
   Checked exhaustively on all ≤ 3-gate programs over 4 obs + 1 guess abstract inputs
   (559,552 gate checks, 0 violations; `scratch/test_cases.py`). Both hypotheses are needed:
   dropping the constant-provenance condition gives 1,128 violations, dropping `hsmall` 2,496
   (`scratch/control_*.py`).
2. Semantic eliminations: `obs_affine_ne_bit` (E1, `lin_indep`), existing node
   `card57_obs_and_highBit` (E2, `not_one_B1_16`), `obs_and_xor_ne_bit` (E3,
   `pair_not_imp_hi/w4`). On the real observation the only surviving form is `o_4 ⊕ 1 = w_4`.
3. Generic gate decomposition reuses the existing node `card57_gf2_gate_cases` (DAG edge) instead
   of the parent's `program_trace_gate_lines`; a convenient intermediate for the shape lemma is
   `guessFree_gate_cases` (statement in `scratch/blueprint.md`, s2 (A1); elaborates).

## Revision 1 (formal prover)
**Mathematical Strategy.** Evaluate gate `r` along a chosen inverting guess `gw w`: bit `k` of
`hinv` gives `trace (inputWires rs (obs w) (gw w)) (gate r) = w_k` for all `w`, and obs inputs read
`(obs w)_i` (`inputWires_castAdd`, `RawBits.toBits` is `id` on `u64`). Then the three shapes of the
syntactic lemma are eliminated semantically.

**Proved inline in this node (no longer children):**
- blueprint s3 / E1 (`obs_affine_ne_bit`, specialised to `|L| ≤ 3`): via `lin_indep` with an opaque
  `mask : List (Fin 64) → u64` (`mask [] = 0`, `mask (i :: L) = twoPow i ^^^ mask L`); (M1) inner
  product of `mask L` xor `b` is the affine fold, (M2) weight ≤ |L|; `k ≥ 5` uses (Sd) bit `j ≥ 5` of
  `seed64 s` is `decide (32 ≤ s)`; `k = 4` uses `mask (4 :: L)`, `!b`, and `low_eq4`.
- blueprint s4 / E2 (`card57_obs_and_highBit` content): `not_one_B1_16`.
- blueprint s5 / E3 (`obs_and_xor_ne_bit`): `pair_not_imp_hi` / `pair_not_imp_w4`.
- Local copies of `gf2Dot_zero/xor/unit` (CircuitIR is not imported in the scaffold header).
- Lean gotcha: passing `L.foldr ... 0#64` to `lin_indep` elaborates `List.foldr` at `β := u64`,
  and comparing it with a `BitVec 64` version timed out in `isDefEq`; the opaque `mask` avoids it.

**Proposed Lemmas.** One child, `obsGate_small_cone_shapes` (statement verbatim from blueprint s2).

**Divergence.** Blueprint steps s3, s4, s5 are proved in `-- [START_PROOF]` instead of being
children; s1 (`card57_gf2_gate_cases`) is not cited by this glue and is left to the s2 node (the
blueprint already says it is used only inside s2). No `[CRUX]` was marked; the remaining
difficulty (the syntactic case table A1-A3) lives in the child `obsGate_small_cone_shapes`.
**Reduction:** the one-child split trades the semantic target (obs, `hinv`, `DecObsProps`) for a
purely syntactic, obs-free statement about which Boolean function a guess-free GF(2) gate with
at most one earlier const/obs gate computes; every semantic step is discharged here.
