# Findings: card58_firstMixedOutput_impossible

## Revision 1 (informal planning)
- Plan follows parent blueprint step s7 (`nodes/mixed_regime_card58_impossible/scratch/blueprint.md`).
- Counting under the node hypotheses: `|S_obs| >= 3` always; if some obs-only gate exists then
  `|G_obs| = 1, |G_const| = 0, |G_mix| = 2, S_obs = {0,1,2,3}`.
- Hence in the leaf `o_i = w_a ^^ w_m` (a mixed output, m guess-only output) one has `4 <= a or 4 <= m`, and
  this relation is refuted by the fields `not_zero_B0_16` (both >= 4), `pair_not_imp_w4` (other = 4),
  `pair_not_imp_hi` (other >= 5), using `low_lt4` for the low index. No `lin_indep` needed. Verified on all
  257280 triples with the real table (scratch/test_cases.py).
- `o_p && o_q = w_a ^^ w_m` (a != m, both >= 4) refuted by `pair_and_not_zero_B0` / `not_one_B0_hi16`.
- Guess inputs are covered by guess-only outputs (no guess gate, |S_guess| = D, injective outputs), so a
  guess input evaluates to `w_m` on the inversion witness; `digitBits` itself is never needed.
- Children: card58_guess_cover, card58_witness_bits, card58_firstMixed_shape, card58_obsGate_inputs,
  card58_obs_xor_relation, card58_obs_and_pair; dependencies on live nodes card57_gf2_gate_cases and
  card57_obs_pair_highBits.

## Formal attempt 1 (prover)
**Mathematical Strategy.** Blueprint s9 as written: evaluate on the inversion witness, first mixed gate
`r0 = u_j op Y`, `u_j` is a guess-only output `m` so `w_a = w_m op T(w)`; `and` dies at `twoPow a`; xor
leaves reduce to forbidden obs relations, with counting giving the position constraints.

**Proposed Lemmas (subgoal block).** Only the two existing live nodes, statements copied verbatim:
`card57_gf2_gate_cases` (gate shape: const or binary of earlier wires) and `card57_obs_pair_highBits`.
Both are cited by the glue (`card57_gf2_gate_cases` twice: for `r0` and for `r'`).

**Integration / Divergence.** Blueprint children s2 (`card58_guess_cover`), s3 (`card58_witness_bits`),
s4 (`card58_firstMixed_shape`), s5 (`card58_obsGate_inputs`), s6 (`card58_obs_xor_relation`) and
s8 (`card58_obs_and_pair`) are NOT spawned: each is proved inline as a named `have`
(`guess_cover`, `witness_bits`, `hshape`, `hobsGate`, `obs_xor_rel`, `obs_and_rel`) in START_PROOF,
together with bit facts `bf_hi` (ofNat r has no bit >= e when r < 2^e), `sf1` (bit k>=5 of seed64 r is
`decide (32 <= r)`), `bf4`. s6 was proved slightly stronger (no `a != m` hypothesis). The blueprint has no
[CRUX]; the combination s9 is in START_PROOF. No new nodes are created by this submission; this is not a
reduction of the target, just the two pre-existing dependencies the plan already named.
`wire_class_facts` is not in scope in the scaffold header, so s2's "guess outputs are guess inputs" step
was re-derived inline (same argument as the root proof's `hSguess_input`).
Useful Lean facts: `Finset.surj_on_of_inj_on_of_card_le`, `Nat.testBit_two_pow_add_eq`,
`BitVec.getLsbD_ofNat`, `BitVec.getLsbD_allOnes`; `∀ k : Fin 64, k.val < 4 → k ∈ {0,1,2,3}` by `decide`
(`simp [Fin.ext_iff]` hits max recursion on such goals).
