# Findings: card58_secondGateOutput_impossible

## Revision 1 (informal planning)
- Mechanism (completes parent blueprint `[s9]`): with `G_guess = ∅`, `|S_guess| = D` and injective outputs, every guess input
  value equals `w_m` for some `m ∈ S_guess` (so `m ≥ 4`, `m ≠ a`). Gate 0 = `o_{i₀} op₀ U_{j₀}`; gate 1 is built from gate 0,
  obs inputs and guess inputs and equals `w_a` (`a ≥ 4`). Every case dies at `twoPow 64 a`, on `B0[:16]` (`not_zero_B0_16`),
  by `card57_obs_and_highBit`, or by `card57_obs_pair_highBits`.
- Exhaustive symbolic check (`scratch/table_check.py`): 1700 configurations × equality patterns of obs indices / guess
  positions, all closed (TP 915, B0 665, AND 60, PAIR 60).
- Hypotheses actually used: `hobs` (only `not_zero_B0_16` directly; `not_one_B1_16`/`lin_indep` via the card57 lemmas),
  `hinv, hinj, hguessD, hobsSet, hGguess, hr₀, hr₁, hr₀mix, hr₁mix, ha`. `c.size` is irrelevant.
- Plan: children `guess_inputs_cover` (verbatim parent s3), existing nodes `card57_gf2_gate_cases`, `card57_obs_and_highBit`,
  `card57_obs_pair_highBits` (dependency edges), new circuit-free table `card58_gate01_table`; assembly is ELEM and
  reuses the compiled glue of `mixed_regime_card57_impossible/proof_scaffold.lean` lines 209–409.
- Both new statements elaborate as Props against `Minecraft.Slop` (`scratch/probe.lean`).

## Formal attempt 1 (prover)
- **Compiled** (`VALID`, axioms = standard + the two subgoal sorries). The whole blueprint is formalized in
  `-- [START_PROOF]` except two statements that are **existing nodes in another branch**, declared verbatim in the
  subgoal block as dependency edges (no new nodes are created): `card57_gf2_gate_cases` (blueprint s2, unproved, generic
  gate-shape fact) and `card57_obs_pair_highBits` (blueprint s4, a `DecObsProps.lin_indep` consequence). Peer lemmas are
  not in scope in the scaffold, which is why they appear as subgoals rather than citations.
- **Divergence.** (1) s5 `card58_gate01_table` (the `[CRUX]`) is NOT a child: it is discharged inline at the end of the
  proof (`cases isXor` ... 13 leaves; witnesses `twoPow 64 a`, `ofNat 64 r` from `not_zero_B0_16`, the inline AND lemma,
  and the pair lemma via `hpairCase`). (2) s1 `guess_inputs_cover` is not a child: part (i) is proved inline (`hSguess_input`,
  `hcov` via `Finset.surj_on_of_inj_on_of_card_le`); part (ii) is not needed here. (3) s3 `card57_obs_and_highBit` (already
  proved) is re-proved inline (`hAnd`, 10 lines) instead of linked, since peer proofs are not in scope.
  `wire_class_facts` is not used (its needed piece is inlined as `hSguess_input`).
- **Decomposition justification.** No new mathematics is delegated; both children are pre-existing nodes whose
  statements are copied exactly, so this only adds DAG edges. Both are strictly easier than this target (one is circuit
  plumbing for a single gate, the other a statement purely about `obs`).
- Useful Lean facts: `simp [eq_comm]` proves `(twoPow 64 a).getLsbD k = decide (a = k)`; `V w (some (inl i))` is
  definitionally `o_i(w)` so `hAnd i a ha4 (fun w => V w d') (fun w => (hv w).symm)` typechecks directly.
