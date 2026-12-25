# Prover Log: regime_card57_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin (all cited Mathlib lemmas verified directly in scaffold compile: `Finset.card_filter_add_card_filter_not`, `Finset.card_univ`, `Fintype.card_fin`, `Finset.card_le_card`, `Finset.eq_univ_of_card`, `Finset.eq_of_subset_of_card_le`, `Finset.card_eq_zero`)
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for regime_card57_impossible in phase formal
- [AUDIT] Checked all 5 blueprint subgoals (`regime57_obs4_allMix_impossible`, `regime57_obs5_twoMix_noGuess_impossible`, `regime57_obs5_twoMix_oneGuess_impossible`, `regime57_obs5_threeMix_gate0Out_impossible`, `regime57_obs5_threeMix_gate0Unused_impossible`) against the 4-point semantic self-audit:
  1. Boundary & Counterexample: checked degenerate `rs.prod > 0` (from `CircuitInverts` at `w = 0`), `digitWidth rs` lower bounds (derived from `|J|` and extra wires), `c.size ∈ {2, 3}` in `twoMix_noGuess`, and `u < 5` in `obs4_allMix` (`u ∈ S_guess` vs `u ∈ S_mix`). All hold with no hidden hypotheses.
  2. Hypothesis Completeness: every needed hypothesis (`DecObsProps11`, `hprod`, `hsupp`, `hinv`, `hinj`, `hne` where needed, `hobsSub`/`hobsEq`, cardinality equalities, gate class equalities, gate 0 output/unused split) is explicit in each signature.
  3. Anti-Tautology & Genuine Progress: 5 mutually exclusive, parallel circuit-topology regimes realizing `[s2]`–`[s6]` of `scratch/blueprint.md` verbatim; each fixes a rigid gate/output partition and eliminates 4/5 of the structural complexity.
  4. Strict Typing: no `Nat` division or subtraction in any subgoal signature; `⟨0, by omega⟩` in gate-0 signatures uses `hsize3 : c.size = 3` in scope.
- [DECOMPOSE] 5 subgoals written realizing `scratch/blueprint.md` `[s2]`–`[s6]` verbatim; glue (`[s1]` + `[s7]`) cites all five and leaves `-- [START_DEFINITIONS]` empty.
- [VERIFY] First `lean_verifier_tool_bin` run returned `VALID` with one deprecation warning on `push_neg` -> Fix: replaced with `fun k hk => hgate0 ⟨k, hk⟩`; second run returned `VALID` with zero warnings in `-- [START_PROOF]`.
