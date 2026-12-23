# Prover Log: johnSeedTheorem_of_low5_forward_coset

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin / scratch/probe.lean
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for johnSeedTheorem_of_low5_forward_coset in phase formal
- [PLAN] Read blueprint.md, findings.md, Definition.lean, Statements.lean, Reconstructor.lean, Unranker.lean, CircuitIR.lean. Decided to prove directly inside `-- [START_PROOF]` using a local `AffineLUTOp.lut` vector combinator (keeping `-- [START_SUBGOALS]` and `-- [START_DEFINITIONS]` empty).
- [SEARCH] `lean_search_tool_bin` offline in sandbox; probed live environment via `scratch/probe.lean`: confirmed `Nat.testBit_div_two_pow`, `Cslib.Circuits.Circuit.{eval,cost}_{append,comp,wiring}`, `lutCost (w := 2/3)` table bounds by `decide`, and direct `rfl` evaluation of `AffineLUTOp.lut` / `Gf2Op.and` gates.
- [ERROR] First full compile had `simp` rewriting `getLsbD` to `getElem` and `let rec lutVec`/`andAll` not reducing in tactic mode -> Fix: use `rw`/`simp only` for `getLsbD` equalities and replace `let rec` with existential induction helpers `hlutVec` and `handAll`.
- [ERROR] Second compile had 3 minor issues (`and_self` in `T1`, explicit `: Fin 64` binder in `decide_eq_true`, shared `muxTable` def for syntactic `rw [hmux_tbl]`) -> Fix: applied all 3 edits.
- [VERIFY] `lean_verifier_tool_bin --target_name=johnSeedTheorem_of_low5_forward_coset` passed (`is_valid: true`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`).
