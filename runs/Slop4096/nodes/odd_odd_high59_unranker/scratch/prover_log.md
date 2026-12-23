# Prover Log: odd_odd_high59_unranker

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for odd_odd_high59_unranker in phase formal
- [SEARCH] Found `List.Nodup.filterMap` via Loogle and verified 27 Mathlib/BitVec/Cslib signatures via batched `#check` probe (`scratch/probe2.lean`).
- [AUDIT] 4-point semantic self-audit passed on `odd_odd_per_coset_low_weight_shift` and `odd_odd_per_coset_parity_separator`: boundary odd-odd chunks (`(1, 2^64-1)`), explicit `hx, hz, hΔ0, hwt, hcf` hypotheses, zero restatement (2 distinct non-overlapping cruxes with `[s1]` + `[s2]` proved completely inline), strict typing.
- [ERROR] First verification of `proof_scaffold.lean`: (1) `^^` has lower precedence than `=`, so `a = b ^^ c` parsed as `decide (a = b) ^^ c = true` -> Fix: parenthesize `a = (b ^^ c)`; (2) `change` across `cHigh.eval` triggered `whnf` 4M heartbeat timeout unfolding `foldr`/`gatedDemux 5` -> Fix: rewrite explicitly with `Circuit.eval_comp`; (3) minor `Fin.append_left`/`Fin.append_right`, `0#5`, `simp [hdiv]`, `hp_eq` simp loop fixes.
- [DECOMPOSE-GATE] Strategy A+C decomposition follows the Plan of Record (`scratch/blueprint.md` Rev 1) and established impossibility barriers (`findings.md` §§2–5); `[s1]` (Strategy C algebraic normalization) and `[s2]` (Strategy A+C 62-gate gated-demux + sparse per-coset shift lifting) proved completely inline; 2 genuinely distinct open cruxes delegated (`odd_odd_per_coset_low_weight_shift` and `odd_odd_per_coset_parity_separator`), logged with Divergence entry in `findings.md`.
- [DECOMPOSE] 2 subgoals written in `-- [START_SUBGOALS]`; inline proof cites both and compiles with `"is_valid": true`, zero errors, zero linter warnings (`used_axioms`: `[propext, sorryAx, Classical.choice, Quot.sound]`).
- [SUBMIT] `state_manager_bin --action=submit` succeeded: recorded and verified formal decomposition sketch for `odd_odd_high59_unranker`.
