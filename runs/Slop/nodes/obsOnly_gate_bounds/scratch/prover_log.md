# Prover Log: obsOnly_gate_bounds

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for obsOnly_gate_bounds in phase formal
- [PLAN] Blueprint rev 1 is an explicit decomposition (s1-s7 [LEMMA], s8 [ELEM], no [CRUX]); early-decompose case: each [LEMMA] is a self-contained result named before compiling.
- [LEAN] Glue (s8) run 1: omega failed in Case A because `set T` did not rewrite s7's conclusion -> Fix: ascribe `hT1 : T.card ≤ 1`.
- [LEAN] Glue run 2: VALID (only the five `:= sorry` subgoals). Run 3: removed deprecated push_neg, VALID.
- [DECOMPOSE] 5 subgoals (s2, s3, s4, s6, s7 verbatim from blueprint); glue cites all five; s1/s5 left to s4/s7 planners (chain rule).
