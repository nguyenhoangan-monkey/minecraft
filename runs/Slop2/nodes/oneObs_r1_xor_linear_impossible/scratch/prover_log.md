# Prover Log: oneObs_r1_xor_linear_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for oneObs_r1_xor_linear_impossible in phase formal
- [REUSE] Names already confirmed by the informal phase probe (scratch/probe.lean): gf2Dot_unit/xor/zero, BitVec.getLsbD_*.
- [SEARCH] Skipped lean_search_tool_bin; batched #check probe (scratch/probe2.lean) confirmed gf2Dot_unit/xor/zero and drafted s1-s4 helpers.
- [ERROR] probe: `(Fin.ext ht).symm` wrong orientation in s1 -> Fix: `Fin.ext ht`.
- [ERROR] full scaffold: final simp left `(e₁ && decide (m₁ = b)) ≠ ...` -> Fix: state h1/h2 as `m.val ≠ b.val`.
- [OK] Full scaffold verified; axioms propext, Classical.choice, Quot.sound. Blueprint s1-s7 realized inline as `have`s.
