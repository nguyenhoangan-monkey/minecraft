# Prover Log: card57_obs_pair_highBits

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card57_obs_pair_highBits in phase formal
- [PIVOT] Blueprint's three children (s1 linearity, s2 unit vector, s3 seed64 bits) are small; proving them inline as `have`s instead of decomposing (CircuitIR proofs adapted).
- [SEARCH] No new search needed: lemma names reused from blueprint's #check-confirmed list and CircuitIR.
- [ERROR] run 1: Case A / Case B simp left `b = a` / `i0 = i1`; `Bool.true_ne_false` unknown -> Fix: close with hab'/hi', use absurd (by decide).
- [OK] run 2: compiles, axioms [propext, Classical.choice, Quot.sound].
