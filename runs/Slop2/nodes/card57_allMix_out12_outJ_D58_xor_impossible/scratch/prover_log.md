# Prover Log: card57_allMix_out12_outJ_D58_xor_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] No new Mathlib search needed; all lemma names reused from compiled siblings
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (no sorry; axioms propext, Classical.choice, Quot.sound)
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card57_allMix_out12_outJ_D58_xor_impossible in phase formal
- [REUSE] Copied circuit plumbing (htr_*, hgf2_nonempty, hcls1/hclsP/hcls2, huniq) from the proved sibling card57_allMix_out12_outJ_D58_and_impossible, and the GoodLin closure + lin_indep barrier (hGL_*, hLIN) from the proved sibling card57_allMix_gate0Out_D58_impossible.
- [PIVOT] Proved directly instead of the blueprint's 5-child decomposition: used gate 1's mixedness to cut the gate-1 solve to 16 cases, and a single "Good" invariant (GoodLin 2 + kill word) for every gate-2 argument.
- [VERIFY] First full compile VALID.
