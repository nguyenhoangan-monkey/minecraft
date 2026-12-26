# Prover Log: card57_allMix_out12_inJ_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card57_allMix_out12_inJ_impossible in phase formal
- [PIVOT] Unified blueprint s3 (XOR, non-survivor) and s7 into one key fact `hkey` over K-forms
  (kappa && o_q on words with all high seed bits but t zero); cuts ~20 leaf cases to 8.
- [SEARCH] No new searches needed; every name (getLsbD_twoPow, card_insert_of_notMem, card_le_univ, ...) was probed by the blueprint's scratch/probe.lean or appears in the compiled parent proof.
- [ERROR] htwoPow_ne: simp left `¬ s.val = t.val` -> Fix: pass `s.val ≠ t.val` to simp.
- [ERROR] hcls2 gate case: omega saw `(⟨kv,hkv⟩ : Fin _).val` as an atom -> Fix: `have hlt : kv < 2 := ...`.
- [VERIFY] VALID, axioms [propext, Classical.choice, Quot.sound]; no warnings after removing unused simp args.
