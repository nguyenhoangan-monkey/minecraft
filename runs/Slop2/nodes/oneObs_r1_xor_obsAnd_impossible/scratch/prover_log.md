# Prover Log: oneObs_r1_xor_obsAnd_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery (blueprint already #check-verified the bit lemmas)
- [x] [PHASE 4: LEAN] Scaffold verified
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for oneObs_r1_xor_obsAnd_impossible in phase formal
- [PLAN] Prove directly: blueprint's two lemmas are small enough to inline as `have`s.
- [ERROR] run 1: simp normalised getLsbD to getElem so `simp [hr1, hr2]` missed; hF3 left `¬↑m = ↑b` -> Fix: rw hr1 hr2 before simp; pass `Fin.val_ne_of_ne hm`.
- [VERIFY] run 2 VALID (axioms: propext, Classical.choice, Quot.sound); run 3 VALID after dropping unused simp args.
- [DIVERGENCE] Blueprint's two [LEMMA] children (obsAnd_wire_collapse, obsAnd_xor_table_impossible) proved inline as `hcol` and the 3x3 rcases table; subgoal block empty.
