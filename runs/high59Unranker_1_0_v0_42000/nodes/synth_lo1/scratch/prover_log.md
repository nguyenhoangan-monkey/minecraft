# Prover Log: synth_lo1

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery
- [ ] [PHASE 4: LEAN] Scaffold verified
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for synth_lo1 in phase formal
- [REUSE] Proved gadgets synth_xorConstWord, synth_xorWord, synth_adc re-declared verbatim (not in header); synth_mulConst (IN_PROGRESS) declared verbatim as dependency edge per blueprint.
- [ERROR] simp [hCT, BitVec.getLsbD_append] left `(BT x ++ mid ++ CM x)[i]` unsolved (width mismatch 33 vs append width) -> Fix: words at append width + rw-proved bit equations hCTbit/hDbit.
- [VERIFY] Scaffold VALID; axioms propext, Classical.choice, Quot.sound + sorryAx from the re-declared gadget subgoals only.
