# Prover Log: synth_mulConst

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery (names already confirmed by blueprint probe)
- [ ] [PHASE 4: LEAN] Scaffold verified
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for synth_mulConst in phase formal
- [REUSE] synth_adc and synth_subWord are proved (§10); plan to prove all blueprint steps inline.
- [ERROR] synth_adc/synth_subWord unknown identifier -> Fix: re-declare proved nodes verbatim in subgoal block (peer convention, e.g. synth_matchBit, synth_lo1).
- [ERROR] rw [hB] failed on beta-redex after funext -> Fix: beta_reduce.
- [ERROR] getLsbD vs getElem mismatch in seed bits -> Fix: pass `i - q < w` to simp.
- Verifier VALID; only sorryAx from the two reused proved nodes.
