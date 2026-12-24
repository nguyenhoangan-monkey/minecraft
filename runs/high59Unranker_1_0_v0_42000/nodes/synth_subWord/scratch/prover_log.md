# Prover Log: synth_subWord

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Probe (scratch/probe.lean) confirmed Synthesis.trans/mono shapes and the two's-complement identity proof
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for synth_subWord in phase formal
- [SEARCH] probe: `rw [xor_allOnes, sub_eq_add_neg, neg_eq_not_add, ← add_assoc]; congr 1; eq_of_toNat_eq; simp` closes the identity for all w.
- [ERROR] Unknown identifier synth_xorConstWord (proved nodes are not in the immutable header) -> Fix: declared it verbatim in the subgoal block, as the parent synth_matchBit did for synth_xorWord.
- [DECOMPOSE-GATE] Blueprint-planned genuine reduction (subtraction -> addition with carry-in); the only child with content is the pre-existing shared node synth_adc (verbatim statement, edge only); synth_xorConstWord is already proved. The whole of synth_subWord's own content (identity, both stages, source bookkeeping, composition) is proved inline.
- [DECOMPOSE] 2 subgoals (1 proved node reused by name, 1 live shared node); glue cites both.
