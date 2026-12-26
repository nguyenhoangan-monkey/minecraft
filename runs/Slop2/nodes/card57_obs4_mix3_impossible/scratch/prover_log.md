# Prover Log: card57_obs4_mix3_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card57_obs4_mix3_impossible in phase formal
- [STRATEGY] Prove directly. Merge blueprint s2/s3 into one extraction parametrised by a Prop A (A=False for first gate). Circuit helpers copied from Minecraft/Decoration/Example_1_0.lean (private there, so re-proved inline).
- [SEARCH] No lean_search needed: all lemma names (gf2Dot_xor/unit, Program.lines_eval, lines_gate_last/castSucc, inputWires_castAdd/natAdd, Finset.card_sdiff_of_subset) taken from compiled sources (CircuitIR.lean, Cslib Program.lean, Example_1_0.lean).
- [ERROR] `rw [hs]` in gate_cases xor/and branches redundant (support already rewritten by earlier `rw [hs]` before generalize) -> removed.
- [ERROR] rw motive failure rewriting input index to Fin.castAdd -> used defeq `tr_obs w ⟨ι.val, hι⟩` directly.
- [ERROR] `core _ _` could not infer f,g -> passed lambdas explicitly.
- [ERROR] `BitVec.getLsbD_zero` did not fire on `BitVec.getLsbD 0 i` (OfNat 0) -> stated local h0bit.
- [LEAN] Full direct proof VALID, axioms [propext, Classical.choice, Quot.sound], subgoal block empty.
