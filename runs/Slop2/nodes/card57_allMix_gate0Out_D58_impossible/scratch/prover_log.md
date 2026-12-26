# Prover Log: card57_allMix_gate0Out_D58_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md (follows blueprint)
- [x] [PHASE 3: SEARCH] Signatures confirmed via scratch/probe.lean
- [x] [PHASE 4: LEAN] Scaffold verified (VALID, axioms propext/Classical.choice/Quot.sound, no warnings)
- [ ] [PHASE 5: COMMIT] state_manager_bin answered success: true

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card57_allMix_gate0Out_D58_impossible in phase formal
- [SEARCH] probe.lean: gf2Dot_zero/xor/unit, BitVec.getLsbD_twoPow/ofNat/allOnes/xor all confirmed
- [ERROR] compile 1: `decide_congr` unknown -> by_cases + simp; `Bool.true_eq_false` is a simp eq, not a function -> `absurd h (by decide)`; `decide_eq_false (fun h => ..)` inferred wrong prop inside rw -> `show ¬ (b = m)`; `hM : M = 0` uses OfNat 0, not `0#64` -> rewrite `show (0 : u64) = 0#64 from rfl`; omega could not see `↑⟨0, hr0⟩ = 0` -> `show k.val = 0`.
- [ERROR] compile 2: VALID; cleaned deprecated if_pos/if_neg and `<;>` linter warnings.
- compile 3: VALID, no warnings.
