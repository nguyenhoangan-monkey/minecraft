# Prover Log: circuit_basic_and_obs_lt_five

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for circuit_basic_and_obs_lt_five in phase formal
- [SEARCH] probe1.lean: all Cslib/BitVec/Finset names from the blueprint resolve (trace_congr, lines_eval, lines_gate_last/castSucc, castSucc_apply, inputWires_castAdd/natAdd, getLsbD_ofFnLE, card_le_of_surjective, card_le_card_of_injOn, exists_ne).
- [PIVOT] Simplified blueprint shapes: A3 weakened to "zero on o_p = 0", B5 absorbed into ShapeA(F1), work at seed level (α = u64) so s11 transport is not needed.
- [ERROR] bool.lean: leaf `F0 ⊕ (o_i ⊕ F0) = o_i` not closed by simp, and `rw` failed on unreduced beta -> Fix: `simp only [h1]; cases F0 w <;> simp [obsXorList]`.
- [OK] bool.lean compiles: s6 (both parts), HA/HB, AND table, XOR table (blueprint CRUX s8) all proved.
- [ERROR] full scaffold run 1: parse error from `;` + newline inside an anonymous constructor (hobsSub input case), and `hinj` left `↑k₂ = ↑k₁` after simp -> Fix: separate `have hmem`, finish with `omega`. Deprecations dif_pos/if_pos/if_neg -> dite_eq_left/ite_eq_left/ite_eq_right.
- [OK] full scaffold run 2/3: valid, axioms [propext, Classical.choice, Quot.sound], no warnings. Proved directly; subgoal block empty.
- [REUSE] Example_1_0.lean (not imported) has compiled ports of circuitInverts_basic, output_classes_card, S_mix_card_le, program_wire_gate_lt, gf2_gate_cases, obsMask/gf2Dot_obsMask/obsMask_weight_le. Plan: port them as inline `have`s.
