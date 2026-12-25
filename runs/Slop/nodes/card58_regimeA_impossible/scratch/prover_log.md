# Prover Log: card58_regimeA_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery (verifier #check probes)
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card58_regimeA_impossible in phase formal
- [INFO] card57_gf2_gate_cases is IN_PROGRESS (not proved); wire_class_facts / obsInput_output_lt_four proved but not in scaffold scope.
- [SEARCH] Probed (#check/#print via verifier): Program.lines_eval (defeq gives trace(gate r) = interp op (trace ∘ wires), same for wireSupport), lines_gate_last/castSucc, Wire.castSucc_input/gate, Renaming.castSucc_apply, BitVec.getLsbD_twoPow, getLsbD_ofNat, Nat.testBit_lt_two_pow, Finset.eq_of_subset_of_card_le, card_image_of_injective.
- [PIVOT] Decided to prove directly (all blueprint children are short inline `have`s); output 4 handled with hobs.ne_w4_B0 instead of obsInput_output_lt_four (not in scope).
- [ERROR] attempt 1: rw mapWires_wires fails (dependent arity type of k) -> Fix: `change castSucc.apply (line.wires k) = _`; rw hsupp fails under abbrev wireUsesObs -> Fix: `change ∃ i ∈ ..., _`; h5 omega on Fin.mk -> Fix: closed `decide` statement.
- [ERROR] attempt 2: per-case decide on ⟨0,hk'⟩ ∈ {..} failed -> Fix: closed lemma `∀ k : Fin 64, k ∉ {0..4} → 5 ≤ k.val := by decide`.
- [OK] attempt 3: verifier valid, axioms propext/Classical.choice/Quot.sound.
