# Prover Log: card58_oneGuessGate_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card58_oneGuessGate_impossible in phase formal
- [PLAN] Prove s2-s8 inline; only the generic gate-shape lemma card57_gf2_gate_cases (existing unproved node) declared as dependency subgoal, verbatim.
- [SEARCH] probe2.lean: Finset.card_univ_sdiff (card_univ_diff deprecated), Finset.card_le_one, BitVec.getLsbD_twoPow, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow all confirmed.
- [ERROR] Unknown identifier wire_class_facts (proved peer not in header) -> Fix: reproved its S_guess conjunct inline (hSg').
- [VERIFY] attempt 2: is_valid true; sorryAx only from dependency card57_gf2_gate_cases. Cleaned deprecations/unused simp args; re-verified clean.
- [COMMIT] submit succeeded (recorded as decomposition with the single dependency card57_gf2_gate_cases).
