# Prover Log: mixed_regime_card57_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [ ] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for mixed_regime_card57_impossible in phase formal
- [SEARCH] probe2.lean: confirmed Circuit.eval = program.trace ∘ outputs, inputWires = Fin.append, wireSupport = trace supportInterpretation, trace_input, wireSupport_input.
- [DECOMPOSE] Blueprint (Revision 1) names 8 self-contained [LEMMA] steps (s1-s8) plus [ELEM] assembly s9; early-decomposition exception applies (structure visible in the informal proof). Wrote s1-s8 verbatim as subgoals, proved s9 in START_PROOF.
- [ERROR] rw [hsupp] at hO₀ failed: wireUsesObs is an abbrev, rw does not unfold -> Fix: simp only [wireUsesObs, wireUsesGuess, hsupp, hsupp_in].
- [VERIFY] Scaffold valid; axioms = propext, Classical.choice, Quot.sound + sorryAx from the 8 subgoals only.
