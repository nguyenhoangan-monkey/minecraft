# Prover Log: output_class_card_bounds

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for output_class_card_bounds in phase formal
- [ERROR] `wire_class_facts` unknown identifier: proved peer lemmas are not in this scaffold's header -> Fix: proved the needed clauses (obs/mix shape, gate partition, output partition) inline, adapting the proved peer's argument; mixed bound via a local image-injection `have hinject`.
- [ERROR] `hsum hne` after inlining (hsum already specialised) -> Fix: `hsum`.
- [VERIFY] VALID, axioms propext/Classical.choice/Quot.sound only.
