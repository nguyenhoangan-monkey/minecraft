# Prover Log: decorationSeed_forward_circuit

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [ ] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for decorationSeed_forward_circuit in phase formal
- [AUDIT] Checked Minecraft/Computability/Unranker.lean: `gf2Interp` and `affineLUTInterp` are declared `public def` (without `@[expose]`) inside a `module` file; must probe in `scratch/probe.lean` whether their equations are visible outside `Unranker`, and have a fallback plan via public `@[expose]` `LUTCircuit` combinators (`xorList`, `xorConstInto`, `andParityXorInto`) if opaque.
