# Prover Log: decoration_seed_1_1_3_2pow58_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin (offline; probed live env via lean_verifier_tool_bin)
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for decoration_seed_1_1_3_2pow58_impossible in phase formal
- [SEARCH] Probed Cslib.Circuits API (Wire, Line, Program, Circuit, Program.lines, Program.lines_eval, Program.wireSupport, Program.trace_congr, Finset.fold on BitVec.xor) via scratch/probe.lean
- [AUDIT] Caught and fixed 4 issues before writing scaffold: (1) wireSupport-based n_pg in s6(b) fails when a gate reads an earlier mixed gate -> replaced by isLocallyMixed + triangular surjectivity; (2) simplified s6(a1) into a1A (all gates locally mixed) and a1B (direct non-bStar obs wire on p.lines 0); (3) added explicit hguess1/hguess2 to s5; (4) replaced B - S.card in s3 by 2 ^ S.card * k = 2 ^ B to eliminate Nat subtraction.
- [ERROR] First compile: Std.Commutative for HXor needed explicit `: u64 → u64 → u64`, `(0 : u64)` for `inputWires`, `Finset.card_sdiff` arity in Lean 4.37, and `change Wire.Renaming.castSucc.apply ...` in `hlines_gate_lt` -> all fixed.
- [DECOMPOSE] 5 mutually independent subgoals written (`decObsProps_1_1`, `mixedRadix_allOnes_fiber_structure`, `no_three_gate_single_bit_match`, `no_three_gate_m57_k2_obstruction`, `no_three_gate_k3_obstruction`); glue verifies cleanly with zero warnings and cites all five.
- [COMMIT] `state_manager_bin --action=submit` succeeded (exit code 0, verified formal decomposition sketch).
