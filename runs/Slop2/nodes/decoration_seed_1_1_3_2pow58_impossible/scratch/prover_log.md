# Prover Log: decoration_seed_1_1_3_2pow58_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin / live compiler probes
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for decoration_seed_1_1_3_2pow58_impossible in phase formal
- [PLAN] Blueprint specifies 5 mutually independent `[LEMMA]` subgoals (`s2`–`s6`) plus shared definitions and `[ELEM]` glue (`s1` + `s7`). Performing thorough environment probe and 4-point semantic self-audit before writing subgoals.
- [SEARCH] Probed `Cslib.Circuits` (`Program`, `Wire`, `Line`, `Program.lines`, `Program.lines_eval`, `Program.wireSupport`, `Program.trace_congr`) and `BitVec` (`instCommutativeHXor`, `instAssociativeHXor`, `getLsbD_twoPow`, `getLsbD_allOnes`, `getLsbD_shiftLeft`, `getLsbD_ofNat`) via `lean_verifier_tool_bin` on `scratch/probe.lean`.
- [AUDIT] Caught genuine counterexample to blueprint `s6(b2)/(b3)` using `wireSupport`-based `n_pg ≤ 1` (Gate 0 `o_0 ⊕ e_1`, Gate 1 `(.gate 0) ⊕ e_d`, Gate 2 `w_5 ⊕ e_2`). Fixed by replacing `n_pg` with direct line-input `isLocallyMixed` + triangular surjectivity `2^(56 + n_lg) ≤ rs.prod` in `-- [START_PROOF]`, and unified `k = 1, 2, 3` into one clause.
- [AUDIT] Simplified `s6(a1)` into clean Subcase A / Subcase B hypotheses (avoiding awkward line-level semantic predicates and `Classical.decPred` inside public lemma signatures).
- [AUDIT] Checked `s5(a)` earliest-mixed gate selection and 3-obs XOR closure via `no_small_affine64`; verified all boundary cases (`rs = []`, `0 ∈ rs`, `1 ∈ rs`, `g = 0`, `n = 0`, repeated obs/world wires) across `s2`–`s6`.
