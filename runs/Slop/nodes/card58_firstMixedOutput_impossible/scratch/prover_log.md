# Prover Log: card58_firstMixedOutput_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card58_firstMixedOutput_impossible in phase formal
- [PLAN] Blueprint s1 (card57_gf2_gate_cases) is used only by s4/s5, not by the s9 glue -> not declared here (chain rule).
- [SEARCH] #check-probed Finset.surj_on_of_inj_on_of_card_le, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow, Nat.testBit_two_pow_add_eq, BitVec.getLsbD_allOnes, inputWires_castAdd, BitVec.getLsbD_twoPow (all exist).
- [LEAN] Run 1: glue with 7 sorry children compiled except false-case simp residue and `simp [Fin.ext_iff]` max recursion -> Fix: `exact hamv h.1.symm`, membership in {0,1,2,3} by `decide`.
- [LEAN] Probe: s2, s3, s6, s8 and bit facts proved standalone (scratch/probe3.lean); bf4 rw hit wrong testBit instance -> separate h2.
- [LEAN] Run 4: inlined s2-s6, s8; only `card57_gf2_gate_cases`, `card57_obs_pair_highBits` (existing nodes) remain. One unsolved `x idx = x (castAdd ..)` -> added `rfl`. VALID.
- [DECOMPOSE] 2 subgoals (both existing live nodes, verbatim statements), glue cites both.
