# Prover Log: synth_lo3

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [ ] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for synth_lo3 in phase formal
- [REUSE] synth_xorWord, synth_xorConstWord are PROVED (get_accessible_nodes); cite them. synth_mulConst has no node yet.
- [SEARCH] Online search unavailable; verified lemma names via compile probes (scratch/probe2.lean).
- [ERROR] mul_append_split: extractLsb' 0 leaves `/ 2^0` -> Fix: Nat.pow_zero, Nat.div_one in simp only.
- [ERROR] xorShr30: δ.getLsbD at index ≥ 2 not simplified -> Fix: explicit hδ instances (getLsbD_of_ge).
- [ERROR] synth_xorWord unknown identifier -> Fix: re-declare verbatim in subgoal block (edge to PROVED node).
- [ERROR] simp turned getLsbD into getElem before getLsbD_append fired -> Fix: simp only list.
- [ERROR] rw [hC6] fails on un-beta-reduced target -> Fix: exact congrArg ... |>.symm.
- [DECOMPOSE-GATE] 8 compile runs, identities + hC6 + assembly proved inline; obstacle: remaining content is generic circuit gadgets (constant multiplier, per-member adder sub-circuit).
- [DECOMPOSE] subgoals synth_xorWord (proved, edge), synth_mulConst, synth_lo1; glue cites all three. Scaffold verified is_valid=true.
