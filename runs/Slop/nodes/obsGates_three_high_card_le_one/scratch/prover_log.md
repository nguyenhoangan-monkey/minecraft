# Prover Log: obsGates_three_high_card_le_one

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for obsGates_three_high_card_le_one in phase formal
- [REUSE] s6 is component 5 of proved `output_class_card_bounds` (hne from `circuitInverts_basic`).
- [INFO] get_node_report: obsGate_cone_output_four exists (processing); program_trace_gate_lines and
  obsGate_after_w4_not_high do not exist yet.
- [SEARCH] lean_search_tool_bin x2 on Cslib program/wire facts: HTTP 500/502 and loogle doesn't know
  Cslib; switched to #print/#check probes (scratch/probe.lean).
- [ERROR] rw [Line.mapWires_wires] failed (arity type of `a` mismatched syntactically) -> Fix:
  `change castSucc.apply (line.wires a) = _ at h`. s1(ii),(iii) then proved in probe.
- [ERROR] circuitInverts_basic unknown identifier in scaffold -> Fix: proved s6 directly.
- [DECOMPOSE-GATE] Early-decomposition exception: blueprint names s4 (existing sibling) and s5 as
  self-contained one-gate lemmas; s1 proved inline instead of a child. Glue VALID on 2nd compile.
- [DECOMPOSE] 2 subgoals (obsGate_cone_output_four verbatim DAG edge, obsGate_after_w4_not_high); glue cites both.
