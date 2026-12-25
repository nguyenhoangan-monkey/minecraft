# Prover Log: regime_card56_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for regime_card56_impossible in phase formal
- [PLAN] Blueprint names four self-contained lemmas (s1-s4) visible before compiling; decomposing early per the skill's exception, proving the s5 assembly glue in full.
- [SEARCH] No search tool needed: API names (Program.trace_input, inputWires_natAdd, BitVec.getLsbD_ofFnLE, Wire.gate.inj) read from Cslib/Unranker sources and Example_1_0 templates.
- [ERROR] simp did not close seed facts SF1-SF3 and the w_b^^w_a certificate (getElem normal form) -> Fix: rw with getLsbD_ofNat/testBit_lt_two_pow/getLsbD_xor/getLsbD_twoPow, simp only with Bool.xor_false/xor_self.
- [DECOMPOSE] 4 subgoals (blueprint s1-s4 verbatim); glue (s5) verified, axioms only sorryAx from subgoals.
