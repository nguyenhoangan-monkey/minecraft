# Prover Log: synth_matchBit

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Synthesis API read from local Cslib (Synthesis.lean: of_subset/of_mem/mono/comp/trans/union/gate/family/binary)
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for synth_matchBit in phase formal
- [REUSE] synth_xorWord (proved sibling) cited for the three XOR stages.
- [DECOMPOSE-GATE] Early-decomposition case: blueprint marks synth_adc, synth_subWord, synth_eqWord as
  [LEMMA] — generic circuit gadgets (ripple adder, subtractor, comparator), separate results that
  synth_lo3/synth_hi3 also need. Statements copied verbatim from root blueprint s6/s8/s7.
- [ERROR] run 1: simp leaves `getLsbD = getElem` in I1/I2 -> Fix: `exact BitVec.getLsbD_eq_getElem (by omega)`;
  I5 needed `Fin.pos i`; `tauto` timed out (4M heartbeats) on union membership -> Fix: rcases + simp only [h].
- [ERROR] run 2: `rw [BitVec.getLsbD_append]` pattern not found (unreduced beta) -> Fix: `show` first.
- [x] run 3/4: VALID; axioms propext, Classical.choice, Quot.sound + sorryAx from the subgoal block only.
- [DECOMPOSE] 4 subgoals (synth_xorWord proved sibling, synth_adc, synth_subWord, synth_eqWord); glue cites all.
