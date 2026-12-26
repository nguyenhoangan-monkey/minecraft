# Prover Log: card57_allMix_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card57_allMix_impossible in phase formal (attempt 2)
- [PLAN] Follow blueprint: s1/s2/s8 inline glue, s3–s7 as [LEMMA] subgoals. Reuse circuit
  infrastructure (gate decomposition, wire ordering) adapted from sibling card57_oneObs old scaffold.
- [AUDIT] Re-verified each of s3–s7 case by case (gate-1/gate-2 pair enumeration, test seeds, mixedness use);
  all statements true as written; s5 does not actually need gate-1 mixedness (harmless hypothesis).
- [REUSE] Adapted hwire_gate_lt / hgf2_nonempty / hJcard from sibling card57_oneObs old scaffold.
- [ERROR] run 1: `subst ht` removed `idx` in hSin; `Wire.noConfusion` app mismatch -> Fix: `rw [ht] at htge`, `cases hm_out`.
- [OK] run 2: glue VALID with 5 subgoals.
- [PIVOT] Try s5 inline (reuses glue's gate helper).
- [ERROR] run 3: unknown identifiers inside `first` are logged errors, not failures; simp turned getLsbD
  into getElem so hr1 did not fire; omega could not see `(⟨0,_⟩ : Fin _).val = 0`
  -> Fix: existential index in classification, rw obs facts before simp, `show k.val = 0`.
- [OK] run 4/5: VALID with s5 inline; s5 subgoal removed; 4 subgoals remain (s3, s4, s6, s7).
- [DECOMPOSE-GATE] Early-decomposition exception: s3/s4/s6/s7 are blueprint [LEMMA] steps, separate results
  visible before compiling. Glue + s5 attempted and compiled directly.
- [DECOMPOSE] 4 subgoals; glue cites all four.
