# Prover Log: mixed_regime_card58_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for mixed_regime_card58_impossible in phase formal
- [PLAN] Blueprint (rev 1) is an explicit 9-child plan (s1-s9 LEMMA, s10 ELEM). The case tree
  (regime A + three regime-B configurations, each a separate 3-gate local analysis plus two
  DecObsProps-based forbidden-relation lemmas) is structure visible before compiling: early-decompose case.
- [PLAN] Chain rule: glue s10 consumes only s2, s6, s7, s8, s9. s1, s3, s4, s5 are used only inside
  s6-s9, so they are NOT declared here (they belong to the s6-s9 nodes, which can share them by name).
- [AUDIT] Child statements copied verbatim from blueprint; boundary cases checked in blueprint §5
  (degenerate gates, small indices in s7, D=0). No child restates the target: each fixes one configuration.
- [VERIFY] lean_verifier_tool_bin: VALID on first glue attempt; only the 5 subgoal sorries + push_neg deprecation warnings.
- [DECOMPOSE-GATE] early-decompose clause: blueprint names self-contained configuration lemmas; obstacle:
  target is a disjunction of four unrelated 3-gate configurations. Block holds 5 lemmas; glue cites all 5.
- [DECOMPOSE] 5 subgoals written (s2, s6, s7, s8, s9); s10 glue proved inline.
