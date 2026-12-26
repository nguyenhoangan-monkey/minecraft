# Prover Log: card57_oneObs_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Library discovery (read CircuitIR.lean and Example_1_0.lean gate lemmas; Gf2Op = const | xor | and)
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (sorry only in subgoal declarations)
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card57_oneObs_impossible in phase formal
- [AUDIT] Checked gate set: `gf2_gate_cases` (Example_1_0.lean) shows ops are const/xor/and only, so s1's `boolBin` shape claims hold.
- [AUDIT] Boundary cases: p = q in r_o (handled in s2/s4/s5/s6 blueprints), D = 57 excluded by alpha0 notin J, hnonconst not needed (5 + 57 + 2 = 64 outputs classified).
- [DECOMPOSE-GATE] Early-decomposition exception: the plan of record already names five self-contained [LEMMA] steps (circuit extraction; r0/forcing; three r1 refutations) in disjoint domains. Glue (s3 pigeonhole + s7 case split) written and proved inline.
- [DECOMPOSE] 5 subgoals written exactly as blueprint s1, s2, s4, s5, s6; glue cites all five. Verifier: VALID on first compile.
