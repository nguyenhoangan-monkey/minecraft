# Prover Log: obsGate_cone_output_four

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for obsGate_cone_output_four in phase formal
- [PLAN] Prove the glue plus all semantic eliminations (blueprint s3, s4, s5) inline; delegate only the obs-free syntactic shape lemma s2 (which itself needs the generic gate-case lemma).
- [ERROR] v1: M2 simp normal form produced getElem / `decide (i<64) && false` shapes; E2 simp turned getLsbD into getElem -> Fix: explicit rw with BitVec.getLsbD_xor/allOnes/ofNat/twoPow.
- [ERROR] v2: weight bound for lin_indep timed out in isDefEq (List.foldr elaborated at β := u64 vs BitVec 64 in hM2) -> Fix: introduced an opaque `mask : List (Fin 64) → u64` via obtain with nil/cons equations; k = 4 case uses mask (i4 :: L).
- [ERROR] v3: Sd high branch, omega lacked s < 64 / simp goal shape -> Fix: s.isLt plus explicit rw.
- [VERIFY] v4: VALID; only sorry is the subgoal obsGate_small_cone_shapes.
- [DECOMPOSE-GATE] 4 compile runs on the direct proof; the blueprint names s2 as a self-contained structural lemma (early-decompose case). Obstacle: the remaining content is a syntactic classification of guess-free GF(2) gates (needs the generic gate-cases fact about Cslib Program.lines) and involves no obs/hinv; all semantic steps (blueprint s3, s4, s5) are proved inline here.
- [DECOMPOSE] 1 subgoal (obsGate_small_cone_shapes, verbatim blueprint s2); glue cites it. Named reduction: semantic -> obs-free syntactic.
- [COMMIT] submit succeeded: decomposition recorded with child obsGate_small_cone_shapes.
