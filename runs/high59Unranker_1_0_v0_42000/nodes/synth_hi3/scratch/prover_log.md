# Prover Log: synth_hi3 (formal, attempt 2)

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md (blueprint Section 3)
- [ ] [PHASE 3: SEARCH] Mathlib discovery via local probes
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for synth_hi3 in phase formal (retry). Previous attempt's glue (proof_scaffold_old_*.lean) compiled with 9 sorry subgoals (scratch/out.json) but was never submitted.
- [REUSE] get_accessible_nodes: synth_xorWord, synth_xorConstWord PROVED; synth_adc, synth_mulConst exist as nodes (same statements as blueprint s6/s11) -> declare verbatim (DAG edges).
- [PLAN] Prove inline: h1 (CRUX carry identity), h2, s9, s10, h3 (mixTail). Delegate only existing generic gadget nodes.
- [TIMEOUT] t1.lean (500 s) and t2.lean (300 s): culprit `simp only [kGolden, BitVec.toNat_ofNat]` / `revert δ; decide` -> Fix: `kGolden.toNat = ... := rfl`, omega case split on δ.toNat (t3 compiles in 30 s).
- [ERROR] single omega on unfolded carry identity: "omega could not prove the goal" -> Fix: name carries c0, s58 and fields of S first, one omega per field (t3 OK).
- [ERROR] h2 range split missing facts (`i < 30`, `¬ 30 + i < 58`, XHi out-of-range bits) -> added; t4 (h1a, h2, s9, s10) OK.
- [ERROR] full scaffold: dropped `true_or` from simp only (linter advice is per-call) -> restored.
- [OK] proof_scaffold.lean verifies with --target_name=synth_hi3; only sorryAx from the 4 subgoal declarations (2 PROVED edges + existing synth_adc, synth_mulConst nodes).
- [DECOMPOSE-GATE] 6+ compile runs on real attempts; library probes by local compile; obstacle: remaining content is generic adder / constant-multiplier circuit construction, which exist as separate nodes. Subgoal block holds 4 existing-node edges, no new nodes.
