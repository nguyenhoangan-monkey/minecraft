# Prover Log: mixed_parity_high59_unranker

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md, scratch/blueprint.md, findings.md, and imported Minecraft modules (`Definition.lean`, `SeedSpace.lean`, `Unranker.lean`, `Reference.lean`)
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [x] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin and scratch/probe_extra.lean
- [x] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin (`sorry` only as the `:= sorry` ending a subgoal declaration; none anywhere else)
- [x] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for mixed_parity_high59_unranker in phase formal.
- [PLAN] Materializing Strategy A + C blueprint (`scratch/blueprint.md` Rev 1): proving `[s1]` (`mixed_parity_algebraic_normal_form`) and `[s2]` (`mixed_parity_high59_of_low_weight_shift_selector`) inline inside `-- [START_PROOF]`, hoisting the 7 shared `mixedParity*` definitions into `-- [START_DEFINITIONS]`, and delegating `[s3]` (`mixed_parity_exists_low_weight_odd_shift`) and `[s4]` (`mixed_parity_low_weight_coset_selector`) in `-- [START_SUBGOALS]`.
- [SEARCH] `lean_search_tool_bin` confirmed `BitVec.getLsbD_signExtend`, `BitVec.getLsbD_shiftLeft`, `BitVec.toNat_shiftLeft`, `Nat.testBit_lt_two_pow`, `List.Nodup.filter`; verified 22 helper APIs in `scratch/probe_extra.lean`.
- [TIMEOUT] `lean_verifier_tool_bin` timed out at 300s on combined `scratch/draft.lean` (4M heartbeats masked slow tactics). Fix: lowered to 200k heartbeats during debugging and bisected into `scratch/test_s1.lean` and `scratch/test_s2.lean`.
- [ERROR] `test_s1.lean` timed out at 60s due to `omega` on nested `% 2^64` / `% 2^32` and `rfl` unfolding `xSetSeed w` -> Fix: replaced `% 2^64` `omega` calls with `Nat.mul_mod_mul_left`/`Nat.mul_mod_mul_right` and abstracted `s0 : u64 × u64` in `hmult_gen`.
- [ERROR] `test_s2.lean` hit `whnf` timeout on `congr 1` reducing `List.finRange 58` and `simp [ih2]` looping on `0 = ...` -> Fix: used `congrArg (fun f => l.map f) (funext ...)` and `rw [..., ← ih2]`.
- [VERIFY] `scratch/test_s1.lean` (`test_s1`) passed `lean_verifier_tool_bin` cleanly (`is_valid: true`, axioms `[propext, Classical.choice, Quot.sound]`, zero warnings, <10s at 200k heartbeats).
- [VERIFY] `scratch/test_s2.lean` (`test_s2`) passed `lean_verifier_tool_bin` cleanly (`is_valid: true`, axioms `[propext, Classical.choice, Quot.sound]`, zero warnings, <10s at 200k heartbeats).
- [AUDIT] Completed 4-point semantic self-audit on `[s3]` and `[s4]`: explicit `hparity`, `hodd`, `hwt`, `hcf`; no `Nat` subtraction/division in definitions or signatures; `mixedParityPairGuess` avoids unfolding `2^58` by using `rw [List.prod_singleton]`; set-theoretic consistency of `cSel` verified.
- [DECOMPOSE-GATE] 6+ verified Lean compile runs (including sorry-free verification of `[s1]` and `[s2]`), 4 `lean_search_tool_bin` queries + 22-API probe; obstacle: closing `mixed_parity_high59_unranker` requires both a whitebox 2-collision bound on `mix64` + `Xoroshiro128++` + `^^^ w` and either a `> 3×` whitebox GF(2) circuit compression to `≤ 3,936` gates or a `> 32.2n` unconditional circuit lower bound; 2 distinct, massively simpler subgoals declared (`mixed_parity_exists_low_weight_odd_shift` and `mixed_parity_low_weight_coset_selector`).
- [DECOMPOSE] `proof_scaffold.lean` verified cleanly via `lean_verifier_tool_bin` (`is_valid: true`, zero warnings other than the 2 subgoal `:= sorry` declarations; inline `[s1]` + `[s2]` + `[s5]` glue cites both subgoals).
- [COMMIT] `state_manager_bin --action=submit` succeeded: formally verified and recorded decomposition for `mixed_parity_high59_unranker` with 2 subgoals (`mixed_parity_exists_low_weight_odd_shift`, `mixed_parity_low_weight_coset_selector`). Claim released.
