# Prover Log: decorationSeed_empirical_props

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for decorationSeed_empirical_props in phase formal (second prover; previous one left an unverified full direct draft in proof_scaffold_old_1798195889146.lean)
- [REUSE] Adopting the previous draft (direct proof, all blueprint children inlined as `have`s) as attempt 1.
- [ERROR] attempt 1 (draft): hlow5 simpa produced `(16#5)[j]`; swap step `simp only [gf2DotAux]` unfolded gf2DotAux 64 fully (decide saw free vars); h63/hc1 `obsDualPiv ↑62` if not reduced; `getLsbD 0` vs `0#64`; omega atoms mismatch after `simp at hcard`. All kernel decides (hTab, T*, P*, C*) passed.
- [FIX] simp only for setWidth bits; one-step unfold via `show` + explicit `taut`; `hp62/hp63` by decide; `show (0:u64)=0#64`; `simp only [Bool.toNat_*]`.
- [VERIFY] attempt 2: is_valid True, axioms [propext, Classical.choice, Quot.sound].
