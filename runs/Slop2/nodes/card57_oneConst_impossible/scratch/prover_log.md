# Prover Log: card57_oneConst_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md — target, plan of record, findings, reusable lemmas
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for card57_oneConst_impossible in phase formal
- [REUSE] Sibling card57_obs4_mix3_impossible (proved) supplies the Lean infrastructure
  (tr_out/tr_obs/tr_guess, gate_lt, gate_cases, hJcard, bit facts); adapted inline.
- [PIVOT-vs-blueprint] Plan: prove directly (no subgoals). Replace blueprint s1's list-fold
  affine forms by an abstract affine predicate (obs mask M, seed-part s with
  s(seed64 r) = e && v r and s(2^b) = false, constant d), closed under xor.
- [SEARCH] Probe: trace_congr, gf2Dot_zero/xor/unit, card_union_le, card_eq_two signatures confirmed.
- [VERIFY] Full direct proof compiled first attempt (axioms: propext, Classical.choice, Quot.sound).
- [FIX] Linter cleanup: `<;>` -> `;`, deprecated Finset.nonempty_iff_ne_empty -> ne_empty_iff_nonempty; re-verified clean.
