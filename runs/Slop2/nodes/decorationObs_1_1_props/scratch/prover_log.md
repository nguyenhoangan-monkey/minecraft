# Prover Log: decorationObs_1_1_props

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery via lean_search_tool_bin
- [ ] [PHASE 4: LEAN] Scaffold verified with lean_verifier_tool_bin
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for decorationObs_1_1_props in phase formal
- [PLAN] Attempt direct proof (all blueprint children inlined as `have`s; defs in definitions block).
- [ERROR] attempt 1 (full inline proof): `ones_bit` simp normalised allOnes to a literal -> Fix: rw [BitVec.getLsbD_allOnes]. Plus whole-decl "(deterministic) timeout at whnf, 200000 heartbeats".
- [ERROR] attempt 2 (elaborator `decide` -> `decide +kernel` for literal bit facts): same 200000-heartbeat timeout at the declaration.
- [BISECT] 3 truncated variants: up to table evaluations (hT,hS) OK; adding the orMask certificates (cP,cN,cT1,cT2,cT3) times out.
- [PROBE] probe_top.lean: `theorem X1 : <cT1> := by decide +kernel` (4096 passes) compiles in ~10 s. probe_have.lean: the same certificate inside a `have` of another theorem hits the 200000-heartbeat limit. So kernel work of `decide +kernel` nested in a tactic proof is charged to the enclosing declaration's heartbeats; the big certificates only check as standalone top-level declarations.
- [ERROR] attempt 3 (cT1/cT2/cT3 moved to subgoals, rest inline): fits the budget; two goal fixes (twoPow bit needs `i.val ≠ j.val`; simp rewrote getLsbD into getElem -> used `show … ; rw [h1, h2]`).
- [OK] attempt 4: glue verifies (axioms: propext, Classical.choice, Quot.sound + sorryAx only from the 3 subgoals).
- [PROBE] probe_children.lean: all three subgoals close by a bare top-level `decide +kernel` (~77 s total for the file).
- [SEARCH] leansearch is down (HTTP 500); loogle: `Nat.decidableBallLT` (the instance decide unfolds), `Lean.ofReduceBool` (unknown; it would be native anyway). No route to cheaper kernel evaluation in a nested tactic.
- [DECOMPOSE-GATE] 4 compile runs on real attempts + bisection + 2 probes; 2 searches; obstacle: `decide +kernel` nested in a tactic proof charges its kernel work to the enclosing declaration's 200000 heartbeats, and each 4096-pass certificate alone exceeds that, so each must be its own top-level declaration. 3 lemmas in the block.
- [DECOMPOSE] 3 subgoals (pure closed kernel certificates); glue cites all three.
