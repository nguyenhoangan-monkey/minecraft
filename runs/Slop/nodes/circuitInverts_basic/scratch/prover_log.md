# Prover Log: circuitInverts_basic

## 1. Lifecycle Checklist
- [x] [PHASE 1: CONTEXT] Read context.md and scratch/blueprint.md
- [x] [PHASE 2: STRATEGY] Closed informal proof in scratch/prover_notes.md
- [ ] [PHASE 3: SEARCH] Mathlib discovery
- [ ] [PHASE 4: LEAN] Scaffold verified
- [ ] [PHASE 5: COMMIT] state_manager_bin answered `success: true`

## 2. Diagnostic Log & Bottlenecks
- [INIT] Workspace opened for circuitInverts_basic in phase formal
- [PLAN] Blueprint proposes 3 children, but each is ~10-30 lines; proving directly in one file (Divergence recorded in findings.md).
- [ERROR] run 1: simp normalised allOnes 64 to a literal in the nonempty-support bullet -> Fix: rw getLsbD_allOnes/getLsbD_zero first.
- [VERIFY] run 2 VALID; run 3 VALID after removing unused simp args. Axioms: propext, Classical.choice, Quot.sound.
