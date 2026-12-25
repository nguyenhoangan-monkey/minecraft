# Findings: obsTable11_cert_triple_and_sep6

## Revision 1 (informal planner)

- The statement is true: `scratch/check_sep6.py` reads `obsTable11` / `sep6Obs11` from
  `nodes/decorationObs_1_1_props/proof_scaffold.lean` and checks all 4096 `(i, p)` pairs with the
  exact `orMaskList11` semantics: 0 failures (2815 pairs have a nonzero sep6 mask).
- Plan: a single standalone `theorem … := by decide +kernel` (the parent's probe_children.lean
  closed it this way). Must NOT be nested in a `have` (heartbeats charged to the enclosing
  declaration). Fallbacks: `set_option maxHeartbeats 0 in`, then batching `i` in four 16-blocks.

## Prover attempt 1 (formal)

- Proved directly: the standalone theorem body `by decide +kernel` verifies under the default
  file heartbeat budget, axioms `[propext, Classical.choice, Quot.sound]`. No fallback needed,
  no subgoals. Blueprint followed as written (single [ELEM] step).
