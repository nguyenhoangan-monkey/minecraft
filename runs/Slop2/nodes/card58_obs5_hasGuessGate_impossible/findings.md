# Findings: `card58_obs5_hasGuessGate_impossible`

## Mathematical Strategy
Following the Plan of Record in `scratch/blueprint.md`, we establish the 4-way gate partition `|G_const c| + |G_obs c| + |G_guess c| + |G_mix c| = c.size` and show `1 ≤ (G_mix c).card` from `(S_mix c).card = 1` (since an input wire has singleton support and cannot use both obs and guess). Combined with `c.size ≤ 3` and `1 ≤ (G_guess c).card`, this forces `(G_const c).card = 1 ∨ G_const c = ∅`, splitting the proof into two mutually independent regimes with completely different machinery.

## Proposed Lemmas
1. `card58_obs5_hasGuessGate_hasConst_impossible`:
   Handles `(G_const c).card = 1` (without `hzero`), which pins the circuit to `c.size = 3`, `G_obs c = ∅`, and `|G_const| = |G_guess| = |G_mix| = 1`.
2. `card58_obs5_hasGuessGate_noConst_impossible`:
   Handles `G_const c = ∅` with the instantiated `hzero` hypothesis directly available, reducing to the three constant-free profiles `(|G_obs|, |G_mix|) ∈ {(0,1), (1,1), (0,2)}`.

## Integration Plan
In `-- [START_PROOF]`, prove the 4-way gate partition (`[s1]`), derive `1 ≤ (G_mix c).card` from `hmixCard`, split on `(G_const c).card = 1 ∨ (G_const c).card = 0`, and dispatch directly to `card58_obs5_hasGuessGate_hasConst_impossible` and `card58_obs5_hasGuessGate_noConst_impossible` (`[s4]`).

## Divergence
None. Realizes `scratch/blueprint.md` verbatim (`[s1]` and `[s4]` inline; `[s2]` and `[s3]` as subgoals; blueprint has no single `[CRUX]` step as the difficulty is distributed across the two independent regimes `[s2]` and `[s3]`).
