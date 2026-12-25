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

## Verified glue (this attempt)
- `[s1]` compiled inline: 4-way gate partition sum = `c.size`, and `1 ≤ (G_mix c).card` because an
  `input i` wire has support `{i}` (`simp [Cslib.Circuits.Program.wireSupport]`), so the mixed output
  is `gate r` with `r ∈ G_mix c`. Then `(G_const c).card ≤ 1` by omega.
- `[s4]` compiled: `G_const c = ∅` goes to `card58_obs5_hasGuessGate_noConst_impossible` (with `hzero hGc0`),
  `(G_const c).card = 1` goes to `card58_obs5_hasGuessGate_hasConst_impossible`. Scaffold VALID.

## Divergence
None. Early decomposition because the blueprint marks `[s2]`/`[s3]` as `[LEMMA]` (two independent
regimes with different machinery: the constant-gate case needs no `hzero`, the constant-free case uses
`hzero` instantiated). Each child is strictly easier: `[s2]` pins the gate profile to (1,0,1,1) with
`c.size = 3`; `[s3]` drops constant gates and has three tiny profiles. Realizes `scratch/blueprint.md` verbatim (`[s1]` and `[s4]` inline; `[s2]` and `[s3]` as subgoals; blueprint has no single `[CRUX]` step as the difficulty is distributed across the two independent regimes `[s2]` and `[s3]`).

## Reviewer note (for the hasConst child)
In Subcase 2B with gamma = op(p, q) on two guess inputs, `oneGuessGate_zero_of_output` (Example_1_0.lean)
is not strictly needed if it is not importable here: u = gamma evaluates to w_{k0} directly (bit killer);
for the one uncovered digit j*, either gamma does not read j* (then w_{k0} = op(w_{p'}, w_{q'}) with
p', q' != k0, false at w = 2^{k0}), or gamma reads j* with XOR (then d_{j*} = w_{k0} xor w_{q'}, zero on
the test points), or with AND (then w with bit k0 = 1, bit q' = 0 is not invertible, contradicting hinv).
