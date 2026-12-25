# Blueprint: `obsOnly_gate_bounds`

Start from `circuitInverts_basic`: outputs are injective and non-constant, and
`2 ^ |S_guess| ≤ rs.prod`. Combined with `rs.prod ≤ 2 ^ 58`, this gives
`|S_guess| ≤ 58`.

Direct observation-input outputs are bits `< 4`. High obs-only outputs are
therefore gates, and there is at most one of them
(`obsGates_three_high_card_le_one`). The 64 outputs partition into `S_obs`,
`S_guess`, and `S_mix`, and `|S_mix|` is at most the number of mixed gates.

If at least three gates are constant or obs-only, the counting inequalities
contradict `|S_guess| ≤ 58` once high obs-only outputs are bounded by 1.

Otherwise at most two gates are constant or obs-only. A high obs-only output
can only be bit 4, and it needs a constant gate. Split on whether such a high
obs-only output exists.

- If it exists, `S_obs = {0,1,2,3,4}` and `|S_guess| = 58`. The remaining gate
  counts force Subregime A: one obs-only gate, one mixed gate, no guess-only
  gate, and one mixed output.
- If it does not exist, `S_obs ⊆ {0,1,2,3}`. If `|S_guess| = 58`, the counts
  force at least two mixed gates, which is Subregime B. Otherwise
  `|S_guess| = 57`, `S_obs = {0,1,2,3}`, and `|S_mix| = 3`.
