# Blueprint: `mixed_regime_card58_impossible`

`|S_guess| = 58` and `digitWidth rs = 58` give `|S_guess| = digitWidth rs`.
Non-constant outputs partition the 64 bits, so `|S_obs| + |S_mix| = 6`.

## Subregime A

`S_obs = {0,1,2,3,4}`, one obs-only gate, no guess-only gate, one mixed gate,
one mixed output. Delegate to `card58_regimeA_impossible`.

## Subregime B

`S_obs ⊆ {0,1,2,3}` and at least two mixed gates. Then `|S_obs| ≤ 4`, and
`|S_obs| = 4` forces `S_obs = {0,1,2,3}`.

If there is no guess-only gate, let `r₀` be the earliest mixed gate.

- If `r₀` is an output, apply `card58_firstMixedOutput_impossible`.
- If `r₀` is unused, unused mixed gates consume mixed-output slots, so all
  three gates are mixed and the circuit has size 3. Then `r₀` has index 0, and
  gate 1 must be an output. Apply `card58_secondGateOutput_impossible`.

If a guess-only gate exists, the counts force one guess-only gate and two mixed
gates. Every mixed gate is an output, otherwise an unused mixed gate would
leave too few mixed outputs. Apply `card58_oneGuessGate_impossible`.
