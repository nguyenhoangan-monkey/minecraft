# Blueprint: `example_1_0`

## Statement

`¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)`.

`DecorationSeedTheorem chunkX chunkZ maxGates B` says there is a guess budget
`N ≤ B` such that some circuit decoder of size at most `maxGates` recovers the
world seed from `decorationObs chunkX chunkZ`.

## Argument

Assume a decoder of size at most 3 with budget `N ≤ 2 ^ 58`.

1. `circuitDecoder_bitVec_iff` turns the decoder into a `ConcreteUFast`
   reconstructor. `concreteUFast_gf2Fast` produces mixed-radix bases `rs` with
   `rs.prod = N` and a GF(2) circuit `c` of size at most 3 whose evaluation
   inverts the observation.
2. Cast the reconstructor witness to `Fin rs.prod`. Completeness of the
   reconstructor is exactly `CircuitInverts (decorationObs 1 0) rs c`.
3. `decorationSeed_empirical_props` supplies `DecObsProps (decorationObs 1 0)`.
4. `obsOnly_gate_bounds` gives injective outputs, nonempty supports,
   `2 ^ |S_guess| ≤ rs.prod`, and one of two regimes.

### Card-58 branch

`|S_guess| = 58` and `2 ^ 58 ≤ rs.prod ≤ 2 ^ 58`, so `rs.prod = 2 ^ 58`.
`digitWidth_of_prod_eq_two_pow` yields `digitWidth rs = 58`. Then
`mixed_regime_card58_impossible` applies with the Subregime A / B split from
`obsOnly_gate_bounds`.

### All-three-mixed branch

`S_obs = {0,1,2,3}`, `|S_guess| = 57`, `|S_mix| = 3`. Then
`rs.prod ≤ 2 ^ 58 = 2 ^ (|S_guess| + 1)`, so `mixed_allThree_impossible` applies.

## What this theorem reuses

- `concreteUFast_gf2Fast` from `Minecraft.Computability.Unranker`
- `gf2InnerProduct` / `gf2Dot_*` from `Minecraft.Computability.CircuitIR`
- mixed-radix `digitWidth` / `digitBits` from `Minecraft.Computability.Unranker`
