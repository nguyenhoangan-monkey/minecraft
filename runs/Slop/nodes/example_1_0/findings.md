# `example_1_0`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
public theorem example_1_0 :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)
```

A 3-gate circuit decoder for `decorationSeed · 1 0` cannot succeed with only
`2 ^ 58` guesses. The proof unpacks `DecorationSeedTheorem`, converts the
decoder to a GF(2) circuit via the public lemma `concreteUFast_gf2Fast`,
certifies `DecObsProps (decorationObs 1 0)`, and splits on `obsOnly_gate_bounds`.

The card-58 branch uses `digitWidth_of_prod_eq_two_pow` and
`mixed_regime_card58_impossible`. The remaining branch is
`S_obs = {0,1,2,3}`, `|S_guess| = 57`, `|S_mix| = 3`, closed by
`mixed_allThree_impossible`.
