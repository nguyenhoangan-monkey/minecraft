# `mixed_allThree_impossible`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma mixed_allThree_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hprod : rs.prod ≤ 2 ^ ((S_guess c).card + 1)) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 3) : False
```

This is the all-three-mixed-gates regime. The caller in `example_1_0` supplies
`rs.prod ≤ 2 ^ 58` after rewriting `|S_guess| = 57`.
