# `circuitInverts_basic`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma circuitInverts_basic {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod
```

An inverting circuit has injective outputs, no constant output, and enough
guess space to realize every assignment of the guess-only output bits.
`obsOnly_gate_bounds` starts from this lemma.
