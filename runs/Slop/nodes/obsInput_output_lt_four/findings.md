# `obsInput_output_lt_four`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma obsInput_output_lt_four {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} {i : Fin (64 + digitWidth rs)}
    (hk : c.outputs k = Wire.input i) (hi : i.val < 64) : k.val < 4
```

If an output is wired directly to an observation input, that output bit is one
of the low four bits. An observation bit cannot equal a seed bit `≥ 4`.
