# `obsGates_three_high_card_le_one`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma obsGates_three_high_card_le_one {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1
```

A size-≤3 inverting circuit has at most one obs-only output at a bit `≥ 4`.
