# `obsGate_cone_output_four`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma obsGate_cone_output_four {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} (hk : 4 ≤ k.val) {r : Fin c.size}
    (hout : c.outputs k = .gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r
```

An obs-only gate with at most one earlier constant/obs-only gate can output a
high bit only when that bit is bit 4 and an earlier constant gate exists.
