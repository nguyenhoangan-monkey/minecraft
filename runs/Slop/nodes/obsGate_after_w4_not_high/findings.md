# `obsGate_after_w4_not_high`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma obsGate_after_w4_not_high {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} (hk : 5 ≤ k.val) {r : Fin c.size}
    (hout : c.outputs k = Wire.gate r) (hr : ¬ wireUsesGuess c (Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Wire.gate j →
      c.outputs 4 = Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b) :
    False
```

A guess-free gate whose gate arguments are the bit-4 output gate or constant
lines cannot output a bit `k ≥ 5`.
