# `digitBits_allOnes_forcing`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false
```

The current statement needs only the product bound and `|J| = M`. The older
hypotheses `0 < rs.prod` and surjectivity of the restricted encoding are gone.

`mixed_allThree_impossible` applies this with `M = |S_guess|` and
`J = guessInIndices c`.
