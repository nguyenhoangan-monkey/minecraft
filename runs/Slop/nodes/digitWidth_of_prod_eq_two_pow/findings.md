# `digitWidth_of_prod_eq_two_pow`

Status: proved in `Minecraft/Decoration/Example_1_0.lean`.

```lean
lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M
```

If the mixed-radix bases multiply to a power of two, the encoding uses exactly
that many bits. The card-58 branch of `example_1_0` only needs this width
identity. Bijectivity of `digitBits` is not required.
