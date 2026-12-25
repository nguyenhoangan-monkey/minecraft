# Blueprint: `digitWidth_of_prod_eq_two_pow`

`digitWidth rs` is the sum of `Nat.clog 2 r` over the bases `r ∈ rs`. Each
guess `g < rs.prod` is encoded by writing each digit in `clog 2 r` bits.

If `rs.prod = 2 ^ M`, every base is itself a power of two. For a cons list,
`r * rs.prod = 2 ^ M` factors by unique factorization of powers of two
(`two_pow_factor_of_mul_eq`): `r = 2 ^ a` and the tail product is `2 ^ b` with
`a + b = M`. Then `Nat.clog 2 (2 ^ a) = a`, and the induction hypothesis gives
`digitWidth rs = b`.

The empty list forces `2 ^ M = 1`, so `M = 0` and the width is 0.
