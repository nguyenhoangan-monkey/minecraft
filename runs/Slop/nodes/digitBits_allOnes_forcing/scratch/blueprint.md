# Blueprint: `digitBits_allOnes_forcing`

## Support bound

If a guess `g` has `s` one-bits in `digitBits rs g`, then `2 ^ s ≤ rs.prod`.
If some encoded bit is zero, the inequality is strict
(`digitBits_support_bound`).

The bound is digitwise. A digit `d < r` with `k` one-bits among its low
`clog 2 r` bits satisfies `2 ^ k ≤ r`, and `k < clog 2 r` forces `2 ^ k < r`.
The head digit and the tail encoding contribute independent factors, so the
product of the local bounds is the global bound.

## Forcing

If `|J| = M` and `rs.prod ≤ 2 ^ (M + 1)`, either the encoding is at most
`M + 1` bits wide, or any guess that sets every bit of `J` must leave every
bit outside `J` clear.

Suppose the width is at least `M + 2`, and some guess sets all of `J` and also
sets a bit `e ∉ J`. That guess has at least `M + 1` one-bits, so
`rs.prod ≥ 2 ^ (M + 1)`. Combined with the product bound, `rs.prod = 2 ^ (M + 1)`.
A missing encoded bit would make the support bound strict, contradicting
equality. Width `≥ M + 2` therefore forces every extra bit clear whenever `J`
is all ones.

The independent check `scratch/test_cases.py` enumerates small radix lists and
confirms both the support bound and the forcing conclusion.
