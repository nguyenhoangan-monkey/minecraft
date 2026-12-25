# Blueprint: `card58_secondGateOutput_impossible`

`G_mix` is the whole gate set, so there is no guess-only gate. Combined with
`|S_guess| = digitWidth rs`, every guess input equals some high seed bit other
than the output bit `a` of gate 1.

Gate 0 is mixed of index 0, so it is `boolBin` of one observation bit and one
guess bit. Gate 1 decomposes into a `Gate1Decomp`. Substituting the inversion
trace, bit `a` equals the binary combination of the two `Gate1Arg` values of
gate 1.

If gate 1 is an `and`, `gate1_covered_and_impossible` applies. If gate 1 is an
`xor`, `gate1_covered_xor_impossible` applies. Both lemmas only need that every
guess wire equals some high seed bit distinct from `a`.
