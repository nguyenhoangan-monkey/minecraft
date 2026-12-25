# Blueprint: `obsGate_after_w4_not_high`

The hypothesis on gate arguments says that every gate argument of `r` is either
the unique gate that outputs bit 4, or a constant gate. Combined with
guess-freeness, every argument of `r` is an atom: an observation bit, bit 4, or
a constant (`w4ConstGate_arg_atoms`).

`gf2Gate_atoms_ne_highBit` then says that a GF(2) gate on such atoms never
computes a seed bit `≥ 5`. XOR reduces to an obs-affine form of length at most
2. AND with an observation bit is killed by `obs_and_ne_highBit`. AND of bit 4
and constants is invariant between the seeds `0` and `2^k`.
