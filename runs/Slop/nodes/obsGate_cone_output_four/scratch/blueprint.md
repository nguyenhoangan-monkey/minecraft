# Blueprint: `obsGate_cone_output_four`

The small-cone classification `obsGate_small_cone_shapes` leaves three shapes.

1. An obs-affine form of length at most 3. By `obs_affine_ne_bit`, this equals
   a high bit only for bit 4 with constant term `true`. A true constant term
   needs an earlier constant gate.
2. An AND with an observation bit. This cannot equal a high bit, by
   `obs_and_ne_highBit`.
3. `(o_i ∧ o_j) ⊕ o_l`. This cannot equal a high bit, by
   `obs_and_xor_ne_highBit`.

The only surviving case is bit 4 produced by `o_4 ⊕ 1`, which requires a
constant gate earlier in the cone.
