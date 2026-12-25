# Blueprint: `obsInput_output_lt_four`

Suppose output `k` is the observation input `i`. Inversion says that this
observation bit equals seed bit `k` on every seed. If `k ≥ 4`, that contradicts
`obs_ne_highBit`.

The low-bit fields of `DecObsProps` already give `o_j = w_j` for `j < 4` and
`o_4 = ¬ w_4`, so a direct observation-input output can only be one of bits
`0,1,2,3`. Bit 4 cannot be a direct observation-input output.
