# Blueprint: `card58_firstMixedOutput_impossible`

With no guess-only gate, the earliest mixed gate has shape
`earliestMixGate_shape_noGuessGate`: it is `boolBin` of a guess input `j` and a
guess-free wire `Y` that is either an observation input or an earlier obs-only
gate.

`|S_guess| = digitWidth rs` covers every guess input, so digit `j` equals some
guess-only output bit `w_m`. The mixed output `a` is distinct from `m`, and
neither is obs-only.

If the gate is an `and`, then `w_a = w_m ∧ Y`, which is impossible for distinct
bits.

If the gate is an `xor`:

- When `Y` is an observation bit, `o_i = w_a ⊕ w_m`. At least one of `a, m` is
  high, otherwise `{a, m} ∪ S_obs` would be five distinct bits inside
  `{0,1,2,3}`. That contradicts `obs_xor_ne_bits`.
- When `Y` is an earlier obs-only gate, the counts force exactly one obs-only
  gate, `S_obs = {0,1,2,3}`, and both `a` and `m` high. The earlier obs-only
  gate has index 0, so it is `boolBin` of two observation bits. Then
  `o_p ∧ o_q` or `o_p ⊕ o_q` equals `w_a ⊕ w_m`, contradicting
  `obs_and_ne_xor_highBits` or `obs_pair_xor_ne_highBits`.
