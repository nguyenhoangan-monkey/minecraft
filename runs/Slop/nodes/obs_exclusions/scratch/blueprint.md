# Blueprint: abstract `DecObsProps` exclusions

All statements assume `hobs : DecObsProps obs`.

## Witness families

- `obs_exists_highZeros_set`: every observation bit is set on some seed whose
  bits `≥ 4` are clear. The witness is a seed in `{0, …, 15}`.
- `obs_exists_highOnes_clear`: every observation bit is clear on some seed whose
  bits `≥ 4` are set. The witness is a high-ones seed.

## Single-bit and pair exclusions

- `obs_and_ne_highBit`: `o_i ∧ Y` cannot equal a seed bit `≥ 4`. Evaluate the
  high-ones witness that clears `o_i`.
- `obs_ne_highBit`: `o_i` cannot equal a seed bit `≥ 4`. Evaluate the high-zeros
  witness that sets `o_i`.
- `obs_ne_xor_low_high`: `o_i` cannot equal `w_l ⊕ w_h` for `l < 4 ≤ h`.
- `obs_xor_ne_bits`: `o_i` cannot equal `w_a ⊕ w_m` if at least one of `a, m`
  is high.
- `obs_pair_xor_ne_highBits`: `o_{i0} ⊕ o_{i1}` cannot equal `w_a ⊕ w_b` for
  distinct high bits. Equal observation bits cancel. A pair involving bit 4
  becomes a weight-≤5 GF(2) relation after adding `o_4`. A pair of bits `≥ 5`
  is a weight-≤2 relation against two copies of `v_hi`, which cancel.
- `obs_and_ne_xor_highBits`: `o_i ∧ o_j` cannot equal `w_a ⊕ w_m` for distinct
  high bits.
- `obs_and_xor_ne_highBit`: `(o_i ∧ o_j) ⊕ o_l` cannot equal a high seed bit.
- `obs_affine_ne_bit`: an obs-affine form of length at most 4 equals a high bit
  `w_k` only for bit 4 with constant term `true`.
- `gf2Gate_atoms_ne_highBit`: a GF(2) gate whose arguments are `o_i`, `w_4`, or
  constants never computes a bit `≥ 5`.
- `highBit_ne_bin_obs_or_w4`: neither `w_m ∧ Y` nor `w_m ⊕ Y` equals `w_b` when
  `b ≥ 5`, `m ≠ b`, and `Y` is an observation bit or `w_4`.
- `obs_bin_zeroOnLow_ne_highBit`: if `Y` vanishes whenever a set of high bits
  distinct from `a` is clear, then `boolBin isXor o_i Y` cannot compute `w_a`.

## Extra wires

`gate0_extra_wire`: if gate 0 computes a high bit `w_a` from `o_i` and a guess
wire `U · j`, the gate is an `xor`, `j ∉ J`, and `U · j = w_a ⊕ o_i`. An `and`
is killed by `obs_and_ne_highBit`. If `j ∈ J`, then `U · j` is some other high
seed bit, contradicting `obs_xor_ne_bits`.

`gate1_extra_wire`: if gate 1 computes a different high bit `w_b` while gate 0
outputs `w_a`, then some extra guess wire `α₁ ∉ J` equals `w_b ⊕ o_{i1}` or
`w_b ⊕ w_a`. `Gate1Pair.cases_symm` splits the four mixed shapes.

`obs_extra_wire_pair_impossible`: one guess wire cannot be both `w_a ⊕ o_{i0}`
and either `w_b ⊕ o_{i1}` or `w_b ⊕ w_a` for distinct high bits.

## Covered gates

If every guess wire equals some high seed bit other than `w_a`, gate 1 cannot
compute `w_a` as an `and` or as an `xor` of its two arguments. These are
`gate1_covered_and_impossible` and `gate1_covered_xor_impossible`.
