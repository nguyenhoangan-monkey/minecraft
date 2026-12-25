# Findings: card57_obs_and_highBit

## Revision 1 (informal planning)
- Proof is a single witness: `hobs.not_one_B1_16 i` gives `r : Fin 16` with `o_i(allOnes ^^^ ofNat r) = false`; at that `w` every bit `x` with `4 <= x < 64` is `true` (BF3), so `false && Y w = false != true = w_x`. No children.
- `#check`-confirmed: `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`, `Nat.pow_le_pow_right`, `DecObsProps.not_one_B1_16`, `Bool.false_and`. `Nat.testBit_eq_false_of_lt` does not exist.
- `4 <= x` is necessary: for `x < 4`, `low_lt4` makes `o_x && true = w_x` hold.
