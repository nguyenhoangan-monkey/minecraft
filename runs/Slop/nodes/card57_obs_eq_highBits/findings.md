# Findings: card57_obs_eq_highBits

## Revision 1 (informal planning)
- Both parts follow from the single field `hobs.not_zero_B0_16 i` (r : Fin 16 with o_i(ofNat r) = true): for r < 16 = 2^4 every bit k >= 4 of `ofNat 64 r` is false, so both w_p and w_p ^^ w_q are false at that state. No children.
- The parent sketch's special case `p = 4` via `ne_w4_B0` is unnecessary: the bound r < 2^4 already covers k = 4. The hypothesis `p ≠ q` is unused.
- `#check`-confirmed: `DecObsProps.not_zero_B0_16`, `BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`, `Nat.pow_le_pow_right`, `Bool.false_xor`, `Bool.xor_false`, `Bool.false_ne_true`.
- Numerical: on the real `obsTable`, no (i, p>=4) or (i, p≠q>=4) identity survives even on r < 16.

## Formal proof (prover)
- Proved directly following the blueprint, no subgoals. BF2 closes with
  `rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hlt, Bool.and_false]`; the contradiction `true = false ^^ false`
  closes with `Bool.noConfusion` (definitional reduction of the xor).
