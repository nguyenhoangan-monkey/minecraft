# Findings: oneObs_r0_extra_wire_and_forcing

## Informal phase (Revision 1)
- Target is true and elementary; planned with no decomposition (all [ELEM]).
- Key facts: (a) `pair_00_B1` gives a B1 point where `Y₀ = false` in every branch of `hY₀`
  (no `p ≠ q` needed); this kills `isXor₀ = false` and the right branch of `hforce1`.
  (b) `α₀ ∈ J` would force `Y₀ = w_a ^^ w_m`: zero on B0, one at `2^a`; refuted by
  `pair_11_B0` (obs bit / AND), `pair_01_B0` (XOR, p ≠ q), `2^a` (XOR, p = q).
- Mathlib names confirmed: BitVec.getLsbD_ofNat, getLsbD_xor, getLsbD_allOnes, getLsbD_twoPow,
  Nat.testBit_lt_two_pow, Nat.pow_le_pow_right.
- Source: parent blueprint nodes/card57_oneObs_impossible/scratch/blueprint.md step s2.

## Formal phase
- Proved directly (no subgoals), following blueprint s1-s6 exactly; no divergence.
- Bit helpers proved inline: `BitVec.getLsbD_ofNat` + `Nat.testBit_lt_two_pow` for B0 high bits;
  `BitVec.getLsbD_xor`/`getLsbD_allOnes` for B1; `simp [a.isLt]` / `simp [Ne.symm hne]` for twoPow.
