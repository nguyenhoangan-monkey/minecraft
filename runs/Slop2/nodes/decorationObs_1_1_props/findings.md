# Findings: decorationObs_1_1_props

## Revision 1 (informal planner)

- All 8 fields of `DecObsProps11 (decorationObs 1 1)` hold. I checked them by brute force against a
  Python port of `Minecraft/Reference.lean` (`scratch/verify_props11.py`, 0 failures).
- `obsTable11` (64 values) and `sep6Obs11` (6 values) are recorded verbatim in
  `scratch/blueprint.md` §3. They agree with the parent's `findings.md`.
- The `(1,1)` observation matrix on `seed64` is invertible over GF(2). Its inverse rows are
  `dualRows11` (in the blueprint). The readout `mask_j = c1·onesMask_j ⊕ chi·vHiMask_j` uses
  `onesMask = 0x3f5b2c08dc204ae4` (weight 28) and `vHiMask = 0x7128f21c65f8eef5` (weight 35).
  Their XOR `0x4e73de14b9d8a411` has weight 31.
- `orMaskList` certificates verified with the exact Lean semantics:
  - pair patterns, unified over `hi`, with `||| twoPow i`: 512 passes;
  - `pair_not_imp_hi_b`: 128 passes;
  - `triple_not_imp_hi`: 4096 passes;
  - `triple_and_xor_not_zero` (with `p ≠ q`): 4032 passes;
  - `triple_and_sep6` (`m6 &&& ~~~m64 = 0`): 4096 passes.
- `gf2Dot_comm` is NOT public in `Minecraft.Computability.CircuitIR` (the `#check` probe says
  unknown identifier). Use `gf2Dot_xor_right`, `gf2Dot_unit_right` and `gf2Dot_zero_right`.
- The template is `Minecraft/Decoration/Example_1_0.lean`, lines 445-1156. It is a `module` file
  with non-public lemmas, so helpers must be copied (with an `11` suffix), not imported.
- Main risk: kernel time for the 4096-pass `decide +kernel` certificates. Mitigations: batch the
  outer index, or use symmetry to halve the passes.
