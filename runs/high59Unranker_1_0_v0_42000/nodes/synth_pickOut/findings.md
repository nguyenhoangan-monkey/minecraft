# Findings: synth_pickOut

## Revision 1 (informal planner)

- `candidate c δ` bit `i` (for `i < 59`) is: `c[i]` if `i < 23`; `true ^^ δ₀` at 23; `true ^^ δ₁` at 24;
  `c[51] ^^ δ₀` at 53; `c[52] ^^ δ₁` at 54; `c[i-2]` otherwise. Checked on 4,720,472 triples
  (`scratch/check.py`), 0 mismatches.
- `pick3 a b c d` bits, verified on all 16 inputs:
  - bit 0 = `(d && (c && (a ^^ b))) ^^ ((d ^^ true) && (a ^^ ((a ^^ true) && ((b ^^ true) && c))))`
  - bit 1 = `(d && ((a && b) ^^ (c && (a ^^ b)))) ^^ ((d ^^ true) && ((a ^^ true) && ((b ^^ c) ^^ (b && c))))`
- An unshared gate tree (built with `Synthesis.binary`) costs 11 + 13 gates for the two pick bits.
  The four output bits cost 12 + 14 + 12 + 14 = 52 ≤ 80. The other 55 output bits are bits of `C`
  and cost 0.
- `synthesis_xor`, `synthesis_and`, `synthesis_mux` and `synthesis_const` in
  `Minecraft/Computability/Unranker.lean` are NOT exported: `#check` reports unknown identifier.
  Re-create them locally as `have`s by
  `simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.xor`.
- `BitVec.getLsbD_of_ge (x : BitVec w) (i) : w ≤ i → x.getLsbD i = false` exists.
  `BitVec.getLsbD_ge` does not.

Plan of record: `scratch/blueprint.md`. All steps are `[ELEM]`, with no child lemmas and no
`bv_decide`.
# Findings: synth_pickOut

- PROVED directly (empty subgoal block), following the blueprint as written: 52 gates <= 80.
- Bit formula (local `hcb`): for i < 59, (candidate c δ)[i] = c[i] (i<23), true^^δ0 (23), true^^δ1 (24),
  c[51]^^δ0 (53), c[52]^^δ1 (54), c[i-2] otherwise. Proved bitwise from root's `hrep` plus a `hv0`
  bit formula for v0Target (uses BitVec.getLsbD_of_ge for δ bits >= 2).
- pick3 bit formulas (XOR/AND over Bool^4) close by kernel `decide`.
- Local wrappers `sx`/`sa` via `simpa [gf2Interp] using Synthesis.binary ... Gf2Op.xor/and` work for
  arbitrary sub-syntheses (not only of_mem). No bv_decide, no native_decide.
- No divergence from blueprint.
