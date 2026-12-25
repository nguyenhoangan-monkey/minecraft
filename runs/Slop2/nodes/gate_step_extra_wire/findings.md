# Findings: gate_step_extra_wire

## Revision 1 (informal plan)

- **Target is true.** Uses only `pair_pattern_lo` / `pair_pattern_hi` of `DecObsProps11`.
- **AND exclusion (child `gse_known_and_false`).** If one AND argument is t-known
  (`s ⊕ [o_i]`, `s` zero on lower seeds, zero at `2^t`, constant `ε` on upper seeds), the AND is
  not `w_t`. Witness: `2^t` if there is no obs part, otherwise the upper seed where
  `o_i = ε` (`pair_pattern_hi i i' ε ε`). The lower-seed condition is not needed here.
- **XOR exclusion (child `gse_known_xor_false`).** XOR of two t-known wires is not `w_t`.
  Witnesses: `2^t` (no obs parts, or the same obs bit twice); a lower seed from `pair_pattern_lo`
  otherwise. The upper-seed condition is not needed here.
- **Glue.** Obs bits (`s ≡ 0`), earlier outputs `w_g` (`g ≥ 5`, `g ≠ t`) and digits in `K` are
  t-known. By `hobsUse` (after swapping with `boolBin` commutativity) one argument is known, so
  the gate is XOR and the other argument is a digit `α ∉ K` with `U α = w_t ⊕ other`.
- **Toy check.** `scratch/toy_check.py`: 36,000 cases, the named witness point never fails.

## Formal proof (proved directly)

- **Divergence.** Blueprint steps s3 (`gse_known_and_false`) and s4 (`gse_known_xor_false`) were
  not split out as child lemmas; each is about 10 lines and is proved inline as the local
  `have andF` / `have xorF` in `-- [START_PROOF]`. There was no single crux; the difficulty the
  blueprint spread over s3/s4 is discharged by those two `have`s. Everything else follows the
  blueprint (SF1-SF4, K1-K3, `core`, swap via `hobsUse`).
- Verified: compiles, axioms only `propext`, `Classical.choice`, `Quot.sound`.
