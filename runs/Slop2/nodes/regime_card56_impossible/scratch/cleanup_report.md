# Cleanup report: recovered proof of `regime_card56_impossible`

## Original (as recovered)
- Checked on `scratch/recovered_proof.lean`. `cmp` shows it is byte-identical to `proof_scaffold.lean`.
- `lean_verifier_tool_bin ... --target_name=regime_card56_impossible --timeout=480 --json_output`
  returned **VALID**, axioms `propext, Classical.choice, Quot.sound`, no warnings.
- The signature in the recovered file differs from the one in `context.md`. It renames
  `hcap` to `_hcap` and splits the implicit binders over two lines. Under the rule that the
  signature must match character for character, `submit` may reject it.

## Cleaned file: `scratch/recovered_proof_clean.lean`
The `[START_IMMUTABLE_CONTEXT]` block is byte-identical (checked with `diff`). The theorem
statement is now exactly the one in `context.md` (`hcap`, one-line implicit binders). There are no
subgoals, no `sorry`, no `native_decide` and no new axioms.

Changes:
- **Repeated arguments became named lemmas.** The seed bit facts were proved three times
  (SF1–SF4) and are now `lowSeed_getLsbD_high`, `highSeed_getLsbD_high`,
  `twoPow_getLsbD_self` and `twoPow_getLsbD_of_ne`. The output-trace fact was proved twice
  (`T1`) and is now `trace_outputs_eq`.
- **"Known wire" is now a definition.** The certificate `∃ s, …` was written out about ten
  times. It is now `abbrev KnownAt`, with `KnownAt.congr` and four constructors
  (`knownAt_obsBit`, `knownAt_seedBit`, `knownAt_seedBit_xor_obsBit`,
  `knownAt_seedBit_xor_seedBit`). The two exclusion arguments that were local `have`s in
  `gate_step_extra_wire` are now documented lemmas, `not_and_of_knownAt` and
  `not_xor_of_knownAt`.
- **The `partner` helper and its case splits are gone.** Single-bit patterns now come from the
  pair fields with `i = j` (`obsBit_pattern_lo/hi`). `upper` in `card56_final_count` now uses
  `pair_00_B1 i0 i` directly, with no `i0 = i` case split. `pair_pattern_hi` was no longer used,
  so it was removed.
- **Long proofs were split.** The local `have`s inside `digitBits_support_bound` are now the
  lemmas `two_pow_card_testBit_le`, `two_pow_card_testBit_le_of_lt` and `trueBits_card_cons`, and
  the `aux` wrapper is gone. The topological-order induction inside `mixed_gate_semantics` is now
  `gf2Program_wires_gate_lt`. The inline `hsum` and `hmixle` proofs in the main theorem are now
  `card_output_classes` and `card_S_mix_le_card_G_mix`.
- **Dead code was removed.** This covers the alias `have`s in the main theorem (`hprod`,
  `hcard56`, `hne`, the `hsupp` pass-through) and the `hsupp` parameter of
  `card56_final_count`, which now calls `digitBits_support_bound` itself. It also covers
  unneeded intermediates in `card56_structure` (`hM3`, `hG3`) and the merged `hbi2`/`hobs2`
  helper in `mixed_gate_semantics`.
- **Docstrings were added.** The definitions block opens with a short outline, and each
  nontrivial lemma's docstring explains the mathematics (the test seeds, the capacity count and
  the pigeonhole step).

Line count: 1240 lines before, 1202 after. The new docstrings take up most of the lines saved.

## Final verification
`lean_verifier_tool_bin --code_file=<abs>/scratch/recovered_proof_clean.lean --target_name=regime_card56_impossible --timeout=480 --json_output`
returned **VALID**, axioms **`propext, Classical.choice, Quot.sound`**. There is one warning: the
unused-variable linter flags `hcap`. That hypothesis is part of the fixed statement and is not
needed: the proof uses `rs.prod ≤ 2 ^ 58` instead.

## Caveat for submission
All helper lemmas live in `-- [START_DEFINITIONS]`, as they did in the recovered file. The prover
directive says that block accepts only `def/abbrev/structure/inductive/class/instance`. The scaffold
comments in peer nodes say "helper definitions or lemmas". If `submit` refuses lemmas there, the
lemmas would have to be inlined as `have`s in the proof block.
