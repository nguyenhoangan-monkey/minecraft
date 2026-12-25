# Findings: card56_structure

## Revision 1 (informal plan)
- Counting under the hypotheses has the unique solution `c.size = |G_mix| = |S_mix| = 3`,
  `|S_obs| = 5` (`scratch/count_check.py`).
- Input wires have singleton support (`Cslib.Circuits.Program.wireSupport_input`), so mixed outputs
  are gates; with `hinj` the 3 mixed outputs fill the 3 gates (template `mix_outputs_onto_gates`,
  `Minecraft/Decoration/Example_1_0.lean` 2218-2240).
- With `G_mix = univ`, a guess-only output cannot be a gate, hence is `input (natAdd 64 j)`;
  `J := univ.filter (∃ k ∈ S_guess, outputs k = input (natAdd 64 j))` has card 56 via
  `Finset.card_bij` (template `guessInIndices_card_eq`, lines 2157-2176).
- Plan is all-`[ELEM]`, no children. Example_1_0.lean is not imported by the Slop2 scaffold, so
  helpers must be re-proved locally under node-specific/private names.

## Formal proof (prover)
- Proved directly, no subgoals, following blueprint s1-s10 with no divergence. Helpers H1/H2
  (input wire obs/guess usage) are inline `have`s via `simp [wireUsesObs/wireUsesGuess,
  Cslib.Circuits.Program.wireSupport_input]`. Verified VALID, standard axioms only.
