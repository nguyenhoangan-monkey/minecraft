# Findings: card57_output_structure

- [Rev 1, informal] Target is pure Finset bookkeeping. Key facts: an input wire has singleton support,
  so it is never mixed (`Program.wireSupport_input`); any output using a guess input lies outside
  `S_obs = {0,1,2,3}`, hence has index ≥ 4 (closed fact `∀ k : Fin 64, k ∉ {0,1,2,3} → 4 ≤ k.val`
  closes by `decide`).
- Part 1 is a pigeonhole: `(S_mix c).image c.outputs ⊆ univ.image Wire.gate`, both of card 3, so
  equal (`Finset.eq_of_subset_of_card_le`). Child: `card57_mix_outputs_onto_gates`.
- Part 3 is choice-free: `(S_guess c).image outputs ⊆ (guessInIndices c).image (input ∘ natAdd 64)`,
  then `card_image_of_injective`, `card_le_card`, `card_image_le`. Child: `card57_guess_outputs_card_le`.
  Avoids needing a default element of `Fin D`.
- `wire_class_facts` (proved elsewhere) contains the gate/input classification, but is not in scope
  in the scaffold header; the two needed facts are inlined (s4, s7).
- Scaled-down model check (`scratch/test_cases.py`) found no counterexample to the statement.
