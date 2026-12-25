# Findings: wire_class_facts

## Revision 1 (informal planning)

1. The target is obs-free bookkeeping: the only semantic fact used is
   `Cslib.Circuits.Program.wireSupport_input : program.wireSupport (Wire.input idx) = {idx}`.
   Nothing about gate supports is needed.
2. Gate/output counts follow from two nested `Finset.card_filter_add_card_filter_not` splits plus
   `Finset.filter_filter`; the `(¬obs ∧ ¬guess)` output class is empty under nonempty supports.
3. Conjunct 6 is proved via the image `(G_mix \ R).image Wire.gate` and
   `Finset.card_le_card_of_injOn c.outputs`, avoiding a choice function (safe when `c.size = 0`).
4. Names that do NOT exist here: `Finset.filter_card_add_filter_neg_card_eq_card`,
   `Finset.card_disjoint_union`, `Cslib.Circuits.Program.wireSupport_gate`.
5. Random model check (`scratch/test_cases.py`, 20000 circuits, arbitrary gate supports) confirms all
   six conjuncts. Plan of record: `scratch/blueprint.md` (all ELEM, no children).

## Prover (formal) — proved directly
6. Proved in full with no subgoals, following the blueprint. The only change: helper s0
   (`four_way_card`) was not created. The two `card_filter_add_card_filter_not` splits are applied
   directly to the unfolded goal (no `classical`, so the instances match the defs), then `omega`.
7. `Fin.castAdd D ⟨idx.val, _⟩ = idx` holds by `rfl` (after `congr 1`, nothing is left to prove).
   The named argument of `Cslib.Circuits.Wire.gate` is `inputCount`.
