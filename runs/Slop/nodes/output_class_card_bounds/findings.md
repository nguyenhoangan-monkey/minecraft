# Findings: output_class_card_bounds

## Revision 1 (informal planning)
1. The target is pure Finset bookkeeping. Conjuncts 1, 2 and 6 are direct instances of the existing
   graph node `wire_class_facts` (output count under `hne`; mixed bound with `R = ∅` under `hinj`;
   gate partition count). Plan takes it as a `[LEMMA]` dependency (verbatim statement), not a copy.
2. Conjunct 5 = obs-shape clause of `wire_class_facts` + `hlow` (the input case is
   `Fin.castAdd D i`, value `i.val < 64`, so `hlow` forces `k < 4`, contradicting `4 ≤ k`).
3. Conjunct 3 = conjunct 5 + generic lemma `card_le_card_of_forall_exists_eq`
   (two injections `f`, `g` into a common type; proof via `S.image f ⊆ G.image g`). No Mathlib lemma
   of this exact shape was found.
4. Conjunct 4 = `card_filter_add_card_filter_not` at threshold 4 plus `Fin.card_filter_val_lt`
   (`{i : Fin 64 | i < 4}.card = min 64 4`).
5. Each of `hne`, `hinj`, `hlow` is genuinely needed (counterexamples in blueprint §5).
6. Random model check (`scratch/check_counts.py`, 11,909 circuits): all six conjuncts hold.

## Formal proof (prover)
Proved directly, empty subgoal block. Divergence: `wire_class_facts` is not in scope in this node's
scaffold (unknown identifier), so its needed clauses are re-proved inline (input-wire singleton
support, obs/mix output shapes, the two filter partitions). Blueprint s2 became a local
`have hinject` (image of `S` under `c.outputs` lands in the image of `G` under `Wire.gate`). No
`[CRUX]` in the blueprint; nothing delegated.
