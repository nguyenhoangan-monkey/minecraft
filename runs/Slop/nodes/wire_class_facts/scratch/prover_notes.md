# Prover notes: wire_class_facts

Idea: representation by constructor case on the output wire + Finset filter partition counting.

- Input wire `.input idx` has support `{idx}` (wireSupport_input). So Obs ↔ idx<64, Guess ↔ 64≤idx;
  never both. Obs-only input: idx = castAdd D ⟨idx,_⟩. Guess-only input: idx = natAdd 64 ⟨idx-64,_⟩.
- Gate wire `.gate r` in output class X satisfies literally the G_X filter predicate at r.
- Conjunct 4: split univ by p := Obs(gate r) (card_filter_add_card_filter_not), then each half by
  q := Guess(gate r); filter_filter merges; omega. RHS = card univ = c.size.
- Conjunct 5: same split over outputs; the (¬Obs ∧ ¬Guess) class is empty since a support index
  i is either <64 (Obs) or ≥64 (Guess).
- Conjunct 6: c.outputs maps S_mix injectively into (G_mix \ R).image gate (conjunct 1 + hRout gives
  r ∉ R). card image = card (G_mix \ R) = |G_mix| - |R|, |R| ≤ |G_mix|; omega.
Closed; no gaps.
