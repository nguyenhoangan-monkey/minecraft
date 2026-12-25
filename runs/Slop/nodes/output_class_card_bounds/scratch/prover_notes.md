# Prover notes: output_class_card_bounds

Idea: partition bookkeeping + injection count (image of injective map). Follow blueprint.

- Unpack `wire_class_facts c` (proved): mix shape, obs shape, gate count hG, hsum, mix bound.
- Conj 1: `hsum hne`. Conj 6: `hG`.
- Conj 2: mix bound with R = ∅ (vacuous avoidance), card ∅ = 0.
- Conj 5: k ∈ T => k ∈ S_obs, 4 ≤ k. Obs shape: either out k = input (castAdd D i) — then hlow gives
  k < 4 (value of castAdd is i.val < 64), contradiction — or out k = gate r with r ∈ G_obs, done.
- Conj 3: T.image outputs ⊆ (G_obs).image gate (by conj 5); card_image_of_injective on both sides
  (outputs injective by hinj, gate injective by constructor injectivity).
- Conj 4: |S_obs| = |T| + |S_obs.filter (¬ 4 ≤ ·)|; the second ⊆ univ.filter (· < 4), card 4.
  omega.
