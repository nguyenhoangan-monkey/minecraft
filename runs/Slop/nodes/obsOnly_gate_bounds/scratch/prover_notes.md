# Prover notes: obsOnly_gate_bounds

Idea: classification of wires by syntactic support (const / obs / guess / mix) + counting
identity |S_obs| + |S_guess| + |S_mix| = 64, with the semantic content isolated in one-gate
eliminations (s3, s4, s7). The plan of record (scratch/blueprint.md) is followed.

## Children (blueprint [LEMMA] steps the glue consumes directly)
- s2 circuitInverts_basic: hinj, hne, hcap.
- s3 obsInput_output_lt_four: hlow (output wired to obs input => k < 4).
- s4 obsGate_cone_output_four: used in Case B (C1).
- s6 output_class_card_bounds: hsum, hmix, hT, hobsT, hTgate, hG.
- s7 obsGates_three_high_card_le_one: Case A.
s1, s5 are used only by s4/s5/s7 (chain rule: not declared here; s7's/s4's planner declares them).

## Glue (s8), closed argument
Let nc,no,ng,nm be gate-class cards, T = S_obs.filter (4 ≤ ·).
hS58: |S_guess| ≤ 58 from 2^|S_guess| ≤ rs.prod ≤ 2^58 (Nat.pow_le_pow_iff_right).
hG: nc+no+ng+nm = c.size ≤ 3.

Case A: 3 ≤ nc+no. s7: |T| ≤ 1. nm = 0 (from hG), |S_mix| ≤ nm = 0. hsum: 64 = |S_obs|+|S_guess|+0
≤ (4+1) + 58 = 63. Contradiction.

Case B: nc+no ≤ 2.
(C1) for k ∈ T: hTgate gives r ∈ G_obs with outputs k = gate r. F := (G_const ∪ G_obs).filter (· < r)
⊆ (G_const ∪ G_obs).erase r, card ≤ card(G_const ∪ G_obs) - 1 ≤ nc + no - 1 ≤ 1 (card_union_le
suffices! no disjointness needed: |A ∪ B| ≤ |A|+|B|; r ∈ A ∪ B so erase has card |A∪B| - 1).
s4 gives k.val = 4 and some κ ∈ G_const (so nc ≥ 1).
B1: T nonempty: pick k ∈ T; nc ≥ 1. T ⊆ {4} as a set of Fin 64 => |T| ≤ 1; 1 ≤ |T| ≤ no.
   nc + no ≤ 2 => nc = 1, no = 1, ng + nm ≤ 1. |S_obs| ≤ 4 + |T| ≤ 5; |S_mix| ≤ nm.
   64 = |S_obs| + |S_guess| + |S_mix| ≤ 5 + 58 + nm => nm = 1, ng = 0, |S_obs| = 5, |S_guess| = 58,
   |S_mix| = 1. S_obs ⊆ {0,1,2,3,4}: k ∈ S_obs, either k < 4 or k ∈ T so k = 4. Card of target = 5
   so equality (Finset.eq_of_subset_of_card_le).
B2: T = ∅: S_obs ⊆ {0,1,2,3} (k ∈ S_obs, k ≥ 4 would be in T), |S_obs| ≤ 4 (hobsT).
   |S_mix| ≤ nm ≤ 3. hsum => |S_guess| + |S_mix| ≥ 60.
   - |S_guess| = 58: |S_mix| ≥ 2 so nm ≥ 2: left/second.
   - else |S_guess| ≤ 57: |S_mix| = 3 = nm, |S_obs| = 4, |S_guess| = 57, nc=no=ng=0.
     S_obs = {0,1,2,3} via subset + card. Right disjunct.
