# Findings: oneObs_r1_xor_linear_impossible

## Informal phase (Revision 1)
- The target is true and elementary. It was planned with no `[LEMMA]` children: s1-s7 are all `[ELEM]`, and s6 is the crux.
- Mechanism: each wire becomes `⟨M, obs w⟩ ⊕ (e ∧ w_m)` with `wt M ≤ 2`, `5 ≤ m`, `m ≠ b`. For the `e = false`
  branches take `m := a`. XOR the two forms to get `wt ≤ 4`. On `seed64 r` every high bit equals `[32 ≤ r]`, so
  `hobs.lin_indep M false (!(e₁ ^^ e₂))` (weight `≤ 5`) gives `M = 0`. Then `w = 2^b` gives `true = false`.
- The argument does not need `p ≠ q`, `m₁ ≠ m₂`, or an even number of high bits. Only the `mask = 0` conjunct of `lin_indep` is used.
- `hab` is necessary: with `a = b`, `f = w_a ⊕ 0` would be a counterexample. `hb` is needed so that `w_b` is a high bit on the seeds.
- Names confirmed by probe: BitVec.getLsbD_twoPow/xor/zero/ofNat/allOnes, Nat.testBit_lt_two_pow,
  Finset.card_union_le/card_le_card/card_le_two/card_singleton, gf2Dot_zero/xor/unit.
- Source: parent blueprint nodes/card57_oneObs_impossible/scratch/blueprint.md step s5. The `(L, T)` lists there are
  replaced by an `(M, e, m)` normal form. The lin_indep template is `obs_affine_ne_bit` in Minecraft/Decoration/Example_1_0.lean.

## Formal phase
- Proved directly (no subgoals). Blueprint s1-s7 realized as local `have`s inside the proof (the DEFINITIONS block forbids lemmas); the crux s6 is the `hweight`/`hrel`/`hM0` steps plus the `2^b` evaluation at the end of the proof.
- Tactic notes: `simp` closes `(twoPow 64 b).getLsbD m = false` only when given `m.val ≠ b.val` (that orientation), and `rw [hM0]` followed by `simp` handles `gf2InnerProduct 0 _` without needing `0#64`.
