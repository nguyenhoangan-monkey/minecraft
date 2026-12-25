# Mathematical Context Briefing for Subgoal: `regime57_obs5_threeMix_gate0Unused_impossible`

You are the **lemma_informal_prover** and this node is in phase **`informal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `regime57_obs5_threeMix_gate0Unused_impossible`
- **Target Lean Declaration**:
```lean
theorem regime57_obs5_threeMix_gate0Unused_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize3 : c.size = 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hguess57 : (S_guess c).card = 57)
    (hmix2 : (S_mix c).card = 2)
    (hgmix : G_mix c = Finset.univ)
    (hgate0 : ∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate ⟨0, by omega⟩) : False
```

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem regime_card57_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard57 : (S_guess c).card = 57) : False`
- **Parent Blueprint**: If `nodes/regime_card57_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ :=
    concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 1) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by
      ext
      rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps11 (decorationObs 1 1) := decorationObs_1_1_props
  obtain ⟨hmr_pow, hsupp⟩ := mixed_radix_bounds rs
  obtain ⟨hinj, hne, hcap, hsum, hmixle, hobsSub⟩ :=
    circuit_basic_and_obs_lt_five hobs hsize hinv
  have hobs_le : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hmix_le : (S_mix c).card ≤ 3 :=
    hmixle.trans ((Finset.card_le_univ (G_mix c)).trans (by rw [Fintype.card_fin]; exact hsize))
  have hguess_le : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hcap.trans hprod_le)
  have hcases : (S_guess c).card = 56 ∨ (S_guess c).card = 57 ∨ (S_guess c).card = 58 := by
    omega
  rcases hcases with h56 | h57 | h58
  · exact regime_card56_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h56
  · exact regime_card57_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h57
  · have hw58 : digitWidth rs = 58 := hmr_pow 58 (by rw [h58] at hcap; omega)
    exact regime_card58_impossible hobs hw58 hsize hinv hinj hne hsum hmixle hobsSub h58

theorem regime_card57_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard57 : (S_guess c).card = 57) : False :=
by
  have hgate_card :
      (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
    let P : Fin c.size → Prop := fun r => wireUsesObs c (Cslib.Circuits.Wire.gate r)
    let Q : Fin c.size → Prop := fun r => wireUsesGuess c (Cslib.Circuits.Wire.gate r)
    have hsplit1 :
        ((Finset.univ : Finset (Fin c.size)).filter P).card +
        ((Finset.univ : Finset (Fin c.size)).filter (fun r => ¬ P r)).card = c.size := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c.size))) P)
    have hsplit2 :
        (G_mix c).card + (G_obs c).card =
        ((Finset.univ : Finset (Fin c.size)).filter P).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin c.size)).filter P) Q
      have h1 : ((Finset.univ : Finset (Fin c.size)).filter P).filter Q = G_mix c := by
        ext r; simp [G_mix, P, Q]
      have h2 : ((Finset.univ : Finset (Fin c.size)).filter P).filter (fun r => ¬ Q r) =
          G_obs c := by
        ext r; simp [G_obs, P, Q]
      rw [h1, h2] at h
      exact h
    have hsplit3 :
        (G_guess c).card + (G_const c).card =
        ((Finset.univ : Finset (Fin c.size)).filter (fun r => ¬ P r)).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin c.size)).filter (fun r => ¬ P r)) Q
      have h1 : ((Finset.univ : Finset (Fin c.size)).filter (fun r => ¬ P r)).filter Q =
          G_guess c := by
        ext r; simp [G_guess, P, Q]
      have h2 : ((Finset.univ : Finset (Fin c.size)).filter (fun r => ¬ P r)).filter
          (fun r => ¬ Q r) = G_const c := by
        ext r; simp [G_const, P, Q]
      rw [h1, h2] at h
      exact h
    omega
  have hobs_le : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hcases :
      ((S_obs c).card = 4 ∧ (S_mix c).card = 3) ∨
      ((S_obs c).card = 5 ∧ (S_mix c).card = 2) := by
    omega
  rcases hcases with ⟨hobs4, hmix3⟩ | ⟨hobs5, hmix2⟩
  · have hsize3 : c.size = 3 := by omega
    have hgmix_card : (G_mix c).card = 3 := by omega
    have hgmix_univ : G_mix c = Finset.univ :=
      Finset.eq_univ_of_card (G_mix c) (by rw [Fintype.card_fin]; omega)
    exact regime57_obs4_allMix_impossible hobs hprod hsupp hinv hinj hne hobsSub hobs4 hcard57
      hmix3 hsize3 hgmix_univ
  · have hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) :=
      Finset.eq_of_subset_of_card_le hobsSub (by rw [hobs5]; decide)
    have hgmix_cases : (G_mix c).card = 2 ∨ (G_mix c).card = 3 := by omega
    rcases hgmix_cases with hgmix2 | hgmix3
    · have hgguess_cases : (G_guess c).card = 0 ∨ (G_guess c).card = 1 := by omega
      rcases hgguess_cases with hgg0 | hgg1
      · have hgguess0 : G_guess c = ∅ := Finset.card_eq_zero.mp hgg0
        exact regime57_obs5_twoMix_noGuess_impossible hobs hprod hsupp hsize hinv hinj hobsEq
          hcard57 hmix2 hgmix2 hgguess0
      · have hsize3 : c.size = 3 := by omega
        exact regime57_obs5_twoMix_oneGuess_impossible hobs hprod hsupp hsize3 hinv hinj hobsEq
          hcard57 hmix2 hgmix2 hgg1
    · have hsize3 : c.size = 3 := by omega
      have hgmix_univ : G_mix c = Finset.univ :=
        Finset.eq_univ_of_card (G_mix c) (by rw [Fintype.card_fin]; omega)
      by_cases hgate0 : ∃ a : Fin 64, c.outputs a = Cslib.Circuits.Wire.gate ⟨0, by omega⟩
      · exact regime57_obs5_threeMix_gate0Out_impossible hobs hprod hsupp hsize3 hinv hinj
          hobsEq hcard57 hmix2 hgmix_univ hgate0
      · exact regime57_obs5_threeMix_gate0Unused_impossible hobs hprod hsupp hsize3 hinv hinj
          hobsEq hcard57 hmix2 hgmix_univ (fun k hk => hgate0 ⟨k, hk⟩)
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

## 7. Established Findings
- **Your own**: `nodes/regime57_obs5_threeMix_gate0Unused_impossible/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- Write your plan to `nodes/regime57_obs5_threeMix_gate0Unused_impossible/scratch/blueprint.md`. Everything downstream of you reads it there, and nothing else you produce is kept.

## 9. Subtree Ledger

*No live decomposition.*

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem mixed_radix_bounds (rs : List ℕ) :
    (∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧
    (∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=planned`** — You have written a complete, rigorous plan to `scratch/blueprint.md` — every case discharged, nothing hand-waved. The node moves to formalization and a prover works from that file.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=planned --node_id=regime57_obs5_threeMix_gate0Unused_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=refute`** — You have concrete evidence the target is FALSE — a specific witness, not a suspicion. Name the witness in `--reason`. The node moves to disproof, where the next agent must derive `False` from the target taken as an axiom.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=refute --node_id=regime57_obs5_threeMix_gate0Unused_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=failed`** — The route you planned is closed: you established that this particular approach cannot reach the target. This does NOT kill the node and it is NOT a verdict on the target — the target may well still be true, and saying so is the point. The node comes straight back to planning with your reason attached, so `--reason` must say what you ruled out and what it leaves open, in enough detail that the next planner does not walk the same route. Nothing you can do ends a node except `refute`, which needs a witness and a kernel-checked derivation of `False`.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=failed --node_id=regime57_obs5_threeMix_gate0Unused_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

