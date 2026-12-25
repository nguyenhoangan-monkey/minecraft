# Mathematical Context Briefing for Subgoal: `regime_card57_impossible`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `regime_card57_impossible`
- **Target Lean Declaration**:
```lean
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
    (hcard57 : (S_guess c).card = 57) : False
```

> [!IMPORTANT]
> **Why you were called: this decomposition was approved before, and the branch under it has been re-planning itself since without closing anything — 4.0 planning attempts on its worst child branch, where a healthy branch is 1.** Work already exists below it. Retiring it now orphans that work, so default to `--action=approved` unless the split is actually wrong. Slowness is not wrongness; a hard problem taking a long time is the system working.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)`
- **Parent Blueprint**: If `nodes/decoration_seed_1_1_3_2pow58_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

> [!WARNING]
> **Why this node is back on the queue.** Read this before you do anything else:
```
Approved: the 5-way disjoint topology split realizes scratch/blueprint.md 1-to-1, the glue sketch exhaustively dispatches and consumes every child, and all five subgoals are well-posed, mathematically sound, balanced, and backed by thorough positive evidence and adversarial checks.
```

## 8. Plan of Record
- `nodes/regime_card57_impossible/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem regime57_obs4_allMix_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobs4 : (S_obs c).card = 4)
    (hguess57 : (S_guess c).card = 57)
    (hmix3 : (S_mix c).card = 3)
    (hsize3 : c.size = 3)
    (hgmix : G_mix c = Finset.univ) : False
theorem regime57_obs5_twoMix_noGuess_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hguess57 : (S_guess c).card = 57)
    (hmix2 : (S_mix c).card = 2)
    (hgmix2 : (G_mix c).card = 2)
    (hgguess0 : G_guess c = ∅) : False
theorem regime57_obs5_twoMix_oneGuess_impossible {obs : u64 → u64} {rs : List ℕ}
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
    (hgmix2 : (G_mix c).card = 2)
    (hgguess1 : (G_guess c).card = 1) : False
theorem regime57_obs5_threeMix_gate0Out_impossible {obs : u64 → u64} {rs : List ℕ}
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
    (hgate0 : ∃ a : Fin 64, c.outputs a = Cslib.Circuits.Wire.gate ⟨0, by omega⟩) : False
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

Combined into the target by this sketch:

```lean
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

| Child | Status | Findings |
|---|---|---|
| `regime57_obs4_allMix_impossible` | processing | `nodes/regime57_obs4_allMix_impossible/findings.md` |
| `regime57_obs5_twoMix_noGuess_impossible` | formal_statement | `nodes/regime57_obs5_twoMix_noGuess_impossible/findings.md` |
| `regime57_obs5_twoMix_oneGuess_impossible` | formal_statement | `nodes/regime57_obs5_twoMix_oneGuess_impossible/findings.md` |
| `regime57_obs5_threeMix_gate0Out_impossible` | formal_statement | `nodes/regime57_obs5_threeMix_gate0Out_impossible/findings.md` |
| `regime57_obs5_threeMix_gate0Unused_impossible` | formal_statement | `nodes/regime57_obs5_threeMix_gate0Unused_impossible/findings.md` |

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

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=approved --node_id=regime_card57_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=replan --node_id=regime_card57_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

