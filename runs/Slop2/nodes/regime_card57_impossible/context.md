# Mathematical Context Briefing for Subgoal: `regime_card57_impossible`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `regime_card57_impossible`
- **Target Lean Declaration**:
```lean
theorem regime_card57_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) : False
```

> [!IMPORTANT]
> **Why you were called: a prover just submitted this decomposition.** Nothing has been built on it — the children are held and none of them has run. Retiring it costs one planning pass and nothing else, so be demanding.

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
  obtain ⟨rs, hrs, c, hsize, heval⟩ := concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 1) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps11 (decorationObs 1 1) := decorationSeed_1_1_empirical_props
  obtain ⟨hinj, hnonconst, hcap, hobsSub, hcase⟩ :=
    obs_only_regime_bounds hobs hprod_le hsize hinv
  rcases hcase with h58 | h57 | h56
  · exact regime_card58_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h58
  · exact regime_card57_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h57
  · exact regime_card56_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h56
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

## 8. Plan of Record
- `nodes/regime_card57_impossible/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem digitBits_allOnes_forcing_k (rs : List ℕ) (M k : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + k)) (hcard : J.card = M) :
    digitWidth rs ≤ M + k ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        (Finset.univ.filter (fun e : Fin (digitWidth rs) =>
          e ∉ J ∧ digitBits rs g e = true)).card < k
theorem card57_obs4_mix3_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobs4 : (S_obs c).card = 4) (h57 : (S_guess c).card = 57) (hmix3 : (S_mix c).card = 3)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
theorem card57_allMix_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGc : (G_const c).card = 0) (hGo : (G_obs c).card = 0) (hGg : (G_guess c).card = 0)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
theorem card57_oneObs_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGo1 : (G_obs c).card = 1)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
theorem card57_oneConst_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGc1 : (G_const c).card = 1)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
theorem card57_oneGuess_nonOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGg1 : (G_guess c).card = 1)
    (hnoOut : ∀ r ∈ G_guess c, ∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate r)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
theorem card57_oneGuess_output_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGg1 : (G_guess c).card = 1)
    (hout : ∃ r ∈ G_guess c, ∃ k : Fin 64, c.outputs k = Cslib.Circuits.Wire.gate r)
    (hforce2 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 56 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ →
          ¬ (digitBits rs g e₁ = true ∧ digitBits rs g e₂ = true)) : False
```

Combined into the target by this sketch:

```lean
by
  have hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false := by
    intro J hJ
    rcases digitBits_allOnes_forcing_k rs 57 1 J hprod_le hJ with hD | hF
    · exact Or.inl hD
    · right
      intro g hg e he
      cases hbit : digitBits rs g e
      · rfl
      · exfalso
        have hmem : e ∈ Finset.univ.filter
            (fun x : Fin (digitWidth rs) => x ∉ J ∧ digitBits rs g x = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, hbit⟩
        have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
        have hlt := hF g hg
        omega
  have hforce2 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 56 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ →
          ¬ (digitBits rs g e₁ = true ∧ digitBits rs g e₂ = true) := by
    intro J hJ
    rcases digitBits_allOnes_forcing_k rs 56 2 J hprod_le hJ with hD | hF
    · exact Or.inl hD
    · right
      intro g hg e₁ e₂ he₁ he₂ hne ⟨h1, h2⟩
      have hsub : ({e₁, e₂} : Finset (Fin (digitWidth rs))) ⊆
          Finset.univ.filter (fun x : Fin (digitWidth rs) => x ∉ J ∧ digitBits rs g x = true) := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁, h1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂, h2⟩
      have hcard2 : ({e₁, e₂} : Finset (Fin (digitWidth rs))).card = 2 := Finset.card_pair hne
      have hle := Finset.card_le_card hsub
      have hlt := hF g hg
      omega
  have houtCard : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 := by
    have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 64)))
      (fun k => wireUsesObs c (c.outputs k))
    have e2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 64)).filter (fun k => wireUsesObs c (c.outputs k)))
      (fun k => wireUsesGuess c (c.outputs k))
    have e3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 64)).filter (fun k => ¬wireUsesObs c (c.outputs k)))
      (fun k => wireUsesGuess c (c.outputs k))
    simp only [Finset.filter_filter] at e2 e3
    have hempty : (Finset.univ : Finset (Fin 64)).filter
        (fun k => ¬wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ ⟨hno, hng⟩
      obtain ⟨i, hi⟩ := hnonconst k
      by_cases hlt : i.val < 64
      · exact hno ⟨i, hi, hlt⟩
      · exact hng ⟨i, hi, by omega⟩
    rw [hempty, Finset.card_empty] at e3
    rw [Finset.card_univ, Fintype.card_fin] at e1
    unfold S_obs S_guess S_mix
    omega
  have hgateCard :
      (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
    have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c.size)))
      (fun r => wireUsesObs c (Cslib.Circuits.Wire.gate r))
    have e2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin c.size)).filter
        (fun r => wireUsesObs c (Cslib.Circuits.Wire.gate r)))
      (fun r => wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    have e3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin c.size)).filter
        (fun r => ¬wireUsesObs c (Cslib.Circuits.Wire.gate r)))
      (fun r => wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    simp only [Finset.filter_filter] at e2 e3
    rw [Finset.card_univ, Fintype.card_fin] at e1
    unfold G_const G_obs G_guess G_mix
    omega
  have hmixLe : (S_mix c).card ≤ (G_mix c).card := by
    have hsub : (S_mix c).image c.outputs ⊆
        (G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      have hmem : wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k) :=
        (Finset.mem_filter.mp hk).2
      cases hok : c.outputs k with
      | input idx =>
        rw [hok] at hmem
        obtain ⟨i, hi, hilt⟩ := hmem.1
        obtain ⟨j, hj, hjge⟩ := hmem.2
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi hj
        subst hi
        subst hj
        omega
      | gate r =>
        rw [hok] at hmem
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)] at hcard
  have hcard5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by decide
  have hobsLe5 : (S_obs c).card ≤ 5 := hcard5 ▸ Finset.card_le_card hobsSub
  by_cases hobs4 : (S_obs c).card = 4
  · exact card57_obs4_mix3_impossible hobs hsize hinv hinj hnonconst hobsSub hobs4 h57
      (by omega) hforce1
  · have hobs5 : (S_obs c).card = 5 := by omega
    have hmix2 : (S_mix c).card = 2 := by omega
    have hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) :=
      Finset.eq_of_subset_of_card_le hobsSub (by omega)
    by_cases hGo : (G_obs c).card = 1
    · exact card57_oneObs_impossible hobs hsize hinv hinj hobsEq h57 hmix2 hGo hforce1
    · by_cases hGc : (G_const c).card = 1
      · exact card57_oneConst_impossible hobs hsize hinv hinj hobsEq h57 hmix2 hGc hforce1
      · by_cases hGg : (G_guess c).card = 1
        · by_cases hout : ∃ r ∈ G_guess c, ∃ k : Fin 64, c.outputs k = Cslib.Circuits.Wire.gate r
          · exact card57_oneGuess_output_impossible hobs hsize hinv hinj hobsEq h57 hmix2 hGg
              hout hforce2
          · exact card57_oneGuess_nonOutput_impossible hobs hsize hinv hinj hobsEq h57 hmix2 hGg
              (fun r hr k h => hout ⟨r, hr, k, h⟩) hforce1
        · exact card57_allMix_impossible hobs hsize hinv hinj hnonconst hobsEq h57 hmix2
            (by omega) (by omega) (by omega) hforce1
```

| Child | Status | Findings |
|---|---|---|
| `digitBits_allOnes_forcing_k` | formal_statement | `nodes/digitBits_allOnes_forcing_k/findings.md` |
| `card57_obs4_mix3_impossible` | formal_statement | `nodes/card57_obs4_mix3_impossible/findings.md` |
| `card57_allMix_impossible` | formal_statement | `nodes/card57_allMix_impossible/findings.md` |
| `card57_oneObs_impossible` | formal_statement | `nodes/card57_oneObs_impossible/findings.md` |
| `card57_oneConst_impossible` | formal_statement | `nodes/card57_oneConst_impossible/findings.md` |
| `card57_oneGuess_nonOutput_impossible` | formal_statement | `nodes/card57_oneGuess_nonOutput_impossible/findings.md` |
| `card57_oneGuess_output_impossible` | formal_statement | `nodes/card57_oneGuess_output_impossible/findings.md` |

## 10. Reusable Proved Lemmas

*Nothing proved elsewhere is in scope for this node yet.*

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

