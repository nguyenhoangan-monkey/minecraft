# Mathematical Context Briefing for Subgoal: `oneObs_r1_xor_linear_impossible`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `oneObs_r1_xor_linear_impossible`
- **Target Lean Declaration**:
```lean
theorem oneObs_r1_xor_linear_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, g w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
      (∀ w : u64, g w = (w.getLsbD a.val ^^ Y₀ w)))
    (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)) : False
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem card57_oneObs_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGo1 : (G_obs c).card = 1)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False`
- **Parent Blueprint**: If `nodes/card57_oneObs_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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

theorem regime_card57_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) : False :=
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
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False :=
by
  classical
  
  let W : InvWitness obs rs c :=
    { guess := fun w => Classical.choose (hinv w)
      eval_eq := fun w => Classical.choose_spec (hinv w) }
  
  obtain ⟨hJcard, a, b, isXor_o, p, q, isXor₀, α₀, Y₀, isXor₁, f, g, ha, hb, hab, hJ, hY₀,
      hval₀, hval₁, hf, hg⟩ :=
    card57_oneObs_circuit_extract W hsize hinj hobsEq h57 hmix2 hGo1
  
  obtain ⟨hα₀, hD, hα₀val⟩ :=
    oneObs_r0_extra_wire_and_forcing hobs W.guess (guessInIndices c) hJcard ha
      (fun j hj => by
        obtain ⟨m, hm5, hma, -, hm⟩ := hJ j hj
        exact ⟨m, hm5, hma, hm⟩)
      isXor_o p q isXor₀ α₀ Y₀ hY₀ hval₀ hforce1
  
  have huniq : ∀ j : Fin (digitWidth rs), j ∉ guessInIndices c → j = α₀ := by
    intro j hj
    by_contra hne
    have h1 : (insert α₀ (guessInIndices c)).card = 58 := by
      rw [Finset.card_insert_of_notMem hα₀, hJcard]
    have hj' : j ∉ insert α₀ (guessInIndices c) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hne h
      · exact hj h
    have h2 := Finset.card_insert_of_notMem hj'
    have h3 := Finset.card_le_univ (insert j (insert α₀ (guessInIndices c)))
    rw [Fintype.card_fin] at h3
    omega
  
  have hreduce : ∀ h : u64 → Bool,
      ((∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, h w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, h w = W.digit w j)) →
      ((∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, h w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
        (∀ w : u64, h w = (w.getLsbD a.val ^^ Y₀ w))) := by
    intro h hh
    rcases hh with h1 | h2 | h3 | ⟨j, hj, hjv⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · refine Or.inr (Or.inr (Or.inr fun w => ?_))
      rw [hjv w, huniq j hj]
      exact hα₀val w
  have hf' := hreduce f hf
  have hg' := hreduce g hg
  
  cases isXor₁ with
  | false => exact oneObs_r1_and_impossible hobs ha hb hab isXor_o p q Y₀ hY₀ f g hf' hval₁
  | true =>
    cases isXor_o with
    | true => exact oneObs_r1_xor_linear_impossible hobs ha hb hab p q Y₀ hY₀ f g hf' hg' hval₁
    | false => exact oneObs_r1_xor_obsAnd_impossible hobs ha hb hab p q Y₀ hY₀ f g hf' hg' hval₁
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/oneObs_r1_xor_linear_impossible/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/oneObs_r1_xor_linear_impossible/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
> [!CAUTION]
> **STRICT LOCAL SCRATCH RULE**: NEVER write files to global `/tmp/` or `/var/tmp/`. All intermediate and trial scripts MUST stay in your assigned `scratch/` folder.

- You may inspect peer directories for status awareness (read-only):
  - Peer blueprint: `nodes/<peer_id>/scratch/blueprint.md`
  - Peer findings: `nodes/<peer_id>/findings.md`
  - Peer failure report: `nodes/<peer_id>/failure_report.md` (only exists where the verifier rejected a submission)
  - Peer compiler logs: `nodes/<peer_id>/logs/`

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

> [!WARNING]
> **Why this node is back on the queue.** Read this before you do anything else:
```
All-ELEM plan in scratch/blueprint.md: put each wire in the normal form gf2InnerProduct M (obs w) ^^ (e && w_m) with wt M <= 2, 5 <= m, m != b (m := a when e = false). XOR the two forms (wt <= 4), apply hobs.lin_indep M false (!(e1 ^^ e2)) on seed64 (high bits = [32 <= r]) to get M = 0, then evaluate at w = 2^b to get true = false; small local helpers s1-s4 handle weights and seed64 bits.
```

## 7. Established Findings
- **Your own**: `nodes/oneObs_r1_xor_linear_impossible/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/oneObs_r1_xor_linear_impossible/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem card57_oneObs_circuit_extract {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGo1 : (G_obs c).card = 1) :
    (guessInIndices c).card = 57 ∧
    ∃ (a b : Fin 64) (isXor_o : Bool) (p q : Fin 64) (isXor₀ : Bool)
      (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool) (isXor₁ : Bool) (f g : u64 → Bool),
      5 ≤ a.val ∧ 5 ≤ b.val ∧ a ≠ b ∧
      (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val) ∧
      ((∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
        (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧
      (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.digit w α₀) (Y₀ w)) ∧
      (∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (f w) (g w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, f w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, f w = W.digit w j)) ∧
      ((∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, g w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, g w = W.digit w j))
theorem oneObs_r0_extra_wire_and_forcing {obs : u64 → u64} {rs : List ℕ}
    (hobs : DecObsProps11 obs) (g_wit : u64 → Fin rs.prod)
    (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 57) {a : Fin 64} (ha : 5 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧
      ∀ w : u64, digitBits rs (g_wit w) j = w.getLsbD m.val)
    (isXor_o : Bool) (p q : Fin 64) (isXor₀ : Bool) (α₀ : Fin (digitWidth rs))
    (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (hval₀ : ∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (digitBits rs (g_wit w) α₀) (Y₀ w))
    (hforce1 : ∀ J' : Finset (Fin (digitWidth rs)), J'.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J', digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J' → digitBits rs g e = false) :
    α₀ ∉ J ∧ digitWidth rs ≤ 58 ∧
      ∀ w : u64, digitBits rs (g_wit w) α₀ = (w.getLsbD a.val ^^ Y₀ w)
theorem oneObs_r1_and_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (isXor_o : Bool) (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hval : ∀ w : u64, w.getLsbD b.val = (f w && g w)) : False
theorem oneObs_r1_xor_obsAnd_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, g w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
      (∀ w : u64, g w = (w.getLsbD a.val ^^ Y₀ w)))
    (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)) : False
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
theorem digitBits_allOnes_forcing_k (rs : List ℕ) (M k : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + k)) (hcard : J.card = M) :
    digitWidth rs ≤ M + k ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        (Finset.univ.filter (fun e : Fin (digitWidth rs) =>
          e ∉ J ∧ digitBits rs g e = true)).card < k
theorem card57_allMix_gate0Out_D58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {r_b : Fin c.size} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) (hr0 : 0 < c.size)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨0, hr0⟩)
    (hrb : 1 ≤ r_b.val) (hb_out : c.outputs b = Cslib.Circuits.Wire.gate r_b)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hα₀_val : ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)) :
    False
theorem card57_allMix_out12_inJ_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ m₀ : Fin 64} {isXor₀ : Bool}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (hm₀ : 5 ≤ m₀.val) (hm₀a : m₀ ≠ a) (hm₀b : m₀ ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD m₀.val))
    (hforceJ : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False
theorem card57_allMix_out12_outJ_D58_and_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      ((obs w).getLsbD i₀.val && W.digit w α₀)) :
    False
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h56 : (S_guess c).card = 56) : False
theorem card56_final_count {obs : u64 → u64} (hobs : DecObsProps11 obs) {rs : List ℕ}
    (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (G : u64 → Fin rs.prod) (Sg : Finset (Fin 64)) (hSgcard : Sg.card = 56)
    (hSg5 : ∀ k ∈ Sg, 5 ≤ k.val)
    (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 56)
    (hJ : ∀ j ∈ J, ∃ k ∈ Sg, ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val)
    (hcov : ∀ k ∈ Sg, ∃ j : Fin (digitWidth rs), ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val)
    (a b e : Fin 64) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (he : 5 ≤ e.val)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (haS : a ∉ Sg) (hbS : b ∉ Sg) (heS : e ∉ Sg)
    (α0 α1 α2 : Fin (digitWidth rs)) (hα0 : α0 ∉ J) (hα1 : α1 ∉ insert α0 J)
    (hα2 : α2 ∉ insert α1 (insert α0 J)) (i0 : Fin 64)
    (h0 : ∀ w : u64, digitBits rs (G w) α0 = (w.getLsbD a.val ^^ (obs w).getLsbD i0.val))
    (h1 : (∃ i1 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α1 = (w.getLsbD b.val ^^ (obs w).getLsbD i1.val)) ∨
      (∀ w : u64, digitBits rs (G w) α1 = (w.getLsbD b.val ^^ w.getLsbD a.val)))
    (h2 : (∃ i2 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α2 = (w.getLsbD e.val ^^ (obs w).getLsbD i2.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD a.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD b.val))) :
    False
theorem card56_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) :
    c.size = 3 ∧ G_mix c = Finset.univ ∧ S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
    (∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    ∃ J : Finset (Fin D), J.card = 56 ∧
      (∀ j ∈ J, ∃ k ∈ S_guess c, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
      (∀ k ∈ S_guess c, ∃ j ∈ J, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))
theorem gate_step_extra_wire {obs : u64 → u64} (hobs : DecObsProps11 obs) {D : ℕ}
    (U : u64 → Fin D → Bool) (K : Finset (Fin D)) (Gs : Finset (Fin 64)) (t : Fin 64)
    (ht : 5 ≤ t.val) (hGs : ∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ t)
    (hK : ∀ j ∈ K, ∃ s : u64 → Bool,
      (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
      s (BitVec.twoPow 64 t.val) = false ∧
      (∃ ε : Bool, ∀ r : Fin 32,
        s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
      ((∀ w : u64, U w j = s w) ∨
        ∃ i : Fin 64, ∀ w : u64, U w j = (s w ^^ (obs w).getLsbD i.val)))
    (isXor : Bool) (f f' : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f w = U w j))
    (hf' : (∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f' w = U w j))
    (hobsUse : ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val)) ∨
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val)))
    (hval : ∀ w : u64, w.getLsbD t.val = boolBin isXor (f w) (f' w)) :
    ∃ α : Fin D, α ∉ K ∧
      ((∃ i : Fin 64, ∀ w : u64, U w α = (w.getLsbD t.val ^^ (obs w).getLsbD i.val)) ∨
       (∃ g ∈ Gs, ∀ w : u64, U w α = (w.getLsbD t.val ^^ w.getLsbD g.val)))
theorem mixed_gate_semantics {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (G : u64 → Fin rs.prod)
    (hG : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (G w))) = w)
    (out : Fin c.size → Fin 64)
    (hout : ∀ r : Fin c.size, c.outputs (out r) = Cslib.Circuits.Wire.gate r)
    (r : Fin c.size) (hr : r ∈ G_mix c) :
    ∃ (isXor : Bool) (f f' : u64 → Bool),
      (∀ w : u64, w.getLsbD (out r).val = boolBin isXor (f w) (f' w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f w = digitBits rs (G w) j)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f' w = digitBits rs (G w) j)) ∧
      (((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val)) ∨
       ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val)))
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=submit`** — Hand over `proof_scaffold.lean`. Leave `-- [START_SUBGOALS]` empty to prove the target outright; put subgoals there, each ending `:= sorry`, to split it instead. You do not say which of the two you did — the file does.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=submit --node_id=oneObs_r1_xor_linear_impossible --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/oneObs_r1_xor_linear_impossible/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=replan --node_id=oneObs_r1_xor_linear_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

