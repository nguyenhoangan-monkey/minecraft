# Mathematical Context Briefing for Subgoal: `card57_allMix_out12_outJ_D58_xor_impossible`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `card57_allMix_out12_outJ_D58_xor_impossible`
- **Target Lean Declaration**:
```lean
theorem card57_allMix_out12_outJ_D58_xor_impossible {obs : u64 → u64} {rs : List ℕ}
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
      ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) :
    False
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem card57_allMix_impossible {obs : u64 → u64} {rs : List ℕ}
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
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False`
- **Parent Blueprint**: If `nodes/card57_allMix_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False :=
by
  classical
  
  
  
  have hboolBin_comm : ∀ (isXor x y : Bool), boolBin isXor x y = boolBin isXor y x := by
    intro isXor x y; cases isXor <;> cases x <;> cases y <;> rfl
  have hofNat_false : ∀ (r : Fin 32) (k : Fin 64), 5 ≤ k.val →
      (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
    intro r k hk
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right Nat.zero_lt_two hk)),
      Bool.and_false]
  have hallOnes_xor_true : ∀ (r : Fin 32) (k : Fin 64), 5 ≤ k.val →
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true := by
    intro r k hk
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hofNat_false r k hk,
      decide_eq_true k.isLt, Bool.xor_false]
  have hge5_of_notMem : ∀ {k : Fin 64},
      k ∉ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → 5 ≤ k.val := by
    intro k hk
    have hiff : k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    exact Nat.le_of_not_lt (mt hiff.mpr hk)
  
  
  
  let W : InvWitness obs rs c := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩
  have htr_out : ∀ (w : u64) (k : Fin 64), W.tr w (c.outputs k) = w.getLsbD k.val := by
    intro w k
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (W.eval_eq w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  have htr_obs : ∀ (w : u64) (i : Fin 64),
      W.tr w (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) =
        (obs w).getLsbD i.val := by
    intro w i
    rw [InvWitness.tr, Cslib.Circuits.Program.trace_input, InvWitness.env, inputWires_castAdd]
    rfl
  have htr_guess : ∀ (w : u64) (j : Fin (digitWidth rs)),
      W.tr w (Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) = W.digit w j := by
    intro w j
    rw [InvWitness.tr, Cslib.Circuits.Program.trace_input, InvWitness.env, inputWires_natAdd]
  
  have hinput_class : ∀ idx : Fin (64 + digitWidth rs),
      (∃ i : Fin 64, idx = Fin.castAdd (digitWidth rs) i) ∨
        (∃ j : Fin (digitWidth rs), idx = Fin.natAdd 64 j) := by
    intro idx
    by_cases hlt : idx.val < 64
    · exact Or.inl ⟨⟨idx.val, hlt⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨idx.val - 64, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
  
  
  
  have hwire_gate_lt : ∀ {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g)
      (r : Fin g) a (j : Fin g),
      (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r := by
    intro n g p
    induction p with
    | empty => intro r; exact r.elim0
    | @gate g q line ih =>
      intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (g + 1),
            l = line.mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < Fin.last g := by
          rintro _ rfl a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply (line.wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : line.wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_last j'
        exact key _ (Cslib.Circuits.Program.lines_gate_last q line)
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (g + 1),
            l = (q.lines r').mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < r'.castSucc := by
          rintro _ rfl a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : (q.lines r').wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
        exact key _ (Cslib.Circuits.Program.lines_gate_castSucc q line r')
  have hgf2_nonempty : ∀ (r : Fin c.size),
      (wireUsesObs c (Cslib.Circuits.Wire.gate r) ∨
        wireUsesGuess c (Cslib.Circuits.Wire.gate r)) →
      ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
        (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
        (∀ k : Fin c.size, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
        c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
          c.program.wireSupport v ∪ c.program.wireSupport v' ∧
        ∀ x : Fin (64 + digitWidth rs) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v') := by
    intro r hne
    have hs : c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
        Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
      show c.program.eval _ _ r = _; rw [← Cslib.Circuits.Program.lines_eval]; rfl
    have hv : ∀ x, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        gf2Interp (c.program.lines r).op
          (fun a => c.program.trace gf2Interp x ((c.program.lines r).wires a)) := by
      intro x; show c.program.eval gf2Interp x r = _; rw [← Cslib.Circuits.Program.lines_eval]; rfl
    have ho : ∀ a (k : Fin c.size),
        (c.program.lines r).wires a = Cslib.Circuits.Wire.gate k → k.val < r.val :=
      fun a k h => hwire_gate_lt c.program r a k h
    have hbi2 : ∀ (ws : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size)
        (t : Fin (64 + digitWidth rs)),
        t ∈ Finset.univ.biUnion (fun a : Fin 2 => c.program.wireSupport (ws a)) ↔
          t ∈ c.program.wireSupport (ws 0) ∪ c.program.wireSupport (ws 1) := by
      intro ws t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun ⟨a, ha⟩ => match a, ha with | ⟨0, _⟩, ha => Or.inl ha | ⟨1, _⟩, ha => Or.inr ha,
        fun h => h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)⟩
    generalize c.program.lines r = L at hs hv ho
    obtain ⟨op, ws⟩ := L
    cases op with
    | const b =>
      exfalso
      have hemp : c.program.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ := by
        rw [hs]; ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨a, _⟩; exact Fin.elim0 a
      rcases hne with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ <;> (rw [hemp] at ht; exact Finset.notMem_empty t ht)
    | xor =>
      exact ⟨true, ws 0, ws 1, ho 0, ho 1, by rw [hs]; ext t; exact hbi2 ws t,
        fun x => (hv x).trans rfl⟩
    | and =>
      exact ⟨false, ws 0, ws 1, ho 0, ho 1, by rw [hs]; ext t; exact hbi2 ws t,
        fun x => (hv x).trans rfl⟩
  
  
  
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
  have hGmix : ∀ r : Fin c.size, r ∈ G_mix c := by
    have huniv : G_mix c = Finset.univ :=
      Finset.eq_univ_of_card (G_mix c) (by rw [Fintype.card_fin]; omega)
    intro r; rw [huniv]; exact Finset.mem_univ r
  
  have hmix_gate : ∀ k ∈ S_mix c, ∃ r : Fin c.size, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    have hmem : wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k) :=
      (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok] at hmem
      obtain ⟨i, hi, hilt⟩ := hmem.1
      obtain ⟨j, hj, hjge⟩ := hmem.2
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi hj
      subst hi; subst hj; omega
    | gate r => exact ⟨r, rfl⟩
  have hmixLe : (S_mix c).card ≤ c.size := by
    have hsub : (S_mix c).image c.outputs ⊆
        (Finset.univ : Finset (Fin c.size)).image
          (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨r, hr⟩ := hmix_gate k hk
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h),
      Finset.card_univ, Fintype.card_fin] at hcard
  have hc0 : 0 < c.size := by omega
  have hGg0 : G_guess c = ∅ := Finset.card_eq_zero.mp hGg
  have hSin : ∀ k ∈ S_guess c,
      ∃ j : Fin (digitWidth rs), c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok] at hmem
      obtain ⟨t, ht, htge⟩ := hmem.2
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
      rw [ht] at htge
      refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
      congr 1; exact Fin.ext (by simp [Fin.natAdd]; omega)
    | gate r =>
      rw [hok] at hmem
      have hr : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩
      rw [hGg0] at hr; exact (Finset.notMem_empty r hr).elim
  have hJcard : (guessInIndices c).card = 57 := by
    rw [← h57]
    symm
    refine Finset.card_bij (fun k hk => (hSin k hk).choose) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (hSin k hk).choose_spec⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      exact hinj (by rw [(hSin k₁ hk₁).choose_spec, (hSin k₂ hk₂).choose_spec, heq])
    · intro j hj
      obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hj
      have hkS : k ∈ S_guess c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, ?_⟩
        · rw [hk]; rintro ⟨t, ht, htlt⟩
          rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
          subst ht; simp only [Fin.val_natAdd] at htlt; omega
        · rw [hk]
          exact ⟨Fin.natAdd 64 j,
            by rw [Cslib.Circuits.Program.wireSupport_input]; exact Finset.mem_singleton_self _,
            by simp [Fin.val_natAdd]⟩
      refine ⟨k, hkS, ?_⟩
      have hval := congrArg Fin.val
        (Cslib.Circuits.Wire.input.inj (hk.symm.trans (hSin k hkS).choose_spec))
      simp only [Fin.val_natAdd] at hval
      exact Fin.ext (by omega)
  
  
  
  have hmix_ge5 : ∀ k ∈ S_mix c, 5 ≤ k.val := by
    intro k hk
    apply hge5_of_notMem
    rw [← hobsEq]
    intro hmem
    exact (Finset.mem_filter.mp hmem).2.2 (Finset.mem_filter.mp hk).2.2
  obtain ⟨a, b, ra, rb, ha5, hb5, hab, hrab, ha_out, hb_out⟩ :
      ∃ (a b : Fin 64) (ra rb : Fin c.size), 5 ≤ a.val ∧ 5 ≤ b.val ∧ a ≠ b ∧
        ra.val < rb.val ∧ c.outputs a = Cslib.Circuits.Wire.gate ra ∧
        c.outputs b = Cslib.Circuits.Wire.gate rb := by
    obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hmix2
    have hx : x ∈ S_mix c := by rw [hS]; simp
    have hy : y ∈ S_mix c := by rw [hS]; simp
    obtain ⟨rx, hrx⟩ := hmix_gate x hx
    obtain ⟨ry, hry⟩ := hmix_gate y hy
    have hne : rx.val ≠ ry.val := by
      intro h
      have : rx = ry := Fin.ext h
      subst this
      exact hxy (hinj (hrx.trans hry.symm))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, y, rx, ry, hmix_ge5 x hx, hmix_ge5 y hy, hxy, hlt, hrx, hry⟩
    · exact ⟨y, x, ry, rx, hmix_ge5 y hy, hmix_ge5 x hx, Ne.symm hxy, hgt, hry, hrx⟩
  
  have hJ_spec : ∀ j ∈ guessInIndices c,
      ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨_, m, hm_out⟩ := Finset.mem_filter.mp hj
    have hm_guess : wireUsesGuess c (c.outputs m) := by
      rw [hm_out]
      exact ⟨Fin.natAdd 64 j,
        by rw [Cslib.Circuits.Program.wireSupport_input]; exact Finset.mem_singleton_self _,
        by simp [Fin.val_natAdd]⟩
    have hm5 : 5 ≤ m.val := by
      apply hge5_of_notMem
      rw [← hobsEq]
      intro hmem; exact (Finset.mem_filter.mp hmem).2.2 hm_guess
    have hma : m ≠ a := by
      intro h; subst h; rw [ha_out] at hm_out; cases hm_out
    have hmb : m ≠ b := by
      intro h; subst h; rw [hb_out] at hm_out; cases hm_out
    refine ⟨m, hm5, hma, hmb, fun w => ?_⟩
    rw [← htr_guess w j, ← hm_out, htr_out w m]
  
  
  
  obtain ⟨isXor₀, i₀, α₀, hg0⟩ : ∃ (isXor₀ : Bool) (i₀ : Fin 64) (α₀ : Fin (digitWidth rs)),
      ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, hc0⟩) =
        boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀) := by
    have hmix0 := (Finset.mem_filter.mp (hGmix ⟨0, hc0⟩)).2
    obtain ⟨isXor, v, v', hv_lt, hv'_lt, hsupp, heval⟩ := hgf2_nonempty ⟨0, hc0⟩ (Or.inl hmix0.1)
    have hinput : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k.val < 0) →
        ∃ idx, u = Cslib.Circuits.Wire.input idx := by
      intro u hu
      cases u with
      | input idx => exact ⟨idx, rfl⟩
      | gate k => exact absurd (hu k rfl) (Nat.not_lt_zero _)
    obtain ⟨idx, rfl⟩ := hinput v hv_lt
    obtain ⟨idx', rfl⟩ := hinput v' hv'_lt
    have hev : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, hc0⟩) =
        boolBin isXor (W.tr w (Cslib.Circuits.Wire.input idx))
          (W.tr w (Cslib.Circuits.Wire.input idx')) := fun w => heval (W.env w)
    obtain ⟨tO, htO, htOlt⟩ := hmix0.1
    obtain ⟨tG, htG, htGge⟩ := hmix0.2
    rw [hsupp, Finset.mem_union, Cslib.Circuits.Program.wireSupport_input,
      Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton, Finset.mem_singleton]
      at htO htG
    rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases hinput_class idx' with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · exfalso
      rcases htG with rfl | rfl <;> simp at htGge <;> omega
    · exact ⟨isXor, i, j', fun w => by rw [hev w, htr_obs w i, htr_guess w j']⟩
    · exact ⟨isXor, i', j, fun w => by
        rw [hev w, htr_obs w i', htr_guess w j, hboolBin_comm]⟩
    · exfalso
      rcases htO with rfl | rfl <;> simp at htOlt
  have hforceJ := hforce1 _ hJcard
  rcases (show ra.val = 0 ∨ (ra.val = 1 ∧ rb.val = 2 ∧ c.size = 3) by omega) with
    hra0 | ⟨hra1, hrb2, hc3⟩
  · 
    
    
    have hra : ra = ⟨0, hc0⟩ := Fin.ext hra0
    have hval_a : ∀ w : u64,
        w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀) := by
      intro w; rw [← htr_out w a, ha_out, hra]; exact hg0 w
    
    have hX : isXor₀ = true := by
      cases hX : isXor₀
      · exfalso
        obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
        have h := hval_a (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [hX, hallOnes_xor_true r a ha5, hr] at h
        simp [boolBin] at h
      · rfl
    have hα_val : ∀ w : u64,
        W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) := by
      intro w
      rw [hval_a w, hX]
      simp only [boolBin, ↓reduceIte]
      cases (obs w).getLsbD i₀.val <;> cases W.digit w α₀ <;> rfl
    
    have hαJ : α₀ ∉ guessInIndices c := by
      intro hmem
      obtain ⟨m, hm5, -, -, hmd⟩ := hJ_spec α₀ hmem
      obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i₀ i₀
      have h := hα_val (BitVec.ofNat 64 r.val)
      rw [hmd, hofNat_false r m hm5, hofNat_false r a ha5, hr] at h
      simp at h
    rcases hforceJ with hD | hzero
    · exact card57_allMix_gate0Out_D58_impossible W hobs hsize hGmix hD hJcard
        (fun j hj => by
          obtain ⟨m, hm5, -, hmb, hmd⟩ := hJ_spec j hj
          exact ⟨m, hm5, hmb, hmd⟩)
        ha5 hb5 hab hc0 (by rw [ha_out, hra]) (by omega) hb_out hαJ hα_val
    · 
      obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
      have hJtrue : ∀ j ∈ guessInIndices c,
          digitBits rs (W.guess (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)) j = true := by
        intro j hj
        obtain ⟨m, hm5, -, -, hmd⟩ := hJ_spec j hj
        exact (hmd _).trans (hallOnes_xor_true r m hm5)
      have h1 := hzero _ hJtrue α₀ hαJ
      have h2 := hα_val (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
      change digitBits rs (W.guess (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)) α₀ = _ at h2
      rw [h1, hallOnes_xor_true r a ha5, hr] at h2
      simp at h2
  · 
    
    
    have hra : ra = ⟨1, by omega⟩ := Fin.ext hra1
    have hrb : rb = ⟨2, by omega⟩ := Fin.ext hrb2
    by_cases hαJ : α₀ ∈ guessInIndices c
    · obtain ⟨m₀, hm₀5, hm₀a, hm₀b, hm₀d⟩ := hJ_spec α₀ hαJ
      exact card57_allMix_out12_inJ_impossible W hobs hc3 hGmix hJcard hJ_spec ha5 hb5 hab
        hm₀5 hm₀a hm₀b (by rw [ha_out, hra]) (by rw [hb_out, hrb])
        (fun w => by rw [hg0 w, hm₀d w]) hforceJ
    · rcases hforceJ with hD | hzero
      · cases hX : isXor₀
        · exact card57_allMix_out12_outJ_D58_and_impossible W hobs hc3 hGmix hD hJcard hJ_spec
            ha5 hb5 hab (by rw [ha_out, hra]) (by rw [hb_out, hrb]) hαJ
            (fun w => by rw [hg0 w, hX]; rfl)
        · exact card57_allMix_out12_outJ_D58_xor_impossible W hobs hc3 hGmix hD hJcard hJ_spec
            ha5 hb5 hab (by rw [ha_out, hra]) (by rw [hb_out, hrb]) hαJ
            (fun w => by rw [hg0 w, hX]; rfl)
      · 
        
        
        let H : u64 → Prop := fun w => ∀ j ∈ guessInIndices c, W.digit w j = true
        have hH_B1 : ∀ r : Fin 32, H (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) := by
          intro r j hj
          obtain ⟨m, hm5, -, -, hmd⟩ := hJ_spec j hj
          exact (hmd _).trans (hallOnes_xor_true r m hm5)
        have hH_star : H (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val) := by
          intro j hj
          obtain ⟨m, -, hma, -, hmd⟩ := hJ_spec j hj
          have hne : a.val ≠ m.val := fun h => hma (Fin.ext h.symm)
          rw [hmd, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_twoPow]
          simp [m.isLt, hne]
        have hstar_a : (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD a.val = false := by
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_twoPow]
          simp [a.isLt]
        have hH_out : ∀ w, H w → ∀ e ∉ guessInIndices c, W.digit w e = false :=
          fun w hw e he => hzero (W.guess w) hw e he
        have hcls : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
            (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 1) →
            ∃ i : Fin 64, (∀ w, H w → W.tr w v = false) ∨ (∀ w, H w → W.tr w v = true) ∨
              ∀ w, H w → W.tr w v = (obs w).getLsbD i.val := by
          intro v hv
          cases v with
          | input idx =>
            rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨i, Or.inr (Or.inr fun w _ => htr_obs w i)⟩
            · by_cases hj : j ∈ guessInIndices c
              · exact ⟨i₀, Or.inr (Or.inl fun w hw => (htr_guess w j).trans (hw j hj))⟩
              · exact ⟨i₀, Or.inl fun w hw => (htr_guess w j).trans (hH_out w hw j hj)⟩
          | gate k =>
            have hk : k = ⟨0, hc0⟩ := Fin.ext (by show k.val = 0; have := hv k rfl; omega)
            subst hk
            refine ⟨i₀, ?_⟩
            cases hX : isXor₀
            · left; intro w hw; rw [hg0 w, hX, hH_out w hw α₀ hαJ]; simp [boolBin]
            · right; right
              intro w hw; rw [hg0 w, hX, hH_out w hw α₀ hαJ]; simp [boolBin]
        have hg1 := (Finset.mem_filter.mp (hGmix ⟨1, by omega⟩)).2
        obtain ⟨isXor₁, u, u', hu_lt, hu'_lt, -, heval⟩ :=
          hgf2_nonempty ⟨1, by omega⟩ (Or.inl hg1.1)
        have hwa : ∀ w : u64, w.getLsbD a.val = boolBin isXor₁ (W.tr w u) (W.tr w u') := by
          intro w; rw [← htr_out w a, ha_out, hra]; exact heval (W.env w)
        
        
        obtain ⟨i, hf | hf | hf⟩ := hcls u hu_lt <;>
          obtain ⟨j, hg | hg | hg⟩ := hcls u' hu'_lt <;>
          cases isXor₁ <;>
          first
          | (obtain ⟨r, hr1, hr2⟩ := hobs.pair_00_B1 i j
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1, hr2] at h
             simp [boolBin] at h; done)
          | (obtain ⟨r, hr1, -⟩ := hobs.pair_00_B1 i i
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1] at h
             simp [boolBin] at h; done)
          | (obtain ⟨r, hr1, -⟩ := hobs.pair_00_B1 j j
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1] at h
             simp [boolBin] at h; done)
          | (have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (0 : Fin 32).val)
             rw [hf _ (hH_B1 0), hg _ (hH_B1 0), hallOnes_xor_true 0 a ha5] at h
             simp [boolBin] at h; done)
          | (have h := hwa (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val)
             rw [hf _ hH_star, hg _ hH_star, hstar_a] at h
             simp [boolBin] at h; done)
          | (obtain ⟨r, hr1, -⟩ := hobs.pair_11_B1 i i
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1] at h
             simp [boolBin] at h; done)
          | (obtain ⟨r, hr1, -⟩ := hobs.pair_11_B1 j j
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1] at h
             simp [boolBin] at h; done)
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/card57_allMix_out12_outJ_D58_xor_impossible/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/card57_allMix_out12_outJ_D58_xor_impossible/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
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
Blueprint splits the target into circuit extraction (xorD58_circuit_extract: gates 1,2 are boolBin of Class4/Class5 wires), a pure gate-1 solve (xorD58_gate1_solve: 22 of 32 configs refuted, survivors force U = w_a xor zeta xor (eps and o_i0), no mixedness needed), a WireForm AND-factor barrier on B1 and 2^b, a generic mask-based lin_indep barrier highBit_ne_gf2Linear, and a pure linear-representation lemma for XOR of two WireForms, glued by Boolean case analysis; all leaves verified symbolically and on real obs in scratch/verify_xor.py.
```

## 7. Established Findings
- **Your own**: `nodes/card57_allMix_out12_outJ_D58_xor_impossible/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/card57_allMix_out12_outJ_D58_xor_impossible/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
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
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=submit --node_id=card57_allMix_out12_outJ_D58_xor_impossible --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/card57_allMix_out12_outJ_D58_xor_impossible/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=replan --node_id=card57_allMix_out12_outJ_D58_xor_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

