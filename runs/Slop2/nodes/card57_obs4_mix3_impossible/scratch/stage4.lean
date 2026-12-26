  /- ### Rigid topology: three gates, all mixed, every gate a mixed output. -/
  have wuo_input : ∀ idx : Fin (64 + digitWidth rs),
      wireUsesObs c (.input idx) ↔ idx.val < 64 := by
    intro idx
    simp [wireUsesObs, Cslib.Circuits.Program.wireSupport_input]
  have wug_input : ∀ idx : Fin (64 + digitWidth rs),
      wireUsesGuess c (.input idx) ↔ 64 ≤ idx.val := by
    intro idx
    simp [wireUsesGuess, Cslib.Circuits.Program.wireSupport_input]
  -- A mixed output reads both kinds of input, so it cannot be an input wire.
  have mix_gate : ∀ k ∈ S_mix c, ∃ r : Fin c.size, c.outputs k = .gate r := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, wuo_input, wug_input] at hmem
      omega
    | gate r => exact ⟨r, rfl⟩
  have hmixLe : (S_mix c).card ≤ (G_mix c).card := by
    have hsub : (S_mix c).image c.outputs ⊆
        (G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r, hr⟩ := mix_gate k hk
      have hmem := (Finset.mem_filter.mp hk).2
      rw [hr] at hmem
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, hr.symm⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)] at hcard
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
  have hsize3 : c.size = 3 := by omega
  have hGguess0 : (G_guess c).card = 0 := by omega
  have hGmix_all : ∀ r : Fin c.size, r ∈ G_mix c := by
    have huniv : G_mix c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    intro r
    rw [huniv]
    exact Finset.mem_univ r
  have honto : ∀ r : Fin c.size, ∃ x ∈ S_mix c, c.outputs x = .gate r := by
    let T := (S_mix c).image c.outputs
    let Gs : Finset (Cslib.Circuits.Wire (64 + digitWidth rs) c.size) :=
      (Finset.univ : Finset (Fin c.size)).image
        (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs))
    have hsub : T ⊆ Gs := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r, hr⟩ := mix_gate k hk
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
    have hT : T.card = (S_mix c).card := Finset.card_image_of_injective _ hinj
    have hG : Gs.card = c.size := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h),
        Finset.card_univ, Fintype.card_fin]
    have heq : T = Gs := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro r
    have hr : Cslib.Circuits.Wire.gate r ∈ T := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    exact Finset.mem_image.mp hr
  /- The output classes are disjoint. -/
  have mix_not_obs : ∀ k ∈ S_mix c, k ∉ S_obs c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk').2.2 (Finset.mem_filter.mp hk).2.2
  have guess_not_obs : ∀ k ∈ S_guess c, k ∉ S_obs c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  have guess_not_mix : ∀ k ∈ S_guess c, k ∉ S_mix c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  /- ### The unique low bit `l₀` that is not an obs-only output. -/
  have hL5 : ∀ k : Fin 64, k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hcard5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by decide
  have hsd : (({0, 1, 2, 3, 4} : Finset (Fin 64)) \ S_obs c).card = 1 := by
    rw [Finset.card_sdiff_of_subset hobsSub, hcard5, hobs4]
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hsd
  have hl₀mem : l₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) \ S_obs c := by
    rw [hl₀]
    exact Finset.mem_singleton_self _
  have hl₀5 : l₀.val < 5 := (hL5 l₀).mp (Finset.mem_sdiff.mp hl₀mem).1
  have hcls : ∀ k : Fin 64, k ∉ S_obs c → k = l₀ ∨ 5 ≤ k.val := by
    intro k hk
    by_cases h5 : k.val < 5
    · left
      have hk' : k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) \ S_obs c :=
        Finset.mem_sdiff.mpr ⟨(hL5 k).mpr h5, hk⟩
      rw [hl₀] at hk'
      exact Finset.mem_singleton.mp hk'
    · right
      omega
  /- ### The guess inputs copied to outputs: `J = guessInIndices c`, `|J| = 57`. -/
  have hSin : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
      c.outputs k = .input (Fin.natAdd 64 j) := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, wuo_input, wug_input] at hmem
      refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
      congr 1
      exact Fin.ext (by simp [Fin.natAdd]; omega)
    | gate r =>
      rw [hok] at hmem
      have hr : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩
      rw [Finset.card_eq_zero.mp hGguess0] at hr
      exact absurd hr (Finset.notMem_empty r)
  have hJin : ∀ j ∈ guessInIndices c, ∃ m ∈ S_guess c,
      c.outputs m = .input (Fin.natAdd 64 j) := by
    intro j hj
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hj
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, ?_⟩, hk⟩
    · rw [hk, wuo_input, Fin.val_natAdd]; omega
    · rw [hk, wug_input, Fin.val_natAdd]; omega
  have hJcard : (guessInIndices c).card = 57 := by
    rw [← h57]
    symm
    refine Finset.card_bij (fun k hk => (hSin k hk).choose) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (hSin k hk).choose_spec⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      exact hinj (by rw [(hSin k₁ hk₁).choose_spec, (hSin k₂ hk₂).choose_spec, heq])
    · intro j hj
      obtain ⟨k, hkS, hk⟩ := hJin j hj
      refine ⟨k, hkS, ?_⟩
      have hval := congrArg Fin.val
        (Cslib.Circuits.Wire.input.inj (hk.symm.trans (hSin k hkS).choose_spec))
      simp only [Fin.val_natAdd] at hval
      exact Fin.ext (by omega)
  -- Each digit in `J` copies a guess-only seed bit.
  have hJ : ∀ j ∈ guessInIndices c, ∃ m ∈ S_guess c,
      ∀ w : u64, W.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hm⟩ := hJin j hj
    exact ⟨m, hmS, fun w => by rw [← tr_guess, ← hm, tr_out]⟩
  /- ### Closing argument, given the two high mixed gates `ra`, `rb`. -/
  have bx3 : ∀ d x y : Bool, (d ^^ x) = (d ^^ y) → (((x ^^ y) ^^ false) ^^ (false && d)) = false := by
    decide
  have finish : ∀ (ra rb : Fin c.size) (a b : Fin 64), 5 ≤ a.val → 5 ≤ b.val → a ≠ b →
      a ∈ S_mix c → b ∈ S_mix c → c.outputs a = .gate ra → c.outputs b = .gate rb →
      (∀ k : Fin c.size, k < ra →
        ∃ i : Fin 64, ∀ w : u64, W.tr w (.gate k) = (obs w).getLsbD i.val) →
      (∀ k : Fin c.size, k < rb →
        (∃ i : Fin 64, ∀ w : u64, W.tr w (.gate k) = (obs w).getLsbD i.val) ∨
          (True ∧ ∀ w : u64, W.tr w (.gate k) = w.getLsbD a.val)) → False := by
    intro ra rb a b ha hb hab haS hbS hoa hob hpa hpb
    have hJm : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, m ∈ S_guess c ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val := by
      intro j hj
      obtain ⟨m, hmS, hm⟩ := hJ j hj
      refine ⟨m, hmS, fun h => ?_, fun h => ?_, hm⟩
      · exact guess_not_mix m hmS (h ▸ haS)
      · exact guess_not_mix m hmS (h ▸ hbS)
    -- First gate: an extra wire `α₀ ∉ J` with `digit α₀ = w_a ⊕ o_{i₀}`.
    obtain ⟨α₀, hα₀, h0⟩ := extract ra a b False (hGmix_all ra) ha hab.symm hoa
      (fun k hk => Or.inl (hpa k hk)) (guessInIndices c)
      (fun j hj => by
        obtain ⟨m, -, hma, -, hm⟩ := hJm j hj
        exact ⟨m, hma, hm⟩)
    obtain ⟨i₀, h0⟩ := h0.resolve_right (fun h => h.1)
    -- Second gate: an extra wire `α₁ ∉ J`.
    obtain ⟨α₁, hα₁, h1⟩ := extract rb b a True (hGmix_all rb) hb hab hob hpb (guessInIndices c)
      (fun j hj => by
        obtain ⟨m, -, -, hmb, hm⟩ := hJm j hj
        exact ⟨m, hmb, hm⟩)
    rcases hforce1 (guessInIndices c) hJcard with hD | hF
    · -- Only one wire fits outside `J`, so `α₀ = α₁`.
      have hαeq : α₀ = α₁ := by
        by_contra hne
        have hα₀ins : α₀ ∉ insert α₁ (guessInIndices c) := by
          rw [Finset.mem_insert, not_or]
          exact ⟨hne, hα₀⟩
        have hle : (insert α₀ (insert α₁ (guessInIndices c))).card ≤ digitWidth rs := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (insert α₀ (insert α₁ (guessInIndices c)))
        rw [Finset.card_insert_of_notMem hα₀ins, Finset.card_insert_of_notMem hα₁] at hle
        omega
      subst hαeq
      rcases h1 with ⟨i₁, h1⟩ | ⟨-, h1⟩
      · by_cases hi : i₀ = i₁
        · subst hi
          have e := (h0 (BitVec.twoPow 64 a.val)).symm.trans (h1 (BitVec.twoPow 64 a.val))
          rw [tp_self a, tp_ne a b hab.symm] at e
          revert e
          cases (obs (BitVec.twoPow 64 a.val)).getLsbD i₀.val <;> decide
        · -- `o_{i₀} ⊕ o_{i₁}` vanishes on the 64 test seeds: a weight-2 relation.
          have hrel : ∀ r : Fin 64,
              (gf2InnerProduct (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val)
                (obs (seed64 r)) ^^ false ^^ (false && decide (32 ≤ r.val))) = false := by
            intro r
            have e := (h0 (seed64 r)).symm.trans (h1 (seed64 r))
            rw [seed_hi r a.val ha a.isLt, seed_hi r b.val hb b.isLt] at e
            rw [dot2]
            exact bx3 _ _ _ e
          have hw := wt2 i₀ i₁
          have hmask := (hobs.lin_indep _ false false
            (by simp only [Bool.toNat_false]; omega) hrel).1
          have hbit := congrArg (fun v : u64 => v.getLsbD i₀.val) hmask
          simp only [BitVec.getLsbD_xor, tp_self i₀, tp_ne i₁ i₀ hi, BitVec.getLsbD_zero] at hbit
          exact Bool.noConfusion hbit
      · -- `o_{i₀} = w_b`, impossible on a seed with all high bits clear.
        obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i₀ i₀
        have e := (h0 (BitVec.ofNat 64 r.val)).symm.trans (h1 (BitVec.ofNat 64 r.val))
        rw [hr, ofNat_hi _ _ r.isLt ha, ofNat_hi _ _ r.isLt hb] at e
        exact Bool.noConfusion e
    · -- All-ones forcing: a seed making every digit of `J` one but `digit α₀` also one.
      obtain ⟨w, hwl, hwhi, hxor⟩ : ∃ w : u64, w.getLsbD l₀.val = true ∧
          (∀ m : Fin 64, 5 ≤ m.val → m ≠ a → w.getLsbD m.val = true) ∧
          (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) = true := by
        by_cases hi : i₀ = l₀
        · rw [hi]
          have hla : l₀ ≠ a := fun h => by rw [h] at hl₀5; omega
          have hl : (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD l₀.val = true := by
            rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, tp_ne a l₀ hla,
              decide_eq_true l₀.isLt]
            rfl
          refine ⟨BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val, hl, fun m _ hma => ?_, ?_⟩
          · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, tp_ne a m hma,
              decide_eq_true m.isLt]
            rfl
          · rw [hobs.low_lt5 _ _ hl₀5, hl, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes,
              tp_self a, decide_eq_true a.isLt]
            rfl
        · obtain ⟨r, hr0, hr1⟩ := hobs.pair_01_B1 i₀ l₀ hi
          refine ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, ?_,
            fun m hm _ => allOnes_hi _ _ r.isLt hm m.isLt, ?_⟩
          · rw [← hobs.low_lt5 _ _ hl₀5]
            exact hr1
          · rw [allOnes_hi _ _ r.isLt ha a.isLt, hr0]
            rfl
      have hall : ∀ j ∈ guessInIndices c, digitBits rs (W.guess w) j = true := by
        intro j hj
        obtain ⟨m, hmS, hma, -, hm⟩ := hJm j hj
        have hd : W.digit w j = true := by
          rw [hm w]
          rcases hcls m (guess_not_obs m hmS) with rfl | h5
          · exact hwl
          · exact hwhi m h5 hma
        exact hd
      have hfalse := hF (W.guess w) hall α₀ hα₀
      have h0w := h0 w
      rw [hxor] at h0w
      have hd : W.digit w α₀ = digitBits rs (W.guess w) α₀ := rfl
      rw [hd, hfalse] at h0w
      exact Bool.noConfusion h0w
  /- ### Choosing the two high mixed gates. -/
  choose x hxS hxo using honto
  have hx_tr : ∀ (r : Fin c.size) (w : u64), W.tr w (.gate r) = w.getLsbD (x r).val := by
    intro r w
    rw [← hxo r, tr_out]
  have hx_inj : ∀ r r' : Fin c.size, x r = x r' → r = r' := by
    intro r r' h
    apply Cslib.Circuits.Wire.gate.inj
    rw [← hxo r, ← hxo r', h]
  have hhigh : ∀ r : Fin c.size, x r ≠ l₀ → 5 ≤ (x r).val :=
    fun r h => (hcls _ (mix_not_obs _ (hxS r))).resolve_left h
  -- The gate whose output is `l₀` evaluates to `w_{l₀} = o_{l₀}`.
  have hlow_tr : ∀ r : Fin c.size, x r = l₀ →
      ∃ i : Fin 64, ∀ w : u64, W.tr w (.gate r) = (obs w).getLsbD i.val :=
    fun r h => ⟨l₀, fun w => by rw [hx_tr, h, hobs.low_lt5 w _ hl₀5]⟩
  have hBitA : ∀ r : Fin c.size, ∀ w : u64, W.tr w (.gate r) = w.getLsbD (x r).val := hx_tr
  obtain ⟨g0, hg0⟩ : ∃ g : Fin c.size, g.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : Fin c.size, g.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : Fin c.size, g.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hne : ∀ r r' : Fin c.size, r.val ≠ r'.val → x r ≠ x r' :=
    fun r r' h hx => h (congrArg Fin.val (hx_inj r r' hx))
  have hlt : ∀ k r : Fin c.size, k < r → k.val < r.val := fun k r h => h
  by_cases h0 : x g0 = l₀
  · have h1 : x g1 ≠ l₀ := fun h => hne g1 g0 (by omega) (h.trans h0.symm)
    have h2 : x g2 ≠ l₀ := fun h => hne g2 g0 (by omega) (h.trans h0.symm)
    refine finish g1 g2 (x g1) (x g2) (hhigh _ h1) (hhigh _ h2) (hne g1 g2 (by omega))
      (hxS g1) (hxS g2) (hxo g1) (hxo g2) ?_ ?_
    · intro k hk
      have hk0 : k = g0 := Fin.ext (by have := hlt k g1 hk; omega)
      rw [hk0]
      exact hlow_tr g0 h0
    · intro k hk
      have hk01 : k = g0 ∨ k = g1 := by
        have := hlt k g2 hk
        rcases Nat.lt_or_ge k.val 1 with h | h
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
      rcases hk01 with rfl | rfl
      · exact Or.inl (hlow_tr k h0)
      · exact Or.inr ⟨trivial, hBitA k⟩
  · by_cases h1 : x g1 = l₀
    · have h2 : x g2 ≠ l₀ := fun h => hne g2 g1 (by omega) (h.trans h1.symm)
      refine finish g0 g2 (x g0) (x g2) (hhigh _ h0) (hhigh _ h2) (hne g0 g2 (by omega))
        (hxS g0) (hxS g2) (hxo g0) (hxo g2) ?_ ?_
      · intro k hk
        have := hlt k g0 hk
        omega
      · intro k hk
        have hk01 : k = g0 ∨ k = g1 := by
          have := hlt k g2 hk
          rcases Nat.lt_or_ge k.val 1 with h | h
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Fin.ext (by omega))
        rcases hk01 with rfl | rfl
        · exact Or.inr ⟨trivial, hBitA k⟩
        · exact Or.inl (hlow_tr k h1)
    · refine finish g0 g1 (x g0) (x g1) (hhigh _ h0) (hhigh _ h1) (hne g0 g1 (by omega))
        (hxS g0) (hxS g1) (hxo g0) (hxo g1) ?_ ?_
      · intro k hk
        have := hlt k g0 hk
        omega
      · intro k hk
        have hk0 : k = g0 := Fin.ext (by have := hlt k g1 hk; omega)
        rw [hk0]
        exact Or.inr ⟨trivial, hBitA g0⟩
