  /- Hypotheses such as `t ∈ carryRunFrom K a A 27` or `p ∈ univ.filter _` are whnf'd at default
  transparency whenever they are used as terms (`elabAppArgs` checks for trailing binders), and that
  whnf walks all 27 levels of the recursive `Finset`; it terminates but needs a deep stack. -/
  set_option maxRecDepth 100000 in
  set_option linter.constructorNameAsVariable false in
  /- s3: low-bit propagation. Both multipliers are invertible modulo `2^64` (closed products). -/
  have hM1 : kMix1 * 0x96DE1B173F119089#64 = 1 := by decide +kernel
  have hM2 : kMix2 * 0x319642B2D24D8EC3#64 = 1 := by decide +kernel
  have hLB : LowBitPropagation := by
    refine ⟨?_, fun r c c' => mul_setWidth_iff_of_mul_eq_one kMix2 _ hM2 r c c'⟩
    intro r _ a a' h27 hr
    -- `mixTail a = xorShift 27 (a * kMix1) * kMix2`: strip `kMix2`, propagate through the
    -- xorshift, then strip `kMix1`.
    have hc : (xorShift 27 (a * kMix1)).setWidth r = (xorShift 27 (a' * kMix1)).setWidth r :=
      (mul_setWidth_iff_of_mul_eq_one kMix2 _ hM2 r _ _).mpr hr
    have hb : (a * kMix1).setWidth 27 = (a' * kMix1).setWidth 27 :=
      (mul_setWidth_iff_of_mul_eq_one kMix1 _ hM1 27 a a').mp h27
    exact (mul_setWidth_iff_of_mul_eq_one kMix1 _ hM1 (27 + r) a a').mpr
      (xorShift27_setWidth_propagate r _ _ hb hc)
  /- s6: the automaton's set is the union of the runs started from `k₃₀ = false` and from
  `k₃₀ = true`, and the pair automaton tracks both runs. -/
  have carryStep_union : ∀ (i : Nat) (K K' : Finset (Bool × Bool)) (aA : Bool × Bool),
      carryStep i (K ∪ K') aA = carryStep i K aA ∪ carryStep i K' aA := by
    intro i K K' aA
    unfold carryStep
    rw [Finset.union_product, Finset.filter_union, Finset.image_union]
  have carryRun_eq_union : ∀ (a A : BitVec 27) (n : Nat),
      carryRun a A n =
        carryRunFrom {(false, false)} a A n ∪ carryRunFrom {(false, true)} a A n := by
    intro a A n
    induction n with
    | zero => exact Finset.insert_eq _ _
    | succ n ih => simp only [carryRun, carryRunFrom, ih, carryStep_union]
  have autRun_pair : ∀ (a A : BitVec 27) (n : Nat),
      autRun pairStep pairStart a A n =
        (carryRunFrom {(false, false)} a A n, carryRunFrom {(false, true)} a A n) := by
    intro a A n
    induction n with
    | zero => rfl
    | succ n ih => simp only [autRun, carryRunFrom, pairStep, ih]
  /- The automaton semantics at the full width `n = 27`, in both directions. -/
  have witness_mem : ∀ (g : Bool) (xl xh a A : BitVec 27), prefixMap xl xh g = (a, A) →
      (BitVec.carry 27 xl (kGolden.setWidth 27) false,
        BitVec.carry 27 xh ((kGolden >>> 30).setWidth 27) g) ∈
        carryRunFrom {(false, g)} a A 27 := by
    intro g xl xh a A h
    refine (mem_carryRunFrom_iff g a A 27 le_rfl _).mpr ⟨xl, xh, fun i _ => ?_, rfl⟩
    rw [h]
    exact ⟨rfl, rfl⟩
  have mem_witness : ∀ (g : Bool) (a A : BitVec 27) (t : Bool × Bool),
      t ∈ carryRunFrom {(false, g)} a A 27 →
      ∃ xl xh : BitVec 27, prefixMap xl xh g = (a, A) ∧
        t = (BitVec.carry 27 xl (kGolden.setWidth 27) false,
          BitVec.carry 27 xh ((kGolden >>> 30).setWidth 27) g) := by
    intro g a A t ht
    obtain ⟨xl, xh, hag, rfl⟩ := (mem_carryRunFrom_iff g a A 27 le_rfl t).mp ht
    refine ⟨xl, xh, Prod.ext ?_ ?_, rfl⟩
    · exact BitVec.eq_of_getLsbD_eq fun i hi => (hag i hi).1.symm
    · exact BitVec.eq_of_getLsbD_eq fun i hi => (hag i hi).2.symm
  /- s7: completeness. A seed's prefix pair is `prefixMap xl xh c` for its own adder triple, whose
  carries survive in the run started from `k₃₀ = c`. -/
  have hComplete : ∀ s : u64, ((aLo s).setWidth 27, (aHi s).setWidth 27) ∈ paperAccepted := by
    intro s
    have hmem : ((aLo s).setWidth 27, (aHi s).setWidth 27) ∈
        (Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ s)
    rw [seedPrefix_image_eq, Finset.mem_image] at hmem
    obtain ⟨⟨xl, xh, c⟩, -, hpm⟩ := hmem
    have ht := witness_mem c xl xh _ _ hpm
    unfold paperAccepted
    rw [Finset.mem_filter, carryRun_eq_union]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases c
    · exact ⟨_, Finset.mem_union_left _ ht⟩
    · exact ⟨_, Finset.mem_union_right _ ht⟩
  /- s10: the paper count is the DP count for the predicate `paperB`. -/
  have hPaperEq : paperAccepted = Finset.univ.filter fun p : BitVec 27 × BitVec 27 =>
      paperB (autRun pairStep pairStart p.1 p.2 27) = true := by
    unfold paperAccepted
    apply Finset.filter_congr
    intro p _
    rw [autRun_pair, carryRun_eq_union, Finset.union_nonempty]
    simp [paperB]
  have hPaperCard : paperAccepted.card = 42235816407968 := by
    rw [hPaperEq, card_filter_autRun, dpTable_pair_values.1]
  /- s11: the occurring prefix pairs are those the pair automaton accepts with `exactB`: a valid
  triple with `c = 1` leaves a carry pair in the `k₃₀ = true` run, and one with `c = 0` (hence
  `k₂₇ = 0`) leaves a pair `(false, _)` in the `k₃₀ = false` run; conversely each of these comes
  from a valid triple. -/
  have hExactEq : (Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)) =
      Finset.univ.filter fun p : BitVec 27 × BitVec 27 =>
        exactB (autRun pairStep pairStart p.1 p.2 27) = true := by
    rw [seedPrefix_image_eq]
    ext ⟨a, A⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, autRun_pair,
      exactB, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨xl, xh, c⟩, hv, hpm⟩
      cases c with
      | true => exact Or.inl ⟨_, witness_mem true xl xh a A hpm⟩
      | false =>
        have h27 : BitVec.carry 27 xl (kGolden.setWidth 27) false = false := by
          simpa using hv
        have ht := witness_mem false xl xh a A hpm
        rw [h27] at ht
        cases hk : BitVec.carry 27 xh ((kGolden >>> 30).setWidth 27) false
        · rw [hk] at ht
          exact Or.inr (Or.inl ht)
        · rw [hk] at ht
          exact Or.inr (Or.inr ht)
    · rintro (⟨t, ht⟩ | ht | ht)
      · obtain ⟨xl, xh, hpm, -⟩ := mem_witness true a A t ht
        exact ⟨(xl, xh, true), Or.inl rfl, hpm⟩
      · obtain ⟨xl, xh, hpm, hteq⟩ := mem_witness false a A _ ht
        exact ⟨(xl, xh, false), Or.inr (congrArg Prod.fst hteq).symm, hpm⟩
      · obtain ⟨xl, xh, hpm, hteq⟩ := mem_witness false a A _ ht
        exact ⟨(xl, xh, false), Or.inr (congrArg Prod.fst hteq).symm, hpm⟩
  /- s12: the exact count is the DP count for the predicate `exactB`. -/
  have hExact : ExactPrefixCount := by
    unfold ExactPrefixCount
    rw [hExactEq, card_filter_autRun, dpTable_pair_values.2]
  /- s14: by the decoder, `(d mod 2¹⁰, D mod 2¹⁰)` is determined by the observation and the single
  bit `d &&& 1 ∈ {0, 1}`. -/
  have hone : ∀ i < 64, (1 : u64).getLsbD i = decide (i = 0) := by decide +kernel
  have hLoBits : ∀ i < 10, ∀ x : Bool,
      ((x && (0x3FE : u64).getLsbD i) ^^ (x && (1 : u64).getLsbD i)) = x := by decide +kernel
  have hHiBits : ∀ i < 10, ∀ x z : Bool,
      (((z ^^ (x && (1 : u64).getLsbD i)) && (0x3FF : u64).getLsbD i) ^^
        (x && (1 : u64).getLsbD i)) = z := by decide +kernel
  have hPinned : ExampleLowBitsPinned := by
    intro y
    have hsub : ((Finset.univ.filter fun dD : u64 × u64 =>
          observe (xorShift 31 dD.1, xorShift 31 dD.2) = y).image
            fun dD => (dD.1.setWidth 10, dD.2.setWidth 10)) ⊆
        ({0, 1} : Finset u64).image fun e : u64 =>
          ((decode decLoMasks y ^^^ e).setWidth 10, (decode decHiMasks y ^^^ e).setWidth 10) := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨⟨d, D⟩, hobs, rfl⟩ := hp
      rw [Finset.mem_filter] at hobs
      have h₁ : d &&& 0x3FE = decode decLoMasks y :=
        (decode_observe d D).1.trans (congrArg _ hobs.2)
      have h₂ : (D ^^^ (d &&& 1)) &&& 0x3FF = decode decHiMasks y :=
        (decode_observe d D).2.trans (congrArg _ hobs.2)
      rw [← h₁, ← h₂]
      refine Finset.mem_image.mpr ⟨d &&& 1, ?_, ?_⟩
      · rw [Finset.mem_insert, Finset.mem_singleton]
        cases h0 : d.getLsbD 0
        · left
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [BitVec.getLsbD_and, hone i hi]
          rcases i with _ | i
          · simpa using h0
          · simp
        · right
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [BitVec.getLsbD_and, hone i hi]
          rcases i with _ | i
          · simpa using h0
          · simp
      · refine Prod.ext ?_ ?_
        · apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, hi,
            decide_true, Bool.true_and]
          exact hLoBits i hi _
        · apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, hi,
            decide_true, Bool.true_and]
          exact hHiBits i hi _ _
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ({0, 1} : Finset u64).card := Finset.card_image_le
      _ ≤ 2 := Finset.card_le_two
  /- s16: assembly; s15 derives the end-to-end bound from the other conjuncts. -/
  exact ⟨hLB, ⟨hComplete, hPaperCard⟩, hExact, hPinned, endToEnd_of_parts hLB hExact hPinned⟩
