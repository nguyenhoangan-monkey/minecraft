module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.SeedSpace
import all Minecraft.Decoration.Choose2of4

/-!
# A 3-of-8 decoder for `decorationSeed`

`Minecraft.Decoration.Choose2of4` splits the 59 unknown world bits into cosets of four worlds and
needs `2 ^ 58` guesses under `NoTriple`. This file uses cosets of eight: the members differ by
`v0World8 δ` for `δ : BitVec 3`, the circuit tests the seven members other than the coset
representative, and a guess picks one of at most three consistent members. Under `NoQuadruple`
(no four members of a coset share an observation) every world is reached by one of
`3 * 2 ^ 56` guesses.

The offset sits at world bits `27..29` and again at `57..59`. The copies are 30 apart, so the
first `x ^^^ (x >>> 30)` of `mix64` cancels the lower copy, and the top copy stays inside the top
seven bits. Moving the offset up one bit (to `28..30` and `58..60`) would break this, because bit
30 of the lower copy lands on bit 0 after the shift and changes the low limb of every product.

Everything that does not depend on the coset shape (the synthesis primitives, the multiplier
circuits, `synth_matchBitGen`, the `worldOfGen` lemmas, and the bridge
`decorationSeedTheorem_of_high59` from a 59-bit circuit to a decoder) comes from `Choose2of4`.
-/

open Cslib.Circuits

/-- Close subset goals between nested `∪`-trees without unfolding set definitions. -/
local macro "subset_union" : tactic =>
  `(tactic| (repeat' refine Set.union_subset ?_ ?_
             all_goals (intro _ hf; simp only [Set.mem_union, hf, true_or, or_true])))

/-! ## 1. The seven tested members -/

/-- The seven nonzero offsets of an 8-member coset: the members the circuit tests. -/
def members : Finset (BitVec 3) := {1, 2, 3, 4, 5, 6, 7}

theorem mem_members_iff (δ : BitVec 3) : δ ∈ members ↔ δ ≠ 0 := by
  revert δ
  decide

theorem mem_members {δ : BitVec 3} (hδ : δ ≠ 0) : δ ∈ members :=
  (mem_members_iff δ).mpr hδ

theorem subset_members {n : ℕ} (T : BitVec 3 → Set ((Fin n → Bool) → Bool)) {δ : BitVec 3}
    (hδ : δ ≠ 0) : T δ ⊆ ⋃ δ ∈ members, T δ :=
  fun _ hf => Set.mem_iUnion₂.mpr ⟨δ, mem_members hδ, hf⟩

/-- Building one target family for each tested member costs seven per-member budgets. -/
theorem synth_members {n c : ℕ} {S : Set ((Fin n → Bool) → Bool)}
    (T : BitVec 3 → Set ((Fin n → Bool) → Bool))
    (h : ∀ δ : BitVec 3, δ ≠ 0 → Synthesis gf2Interp S (T δ) c) :
    Synthesis gf2Interp S (⋃ δ ∈ members, T δ) (7 * c) := by
  have hcard : members.card = 7 := by decide
  have h7 := Synthesis.biUnion members T (fun _ => c)
    (fun δ hδ => h δ ((mem_members_iff δ).mp hδ))
  rwa [Finset.sum_const, hcard, smul_eq_mul] at h7

/-! ## 2. Sharing `lo = mix64 (x₀ ^^^ v0World8 δ)` across the coset

The first xorshift of `mix64` cancels the lower copy of the offset, so the seven members differ
only in the top seven bits of `x ^^^ (x >>> 30)`. Splitting each 64-bit multiplication into a
low limb, which all members share, and a short high limb, which each member recomputes, leaves
a 7-bit and a 34-bit product per member.
-/

/-- The 3-bit coset offset in world-seed coordinates: `δ` at bits `27..29` and at `57..59`. -/
def v0World8 (δ : BitVec 3) : u64 :=
  (δ.setWidth 64 <<< 27) ||| (δ.setWidth 64 <<< 57)

/-- The copies of `δ` in `v0World8 δ` are 30 apart, so `x ^^^ (x >>> 30)` cancels the copy at
`27..29`, and only bits `57..59` change. -/
theorem xorShr30_v0World8_split (x0 : u64) (δ : BitVec 3) :
    ((x0 ^^^ v0World8 δ) ^^^ ((x0 ^^^ v0World8 δ) >>> 30) : u64) =
      ((x0 ^^^ (x0 >>> 30)).extractLsb' 57 7 ^^^ δ.setWidth 7) ++
        (x0 ^^^ (x0 >>> 30)).extractLsb' 0 57 := by
  have hδ : ∀ j, 3 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
  have hx : ∀ j, 64 ≤ j → x0.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge x0 j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [v0World8, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h57 : i < 57
  · simp only [h57, decide_true, Bool.true_and, ↓reduceIte]
    by_cases h27 : i < 27
    · simp [h27, show 30 + i < 57 by omega, show 30 + i < 64 by omega,
        hδ (30 + i - 27) (by omega)]
    · by_cases h30 : i < 30
      · obtain rfl | rfl | rfl : i = 27 ∨ i = 28 ∨ i = 29 := by omega
        · simp
          cases δ[0] <;> cases x0[57] <;> rfl
        · simp
          cases δ[1] <;> cases x0[58] <;> rfl
        · simp
          cases δ[2] <;> cases x0[59] <;> rfl
      · by_cases h34 : 30 + i < 64
        · simp [h27, show ¬ 30 + i < 57 by omega, h34,
            show i - 27 < 64 by omega, show 30 + i - 27 < 64 by omega,
            show 30 + i - 57 < 64 by omega, hδ (i - 27) (by omega),
            hδ (30 + i - 27) (by omega), hδ (30 + i - 57) (by omega)]
        · simp [h27, h34, show i - 27 < 64 by omega, hδ (i - 27) (by omega)]
  · simp only [h57, decide_false, ↓reduceIte]
    simp [show ¬ 30 + i < 64 by omega, show ¬ i < 27 by omega, hδ (i - 27) (by omega),
      hx (30 + i) (by omega),
      show i - 27 < 64 by omega, show i - 57 < 64 by omega, show i - 57 < 7 by omega,
      show 57 + (i - 57) = i by omega]

/-- Changing only the top 7 bits of a 64-bit word leaves bits `0..29` of `b ^^^ (b >>> 27)`
untouched and only XORs the new top 7 bits into bits `30..36`. -/
theorem xorShr27_top7_split (bTop : BitVec 7) (bLow : u64) :
    (((bTop ++ bLow.extractLsb' 0 57) ^^^ ((bTop ++ bLow.extractLsb' 0 57) >>> 27)) : u64) =
      (bTop ++ bLow.extractLsb' 37 20 ++ (bLow.extractLsb' 30 7 ^^^ bTop)) ++
        (bLow ^^^ (bLow >>> 27)).extractLsb' 0 30 := by
  have hT : ∀ j, 7 ≤ j → bTop.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge bTop j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h30 : i < 30
  · simp [h30, show i < 57 by omega, show 27 + i < 57 by omega, show 27 + i < 64 by omega]
  · by_cases h37 : i < 37
    · simp [h30, show i < 57 by omega, show ¬ 27 + i < 57 by omega,
        show i - 30 < 7 by omega,
        show 27 + i - 57 = i - 30 by omega,
        show 30 + (i - 30) = i by omega]
    · by_cases h57 : i < 57
      · simp [h30, h57, show ¬ 27 + i < 57 by omega, show ¬ i - 30 < 7 by omega,
          show i - 30 - 7 < 20 by omega, show 37 + (i - 30 - 7) = i by omega,
          hT (27 + i - 57) (by omega)]
      · simp [h30, h57, show ¬ 27 + i < 57 by omega, show ¬ i - 30 < 7 by omega,
          show ¬ i - 30 - 7 < 20 by omega,
          show i - 30 - 7 - 20 = i - 57 by omega, show i - 57 < 7 by omega,
          hT (27 + i - 57) (by omega)]

/-- Two-stage differential decomposition of `mix64 (x0 ^^^ v0World8 δ)`: the low-limb products
`bLow` and `P2` do not depend on `δ`, leaving a 7-bit and a 34-bit product per member. -/
theorem mix64_v0World8_split (x0 : u64) (δ : BitVec 3) :
    mix64 (x0 ^^^ v0World8 δ) =
      (let a0 : u64 := x0 ^^^ (x0 >>> 30)
       let bLow : u64 := (0#7 ++ a0.extractLsb' 0 57) * kMix1
       let P2 : u64 := (0#34 ++ (bLow ^^^ (bLow >>> 27)).extractLsb' 0 30) * kMix2
       let bTop : BitVec 7 :=
         bLow.extractLsb' 57 7 + (a0.extractLsb' 57 7 ^^^ δ.setWidth 7) * kMix1.setWidth 7
       let cTop : BitVec 34 :=
         bTop ++ bLow.extractLsb' 37 20 ++ (bLow.extractLsb' 30 7 ^^^ bTop)
       let d : u64 := (P2.extractLsb' 30 34 + cTop * kMix2.setWidth 34) ++ P2.extractLsb' 0 30
       d ^^^ (d >>> 31)) := by
  simp only [mix64]
  rw [xorShr30_v0World8_split x0 δ, mul_append_split (m := 7) (s := 57) _ _ kMix1,
    xorShr27_top7_split, mul_append_split (m := 34) (s := 30) _ _ kMix2]

/-- The per-member tail of `mix64 (x₀ ^^^ v0World8 δ)`, given the shared words `A0`, `BLow`
and `P2` of `mix64_v0World8_split`. -/
theorem synth_lo8Member {n : ℕ} (A0 BLow P2 : (Fin n → Bool) → u64) (δ : BitVec 3) :
    Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits fun x =>
        let bTop : BitVec 7 := (BLow x).extractLsb' 57 7 +
          ((A0 x).extractLsb' 57 7 ^^^ δ.setWidth 7) * kMix1.setWidth 7
        let cTop : BitVec 34 :=
          bTop ++ (BLow x).extractLsb' 37 20 ++ ((BLow x).extractLsb' 30 7 ^^^ bTop)
        let d : u64 :=
          ((P2 x).extractLsb' 30 34 + cTop * kMix2.setWidth 34) ++ (P2 x).extractLsb' 0 30
        d ^^^ (d >>> 31)) 1304 := by
  have hK1 : shiftSum (1#7) 0 [6] - shiftSum (1#7) 3 [] = kMix1.setWidth 7 := by decide
  have hK2 : shiftSum (1#34) 9 [12, 16, 22, 26, 28] - shiftSum (1#34) 0 [2, 4, 20, 24, 32] =
      kMix2.setWidth 34 := by decide

  obtain ⟨AH, hAH⟩ : ∃ W : (Fin n → Bool) → BitVec 7,
      W = fun x => (A0 x).extractLsb' 57 7 ^^^ δ.setWidth 7 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ W : (Fin n → Bool) → BitVec 7,
      W = fun x => AH x * kMix1.setWidth 7 := ⟨_, rfl⟩
  obtain ⟨BT, hBT⟩ : ∃ W : (Fin n → Bool) → BitVec 7,
      W = fun x => (BLow x).extractLsb' 57 7 + U x := ⟨_, rfl⟩
  obtain ⟨CM, hCM⟩ : ∃ W : (Fin n → Bool) → BitVec 7,
      W = fun x => (BLow x).extractLsb' 30 7 ^^^ BT x := ⟨_, rfl⟩
  obtain ⟨CT, hCT⟩ : ∃ W : (Fin n → Bool) → BitVec (7 + 20 + 7),
      W = fun x => BT x ++ (BLow x).extractLsb' 37 20 ++ CM x := ⟨_, rfl⟩
  obtain ⟨WZ, hWZ⟩ : ∃ W : (Fin n → Bool) → BitVec 34,
      W = fun x => CT x * kMix2.setWidth 34 := ⟨_, rfl⟩
  obtain ⟨DT, hDT⟩ : ∃ W : (Fin n → Bool) → BitVec 34,
      W = fun x => (P2 x).extractLsb' 30 34 + WZ x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ W : (Fin n → Bool) → BitVec (34 + 30),
      W = fun x => DT x ++ (P2 x).extractLsb' 0 30 := ⟨_, rfl⟩

  have c1 : Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits AH) 7 := by
    rw [hAH]
    exact (synth_xorConstWord (fun x => (A0 x).extractLsb' 57 7) (δ.setWidth 7)).mono
      (Set.union_subset (wordBits_extractLsb'_subset 57 7 (by subset_union) (by subset_union))
        (by subset_union))
      subset_rfl le_rfl

  have e2 : Synthesis gf2Interp (wordBits AH ∪ constBits n) (wordBits U) 47 := by
    rw [hU]
    exact (synth_mulConst AH _ 0 3 [6] [] hK1).mono subset_rfl subset_rfl
      (by norm_num [shiftSumCost])
  have c2 := synth_step c1 e2 (by subset_union)

  have e3 : Synthesis gf2Interp
      (wordBits (fun x => (BLow x).extractLsb' 57 7) ∪ wordBits U ∪ constBits n)
      (wordBits BT) 35 := by
    rw [hBT]
    exact (synth_addWord _ U).mono subset_rfl subset_rfl (by norm_num)
  have c3 := synth_step c2 e3 (Set.union_subset (Set.union_subset
    (wordBits_extractLsb'_subset 57 7 (by subset_union) (by subset_union))
    (by subset_union)) (by subset_union))

  have e4 : Synthesis gf2Interp (wordBits (fun x => (BLow x).extractLsb' 30 7) ∪ wordBits BT)
      (wordBits CM) 7 := by
    rw [hCM]
    exact synth_xorWord _ BT
  have c4 := synth_step c3 e4 (Set.union_subset
    (wordBits_extractLsb'_subset 30 7 (by subset_union) (by subset_union)) (by subset_union))

  have e5 : Synthesis gf2Interp (wordBits CT ∪ constBits n) (wordBits WZ) 974 := by
    rw [hWZ]
    exact (synth_mulConst CT _ 9 0 [12, 16, 22, 26, 28] [2, 4, 20, 24, 32] hK2).mono
      subset_rfl subset_rfl (by norm_num [shiftSumCost])
  have hCTsrc : wordBits CT ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM) := by
    rw [hCT]
    exact wordBits_append_subset
      (wordBits_append_subset (by subset_union)
        (wordBits_extractLsb'_subset 37 20 (by subset_union) (by subset_union)))
      (by subset_union)
  have c5 := synth_step c4 e5 (Set.union_subset hCTsrc (by subset_union))

  have e6 : Synthesis gf2Interp
      (wordBits (fun x => (P2 x).extractLsb' 30 34) ∪ wordBits WZ ∪ constBits n)
      (wordBits DT) 170 := by
    rw [hDT]
    exact (synth_addWord _ WZ).mono subset_rfl subset_rfl (by norm_num)
  have c6 := synth_step c5 e6 (Set.union_subset (Set.union_subset
    (wordBits_extractLsb'_subset 30 34 (by subset_union) (by subset_union))
    (by subset_union)) (by subset_union))

  have hDsrc : wordBits D ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM ∪ wordBits WZ ∪ wordBits DT) := by
    rw [hD]
    exact wordBits_append_subset (by subset_union)
      (wordBits_extractLsb'_subset 0 30 (by subset_union) (by subset_union))
  have c7 := synth_step c6 (synth_xorWord D fun x => D x >>> 31)
    (Set.union_subset hDsrc (wordBits_ushiftRight_subset 31 (by subset_union) hDsrc))

  refine c7.mono subset_rfl ?_ (by norm_num)
  subst hD hDT hWZ hCT hCM hBT hU hAH
  exact Set.subset_union_right

-- Exact: 7241 shared (64 + 3664 + 64 + 3449)
--   + 7 * 1304 per member (7 + 47 + 35 + 7 + 974 + 170 + 64) = 16369
theorem synth_lo8 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (⋃ δ ∈ members, wordBits fun x => mix64 (X0 x ^^^ v0World8 δ)) 16369 := by
  obtain ⟨A0, hA0⟩ : ∃ A0 : (Fin n → Bool) → u64, A0 = fun x => X0 x ^^^ (X0 x >>> 30) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1 : (Fin n → Bool) → u64,
      M1 = fun x => (0#7 ++ (A0 x).extractLsb' 0 57 : u64) := ⟨_, rfl⟩
  obtain ⟨BLow, hBLow⟩ : ∃ B : (Fin n → Bool) → u64, B = fun x => M1 x * kMix1 := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ C : (Fin n → Bool) → u64, C = fun x => BLow x ^^^ (BLow x >>> 27) :=
    ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : (Fin n → Bool) → u64,
      M = fun x => (0#34 ++ (CB x).extractLsb' 0 30 : u64) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : (Fin n → Bool) → u64, P = fun x => M2 x * kMix2 := ⟨_, rfl⟩

  have c1 : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits A0) 64 := by
    rw [hA0]
    exact (synth_xorWord X0 (fun x => X0 x >>> 30)).mono
      (Set.union_subset Set.subset_union_left
        (wordBits_ushiftRight_subset 30 Set.subset_union_right Set.subset_union_left))
      subset_rfl le_rfl

  have hM1src : wordBits M1 ⊆ (wordBits X0 ∪ constBits n) ∪ wordBits A0 := by
    rw [hM1]
    exact wordBits_append_subset (wordBits_const_subset _ (by subset_union))
      (wordBits_extractLsb'_subset 0 57 (by subset_union) (by subset_union))
  have m1 := synth_mul_kMix1 M1
  rw [← hBLow] at m1
  have c2 := synth_step c1 m1 (Set.union_subset hM1src (by subset_union))

  have x3 := synth_xorWord BLow (fun x => BLow x >>> 27)
  rw [← hCB] at x3
  have c3 := synth_step c2 x3 (Set.union_subset (by subset_union)
    (wordBits_ushiftRight_subset 27 (by subset_union) (by subset_union)))

  have hM2src : wordBits M2 ⊆ (wordBits X0 ∪ constBits n) ∪
      (wordBits A0 ∪ wordBits BLow ∪ wordBits CB) := by
    rw [hM2]
    exact wordBits_append_subset (wordBits_const_subset _ (by subset_union))
      (wordBits_extractLsb'_subset 0 30 (by subset_union) (by subset_union))
  have m2 := synth_mul_kMix2 M2
  rw [← hP2] at m2
  have c4 := synth_step c3 m2 (Set.union_subset hM2src (by subset_union))

  have member : ∀ δ : BitVec 3, δ ≠ 0 → Synthesis gf2Interp
      (wordBits X0 ∪ constBits n ∪ (wordBits A0 ∪ wordBits BLow ∪ wordBits CB ∪ wordBits P2))
      (wordBits fun x => mix64 (X0 x ^^^ v0World8 δ)) 1304 := by
    intro δ _
    refine (synth_lo8Member A0 BLow P2 δ).mono (by subset_union) ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    subst hP2 hM2 hCB hBLow hM1 hA0
    exact (congrArg (fun v : u64 => v.getLsbD i) (mix64_v0World8_split (X0 x) δ)).symm

  exact (c4.trans (synth_members _ member)).mono subset_rfl subset_rfl (by norm_num)

/-! ## 3. Sharing `hi = mix64 ((x₀ ^^^ v0World8 δ) + kGolden)` across the coset

The coset representative has `x₀[27..29] = 0`, so XORing in `v0World8 δ` writes `δ` straight into
bits `27..29`. `kGolden` has `0b111` there, so for every `δ ≠ 0` the addition carries out of bit
29 whatever carry arrives from below. The sum therefore agrees with the `δ = 1` sum `S` on bits
`0..26` and `30..56`, differs by `δ - 1` on bits `27..29`, and differs freely only in the top
seven bits. After the xorshift by 30, the first multiplication by `kMix1` splits into one shared
64-bit product and a 37-bit product per member.
-/

/-- When bits `27..29` of `x0` are `0`, XORing with `v0World8 δ` installs `δ` at bits `27..29`
and XORs `δ` into bits `57..59`. -/
theorem v0World8_fields (x0 : u64) (δ : BitVec 3) (hpin0 : x0.extractLsb' 27 3 = 0) :
    x0 ^^^ v0World8 δ = (x0.extractLsb' 57 7 ^^^ δ.setWidth 7) ++
      (x0.extractLsb' 30 27 ++ (δ ++ x0.extractLsb' 0 27)) := by
  have hpin : ∀ j, j < 3 → x0.getLsbD (27 + j) = false := by
    intro j hj
    have := congrArg (fun v : BitVec 3 => v.getLsbD j) hpin0
    simpa [hj] using this
  have hδ : ∀ j, 3 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [v0World8, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  by_cases hA : i < 27
  · simp [hA, show i < 57 by omega, show i < 30 by omega]
  · by_cases hB : i < 30
    · obtain ⟨j, hj, rfl⟩ : ∃ j, j < 3 ∧ i = 27 + j := ⟨i - 27, by omega, by omega⟩
      simp [hpin j hj, hB, show j < 64 by omega, show 27 + j < 57 by omega]
    · by_cases hC : i < 57
      · simp [hA, hB, hC, hδ (i - 27) (by omega), show i - 27 < 64 by omega,
          show 30 + (i - 30) = i by omega, show i - 30 < 27 by omega]
      · simp [hA, hC, hδ (i - 27) (by omega), show i - 27 < 64 by omega,
          show i - 57 < 64 by omega, show i - 57 < 7 by omega, show 57 + (i - 57) = i by omega]

/--
Because `kGolden` has bits `27..29 = 0b111`, adding any `δ ≠ 0` at bits `27..29` always carries
`1` into bit 30, whether or not `L` carried out of bit 26. Hence bits `30..56` and the carry
`S[57]` into bit 57 are the same for all `δ ≠ 0`, and equal those of the single 58-bit sum `S`
taken at `δ = 1`; bits `27..29` are `S[27..29] + (δ - 1)`, which does not overflow.
-/
theorem kGolden_carry8 (H7 : BitVec 7) (M L : BitVec 27) (δ : BitVec 3) (S : BitVec 58)
    (hδ : δ ≠ 0) (hS : S = (M ++ (1#3 ++ L)).setWidth 58 + (kGolden.setWidth 57).setWidth 58) :
    (H7 ++ (M ++ (δ ++ L))) + kGolden =
      ((H7 + kGolden.extractLsb' 57 7 + (BitVec.ofBool (S.getLsbD 57)).setWidth 7) ++
        (S.extractLsb' 30 27 ++ ((S.extractLsb' 27 3 + (δ - 1)) ++ S.extractLsb' 0 27))) := by
  have happ : ∀ {a b : ℕ} (x : BitVec a) (y : BitVec b),
      (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
    intro a b x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  have hG : kGolden.toNat = 11400714819323198485 := rfl
  have hG57 : (kGolden.setWidth 57).toNat = 14542565 * 2 ^ 30 + 7 * 2 ^ 27 + 122321941 := by
    rw [BitVec.toNat_setWidth]
    rfl
  have hG7 : (kGolden.extractLsb' 57 7).toNat = 79 := rfl
  have h1 : (1#3).toNat = 1 := rfl
  have h1' : (1 : BitVec 3).toNat = 1 := rfl
  have hm := M.isLt
  have hl := L.isLt
  have hh := H7.isLt
  have hd := δ.isLt
  have hd0 : δ.toNat ≠ 0 := fun h => hδ (BitVec.eq_of_toNat_eq h)

  obtain ⟨c0, t, hc0, ht, hlt⟩ : ∃ c0 t, c0 ≤ 1 ∧ t < 2 ^ 27 ∧
      L.toNat + 122321941 = c0 * 2 ^ 27 + t :=
    ⟨(L.toNat + 122321941) / 2 ^ 27, (L.toNat + 122321941) % 2 ^ 27, by omega, by omega,
      by omega⟩
  obtain ⟨s57, u, hs57, hu, hmu⟩ : ∃ s57 u, s57 ≤ 1 ∧ u < 2 ^ 27 ∧
      M.toNat + 14542565 + 1 = s57 * 2 ^ 27 + u :=
    ⟨(M.toNat + 14542565 + 1) / 2 ^ 27, (M.toNat + 14542565 + 1) % 2 ^ 27, by omega,
      by omega, by omega⟩
  have hSn : S.toNat = s57 * 2 ^ 57 + u * 2 ^ 30 + c0 * 2 ^ 27 + t := by
    rw [hS, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hG57, happ, happ,
      h1]
    omega

  have hF0 : S.toNat % 2 ^ 27 = t := by rw [hSn]; omega
  have hF27 : S.toNat / 2 ^ 27 % 2 ^ 3 = c0 := by rw [hSn]; omega
  have hF30 : S.toNat / 2 ^ 30 % 2 ^ 27 = u := by rw [hSn]; omega
  have hF57 : S.toNat / 2 ^ 57 % 2 = s57 := by rw [hSn]; omega
  have h57 : (S.getLsbD 57).toNat = s57 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, hF57]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs57 with h | h <;> subst h <;> rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hG, happ, happ, happ, happ, happ, happ, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool, h57, hG7, BitVec.toNat_add,
    BitVec.toNat_sub, h1', BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, hF0, hF27, hF30]
  omega

theorem hi_add_kGolden_split8 (x0 : u64) (δ : BitVec 3) (S : BitVec 58)
    (hpin0 : x0.extractLsb' 27 3 = 0) (hδ : δ ≠ 0)
    (hS : S = (x0.extractLsb' 30 27 ++ (1#3 ++ x0.extractLsb' 0 27)).setWidth 58 +
        (kGolden.setWidth 57).setWidth 58) :
    (x0 ^^^ v0World8 δ) + kGolden =
      (((x0.extractLsb' 57 7 ^^^ δ.setWidth 7) + kGolden.extractLsb' 57 7 +
          (BitVec.ofBool (S.getLsbD 57)).setWidth 7) ++
        (S.extractLsb' 30 27 ++ ((S.extractLsb' 27 3 + (δ - 1)) ++ S.extractLsb' 0 27))) := by
  rw [v0World8_fields x0 δ hpin0]
  exact kGolden_carry8 _ _ _ δ S hδ hS

/-- Splits `y ^^^ (y >>> 30)` for the sum `y` of `hi_add_kGolden_split8` into a base that depends
only on `S`, plus a 37-bit per-member correction shifted left by 27 onto disjoint bits. -/
theorem hi_xorshift30_split8 (S : BitVec 58) (X27 : BitVec 3) (XHi : BitVec 7) :
    (XHi ++ (S.extractLsb' 30 27 ++ (X27 ++ S.extractLsb' 0 27))) ^^^
        ((XHi ++ (S.extractLsb' 30 27 ++ (X27 ++ S.extractLsb' 0 27))) >>> 30) =
      (0#7 ++ (S.extractLsb' 34 23 ++ (0#7 ++ (S.extractLsb' 0 27 ^^^ S.extractLsb' 30 27)))) +
        ((XHi ++ (0#23 ++ ((S.extractLsb' 30 4 ++ X27) ^^^ XHi)) : BitVec 37).setWidth 64 <<<
          27) := by
  have hH : ∀ j, 7 ≤ j → XHi.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge XHi j hj
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    by_cases hA : i < 27
    · simp [hA, show i < 30 by omega, show i < 34 by omega,
        show 30 + i < 57 by omega, show 30 + i - 30 = i by omega, show i < 57 by omega]
    · by_cases hB : i < 30
      · have : i = 27 ∨ i = 28 ∨ i = 29 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      · by_cases hC : i < 34
        · have : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
        · by_cases hD : i < 57
          · simp [hA, hB, hC, hD, show ¬ i - 27 < 7 by omega,
              show i - 27 < 30 by omega, show i - 34 < 23 by omega,
              show 34 + (i - 34) = i by omega, show i - 27 < 64 by omega,
              show i - 30 < 27 by omega, show 30 + (i - 30) = i by omega,
              show ¬ 30 + i < 57 by omega, hH (30 + i - 57) (by omega)]
          · simp [hA, hD, show ¬ i - 27 < 30 by omega, show i - 27 - 30 = i - 57 by omega,
              show i - 27 < 64 by omega, show i - 57 < 7 by omega,
              show ¬ 30 + i < 57 by omega, hH (30 + i - 57) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    by_cases hA : i < 27
    · simp [hA]
    · by_cases hC : i < 34
      · simp [hA, hC, show i < 57 by omega]
      · by_cases hD : i < 57
        · simp [hA, hC, hD, show ¬ i - 27 < 7 by omega, show i - 27 < 30 by omega,
            show i - 27 < 64 by omega]
        · simp [hA, hD]

/-- Differential decomposition of `mix64 ((x0 ^^^ v0World8 δ) + kGolden)`: the first 64-bit
multiplication `BM` is shared by all `δ ≠ 0`, and each member only adds a 37-bit product on the
upper limb before running the `kMix2` tail. -/
theorem mix64_v0World8_add_kGolden_split (x0 : u64) (δ : BitVec 3) (S : BitVec 58) (BM : u64)
    (X27 : BitVec 3) (XHi : BitVec 7) (hpin0 : x0.extractLsb' 27 3 = 0) (hδ : δ ≠ 0)
    (hS : S = (x0.extractLsb' 30 27 ++ (1#3 ++ x0.extractLsb' 0 27)).setWidth 58 +
        (kGolden.setWidth 57).setWidth 58)
    (hBM : BM = (0#7 ++ (S.extractLsb' 34 23 ++
        (0#7 ++ (S.extractLsb' 0 27 ^^^ S.extractLsb' 30 27)))) * kMix1)
    (hX27 : X27 = S.extractLsb' 27 3 + (δ - 1))
    (hXHi : XHi = (x0.extractLsb' 57 7 ^^^ δ.setWidth 7) + kGolden.extractLsb' 57 7 +
        (BitVec.ofBool (S.getLsbD 57)).setWidth 7) :
    mix64 ((x0 ^^^ v0World8 δ) + kGolden) =
      (fun b : u64 => (b ^^^ (b >>> 27)) * kMix2 ^^^ ((b ^^^ (b >>> 27)) * kMix2) >>> 31)
        ((BM.extractLsb' 27 37 +
            (XHi ++ (0#23 ++ ((S.extractLsb' 30 4 ++ X27) ^^^ XHi))) * kMix1.setWidth 37) ++
          BM.extractLsb' 0 27) := by
  suffices hmul1 :
      (((x0 ^^^ v0World8 δ) + kGolden) ^^^ (((x0 ^^^ v0World8 δ) + kGolden) >>> 30)) * kMix1 =
        (BM.extractLsb' 27 37 +
            (XHi ++ (0#23 ++ ((S.extractLsb' 30 4 ++ X27) ^^^ XHi))) * kMix1.setWidth 37) ++
          BM.extractLsb' 0 27 by
    dsimp only [mix64]
    rw [hmul1]
  rw [hi_add_kGolden_split8 x0 δ S hpin0 hδ hS, ← hX27, ← hXHi, hi_xorshift30_split8 S X27 XHi,
    BitVec.add_mul, ← hBM, setWidth_shiftLeft_mul _ _ (show 27 + 37 = 64 from rfl)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_add_setWidth_shiftLeft BM _ (show 27 + 37 = 64 from rfl) i, BitVec.getLsbD_append]
  by_cases h : i < 27 <;> simp [h]

-- Exact: 3981 shared (290 + 27 + 3664)
--   + 7 * 5078 per member (15 + 7 + 35 + 7 + 1252 + 185 + 3577) = 39527
theorem synth_hi8 {n : ℕ} (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 27 3 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (⋃ δ ∈ members, wordBits fun x => mix64 ((X0 x ^^^ v0World8 δ) + kGolden)) 39527 := by

  obtain ⟨A1, hA1⟩ : ∃ A1 : (Fin n → Bool) → BitVec 58, A1 = fun x =>
      ((X0 x).extractLsb' 30 27 ++ (1#3 ++ (X0 x).extractLsb' 0 27)).setWidth 58 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → Bool) → BitVec 58,
      S = fun x => A1 x + (kGolden.setWidth 57).setWidth 58 := ⟨_, rfl⟩
  obtain ⟨Plo, hPlo⟩ : ∃ Plo : (Fin n → Bool) → BitVec 27,
      Plo = fun x => (S x).extractLsb' 0 27 ^^^ (S x).extractLsb' 30 27 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → Bool) → u64,
      P = fun x => 0#7 ++ ((S x).extractLsb' 34 23 ++ (0#7 ++ Plo x)) := ⟨_, rfl⟩
  obtain ⟨BM, hBM⟩ : ∃ BM : (Fin n → Bool) → u64, BM = fun x => P x * kMix1 := ⟨_, rfl⟩

  have sS : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits S) 290 := by
    have hA1U : wordBits A1 ⊆ wordBits X0 ∪ constBits n := by
      rw [hA1]
      exact wordBits_setWidth_subset 58 Set.subset_union_right
        (wordBits_append_subset
          (wordBits_extractLsb'_subset 30 27 Set.subset_union_right Set.subset_union_left)
          (wordBits_append_subset (wordBits_const_subset _ Set.subset_union_right)
            (wordBits_extractLsb'_subset 0 27 Set.subset_union_right Set.subset_union_left)))
    rw [hS]
    exact (synth_addWord A1 (fun _ => (kGolden.setWidth 57).setWidth 58)).mono
      (Set.union_subset (Set.union_subset hA1U (wordBits_const_subset _ Set.subset_union_right))
        Set.subset_union_right) subset_rfl (by norm_num)
  have gPlo : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 0 27) ∪
      wordBits (fun x => (S x).extractLsb' 30 27)) (wordBits Plo) 27 := by
    rw [hPlo]
    exact synth_xorWord _ _
  have sPlo := synth_step sS gPlo (Set.union_subset
    (wordBits_extractLsb'_subset 0 27 (by subset_union) (by subset_union))
    (wordBits_extractLsb'_subset 30 27 (by subset_union) (by subset_union)))
  have gBM : Synthesis gf2Interp (wordBits P ∪ constBits n) (wordBits BM) 3664 := by
    rw [hBM]
    exact synth_mul_kMix1 P
  have hPU : wordBits P ⊆ wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo) := by
    rw [hP]
    exact wordBits_append_subset (wordBits_const_subset _ (by subset_union))
      (wordBits_append_subset
        (wordBits_extractLsb'_subset 34 23 (by subset_union) (by subset_union))
        (wordBits_append_subset (wordBits_const_subset _ (by subset_union)) (by subset_union)))
  have sh := synth_step sPlo gBM (Set.union_subset hPU (by subset_union))

  have member : ∀ δ : BitVec 3, δ ≠ 0 →
      Synthesis gf2Interp (wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM))
        (wordBits fun x => mix64 ((X0 x ^^^ v0World8 δ) + kGolden)) 5078 := by
    intro δ hδ
    obtain ⟨X27, hX27⟩ : ∃ X27 : (Fin n → Bool) → BitVec 3,
        X27 = fun x => (S x).extractLsb' 27 3 + (δ - 1) := ⟨_, rfl⟩
    obtain ⟨xh, hxh⟩ : ∃ xh : (Fin n → Bool) → BitVec 7,
        xh = fun x => (X0 x).extractLsb' 57 7 ^^^ δ.setWidth 7 := ⟨_, rfl⟩
    obtain ⟨XHi, hXHi⟩ : ∃ XHi : (Fin n → Bool) → BitVec 7, XHi = fun x =>
        xh x + kGolden.extractLsb' 57 7 + (BitVec.ofBool ((S x).getLsbD 57)).setWidth 7 :=
      ⟨_, rfl⟩
    obtain ⟨AMid, hAMid⟩ : ∃ AMid : (Fin n → Bool) → BitVec 7,
        AMid = fun x => ((S x).extractLsb' 30 4 ++ X27 x) ^^^ XHi x := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : (Fin n → Bool) → BitVec 37,
        z = fun x => XHi x ++ (0#23 ++ AMid x) := ⟨_, rfl⟩
    obtain ⟨wz, hwz⟩ : ∃ wz : (Fin n → Bool) → BitVec 37,
        wz = fun x => z x * kMix1.setWidth 37 := ⟨_, rfl⟩
    obtain ⟨BTop, hBTop⟩ : ∃ BTop : (Fin n → Bool) → BitVec 37,
        BTop = fun x => (BM x).extractLsb' 27 37 + wz x := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : (Fin n → Bool) → u64,
        B = fun x => BTop x ++ (BM x).extractLsb' 0 27 := ⟨_, rfl⟩

    have hfun : (fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^
        ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31) =
        fun x => mix64 ((X0 x ^^^ v0World8 δ) + kGolden) := by
      funext x
      have hSx : S x = ((X0 x).extractLsb' 30 27 ++ (1#3 ++ (X0 x).extractLsb' 0 27)).setWidth 58 +
          (kGolden.setWidth 57).setWidth 58 := by
        subst hS hA1
        rfl
      have hBMx : BM x = (0#7 ++ ((S x).extractLsb' 34 23 ++
          (0#7 ++ ((S x).extractLsb' 0 27 ^^^ (S x).extractLsb' 30 27)))) * kMix1 := by
        subst hBM hP hPlo
        rfl
      have hX27x : X27 x = (S x).extractLsb' 27 3 + (δ - 1) := by
        subst hX27
        rfl
      have hXHix : XHi x = ((X0 x).extractLsb' 57 7 ^^^ δ.setWidth 7) + kGolden.extractLsb' 57 7 +
          (BitVec.ofBool ((S x).getLsbD 57)).setWidth 7 := by
        subst hXHi hxh
        rfl
      rw [mix64_v0World8_add_kGolden_split (X0 x) δ (S x) (BM x) (X27 x) (XHi x) (hpin x) hδ
        hSx hBMx hX27x hXHix]
      subst hB hBTop hwz hz hAMid
      rfl

    have g1 : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 27 3) ∪
        wordBits (fun _ : Fin n → Bool => δ - 1) ∪ constBits n) (wordBits X27) 15 := by
      rw [hX27]
      exact (synth_addWord _ _).mono subset_rfl subset_rfl (by norm_num)
    have g2 : Synthesis gf2Interp (wordBits (fun x => (X0 x).extractLsb' 57 7) ∪ constBits n)
        (wordBits xh) 7 := by
      rw [hxh]
      exact synth_xorConstWord _ _
    have g3 : Synthesis gf2Interp (wordBits xh ∪
        wordBits (fun _ : Fin n → Bool => kGolden.extractLsb' 57 7) ∪
        {fun x => (S x).getLsbD 57}) (wordBits XHi) 35 := by
      rw [hXHi]
      exact (synth_adc xh (fun _ => kGolden.extractLsb' 57 7) (fun x => (S x).getLsbD 57)).mono
        subset_rfl subset_rfl (by norm_num)
    have g4 : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 30 4 ++ X27 x) ∪
        wordBits XHi) (wordBits AMid) 7 := by
      rw [hAMid]
      exact synth_xorWord (fun x => (S x).extractLsb' 30 4 ++ X27 x) XHi
    have g5 : Synthesis gf2Interp (wordBits z ∪ constBits n) (wordBits wz) 1252 := by
      rw [hwz]
      exact (synth_mulConst z (kMix1.setWidth 37) 0 3 [11, 16, 18, 24, 29, 32, 36]
        [6, 9, 13, 21, 26, 34] (by decide)).mono subset_rfl subset_rfl
        (by norm_num [shiftSumCost])
    have g6 : Synthesis gf2Interp (wordBits (fun x => (BM x).extractLsb' 27 37) ∪ wordBits wz ∪
        constBits n) (wordBits BTop) 185 := by
      rw [hBTop]
      exact (synth_addWord _ _).mono subset_rfl subset_rfl (by norm_num)
    have g7 := synth_mix64Tail B
    rw [hfun] at g7

    have hcS : constBits n ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) := by subset_union
    have hX0S : wordBits X0 ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) := by subset_union
    have hSS : wordBits S ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) := by subset_union
    have hBMS : wordBits BM ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) := by subset_union
    generalize wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) = Src
      at hcS hX0S hSS hBMS ⊢
    have c1 : Synthesis gf2Interp Src (wordBits X27) 15 :=
      g1.mono (Set.union_subset (Set.union_subset
        (wordBits_extractLsb'_subset 27 3 hcS hSS) (wordBits_const_subset _ hcS)) hcS)
        subset_rfl le_rfl
    have c2 := synth_step c1 g2 (Set.union_subset
      (wordBits_extractLsb'_subset 57 7 (hcS.trans Set.subset_union_left)
        (hX0S.trans Set.subset_union_left))
      (hcS.trans Set.subset_union_left))
    have c3 := synth_step c2 g3 (Set.union_subset (Set.union_subset (by subset_union)
      (wordBits_const_subset _ (hcS.trans Set.subset_union_left)))
      (Set.singleton_subset_iff.mpr ((hSS.trans Set.subset_union_left) ⟨⟨57, by norm_num⟩, rfl⟩)))
    have c4 := synth_step c3 g4 (Set.union_subset
      (wordBits_append_subset
        (wordBits_extractLsb'_subset 30 4 (hcS.trans Set.subset_union_left)
          (hSS.trans Set.subset_union_left))
        (by subset_union))
      (by subset_union))
    have hzU : wordBits z ⊆ Src ∪ (wordBits X27 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid) := by
      rw [hz]
      exact wordBits_append_subset (by subset_union)
        (wordBits_append_subset (wordBits_const_subset _ (hcS.trans Set.subset_union_left))
          (by subset_union))
    have c5 := synth_step c4 g5 (Set.union_subset hzU (hcS.trans Set.subset_union_left))
    have c6 := synth_step c5 g6 (Set.union_subset (Set.union_subset
      (wordBits_extractLsb'_subset 27 37 (hcS.trans Set.subset_union_left)
        (hBMS.trans Set.subset_union_left))
      (by subset_union)) (hcS.trans Set.subset_union_left))
    have hBU : wordBits B ⊆ Src ∪ (wordBits X27 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid ∪
        wordBits wz ∪ wordBits BTop) := by
      rw [hB]
      exact wordBits_append_subset (by subset_union)
        (wordBits_extractLsb'_subset 0 27 (hcS.trans Set.subset_union_left)
          (hBMS.trans Set.subset_union_left))
    have c7 := synth_step c6 g7 (Set.union_subset hBU (hcS.trans Set.subset_union_left))
    exact c7.mono subset_rfl Set.subset_union_right (by norm_num)

  exact (sh.trans (synth_members _ member)).mono subset_rfl subset_rfl (by norm_num)

/-! ## 4. Cosets of eight and the `NoQuadruple` covering

The 59 unknown world bits `5..63` (target bits `0..58`) split into `2 ^ 56` cosets of eight:
`v0Target8 δ` is `v0World8 δ` seen in target coordinates. Under `NoQuadruple`, at most three
members of any coset match the observed `decorationSeed`. The circuit tests the seven members
`δ ≠ 0`, and a selector `t < 3` picks the `t`-th match, defaulting to the representative `δ = 0`.
This covers every world with `3 * 2 ^ 56` guesses.
-/

/-- The coset offset in target coordinates (world bits `5..63`): `δ` at bits `22..24` and
`52..54`. -/
def v0Target8 (δ : BitVec 3) : BitVec 59 :=
  0#4 ++ (δ ++ (0#27 ++ (δ ++ 0#22)))

/-- The representative of coset `c` splices `0b110` into target bits `22..24` (world bits
`27..29`). This matches `kSilver[27..29] = 0b110`, so the SplitMix input `x0` of the
representative has `x0[27..29] = 0`, as `synth_hi8` requires. -/
def cosetRep8 (c : BitVec 56) : BitVec 59 :=
  c.extractLsb' 22 34 ++ (6#3 ++ c.extractLsb' 0 22)

def candidate8 (c : BitVec 56) (δ : BitVec 3) : BitVec 59 :=
  cosetRep8 c ^^^ v0Target8 δ

/-- Bit `i` of the coset representative: the coset bits, with `0, 1, 1` spliced in at
`22..24`. -/
theorem cosetRep8_getLsbD (c : BitVec 56) {i : ℕ} (hi : i < 59) :
    (cosetRep8 c).getLsbD i =
      if i < 22 then c.getLsbD i else if i < 25 then decide (i ≠ 22) else c.getLsbD (i - 3) := by
  simp only [cosetRep8, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h22 : i < 22
  · simp [h22, show i < 25 by omega]
  · by_cases h25 : i < 25
    · obtain rfl | rfl | rfl : i = 22 ∨ i = 23 ∨ i = 24 := by omega
      all_goals simp +decide
    · simp [h22, h25, show i - 25 < 34 by omega, show 22 + (i - 25) = i - 3 by omega]

/-- Bit `i` of the coset offset: `δ` at `22..24` and again at `52..54`, zero elsewhere. -/
theorem v0Target8_getLsbD (δ : BitVec 3) {i : ℕ} (hi : i < 59) :
    (v0Target8 δ).getLsbD i =
      if 22 ≤ i ∧ i < 25 then δ.getLsbD (i - 22)
      else if 52 ≤ i ∧ i < 55 then δ.getLsbD (i - 52) else false := by
  simp only [v0Target8, BitVec.getLsbD_append, BitVec.getLsbD_zero]
  by_cases h22 : i < 22
  · simp [h22, show i < 25 by omega, show i < 52 by omega, show i < 55 by omega]
  · by_cases h25 : i < 25
    · simp [h22, h25, show i < 52 by omega, show i < 55 by omega]
    · by_cases h52 : i < 52
      · simp [h25, h52, show i < 55 by omega]
      · by_cases h55 : i < 55
        · simp [h25, h52, h55, show 52 ≤ i by omega]
        · simp [h25, h55]

/-- `v0World8 δ` is `v0Target8 δ` moved up to world bits. -/
theorem v0World8_eq_shiftLeft (δ : BitVec 3) : v0World8 δ = (v0Target8 δ).setWidth 64 <<< 5 := by
  revert δ
  decide

/-- XORing target bits moves `worldOfGen` by the same bits shifted up to world bits `5..63`; the
low five observation bits are untouched. -/
theorem worldOfGen_xor (X Z o : u64) (x y : BitVec 59) :
    worldOfGen X Z o (x ^^^ y) = worldOfGen X Z o x ^^^ (y.setWidth 64 <<< 5) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h5 : i < 5
  · rw [BitVec.getLsbD_xor, worldOfGen_getLsbD_low X Z _ _ h5, worldOfGen_getLsbD_low X Z _ _ h5]
    simp [h5]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 5 + j := ⟨i - 5, by omega⟩
    rw [BitVec.getLsbD_xor, worldOfGen_getLsbD_high X Z _ _ (by omega),
      worldOfGen_getLsbD_high X Z _ _ (by omega)]
    simp [hi, show j < 59 by omega]

theorem worldOfGen_candidate8 (X Z o : u64) (c : BitVec 56) (δ : BitVec 3) :
    worldOfGen X Z o (candidate8 c δ) = worldOfGen X Z o (cosetRep8 c) ^^^ v0World8 δ := by
  rw [candidate8, worldOfGen_xor, v0World8_eq_shiftLeft]

theorem cosetRep8_x0_pinned (X Z o : u64) (c : BitVec 56) :
    (worldOfGen X Z o (cosetRep8 c) ^^^ kSilver).extractLsb' 27 3 = 0 := by
  have hk : ∀ i, i < 3 → kSilver.getLsbD (27 + i) = (6#3).getLsbD i := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  rw [show 27 + i = 5 + (22 + i) by omega, worldOfGen_getLsbD_high X Z _ _ (by omega),
    show 5 + (22 + i) = 27 + i by omega, hk i hi, cosetRep8_getLsbD _ (by omega)]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals simp +decide

theorem consistent_candidate8_eq (X Z o : u64) (c : BitVec 56) (δ : BitVec 3) :
    (decorationSeed (worldOfGen X Z o (candidate8 c δ)) X Z == o) =
      (multGenHi59 X Z (mix64 (worldOfGen X Z o (cosetRep8 c) ^^^ kSilver ^^^ v0World8 δ))
          (mix64 ((worldOfGen X Z o (cosetRep8 c) ^^^ kSilver ^^^ v0World8 δ) + kGolden)) ==
        (candidate8 c δ ^^^ o.extractLsb' 5 59)) := by
  have hx : worldOfGen X Z o (candidate8 c δ) ^^^ kSilver =
      worldOfGen X Z o (cosetRep8 c) ^^^ kSilver ^^^ v0World8 δ := by
    rw [worldOfGen_candidate8, BitVec.xor_assoc, BitVec.xor_comm (v0World8 δ), ← BitVec.xor_assoc]
  rw [decorationSeed_worldOfGen_beq]
  simp only [xSetSeed, hx]

/--
No four worlds of one 8-member coset give the same `decorationSeed`. The list holds the eight
masks `v0World8 δ`. For a fixed chunk this is a statement about `2 ^ 64` worlds that the circuit
cannot check. Heuristically, each of the seven nonzero masks collides with probability about
`2 ^ -59`, so four colliding members are very unlikely.
-/
@[expose] public def NoQuadruple (X Z : u64) : Prop :=
  ∀ w : u64,
    (([0, 0x0200000008000000, 0x0400000010000000, 0x0600000018000000, 0x0800000020000000,
        0x0a00000028000000, 0x0c00000030000000, 0x0e00000038000000] : List u64).filter
      fun m => decorationSeed (w ^^^ m) X Z == decorationSeed w X Z).length ≤ 3

/-- All eight coset offsets, with the representative's offset `0` first. -/
def cosetOffsets : List (BitVec 3) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- The seven offsets the circuit tests. -/
def testedOffsets : List (BitVec 3) := [1, 2, 3, 4, 5, 6, 7]

theorem mem_testedOffsets_iff (δ : BitVec 3) : δ ∈ testedOffsets ↔ δ ≠ 0 := by
  revert δ
  decide

/-- Selector value `t` picks the `t`-th tested offset that `m` marks; if there is none (fewer
than `t + 1` marks, or `t = 3`), it falls back to the representative's offset `0`. -/
def pick7 (m : BitVec 3 → Bool) (t : BitVec 2) : BitVec 3 :=
  ((testedOffsets.filter m).take 3).getD t.toNat 0

def threeOfEightGen (X Z o : u64) (c : BitVec 56) (t : BitVec 2) : BitVec 59 :=
  let m (δ : BitVec 3) : Bool := decorationSeed (worldOfGen X Z o (candidate8 c δ)) X Z == o
  candidate8 c (pick7 m t)

/-- Every target is a member of some coset: take bits `22..24` as the offset from the
representative and drop them from the coset index. -/
theorem candidate8_surj (T : BitVec 59) :
    ∃ (c : BitVec 56) (δ : BitVec 3), candidate8 c δ = T := by
  obtain ⟨δ, hδ⟩ : ∃ δ : BitVec 3, δ = T.extractLsb' 22 3 ^^^ 6#3 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : BitVec 59, U = T ^^^ v0Target8 δ := ⟨_, rfl⟩
  refine ⟨U.extractLsb' 25 34 ++ U.extractLsb' 0 22, δ, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hUi : U.getLsbD i = (T.getLsbD i ^^ (v0Target8 δ).getLsbD i) := by
    rw [hU, BitVec.getLsbD_xor]
  rw [candidate8, BitVec.getLsbD_xor, cosetRep8_getLsbD _ hi]
  by_cases h22 : i < 22
  · simp only [h22, ↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', decide_true,
      Bool.true_and, Nat.zero_add, hUi, v0Target8_getLsbD δ hi, show ¬ 22 ≤ i by omega,
      show ¬ 52 ≤ i by omega, false_and, Bool.xor_false]
  · by_cases h25 : i < 25
    · -- The representative has `0b110` here, and `δ` adds `T[22..24] ^^^ 0b110`.
      rw [v0Target8_getLsbD δ hi, hδ]
      obtain rfl | rfl | rfl : i = 22 ∨ i = 23 ∨ i = 24 := by omega
      all_goals simp +decide
    · simp only [h22, h25, ↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        show ¬ i - 3 < 22 by omega, show i - 3 - 22 < 34 by omega, decide_true, Bool.true_and,
        show 25 + (i - 3 - 22) = i by omega, hUi]
      generalize T.getLsbD i = a
      generalize (v0Target8 δ).getLsbD i = b
      cases a <;> cases b <;> rfl

/-- `v0World8` is linear: the bits of `δ` land on the disjoint positions `27..29` and
`57..59`. -/
theorem v0World8_xor (a b : BitVec 3) : v0World8 (a ^^^ b) = v0World8 a ^^^ v0World8 b := by
  revert a b
  decide

/--
The selector reaches the true member `δs` whenever at most three members of its coset are
consistent. Here `a k` says whether the member at offset `k` from `δs` is consistent, so `a 0`
holds. If `δs = 0` is the representative, the at most two other consistent members leave the
third selector value on the fallback `0`. Otherwise `δs` is among at most three marked tested
offsets, and its position in that list is the selector value.
-/
theorem pick7_covers_xor (δs : BitVec 3) (a : BitVec 3 → Bool) (ha0 : a 0 = true)
    (hlen : (cosetOffsets.filter a).length ≤ 3) :
    ∃ t : BitVec 2, t.toNat < 3 ∧ pick7 (fun δ => a (δs ^^^ δ)) t = δs := by
  -- Moving every offset by `δs` permutes the coset, so seen from `δs` there are still at most
  -- three consistent members.
  have hperm : (cosetOffsets.map (δs ^^^ ·)).Perm cosetOffsets := by
    revert δs
    decide
  have hcount : (cosetOffsets.filter fun δ => a (δs ^^^ δ)).length ≤ 3 := by
    have h := (hperm.filter a).length_eq
    rw [List.filter_map, List.length_map] at h
    exact h ▸ hlen
  have hsplit : (cosetOffsets.filter fun δ => a (δs ^^^ δ)).length =
      (if a δs then 1 else 0) + (testedOffsets.filter fun δ => a (δs ^^^ δ)).length := by
    rw [show cosetOffsets = 0 :: testedOffsets from rfl, List.filter_cons,
      show δs ^^^ (0 : BitVec 3) = δs from BitVec.xor_zero]
    split <;> simp [Nat.add_comm]
  by_cases hδs : δs = 0
  · -- The representative itself: the third selector value falls back to `0`.
    subst hδs
    refine ⟨2, by decide, ?_⟩
    have hL : ((testedOffsets.filter fun δ => a (0 ^^^ δ)).take 3).length ≤ 2 := by
      rw [List.length_take]
      simp only [ha0, ite_true] at hsplit
      omega
    rw [pick7, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hL)]
    rfl
  · -- A tested member: its position among the consistent tested members.
    have hmem : δs ∈ testedOffsets.filter fun δ => a (δs ^^^ δ) :=
      List.mem_filter.mpr ⟨(mem_testedOffsets_iff δs).mpr hδs, by simpa using ha0⟩
    have hL3 : (testedOffsets.filter fun δ => a (δs ^^^ δ)).length ≤ 3 := by omega
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    have hk3 : k < 3 := hk.trans_le hL3
    refine ⟨BitVec.ofNat 2 k, by simp; omega, ?_⟩
    rw [pick7, List.take_of_length_le hL3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact hget

theorem threeOfEightGen_covers (X Z : u64) (hq : NoQuadruple X Z) :
    ∀ w : u64, ∃ (c : BitVec 56) (t : BitVec 2), t.toNat < 3 ∧
      threeOfEightGen X Z (decorationSeed w X Z) c t = w.extractLsb' 5 59 := by
  intro w
  obtain ⟨c, δs, hc⟩ := candidate8_surj (w.extractLsb' 5 59)
  -- The world behind member `δ` of the coset is `w` moved by `v0World8 (δs ^^^ δ)`.
  have hworld : ∀ δ, worldOfGen X Z (decorationSeed w X Z) (candidate8 c δ) =
      w ^^^ v0World8 (δs ^^^ δ) := by
    intro δ
    have hw := worldOfGen_decorationSeed X Z w
    rw [← hc, worldOfGen_candidate8] at hw
    rw [worldOfGen_candidate8]
    generalize worldOfGen X Z (decorationSeed w X Z) (cosetRep8 c) = W0 at hw ⊢
    rw [← hw, v0World8_xor, BitVec.xor_assoc, ← BitVec.xor_assoc (v0World8 δs),
      BitVec.xor_self, BitVec.zero_xor]
  set a : BitVec 3 → Bool :=
    fun k => decorationSeed (w ^^^ v0World8 k) X Z == decorationSeed w X Z with ha
  have ha0 : a 0 = true := by
    have h0 : v0World8 0#3 = 0#64 := by decide
    simp [ha, h0]
  have hlen : (cosetOffsets.filter a).length ≤ 3 := by
    have h := hq w
    have hmasks : ([0, 0x0200000008000000, 0x0400000010000000, 0x0600000018000000,
        0x0800000020000000, 0x0a00000028000000, 0x0c00000030000000, 0x0e00000038000000] :
          List u64) = cosetOffsets.map v0World8 := by decide
    rwa [hmasks, List.filter_map, List.length_map] at h
  obtain ⟨t, ht, hpick⟩ := pick7_covers_xor δs a ha0 hlen
  refine ⟨c, t, ht, ?_⟩
  simp only [threeOfEightGen, hworld]
  rw [hpick, hc]

/-! ## 5. The selector circuit

`pick7` is computed by a scan over the tested offsets that keeps a one-hot countdown
`u0, u1, u2`: `uk` means that `k` more consistent members are skipped before the one to output.
Each step costs 12 gates: one for "output this member", eight to move the countdown, and three to
XOR the member's offset into the result. Splicing the chosen offset into the coset bits then takes
five more gates.
-/

/-- The countdown scan behind `pick7`. A consistent member outputs its offset when the countdown
is at zero, and every consistent member moves the countdown down by one. -/
def pickScan (m : BitVec 3 → Bool) : List (BitVec 3) → Bool → Bool → Bool → BitVec 3
  | [], _, _, _ => 0
  | δ :: rest, u0, u1, u2 =>
    (if m δ && u0 then δ else 0) ^^^
      pickScan m rest (u0 ^^ (m δ && (u1 ^^ u0))) (u1 ^^ (m δ && (u2 ^^ u1))) (u2 ^^ (m δ && u2))

/-- The scan started at `t` (one-hot; all zero for `t = 3`) computes `pick7`. Both sides only
depend on the seven marks `m 1, …, m 7`, so this is a finite check. -/
theorem pick7_eq_pickScan (m : BitVec 3 → Bool) (t : BitVec 2) :
    pick7 m t = pickScan m testedOffsets (t == 0) (t == 1) (t == 2) := by
  simp only [pick7, pickScan, testedOffsets, List.filter]
  generalize m 1 = b1
  generalize m 2 = b2
  generalize m 3 = b3
  generalize m 4 = b4
  generalize m 5 = b5
  generalize m 6 = b6
  generalize m 7 = b7
  revert t b1 b2 b3 b4 b5 b6 b7
  decide

/-- The word `if s then K else 0` only needs the bit `s` and the constants. -/
theorem wordBits_ite_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {s : (Fin n → Bool) → Bool} (K : BitVec w) (hs : s ∈ U) (hc : constBits n ⊆ U) :
    wordBits (fun x => if s x then K else 0) ⊆ U := by
  have hbit : ∀ (b : Bool) (i : ℕ), (if b then K else 0).getLsbD i = (b && K.getLsbD i) := by
    intro b i
    cases b <;> simp
  rintro _ ⟨i, rfl⟩
  cases hK : K.getLsbD i
  · exact hc (Or.inl (funext fun x => by simp only [hbit, hK, Bool.and_false]))
  · convert hs using 1
    funext x
    simp only [hbit, hK, Bool.and_true]

-- Exact: 12 per step (1 + 3 + 3 + 2 for the countdown, 3 for the XOR)
theorem synth_pickScan {n : ℕ} (m : BitVec 3 → (Fin n → Bool) → Bool) (L : List (BitVec 3)) :
    ∀ (S : Set ((Fin n → Bool) → Bool)) (u0 u1 u2 : (Fin n → Bool) → Bool),
      constBits n ⊆ S → (∀ δ ∈ L, m δ ∈ S) → u0 ∈ S → u1 ∈ S → u2 ∈ S →
      Synthesis gf2Interp S
        (wordBits fun x => pickScan (fun δ => m δ x) L (u0 x) (u1 x) (u2 x)) (12 * L.length) := by
  induction L with
  | nil =>
    intro S u0 u1 u2 hc _ _ _ _
    exact Synthesis.of_subset (wordBits_const_subset (0 : BitVec 3) hc)
  | cons δ rest ih =>
    intro S u0 u1 u2 hc hm h0 h1 h2
    have Lm := Synthesis.of_mem (I := gf2Interp) (hm δ List.mem_cons_self)
    have L0 := Synthesis.of_mem (I := gf2Interp) h0
    have L1 := Synthesis.of_mem (I := gf2Interp) h1
    have L2 := Synthesis.of_mem (I := gf2Interp) h2
    -- The output bit of this member and the next countdown state.
    have step := (((synth_and Lm L0).union (synth_xor L0 (synth_and Lm (synth_xor L1 L0)))).union
      (synth_xor L1 (synth_and Lm (synth_xor L2 L1)))).union (synth_xor L2 (synth_and Lm L2))
    have hrest := ih (S ∪ ({fun x => m δ x && u0 x} ∪ {fun x => u0 x ^^ (m δ x && (u1 x ^^ u0 x))} ∪
        {fun x => u1 x ^^ (m δ x && (u2 x ^^ u1 x))} ∪ {fun x => u2 x ^^ (m δ x && u2 x)}))
      (fun x => u0 x ^^ (m δ x && (u1 x ^^ u0 x))) (fun x => u1 x ^^ (m δ x && (u2 x ^^ u1 x)))
      (fun x => u2 x ^^ (m δ x && u2 x)) (hc.trans Set.subset_union_left)
      (fun δ' hδ' => Or.inl (hm δ' (List.mem_cons_of_mem δ hδ')))
      (by simp) (by simp) (by simp)
    have c2 := step.comp hrest
    have hsel : wordBits (fun x => if m δ x && u0 x then δ else 0) ⊆ S ∪
        ({fun x => m δ x && u0 x} ∪ {fun x => u0 x ^^ (m δ x && (u1 x ^^ u0 x))} ∪
          {fun x => u1 x ^^ (m δ x && (u2 x ^^ u1 x))} ∪ {fun x => u2 x ^^ (m δ x && u2 x)} ∪
          wordBits fun x => pickScan (fun δ => m δ x) rest (u0 x ^^ (m δ x && (u1 x ^^ u0 x)))
            (u1 x ^^ (m δ x && (u2 x ^^ u1 x))) (u2 x ^^ (m δ x && u2 x))) :=
      wordBits_ite_subset δ (by simp) (hc.trans Set.subset_union_left)
    have c3 := synth_step c2 (synth_xorWord (fun x => if m δ x && u0 x then δ else 0)
      fun x => pickScan (fun δ => m δ x) rest (u0 x ^^ (m δ x && (u1 x ^^ u0 x)))
        (u1 x ^^ (m δ x && (u2 x ^^ u1 x))) (u2 x ^^ (m δ x && u2 x)))
      (Set.union_subset hsel (by subset_union))
    refine c3.mono subset_rfl Set.subset_union_right ?_
    simp only [List.length_cons]
    omega

/-- The selected member is a wiring of the coset bits and the two constants. -/
theorem wordBits_cosetRep8_subset {n : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {C : (Fin n → Bool) → BitVec 56} (hC : wordBits C ⊆ U) (hc : constBits n ⊆ U) :
    wordBits (fun x => cosetRep8 (C x)) ⊆ U :=
  wordBits_append_subset (wordBits_extractLsb'_subset 22 34 hc hC)
    (wordBits_append_subset (wordBits_const_subset _ hc) (wordBits_extractLsb'_subset 0 22 hc hC))

/--
Only six bits of a member depend on its offset: bits `22..24`, where the representative holds the
constant `6`, and bits `52..54`. The other 53 bits are coset bits, so the selected member costs
five gates once its offset is known: three XORs at bits `52..54`, and two at bits `23..24` (the
constant there is `0b11`; bit 22 is the offset bit itself).
-/
theorem candidate8_eq_splice (c : BitVec 56) (δ : BitVec 3) :
    candidate8 c δ = c.extractLsb' 52 4 ++ ((c.extractLsb' 49 3 ^^^ δ) ++ (c.extractLsb' 22 27 ++
      (((δ.extractLsb' 1 2 ^^^ 3#2) ++ δ.extractLsb' 0 1) ++ c.extractLsb' 0 22))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [candidate8, BitVec.getLsbD_xor, cosetRep8_getLsbD c hi, v0Target8_getLsbD δ hi]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb']
  by_cases h22 : i < 22
  · simp [h22, show i < 25 by omega, show i < 52 by omega, show i < 55 by omega,
      show ¬ 22 ≤ i by omega, show ¬ 52 ≤ i by omega]
  by_cases h25 : i < 25
  · obtain rfl | rfl | rfl : i = 22 ∨ i = 23 ∨ i = 24 := by omega
    all_goals simp +decide
  obtain ⟨k, rfl⟩ : ∃ k, i = 25 + k := ⟨i - 25, by omega⟩
  by_cases h52 : k < 27
  · simp [h22, h25, h52, show 25 + k < 55 by omega, show ¬ 52 ≤ 25 + k by omega,
      show 25 + k - 3 = 22 + k by omega]
  by_cases h55 : k < 30
  · simp [h22, h25, h52, show 25 + k < 55 by omega, show 52 ≤ 25 + k by omega,
      show 25 + k - 3 = 49 + (k - 27) by omega, show 25 + k - 52 = k - 27 by omega,
      show k - 27 < 3 by omega]
  · simp [h22, h25, show ¬ 25 + k < 55 by omega, show 25 + k - 3 = 52 + (k - 30) by omega,
      show 25 + k - 55 = k - 30 by omega, show k - 30 < 4 by omega]

-- Exact: 7 (one-hot selector) + 7 * 12 (scan) + 5 (splice) = 96
theorem synth_pickOut8 {n : ℕ} (C : (Fin n → Bool) → BitVec 56) (T : (Fin n → Bool) → BitVec 2)
    (m : BitVec 3 → (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ((⋃ δ ∈ members, {m δ}) ∪ wordBits T ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate8 (C x) (pick7 (fun δ => m δ x) (T x))) 96 := by
  set S : Set ((Fin n → Bool) → Bool) :=
    (⋃ δ ∈ members, {m δ}) ∪ wordBits T ∪ wordBits C ∪ constBits n with hS
  have hc : constBits n ⊆ S := Set.subset_union_right
  have htrue : (fun _ : Fin n → Bool => true) ∈ S := hc (Or.inr rfl)
  have hT : wordBits T ⊆ S := fun _ hf => Or.inl (Or.inl (Or.inr hf))
  have hC : wordBits C ⊆ S := fun _ hf => Or.inl (Or.inr hf)
  have hm : ∀ δ ∈ testedOffsets, m δ ∈ S := fun δ hδ => Or.inl (Or.inl (Or.inl
    (Set.mem_iUnion₂.mpr ⟨δ, mem_members ((mem_testedOffsets_iff δ).mp hδ), rfl⟩)))
  have L0 := Synthesis.of_mem (I := gf2Interp) (hT ⟨0, rfl⟩)
  have L1 := Synthesis.of_mem (I := gf2Interp) (hT ⟨1, rfl⟩)
  have LT := Synthesis.of_mem (I := gf2Interp) htrue

  -- One-hot decoding of the selector value.
  have h0 : ∀ t : BitVec 2, (t == 0) = ((t.getLsbD 0 ^^ true) && (t.getLsbD 1 ^^ true)) := by
    decide
  have h1 : ∀ t : BitVec 2, (t == 1) = (t.getLsbD 0 && (t.getLsbD 1 ^^ true)) := by decide
  have h2 : ∀ t : BitVec 2, (t == 2) = ((t.getLsbD 0 ^^ true) && t.getLsbD 1) := by decide
  have E0 : Synthesis gf2Interp S {fun x => T x == 0} 3 := by
    refine (synth_and (synth_xor L0 LT) (synth_xor L1 LT)).mono subset_rfl ?_ le_rfl
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => h0 (T x))
  have E1 : Synthesis gf2Interp S {fun x => T x == 1} 2 := by
    refine (synth_and L0 (synth_xor L1 LT)).mono subset_rfl ?_ le_rfl
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => h1 (T x))
  have E2 : Synthesis gf2Interp S {fun x => T x == 2} 2 := by
    refine (synth_and (synth_xor L0 LT) L1).mono subset_rfl ?_ le_rfl
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => h2 (T x))

  -- The scan, rewritten to `pick7`.
  have scan := synth_pickScan m testedOffsets
    (S ∪ ({fun x => T x == 0} ∪ {fun x => T x == 1} ∪ {fun x => T x == 2}))
    (fun x => T x == 0) (fun x => T x == 1) (fun x => T x == 2) (hc.trans Set.subset_union_left)
    (fun δ hδ => Or.inl (hm δ hδ)) (by simp) (by simp) (by simp)
  have c2 := ((E0.union E1).union E2).comp scan
  have hpick : (fun x => pickScan (fun δ => m δ x) testedOffsets (T x == 0) (T x == 1) (T x == 2)) =
      fun x => pick7 (fun δ => m δ x) (T x) :=
    funext fun x => (pick7_eq_pickScan _ _).symm
  rw [hpick] at c2

  -- The selected member: splice the offset into the coset bits (`candidate8_eq_splice`).
  obtain ⟨D, hD⟩ : ∃ D : (Fin n → Bool) → BitVec 3,
      D = fun x => pick7 (fun δ => m δ x) (T x) := ⟨_, rfl⟩
  rw [← hD] at c2
  have hcS : ∀ X, constBits n ⊆ S ∪ X := fun _ => hc.trans Set.subset_union_left
  have hCS : ∀ X, wordBits C ⊆ S ∪ X := fun _ => hC.trans Set.subset_union_left
  have c3 := synth_step c2 (synth_xorWord (fun x => (C x).extractLsb' 49 3) D)
    (Set.union_subset (wordBits_extractLsb'_subset 49 3 (hcS _) (hCS _)) (by subset_union))
  have c4 := synth_step c3 (synth_xorConstWord (fun x => (D x).extractLsb' 1 2) 3#2)
    (Set.union_subset (wordBits_extractLsb'_subset 1 2 (hcS _) (by subset_union)) (hcS _))
  refine (synth_step c4 (Synthesis.of_subset ?_) subset_rfl).mono subset_rfl
    Set.subset_union_right (by simp [testedOffsets])
  rw [show (fun x => candidate8 (C x) (pick7 (fun δ => m δ x) (T x))) = fun x =>
      (C x).extractLsb' 52 4 ++ (((C x).extractLsb' 49 3 ^^^ D x) ++ ((C x).extractLsb' 22 27 ++
        ((((D x).extractLsb' 1 2 ^^^ 3#2) ++ (D x).extractLsb' 0 1) ++ (C x).extractLsb' 0 22)))
    from funext fun x => hD ▸ candidate8_eq_splice _ _]
  refine wordBits_append_subset (wordBits_extractLsb'_subset 52 4 (hcS _) (hCS _))
    (wordBits_append_subset (by subset_union) (wordBits_append_subset
      (wordBits_extractLsb'_subset 22 27 (hcS _) (hCS _))
      (wordBits_append_subset (wordBits_append_subset (by subset_union)
        (wordBits_extractLsb'_subset 0 1 (hcS _) (by subset_union)))
        (wordBits_extractLsb'_subset 0 22 (hcS _) (hCS _)))))

/-! ## 6. Guess wiring and the main theorem

A guess is `g = 3 c + t` with `rs = [2 ^ 56, 3]`: 56 wires carry the coset index `c` and two
wires carry the selector `t < 3`.
-/

abbrev nIn8 : ℕ := 64 + digitWidth [2 ^ 56, 3]

theorem digitWidth_three : digitWidth [3] = 2 := by decide

def obsOf8 (x : Fin nIn8 → Bool) : u64 :=
  BitVec.ofFnLE fun i : Fin 64 => x (Fin.castAdd (digitWidth [2 ^ 56, 3]) i)

def cosetOf8 (x : Fin nIn8 → Bool) : BitVec 56 :=
  BitVec.ofFnLE fun i : Fin 56 =>
    x (Fin.natAdd 64 (Fin.castAdd (digitWidth [3])
      (Fin.cast (Nat.clog_pow 2 56 Nat.one_lt_two).symm i)))

def selOf8 (x : Fin nIn8 → Bool) : BitVec 2 :=
  BitVec.ofFnLE fun j : Fin 2 =>
    x (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 56)) (Fin.cast digitWidth_three.symm j)))

theorem obsOf8_inputWires (o : u64) (g : Fin [2 ^ 56, 3].prod) :
    obsOf8 (inputWires [2 ^ 56, 3] o g) = o := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [obsOf8, BitVec.getLsbD_ofFnLE, hi, dite_true]
  exact inputWires_castAdd [2 ^ 56, 3] o g ⟨i, hi⟩

def guessCoset8 (g : Fin [2 ^ 56, 3].prod) : BitVec 56 :=
  BitVec.ofNat 56 (g.val / 3)

def guessSel8 (g : Fin [2 ^ 56, 3].prod) : BitVec 2 :=
  BitVec.ofNat 2 (g.val % 3)

/-- The first 56 guess wires carry the coset index, bit by bit. -/
theorem inputWires_guessCoset8 (o : u64) (g : Fin [2 ^ 56, 3].prod)
    (i : Fin (Nat.clog 2 (2 ^ 56))) :
    inputWires [2 ^ 56, 3] o g (Fin.natAdd 64 (Fin.castAdd (digitWidth [3]) i)) =
      (guessCoset8 g).getLsbD i := by
  have hi : (i : ℕ) < 56 := by
    have := i.isLt
    have h56 : Nat.clog 2 (2 ^ 56) = 56 := Nat.clog_pow 2 56 (by norm_num)
    omega
  refine (inputWires_natAdd [2 ^ 56, 3] o g _).trans ?_
  refine (digitBits_cons_castAdd _ _ g i).trans ?_
  simp only [guessCoset8, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rfl

/-- The last two guess wires carry the selector. -/
theorem inputWires_guessSel8 (o : u64) (g : Fin [2 ^ 56, 3].prod) (j : Fin (digitWidth [3])) :
    inputWires [2 ^ 56, 3] o g (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 56)) j)) =
      (guessSel8 g).getLsbD j := by
  have hj : (j : ℕ) < 2 := digitWidth_three ▸ j.isLt
  refine (inputWires_natAdd [2 ^ 56, 3] o g _).trans ?_
  refine (digitBits_cons_natAdd _ _ g j).trans ?_
  rw [digitBits_singleton]
  show (g.val % 3).testBit j = (BitVec.ofNat 2 (g.val % 3)).getLsbD j
  rw [BitVec.getLsbD_ofNat]
  simp [hj]

theorem exists_guess8 (o : u64) (c : BitVec 56) (t : BitVec 2) (ht : t.toNat < 3) :
    ∃ g : Fin [2 ^ 56, 3].prod,
      cosetOf8 (inputWires [2 ^ 56, 3] o g) = c ∧
      selOf8 (inputWires [2 ^ 56, 3] o g) = t := by
  have hc := c.isLt
  let g : Fin [2 ^ 56, 3].prod := ⟨3 * c.toNat + t.toNat, by simp [List.prod]; omega⟩
  have hgc : guessCoset8 g = c := by
    apply BitVec.eq_of_toNat_eq
    simp only [g, guessCoset8, BitVec.toNat_ofNat]
    omega
  have hgs : guessSel8 g = t := by
    apply BitVec.eq_of_toNat_eq
    simp only [g, guessSel8, BitVec.toNat_ofNat]
    omega
  refine ⟨g, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [cosetOf8, BitVec.getLsbD_ofFnLE, hi, dite_true, inputWires_guessCoset8, hgc,
      Fin.val_cast]
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [selOf8, BitVec.getLsbD_ofFnLE, hj, dite_true, inputWires_guessSel8, hgs,
      Fin.val_cast]

/-- The SplitMix input `world ^^^ kSilver` of the coset representative. -/
def x0Gen8 (X Z o : u64) (c : BitVec 56) : u64 :=
  worldOfGen X Z o (cosetRep8 c) ^^^ kSilver

-- Exact: 2 (constBits) + 64 (x0Gen8) + 16369 (lo) + 39527 (hi) + 59 (base target)
--   + 7 * 59 (member targets) + 7 * 9569 (matchBitGen) + 96 (pickOut) = 123513
theorem synth_threeOfEightGen (X Z : u64) (hX : WorldBorder X) (hZ : WorldBorder Z) :
    Synthesis gf2Interp (inputs nIn8)
      (wordBits fun x => threeOfEightGen X Z (obsOf8 x) (cosetOf8 x) (selOf8 x)) 123513 := by
  have hin : ∀ k : Fin nIn8, (fun x : Fin nIn8 → Bool => x k) ∈ inputs nIn8 ∪ constBits nIn8 :=
    fun k => Or.inl ⟨k, rfl⟩
  have hc : constBits nIn8 ⊆ inputs nIn8 ∪ constBits nIn8 := Set.subset_union_right
  have hobs : wordBits obsOf8 ⊆ inputs nIn8 ∪ constBits nIn8 := by
    rintro _ ⟨i, rfl⟩
    beta_reduce
    have hf : (fun x => (obsOf8 x).getLsbD i) = fun x => x (Fin.castAdd _ i) := by
      funext x
      simp [obsOf8, i.isLt]
    rw [hf]
    exact hin _
  have hcos : wordBits cosetOf8 ⊆ inputs nIn8 ∪ constBits nIn8 := by
    rintro _ ⟨j, rfl⟩
    beta_reduce
    have hf : (fun x => (cosetOf8 x).getLsbD j) = fun x => x (Fin.natAdd 64
        (Fin.castAdd (digitWidth [3]) (Fin.cast (Nat.clog_pow 2 56 Nat.one_lt_two).symm j))) := by
      funext x
      simp [cosetOf8, j.isLt]
    rw [hf]
    exact hin _
  have hsel : wordBits selOf8 ⊆ inputs nIn8 ∪ constBits nIn8 := by
    rintro _ ⟨j, rfl⟩
    beta_reduce
    have hf : (fun x => (selOf8 x).getLsbD j) = fun x => x (Fin.natAdd 64
        (Fin.natAdd (Nat.clog 2 (2 ^ 56)) (Fin.cast digitWidth_three.symm j))) := by
      funext x
      simp [selOf8, j.isLt]
    rw [hf]
    exact hin _
  have hR := wordBits_cosetRep8_subset hcos hc
  have hraw : wordBits (fun x => ((cosetRep8 (cosetOf8 x)).setWidth 64 <<< 5) |||
      ((obsOf8 x).setWidth 5).setWidth 64) ⊆ inputs nIn8 ∪ constBits nIn8 := by
    rintro _ ⟨i, rfl⟩
    beta_reduce
    by_cases h5 : (i : ℕ) < 5
    · have hfun : (fun x => (((cosetRep8 (cosetOf8 x)).setWidth 64 <<< 5) |||
          ((obsOf8 x).setWidth 5).setWidth 64).getLsbD i) = fun x => (obsOf8 x).getLsbD i := by
        funext x
        simp [h5]
      rw [hfun]
      exact hobs ⟨i, rfl⟩
    · have hfun : (fun x => (((cosetRep8 (cosetOf8 x)).setWidth 64 <<< 5) |||
          ((obsOf8 x).setWidth 5).setWidth 64).getLsbD i) =
            fun x => (cosetRep8 (cosetOf8 x)).getLsbD (⟨i - 5, by omega⟩ : Fin 59) := by
        funext x
        simp [BitVec.getLsbD_setWidth, h5, show (i : ℕ) - 5 < 59 by omega]
      rw [hfun]
      exact hR ⟨_, rfl⟩

  -- Names for the words of the construction: the representative's SplitMix input, and for each
  -- member its two SplitMix outputs, its comparison target and its consistency bit.
  obtain ⟨X0, hX0⟩ : ∃ X0 : (Fin nIn8 → Bool) → u64,
      X0 = fun x => x0Gen8 X Z (obsOf8 x) (cosetOf8 x) := ⟨_, rfl⟩
  obtain ⟨LO, hLO⟩ : ∃ LO : BitVec 3 → (Fin nIn8 → Bool) → u64,
      LO = fun δ x => mix64 (X0 x ^^^ v0World8 δ) := ⟨_, rfl⟩
  obtain ⟨HI, hHI⟩ : ∃ HI : BitVec 3 → (Fin nIn8 → Bool) → u64,
      HI = fun δ x => mix64 ((X0 x ^^^ v0World8 δ) + kGolden) := ⟨_, rfl⟩
  obtain ⟨TG, hTG⟩ : ∃ TG : BitVec 3 → (Fin nIn8 → Bool) → BitVec 59,
      TG = fun δ x => candidate8 (cosetOf8 x) δ ^^^ (obsOf8 x).extractLsb' 5 59 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : BitVec 3 → (Fin nIn8 → Bool) → Bool,
      M = fun δ x => decorationSeed (worldOfGen X Z (obsOf8 x) (candidate8 (cosetOf8 x) δ)) X Z ==
        obsOf8 x := ⟨_, rfl⟩

  -- The two constant wires, and the SplitMix input of the representative: wires XOR a constant.
  have c0 := synth_constBits (inputs nIn8)
  have sX0 : Synthesis gf2Interp
      (wordBits (fun x => ((cosetRep8 (cosetOf8 x)).setWidth 64 <<< 5) |||
        ((obsOf8 x).setWidth 5).setWidth 64) ∪ constBits nIn8) (wordBits X0) 64 := by
    refine (synth_xorConstWord (fun x => ((cosetRep8 (cosetOf8 x)).setWidth 64 <<< 5) |||
        ((obsOf8 x).setWidth 5).setWidth 64)
        (kSilver ^^^ if (X + Z).getLsbD 0 then 16#64 else 0#64)).mono subset_rfl ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    subst hX0
    simp only [x0Gen8, worldOfGen_xor_kSilver]
  have c1 := synth_step c0 sX0 (Set.union_subset hraw Set.subset_union_right)

  -- The fourteen SplitMix outputs of the seven tested members.
  have sLO : Synthesis gf2Interp (wordBits X0 ∪ constBits nIn8)
      (⋃ δ ∈ members, wordBits (LO δ)) 16369 := by
    subst hLO
    exact synth_lo8 X0
  have c2 := synth_step c1 sLO (by subset_union)
  have sHI : Synthesis gf2Interp (wordBits X0 ∪ constBits nIn8)
      (⋃ δ ∈ members, wordBits (HI δ)) 39527 := by
    subst hHI
    refine synth_hi8 X0 fun x => ?_
    subst hX0
    exact cosetRep8_x0_pinned X Z (obsOf8 x) (cosetOf8 x)
  have c3 := synth_step c2 sHI (by subset_union)

  -- The comparison targets `candidate8 c δ ^^^ o[5..63]`: the representative's once, then one
  -- constant XOR per member.
  have hBase : inputs nIn8 ∪ constBits nIn8 ⊆ inputs nIn8 ∪ (constBits nIn8 ∪ wordBits X0 ∪
      (⋃ δ ∈ members, wordBits (LO δ)) ∪ (⋃ δ ∈ members, wordBits (HI δ))) := by subset_union
  have c4 := synth_step c3 (synth_xorWord (fun x => cosetRep8 (cosetOf8 x))
      (fun x => (obsOf8 x).extractLsb' 5 59))
    (Set.union_subset (hR.trans hBase)
      (wordBits_extractLsb'_subset 5 59 (by subset_union) (hobs.trans hBase)))
  have sTG : Synthesis gf2Interp
      (wordBits (fun x => cosetRep8 (cosetOf8 x) ^^^ (obsOf8 x).extractLsb' 5 59) ∪ constBits nIn8)
      (⋃ δ ∈ members, wordBits (TG δ)) (7 * 59) := by
    refine synth_members _ fun δ _ => ?_
    refine (synth_xorConstWord
      (fun x => cosetRep8 (cosetOf8 x) ^^^ (obsOf8 x).extractLsb' 5 59) (v0Target8 δ)).mono
        subset_rfl ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    subst hTG
    simp only [candidate8, BitVec.getLsbD_xor, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  have c5 := synth_step c4 sTG (by subset_union)

  -- The seven consistency bits.
  have sM : ∀ δ : BitVec 3, Synthesis gf2Interp
      (wordBits (LO δ) ∪ wordBits (HI δ) ∪ wordBits (TG δ) ∪ constBits nIn8) {M δ} 9569 := by
    intro δ
    have hfun : M δ = fun x => multGenHi59 X Z (LO δ x) (HI δ x) == TG δ x := by
      subst hM hLO hHI hTG hX0
      funext x
      exact consistent_candidate8_eq X Z (obsOf8 x) (cosetOf8 x) δ
    rw [hfun]
    exact synth_matchBitGen X Z hX hZ _ _ _
  have c6 := c5.comp (synth_members (fun δ => {M δ}) fun δ hδ => (sM δ).mono
    (Set.union_subset (Set.union_subset (Set.union_subset
      ((subset_members (fun δ => wordBits (LO δ)) hδ).trans (by subset_union))
      ((subset_members (fun δ => wordBits (HI δ)) hδ).trans (by subset_union)))
      ((subset_members (fun δ => wordBits (TG δ)) hδ).trans (by subset_union)))
      (by subset_union)) subset_rfl le_rfl)

  -- Select the output member.
  have c7 := synth_step c6 (synth_pickOut8 cosetOf8 selOf8 M)
    (Set.union_subset (Set.union_subset (Set.union_subset (by subset_union)
      (hsel.trans (by subset_union))) (hcos.trans (by subset_union))) (by subset_union))
  refine c7.mono subset_rfl ?_ (by norm_num)
  subst hM
  exact Set.subset_union_right

-- Exact: 123513 + 2 = 123515
public theorem decorationSeedTheorem_threeOfEight (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ) (hq : NoQuadruple chunkX chunkZ) :
    DecorationSeedTheorem chunkX chunkZ 123515 (3 * 2 ^ 56) := by
  obtain ⟨d, hd, hsize⟩ := Synthesis.exists_circuit_outputs
    (f := fun (j : Fin 59) (x : Fin nIn8 → Bool) =>
      (threeOfEightGen chunkX chunkZ (obsOf8 x) (cosetOf8 x) (selOf8 x)).getLsbD j)
    (synth_threeOfEightGen chunkX chunkZ hX hZ)
  obtain ⟨c, hc, hcost⟩ := gf2Circuit_to_lutCircuit d
  refine decorationSeedTheorem_of_high59 chunkX chunkZ [2 ^ 56, 3] c (hcost.trans hsize)
    (by simp [List.prod]) fun w => ?_
  obtain ⟨cs, t, ht, hct⟩ := threeOfEightGen_covers chunkX chunkZ hq w
  obtain ⟨g, hgc, hgs⟩ := exists_guess8 (decorationSeed w chunkX chunkZ) cs t ht
  refine ⟨g, ?_⟩
  rw [← hct, hc, hd]
  simp only [obsOf8_inputWires, hgc, hgs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
