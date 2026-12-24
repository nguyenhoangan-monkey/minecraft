import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

#check @BitVec.getLsbD_of_ge
#check @BitVec.getLsbD_ge

theorem k1 : ∀ (o : u64) (x : BitVec 59) (i : ℕ), i < 5 →
    (worldOf o x).getLsbD i = (o.getLsbD i ^^ decide (i = 4)) := by
  have h16bits : ∀ i, i < 5 → Nat.testBit 16 i = decide (i = 4) := by decide
  intro o x i hi
  simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_xor, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat, h16bits i hi, hi,
    show i < 64 by omega, decide_true, Bool.true_and, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.false_or]

theorem k2 : ∀ (o : u64) (c : BitVec 57) (δ : BitVec 2),
    worldOf o (candidate c δ) = worldOf o (cosetRep c) ^^^ v0World δ := by
  intro o c δ
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [worldOf, candidate, v0World, v0Target, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h5 : i < 5
  · simp [h5, show i < 28 by omega, show i < 58 by omega]
  · by_cases h28 : i < 28
    · simp [h5, h28, show i < 58 by omega, show i - 5 < 59 by omega,
        show i - 5 < 23 by omega, show i - 5 < 53 by omega]
    · by_cases h58 : i < 58
      · simp [h5, h28, h58, show i - 5 < 59 by omega, show ¬ i - 5 < 23 by omega,
          show i - 5 < 53 by omega, show i - 5 - 23 = i - 28 by omega,
          show i - 5 < 64 by omega, show i - 28 < 59 by omega, show i - 28 < 64 by omega]
      · simp [h5, h28, h58, show i - 5 < 59 by omega, show ¬ i - 5 < 23 by omega,
          show ¬ i - 5 < 53 by omega, show i - 5 - 23 = i - 28 by omega,
          show i - 5 - 53 = i - 58 by omega, show i - 5 < 64 by omega,
          show i - 28 < 59 by omega, show i - 28 < 64 by omega, show i - 58 < 59 by omega,
          show i - 58 < 64 by omega]

theorem k3 : ∀ (o : u64) (c : BitVec 57),
    (worldOf o (cosetRep c) ^^^ kSilver).extractLsb' 28 2 = 0 := by
  have hk28 : kSilver.getLsbD 28 = true := by decide
  have hk29 : kSilver.getLsbD 29 = true := by decide
  intro o c
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simp [worldOf, cosetRep, hk28]
  · simp [worldOf, cosetRep, hk29]

theorem k4 (p : BitVec 2 → Bool) (δ : BitVec 2) (hδ : p δ = true)
    (hlen : (([0, 1, 2, 3] : List (BitVec 2)).filter p).length ≤ 2) :
    ∃ t : Bool, pick p t = δ := by
  have h4 : ∀ δ : BitVec 2, δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 := by decide
  simp only [pick, Bool.exists_bool]
  rcases h4 δ with rfl | rfl | rfl | rfl <;>
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
  simp_all [List.filter]

theorem k5 (c : BitVec 57) (t : Bool) :
    ∃ g : Fin [2 ^ 57, 2].prod, guessCoset g = c ∧ guessSel g = t := by
  have hc := c.isLt
  refine ⟨⟨2 * c.toNat + t.toNat, ?_⟩, ?_, ?_⟩
  · cases t <;> simp [List.prod] <;> omega
  · apply BitVec.eq_of_toNat_eq
    cases t <;> simp [guessCoset] <;> omega
  · cases t <;> simp [guessSel]

theorem k6 (T : BitVec 59) : ∃ (c : BitVec 57) (δ : BitVec 2), candidate c δ = T := by
  have hrep : ∀ (c : BitVec 57) (i : ℕ), i < 59 → (cosetRep c).getLsbD i =
      if i < 23 then c.getLsbD i else if i < 25 then true else c.getLsbD (i - 2) := by
    intro c i hi
    simp only [cosetRep, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h23 : i < 23
    · simp [h23, show ¬ 25 ≤ i by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl
        · simp
        · simp; decide
      · have h3 : Nat.testBit 3 (i - 23) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h23, h25, h3, show 23 + (i - 25) = i - 2 by omega, show i - 25 < 59 by omega]
  -- Fold out the `V₀` coordinate, then delete target bits 23 and 24.
  refine ⟨(((T ^^^ v0Target (T.extractLsb' 23 2 ^^^ 3#2)).setWidth 23).setWidth 57 |||
      (((T ^^^ v0Target (T.extractLsb' 23 2 ^^^ 3#2)) >>> 25).setWidth 57 <<< 23)),
    T.extractLsb' 23 2 ^^^ 3#2, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [candidate, BitVec.getLsbD_xor, hrep _ i hi]
  by_cases h23 : i < 23
  · simp only [h23, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, show i < 57 by omega, decide_true,
      Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    generalize T.getLsbD i = a
    generalize (v0Target (T.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
    cases a <;> cases b <;> rfl
  · by_cases h25 : i < 25
    · have : i = 23 ∨ i = 24 := by omega
      rcases this with rfl | rfl
      · simp [v0Target]
      · simp [v0Target]
    · simp only [h23, h25, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
        show i - 2 < 57 by omega, show ¬ i - 2 < 23 by omega, show i - 2 - 23 < 57 by omega,
        show 25 + (i - 2 - 23) = i by omega, decide_true, decide_false, Bool.true_and,
        Bool.not_false, Bool.false_and, Bool.false_or]
      generalize T.getLsbD i = a
      generalize (v0Target (T.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
      cases a <;> cases b <;> rfl

-- the world is consistent with its own observation
theorem k7 (w : u64)
    (hdec : decorationSeed w 1 0 = 16 * ((nextLongJ.run (xSetSeed w)).1 ||| 1) ^^^ w)
    (h16 : ∀ y : u64, (16 : u64) * y = y <<< 4) :
    worldOf (decorationSeed w 1 0) (w.extractLsb' 5 59) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h5 : i < 5
  · rw [k1 _ _ i h5, hdec, h16]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h4 : i < 4
    · simp [h4, show i ≠ 4 by omega]
    · have hi4 : i = 4 := by omega
      subst hi4
      simp
  · simp only [worldOf, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', hi, h5, show i - 5 < 64 by omega, show i - 5 < 59 by omega,
      show 5 + (i - 5) = i by omega, decide_true, decide_false, Bool.true_and, Bool.not_false,
      Bool.false_and, Bool.or_false]
