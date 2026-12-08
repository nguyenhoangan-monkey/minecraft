module

import Std.Tactic.BVDecide
import Xoroshiro.Peel42Naive.Prober
import Xoroshiro.Peel42Naive.Cover
import Xoroshiro.Peel42Naive.Soundness
import Xoroshiro.Peel43.Cubes

public import Xoroshiro.SATProber

open BitVec

def Cube42 (t₀ t₁ t₂ : BitVec 3) : Prop :=
  NoTagCollisionsFast 42 peel42 t₀ [t₁, t₂]

/-- Common 42-bit unfolding + concrete tag simplification shared by 44-bit and 43-bit cubes. -/
local macro "peel42_simp_base" : tactic => `(tactic| (
  intros
  unfold peel42 at *
  simp only [bits01_0, bits01_1, bits01_2, bits01_3,
             bits01_4, bits01_5, bits01_6, bits01_7,
             bit0_0, bit0_1, bit0_2, bit0_3,
             bit0_4, bit0_5, bit0_6, bit0_7,
             eq_self, ite_true, ite_false,
             bv1_0_ne_1, bv1_1_ne_0,
             bv2_0_ne_1, bv2_0_ne_2, bv2_0_ne_3,
             bv2_1_ne_0, bv2_1_ne_2, bv2_1_ne_3,
             bv2_2_ne_0, bv2_2_ne_1, bv2_2_ne_3,
             bv2_3_ne_0, bv2_3_ne_1, bv2_3_ne_2,
             true_imp_iff, false_imp_iff, and_true, true_and] at *
))

local macro "peel42_dsimp_bv" : tactic => `(tactic| (
  dsimp only [peeledS47_63, borrow36, carry47,
              stateLo, stateDiff, stateHi, stateT, stateNextLo, stateNextHi,
              secondOut, recoverStateFast, combine, mkU,
              «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (timeout := 120)
))

local macro "probe_cube_44" : tactic => `(tactic| (
  peel42_simp_base
  unfold tight44 tight42 at *
  peel42_dsimp_bv
))

local macro "probe_cube_43" : tactic => `(tactic| (
  peel42_simp_base
  unfold tight43 tight42 at *
  peel42_dsimp_bv
))

/-- Pre-expanded case-split on `borrow36(u₁) = borrow36(u₀)` with concrete `BitVec 22` / `BitVec 19`
    binders so `NoTagCollisionsFast`, `WithAllP`, and `64 - 42 - 3` reduce once instead of 96 times. -/
theorem split_borrow36_1
    {t₀ t₁ t₂ : BitVec 3}
    (h_eq : ∀ (base : BitVec 22) (v₀ : BitVec 19) (tLo low : BitVec 42) (v₁ : BitVec 19),
      borrow36 base (mkU 42 v₁ t₁) tLo low = borrow36 base (mkU 42 v₀ t₀) tLo low →
      secondOut (recoverStateFast 42 base (mkU 42 v₁ t₁) tLo low) =
        secondOut (recoverStateFast 42 base (mkU 42 v₀ t₀) tLo low) →
      peel42 base (mkU 42 v₀ t₀) (mkU 42 v₁ t₁) tLo low →
      ∀ (v₂ : BitVec 19),
        secondOut (recoverStateFast 42 base (mkU 42 v₂ t₂) tLo low) =
          secondOut (recoverStateFast 42 base (mkU 42 v₀ t₀) tLo low) →
        peel42 base (mkU 42 v₁ t₁) (mkU 42 v₂ t₂) tLo low →
        peel42 base (mkU 42 v₀ t₀) (mkU 42 v₂ t₂) tLo low →
        False)
    (h_ne : ∀ (base : BitVec 22) (v₀ : BitVec 19) (tLo low : BitVec 42) (v₁ : BitVec 19),
      borrow36 base (mkU 42 v₁ t₁) tLo low ≠ borrow36 base (mkU 42 v₀ t₀) tLo low →
      secondOut (recoverStateFast 42 base (mkU 42 v₁ t₁) tLo low) =
        secondOut (recoverStateFast 42 base (mkU 42 v₀ t₀) tLo low) →
      peel42 base (mkU 42 v₀ t₀) (mkU 42 v₁ t₁) tLo low →
      ∀ (v₂ : BitVec 19),
        secondOut (recoverStateFast 42 base (mkU 42 v₂ t₂) tLo low) =
          secondOut (recoverStateFast 42 base (mkU 42 v₀ t₀) tLo low) →
        peel42 base (mkU 42 v₁ t₁) (mkU 42 v₂ t₂) tLo low →
        peel42 base (mkU 42 v₀ t₀) (mkU 42 v₂ t₂) tLo low →
        False) :
    Cube42 t₀ t₁ t₂ := by
  dsimp only [Cube42, NoTagCollisionsFast, NoStrictTailFast, WithAllP]
  intro base v₀ tLo low v₁ hout₁ hp10 v₂ hout₂ hp21 hp20
  by_cases hc : borrow36 base (mkU 42 v₁ t₁) tLo low = borrow36 base (mkU 42 v₀ t₀) tLo low
  · exact h_eq base v₀ tLo low v₁ hc hout₁ hp10 v₂ hout₂ hp21 hp20
  · exact h_ne base v₀ tLo low v₁ hc hout₁ hp10 v₂ hout₂ hp21 hp20

local macro "probe_split_44" : tactic => `(tactic| {
  apply split_borrow36_1
  · probe_cube_44
  · probe_cube_44
})

local macro "probe_split_43" : tactic => `(tactic| {
  apply split_borrow36_1
  · probe_cube_43
  · probe_cube_43
})


-- Group 1: {0, 4} (44-bit pair)
theorem cube42_04_1 : Cube42 0#3 4#3 1#3 := by probe_split_44
theorem cube42_04_3 : Cube42 0#3 4#3 3#3 := by probe_split_44
theorem cube42_04_5 : Cube42 0#3 4#3 5#3 := by probe_split_44
theorem cube42_04_7 : Cube42 0#3 4#3 7#3 := by probe_split_44
theorem pair04 : EvenPairCubes peel42 0#3 4#3 :=
  ⟨cube42_04_1, cube42_04_3, cube42_04_5, cube42_04_7⟩

-- Group 2: {2, 6} (44-bit pair)
theorem cube42_26_1 : Cube42 2#3 6#3 1#3 := by probe_split_44
theorem cube42_26_3 : Cube42 2#3 6#3 3#3 := by probe_split_44
theorem cube42_26_5 : Cube42 2#3 6#3 5#3 := by probe_split_44
theorem cube42_26_7 : Cube42 2#3 6#3 7#3 := by probe_split_44
theorem pair26 : EvenPairCubes peel42 2#3 6#3 :=
  ⟨cube42_26_1, cube42_26_3, cube42_26_5, cube42_26_7⟩

-- Group 3: {0, 2} (43-bit pair)
theorem cube42_02_1 : Cube42 0#3 2#3 1#3 := by probe_split_43
theorem cube42_02_3 : Cube42 0#3 2#3 3#3 := by probe_split_43
theorem cube42_02_5 : Cube42 0#3 2#3 5#3 := by probe_split_43
theorem cube42_02_7 : Cube42 0#3 2#3 7#3 := by -- *uniquely slow*
  apply split_borrow36_1
  · probe_cube_43
  · intro base v₀ tLo low v₁ hc hout₁ hp10 v₂ hout₂ hp21 hp20
    by_cases hc2 :
        borrow36 base (mkU 42 v₂ 7#3) tLo low = borrow36 base (mkU 42 v₀ 0#3) tLo low
    · probe_cube_43
    · probe_cube_43
theorem pair02 : EvenPairCubes peel42 0#3 2#3 :=
  ⟨cube42_02_1, cube42_02_3, cube42_02_5, cube42_02_7⟩

-- Group 4: {0, 6} (43-bit pair)
theorem cube42_06_1 : Cube42 0#3 6#3 1#3 := by probe_split_43
theorem cube42_06_3 : Cube42 0#3 6#3 3#3 := by probe_split_43
theorem cube42_06_5 : Cube42 0#3 6#3 5#3 := by probe_split_43
theorem cube42_06_7 : Cube42 0#3 6#3 7#3 := by probe_split_43
theorem pair06 : EvenPairCubes peel42 0#3 6#3 :=
  ⟨cube42_06_1, cube42_06_3, cube42_06_5, cube42_06_7⟩

-- Group 5: {2, 4} (43-bit pair)
theorem cube42_24_1 : Cube42 2#3 4#3 1#3 := by probe_split_43
theorem cube42_24_3 : Cube42 2#3 4#3 3#3 := by probe_split_43
theorem cube42_24_5 : Cube42 2#3 4#3 5#3 := by probe_split_43
theorem cube42_24_7 : Cube42 2#3 4#3 7#3 := by probe_split_43
theorem pair24 : EvenPairCubes peel42 2#3 4#3 :=
  ⟨cube42_24_1, cube42_24_3, cube42_24_5, cube42_24_7⟩

-- Group 6: {4, 6} (43-bit pair)
theorem cube42_46_1 : Cube42 4#3 6#3 1#3 := by probe_split_43
theorem cube42_46_3 : Cube42 4#3 6#3 3#3 := by probe_split_43
theorem cube42_46_5 : Cube42 4#3 6#3 5#3 := by probe_split_43
theorem cube42_46_7 : Cube42 4#3 6#3 7#3 := by probe_split_43
theorem pair46 : EvenPairCubes peel42 4#3 6#3 :=
  ⟨cube42_46_1, cube42_46_3, cube42_46_5, cube42_46_7⟩

-- Group 7: {1, 5} (44-bit pair)
theorem cube42_15_0 : Cube42 1#3 5#3 0#3 := by probe_split_44
theorem cube42_15_2 : Cube42 1#3 5#3 2#3 := by probe_split_44
theorem cube42_15_4 : Cube42 1#3 5#3 4#3 := by probe_split_44
theorem cube42_15_6 : Cube42 1#3 5#3 6#3 := by probe_split_44
theorem pair15 : OddPairCubes peel42 1#3 5#3 :=
  ⟨cube42_15_0, cube42_15_2, cube42_15_4, cube42_15_6⟩

-- Group 8: {3, 7} (44-bit pair)
theorem cube42_37_0 : Cube42 3#3 7#3 0#3 := by probe_split_44
theorem cube42_37_2 : Cube42 3#3 7#3 2#3 := by probe_split_44
theorem cube42_37_4 : Cube42 3#3 7#3 4#3 := by probe_split_44
theorem cube42_37_6 : Cube42 3#3 7#3 6#3 := by probe_split_44
theorem pair37 : OddPairCubes peel42 3#3 7#3 :=
  ⟨cube42_37_0, cube42_37_2, cube42_37_4, cube42_37_6⟩

-- Group 9: {1, 3} (43-bit pair)
theorem cube42_13_0 : Cube42 1#3 3#3 0#3 := by probe_split_43
theorem cube42_13_2 : Cube42 1#3 3#3 2#3 := by probe_split_43
theorem cube42_13_4 : Cube42 1#3 3#3 4#3 := by probe_split_43
theorem cube42_13_6 : Cube42 1#3 3#3 6#3 := by probe_split_43
theorem pair13 : OddPairCubes peel42 1#3 3#3 :=
  ⟨cube42_13_0, cube42_13_2, cube42_13_4, cube42_13_6⟩

-- Group 10: {1, 7} (43-bit pair)
theorem cube42_17_0 : Cube42 1#3 7#3 0#3 := by probe_split_43
theorem cube42_17_2 : Cube42 1#3 7#3 2#3 := by probe_split_43
theorem cube42_17_4 : Cube42 1#3 7#3 4#3 := by probe_split_43
theorem cube42_17_6 : Cube42 1#3 7#3 6#3 := by probe_split_43
theorem pair17 : OddPairCubes peel42 1#3 7#3 :=
  ⟨cube42_17_0, cube42_17_2, cube42_17_4, cube42_17_6⟩

-- Group 11: {3, 5} (43-bit pair)
theorem cube42_35_0 : Cube42 3#3 5#3 0#3 := by probe_split_43
theorem cube42_35_2 : Cube42 3#3 5#3 2#3 := by probe_split_43
theorem cube42_35_4 : Cube42 3#3 5#3 4#3 := by probe_split_43
theorem cube42_35_6 : Cube42 3#3 5#3 6#3 := by probe_split_43
theorem pair35 : OddPairCubes peel42 3#3 5#3 :=
  ⟨cube42_35_0, cube42_35_2, cube42_35_4, cube42_35_6⟩

-- Group 12: {5, 7} (43-bit pair)
theorem cube42_57_0 : Cube42 5#3 7#3 0#3 := by probe_split_43
theorem cube42_57_2 : Cube42 5#3 7#3 2#3 := by probe_split_43
theorem cube42_57_4 : Cube42 5#3 7#3 4#3 := by probe_split_43
theorem cube42_57_6 : Cube42 5#3 7#3 6#3 := by probe_split_43
theorem pair57 : OddPairCubes peel42 5#3 7#3 :=
  ⟨cube42_57_0, cube42_57_2, cube42_57_4, cube42_57_6⟩

theorem cover : CubeCover peel42 :=
  ⟨pair04, pair26, pair02, pair06, pair24, pair46,
   pair15, pair37, pair13, pair17, pair35, pair57⟩

theorem atMostCollisions : AtMostCollisions 42 2 :=
  atMostCollisions_of_cover atMostCollisions43Lift42 sound42 cover

theorem sufficient_42 : SufficientBits 42 2 :=
  sufficientBits_of_atMostCollisions atMostCollisions
