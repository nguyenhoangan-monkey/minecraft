module

import Std.Tactic.BVDecide
import Xoroshiro.Peel43.Cover
import Xoroshiro.Peel43.Soundness
public import Xoroshiro.SATProber

def Cube43 (t₀ t₁ t₂ : BitVec 2) : Prop :=
  NoTagCollisionsFast 43 peel43 t₀ [t₁, t₂]

private theorem bits01_0 (v : BitVec 19) : (mkU 43 v 0#2).extractLsb' 0 2 = 0#2 := by dsimp only [mkU]; bv_decide
private theorem bits01_1 (v : BitVec 19) : (mkU 43 v 1#2).extractLsb' 0 2 = 1#2 := by dsimp only [mkU]; bv_decide
private theorem bits01_2 (v : BitVec 19) : (mkU 43 v 2#2).extractLsb' 0 2 = 2#2 := by dsimp only [mkU]; bv_decide
private theorem bits01_3 (v : BitVec 19) : (mkU 43 v 3#2).extractLsb' 0 2 = 3#2 := by dsimp only [mkU]; bv_decide

private theorem bv2_0_ne_2 : (0#2 = 2#2) = False := by decide
private theorem bv2_2_ne_0 : (2#2 = 0#2) = False := by decide
private theorem bv2_1_ne_3 : (1#2 = 3#2) = False := by decide
private theorem bv2_3_ne_1 : (3#2 = 1#2) = False := by decide

/-- Borrow into bit 36 of `s.hi = rotl (combine 43 (base - u) tLo) 47 - combine 43 u low`. -/
private def borrow36_43 (base u : BitVec 21) (tLo low : BitVec 43) : Bool :=
  ((rotl (combine 43 (base - u) tLo) 47).extractLsb' 0 36).ult (low.extractLsb' 0 36)

local macro "probe_cube_body" : tactic => `(tactic| {
  intros
  unfold peel43 at *
  simp only [bits01_0, bits01_1, bits01_2, bits01_3,
             bit0_0, bit0_1, bit0_2, bit0_3,
             eq_self, bv1_0_ne_1, bv1_1_ne_0,
             bv2_0_ne_2, bv2_2_ne_0, bv2_1_ne_3, bv2_3_ne_1,
             true_imp_iff, false_imp_iff, and_true, true_and] at *
  dsimp only [borrow36_43, secondOut, recoverStateFast, combine, mkU,
              «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (timeout := 120)
})

private theorem split_borrow36_1
    {t₀ t₁ t₂ : BitVec 2}
    (h_eq : ∀ (base : BitVec 21) (v₀ : BitVec 19) (tLo low : BitVec 43) (v₁ : BitVec 19),
      borrow36_43 base (mkU 43 v₁ t₁) tLo low = borrow36_43 base (mkU 43 v₀ t₀) tLo low →
      secondOut (recoverStateFast 43 base (mkU 43 v₁ t₁) tLo low) =
        secondOut (recoverStateFast 43 base (mkU 43 v₀ t₀) tLo low) →
      peel43 base (mkU 43 v₀ t₀) (mkU 43 v₁ t₁) tLo low →
      ∀ (v₂ : BitVec 19),
        secondOut (recoverStateFast 43 base (mkU 43 v₂ t₂) tLo low) =
          secondOut (recoverStateFast 43 base (mkU 43 v₀ t₀) tLo low) →
        peel43 base (mkU 43 v₁ t₁) (mkU 43 v₂ t₂) tLo low →
        peel43 base (mkU 43 v₀ t₀) (mkU 43 v₂ t₂) tLo low →
        False)
    (h_ne : ∀ (base : BitVec 21) (v₀ : BitVec 19) (tLo low : BitVec 43) (v₁ : BitVec 19),
      borrow36_43 base (mkU 43 v₁ t₁) tLo low ≠ borrow36_43 base (mkU 43 v₀ t₀) tLo low →
      secondOut (recoverStateFast 43 base (mkU 43 v₁ t₁) tLo low) =
        secondOut (recoverStateFast 43 base (mkU 43 v₀ t₀) tLo low) →
      peel43 base (mkU 43 v₀ t₀) (mkU 43 v₁ t₁) tLo low →
      ∀ (v₂ : BitVec 19),
        secondOut (recoverStateFast 43 base (mkU 43 v₂ t₂) tLo low) =
          secondOut (recoverStateFast 43 base (mkU 43 v₀ t₀) tLo low) →
        peel43 base (mkU 43 v₁ t₁) (mkU 43 v₂ t₂) tLo low →
        peel43 base (mkU 43 v₀ t₀) (mkU 43 v₂ t₂) tLo low →
        False) :
    Cube43 t₀ t₁ t₂ := by
  dsimp only [Cube43, NoTagCollisionsFast, NoStrictTailFast, WithAllP]
  intro base v₀ tLo low v₁ hout₁ hp10 v₂ hout₂ hp21 hp20
  by_cases hc : borrow36_43 base (mkU 43 v₁ t₁) tLo low = borrow36_43 base (mkU 43 v₀ t₀) tLo low
  · exact h_eq base v₀ tLo low v₁ hc hout₁ hp10 v₂ hout₂ hp21 hp20
  · exact h_ne base v₀ tLo low v₁ hc hout₁ hp10 v₂ hout₂ hp21 hp20

local macro "probe_cube" : tactic => `(tactic| {
  apply split_borrow36_1
  · probe_cube_body
  · probe_cube_body
})

theorem cube_00 : Cube43 0#2 2#2 1#2 := by probe_cube
theorem cube_01 : Cube43 0#2 2#2 3#2 := by probe_cube
theorem cube_10 : Cube43 1#2 3#2 0#2 := by probe_cube
theorem cube_11 : Cube43 1#2 3#2 2#2 := by probe_cube

public theorem atMostCollisions43Lift42 : AtMostCollisions 43 2 :=
  atMostCollisions_43 sound43 cube_00 cube_01 cube_10 cube_11

public theorem sufficient_43 : SufficientBits 43 2 :=
  sufficientBits_of_atMostCollisions atMostCollisions43Lift42
