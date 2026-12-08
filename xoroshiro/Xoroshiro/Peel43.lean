import Xoroshiro.WorldToDecoration
import Xoroshiro.SATProber

namespace Peel43

-- # Cube cases
private lemma triple_cases (a b c : BitVec 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((0#2 = a ∨ 0#2 = b ∨ 0#2 = c) ∧ (2#2 = a ∨ 2#2 = b ∨ 2#2 = c) ∧ (1#2 = a ∨ 1#2 = b ∨ 1#2 = c)) ∨
    ((0#2 = a ∨ 0#2 = b ∨ 0#2 = c) ∧ (2#2 = a ∨ 2#2 = b ∨ 2#2 = c) ∧ (3#2 = a ∨ 3#2 = b ∨ 3#2 = c)) ∨
    ((1#2 = a ∨ 1#2 = b ∨ 1#2 = c) ∧ (3#2 = a ∨ 3#2 = b ∨ 3#2 = c) ∧ (0#2 = a ∨ 0#2 = b ∨ 0#2 = c)) ∨
    ((1#2 = a ∨ 1#2 = b ∨ 1#2 = c) ∧ (3#2 = a ∨ 3#2 = b ∨ 3#2 = c) ∧ (2#2 = a ∨ 2#2 = b ∨ 2#2 = c)) := by
  bv_decide

/-- Canonical 4-cube split for `AtMostCollisions 43 2` (first pair always shares bit 0). -/
theorem atMostCollisions_of_cubes
    {P : BitVec 21 → BitVec 21 → BitVec 21 → BitVec 43 → BitVec 43 → Prop}
    (hP : ∀ base u₀ u tLo low,
      secondOut (recoverStateFast 43 base u tLo low) =
        secondOut (recoverStateFast 43 base u₀ tLo low) →
      P base u₀ u tLo low)
    (h00 : NoTagCollisionsFast 43 P 0#2 [2#2, 1#2])
    (h01 : NoTagCollisionsFast 43 P 0#2 [2#2, 3#2])
    (h10 : NoTagCollisionsFast 43 P 1#2 [3#2, 0#2])
    (h11 : NoTagCollisionsFast 43 P 1#2 [3#2, 2#2]) :
    AtMostCollisions 43 2 := by
  refine atMostCollisions_of_tagCover (by decide) hP fun T hnd hlen => ?_
  match T, hnd, hlen with
  | [], _, hlen => cases hlen
  | [_], _, hlen => cases hlen
  | [_, _], _, hlen => cases hlen
  | _ :: _ :: _ :: _ :: _, _, hlen => cases hlen
  | [a, b, c], hnd, _ =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd'⟩ := hnd
    rw [List.nodup_cons] at hnd'
    obtain ⟨hb, _⟩ := hnd'
    have hab : a ≠ b := fun h => ha (List.mem_cons.mpr (Or.inl h))
    have hac : a ≠ c := fun h => ha (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
    have hbc : b ≠ c := fun h => hb (List.mem_cons.mpr (Or.inl h))
    rcases triple_cases a b c hab hac hbc with
      ⟨h0, h2, h1⟩ | ⟨h0, h2, h3⟩ | ⟨h1, h3, h0⟩ | ⟨h1, h3, h2⟩
    · refine ⟨0#2, [2#2, 1#2], ?_, h00⟩
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> assumption
    · refine ⟨0#2, [2#2, 3#2], ?_, h01⟩
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> assumption
    · refine ⟨1#2, [3#2, 0#2], ?_, h10⟩
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> assumption
    · refine ⟨1#2, [3#2, 2#2], ?_, h11⟩
      intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      rcases ht with rfl | rfl | rfl <;> assumption

-- # Peeling 43-bit structure
private def s0 (base u₀ u : BitVec 21) (tLo low : BitVec 43) : Prop :=
  let s₀ := recoverStateFast 43 base u₀ tLo low
  let s  := recoverStateFast 43 base u  tLo low
  s.hi.extractLsb' 0 26 = s₀.hi.extractLsb' 0 26 ∧
  s.hi.extractLsb' 36 7 = s₀.hi.extractLsb' 36 7 ∧
  (nextHi s).extractLsb' 0 9 = (nextHi s₀).extractLsb' 0 9

private theorem s0_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low)) :
    s0 base u₀ u tLo low := by
  dsimp only [s0, secondOut, recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide

/-- Pure algebraic consequences of s0: o21+5, k21+5, r28[0..8], and the 9-bit u[8..16] XOR bridge. -/
private theorem s1_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (h0 : s0 base u₀ u tLo low) :
    let s₀ := recoverStateFast 43 base u₀ tLo low
    let s  := recoverStateFast 43 base u  tLo low
    (nextLo s).extractLsb' 0 26 = (nextLo s₀).extractLsb' 0 26 ∧
    (nextHi s).extractLsb' 28 26 = (nextHi s₀).extractLsb' 28 26 ∧
    (nextLo s + nextHi s).extractLsb' 0 9 = (nextLo s₀ + nextHi s₀).extractLsb' 0 9 ∧
    ((nextLo s).extractLsb' 36 9 ^^^ u.extractLsb' 8 9) =
      ((nextLo s₀).extractLsb' 36 9 ^^^ u₀.extractLsb' 8 9) := by
  dsimp only [s0, recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide

/-- Step 14 (t17 = p17 + o21[0..16]): exact 17-bit equality on p17 = sum2[47..63]. -/
private theorem s3_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low))
    (hlo26 : (nextLo (recoverStateFast 43 base u tLo low)).extractLsb' 0 26 =
             (nextLo (recoverStateFast 43 base u₀ tLo low)).extractLsb' 0 26) :
    (nextLo (recoverStateFast 43 base u tLo low) + nextHi (recoverStateFast 43 base u tLo low)).extractLsb' 47 17 =
    (nextLo (recoverStateFast 43 base u₀ tLo low) + nextHi (recoverStateFast 43 base u₀ tLo low)).extractLsb' 47 17 := by
  dsimp only [secondOut, «Xoroshiro128++», rotl] at *
  generalize nextLo (recoverStateFast 43 base u tLo low) = a at *
  generalize nextHi (recoverStateFast 43 base u tLo low) = b at *
  generalize nextLo (recoverStateFast 43 base u₀ tLo low) = a₀ at *
  generalize nextHi (recoverStateFast 43 base u₀ tLo low) = b₀ at *
  bv_decide

/-- Step 12 at [47..53] (p17[0..6] & j15[0..4]++k21[19..20]): pins newLo[47..53] to ±1. -/
private theorem s4_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hp17 : (nextLo (recoverStateFast 43 base u tLo low) + nextHi (recoverStateFast 43 base u tLo low)).extractLsb' 47 17 =
            (nextLo (recoverStateFast 43 base u₀ tLo low) + nextHi (recoverStateFast 43 base u₀ tLo low)).extractLsb' 47 17)
    (hhiMid : (nextHi (recoverStateFast 43 base u tLo low)).extractLsb' 28 26 =
              (nextHi (recoverStateFast 43 base u₀ tLo low)).extractLsb' 28 26) :
    let x  := (nextLo (recoverStateFast 43 base u tLo low)).extractLsb' 47 7
    let x₀ := (nextLo (recoverStateFast 43 base u₀ tLo low)).extractLsb' 47 7
    x = x₀ ∨ x = x₀ + 1#7 ∨ x₀ = x + 1#7 := by
  generalize nextLo (recoverStateFast 43 base u tLo low) = a at *
  generalize nextHi (recoverStateFast 43 base u tLo low) = b at *
  generalize nextLo (recoverStateFast 43 base u₀ tLo low) = a₀ at *
  generalize nextHi (recoverStateFast 43 base u₀ tLo low) = b₀ at *
  bv_decide

/-- Step 14 & Step 12 cascade: pins sum2[30..36] to ±2 and newLo[30..36] to ±3. -/
private theorem s5_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low))
    (hlo47 : let x  := (nextLo (recoverStateFast 43 base u tLo low)).extractLsb' 47 7
             let x₀ := (nextLo (recoverStateFast 43 base u₀ tLo low)).extractLsb' 47 7
             x = x₀ ∨ x = x₀ + 1#7 ∨ x₀ = x + 1#7)
    (hhiMid : (nextHi (recoverStateFast 43 base u tLo low)).extractLsb' 28 26 =
              (nextHi (recoverStateFast 43 base u₀ tLo low)).extractLsb' 28 26) :
    ((nextLo (recoverStateFast 43 base u tLo low) + nextHi (recoverStateFast 43 base u tLo low)).extractLsb' 30 7 -
     (nextLo (recoverStateFast 43 base u₀ tLo low) + nextHi (recoverStateFast 43 base u₀ tLo low)).extractLsb' 30 7 + 2#7) ≤ 4#7 ∧
    ((nextLo (recoverStateFast 43 base u tLo low)).extractLsb' 30 7 -
     (nextLo (recoverStateFast 43 base u₀ tLo low)).extractLsb' 30 7 + 3#7) ≤ 6#7 := by
  dsimp only [secondOut, «Xoroshiro128++», rotl] at *
  generalize nextLo (recoverStateFast 43 base u tLo low) = a at *
  generalize nextHi (recoverStateFast 43 base u tLo low) = b at *
  generalize nextLo (recoverStateFast 43 base u₀ tLo low) = a₀ at *
  generalize nextHi (recoverStateFast 43 base u₀ tLo low) = b₀ at *
  bv_decide

/-- Reuse `TreeSearch45.lo_eq_of_o2` directly in factored form (zero SAT cost). -/
private theorem lo45_inj (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low))
    (h2 : u.extractLsb' 0 2 = u₀.extractLsb' 0 2) : u = u₀ := by
  let o : Word := combine 43 base tLo + low.setWidth 64
  have hrec : ∀ v : BitVec 21,
      TreeSearch.recoverHi o (combine 43 v low) = (recoverStateFast 43 base v tLo low).hi := by
    intro v
    dsimp only [o, TreeSearch.recoverHi, recoverStateFast, combine, rotl]
    bv_decide
  have hl : BitVec.extractLsb' 0 45 (combine 43 u low) =
            BitVec.extractLsb' 0 45 (combine 43 u₀ low) := by
    dsimp only [combine]
    bv_decide
  have h2' : («Xoroshiro128++» (combine 43 u low) (TreeSearch.recoverHi o (combine 43 u low))).2 =
             («Xoroshiro128++» (combine 43 u₀ low) (TreeSearch.recoverHi o (combine 43 u₀ low))).2 := by
    rw [hrec u, hrec u₀]
    exact hout
  have hcomb := TreeSearch.lo_eq_of_o2 o (combine 43 u low) (combine 43 u₀ low) hl h2'
  dsimp only [combine] at hcomb
  bv_decide

/-- Upgraded Step 2: pins 8 bits of `u[10..17]` to ±2 and 9 bits of corrected `(base - u)[10..18]` to ±1. -/
private theorem s2_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (h0 : s0 base u₀ u tLo low) :
    let s₀ := recoverStateFast 43 base u₀ tLo low
    let s  := recoverStateFast 43 base u  tLo low
    let d9  := (base - u).extractLsb' 10 9 ^^^
                 ((u.extractLsb' 0 1 &&& ~~~((nextHi s).extractLsb' 7 1)).setWidth 9 <<< 8)
    let d9₀ := (base - u₀).extractLsb' 10 9 ^^^
                 ((u₀.extractLsb' 0 1 &&& ~~~((nextHi s₀).extractLsb' 7 1)).setWidth 9 <<< 8)
    (d9 = d9₀ ∨ d9 = d9₀ + 1#9 ∨ d9₀ = d9 + 1#9) ∧
    (u.extractLsb' 10 8 - u₀.extractLsb' 10 8 + 2#8) ≤ 4#8 := by
  dsimp only [s0, recoverStateFast, combine, nextHi, xorDiff, rotl] at *
  bv_decide

/-- Conditional 44-bit peel: fires automatically on the pigeonhole pair sharing `u[0]`. -/
private theorem s6_sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low))
    (hbit0 : u.extractLsb' 0 1 = u₀.extractLsb' 0 1) :
    let s₀ := recoverStateFast 43 base u₀ tLo low
    let s  := recoverStateFast 43 base u  tLo low
    s.hi.extractLsb' 0 27 = s₀.hi.extractLsb' 0 27 ∧
    s.hi.extractLsb' 36 8 = s₀.hi.extractLsb' 36 8 ∧
    (nextLo s).extractLsb' 0 27 = (nextLo s₀).extractLsb' 0 27 ∧
    (nextHi s).extractLsb' 0 10 = (nextHi s₀).extractLsb' 0 10 ∧
    (nextHi s).extractLsb' 28 27 = (nextHi s₀).extractLsb' 28 27 := by
  dsimp only [secondOut, recoverStateFast, combine, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide

def peel (base u₀ u : BitVec 21) (tLo low : BitVec 43) : Prop :=
  let s₀  := recoverStateFast 43 base u₀ tLo low
  let s   := recoverStateFast 43 base u  tLo low
  let d9  := (base - u).extractLsb' 10 9 ^^^
               ((u.extractLsb' 0 1 &&& ~~~((nextHi s).extractLsb' 7 1)).setWidth 9 <<< 8)
  let d9₀ := (base - u₀).extractLsb' 10 9 ^^^
               ((u₀.extractLsb' 0 1 &&& ~~~((nextHi s₀).extractLsb' 7 1)).setWidth 9 <<< 8)
  let x   := (nextLo s).extractLsb' 47 7
  let x₀  := (nextLo s₀).extractLsb' 47 7
  (u.extractLsb' 0 2 = u₀.extractLsb' 0 2 → u = u₀) ∧
  (d9 = d9₀ ∨ d9 = d9₀ + 1#9 ∨ d9₀ = d9 + 1#9) ∧
  (u.extractLsb' 10 8 - u₀.extractLsb' 10 8 + 2#8) ≤ 4#8 ∧
  s.hi.extractLsb' 0 26 = s₀.hi.extractLsb' 0 26 ∧
  s.hi.extractLsb' 36 7 = s₀.hi.extractLsb' 36 7 ∧
  (nextLo s).extractLsb' 0 26 = (nextLo s₀).extractLsb' 0 26 ∧
  (nextHi s).extractLsb' 0 9 = (nextHi s₀).extractLsb' 0 9 ∧
  (nextHi s).extractLsb' 28 26 = (nextHi s₀).extractLsb' 28 26 ∧
  (nextLo s + nextHi s).extractLsb' 0 9 = (nextLo s₀ + nextHi s₀).extractLsb' 0 9 ∧
  (nextLo s + nextHi s).extractLsb' 47 17 = (nextLo s₀ + nextHi s₀).extractLsb' 47 17 ∧
  ((nextLo s).extractLsb' 36 9 ^^^ u.extractLsb' 8 9) =
    ((nextLo s₀).extractLsb' 36 9 ^^^ u₀.extractLsb' 8 9) ∧
  (x = x₀ ∨ x = x₀ + 1#7 ∨ x₀ = x + 1#7) ∧
  ((nextLo s + nextHi s).extractLsb' 30 7 - (nextLo s₀ + nextHi s₀).extractLsb' 30 7 + 2#7) ≤ 4#7 ∧
  ((nextLo s).extractLsb' 30 7 - (nextLo s₀).extractLsb' 30 7 + 3#7) ≤ 6#7 ∧
  (u.extractLsb' 0 1 = u₀.extractLsb' 0 1 →
    s.hi.extractLsb' 0 27 = s₀.hi.extractLsb' 0 27 ∧
    s.hi.extractLsb' 36 8 = s₀.hi.extractLsb' 36 8 ∧
    (nextLo s).extractLsb' 0 27 = (nextLo s₀).extractLsb' 0 27 ∧
    (nextHi s).extractLsb' 0 10 = (nextHi s₀).extractLsb' 0 10 ∧
    (nextHi s).extractLsb' 28 27 = (nextHi s₀).extractLsb' 28 27)

theorem sound (base u₀ u : BitVec 21) (tLo low : BitVec 43)
    (hout : secondOut (recoverStateFast 43 base u tLo low) =
            secondOut (recoverStateFast 43 base u₀ tLo low)) :
    peel base u₀ u tLo low := by
  have hinj := lo45_inj base u₀ u tLo low hout
  have h0 := s0_sound base u₀ u tLo low hout
  have ⟨hlo26, hhiMid, hsumLo, hxor⟩ := s1_sound base u₀ u tLo low h0
  have ⟨hd9, hu10⟩ := s2_sound base u₀ u tLo low h0
  have hp17 := s3_sound base u₀ u tLo low hout hlo26
  have hlo47 := s4_sound base u₀ u tLo low hp17 hhiMid
  have ⟨hsum30, hlo30⟩ := s5_sound base u₀ u tLo low hout hlo47 hhiMid
  have h44 := s6_sound base u₀ u tLo low hout
  exact ⟨hinj, hd9, hu10, h0.1, h0.2.1, hlo26, h0.2.2, hhiMid, hsumLo, hp17, hxor, hlo47, hsum30, hlo30, h44⟩

private lemma bit0_0 (v : BitVec 19) : (mkU 43 v 0#2).extractLsb' 0 1 = 0#1 := by dsimp only [mkU]; bv_decide
private lemma bit0_1 (v : BitVec 19) : (mkU 43 v 1#2).extractLsb' 0 1 = 1#1 := by dsimp only [mkU]; bv_decide
private lemma bit0_2 (v : BitVec 19) : (mkU 43 v 2#2).extractLsb' 0 1 = 0#1 := by dsimp only [mkU]; bv_decide
private lemma bit0_3 (v : BitVec 19) : (mkU 43 v 3#2).extractLsb' 0 1 = 1#1 := by dsimp only [mkU]; bv_decide

/-- Specialized 43-bit cube macro with `peel` and concrete bit-0 tag simplification. -/
local macro "probe_cube" : tactic => `(tactic| {
  dsimp only [NoTagCollisionsFast, NoStrictTailFast, WithAllP]
  simp only [Nat.reduceSub]
  intros
  unfold peel at *
  simp only [bit0_0, bit0_1, bit0_2, bit0_3,
             eq_self, bv1_0_ne_1, bv1_1_ne_0,
             true_imp_iff, false_imp_iff, and_true, true_and] at *
  dsimp only [secondOut, recoverStateFast, combine, mkU, «Xoroshiro128++», nextLo, nextHi, xorDiff, rotl] at *
  bv_decide (timeout := 120)
})

private theorem cube_00 : NoTagCollisionsFast 43 peel 0#2 [2#2, 1#2] := by probe_cube
private theorem cube_01 : NoTagCollisionsFast 43 peel 0#2 [2#2, 3#2] := by probe_cube
private theorem cube_10 : NoTagCollisionsFast 43 peel 1#2 [3#2, 0#2] := by probe_cube
private theorem cube_11 : NoTagCollisionsFast 43 peel 1#2 [3#2, 2#2] := by probe_cube

theorem sufficient : SufficientBits 43 2 :=
  sufficientBits_of_atMostCollisions
    (atMostCollisions_of_cubes sound cube_00 cube_01 cube_10 cube_11)

end Peel43
