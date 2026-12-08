module

import Std.Tactic.BVDecide
public import Xoroshiro.SATProber

theorem triple_cases (a b c : BitVec 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((0#2 = a ∨ 0#2 = b ∨ 0#2 = c) ∧ (2#2 = a ∨ 2#2 = b ∨ 2#2 = c) ∧ (1#2 = a ∨ 1#2 = b ∨ 1#2 = c)) ∨
    ((0#2 = a ∨ 0#2 = b ∨ 0#2 = c) ∧ (2#2 = a ∨ 2#2 = b ∨ 2#2 = c) ∧ (3#2 = a ∨ 3#2 = b ∨ 3#2 = c)) ∨
    ((1#2 = a ∨ 1#2 = b ∨ 1#2 = c) ∧ (3#2 = a ∨ 3#2 = b ∨ 3#2 = c) ∧ (0#2 = a ∨ 0#2 = b ∨ 0#2 = c)) ∨
    ((1#2 = a ∨ 1#2 = b ∨ 1#2 = c) ∧ (3#2 = a ∨ 3#2 = b ∨ 3#2 = c) ∧ (2#2 = a ∨ 2#2 = b ∨ 2#2 = c)) := by
  bv_decide

/-- Canonical 4-cube split for `AtMostCollisions 43 2` (first pair always shares bit 0). -/
public theorem atMostCollisions_43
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
