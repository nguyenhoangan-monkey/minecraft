import Xoroshiro.WorldToDecoration
import Xoroshiro.ReverseFuncs
import Xoroshiro.SATProber


open BitVec


-- # 45 low bits of `lo` suffice by enumerating all 256 values of `lo[45:53]` to reach 53 bits.
-- **but in theory... you can determine 45 low bits with just 1 candidate**
-- which is non-trivial! this also mean that using the noncomputable proof below
-- to show that we can have 44 bits with 2 candidates, 43 bits with 4 candidates, etc.
namespace TreeSearch45
open TreeSearch

def bruteForce_256 (out1 out2 : Word) (low45 : BitVec 45) : List XoroshiroState :=
  (List.range 256).map fun n =>
    stateOfLo out1 (loFromMid out1 out2 low45 (BitVec.ofNat 8 n))

theorem sufficient : SufficientBits 45 256 := by
  refine ⟨fun low45 out1 out2 => bruteForce_256 out1 out2 low45, ?_⟩
  intro s
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [bruteForce_256, List.length_map, List.length_range, Nat.le_refl]
  · rw [bruteForce_256, List.mem_map]
    refine ⟨(extractLsb' 45 8 s.lo).toNat, List.mem_range.2 (extractLsb' 45 8 s.lo).isLt, ?_⟩
    have hbv : BitVec.ofNat 8 (extractLsb' 45 8 s.lo).toNat = extractLsb' 45 8 s.lo := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hbv, loFromMid_self, stateOfLo_self]

open Classical in
noncomputable def candidates45 (low45 : BitVec 45) (out1 out2 : Word) :
    List XoroshiroState :=
  if h : ∃ s : XoroshiroState,
      «Xoroshiro128++» s.lo s.hi = (out1, out2) ∧ extractLsb' 0 45 s.lo = low45
  then [Classical.choose h]
  else []

private lemma candidates45_length_le_one (low45 : BitVec 45) (out1 out2 : Word) :
    (candidates45 low45 out1 out2).length ≤ 1 := by
  dsimp only [candidates45]
  split <;> simp

private lemma self_mem_candidates45 (s : XoroshiroState) :
    s ∈ candidates45 (extractLsb' 0 45 s.lo)
      («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2 := by
  dsimp only [candidates45]
  split
  · next h =>
    obtain ⟨hstep, hl⟩ := Classical.choose_spec h
    simp only [List.mem_singleton]
    exact (eq_of_low45 _ s hstep hl).symm
  · next h =>
    exact False.elim (h ⟨s, rfl, rfl⟩)

theorem sufficient_classical : SufficientBits 45 1 :=
  ⟨candidates45, fun s => ⟨candidates45_length_le_one _ _ _, self_mem_candidates45 s⟩⟩
end TreeSearch45

--# Naive proof of ∀ a ≤ 45, NecessaryBits a 1
namespace Naive45
-- **It's not true that 0-44 bits given in input, 1 candidate is sufficient**
theorem not_sufficient_lt_45bits_one :
    ∀ a < 45, ¬ SufficientBits a 1 := by
  intro a ha ⟨candidates, hcand⟩
  have h := List.all_eq_true.1 ablation_all_ok a (List.mem_range.2 ha)
  unfold checkAblation at h
  split at h
  · contradiction
  · next i lo₁ hi₁ lo₂ hi₂ _ =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    have hex : BitVec.extractLsb' 0 a lo₁ = BitVec.extractLsb' 0 a lo₂ := by
      have hm := h.1.2
      rw [maskLow_45] at hm
      interval_cases a <;> bv_decide
    have hstep : («Xoroshiro128++» lo₁ hi₁) = («Xoroshiro128++» lo₂ hi₂) := h.1.1.2
    obtain ⟨hlen₁, hmem₁⟩ := hcand ⟨lo₁, hi₁⟩
    obtain ⟨_, hmem₂⟩ := hcand ⟨lo₂, hi₂⟩
    rw [hex, hstep] at hlen₁ hmem₁
    rcases hL : candidates (BitVec.extractLsb' 0 a lo₂) («Xoroshiro128++» lo₂ hi₂).1 («Xoroshiro128++» lo₂ hi₂).2 with
      _ | ⟨s, _ | ⟨t, rest⟩⟩
    · simp [hL] at hmem₁
    · simp [hL] at hmem₁ hmem₂
      exact h.2 (congrArg XoroshiroState.lo (hmem₁.trans hmem₂.symm))
    · simp [hL] at hlen₁

-- ... which is kinda obvious if you look at it the contrapositive way
-- you need at least 1 candidate from 0 to 45
theorem necessary_le_45bits_one :
    ∀ a ≤ 45, NecessaryBits a 1 := by
  intro a ha j candidates hcand
  by_contra h
  exact not_sufficient_lt_45bits_one j (by omega) ⟨candidates, hcand⟩
end Naive45

-- # 43-bit, 2 candidates, UNSAT search, divided to cubes
namespace UNSATCube43

private theorem cube43_00 : NoTagCollisionsFast 43 peel43 0#2 [2#2, 1#2] := by probe_cube_with peel43
private theorem cube43_01 : NoTagCollisionsFast 43 peel43 0#2 [2#2, 3#2] := by probe_cube_with peel43
private theorem cube43_10 : NoTagCollisionsFast 43 peel43 1#2 [3#2, 0#2] := by probe_cube_with peel43
private theorem cube43_11 : NoTagCollisionsFast 43 peel43 1#2 [3#2, 2#2] := by probe_cube_with peel43

theorem sufficient : SufficientBits 43 2 :=
  sufficientBits_of_atMostCollisions
    (atMostCollisions_43_2_of_cubes peel43_sound cube43_00 cube43_01 cube43_10 cube43_11)

end UNSATCube43
