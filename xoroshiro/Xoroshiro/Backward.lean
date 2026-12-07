import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.IntervalCases
import Std.Tactic.BVDecide

import Xoroshiro.Fiber
import Xoroshiro.WorldToDecoration

open BitVec

/--
  first as a sanity check, we want to see that Xoroshiro and seed for
  chunk should be reversable. Not in a computable sense, but in a classical
  sense.

  Function.invFun is not computable.
-/

noncomputable def reversable {α β} [Nonempty α] (f : α → β) : β → α :=
  Function.invFun f

def xoroshiroStep (s : Word × Word) : Word × Word :=
  «Xoroshiro128++» s.1 s.2

theorem xoroshiro_reversible :
    ∃ rev : Word × Word → Word × Word,
      ∀ lo hi,
        xoroshiroStep (rev (xoroshiroStep (lo, hi))) = xoroshiroStep (lo, hi) := by
  refine ⟨reversable xoroshiroStep, fun lo hi => ?_⟩
  exact Function.apply_invFun_apply

theorem decorationSeed_reversible (chunkX chunkZ : Word) :
    ∃ rev : Word → Word,
      ∀ worldSeed,
        decorationSeed (rev (decorationSeed worldSeed chunkX chunkZ)) chunkX chunkZ =
          decorationSeed worldSeed chunkX chunkZ := by
  refine ⟨reversable (fun ws => decorationSeed ws chunkX chunkZ), fun worldSeed => ?_⟩
  exact Function.apply_invFun_apply
    (f := fun ws => decorationSeed ws chunkX chunkZ)
    (a := worldSeed)


--- tackling the xoroshiro inverse first



/-!
### 8-bit mid-slice recovery

`out2` leaks `t[36:47]`. A guess of `lo[45:53]` then determines every other bit of `lo`;
the search finds the one guess whose reconstruction matches `out2`.

This is the definition of the low-45 fiber. There is no separate `2^19` completion.
-/

/-- Candidate `lo` from `out1`, `out2`, bits `0..44`, and a guess of bits `45..52`. -/
def loFromMid (out1 out2 : Word) (low45 : BitVec 45) (mid8 : BitVec 8) : Word :=
  let lo53   : Word := low45.zeroExtend 64 ||| (mid8.zeroExtend 64 <<< 45)
  let d53    : Word := out1 - lo53
  let r36    : Word := rotl d53 47
  let hi36   : Word := r36 - lo53
  let t36    : Word := hi36 ^^^ lo53
  let lo2_28 : Word := rotl lo53 49 ^^^ t36 ^^^ (t36 <<< 21)
  let q28    : Word := out2 - lo2_28
  let s1_11  : Word := rotl q28 47
  let hi2_11 : Word := s1_11 - lo2_28
  let t36_47 : Word := (extractLsb' 0 11 hi2_11).zeroExtend 64 <<< 36
  let hi47   : Word := (hi36 &&& 0xfffffffff#64) ||| (t36_47 ^^^ (lo53 &&& 0x7ff000000000#64))
  let r47    : Word := hi47 + lo53
  let d_hi11 : Word := (extractLsb' 36 11 r47).zeroExtend 64 <<< 53
  let d_full : Word := (d53 &&& 0x1fffffffffffff#64) ||| d_hi11
  out1 - d_full


/-- Scan mid-slice window `[base, base + 2^d)` and return the `lo` that matches `out2`.
Upper half first, so a hit is the greatest match in the window. -/
def matchesSecond (out1 out2 lo : Word) : Bool :=
  (next64Twice (unscrambleState out1 lo)).2 == out2

def searchLo (out1 out2 : Word) (low45 : BitVec 45) : Nat → Nat → Option Word
  | 0, base =>
    let cand := loFromMid out1 out2 low45 (BitVec.ofNat 8 base)
    if (extractLsb' 0 45 cand == low45) && matchesSecond out1 out2 cand then
      some cand
    else
      none
  | d + 1, base =>
    let half := 1 <<< d
    match searchLo out1 out2 low45 d (base + half) with
    | some cand => some cand
    | none      => searchLo out1 out2 low45 d base


/-- The fiber map: full state from the two outputs and bits `0..44` of `lo`. -/
def recoverState (out1 out2 maskedLo : Word) : XoroshiroState :=
  let low45 := extractLsb' 0 45 maskedLo
  let lo := (searchLo out1 out2 low45 8 0).getD (loFromMid out1 out2 low45 0)
  unscrambleState out1 lo



theorem matchesSecond_real (s : XoroshiroState) :
    matchesSecond (next64Twice s).1 (next64Twice s).2 s.lo = true := by
  simp [matchesSecond, unscrambleState_of_real]


theorem pair_of_match {out1 out2 lo : Word} (hm : matchesSecond out1 out2 lo = true) :
    next64Twice (unscrambleState out1 lo) = (out1, out2) := by
  refine Prod.ext ?_ (by simpa [matchesSecond, beq_iff_eq] using hm)
  rw [← o1_eq_step, o1, s0, unscrambleState, unscramble]
  exact out1_of_unscramble out1 lo


/-- A returned `lo` passed the low-45 and second-output filter. -/
private theorem searchLo_sound (out1 out2 : Word) (low45 : BitVec 45) :
    ∀ d base {cand : Word},
      searchLo out1 out2 low45 d base = some cand →
      extractLsb' 0 45 cand = low45 ∧ matchesSecond out1 out2 cand = true
  | 0, base, cand, h => by
    simp only [searchLo] at h
    split at h
    · next hcond =>
      cases h
      simpa [Bool.and_eq_true, beq_iff_eq] using hcond
    · cases h
  | d + 1, base, cand, h => by
    simp only [searchLo] at h
    split at h
    · next cand' hsome =>
      cases h
      exact searchLo_sound out1 out2 low45 d (base + (1 <<< d)) hsome
    · exact searchLo_sound out1 out2 low45 d base h


/-- Exact when `mid8` is the true `lo[45:53]`. -/
theorem loFromMid_eq (s : XoroshiroState) :
    loFromMid (next64Twice s).1 (next64Twice s).2
      (extractLsb' 0 45 s.lo) (extractLsb' 45 8 s.lo) = s.lo := by
  unfold loFromMid next64Twice next64 rotl
  bv_decide (timeout := 180)


/-- The true `lo` is returned when its mid slice lies in `[base, base + 2^d)`. -/
private theorem searchLo_eq (s : XoroshiroState) :
    ∀ d base, base ≤ (extractLsb' 45 8 s.lo).toNat →
      (extractLsb' 45 8 s.lo).toNat < base + (1 <<< d) →
      searchLo (next64Twice s).1 (next64Twice s).2 (extractLsb' 0 45 s.lo) d base = some s.lo
  | 0, base, hlo, hhi => by
    have heq : base = (extractLsb' 45 8 s.lo).toNat := by omega
    simp only [searchLo]
    have hbv : BitVec.ofNat 8 base = extractLsb' 45 8 s.lo := by
      rw [heq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hbv, loFromMid_eq s]
    simp [matchesSecond_real]
  | d + 1, base, hlo, hhi => by
    simp only [searchLo]
    split
    · next cand hsome =>
      have hpass := searchLo_sound (next64Twice s).1 (next64Twice s).2
        (extractLsb' 0 45 s.lo) d (base + (1 <<< d)) hsome
      have hlow : s.lo &&& maskLow 45 = cand &&& maskLow 45 :=
        (maskLow_eq_iff_extractLsb' (by decide) _ _).2 hpass.1.symm
      congr 1
      exact (lo_eq_of_low45 s (unscrambleState (next64Twice s).1 cand)
        (pair_of_match hpass.2).symm hlow).symm
    · next hnone =>
      have hlt : (extractLsb' 45 8 s.lo).toNat < base + (1 <<< d) := by
        by_contra hge
        have h1 := searchLo_eq s d (base + (1 <<< d)) (by omega) (by omega)
        rw [h1] at hnone
        cases hnone
      exact searchLo_eq s d base hlo hlt
