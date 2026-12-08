module

import Std.Tactic.BVDecide

public import Xoroshiro.WorldToDecoration

open BitVec

-- # 45-bit + 2^8 search inverter
namespace TreeSearch

@[expose] public def recoverHi (out lo : Word) : Word := rotl (out - lo) 47 - lo

@[expose] public def stateOfLo (out lo : Word) : XoroshiroState where
  lo := lo
  hi := recoverHi out lo

@[expose] public def applyXorShift (x : Word) : Word := x ^^^ (x <<< 21)

/-- Candidate `lo` from `out1`, `out2`, bits `0..44`, and a guess of bits `45..52`. -/
@[expose] public def loFromMid (out1 out2 : Word) (low45 : BitVec 45) (mid8 : BitVec 8) : Word :=
  let lo53   := low45.zeroExtend 64 ||| (mid8.zeroExtend 64 <<< 45)
  let d53    := out1 - lo53
  let hi36   := recoverHi out1 lo53
  let t36    := hi36 ^^^ lo53
  let lo2_28 := rotl lo53 49 ^^^ applyXorShift t36
  let hi2_11 := recoverHi out2 lo2_28
  let t36_47 := (extractLsb' 0 11 hi2_11).zeroExtend 64 <<< 36
  let hi47   := (hi36 &&& 0xfffffffff#64) ||| (t36_47 ^^^ (lo53 &&& 0x7ff000000000#64))
  let r47    := hi47 + lo53
  let d_hi11 := (extractLsb' 36 11 r47).zeroExtend 64 <<< 53
  let d_full := (d53 &&& 0x1fffffffffffff#64) ||| d_hi11
  out1 - d_full

def checkLo (out1 out2 lo : Word) : Bool :=
  («Xoroshiro128++» (stateOfLo out1 lo).lo (stateOfLo out1 lo).hi).2 == out2

def isValidLo (out1 out2 : Word) (low45 : BitVec 45) (lo : Word) : Bool :=
  (extractLsb' 0 45 lo == low45) && checkLo out1 out2 lo

def searchLo (out1 out2 : Word) (low45 : BitVec 45) : Option Word :=
  (List.range 256).findSome? fun n =>
    let cand := loFromMid out1 out2 low45 (BitVec.ofNat 8 n)
    if isValidLo out1 out2 low45 cand then some cand else none

def recover (out1 out2 : Word) (low45 : BitVec 45) : XoroshiroState :=
  let lo := (searchLo out1 out2 low45).getD (loFromMid out1 out2 low45 0)
  stateOfLo out1 lo


-- # proof
theorem recoverHi_spec (lo hi : Word) :
    recoverHi (rotl (lo + hi) 17 + lo) lo = hi := by
  unfold recoverHi rotl; bv_decide

theorem recoverHi_fst (s : XoroshiroState) :
    recoverHi («Xoroshiro128++» s.lo s.hi).1 s.lo = s.hi := by
  dsimp only [«Xoroshiro128++»]
  exact recoverHi_spec s.lo s.hi

public theorem stateOfLo_self (s : XoroshiroState) :
    stateOfLo («Xoroshiro128++» s.lo s.hi).1 s.lo = s := by
  rcases s with ⟨lo, hi⟩
  unfold stateOfLo
  exact congrArg (XoroshiroState.mk lo) (recoverHi_fst ⟨lo, hi⟩)

theorem checkLo_self (s : XoroshiroState) :
    checkLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2 s.lo = true := by
  simp [checkLo, stateOfLo_self]

theorem o1_recoverHi (out lo : Word) :
    rotl (lo + (rotl (out - lo) 47 - lo)) 17 + lo = out := by
  unfold rotl; bv_decide

theorem xoroshiro128_of_checkLo {out1 out2 lo : Word} (hm : checkLo out1 out2 lo = true) :
    «Xoroshiro128++» (stateOfLo out1 lo).lo (stateOfLo out1 lo).hi = (out1, out2) := by
  refine Prod.ext ?_ (by simpa [checkLo, beq_iff_eq] using hm)
  dsimp only [«Xoroshiro128++», stateOfLo, recoverHi]
  exact o1_recoverHi out1 lo

/-- When `mid8` matches `lo[45:53]`, `loFromMid` reconstructs `s.lo` exactly. -/
public theorem loFromMid_self (s : XoroshiroState) :
    loFromMid («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) (extractLsb' 45 8 s.lo) = s.lo := by
  simp only [loFromMid, «Xoroshiro128++», rotl, recoverHi, applyXorShift]
  bv_decide

/-- Given `out1` and `lo[0:45]`, `out2` uniquely determines the remaining 19 bits of `lo`. -/
public theorem lo_eq_of_o2
    (o lo₁ lo₂ : Word)
    (hl : extractLsb' 0 45 lo₁ = extractLsb' 0 45 lo₂)
    (h2 : («Xoroshiro128++» lo₁ (recoverHi o lo₁)).2 =
          («Xoroshiro128++» lo₂ (recoverHi o lo₂)).2) :
    lo₁ = lo₂ := by
  unfold «Xoroshiro128++» recoverHi rotl at h2
  bv_decide

/-- Two states with identical outputs and low 45 bits of `lo` must be equal. -/
public theorem eq_of_low45 (s₁ s₂ : XoroshiroState)
    (hstep : «Xoroshiro128++» s₁.lo s₁.hi = «Xoroshiro128++» s₂.lo s₂.hi)
    (hl : extractLsb' 0 45 s₁.lo = extractLsb' 0 45 s₂.lo) :
    s₁ = s₂ := by
  have hlo : s₁.lo = s₂.lo := by
    apply lo_eq_of_o2 («Xoroshiro128++» s₂.lo s₂.hi).1 s₁.lo s₂.lo hl
    rw [← congrArg Prod.fst hstep, recoverHi_fst s₁, congrArg Prod.fst hstep, recoverHi_fst s₂]
    exact congrArg Prod.snd hstep
  have hhi : s₁.hi = s₂.hi := by
    rw [← recoverHi_fst s₁, ← recoverHi_fst s₂, hstep, hlo]
  cases s₁; cases s₂; simp_all

theorem searchLo_eq (s : XoroshiroState) :
    searchLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) = some s.lo := by
  generalize hsearch :
    searchLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) = res
  cases res with
  | some cand =>
    rw [searchLo] at hsearch
    obtain ⟨n, -, hcand⟩ := List.exists_of_findSome?_eq_some hsearch
    dsimp only at hcand
    split at hcand
    · next hvalid =>
      injection hcand with hcand_eq
      subst hcand_eq
      simp only [isValidLo, Bool.and_eq_true, beq_iff_eq] at hvalid
      have heq := eq_of_low45 (stateOfLo («Xoroshiro128++» s.lo s.hi).1 _) s
        (xoroshiro128_of_checkLo hvalid.2) hvalid.1
      exact congrArg (some ·.lo) heq
    · cases hcand
  | none =>
    rw [searchLo, List.findSome?_eq_none_iff] at hsearch
    have hlt : (extractLsb' 45 8 s.lo).toNat < 256 := (extractLsb' 45 8 s.lo).isLt
    have hmem := hsearch (extractLsb' 45 8 s.lo).toNat (List.mem_range.2 hlt)
    have hbv : BitVec.ofNat 8 (extractLsb' 45 8 s.lo).toNat = extractLsb' 45 8 s.lo := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    dsimp only at hmem
    rw [hbv, loFromMid_self] at hmem
    simp only [isValidLo, checkLo_self, beq_self_eq_true, Bool.and_self] at hmem
    cases hmem
end TreeSearch



-- namespace SAT40
-- theorem recover40_correct (hint : XoroshiroState → BitVec 40)
--     (recover : Word → Word → BitVec 40 → XoroshiroState) : Prop :=
--   ∀ s : XoroshiroState,
--     let (out1, out2) := next64Twice s
--     recover out1 out2 (hint s) = s

-- theorem hint_necessary {k : Nat} (weakerHint : XoroshiroState → BitVec k) : Prop :=
--   ∃ s₁ s₂ : XoroshiroState,
--     s₁ ≠ s₂ ∧
--     next64Twice s₁ = next64Twice s₂ ∧
--     weakerHint s₁ = weakerHint s₂

-- theorem recover_self : SufficientBits 40 := sorry

-- end SAT40
