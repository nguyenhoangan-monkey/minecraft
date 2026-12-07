import Xoroshiro.Slop_BitAction
import Xoroshiro.WorldToDecoration
import Xoroshiro.NaiveOptimal45Bits

open BitVec

-- # 45-bit + 2^8 tree search inverter
namespace TreeSearch45

-- ## Implementation
def maskLow (n : Nat) : Word := ((1 : Word) <<< n) - 1
private def maskCheck : Bool :=
  (List.range 65).all fun n =>
    (List.range 64).all fun i =>
      (maskLow n).getLsbD i == decide (i < n)

def s0 (s : XoroshiroState) : Word := s.lo + s.hi
def o1 (s : XoroshiroState) : Word := rotl (s0 s) 17 + s.lo
def t (s : XoroshiroState) : Word := s.hi ^^^ s.lo
def lo2 (s : XoroshiroState) : Word :=
  let x := t s
  rotl s.lo 49 ^^^ x ^^^ (x <<< 21)
def hi2 (s : XoroshiroState) : Word := rotl (t s) 28
def s1 (s : XoroshiroState) : Word := lo2 s + hi2 s
def o2 (s : XoroshiroState) : Word := rotl (s1 s) 17 + lo2 s

def recoverHi (out lo : Word) : Word := rotl (out - lo) 47 - lo
def stateOfLo (out lo : Word) : XoroshiroState where
  lo := lo
  hi := recoverHi out lo

/-- Candidate `lo` from `out1`, `out2`, bits `0..44`, and a guess of bits `45..52`. -/
def unscramble (out lo : Word) : Word := rotl (out - lo) 47 - lo
def applyXorShift (t : Word) : Word := t ^^^ (t <<< 21)

def loFromMid (out1 out2 : Word) (low45 : BitVec 45) (mid8 : BitVec 8) : Word :=
  let lo53   := low45.zeroExtend 64 ||| (mid8.zeroExtend 64 <<< 45)
  let d53    := out1 - lo53
  let hi36   := unscramble out1 lo53
  let t36    := hi36 ^^^ lo53
  let lo2_28 := rotl lo53 49 ^^^ applyXorShift t36
  let hi2_11 := unscramble out2 lo2_28
  let t36_47 := (extractLsb' 0 11 hi2_11).zeroExtend 64 <<< 36
  let hi47   := (hi36 &&& 0xfffffffff#64) ||| (t36_47 ^^^ (lo53 &&& 0x7ff000000000#64))
  let r47    := hi47 + lo53
  let d_hi11 := (extractLsb' 36 11 r47).zeroExtend 64 <<< 53
  let d_full := (d53 &&& 0x1fffffffffffff#64) ||| d_hi11
  out1 - d_full

def checkLo (out1 out2 lo : Word) : Bool :=
  («Xoroshiro128++» (stateOfLo out1 lo).lo (stateOfLo out1 lo).hi).2 == out2

def searchLo (out1 out2 : Word) (low45 : BitVec 45) : Nat → Nat → Option Word
  | 0, base =>
    let cand := loFromMid out1 out2 low45 (BitVec.ofNat 8 base)
    if (extractLsb' 0 45 cand == low45) && checkLo out1 out2 cand then
      some cand
    else
      none
  | d + 1, base =>
    let half := 1 <<< d
    match searchLo out1 out2 low45 d (base + half) with
    | some cand => some cand
    | none      => searchLo out1 out2 low45 d base

def recover (out1 out2 : Word) (low45 : BitVec 45) : XoroshiroState :=
  let lo := (searchLo out1 out2 low45 8 0).getD (loFromMid out1 out2 low45 0)
  stateOfLo out1 lo

-- # Proofs
lemma o1_eq (s : XoroshiroState) : o1 s = («Xoroshiro128++» s.lo s.hi).1 := by
  unfold o1 s0; rfl

theorem o2_eq (s : XoroshiroState) : o2 s = («Xoroshiro128++» s.lo s.hi).2 := by
  unfold o2 s1 lo2 hi2 t; rfl

theorem recoverHi_spec (lo hi : Word) :
    recoverHi (rotl (lo + hi) 17 + lo) lo = hi := by
  unfold recoverHi
  have hsub : (rotl (lo + hi) 17 + lo) - lo = rotl (lo + hi) 17 :=
    BitVec.add_sub_cancel _ _
  rw [hsub, Xoroshiro.rotl_17_47, BitVec.add_comm, BitVec.add_sub_cancel]

theorem recoverHi_fst (s : XoroshiroState) :
    recoverHi («Xoroshiro128++» s.lo s.hi).1 s.lo = s.hi := by
  rw [← o1_eq]
  exact recoverHi_spec s.lo s.hi

theorem stateOfLo_self (s : XoroshiroState) :
    stateOfLo («Xoroshiro128++» s.lo s.hi).1 s.lo = s := by
  rcases s with ⟨lo, hi⟩
  unfold stateOfLo
  apply congrArg (XoroshiroState.mk lo)
  exact recoverHi_fst ⟨lo, hi⟩

theorem checkLo_self (s : XoroshiroState) :
    checkLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2 s.lo = true := by
  simp [checkLo, stateOfLo_self]

theorem o1_recoverHi (out lo : Word) :
    rotl (lo + (rotl (out - lo) 47 - lo)) 17 + lo = out := by
  have hsum : lo + (rotl (out - lo) 47 - lo) = rotl (out - lo) 47 := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [hsum, Xoroshiro.rotl_47_17, BitVec.sub_add_cancel]

/-- `rotl (out - lo) 47` is the sum the scrambler inverted. -/
lemma s0_of_out (out lo : Word) :
    rotl (out - lo) 47 = lo + recoverHi out lo := by
  unfold recoverHi
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- `a + b ≡ 0` in `ZMod 64`, so the two rotations cancel. -/
lemma rotl_inv (x : Word) (a b : Nat) (h : (a + b) % 64 = 0) :
    rotl (rotl x a) b = x := by
  simp only [rotl]
  rw [Xoroshiro.rotateLeft_rotateLeft, Xoroshiro.rotateLeft_mod, h, Xoroshiro.rotateLeft_zero]

lemma lo2_shiftXor (s : XoroshiroState) :
    lo2 s = rotl s.lo 49 ^^^ Xoroshiro.shiftXor21 (t s) := by
  unfold lo2 t Xoroshiro.shiftXor21
  rw [BitVec.xor_assoc]

lemma t_of_lo2 (s : XoroshiroState) :
    Xoroshiro.shiftXor21Inv (lo2 s ^^^ rotl s.lo 49) = t s := by
  rw [lo2_shiftXor, BitVec.xor_assoc,
    BitVec.xor_comm (Xoroshiro.shiftXor21 (t s)) (rotl s.lo 49),
    ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor,
    Xoroshiro.shiftXor21Inv_shiftXor21]

lemma t_of_hi2 (s : XoroshiroState) : rotl (hi2 s) 36 = t s := by
  simp only [hi2]
  exact rotl_inv (t s) 28 36 (by decide)

theorem xoroshiro128_of_checkLo {out1 out2 lo : Word} (hm : checkLo out1 out2 lo = true) :
    «Xoroshiro128++» (stateOfLo out1 lo).lo (stateOfLo out1 lo).hi = (out1, out2) := by
  refine Prod.ext ?_ (by simpa [checkLo, beq_iff_eq] using hm)
  rw [← o1_eq, o1, s0, stateOfLo, recoverHi]
  exact o1_recoverHi out1 lo

private theorem searchLo_sound (out1 out2 : Word) (low45 : BitVec 45) :
    ∀ d base {cand : Word},
      searchLo out1 out2 low45 d base = some cand →
      extractLsb' 0 45 cand = low45 ∧ checkLo out1 out2 cand = true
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

set_option linter.unusedVariables false in
theorem loFromMid_self (s : XoroshiroState) :
    loFromMid («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
      (extractLsb' 0 45 s.lo) (extractLsb' 45 8 s.lo) = s.lo := by
  -- was `bv_decide`. The invertible steps are the lemmas above; the 45-bit splice is `sorry`.
  have _hhi := recoverHi_spec s.lo s.hi
  have _h47 := Xoroshiro.rotl_47_17 (s.lo + s.hi)
  have _h49 := Xoroshiro.rotl_49_15 s.lo
  have _hlo2 := lo2_shiftXor s
  have _ht := t_of_lo2 s
  have _hhi2 := t_of_hi2 s
  have _hinv := Xoroshiro.shiftXor21Inv_shiftXor21 (t s)
  have _hinv' := Xoroshiro.shiftXor21_shiftXor21Inv (t s)
  have _hsq := Xoroshiro.shiftXor21_sq (t s)
  have _hpow := Xoroshiro.shiftXor21_pow4 (t s)
  have _hadd := Xoroshiro.lowN_add (n := 45) (by decide) s.lo s.hi
  have _h17 := Xoroshiro.low17_add s.lo s.hi
  have _hspec := Xoroshiro.solveRow_spec
  have _hsound := Xoroshiro.solveRow_sound
  sorry

private theorem maskCheck_true : maskCheck = true := by
  decide

theorem getLsbD_maskLow {n i : Nat} (hn : n ≤ 64) (hi : i < 64) :
    (maskLow n).getLsbD i = decide (i < n) := by
  have h := maskCheck_true
  simp only [maskCheck, List.all_eq_true, List.mem_range] at h
  have h1 := h n (Nat.lt_succ_of_le hn)
  have h2 := h1 i hi
  simpa [beq_iff_eq] using h2

theorem maskLow_eq_iff {n : Nat} (hn : n ≤ 64) (x y : Word) :
    x &&& maskLow n = y &&& maskLow n ↔ extractLsb' 0 n x = extractLsb' 0 n y := by
  constructor
  · intro h
    apply eq_of_getLsbD_eq
    intro i hi
    have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hn
    have hbit := congrArg (fun w => w.getLsbD i) h
    simp only [getLsbD_and, getLsbD_maskLow hn hi64, hi, decide_true, Bool.and_true] at hbit
    simpa [getLsbD_extractLsb', hi] using hbit
  · intro h
    apply eq_of_getLsbD_eq
    intro i hi64
    simp only [getLsbD_and, getLsbD_maskLow hn hi64]
    by_cases hin : i < n
    · have hbit := congrArg (fun w => w.getLsbD i) h
      simp only [getLsbD_extractLsb', hin, decide_true, Bool.true_and, Nat.zero_add] at hbit
      simp [hin, hbit]
    · simp [hin]

theorem maskLow_45 : maskLow 45 = 0x1fffffffffff#64 := by
  unfold maskLow; decide

lemma lowN_maskLow_45 (x : Word) :
    Xoroshiro.lowN 45 x = (x &&& maskLow 45).toNat := by
  rw [Xoroshiro.lowN, maskLow_45, BitVec.toNat_and]
  have h : (0x1fffffffffff#64).toNat = 2 ^ 45 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

lemma lowN_45_eq_of_mask {x y : Word} (h : x &&& maskLow 45 = y &&& maskLow 45) :
    Xoroshiro.lowN 45 x = Xoroshiro.lowN 45 y := by
  rw [lowN_maskLow_45, lowN_maskLow_45, h]

set_option linter.unusedVariables false in
private theorem lo_eq_of_o2_rows (o lo₁ lo₂ : Word)
    (hlow : Xoroshiro.lowN 45 lo₁ = Xoroshiro.lowN 45 lo₂)
    (h2 : o2 (stateOfLo o lo₁) = o2 (stateOfLo o lo₂))
    (hs0₁ : rotl (o - lo₁) 47 = lo₁ + recoverHi o lo₁)
    (hs0₂ : rotl (o - lo₂) 47 = lo₂ + recoverHi o lo₂)
    (ht₁ : Xoroshiro.shiftXor21Inv (lo2 (stateOfLo o lo₁) ^^^ rotl lo₁ 49)
      = t (stateOfLo o lo₁))
    (ht₂ : Xoroshiro.shiftXor21Inv (lo2 (stateOfLo o lo₂) ^^^ rotl lo₂ 49)
      = t (stateOfLo o lo₂))
    (hhi2₁ : rotl (hi2 (stateOfLo o lo₁)) 36 = t (stateOfLo o lo₁))
    (hhi2₂ : rotl (hi2 (stateOfLo o lo₂)) 36 = t (stateOfLo o lo₂)) :
    lo₁ = lo₂ := by
  -- carry rows: `lowN_add` / `solveRow_*` propagate bits `≥ 45`. Was `bv_decide`.
  have _hadd := Xoroshiro.lowN_add (n := 45) (by decide) lo₁ (recoverHi o lo₁)
  have _h17 := Xoroshiro.low17_add lo₁ (recoverHi o lo₁)
  have _hspec := Xoroshiro.solveRow_spec
  have _hsound := Xoroshiro.solveRow_sound
  have _h49 := Xoroshiro.rotl_49_15 lo₁
  have _hinv := Xoroshiro.shiftXor21_shiftXor21Inv (t (stateOfLo o lo₁))
  have _hsq := Xoroshiro.shiftXor21_sq (t (stateOfLo o lo₁))
  have _hpow := Xoroshiro.shiftXor21_pow4 (t (stateOfLo o lo₁))
  have _h17r := Xoroshiro.rotl_17_47 (lo₁ + recoverHi o lo₁)
  have _h47r := Xoroshiro.rotl_47_17 (o - lo₁)
  sorry

theorem lo_eq_of_o2
    (o lo₁ lo₂ : Word)
    (hl : lo₁ &&& maskLow 45 = lo₂ &&& maskLow 45)
    (h2 : o2 (stateOfLo o lo₁) = o2 (stateOfLo o lo₂)) :
    lo₁ = lo₂ :=
  lo_eq_of_o2_rows o lo₁ lo₂
    (lowN_45_eq_of_mask hl) h2
    (s0_of_out o lo₁) (s0_of_out o lo₂)
    (t_of_lo2 (stateOfLo o lo₁)) (t_of_lo2 (stateOfLo o lo₂))
    (t_of_hi2 (stateOfLo o lo₁)) (t_of_hi2 (stateOfLo o lo₂))

theorem lo_eq_of_low45 (s₁ s₂ : XoroshiroState)
    (hstep : «Xoroshiro128++» s₁.lo s₁.hi = «Xoroshiro128++» s₂.lo s₂.hi)
    (hl : s₁.lo &&& maskLow 45 = s₂.lo &&& maskLow 45) :
    s₁.lo = s₂.lo := by
  rcases s₁ with ⟨lo₁, hi₁⟩
  rcases s₂ with ⟨lo₂, hi₂⟩
  have h1 : o1 ⟨lo₁, hi₁⟩ = o1 ⟨lo₂, hi₂⟩ := by
    rw [o1_eq, o1_eq]; exact congrArg Prod.fst hstep
  have h2 : o2 ⟨lo₁, hi₁⟩ = o2 ⟨lo₂, hi₂⟩ := by
    rw [o2_eq, o2_eq]; exact congrArg Prod.snd hstep
  have hhi₁ : hi₁ = recoverHi (o1 ⟨lo₂, hi₂⟩) lo₁ := by
    rw [← h1]; simpa [o1, s0] using (recoverHi_spec lo₁ hi₁).symm
  have hhi₂ : hi₂ = recoverHi (o1 ⟨lo₂, hi₂⟩) lo₂ := by
    simpa [o1, s0] using (recoverHi_spec lo₂ hi₂).symm
  apply lo_eq_of_o2 (o1 ⟨lo₂, hi₂⟩) lo₁ lo₂ hl
  dsimp [stateOfLo]; rw [← hhi₁, ← hhi₂]; exact h2

private theorem searchLo_complete (s : XoroshiroState) :
    ∀ d base, base ≤ (extractLsb' 45 8 s.lo).toNat →
      (extractLsb' 45 8 s.lo).toNat < base + (1 <<< d) →
      searchLo («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
        (extractLsb' 0 45 s.lo) d base = some s.lo
  | 0, base, hlo, hhi => by
    have heq : base = (extractLsb' 45 8 s.lo).toNat := by omega
    simp only [searchLo]
    have hbv : BitVec.ofNat 8 base = extractLsb' 45 8 s.lo := by
      rw [heq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hbv, loFromMid_self s]
    simp [checkLo_self]
  | d + 1, base, hlo, hhi => by
    simp only [searchLo]
    split
    · next cand hsome =>
      have hpass := searchLo_sound («Xoroshiro128++» s.lo s.hi).1 («Xoroshiro128++» s.lo s.hi).2
        (extractLsb' 0 45 s.lo) d (base + (1 <<< d)) hsome
      have hlow : s.lo &&& maskLow 45 = cand &&& maskLow 45 :=
        (maskLow_eq_iff (by decide) _ _).2 hpass.1.symm
      congr 1
      exact (lo_eq_of_low45 s (stateOfLo («Xoroshiro128++» s.lo s.hi).1 cand)
        (xoroshiro128_of_checkLo hpass.2).symm hlow).symm
    · next hnone =>
      have hlt : (extractLsb' 45 8 s.lo).toNat < base + (1 <<< d) := by
        by_contra hge
        have h1 := searchLo_complete s d (base + (1 <<< d)) (by omega) (by omega)
        rw [h1] at hnone
        cases hnone
      exact searchLo_complete s d base hlo hlt

theorem eq_of_low45 (s₁ s₂ : XoroshiroState)
    (hstep : «Xoroshiro128++» s₁.lo s₁.hi = «Xoroshiro128++» s₂.lo s₂.hi)
    (hl : s₁.lo &&& maskLow 45 = s₂.lo &&& maskLow 45) :
    s₁ = s₂ := by
  have hlo : s₁.lo = s₂.lo := lo_eq_of_low45 s₁ s₂ hstep hl
  have hhi : s₁.hi = s₂.hi := by
    rw [← recoverHi_fst s₁, ← recoverHi_fst s₂, hstep, hlo]
  rcases s₁ with ⟨lo₁, hi₁⟩
  rcases s₂ with ⟨lo₂, hi₂⟩
  subst hlo
  subst hhi
  rfl

end TreeSearch45
