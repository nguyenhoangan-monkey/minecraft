import Xoroshiro.Fiber
import Mathlib.Data.Nat.Find
import Std.Tactic.BVDecide
import Xoroshiro.WorldToDecoration

open BitVec

/-! # State extensionality -/

theorem XoroshiroState.ext_iff {s₁ s₂ : XoroshiroState} :
    s₁ = s₂ ↔ s₁.lo = s₂.lo ∧ s₁.hi = s₂.hi := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro h
    rcases s₁ with ⟨lo₁, hi₁⟩
    rcases s₂ with ⟨lo₂, hi₂⟩
    obtain ⟨hlo, hhi⟩ := h
    subst hlo
    subst hhi
    rfl

theorem XoroshiroState.ext {s₁ s₂ : XoroshiroState}
    (hlo : s₁.lo = s₂.lo) (hhi : s₁.hi = s₂.hi) : s₁ = s₂ :=
  XoroshiroState.ext_iff.2 ⟨hlo, hhi⟩

/-! ## Mask monotonicity -/

def maskLeOk : Bool :=
  (List.range 65).all fun m =>
    (List.range (m + 1)).all fun n => maskLow n &&& maskLow m == maskLow n

theorem maskLeOk_true : maskLeOk = true := by
  native_decide

theorem maskLow_and_of_le {n m : Nat} (hn : n ≤ m) (hm : m ≤ 64) :
    maskLow n &&& maskLow m = maskLow n := by
  have h := maskLeOk_true
  simp only [maskLeOk, List.all_eq_true, List.mem_range] at h
  have h1 := h m (Nat.lt_succ_of_le hm)
  have h2 := h1 n (Nat.lt_succ_of_le hn)
  simpa [beq_iff_eq] using h2

theorem and_mask_mono {n m : Nat} (hn : n ≤ m) (hm : m ≤ 64) (x : Word) :
    x &&& maskLow n = (x &&& maskLow m) &&& maskLow n := by
  have hcomm : maskLow m &&& maskLow n = maskLow n := by
    rw [BitVec.and_comm, maskLow_and_of_le hn hm]
  calc
    x &&& maskLow n = x &&& (maskLow m &&& maskLow n) := by rw [hcomm]
    _ = (x &&& maskLow m) &&& maskLow n := by rw [← BitVec.and_assoc]

theorem low_imp_lower {n m : Nat} (hn : n ≤ m) (hm : m ≤ 64) (x y : Word)
    (h : x &&& maskLow m = y &&& maskLow m) : x &&& maskLow n = y &&& maskLow n := by
  rw [and_mask_mono hn hm x, and_mask_mono hn hm y, h]

/-! ## Rotation windows -/

theorem extractLsb'_rotl (x : Word) (r n : Nat) (hr : r ≤ 64) (hn : n ≤ r) :
    extractLsb' 0 n (rotl x r) = extractLsb' (64 - r) n x := by
  apply eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi (Nat.le_trans hn hr)
  simp only [rotl, getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_rotateLeft]
  by_cases hfull : r = 64
  · subst hfull
    simp [show ¬ i < (0 : Nat) by omega, hi64]
  · have hlt : r < 64 := Nat.lt_of_le_of_ne hr hfull
    rw [Nat.mod_eq_of_lt hlt]
    have hir : i < r := Nat.lt_of_lt_of_le hi hn
    simp [hir]


def carryInto (x y : Word) (i : Nat) : Bool :=
  ((extractLsb' 0 i x).setWidth (i + 1) + (extractLsb' 0 i y).setWidth (i + 1)).getLsbD i

theorem sum_window_47_17 (x y : Word) :
    extractLsb' 47 17 (x + y)
      = extractLsb' 47 17 x + extractLsb' 47 17 y
        + (if carryInto x y 47 then (1 : BitVec 17) else 0) := by
  unfold carryInto; bv_decide

/-! ## Step lemmas not used by the fiber -/

/-- Same state the imported `next64` writes. -/
def xoroState (s : XoroshiroState) : XoroshiroState where
  lo := lo2 s
  hi := hi2 s

theorem xoroState_eq_next64 (s : XoroshiroState) : xoroState s = (next64 s).2 := by
  unfold xoroState lo2 hi2 tOf; rfl

theorem next64Twice_parts (s : XoroshiroState) : next64Twice s = (o1 s, o2 s) :=
  Prod.ext (o1_eq_step s).symm (o2_eq_step s).symm

/-- Anchor: one fully-reduced step, so a later refactor that drifts is caught. -/
theorem anchor_step :
    next64Twice ⟨0x0123456789abcdef, 0xfedcba9876543210⟩
      = (0x0123456789abcdee, 0xa06b17e864202464) := by
  native_decide

theorem step_out1 (s : XoroshiroState) :
    (next64Twice s).1 = rotl (s.lo + s.hi) 17 + s.lo := by
  rw [← o1_eq_step, o1, s0]

theorem step_out2_state (s : XoroshiroState) :
    let t := s.hi ^^^ s.lo
    let newLo := rotl s.lo 49 ^^^ t ^^^ (t <<< 21)
    let newHi := rotl t 28
    (next64Twice s).2 = rotl (newLo + newHi) 17 + newLo := by
  rw [← o2_eq_step]
  simp [o2, s1, lo2, hi2, tOf]

/-! # Slice & `d17` analysis -/

def d17 (s : XoroshiroState) : BitVec 17 := extractLsb' 47 17 (s.lo + s.hi)

theorem rotl17_low (x : Word) : extractLsb' 0 17 (rotl x 17) = extractLsb' 47 17 x :=
  extractLsb'_rotl x 17 17 (by decide) (by decide)

theorem d17_eq (s : XoroshiroState) :
    d17 s = extractLsb' 0 17 (next64Twice s).1 - extractLsb' 0 17 s.lo := by
  rw [← o1_eq_step]
  rcases s with ⟨lo, hi⟩
  unfold d17 o1 s0 rotl; bv_decide

theorem d17_of_out1_low17 (s₁ s₂ : XoroshiroState)
    (hout : (next64Twice s₁).1 = (next64Twice s₂).1)
    (hl : extractLsb' 0 17 s₁.lo = extractLsb' 0 17 s₂.lo) :
    d17 s₁ = d17 s₂ := by
  rw [d17_eq, d17_eq, hout, hl]

theorem d17_unique_of_out1 {n : Nat} (hn : 17 ≤ n) (h64 : n ≤ 64)
    (s₁ s₂ : XoroshiroState)
    (hout : (next64Twice s₁).1 = (next64Twice s₂).1)
    (hl : s₁.lo &&& maskLow n = s₂.lo &&& maskLow n) :
    d17 s₁ = d17 s₂ := by
  apply d17_of_out1_low17 s₁ s₂ hout
  exact (maskLow_eq_iff_extractLsb' (by decide) _ _).1 (low_imp_lower hn h64 _ _ hl)

theorem d17_carry (s : XoroshiroState) :
    d17 s
      = extractLsb' 47 17 s.lo + extractLsb' 47 17 s.hi
        + (if carryInto s.lo s.hi 47 then (1 : BitVec 17) else 0) := by
  unfold d17
  exact sum_window_47_17 s.lo s.hi

theorem anchor_d17 :
    d17 ⟨0x0123456789abcdef, 0xfedcba9876543210⟩ = 0x1ffff := by
  unfold d17; native_decide

/-! ## Fiber side-experiments (not used by the low-45 basis) -/

def hiCol₁ : XoroshiroState where
  lo := 0xf98d0f5656c92735
  hi := 0xf888a401dc81e5dc

def hiCol₂ : XoroshiroState where
  lo := 0xf98d0f56562b0d22
  hi := 0x05922401dd20003e

def HighDetermines (n : Nat) : Prop :=
  ∀ s₁ s₂ : XoroshiroState,
    next64Twice s₁ = next64Twice s₂ →
    s₁.lo >>> (64 - n) = s₂.lo >>> (64 - n) →
    s₁.lo = s₂.lo

theorem not_HighDetermines_40 : ¬ HighDetermines 40 := by
  intro hd
  have stepEq : next64Twice hiCol₁ = next64Twice hiCol₂ := by native_decide
  have highEq : hiCol₁.lo >>> 24 = hiCol₂.lo >>> 24 := by unfold hiCol₁ hiCol₂; native_decide
  have ne : hiCol₁.lo ≠ hiCol₂.lo := by unfold hiCol₁ hiCol₂; native_decide
  exact ne (hd hiCol₁ hiCol₂ stepEq highEq)

def sparse17₁ : XoroshiroState where
  lo := 11248635376372277944
  hi := 10383088529294729827

def sparse17₂ : XoroshiroState where
  lo := 6882143377098269368
  hi := 14749613842258918411

theorem not_MaskDetermines_low17_or_bit44 :
    ¬ MaskDetermines (0x10000001ffff#64) := by
  intro hd
  have stepEq : next64Twice sparse17₁ = next64Twice sparse17₂ := by native_decide
  have maskEq : sparse17₁.lo &&& 0x10000001ffff#64 = sparse17₂.lo &&& 0x10000001ffff#64 := by
    unfold sparse17₁ sparse17₂; native_decide
  have ne : sparse17₁.lo ≠ sparse17₂.lo := by unfold sparse17₁ sparse17₂; native_decide
  exact ne (hd sparse17₁ sparse17₂ stepEq maskEq)


/-- Agreeing on `lo[0:48)` and on `out₁` does not preserve `out₂`. -/
theorem no_upward_cone :
    let s : XoroshiroState := ⟨0x0123456789abcdef, 0xfedcba9876543210⟩
    let lo' : Word := 0x0122456789abcdef
    let o1v := (next64Twice s).1
    let o2v := (next64Twice s).2
    let s' : XoroshiroState := unscrambleState o1v lo'
    let o2' := (next64Twice s').2
    s.lo &&& maskLow 48 = lo' &&& maskLow 48 ∧ unscramble o1v s.lo = s.hi ∧ o2v &&& 1 ≠ o2' &&& 1 := by
  native_decide

/-- A pure bit-44 differential on `lo` is not a collision. -/
theorem no_delta_only_bit44 (lo hi₁ hi₂ : Word)
    (h1 : o1 ⟨lo, hi₁⟩ = o1 ⟨lo ^^^ 0x100000000000#64, hi₂⟩)
    (h2 : o2 ⟨lo, hi₁⟩ = o2 ⟨lo ^^^ 0x100000000000#64, hi₂⟩) : False := by
  unfold o1 s0 rotl at h1
  unfold o2 s1 lo2 hi2 tOf rotl at h2
  bv_decide (config := { timeout := 60, solverMode := .counterexample, trimProofs := false })


/-! ## SplitMix64 seeding `unmix64` / `xSetSeedPrev`) -/

def xoroStatePrev (s : XoroshiroState) : XoroshiroState :=
  let t := rotl s.hi 36
  let lo0 := rotl (s.lo ^^^ t ^^^ (t <<< 21)) 15
  ⟨lo0, t ^^^ lo0⟩

theorem xoroStatePrev_left (s : XoroshiroState) :
    xoroStatePrev (xoroState s) = s := by
  rcases s with ⟨lo, hi⟩
  apply XoroshiroState.ext
  · unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide
  · unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide

theorem xoroStatePrev_right (s : XoroshiroState) :
    xoroState (xoroStatePrev s) = s := by
  rcases s with ⟨lo, hi⟩
  apply XoroshiroState.ext
  · unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide
  · unfold xoroStatePrev xoroState lo2 hi2 tOf rotl; bv_decide

def kMix2Inv : Word := 0x319642b2d24d8ec3
def kMix1Inv : Word := 0x96de1b173f119089

def invXorShr30 (y : Word) : Word :=
  let y := y ^^^ (y >>> 30)
  y ^^^ (y >>> 60)

def invXorShr27 (y : Word) : Word :=
  let y := y ^^^ (y >>> 27)
  y ^^^ (y >>> 54)

def invXorShr31 (y : Word) : Word :=
  let y := y ^^^ (y >>> 31)
  y ^^^ (y >>> 62)

def unmix64 (y : Word) : Word :=
  let y := invXorShr31 y * kMix2Inv
  invXorShr30 (invXorShr27 y * kMix1Inv)

theorem invXorShr30_spec (x : Word) : invXorShr30 (x ^^^ (x >>> 30)) = x := by
  unfold invXorShr30; bv_decide

theorem invXorShr27_spec (x : Word) : invXorShr27 (x ^^^ (x >>> 27)) = x := by
  unfold invXorShr27; bv_decide

theorem invXorShr31_spec (x : Word) : invXorShr31 (x ^^^ (x >>> 31)) = x := by
  unfold invXorShr31; bv_decide

theorem kMix1_mul_inv : kMix1 * kMix1Inv = 1 := by
  native_decide

theorem kMix2_mul_inv : kMix2 * kMix2Inv = 1 := by
  native_decide

theorem mul_kMix1_inv (z : Word) : (z * kMix1) * kMix1Inv = z := by
  rw [BitVec.mul_assoc, kMix1_mul_inv]; simp

theorem mul_kMix2_inv (z : Word) : (z * kMix2) * kMix2Inv = z := by
  rw [BitVec.mul_assoc, kMix2_mul_inv]; simp

theorem unmix64_mix64 (x : Word) : unmix64 (mix64 x) = x := by
  simp only [unmix64, mix64, invXorShr31_spec, mul_kMix2_inv,
    invXorShr27_spec, mul_kMix1_inv, invXorShr30_spec]

theorem invXorShr30_inv (y : Word) :
    invXorShr30 y ^^^ (invXorShr30 y >>> 30) = y := by
  unfold invXorShr30; bv_decide

theorem invXorShr27_inv (y : Word) :
    invXorShr27 y ^^^ (invXorShr27 y >>> 27) = y := by
  unfold invXorShr27; bv_decide

theorem invXorShr31_inv (y : Word) :
    invXorShr31 y ^^^ (invXorShr31 y >>> 31) = y := by
  unfold invXorShr31; bv_decide

theorem kMix1Inv_mul : kMix1Inv * kMix1 = 1 := by
  rw [BitVec.mul_comm, kMix1_mul_inv]

theorem kMix2Inv_mul : kMix2Inv * kMix2 = 1 := by
  rw [BitVec.mul_comm, kMix2_mul_inv]

theorem mul_inv_kMix1 (z : Word) : (z * kMix1Inv) * kMix1 = z := by
  rw [BitVec.mul_assoc, kMix1Inv_mul]; simp

theorem mul_inv_kMix2 (z : Word) : (z * kMix2Inv) * kMix2 = z := by
  rw [BitVec.mul_assoc, kMix2Inv_mul]; simp

theorem mix64_unmix64 (y : Word) : mix64 (unmix64 y) = y := by
  simp only [mix64, unmix64, invXorShr30_inv, mul_inv_kMix1, invXorShr27_inv,
    mul_inv_kMix2, invXorShr31_inv]

theorem xSetSeed_lo (seed : Word) : unmix64 (xSetSeed seed).lo ^^^ kSilver = seed := by
  simp only [xSetSeed, unmix64_mix64]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

def xSetSeedPrev (s : XoroshiroState) : Option Word :=
  let z := unmix64 s.lo
  if mix64 (z + kGolden) = s.hi then some (z ^^^ kSilver) else none

theorem xSetSeedPrev_eq_seed (seed : Word) :
    xSetSeedPrev (xSetSeed seed) = some seed := by
  unfold xSetSeedPrev xSetSeed
  have hunmix := unmix64_mix64 (seed ^^^ kSilver)
  simp only [hunmix]
  split
  · next _h =>
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · next h =>
      contradiction

/-! ## Java `nextLong` packing & decoration hash -/

def packJ (hi32 lo32 : BitVec 32) : Word :=
  hi32.signExtend 64 <<< 32 + lo32.signExtend 64

def unpackHi (res : Word) : BitVec 32 :=
  let lo := extractLsb' 0 32 res
  let raw := extractLsb' 32 32 res
  if lo.getLsbD 31 then raw + 1 else raw

def unpackLo (res : Word) : BitVec 32 := extractLsb' 0 32 res

theorem packJ_lo (h l : BitVec 32) : extractLsb' 0 32 (packJ h l) = l := by
  unfold packJ; bv_decide

theorem packJ_hi (h l : BitVec 32) :
    extractLsb' 32 32 (packJ h l) = h - (if l.getLsbD 31 then 1 else 0) := by
  unfold packJ; bv_decide

theorem unpack_pack_hi (h l : BitVec 32) : unpackHi (packJ h l) = h := by
  unfold unpackHi packJ; bv_decide

theorem unpack_pack_lo (h l : BitVec 32) : unpackLo (packJ h l) = l := by
  unfold unpackLo packJ; bv_decide

theorem nextLongJ_pack (s : XoroshiroState) :
    (nextLongJ s).1
      = packJ ((next64 s).1.extractLsb' 32 32)
          ((next64 (next64 s).2).1.extractLsb' 32 32) := by
  unfold nextLongJ packJ; rfl

theorem nextLongJ_lo (s : XoroshiroState) :
    unpackLo (nextLongJ s).1 = extractLsb' 32 32 (next64 (next64 s).2).1 := by
  rw [nextLongJ_pack, unpackLo, packJ_lo]

theorem nextLongJ_state (s : XoroshiroState) :
    (nextLongJ s).2 = (next64 (next64 s).2).2 := by
  unfold nextLongJ; rfl

theorem nextLongJ_state_twice (s : XoroshiroState) :
    (nextLongJ s).2 = xoroState (xoroState s) := by
  rw [nextLongJ_state, ← xoroState_eq_next64, ← xoroState_eq_next64]

def decorationSeedRaw (worldSeed chunkX chunkZ : Word) : Word :=
  let s := xSetSeed worldSeed
  let (r1, r2) := next64Twice s
  ((16 * chunkX) * (r1 ||| 1) + (16 * chunkZ) * (r2 ||| 1)) ^^^ worldSeed

theorem decoration_chunk_zero (w : Word) : decorationSeedRaw w 0 0 = w := by
  unfold decorationSeedRaw
  simp [BitVec.zero_mul, BitVec.mul_zero, BitVec.add_zero, BitVec.zero_xor]
