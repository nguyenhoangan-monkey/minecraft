import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

def shiftSum {w : ℕ} (X : BitVec w) (p₀ : ℕ) (ps : List ℕ) : BitVec w :=
  ps.foldl (fun acc p => acc + (X <<< p)) (X <<< p₀)

theorem hK1 : shiftSum (1#64) 0 [11,16,18,24,29,32,43,46] -
    shiftSum (1#64) 3 [6,9,13,21,26,34,36,39,51,53,55,62] = kMix1 := by decide

theorem hK2 : shiftSum (1#64) 9 [12,16,22,26,28,41,43,46,52,56,58,60,63] -
    shiftSum (1#64) 0 [2,4,20,24,32,34,38,54] = kMix2 := by decide

theorem mul_append_split' {m s : ℕ} (H : BitVec m) (Lo : BitVec s) (K : BitVec (m + s)) :
    (H ++ Lo) * K =
      (((0#m ++ Lo) * K).extractLsb' s m + H * K.setWidth m) ++ ((0#m ++ Lo) * K).extractLsb' 0 s := by
  apply BitVec.eq_of_toNat_eq
  have hl := Lo.isLt
  have hh := H.isLt
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  simp only [BitVec.toNat_mul, BitVec.toNat_append, BitVec.toNat_add, BitVec.extractLsb'_toNat,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  rw [← Nat.shiftLeft_add_eq_or_of_lt hl, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ hpos),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  set h := H.toNat
  set l := Lo.toNat
  set k := K.toNat
  have hdm := Nat.div_add_mod (l * k) (2 ^ s)
  set q := l * k / 2 ^ s
  set r := l * k % 2 ^ s
  have hr : r < 2 ^ s := Nat.mod_lt _ hpos
  have hpow : 2 ^ (m + s) = 2 ^ s * 2 ^ m := by rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow]
  have ha : l * k % (2 ^ s * 2 ^ m) % 2 ^ s = r := Nat.mod_mul_right_mod _ _ _
  have hb : l * k % (2 ^ s * 2 ^ m) / 2 ^ s = q % 2 ^ m := Nat.mod_mul_right_div_self _ _ _
  rw [ha, hb]
  have hd : (h * 2 ^ s + l) * k = r + 2 ^ s * (q + h * k) := by
    rw [add_mul, ← hdm]; ring
  rw [hd, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hc : (q % 2 ^ m + h * (k % 2 ^ m) % 2 ^ m) % 2 ^ m = (q + h * k) % 2 ^ m := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.add_mod]
  rw [Nat.mod_mod, hc]
  ring

theorem xorShr30_v0World_split' (x0 : u64) (δ : BitVec 2) :
    ((x0 ^^^ v0World δ) ^^^ ((x0 ^^^ v0World δ) >>> 30) : u64) =
      ((x0 ^^^ (x0 >>> 30)).extractLsb' 58 6 ^^^ δ.setWidth 6) ++
        (x0 ^^^ (x0 >>> 30)).extractLsb' 0 58 := by
  have hδ : ∀ j, 2 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
  have hx : ∀ j, 64 ≤ j → x0.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge x0 j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [v0World, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h58 : i < 58
  · simp only [h58, decide_true, Bool.true_and, ↓reduceIte]
    by_cases h28 : i < 28
    · simp [h28, show 30 + i < 58 by omega, show 30 + i < 64 by omega,
        hδ (30 + i - 28) (by omega)]
    · by_cases h30 : i < 30
      · by_cases h29 : i = 28
        · subst h29
          simp
          cases δ[0] <;> cases x0[58] <;> rfl
        · have : i = 29 := by omega
          subst this
          simp
          cases δ[1] <;> cases x0[59] <;> rfl
      · by_cases h34 : 30 + i < 64
        · simp [h28, show ¬ 30 + i < 58 by omega, h34, h58,
            show i - 28 < 64 by omega, show 30 + i - 28 < 64 by omega,
            show 30 + i - 58 < 64 by omega, hδ (i - 28) (by omega),
            hδ (30 + i - 28) (by omega), hδ (30 + i - 58) (by omega)]
        · simp [h28, h34, h58, show i - 28 < 64 by omega, hδ (i - 28) (by omega)]
  · simp only [h58, decide_false, Bool.false_and, ↓reduceIte]
    simp [show ¬ 30 + i < 64 by omega, show ¬ i < 28 by omega, hδ (i - 28) (by omega),
      hx (30 + i) (by omega),
      show i - 28 < 64 by omega, show i - 58 < 64 by omega, show i - 58 < 6 by omega,
      show 58 + (i - 58) = i by omega]

theorem xorShr27_append_split' (bTop : BitVec 6) (bLow : u64) :
    (((bTop ++ bLow.extractLsb' 0 58) ^^^ ((bTop ++ bLow.extractLsb' 0 58) >>> 27)) : u64) =
      (bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)) ++
        (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31 := by
  have hT : ∀ j, 6 ≤ j → bTop.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge bTop j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h31 : i < 31
  · simp [h31, show i < 58 by omega, show 27 + i < 58 by omega, show 27 + i < 64 by omega]
  · by_cases h37 : i < 37
    · simp [h31, h37, show i < 58 by omega, show ¬ 27 + i < 58 by omega,
        show 27 + i < 64 by omega, show i - 31 < 6 by omega, show 27 + i - 58 = i - 31 by omega,
        show 27 + i - 58 < 6 by omega, show 31 + (i - 31) = i by omega]
    · by_cases h58 : i < 58
      · simp [h31, h37, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
          show i - 31 - 6 < 21 by omega, show 37 + (i - 31 - 6) = i by omega,
          show i - 31 < 27 by omega, show i - 31 < 33 by omega, hT (27 + i - 58) (by omega)]
      · simp [h31, h37, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
          show ¬ i - 31 - 6 < 21 by omega, show ¬ i - 31 < 27 by omega,
          show i - 31 - 6 - 21 = i - 58 by omega, show i - 58 < 6 by omega,
          show i - 31 < 33 by omega, show i - 58 < 64 by omega, hT (27 + i - 58) (by omega)]

theorem hC6' (x0 : u64) (δ : BitVec 2) :
    mix64 (x0 ^^^ v0World δ) =
      (let a0 : u64 := x0 ^^^ (x0 >>> 30)
       let bLow : u64 := (0#6 ++ a0.extractLsb' 0 58) * kMix1
       let P2 : u64 := (0#33 ++ (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31) * kMix2
       let bTop : BitVec 6 :=
         bLow.extractLsb' 58 6 + (a0.extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
       let cTop : BitVec 33 :=
         bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)
       let d : u64 := (P2.extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ P2.extractLsb' 0 31
       d ^^^ (d >>> 31)) := by
  simp only [mix64]
  rw [xorShr30_v0World_split' x0 δ, mul_append_split' (m := 6) (s := 58) _ _ kMix1,
    xorShr27_append_split', mul_append_split' (m := 33) (s := 31) _ _ kMix2]
