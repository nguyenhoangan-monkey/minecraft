module

import Mathlib.Tactic.SplitIfs

public import Minecraft.Xoroshiro.Common
public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth

open CircuitIR CircuitSynth

namespace XoroshiroModel

-- ============================================================================
-- Bit-level arithmetic, carry, and rotation lemmas (self-contained)
-- ============================================================================

theorem testBit_eq (n i : Nat) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (n / 2 ^ i) % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    simp

theorem getLsbD_eq {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = decide ((x.toNat / 2 ^ i) % 2 = 1) :=
  testBit_eq x.toNat i

theorem getLsbD_of_ge {w : Nat} (x : BitVec w) {j : Nat} (hj : w ≤ j) :
    x.getLsbD j = false := by
  rw [getLsbD_eq]
  have hpow : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  have hlt : x.toNat < 2 ^ j := Nat.lt_of_lt_of_le x.isLt hpow
  rw [Nat.div_eq_of_lt hlt]
  simp

theorem mod_two_pow_succ (n i : Nat) :
    n % 2 ^ (i + 1) = n % 2 ^ i + ((n / 2 ^ i) % 2) * 2 ^ i := by
  have h1 : 2 ^ i * (n / 2 ^ i) + n % 2 ^ i = n := Nat.div_add_mod n (2 ^ i)
  have h2 : 2 * (n / 2 ^ i / 2) + (n / 2 ^ i) % 2 = n / 2 ^ i := Nat.div_add_mod (n / 2 ^ i) 2
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  have ha : n % 2 ^ i < 2 ^ i := Nat.mod_lt n (Nat.two_pow_pos i)
  have hb : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hlt : n % 2 ^ i + ((n / 2 ^ i) % 2) * 2 ^ i < 2 ^ (i + 1) := by
    rw [hpow]
    have hmul : ((n / 2 ^ i) % 2) * 2 ^ i ≤ 2 ^ i := by
      cases h : (n / 2 ^ i) % 2 with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        simp
    omega
  have hmul : 2 ^ i * (2 * (n / 2 ^ i / 2) + (n / 2 ^ i) % 2) =
      2 ^ (i + 1) * (n / 2 ^ i / 2) + ((n / 2 ^ i) % 2) * 2 ^ i := by
    rw [hpow, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ i) ((n / 2 ^ i) % 2)]
  rw [← h2, hmul] at h1
  have hdecomp : n = 2 ^ (i + 1) * (n / 2 ^ i / 2) + (n % 2 ^ i + ((n / 2 ^ i) % 2) * 2 ^ i) := by
    omega
  conv =>
   lhs
   rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem div_mod_two_of_mod_two_pow (n w i : Nat) (hi : i < w) :
    ((n % 2 ^ w) / 2 ^ i) % 2 = (n / 2 ^ i) % 2 := by
  have hw : w = i + 1 + (w - (i + 1)) := by omega
  have hpow : 2 ^ w = 2 ^ i * (2 * 2 ^ (w - (i + 1))) := by
    conv =>
      lhs
      rw [hw, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
  have hdiv : n = 2 ^ i * ((2 * 2 ^ (w - (i + 1))) * (n / 2 ^ w)) + n % 2 ^ w := by
    have h := Nat.div_add_mod n (2 ^ w)
    conv at h =>
      lhs
      lhs
      lhs
      rw [hpow]
    rw [Nat.mul_assoc] at h
    exact h.symm
  conv =>
    rhs
    rw [hdiv]
  rw [Nat.mul_add_div (Nat.two_pow_pos i), Nat.mul_assoc, Nat.mul_add_mod]

def carryIn {w : Nat} (x y : BitVec w) (i : Nat) : Bool :=
  decide (2 ^ i ≤ x.toNat % 2 ^ i + y.toNat % 2 ^ i)

theorem carryIn_zero {w : Nat} (x y : BitVec w) :
    carryIn x y 0 = false := by
  simp [carryIn, Nat.mod_one]

theorem getLsbD_add_eq {w : Nat} (x y : BitVec w) (i : Nat) (hi : i < w) :
    (x + y).getLsbD i = Bool.xor (Bool.xor (x.getLsbD i) (y.getLsbD i)) (carryIn x y i) := by
  rw [getLsbD_eq, getLsbD_eq, getLsbD_eq, BitVec.toNat_add,
      div_mod_two_of_mod_two_pow _ w i hi]
  have hx := Nat.div_add_mod x.toNat (2 ^ i)
  have hy := Nat.div_add_mod y.toNat (2 ^ i)
  have hsum : x.toNat + y.toNat =
      2 ^ i * (x.toNat / 2 ^ i + y.toNat / 2 ^ i) + (x.toNat % 2 ^ i + y.toNat % 2 ^ i) := by
    rw [Nat.mul_add]
    omega
  rw [hsum, Nat.mul_add_div (Nat.two_pow_pos i)]
  have hlt1 : x.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hlt2 : y.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  unfold carryIn
  by_cases hc : 2 ^ i ≤ x.toNat % 2 ^ i + y.toNat % 2 ^ i
  · have hdiv1 : (x.toNat % 2 ^ i + y.toNat % 2 ^ i) / 2 ^ i = 1 := by
      have hdecomp : x.toNat % 2 ^ i + y.toNat % 2 ^ i =
          2 ^ i * 1 + (x.toNat % 2 ^ i + y.toNat % 2 ^ i - 2 ^ i) := by omega
      rw [hdecomp, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt (by omega)]
    rw [hdiv1, decide_eq_true hc]
    have hmx : (x.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hmy : (y.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : (x.toNat / 2 ^ i) % 2 = 1 <;> by_cases h2 : (y.toNat / 2 ^ i) % 2 = 1 <;>
      simp [h1, h2] <;> omega
  · have hdiv0 : (x.toNat % 2 ^ i + y.toNat % 2 ^ i) / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hdiv0, decide_eq_false hc]
    have hmx : (x.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hmy : (y.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : (x.toNat / 2 ^ i) % 2 = 1 <;> by_cases h2 : (y.toNat / 2 ^ i) % 2 = 1 <;>
      simp [h1, h2] <;> omega

theorem carryIn_succ {w : Nat} (x y : BitVec w) (i : Nat) :
    carryIn x y (i + 1) = carry3Val (x.getLsbD i) (y.getLsbD i) (carryIn x y i) := by
  unfold carryIn carry3Val
  rw [getLsbD_eq, getLsbD_eq, mod_two_pow_succ x.toNat i, mod_two_pow_succ y.toNat i]
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlt1 : x.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hlt2 : y.toNat % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hmx : (x.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hmy : (y.toNat / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : (x.toNat / 2 ^ i) % 2 = 1 <;>
  by_cases h2 : (y.toNat / 2 ^ i) % 2 = 1 <;>
  by_cases hc : 2 ^ i ≤ x.toNat % 2 ^ i + y.toNat % 2 ^ i
  all_goals
    have hx0 : (x.toNat / 2 ^ i) % 2 = 0 ∨ (x.toNat / 2 ^ i) % 2 = 1 := by omega
    have hy0 : (y.toNat / 2 ^ i) % 2 = 0 ∨ (y.toNat / 2 ^ i) % 2 = 1 := by omega
    rcases hx0 with hx | hx <;> rcases hy0 with hy | hy <;>
      simp_all
    omega

theorem getLsbD_carry {w : Nat} (x y : BitVec w) (i : Nat) (hi : i < w) :
    (carry x y).getLsbD i = carryIn x y (i + 1) := by
  unfold carry
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  rw [getLsbD_add_eq x y i hi, carryIn_succ x y i]
  unfold carry3Val
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases carryIn x y i <;> rfl

theorem getLsbD_carry_zero {w : Nat} (x y : BitVec w) (h0 : 0 < w) :
    (carry x y).getLsbD 0 = carry2Val (x.getLsbD 0) (y.getLsbD 0) := by
  rw [getLsbD_carry x y 0 h0, carryIn_succ x y 0, carryIn_zero]
  simp [carry2Val, carry3Val]

theorem getLsbD_carry_succ {w : Nat} (x y : BitVec w) (i : Nat)
    (hi : i < w) (hpos : 0 < i) :
    (carry x y).getLsbD i =
      carry3Val (x.getLsbD i) (y.getLsbD i) ((carry x y).getLsbD (i - 1)) := by
  rw [getLsbD_carry x y i hi, carryIn_succ x y i, getLsbD_carry x y (i - 1) (by omega)]
  have heq : i - 1 + 1 = i := by omega
  rw [heq]

theorem getLsbD_add_with_carry {w : Nat} (x y : BitVec w) (i : Nat) (hi : i < w) :
    (x + y).getLsbD i =
      if i == 0 then Bool.xor (x.getLsbD i) (y.getLsbD i)
      else Bool.xor (Bool.xor (x.getLsbD i) (y.getLsbD i)) ((carry x y).getLsbD (i - 1)) := by
  rw [getLsbD_add_eq x y i hi]
  by_cases h0 : i = 0
  · subst h0
    simp [carryIn_zero]
  · simp only [beq_iff_eq, h0, ite_false]
    rw [getLsbD_carry x y (i - 1) (by omega)]
    have heq : i - 1 + 1 = i := by omega
    rw [heq]

theorem getLsbD_rotl {w : Nat} (x : BitVec w) (k i : Nat) (hk : k < w) (hi : i < w) :
    (rotl x k).getLsbD i = x.getLsbD ((i + w - k % w) % w) := by
  unfold rotl
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hkmod : k % w = k := Nat.mod_eq_of_lt hk
  rw [hkmod]
  by_cases hlt : i < k
  · have h1 : (w - k) + i = (i + w - k) % w := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h2 : i + (w - k) = (i + w - k) % w := by omega
    simp [hi, hlt, h1]
  · have h1 : x.getLsbD ((w - k) + i) = false := getLsbD_of_ge x (by omega)
    have h2 : x.getLsbD (i + (w - k)) = false := getLsbD_of_ge x (by omega)
    have hmod : (i + w - k) % w = i - k := by
      have heq : i + w - k = w + (i - k) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp [hi, hlt, h1, hmod]

-- ============================================================================
-- GF(2) inner product with basis unit vectors
-- ============================================================================

theorem getLsbD_one_shiftLeft' {n : Nat} (r j : Nat) (hr : r < n) :
    (1#n <<< r).getLsbD j = decide (r = j) := by
  rw [BitVec.getLsbD_shiftLeft]
  have h0 : 0 < n := by omega
  by_cases h : r = j
  · subst h
    have h1 : (1#n).getLsbD 0 = true := by
      rw [BitVec.getLsbD_one]; simp [h0]
    simp [hr, h1]
  · by_cases hj : j < n
    · by_cases hlt : j < r
      · simp [hj, hlt, h]
      · have h1 : (1#n).getLsbD (j - r) = false := by
          rw [BitVec.getLsbD_one]; simp [show j - r ≠ 0 by omega]
        simp [hj, hlt, h, h1]
    · simp [hj, h]

theorem gf2DotAux_one_shiftLeft {m : Nat} (k j : Nat) (v : BitVec m) (hj : j < m) :
    gf2DotAux k (1#m <<< j) v = if j < k then v.getLsbD j else false := by
  induction k with
  | zero => simp [gf2DotAux]
  | succ k ih =>
    simp only [gf2DotAux, ih, getLsbD_one_shiftLeft' j k hj]
    by_cases hlt : j < k
    · have hne : j ≠ k := by omega
      have hlt' : j < k + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : j = k
      · subst heq; simp
      · have hlt' : ¬ j < k + 1 := by omega
        simp [hlt, heq, hlt']

theorem gf2Dot_one_shiftLeft {m : Nat} (j : Nat) (v : BitVec m) (hj : j < m) :
    gf2Dot (1#m <<< j) v = v.getLsbD j := by
  rw [gf2Dot, gf2DotAux_one_shiftLeft m j v hj, ite_eq_left hj]

-- ============================================================================
-- Packing the 6 basis registers `(l, h, a, b, A, B)` of `Trace w`
-- ============================================================================

@[expose] public def packBasis {w : Nat} (tr : Trace w) : BitVec (6 * w) :=
  BitVec.cast (by omega) (tr.B ++ (tr.A ++ (tr.b ++ (tr.a ++ (tr.h ++ tr.l)))))

theorem eval_basis_0 {w : Nat} (tr : Trace w) (i : Nat) (hi : i < w) :
    gf2Dot (xoroshiroBasis w 0 i) (packBasis tr) = tr.l.getLsbD i := by
  unfold xoroshiroBasis
  rw [gf2Dot_one_shiftLeft _ _ (by omega)]
  simp only [packBasis, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  split_ifs <;> try omega
  simp

theorem eval_basis_1 {w : Nat} (tr : Trace w) (i : Nat) (hi : i < w) :
    gf2Dot (xoroshiroBasis w 1 i) (packBasis tr) = tr.h.getLsbD i := by
  unfold xoroshiroBasis
  rw [gf2Dot_one_shiftLeft _ _ (by omega)]
  simp only [packBasis, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  split_ifs <;> try omega
  congr 1; omega

theorem eval_basis_2 {w : Nat} (tr : Trace w) (i : Nat) (hi : i < w) :
    gf2Dot (xoroshiroBasis w 2 i) (packBasis tr) = tr.a.getLsbD i := by
  unfold xoroshiroBasis
  rw [gf2Dot_one_shiftLeft _ _ (by omega)]
  simp only [packBasis, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  split_ifs <;> try omega
  congr 1; omega

theorem eval_basis_3 {w : Nat} (tr : Trace w) (i : Nat) (hi : i < w) :
    gf2Dot (xoroshiroBasis w 3 i) (packBasis tr) = tr.b.getLsbD i := by
  unfold xoroshiroBasis
  rw [gf2Dot_one_shiftLeft _ _ (by omega)]
  simp only [packBasis, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  split_ifs <;> try omega
  congr 1; omega

theorem eval_basis_4 {w : Nat} (tr : Trace w) (i : Nat) (hi : i < w) :
    gf2Dot (xoroshiroBasis w 4 i) (packBasis tr) = tr.A.getLsbD i := by
  unfold xoroshiroBasis
  rw [gf2Dot_one_shiftLeft _ _ (by omega)]
  simp only [packBasis, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  split_ifs <;> try omega
  congr 1; omega

theorem eval_basis_5 {w : Nat} (tr : Trace w) (i : Nat) (hi : i < w) :
    gf2Dot (xoroshiroBasis w 5 i) (packBasis tr) = tr.B.getLsbD i := by
  unfold xoroshiroBasis
  rw [gf2Dot_one_shiftLeft _ _ (by omega)]
  simp only [packBasis, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  split_ifs <;> try omega
  congr 1; omega

-- ============================================================================
-- Row-by-row agreement between `xoroshiroSystem` and `mkTrace`
-- ============================================================================

theorem eval_rowL (w a b c d : Nat) (ha : a < w) (lo hi : BitVec w)
    (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    gf2Dot (xoroshiroRowL w a b i) (packBasis tr) = tr.L.getLsbD i := by
  intro tr
  have hrot : (i + w - a % w) % w < w := Nat.mod_lt _ (by omega)
  unfold xoroshiroRowL
  by_cases hbi : b ≤ i
  · simp only [hbi, ite_true, gf2Dot_xor]
    rw [eval_basis_0 tr _ hrot, eval_basis_0 tr i h, eval_basis_1 tr i h,
        eval_basis_0 tr (i - b) (by omega), eval_basis_1 tr (i - b) (by omega)]
    have hL : tr.L = rotl lo a ^^^ (lo ^^^ hi) ^^^ ((lo ^^^ hi) <<< b) := rfl
    have hl : tr.l = lo := rfl
    have hh : tr.h = hi := rfl
    rw [hL, hl, hh]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h, decide_true, Bool.true_and,
               show ¬ i < b by omega, decide_false, Bool.not_false, Bool.true_and]
    rw [getLsbD_rotl lo a i ha h]
    cases lo.getLsbD ((i + w - a % w) % w) <;> cases lo.getLsbD i <;>
      cases hi.getLsbD i <;> cases lo.getLsbD (i - b) <;> cases hi.getLsbD (i - b) <;> rfl
  · simp only [hbi, ite_false, gf2Dot_xor]
    rw [eval_basis_0 tr _ hrot, eval_basis_0 tr i h, eval_basis_1 tr i h]
    have hL : tr.L = rotl lo a ^^^ (lo ^^^ hi) ^^^ ((lo ^^^ hi) <<< b) := rfl
    have hl : tr.l = lo := rfl
    have hh : tr.h = hi := rfl
    rw [hL, hl, hh]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h, decide_true, Bool.true_and,
               show i < b by omega, Bool.not_true, Bool.false_and, Bool.xor_false]
    rw [getLsbD_rotl lo a i ha h]
    cases lo.getLsbD ((i + w - a % w) % w) <;> cases lo.getLsbD i <;> cases hi.getLsbD i <;> rfl

theorem eval_rowH (w a b c d : Nat) (hc : c < w) (lo hi : BitVec w)
    (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    gf2Dot (xoroshiroRowH w c i) (packBasis tr) = tr.H.getLsbD i := by
  intro tr
  have hrot : (i + w - c % w) % w < w := Nat.mod_lt _ (by omega)
  unfold xoroshiroRowH
  rw [gf2Dot_xor, eval_basis_0 tr _ hrot, eval_basis_1 tr _ hrot]
  have hH : tr.H = rotl (lo ^^^ hi) c := rfl
  have hl : tr.l = lo := rfl
  have hh : tr.h = hi := rfl
  rw [hH, hl, hh, getLsbD_rotl (lo ^^^ hi) c i hc h, BitVec.getLsbD_xor]

theorem eval_rowS1 (w a b c d : Nat) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    gf2Dot (xoroshiroRowS1 w i) (packBasis tr) = tr.s.getLsbD i := by
  intro tr
  unfold xoroshiroRowS1
  have hs : tr.s = tr.l + tr.h := rfl
  have ha : tr.a = carry tr.l tr.h := rfl
  rw [hs, getLsbD_add_with_carry tr.l tr.h i h, ← ha]
  by_cases h0 : i = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, gf2Dot_xor]
    rw [eval_basis_0 tr 0 h, eval_basis_1 tr 0 h]
  · simp only [beq_iff_eq, h0, ite_false, gf2Dot_xor]
    rw [eval_basis_0 tr i h, eval_basis_1 tr i h, eval_basis_2 tr (i - 1) (by omega)]

theorem eval_rowS2 (w a b c d : Nat) (ha : a < w) (hc : c < w) (lo hi : BitVec w)
    (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    gf2Dot (xoroshiroRowS2 w a b c i) (packBasis tr) = tr.S.getLsbD i := by
  intro tr
  unfold xoroshiroRowS2
  have hS : tr.S = tr.L + tr.H := rfl
  have hA : tr.A = carry tr.L tr.H := rfl
  rw [hS, getLsbD_add_with_carry tr.L tr.H i h, ← hA]
  by_cases h0 : i = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, gf2Dot_xor]
    rw [eval_rowL w a b c d ha lo hi 0 h, eval_rowH w a b c d hc lo hi 0 h]
  · simp only [beq_iff_eq, h0, ite_false, gf2Dot_xor]
    rw [eval_rowL w a b c d ha lo hi i h, eval_rowH w a b c d hc lo hi i h,
        eval_basis_4 tr (i - 1) (by omega)]

theorem evalRow_at (w a b c d reg i : Nat) (hreg : reg < 12) (hi : i < w)
    (basis : BitVec (6 * w)) :
    (xoroshiroSystem w a b c d).evalRow basis (reg * w + i) =
      gf2Dot (xoroshiroRow w a b c d (reg * w + i)) basis := by
  have hlt : reg * w + i < 12 * w := by
    have h1 : (reg + 1) * w ≤ 12 * w := Nat.mul_le_mul_right w hreg
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  simp [LinearCarrySystem.evalRow, LinearCarrySystem.row, getAt, xoroshiroSystem, hlt]

theorem div_reg (w reg i : Nat) (hi : i < w) : (reg * w + i) / w = reg := by
  rw [Nat.mul_comm reg w, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]

theorem mod_reg (w reg i : Nat) (hi : i < w) : (reg * w + i) % w = i := by
  rw [Nat.mul_comm reg w, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem evalRow_0 (w a b c d : Nat) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (0 * w + i) = tr.l.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 0 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 0 i h, mod_reg w 0 i h]
  exact eval_basis_0 tr i h

theorem evalRow_1 (w a b c d : Nat) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (1 * w + i) = tr.h.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 1 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 1 i h, mod_reg w 1 i h]
  exact eval_basis_1 tr i h

theorem evalRow_2 (w a b c d : Nat) (ha : a < w) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (2 * w + i) = tr.L.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 2 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 2 i h, mod_reg w 2 i h]
  exact eval_rowL w a b c d ha lo hi i h

theorem evalRow_3 (w a b c d : Nat) (hc : c < w) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (3 * w + i) = tr.H.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 3 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 3 i h, mod_reg w 3 i h]
  exact eval_rowH w a b c d hc lo hi i h

theorem evalRow_4 (w a b c d : Nat) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (4 * w + i) = tr.a.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 4 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 4 i h, mod_reg w 4 i h]
  exact eval_basis_2 tr i h

theorem evalRow_5 (w a b c d : Nat) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (5 * w + i) = tr.s.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 5 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 5 i h, mod_reg w 5 i h]
  exact eval_rowS1 w a b c d lo hi i h

theorem evalRow_6 (w a b c d : Nat) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (6 * w + i) = tr.b.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 6 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 6 i h, mod_reg w 6 i h]
  exact eval_basis_3 tr i h

theorem evalRow_7 (w a b c d : Nat) (hd : d < w) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (7 * w + i) = tr.ω.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 7 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 7 i h, mod_reg w 7 i h]
  have hrot : (i + w - d % w) % w < w := Nat.mod_lt _ (by omega)
  have hω : tr.ω = rotl tr.s d + tr.l := rfl
  have hb : tr.b = carry (rotl tr.s d) tr.l := rfl
  rw [hω, getLsbD_add_with_carry (rotl tr.s d) tr.l i h, ← hb, getLsbD_rotl tr.s d i hd h]
  by_cases h0 : i = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, gf2Dot_xor]
    rw [eval_rowS1 w a b c d lo hi _ hrot, eval_basis_0 tr 0 h]
  · simp only [beq_iff_eq, h0, ite_false, gf2Dot_xor]
    rw [eval_rowS1 w a b c d lo hi _ hrot, eval_basis_0 tr i h, eval_basis_3 tr (i - 1) (by omega)]

theorem evalRow_8 (w a b c d : Nat) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (8 * w + i) = tr.A.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 8 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 8 i h, mod_reg w 8 i h]
  exact eval_basis_4 tr i h

theorem evalRow_9 (w a b c d : Nat) (ha : a < w) (hc : c < w) (lo hi : BitVec w)
    (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (9 * w + i) = tr.S.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 9 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 9 i h, mod_reg w 9 i h]
  exact eval_rowS2 w a b c d ha hc lo hi i h

theorem evalRow_10 (w a b c d : Nat) (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (10 * w + i) = tr.B.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 10 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 10 i h, mod_reg w 10 i h]
  exact eval_basis_5 tr i h

theorem evalRow_11 (w a b c d : Nat) (ha : a < w) (hc : c < w) (hd : d < w)
    (lo hi : BitVec w) (i : Nat) (h : i < w) :
    let tr := mkTrace w a b c d lo hi
    (xoroshiroSystem w a b c d).evalRow (packBasis tr) (11 * w + i) = tr.Ω.getLsbD i := by
  intro tr
  rw [evalRow_at w a b c d 11 i (by omega) h]
  simp only [xoroshiroRow, div_reg w 11 i h, mod_reg w 11 i h]
  have hrot : (i + w - d % w) % w < w := Nat.mod_lt _ (by omega)
  have hΩ : tr.Ω = rotl tr.S d + tr.L := rfl
  have hB : tr.B = carry (rotl tr.S d) tr.L := rfl
  rw [hΩ, getLsbD_add_with_carry (rotl tr.S d) tr.L i h, ← hB, getLsbD_rotl tr.S d i hd h]
  by_cases h0 : i = 0
  · subst h0
    simp only [beq_self_eq_true, ite_true, gf2Dot_xor]
    rw [eval_rowS2 w a b c d ha hc lo hi _ hrot, eval_rowL w a b c d ha lo hi 0 h]
  · simp only [beq_iff_eq, h0, ite_false, gf2Dot_xor]
    rw [eval_rowS2 w a b c d ha hc lo hi _ hrot, eval_rowL w a b c d ha lo hi i h,
        eval_basis_5 tr (i - 1) (by omega)]

-- ============================================================================
-- Master `SystemModel` for `From2NextLongs w a b c d`
-- ============================================================================

@[expose] public def extractObs {w a b c d : Nat} (y : BitVec w × BitVec w) :
    BitVec (xoroshiroSystem w a b c d).obs.length :=
  BitVec.cast (by simp [xoroshiroSystem]) (y.2 ++ y.1)

@[expose] public def packTarget {w a b c d : Nat}
    (v : BitVec (xoroshiroSystem w a b c d).targets.length) : BitVec w × BitVec w :=
  (BitVec.extractLsb' 0 w v, BitVec.extractLsb' w w v)

/-- Proved once for all bit widths `w` and shifts `a, c, d < w`:
    any circuit accepted by `c.check (xoroshiroSystem w a b c d)` yields a verified
    `From2NextLongsReconstructor w a b c d c.guesses.length`. -/
@[expose] public def xoroshiroModel (w a b c d : Nat) (ha : a < w) (hc : c < w) (hd : d < w) :
    SystemModel (xoroshiroSystem w a b c d) (From2NextLongs w a b c d) where
  basisOf    := fun (lo, hi) => packBasis (mkTrace w a b c d lo hi)
  extractObs := extractObs
  packTarget := packTarget
  carries_ok := by
    intro ⟨lo, hi⟩ rel hrel
    dsimp only [xoroshiroSystem, xoroshiroCarries] at hrel
    rw [List.mem_flatMap] at hrel
    rcases hrel with ⟨i, hi', hmem⟩
    rw [List.mem_range] at hi'
    have hrot : (i + w - d % w) % w < w := Nat.mod_lt _ (by omega)
    by_cases h0 : i = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · simp only [CarryRel.holds]
        rw [evalRow_4 w a b c d lo hi 0 hi', evalRow_0 w a b c d lo hi 0 hi',
            evalRow_1 w a b c d lo hi 0 hi']
        exact getLsbD_carry_zero _ _ hi'
      · simp only [CarryRel.holds]
        rw [evalRow_6 w a b c d lo hi 0 hi', evalRow_5 w a b c d lo hi _ hrot,
            evalRow_0 w a b c d lo hi 0 hi']
        have h := getLsbD_carry_zero (rotl (mkTrace w a b c d lo hi).s d)
          (mkTrace w a b c d lo hi).l hi'
        rw [getLsbD_rotl _ d 0 hd hi'] at h
        exact h
      · simp only [CarryRel.holds]
        rw [evalRow_8 w a b c d lo hi 0 hi', evalRow_2 w a b c d ha lo hi 0 hi',
            evalRow_3 w a b c d hc lo hi 0 hi']
        exact getLsbD_carry_zero _ _ hi'
      · simp only [CarryRel.holds]
        rw [evalRow_10 w a b c d lo hi 0 hi', evalRow_9 w a b c d ha hc lo hi _ hrot,
            evalRow_2 w a b c d ha lo hi 0 hi']
        have h := getLsbD_carry_zero (rotl (mkTrace w a b c d lo hi).S d)
          (mkTrace w a b c d lo hi).L hi'
        rw [getLsbD_rotl _ d 0 hd hi'] at h
        exact h
    · have hpos : 0 < i := by omega
      simp only [beq_iff_eq, h0, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · simp only [CarryRel.holds]
        rw [evalRow_4 w a b c d lo hi i hi', evalRow_0 w a b c d lo hi i hi',
            evalRow_1 w a b c d lo hi i hi', evalRow_4 w a b c d lo hi (i - 1) (by omega)]
        exact getLsbD_carry_succ _ _ i hi' hpos
      · simp only [CarryRel.holds]
        rw [evalRow_6 w a b c d lo hi i hi', evalRow_5 w a b c d lo hi _ hrot,
            evalRow_0 w a b c d lo hi i hi', evalRow_6 w a b c d lo hi (i - 1) (by omega)]
        have h := getLsbD_carry_succ (rotl (mkTrace w a b c d lo hi).s d)
          (mkTrace w a b c d lo hi).l i hi' hpos
        rw [getLsbD_rotl _ d i hd hi'] at h
        exact h
      · simp only [CarryRel.holds]
        rw [evalRow_8 w a b c d lo hi i hi', evalRow_2 w a b c d ha lo hi i hi',
            evalRow_3 w a b c d hc lo hi i hi', evalRow_8 w a b c d lo hi (i - 1) (by omega)]
        exact getLsbD_carry_succ _ _ i hi' hpos
      · simp only [CarryRel.holds]
        rw [evalRow_10 w a b c d lo hi i hi', evalRow_9 w a b c d ha hc lo hi _ hrot,
            evalRow_2 w a b c d ha lo hi i hi', evalRow_10 w a b c d lo hi (i - 1) (by omega)]
        have h := getLsbD_carry_succ (rotl (mkTrace w a b c d lo hi).S d)
          (mkTrace w a b c d lo hi).L i hi' hpos
        rw [getLsbD_rotl _ d i hd hi'] at h
        exact h
  obs_ok := by
    intro ⟨lo, hi⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hjw : j < w + w := by simpa [xoroshiroSystem] using hj
    rw [getLsbD_packTrace _ _ j hj]
    unfold extractObs
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hlt : j < w
    · simp only [hlt, ite_true]
      have hidx : (xoroshiroSystem w a b c d).obs[j] = 7 * w + j := by
        simp [xoroshiroSystem, List.getElem_append_left, hlt]
      rw [hidx, evalRow_7 w a b c d hd lo hi j hlt]
      rfl
    · simp only [hlt, ite_false]
      have hidx : (xoroshiroSystem w a b c d).obs[j] = 11 * w + (j - w) := by
        simp [xoroshiroSystem, List.getElem_append_right, show w ≤ j by omega]
      rw [hidx, evalRow_11 w a b c d ha hc hd lo hi (j - w) (by omega)]
      rfl
  target_ok := by
    intro ⟨lo, hi⟩
    unfold packTarget
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi'
      rw [BitVec.getLsbD_extractLsb']
      simp only [hi', decide_true, Bool.true_and, Nat.zero_add]
      have hlen : i < (xoroshiroSystem w a b c d).targets.length := by
        simp [xoroshiroSystem]; omega
      rw [getLsbD_packTrace _ _ i hlen]
      have hidx : (xoroshiroSystem w a b c d).targets[i] = 0 * w + i := by
        simp [xoroshiroSystem, List.getElem_append_left, hi']
      rw [hidx, evalRow_0 w a b c d lo hi i hi']
      rfl
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi'
      rw [BitVec.getLsbD_extractLsb']
      simp only [hi', decide_true, Bool.true_and]
      have hlen : w + i < (xoroshiroSystem w a b c d).targets.length := by
        simp [xoroshiroSystem]; omega
      rw [getLsbD_packTrace _ _ (w + i) hlen]
      have hidx : (xoroshiroSystem w a b c d).targets[w + i] = 1 * w + i := by
        simp [xoroshiroSystem, List.getElem_append_right]
      rw [hidx, evalRow_1 w a b c d lo hi i hi']
      rfl

/-- Convenience wrapper returning `From2NextLongsReconstructor w a b c d c.guesses.length`. -/
@[expose] public def mkXoroshiroSolution (w a b c d : Nat)
    (ha : a < w) (hc : c < w) (hd : d < w)
    (circ : Circuit) (h : circ.check (xoroshiroSystem w a b c d) = true) :
    From2NextLongsReconstructor w a b c d circ.guesses.length :=
  (xoroshiroModel w a b c d ha hc hd).mkReconstructor circ h

end XoroshiroModel
