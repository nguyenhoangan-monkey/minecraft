import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.ZMod.Basic

import Xoroshiro.WorldToDecoration

open BitVec

/-!
`rotl` is an action of `ZMod 64` on `Word`.
`17 + 47 = 0` and `49 + 15 = 0`, so inverting a scrambler rotation is `add_vadd`.

`h ^^^ (h <<< 21)` is unipotent: `N h = h <<< 21` satisfies `N⁴ = 0`, and
`shiftXor21Inv = (I + N)³`.

Low `n` bits are the quotient map of `(Word, +)`. `solveRow` solves one carry row:
the carry in is known from lower bits, and the sum bit determines the unknown addend bit.
-/

namespace Xoroshiro

theorem rotateLeft_zero (x : Word) : x.rotateLeft 0 = x := by
  ext i hi
  simp [BitVec.getElem_rotateLeft, hi]

theorem getLsbD_rotateLeft_mod (x : Word) (r i : Nat) (hi : i < 64) :
    (x.rotateLeft r).getLsbD i = x.getLsbD ((i + (64 - r % 64)) % 64) := by
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h : i < r % 64
  · rw [if_pos h]
    have hlt : i + (64 - r % 64) < 64 := by omega
    have hcomm : i + (64 - r % 64) = 64 - r % 64 + i := Nat.add_comm _ _
    rw [Nat.mod_eq_of_lt hlt, hcomm]
  · rw [if_neg h]
    simp only [hi, decide_true, Bool.true_and]
    have ha : i - r % 64 < 64 := by omega
    have : i + (64 - r % 64) = i - r % 64 + 64 := by omega
    rw [this, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]

private theorem rotIdx_comp (i a b : Nat) (_hi : i < 64) :
    ((i + (64 - b % 64)) % 64 + (64 - a % 64)) % 64
      = (i + (64 - (a + b) % 64)) % 64 := by
  sorry

theorem rotateLeft_rotateLeft (x : Word) (a b : Nat) :
    (x.rotateLeft a).rotateLeft b = x.rotateLeft (a + b) := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  rw [getLsbD_rotateLeft_mod (x.rotateLeft a) b i hi]
  have hj : (i + (64 - b % 64)) % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [getLsbD_rotateLeft_mod x a _ hj, getLsbD_rotateLeft_mod x (a + b) i hi]
  exact congrArg x.getLsbD (rotIdx_comp i a b hi)

theorem rotateLeft_mod (x : Word) (n : Nat) :
    x.rotateLeft n = x.rotateLeft (n % 64) :=
  (BitVec.rotateLeft_mod_eq_rotateLeft (x := x) (r := n)).symm

/-- Left rotation is addition of the shift amount in `ZMod 64`. -/
instance : AddAction (ZMod 64) Word where
  vadd k x := x.rotateLeft k.val
  zero_vadd x := by
    change x.rotateLeft (0 : ZMod 64).val = x
    simp [ZMod.val_zero, rotateLeft_zero]
  add_vadd k₁ k₂ x := by
    change x.rotateLeft (k₁ + k₂).val = (x.rotateLeft k₂.val).rotateLeft k₁.val
    rw [ZMod.val_add, ← rotateLeft_mod, Nat.add_comm, ← rotateLeft_rotateLeft]

theorem zmod_17_add_47 : ((17 : ZMod 64) + 47) = 0 := by decide

theorem zmod_47_add_17 : ((47 : ZMod 64) + 17) = 0 := by
  rw [add_comm, zmod_17_add_47]

theorem zmod_49_add_15 : ((49 : ZMod 64) + 15) = 0 := by decide

theorem zmod_15_add_49 : ((15 : ZMod 64) + 49) = 0 := by
  rw [add_comm, zmod_49_add_15]

theorem val_17 : (17 : ZMod 64).val = 17 :=
  ZMod.val_natCast_of_lt (by decide)

theorem val_47 : (47 : ZMod 64).val = 47 :=
  ZMod.val_natCast_of_lt (by decide)

theorem val_49 : (49 : ZMod 64).val = 49 :=
  ZMod.val_natCast_of_lt (by decide)

theorem val_15 : (15 : ZMod 64).val = 15 :=
  ZMod.val_natCast_of_lt (by decide)

theorem rotl_vadd (k : ZMod 64) (x : Word) : k +ᵥ x = rotl x k.val := rfl

theorem rotl_17_47 (x : Word) : rotl (rotl x 17) 47 = x := by
  have h := add_vadd (47 : ZMod 64) (17 : ZMod 64) x
  rw [rotl_vadd, rotl_vadd, rotl_vadd, val_17, val_47] at h
  rw [zmod_47_add_17, ZMod.val_zero, rotl, rotateLeft_zero] at h
  exact h.symm

theorem rotl_47_17 (x : Word) : rotl (rotl x 47) 17 = x := by
  have h := add_vadd (17 : ZMod 64) (47 : ZMod 64) x
  rw [rotl_vadd, rotl_vadd, rotl_vadd, val_17, val_47] at h
  rw [zmod_17_add_47, ZMod.val_zero, rotl, rotateLeft_zero] at h
  exact h.symm

theorem rotl_49_15 (x : Word) : rotl (rotl x 49) 15 = x := by
  have h := add_vadd (15 : ZMod 64) (49 : ZMod 64) x
  rw [rotl_vadd, rotl_vadd, rotl_vadd, val_49, val_15] at h
  rw [zmod_15_add_49, ZMod.val_zero, rotl, rotateLeft_zero] at h
  exact h.symm

/-! ## Unipotent xorshift -/

def shiftXor21 (h : Word) : Word := h ^^^ (h <<< 21)

/-- Closed form of the inverse: `(I + N)³` where `N h = h <<< 21` and `N⁴ = 0`. -/
def shiftXor21Inv (h : Word) : Word :=
  h ^^^ (h <<< 21) ^^^ (h <<< 42) ^^^ (h <<< 63)

theorem shiftLeft_ge_64 {n : Nat} (hn : 64 ≤ n) (x : Word) : x <<< n = 0 := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft]
  have : i < n := Nat.lt_of_lt_of_le hi hn
  simp [this]

theorem shiftXor21_sq (h : Word) :
    shiftXor21 (shiftXor21 h) = h ^^^ (h <<< 42) := by
  unfold shiftXor21
  rw [shiftLeft_xor_distrib, ← shiftLeft_add, BitVec.xor_assoc]
  conv_lhs => arg 2; rw [← BitVec.xor_assoc]
  conv_lhs => arg 2; arg 1; rw [BitVec.xor_self]
  rw [BitVec.zero_xor]

theorem shiftXor21_pow4 (h : Word) :
    shiftXor21 (shiftXor21 (shiftXor21 (shiftXor21 h))) = h := by
  sorry

theorem shiftXor21Inv_shiftXor21 (h : Word) : shiftXor21Inv (shiftXor21 h) = h := by
  sorry

theorem shiftXor21_shiftXor21Inv (h : Word) : shiftXor21 (shiftXor21Inv h) = h := by
  sorry

/-! ## Low `n` bits, the quotient of `(Word, +)` -/

def lowN (n : Nat) (x : Word) : Nat := x.toNat % 2 ^ n

theorem lowN_add {n : Nat} (hn : n ≤ 64) (x y : Word) :
    lowN n (x + y) = (lowN n x + lowN n y) % 2 ^ n := by
  simp only [lowN, toNat_add]
  have hdvd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

/-- A prefix of a sum depends only on the prefixes. The `++` rotation is 17. -/
theorem low17_add (x y : Word) :
    lowN 17 (x + y) = (lowN 17 x + lowN 17 y) % 2 ^ 17 :=
  lowN_add (by decide) x y

/-- One carry row of `z = x + y`.
`s` is the sum bit, `xb` the known addend bit, `c` the carry in.
Returns the unknown addend bit and the carry out. -/
def solveRow (s xb c : Bool) : Bool × Bool :=
  let yb := xor (xor s xb) c
  let cout := (xb && yb) || (c && (xb || yb))
  (yb, cout)

theorem solveRow_spec (xb yb c : Bool) :
    solveRow (xor (xor xb yb) c) xb c
      = (yb, (xb && yb) || (c && (xb || yb))) := by
  cases xb <;> cases yb <;> cases c <;> rfl

theorem solveRow_sound (xb yb c : Bool) :
    let (yb', cout) := solveRow (xor (xor xb yb) c) xb c
    yb' = yb ∧ cout = decide (2 ≤ xb.toNat + yb.toNat + c.toNat) := by
  cases xb <;> cases yb <;> cases c <;> decide

end Xoroshiro
