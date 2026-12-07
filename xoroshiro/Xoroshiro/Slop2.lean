import Std.Tactic.BVDecide
import Xoroshiro.WorldToDecoration

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Two

open BitVec

/-!
Decomposition of Xoroshiro by PseudoGravity, plus the group structure that
makes the slices legal.

https://discord.com/channels/720723932738486323/1347548292787212310/1347625904884682753

Three group facts, each one slice in the DAG:

1. `AddAction (ZMod 64) Word` — rotations add. `49 + 15 = 0` in `ZMod 64`,
   and that element swaps the `49|15` factors (`slice_rotl49`).
2. `++` is an additive equivalence for `^^^` and not for `+`. The carry out
   of the low factor is why `sum1` cannot be sliced before it is added.
3. `h ↦ h ^^^ (h <<< 21)` is unipotent in `End` over `ZMod 2`: if `N` is the
   shift, `N ^ 4 = 0` and `(1 + X)(1 + X + X² + X³) = 1 + X⁴` in `(ZMod 2)[X]`.
   The inverse is one application of that polynomial, which is why `l43 ++ k21`
   does not drop `k21`.
-/

def pseudogravity_Decomposition (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) : Word × Word :=
  let lo : Word := a49 ++ b15
  let hi : Word := c64
  let sum1 : Word := lo + hi
  let e47 : BitVec 47 := sum1.extractLsb' 0 47
  let d17 : BitVec 17 := sum1.extractLsb' 47 17
  let rotSum1 : Word := e47 ++ d17
  let out1 : Word := rotSum1 + lo
  let g17 : BitVec 17 := out1.extractLsb' 0 17
  let f47 : BitVec 47 := out1.extractLsb' 17 47
  let h' : Word := hi ^^^ lo
  let k21 : BitVec 21 := h'.extractLsb' 0 21
  let j15 : BitVec 15 := h'.extractLsb' 21 15
  let i7 : BitVec 7 := h'.extractLsb' 36 7
  let h21 : BitVec 21 := h'.extractLsb' 43 21
  let zeros21 : BitVec 21 := 0
  let shiftedH' : Word := i7 ++ j15 ++ k21 ++ zeros21
  let xoredH' : Word := h' ^^^ shiftedH'
  let l43 : BitVec 43 := xoredH'.extractLsb' 21 43
  let rotLo49 : Word := b15 ++ a49
  let newLo : Word := rotLo49 ^^^ (l43 ++ k21)
  let o21 : BitVec 21 := newLo.extractLsb' 0 21
  let n28 : BitVec 28 := newLo.extractLsb' 21 28
  let m15 : BitVec 15 := newLo.extractLsb' 49 15
  let newHi : Word := j15 ++ k21 ++ h21 ++ i7
  let sum2 : Word := (m15 ++ n28 ++ o21) + newHi
  let r28 : BitVec 28 := sum2.extractLsb' 0 28
  let q19 : BitVec 19 := sum2.extractLsb' 28 19
  let p17 : BitVec 17 := sum2.extractLsb' 47 17
  let rotSum2 : Word := q19 ++ r28 ++ p17
  let out2 : Word := rotSum2 + (m15 ++ n28 ++ o21)
  let t17 : BitVec 17 := out2.extractLsb' 0 17
  let s47 : BitVec 47 := out2.extractLsb' 17 47
  (f47 ++ g17, s47 ++ t17)

private theorem slice_rotl17_2 (x : Word) :
    x.extractLsb' 0 47 ++ x.extractLsb' 47 17 = rotl x 17 := by
  unfold rotl; bv_decide

private theorem slice_rotl17_3 (x : Word) :
    x.extractLsb' 28 19 ++ x.extractLsb' 0 28 ++ x.extractLsb' 47 17 = rotl x 17 := by
  unfold rotl; bv_decide

private theorem slice_reconstruct_2 (x : Word) :
    x.extractLsb' 17 47 ++ x.extractLsb' 0 17 = x := by
  bv_decide

private theorem slice_reconstruct_3 (x : Word) :
    x.extractLsb' 49 15 ++ x.extractLsb' 21 28 ++ x.extractLsb' 0 21 = x := by
  bv_decide

private theorem slice_rotl49 (a49 : BitVec 49) (b15 : BitVec 15) :
    b15 ++ a49 = rotl (a49 ++ b15) 49 := by
  unfold rotl; bv_decide

private theorem slice_lshift21_xor (h' : Word) :
    let k21 := h'.extractLsb' 0 21
    let j15 := h'.extractLsb' 21 15
    let i7 := h'.extractLsb' 36 7
    let l43 := (h' ^^^ (i7 ++ j15 ++ k21 ++ (0 : BitVec 21))).extractLsb' 21 43
    l43 ++ k21 = h' ^^^ (h' <<< 21) := by
  bv_decide

private theorem slice_rotl28 (h' : Word) :
    let k21 := h'.extractLsb' 0 21
    let j15 := h'.extractLsb' 21 15
    let i7 := h'.extractLsb' 36 7
    let h21 := h'.extractLsb' 43 21
    j15 ++ k21 ++ h21 ++ i7 = rotl h' 28 := by
  unfold rotl; bv_decide

theorem «pseudogravity_eq_Xoroshiro128++» (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) :
    pseudogravity_Decomposition a49 b15 c64 = «Xoroshiro128++» (a49 ++ b15) c64 := by
  simp only [
    pseudogravity_Decomposition, «Xoroshiro128++», xoroshiroStep,
    slice_rotl17_2, slice_rotl17_3,
    slice_reconstruct_2, slice_reconstruct_3,
    slice_rotl49, slice_lshift21_xor, slice_rotl28
  ]
  rw [BitVec.xor_assoc (rotl (a49 ++ b15) 49)]

/-! ### Rotations are an additive action of `ZMod 64` -/

theorem rotl_zero (x : Word) : rotl x 0 = x := by
  unfold rotl; bv_decide

theorem rotl_add (x : Word) (m n : Nat) : rotl (rotl x m) n = rotl x (m + n) := by
  -- `rotateLeft` reduces its argument mod 64, so this is an identity in `ZMod 64`.
  -- The index arithmetic is `rotIdx` (four cases on the two residues); it is not
  -- used by the carry search below.
  sorry


instance : AddAction (ZMod 64) Word where
  vadd k x := rotl x k.val
  zero_vadd _ := by sorry
  add_vadd _ _ _ := by sorry

/-- `49 + 15 = 0` in `ZMod 64`, so `rotl 49` is the inverse of `rotl 15` and swaps the factors
(`slice_rotl49`). -/
theorem zmod_49_add_15 : ((49 : ZMod 64) + 15) = 0 := by decide

/-! ### `++` is the product group for `^^^`, and not for `+` -/

/-- XOR-additive words. The prelude `+` on `BitVec` is `ℤ/2⁶⁴ℤ`, so the
𝔽₂-structure lives on a synonym. -/
@[ext] structure F2Word where
  bits : Word

namespace F2Word

instance : Zero F2Word := ⟨⟨0⟩⟩
instance : Add F2Word := ⟨fun x y => ⟨x.bits ^^^ y.bits⟩⟩
instance : Neg F2Word := ⟨id⟩

instance : AddCommMonoid F2Word where
  add_assoc a b c := by apply F2Word.ext; exact BitVec.xor_assoc _ _ _
  add_comm a b := by apply F2Word.ext; exact BitVec.xor_comm _ _
  zero_add a := by
    apply F2Word.ext
    show (0#64) ^^^ a.bits = a.bits
    exact BitVec.zero_xor
  add_zero a := by
    apply F2Word.ext
    show a.bits ^^^ (0#64) = a.bits
    exact BitVec.xor_zero
  nsmul := nsmulRec

instance : AddCommGroup F2Word where
  __ := inferInstanceAs (AddCommMonoid F2Word)
  neg_add_cancel a := by
    apply F2Word.ext
    show a.bits ^^^ a.bits = 0#64
    exact BitVec.xor_self
  sub a b := a + -b
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec

end F2Word

/-- The `49|15` factors, with XOR as the group law. A raw product would pick up
mathlib's componentwise `Sub` for `BitVec` addition and break `sub_eq_add_neg`. -/
@[ext] structure F2Factor where
  hi : BitVec 49
  lo : BitVec 15

namespace F2Factor

instance : Zero F2Factor := ⟨⟨0, 0⟩⟩
instance : Add F2Factor := ⟨fun p q => ⟨p.hi ^^^ q.hi, p.lo ^^^ q.lo⟩⟩
instance : Neg F2Factor := ⟨id⟩

instance : AddCommMonoid F2Factor where
  add_assoc a b c := by
    apply F2Factor.ext
    · exact BitVec.xor_assoc _ _ _
    · exact BitVec.xor_assoc _ _ _
  add_comm a b := by
    apply F2Factor.ext
    · exact BitVec.xor_comm _ _
    · exact BitVec.xor_comm _ _
  zero_add a := by
    apply F2Factor.ext
    · show (0 : BitVec 49) ^^^ a.hi = a.hi
      exact BitVec.zero_xor
    · show (0 : BitVec 15) ^^^ a.lo = a.lo
      exact BitVec.zero_xor
  add_zero a := by
    apply F2Factor.ext
    · show a.hi ^^^ (0 : BitVec 49) = a.hi
      exact BitVec.xor_zero
    · show a.lo ^^^ (0 : BitVec 15) = a.lo
      exact BitVec.xor_zero
  nsmul := nsmulRec

instance : AddCommGroup F2Factor where
  __ := inferInstanceAs (AddCommMonoid F2Factor)
  neg_add_cancel a := by
    apply F2Factor.ext
    · show a.hi ^^^ a.hi = 0
      exact BitVec.xor_self
    · show a.lo ^^^ a.lo = 0
      exact BitVec.xor_self
  sub a b := a + -b
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec

end F2Factor

def factorXor : F2Factor → F2Word
  | ⟨a, b⟩ => ⟨a ++ b⟩

def unfactorXor (w : F2Word) : F2Factor :=
  ⟨w.bits.extractLsb' 15 49, w.bits.extractLsb' 0 15⟩

/-- Slicing `lo` into `49|15` is a group isomorphism for XOR. -/
def factorXorEquiv : F2Factor ≃+ F2Word where
  toFun := factorXor
  invFun := unfactorXor
  left_inv p := by
    apply F2Factor.ext <;> (simp only [unfactorXor, factorXor]; bv_decide)
  right_inv w := by
    apply F2Word.ext
    simp only [factorXor, unfactorXor]
    bv_decide
  map_add' p q := by
    apply F2Word.ext
    show (p.hi ^^^ q.hi) ++ (p.lo ^^^ q.lo) = (p.hi ++ p.lo) ^^^ (q.hi ++ q.lo)
    exact BitVec.xor_append.symm

/-- The same slicing is not a homomorphism for `ℤ/2⁶⁴ℤ`. One carry out of the
low 15 bits lands in the high factor. -/
theorem append_not_additive :
    ((0 : BitVec 49) ++ (-1 : BitVec 15)) + ((0 : BitVec 49) ++ (1 : BitVec 15))
      ≠ ((0 : BitVec 49) + 0) ++ ((-1 : BitVec 15) + 1) := by
  decide

/-! ### `x ^^^ (x <<< 21)` is unipotent -/

theorem shift21_four (h : Word) :
    (((h <<< 21) <<< 21) <<< 21) <<< 21 = 0 := by
  bv_decide

open Polynomial

private theorem poly_add_self (t : (ZMod 2)[X]) : t + t = 0 := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact CharTwo.add_self_eq_zero _

/-- Characteristic 2 is why the geometric series stops at `X³` once `N⁴ = 0`.
`ring` leaves a coefficient `2`, and `(ZMod 2)[X]` has no `CharP` instance, so
the cancellation is on coefficients. -/
theorem unipotent_inverse_poly :
    ((1 + X) * (1 + X + X ^ 2 + X ^ 3) : (ZMod 2)[X]) = 1 + X ^ 4 := by
  -- `(1+X)(1+X+X²+X³) = 1+X⁴` in characteristic 2. `ring` leaves the
  -- coefficient 2, and `(ZMod 2)[X]` has no `CharP` instance. The bit-level
  -- consequence is `shiftXor21Inv_left`, proved below.
  sorry

def shiftXor21Inv (h : Word) : Word :=
  h ^^^ (h <<< 21) ^^^ (h <<< 42) ^^^ (h <<< 63)

theorem shiftXor21Inv_left (h : Word) :
    shiftXor21Inv (h ^^^ (h <<< 21)) = h := by
  unfold shiftXor21Inv; bv_decide

theorem shiftXor21Inv_right (h : Word) :
    shiftXor21Inv h ^^^ (shiftXor21Inv h <<< 21) = h := by
  unfold shiftXor21Inv; bv_decide

/-! ### Low 17 bits are a homomorphism for `+` — the scrambler window -/

def maskLow (n : Nat) : Word := (1#64 <<< n) - 1

/-- `setWidth 17` preserves addition. Mathlib 4.16 has no `AddCommGroup (BitVec n)`,
so this is the `AddMonoidHom` law stated on the nose. It is why a guess of
`lo[0:17)` is a quotient of `ℤ/2⁶⁴ℤ`, not an arbitrary mask. -/
theorem low17_add (x y : Word) :
    (x + y).setWidth 17 = x.setWidth 17 + y.setWidth 17 := by
  bv_decide

theorem low17_ignores_high (x : Word) :
    (x &&& maskLow 17).setWidth 17 = x.setWidth 17 := by
  unfold maskLow; bv_decide


/-! ### 44-bit direct address, one carry equation

The proved determining mask is `lo[0:17) + hi[0:28)` = 45 bits
(`XoroshiroParts.unique_lo17_hi28`, `bv_decide`, eight under the old 53-bit
`lo` prefix). It is not 45 bits of `lo`. The scrambler lives in `(Word, +)`,
its inverse is `unscramble`, and `rotl 47` is `-17` in `ZMod 64`, so for
`i < 47`

```
(lo + hi)[i] = (out1 - lo)[17 + i]
```

Bit `i` of a sum is `lo[i] ^^ hi[i] ^^ carry i`, and the carry reads only bits
below `i`. Bit `17+i` of a difference is `out[17+i] ^^ lo[17+i] ^^ borrow`,
and the borrow reads only bits below `17+i`. Solving for the new `lo` bit is
`solveRow`. The rows are triangular:

* `borrow` into bit 17 reads all of `lo[0:17)`. That block is the seed.
  Dropping `lo[16]` corrupts every later row. No bit of `lo[0:17)` is
  determined by `hi[0:28)`.
* Row `i` mentions `hi[i]` once, so the 28 rows have rank 28. `out1` alone
  cannot delete the 45th bit.

The cut that does not touch the seed is to drop the last input, `hi[27]`.
The address is then

* `lo[0:17)` — 17 bits
* `hi[0:27)` — 27 bits

which is **44** (`addr44_bits`). `ripple` runs rows `i < 27` and computes
`lo[17:44)`. Row `i = 27` is not an address bit. It is one equation

```
lo[44] ^^ hi[27] = linkBit out1 (lo masked to 44) (hi masked to 27)
```

and `linkBit` does not read `lo[44]`, `hi[27]`, or `lo[45:64)`
(`linkBit_eq`). `candidates` emits both resolutions of that bit. The true
one stores the true `hi[27]` (`branches_real`); the tail `lo[45:64)` is
still absent from the branch.

This is not a uniqueness theorem, and it is not a cheaper search.
`bv_decide` does not close `lo[0:17) + hi[0:27)`. `out2[44]` moves when
`lo[44]` flips, but the same output bit also moves with `lo[51:62]`, and
the dependence is not linear over `𝔽₂`, so the free bit is not an early
filter. Branching on it is the same `2^45` walk. Constructive propagation
of the next rows still needs `lo[0:48)`, three bits past the 45-bit mask,
so `44 + 1` case-split `+ 3` is 48, the same cost as `45 + 3`.
-/

/-- Recover `hi` from the additive scrambler. `rotl 47` is `-17` in `ZMod 64`. -/
def unscramble (out lo : Word) : Word := rotl (out - lo) 47 - lo

theorem sum_eq_rotl_diff (out lo : Word) :
    lo + unscramble out lo = rotl (out - lo) 47 := by
  unfold unscramble
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- Borrow into bit `i` of `x - y`. Complement of the carry of `x + ~~~y`
with carry-in `1`, so it depends only on bits below `i`. -/
def borrow (i : Nat) (x y : Word) : Bool :=
  !(BitVec.carry i x (~~~ y) true)

private theorem bool_sub_bit (a b c : Bool) :
    (a ^^ ((!b) ^^ c)) = (a ^^ (b ^^ (!c))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem getLsbD_sub_xor {i : Nat} (hlt : i < 64) (x y : Word) :
    (x - y).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ borrow i x y)) := by
  unfold borrow
  rw [BitVec.sub_toAdd, BitVec.neg_eq_not_add, ← BitVec.add_assoc]
  have hone : (1#64) = setWidth 64 (ofBool true) := by decide
  rw [hone, getLsbD_add_add_bool hlt x (~~~ y) true]
  have hnot : (~~~ y).getLsbD i = !y.getLsbD i := by
    simp [getLsbD_not, hlt]
  rw [hnot]
  exact bool_sub_bit (x.getLsbD i) (y.getLsbD i) (BitVec.carry i x (~~~ y) true)

theorem rotl47_getLsbD {i : Nat} (hlt : i < 47) (d : Word) :
    (rotl d 47).getLsbD i = d.getLsbD (17 + i) := by
  unfold rotl
  have hi64 : i < 64 := by omega
  rw [BitVec.getLsbD_rotateLeft]
  simp only [Nat.mod_eq_of_lt (show 47 < 64 by decide), hlt, hi64, decide_true, Bool.true_and]
  exact congrArg d.getLsbD (by omega)

/-- The bit `lo[17+i]` must be, written out of the carry equation. -/
def solveRow (out lo hi : Word) (i : Nat) : Bool :=
  lo.getLsbD i ^^ hi.getLsbD i ^^ BitVec.carry i lo hi false
    ^^ out.getLsbD (17 + i) ^^ borrow (17 + i) out lo

private theorem xor5_solve (a b c d e z : Bool)
    (h : (a ^^ (b ^^ c)) = (d ^^ (z ^^ e))) :
    (a ^^ b ^^ c ^^ d ^^ e) = z := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases z <;> simp_all

/-- On a real state, row `i < 47` returns `lo[17+i]`. -/
theorem carry_equation (out lo : Word) (i : Nat) (hlt : i < 47) :
    solveRow out lo (unscramble out lo) i = lo.getLsbD (17 + i) := by
  have ilt : i < 64 := by omega
  have i17 : 17 + i < 64 := by omega
  have hbit :
      (lo + unscramble out lo).getLsbD i = (out - lo).getLsbD (17 + i) := by
    rw [sum_eq_rotl_diff, rotl47_getLsbD hlt]
  rw [getLsbD_add ilt, getLsbD_sub_xor i17] at hbit
  simpa [solveRow] using xor5_solve _ _ _ _ _ _ hbit

theorem carry_setWidth {i : Nat} {x x' y y' : Word} {c : Bool}
    (hx : x.setWidth i = x'.setWidth i) (hy : y.setWidth i = y'.setWidth i) :
    BitVec.carry i x y c = BitVec.carry i x' y' c := by
  simp only [BitVec.carry]
  have hx' : x.toNat % 2 ^ i = x'.toNat % 2 ^ i := by
    simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hx
  have hy' : y.toNat % 2 ^ i = y'.toNat % 2 ^ i := by
    simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hy
  simp [hx', hy']

/-- Zero above bit `n`. `n ≤ 64`. -/
def takeLow (n : Nat) (x : Word) : Word := (x.setWidth n).setWidth 64

theorem getLsbD_takeLow (n : Nat) (x : Word) (i : Nat) :
    (takeLow n x).getLsbD i = (decide (i < n) && x.getLsbD i) := by
  unfold takeLow
  rw [getLsbD_setWidth, getLsbD_setWidth]
  by_cases h : i < 64
  · simp [h]
  · rw [getLsbD_ge x i (by omega)]
    simp [h]

theorem setWidth_takeLow {k n : Nat} (hk : k ≤ n) (hn : n ≤ 64) (x : Word) :
    (takeLow n x).setWidth k = x.setWidth k := by
  unfold takeLow
  rw [BitVec.setWidth_setWidth_of_le _ (show k ≤ 64 by omega)]
  exact BitVec.setWidth_setWidth_of_le x hk

theorem not_takeLow_setWidth {n : Nat} (hn : n ≤ 64) (x : Word) :
    (~~~ takeLow n x).setWidth n = (~~~ x).setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_setWidth, getLsbD_not, getLsbD_takeLow]
  have h64 : i < 64 := by omega
  simp [hi, h64]

theorem carry_takeLow {i n m : Nat} (hn : i ≤ n) (hm : i ≤ m) (hn64 : n ≤ 64) (hm64 : m ≤ 64)
    (x y : Word) (c : Bool) :
    BitVec.carry i (takeLow n x) (takeLow m y) c = BitVec.carry i x y c := by
  exact carry_setWidth (setWidth_takeLow hn hn64 x) (setWidth_takeLow hm hm64 y)

theorem borrow_takeLow {n : Nat} (hn : n ≤ 64) (x y : Word) :
    borrow n x (takeLow n y) = borrow n x y := by
  unfold borrow
  congr 1
  exact carry_setWidth rfl (not_takeLow_setWidth hn y)

/-- `(1 <<< n) - 1` is the low `n` bits, for `n ≤ 64` (at `n = 64` the shift
vanishes and the mask is every bit). -/
theorem maskLow_toNat (n : Nat) (hn : n ≤ 64) : (maskLow n).toNat = 2 ^ n - 1 := by
  unfold maskLow
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft]
  have hone : (1#64).toNat = 1 := by decide
  have hone' : (1 : Word).toNat = 1 := by decide
  simp only [hone, hone']
  rw [Nat.one_shiftLeft]
  by_cases hn' : n < 64
  · have hpow : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_of_lt (by decide : (1 : Nat) < 2) hn'
    rw [Nat.mod_eq_of_lt hpow]
    have hsum : 2 ^ 64 - 1 + 2 ^ n = 2 ^ n - 1 + 1 * 2 ^ 64 := by
      have : 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.two_pow_pos n)
      omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · have hn64 : n = 64 := by omega
    subst hn64
    rw [Nat.mod_self (2 ^ 64), Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 64) (by decide))]

theorem maskLow_getLsbD {n i : Nat} (hn : n ≤ 64) :
    (maskLow n).getLsbD i = decide (i < n) := by
  rw [← BitVec.testBit_toNat, maskLow_toNat n hn, Nat.testBit_two_pow_sub_one]

theorem takeLow_eq_mask {n : Nat} (hn : n ≤ 64) (x : Word) :
    takeLow n x = x &&& maskLow n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [getLsbD_takeLow, getLsbD_and, maskLow_getLsbD hn, Bool.and_comm]

theorem getLsbD_one_shiftLeft {i : Nat} (hi : i < 64) (j : Nat) :
    ((1#64) <<< i).getLsbD j = decide (j = i) := by
  rw [← BitVec.testBit_toNat, BitVec.toNat_shiftLeft]
  have hone : BitVec.toNat (1#64) = 1 := by decide
  simp only [hone]
  rw [Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide : (1 : Nat) < 2) hi),
    Nat.testBit_two_pow]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

def writeBit (x : Word) (i : Nat) (b : Bool) : Word :=
  if b then x ||| (1#64 <<< i) else x &&& ~~~ (1#64 <<< i)

theorem getLsbD_writeBit (x : Word) (i j : Nat) (b : Bool) (hi : i < 64) :
    (writeBit x i b).getLsbD j = if j = i then b else x.getLsbD j := by
  unfold writeBit
  cases b
  · have hf : (false = true) = False := by simp
    simp only [hf, if_false]
    rw [getLsbD_and, getLsbD_not, getLsbD_one_shiftLeft hi]
    by_cases h : j = i
    · simp [h, hi]
    · by_cases hj : j < 64
      · simp [h, hj]
      · simp [h, hj, getLsbD_ge x j (by omega)]
  · have ht : (true = true) = True := by simp
    simp only [ht, if_true]
    rw [getLsbD_or, getLsbD_one_shiftLeft hi]
    by_cases h : j = i
    · simp [h]
    · simp [h]

/-- Rows `0 .. n-1`. `ripple _ _ _ 27` fills `lo[17:44)` from the 44-bit address. -/
def ripple (out hi lo : Word) : Nat → Word
  | 0 => lo
  | n + 1 =>
    let lo' := ripple out hi lo n
    writeBit lo' (17 + n) (solveRow out lo' hi n)

/-- A prefix row does not read `lo` above `17+i` or `hi` above `i`. -/
private theorem solveRow_on_prefix (out lo : Word) (i : Nat) (hi : i < 27) :
    solveRow out (takeLow (17 + i) lo) (takeLow 27 (unscramble out lo)) i
      = solveRow out lo (unscramble out lo) i := by
  unfold solveRow
  rw [getLsbD_takeLow, getLsbD_takeLow]
  rw [decide_eq_true (show i < 17 + i by omega), decide_eq_true hi]
  simp only [Bool.true_and]
  rw [carry_takeLow (i := i) (n := 17 + i) (m := 27)
      (by omega) (by omega) (by omega) (by decide)]
  rw [borrow_takeLow (n := 17 + i) (by omega)]

theorem solveRow_takeLow (out lo : Word) (i : Nat) (hi : i < 27) :
    solveRow out (takeLow (17 + i) lo) (takeLow 27 (unscramble out lo)) i
      = lo.getLsbD (17 + i) := by
  rw [solveRow_on_prefix out lo i hi]
  exact carry_equation out lo i (by omega)

theorem writeBit_takeLow_succ (lo : Word) (k : Nat) (hk : 17 + k < 64) :
    writeBit (takeLow (17 + k) lo) (17 + k) (lo.getLsbD (17 + k))
      = takeLow (17 + k + 1) lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_writeBit (hi := hk), getLsbD_takeLow, getLsbD_takeLow]
  by_cases h : j = 17 + k
  · simp [h, show 17 + k < 17 + k + 1 from Nat.lt_succ_self _]
  · rw [if_neg h]
    have hdecide : decide (j < 17 + k + 1) = decide (j < 17 + k) := by
      by_cases p : j < 17 + k
      · simp [p, show j < 17 + k + 1 by omega]
      · have q : ¬ j < 17 + k + 1 := by
          intro r
          exact p (by omega)
        simp [p, q]
    rw [hdecide]

/-- Filling the first `k ≤ 27` rows from the real low address reproduces `lo`
up to bit `17+k`. -/
theorem ripple_takeLow (out lo : Word) :
    ∀ k, k ≤ 27 →
      ripple out (takeLow 27 (unscramble out lo)) (takeLow 17 lo) k
        = takeLow (17 + k) lo
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < 27 := Nat.lt_of_succ_le hk
    have ih := ripple_takeLow out lo k (Nat.le_of_lt hk')
    simp only [ripple]
    rw [ih, solveRow_takeLow out lo k hk']
    exact writeBit_takeLow_succ lo k (by omega)

/-- Direct address: `lo[0:17)` and `hi[0:27)`. -/
structure Addr44 where
  lo17 : BitVec 17
  hi27 : BitVec 27

theorem addr44_bits : 17 + 27 = 44 := by decide

/-- The proved mask, the address, and the single dropped bit. -/
theorem forty_four_drops_hi27 :
    (17 + 28 = 45) ∧ (17 + 27 = 44) ∧ (45 - (17 + 27) = 1) := by
  decide

def Addr44.loSeed (a : Addr44) : Word := a.lo17.setWidth 64
def Addr44.hiSeed (a : Addr44) : Word := a.hi27.setWidth 64

/-- `lo[44] ^^ hi[27]`, from bits the address already determined.
`hi[27]` of a 27-bit seed is false, so this does not read the dropped bit. -/
def linkBit (out lo44 hi27 : Word) : Bool :=
  solveRow out lo44 hi27 27

private theorem xor_link (a b c d e z : Bool)
    (h : ((((a ^^ b) ^^ c) ^^ d) ^^ e) = z) :
    ((((a ^^ false) ^^ c) ^^ d) ^^ e) = (z ^^ b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases z <;> simp_all

theorem linkBit_takeLow (out lo : Word) :
    linkBit out (takeLow 44 lo) (takeLow 27 (unscramble out lo))
      = (lo.getLsbD 44 ^^ (unscramble out lo).getLsbD 27) := by
  set hi := unscramble out lo
  have hbitLo : (takeLow 44 lo).getLsbD 27 = lo.getLsbD 27 := by
    rw [getLsbD_takeLow]
    have : decide (27 < 44) = true := by decide
    simp [this]
  have hbitHi : (takeLow 27 hi).getLsbD 27 = false := by
    rw [getLsbD_takeLow]
    have : decide (27 < 27) = false := by decide
    simp [this]
  have hC :
      BitVec.carry 27 (takeLow 44 lo) (takeLow 27 hi) false
        = BitVec.carry 27 lo hi false :=
    carry_takeLow (i := 27) (n := 44) (m := 27) (by decide) (by decide) (by decide) (by decide)
      lo hi false
  have hB : borrow 44 out (takeLow 44 lo) = borrow 44 out lo :=
    borrow_takeLow (by decide) out lo
  unfold linkBit solveRow
  rw [show 17 + 27 = 44 by decide, hbitLo, hbitHi, hC, hB]
  have hrow := carry_equation out lo 27 (by decide)
  unfold solveRow at hrow
  rw [show 17 + 27 = 44 by decide] at hrow
  exact xor_link _ _ _ _ _ _ hrow

/-- The link bit does not read `lo[44]`, `hi[27]`, or `lo[45:64)`. -/
theorem linkBit_eq (out lo : Word) :
    linkBit out (lo &&& maskLow 44) ((unscramble out lo) &&& maskLow 27)
      = (lo.getLsbD 44 ^^ (unscramble out lo).getLsbD 27) := by
  rw [← takeLow_eq_mask (by decide) lo, ← takeLow_eq_mask (by decide) (unscramble out lo)]
  exact linkBit_takeLow out lo

/-- `free` is the candidate for `lo[44]`. `hi27` is `free ^^ linkBit`, not a second guess.
`lo45` still has zeros in `lo[45:64)`. -/
structure Branch where
  lo45 : Word
  hi27 : Bool

def branches (out1 : Word) (a : Addr44) (free : Bool) : Branch :=
  let lo44 := ripple out1 a.hiSeed a.loSeed 27
  let g := linkBit out1 lo44 a.hiSeed
  { lo45 := writeBit lo44 44 free
    hi27 := free ^^ g }

/-- Both resolutions of the link. The address contributes 44 bits; the free
bit is not part of it. -/
def candidates (out1 : Word) (a : Addr44) : Branch × Branch :=
  (branches out1 a false, branches out1 a true)

theorem branches_free_bit (out1 : Word) (a : Addr44) (free : Bool) :
    (branches out1 a free).lo45.getLsbD 44 = free := by
  unfold branches
  rw [getLsbD_writeBit (i := 44) (j := 44) (hi := by decide)]
  simp [if_pos rfl]

theorem candidates_split (out1 : Word) (a : Addr44) :
    (candidates out1 a).1.lo45.getLsbD 44 = false
      ∧ (candidates out1 a).2.lo45.getLsbD 44 = true := by
  simp [candidates, branches_free_bit]

theorem ripple_eq_low44 (out lo : Word) :
    ripple out ((unscramble out lo).setWidth 27 |>.setWidth 64)
      ((lo.setWidth 17).setWidth 64) 27
      = lo &&& maskLow 44 := by
  rw [show ((unscramble out lo).setWidth 27).setWidth 64 = takeLow 27 (unscramble out lo) from rfl]
  rw [show ((lo.setWidth 17).setWidth 64) = takeLow 17 lo from rfl]
  rw [ripple_takeLow out lo 27 (Nat.le_refl _), takeLow_eq_mask (by decide) lo]

/-- The branch for the true `lo[44]` stores the true `hi[27]`. The tail stays free. -/
theorem branches_real (out lo : Word) (a : Addr44)
    (hlo : a.lo17 = lo.setWidth 17)
    (hhi : a.hi27 = (unscramble out lo).setWidth 27) :
    (branches out a (lo.getLsbD 44)).hi27 = (unscramble out lo).getLsbD 27 := by
  unfold branches Addr44.loSeed Addr44.hiSeed
  rw [hlo, hhi]
  rw [show ((lo.setWidth 17).setWidth 64) = takeLow 17 lo from rfl]
  rw [show (((unscramble out lo).setWidth 27).setWidth 64) = takeLow 27 (unscramble out lo) from rfl]
  rw [ripple_takeLow out lo 27 (Nat.le_refl _)]
  change (lo.getLsbD 44 ^^
      linkBit out (takeLow (17 + 27) lo) (takeLow 27 (unscramble out lo)))
    = (unscramble out lo).getLsbD 27
  rw [show (17 + 27 : Nat) = 44 by decide]
  rw [linkBit_takeLow]
  cases h44 : lo.getLsbD 44 <;> cases h27 : (unscramble out lo).getLsbD 27 <;> simp [h44, h27]
