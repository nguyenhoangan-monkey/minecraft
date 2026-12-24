module

public import Minecraft.Decoration.WordCircuitCore

/-!
# Multiplication by a constant

A constant multiplier `K` is written as a difference `P - Q` of two sums of powers of two.
Then `X * K = X * P - X * Q`, and `X * P` is a sum of left shifts of `X`. Adding `X <<< p` to an
accumulator only changes the bits from position `p` up, so it costs a `(w - p)`-bit adder rather
than a full `w`-bit one. Writing `K` with signed digits, as `P - Q`, keeps both sums short.
-/

open Cslib.Circuits

variable {n : ℕ}

/-- The sum `(X <<< p₀) + (X <<< p₁) + ⋯` over `p₀` and the list `ps`, added left to right. -/
@[expose] public def shiftSum {w : ℕ} (X : BitVec w) (p₀ : ℕ) (ps : List ℕ) : BitVec w :=
  ps.foldl (fun acc p => acc + (X <<< p)) (X <<< p₀)

/-- The adders of a shift-sum: adding `X <<< p` costs a `(w - p)`-bit adder, five gates per bit. -/
@[expose] public def shiftSumCost (w : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => 5 * (w - p)).sum

/-- A shift-sum of `Y` is `Y` times the same shift-sum of `1`, because `Y <<< p = Y * 2^p`. -/
theorem shiftSum_eq_mul {w : ℕ} (Y : BitVec w) (p₀ : ℕ) (ps : List ℕ) :
    shiftSum Y p₀ ps = Y * shiftSum (1#w) p₀ ps := by
  have hshl : ∀ p : ℕ, Y <<< p = Y * (1#w <<< p) := BitVec.shiftLeft_eq_mul_twoPow Y
  have hfold : ∀ (ps : List ℕ) (acc : BitVec w),
      ps.foldl (fun a p => a + (Y <<< p)) (Y * acc) =
        Y * ps.foldl (fun a p => a + (1#w <<< p)) acc := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [hshl p, ← BitVec.mul_add, ih]
  unfold shiftSum
  rw [hshl p₀, hfold]

/--
Adding `y <<< p` leaves the low `p` bits of `a` alone. Above them, the result is the
`(w - p)`-bit sum of the top of `a` and the bottom of `y`.
-/
theorem getLsbD_add_shiftLeft {w : ℕ} (a y : BitVec w) {p i : ℕ} (hp : p ≤ w) (hi : i < w) :
    (a + (y <<< p)).getLsbD i =
      if i < p then a.getLsbD i
      else (a.extractLsb' p (w - p) + y.setWidth (w - p)).getLsbD (i - p) := by
  have hpow : 2 ^ w = 2 ^ (w - p) * 2 ^ p := by rw [← Nat.pow_add]; congr 1; omega
  have hpp : 0 < 2 ^ p := Nat.two_pow_pos p
  have hshl : (y <<< p).toNat = y.toNat % 2 ^ (w - p) * 2 ^ p := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hpow, Nat.mul_mod_mul_right]
  rw [← BitVec.testBit_toNat, BitVec.toNat_add, hshl, Nat.testBit_mod_two_pow,
    decide_eq_true hi, Bool.true_and]
  split_ifs with hip
  · rw [← BitVec.testBit_toNat]
    have h1 := Nat.testBit_mod_two_pow (a.toNat + y.toNat % 2 ^ (w - p) * 2 ^ p) p i
    rw [Nat.add_mul_mod_self_right, Nat.testBit_mod_two_pow] at h1
    simp only [hip, decide_true, Bool.true_and] at h1
    exact h1.symm
  · rw [← BitVec.testBit_toNat, BitVec.toNat_add, BitVec.extractLsb'_toNat,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, Nat.mod_add_mod,
      Nat.testBit_mod_two_pow, decide_eq_true (show i - p < w - p by omega), Bool.true_and]
    have hi' : i = (i - p) + p := by omega
    conv_lhs => rw [hi']
    rw [← Nat.testBit_div_two_pow, Nat.add_mul_div_right _ _ hpp]

/-- One step of a shift-sum: adding `X <<< p` costs a `(w - p)`-bit adder (nothing if `p ≥ w`). -/
theorem synth_addShift {w : ℕ} (A X : (Fin n → Bool) → BitVec w) (p : ℕ) :
    Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
      (wordBits fun x => A x + (X x <<< p)) (5 * (w - p)) := by
  have hc : constBits n ⊆ wordBits A ∪ wordBits X ∪ constBits n := Set.subset_union_right
  have hA : wordBits A ⊆ wordBits A ∪ wordBits X ∪ constBits n := fun _ h => Or.inl (Or.inl h)
  have hX : wordBits X ⊆ wordBits A ∪ wordBits X ∪ constBits n := fun _ h => Or.inl (Or.inr h)
  by_cases hp : p ≤ w
  · have hadd := (synth_addWord (fun x => (A x).extractLsb' p (w - p))
        (fun x => (X x).setWidth (w - p))).mono
      (Set.union_subset (Set.union_subset (wordBits_extractLsb'_subset p (w - p) hc hA)
        (wordBits_setWidth_subset (w - p) hc hX)) hc) subset_rfl le_rfl
    refine (hadd.trans (Synthesis.of_subset (wordBits_subset fun i => ?_))).mono
      subset_rfl subset_rfl (by omega)
    have hf : (fun x => (A x + (X x <<< p)).getLsbD i) = fun x =>
        if (i : ℕ) < p then (A x).getLsbD i
        else ((A x).extractLsb' p (w - p) + (X x).setWidth (w - p)).getLsbD (i - p) :=
      funext fun x => getLsbD_add_shiftLeft (A x) (X x) hp i.isLt
    rw [hf]
    by_cases hip : (i : ℕ) < p
    · simp only [hip, ↓reduceIte]
      exact Or.inl (hA ⟨i, rfl⟩)
    · simp only [hip, ↓reduceIte]
      exact Or.inr ⟨⟨i - p, by omega⟩, rfl⟩
  · have h0 : ∀ x, X x <<< p = 0#w := fun x => BitVec.shiftLeft_eq_zero (by omega)
    refine (Synthesis.of_subset (wordBits_subset fun i => hA ⟨i, ?_⟩)).mono
      subset_rfl subset_rfl (Nat.zero_le _)
    funext x
    simp [h0]

/-- A whole shift-sum chain started from an arbitrary accumulator `A`: one adder per step. -/
theorem synth_foldlAddShift {w : ℕ} (X : (Fin n → Bool) → BitVec w) (ps : List ℕ)
    (A : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
      (wordBits fun x => ps.foldl (fun acc p => acc + (X x <<< p)) (A x))
      (shiftSumCost w ps) := by
  induction ps generalizing A with
  | nil =>
    exact (Synthesis.of_subset (Set.subset_union_left.trans Set.subset_union_left)).mono
      subset_rfl subset_rfl (Nat.zero_le _)
  | cons p ps ih =>
    have h2 := (ih fun x => A x + (X x <<< p)).mono
      (s' := (wordBits A ∪ wordBits X ∪ constBits n) ∪ wordBits fun x => A x + (X x <<< p))
      (by rintro f ((h | h) | h) <;> simp only [Set.mem_union, h, true_or, or_true])
      subset_rfl le_rfl
    exact ((synth_addShift A X p).trans h2).mono subset_rfl subset_rfl
      (by simp [shiftSumCost])

/-- A shift-sum of `X`: its first term `X <<< p₀` is free, so only the adders are paid for. -/
theorem synth_shiftSum {w : ℕ} (X : (Fin n → Bool) → BitVec w) (p₀ : ℕ) (ps : List ℕ) :
    Synthesis gf2Interp (wordBits X ∪ constBits n)
      (wordBits fun x => shiftSum (X x) p₀ ps) (shiftSumCost w ps) := by
  have hc : constBits n ⊆ wordBits X ∪ constBits n := Set.subset_union_right
  have hX : wordBits X ⊆ wordBits X ∪ constBits n := Set.subset_union_left
  exact (synth_foldlAddShift X ps fun x => X x <<< p₀).mono
    (Set.union_subset (Set.union_subset (wordBits_shiftLeft_subset p₀ hc hX) hX) hc)
    subset_rfl le_rfl

/--
Multiplication by a constant `K = P - Q`, where `P` and `Q` are given as shift-sums of `1`:
build `X * P` and `X * Q` as shift-sums of `X`, then subtract (`6w` gates).
-/
public theorem synth_mulConst {w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w) := by
  have hS := synth_subWord (fun x => shiftSum (X x) p₀ ps) (fun x => shiftSum (X x) q₀ qs)
  have hfin := ((synth_shiftSum X p₀ ps).union (synth_shiftSum X q₀ qs)).trans
    (hS.mono (by rintro f ((h | h) | h) <;> simp only [Set.mem_union, h, true_or, or_true])
      subset_rfl le_rfl)
  have hfun : (fun x => X x * K) = fun x => shiftSum (X x) p₀ ps - shiftSum (X x) q₀ qs := by
    funext x
    rw [← hK, BitVec.mul_sub, ← shiftSum_eq_mul, ← shiftSum_eq_mul]
  rw [hfun]
  exact hfin
