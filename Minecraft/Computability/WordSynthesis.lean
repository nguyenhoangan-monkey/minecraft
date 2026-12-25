module

public import Minecraft.Computability.Unranker
import Mathlib.Tactic.Convert
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.NormNum

/-!
# Word-level GF(2) synthesis

A `w`-bit word computed from the circuit inputs is represented by `wordBits W`, the set of its `w`
bit functions. `Synthesis gf2Interp S T c` says that `c` gates of the GF(2) basis (constants, XOR and
AND, one each) compute every function in `T` from those in `S`. This file builds word operations out
of such gates: moving bits around (shifts, slices, concatenation) costs nothing once the operands'
bits and the two constants are available, and XOR, addition, subtraction, equality and
multiplication by a constant come with exact gate counts.
-/

open Cslib.Circuits

@[expose] public def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i

@[expose] public def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

/-- Close subset goals between nested `∪`-trees without unfolding set definitions. -/
macro "subset_union" : tactic =>
  `(tactic| (repeat' refine Set.union_subset ?_ ?_
             all_goals (intro _ hf; simp only [Set.mem_union, hf, true_or, or_true])))

public theorem synth_xor {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    {a b : ℕ} (hf : Synthesis gf2Interp s {f} a) (hg : Synthesis gf2Interp s {g} b) :
    Synthesis gf2Interp s {fun x => f x ^^ g x} (a + b + 1) := by
  simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.xor

public theorem synth_and {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    {a b : ℕ} (hf : Synthesis gf2Interp s {f} a) (hg : Synthesis gf2Interp s {g} b) :
    Synthesis gf2Interp s {fun x => f x && g x} (a + b + 1) := by
  simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.and

public theorem synth_xor_mem {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    (hf : f ∈ s) (hg : g ∈ s) : Synthesis gf2Interp s {fun x => f x ^^ g x} 1 :=
  synth_xor (Synthesis.of_mem hf) (Synthesis.of_mem hg)

public theorem synth_and_mem {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    (hf : f ∈ s) (hg : g ∈ s) : Synthesis gf2Interp s {fun x => f x && g x} 1 :=
  synth_and (Synthesis.of_mem hf) (Synthesis.of_mem hg)

public theorem synth_constBits {n : ℕ} (s : Set ((Fin n → Bool) → Bool)) :
    Synthesis gf2Interp s (constBits n) 2 := by
  have h0 := Synthesis.gate (I := gf2Interp) (s := s) (Gf2Op.const false)
    (fun i => i.elim0) (fun i => i.elim0)
  have h1 := Synthesis.gate (I := gf2Interp) (s := s) (Gf2Op.const true)
    (fun i => i.elim0) (fun i => i.elim0)
  refine (Synthesis.union h0 h1).mono subset_rfl ?_ le_rfl
  rintro f (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Run a second synthesis after a first one, feeding it the sources and everything built so far. -/
public theorem synth_step {n : ℕ} {Src S' T T' : Set ((Fin n → Bool) → Bool)} {a b : ℕ}
    (h₁ : Synthesis gf2Interp Src T a) (h₂ : Synthesis gf2Interp S' T' b) (hS : S' ⊆ Src ∪ T) :
    Synthesis gf2Interp Src (T ∪ T') (a + b) :=
  Synthesis.comp h₁ (h₂.mono hS subset_rfl le_rfl)

/-! ## Rewiring words

Shifts, rotations, slices and concatenations only move bits around, so their bits are already
available once the bits of their operands (and the two constants) are. -/

public theorem wordBits_const_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)} (K : BitVec w)
    (hc : constBits n ⊆ U) : wordBits (fun _ : Fin n → Bool => K) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  cases h : K.getLsbD i
  · exact hc (Or.inl (funext fun _ => h))
  · exact hc (Or.inr (funext fun _ => h))

public theorem wordBits_extractLsb'_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {W : (Fin n → Bool) → BitVec w} (s m : ℕ) (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) :
    wordBits (fun x => (W x).extractLsb' s m) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  by_cases h : s + (i : ℕ) < w
  · have hf : (fun x => ((W x).extractLsb' s m).getLsbD i) =
        fun x => (W x).getLsbD (⟨s + i, h⟩ : Fin w) := by
      funext x
      simp [i.isLt]
    beta_reduce
    rw [hf]
    exact hW ⟨_, rfl⟩
  · have hf : (fun x => ((W x).extractLsb' s m).getLsbD i) = fun _ => false := by
      funext x
      simp [BitVec.getLsbD_of_ge _ (s + i) (Nat.le_of_not_lt h)]
    beta_reduce
    rw [hf]
    exact hc (Or.inl rfl)

public theorem wordBits_ushiftRight_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {W : (Fin n → Bool) → BitVec w} (k : ℕ) (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) :
    wordBits (fun x => W x >>> k) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  have hf : (fun x => (W x >>> k).getLsbD i) = fun x => ((W x).extractLsb' k w).getLsbD i := by
    funext x
    simp [i.isLt]
  beta_reduce
  rw [hf]
  exact wordBits_extractLsb'_subset k w hc hW ⟨i, rfl⟩

public theorem wordBits_setWidth_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {W : (Fin n → Bool) → BitVec w} (m : ℕ) (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) :
    wordBits (fun x => (W x).setWidth m) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  have hf : (fun x => ((W x).setWidth m).getLsbD i) =
      fun x => ((W x).extractLsb' 0 m).getLsbD i := by
    funext x
    simp [i.isLt]
  beta_reduce
  rw [hf]
  exact wordBits_extractLsb'_subset 0 m hc hW ⟨i, rfl⟩

public theorem wordBits_append_subset {n w₁ w₂ : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {A : (Fin n → Bool) → BitVec w₁} {B : (Fin n → Bool) → BitVec w₂}
    (hA : wordBits A ⊆ U) (hB : wordBits B ⊆ U) : wordBits (fun x => A x ++ B x) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  have hi := i.isLt
  by_cases h : (i : ℕ) < w₂
  · have hf : (fun x => (A x ++ B x).getLsbD i) = fun x => (B x).getLsbD (⟨i, h⟩ : Fin w₂) := by
      funext x
      simp only [BitVec.getLsbD_append, h, ↓reduceIte]
    beta_reduce
    rw [hf]
    exact hB ⟨_, rfl⟩
  · have hf : (fun x => (A x ++ B x).getLsbD i) =
        fun x => (A x).getLsbD (⟨i - w₂, by omega⟩ : Fin w₁) := by
      funext x
      simp only [BitVec.getLsbD_append, h, ↓reduceIte]
    beta_reduce
    rw [hf]
    exact hA ⟨_, rfl⟩

public theorem wordBits_shiftLeft_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {V : (Fin n → Bool) → BitVec w} (k : ℕ) (hc : constBits n ⊆ U) (hV : wordBits V ⊆ U) :
    wordBits (fun x => V x <<< k) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : (i : ℕ) < k
  · refine hc (Or.inl ?_)
    funext x
    simp [hi]
  · refine hV ⟨⟨i - k, by omega⟩, ?_⟩
    funext x
    simp [hi]
    exact BitVec.getLsbD_eq_getElem (by omega)

public theorem wordBits_ofBool_setWidth_subset {n : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    (f : (Fin n → Bool) → Bool) (w : ℕ) (hf : f ∈ U) (hc : constBits n ⊆ U) :
    wordBits (fun x => (BitVec.ofBool (f x)).setWidth w) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : (i : ℕ) = 0
  · convert hf using 1
    funext x
    simp [hi, Fin.pos i]
  · refine hc (Or.inl ?_)
    funext x
    simp [BitVec.getLsbD_ofBool, hi]

/-! ## Word arithmetic

Each output bit of XOR costs one gate; addition and subtraction are ripple-carry chains.
Multiplication by a constant `K` writes `K` as a difference of two sums of powers of two and adds
the shifted copies, so its cost depends only on the shift positions. -/

public theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := by
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ wordBits B)
      {fun x => (A x ^^^ B x).getLsbD i} 1 := by
    intro i
    simpa [BitVec.getLsbD_xor] using
      synth_xor_mem (s := wordBits A ∪ wordBits B) (Or.inl ⟨i, rfl⟩) (Or.inr ⟨i, rfl⟩)
  exact (Synthesis.family (fun i : Fin w => fun x => (A x ^^^ B x).getLsbD i)
    (fun _ => 1) hbit).mono subset_rfl subset_rfl (by simp)

public theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w) := by
  have hFA : ∀ a b c : (Fin n → Bool) → Bool, Synthesis gf2Interp {a, b, c}
      {fun x => a x ^^ (b x ^^ c x), fun x => Bool.atLeastTwo (a x) (b x) (c x)} 5 := by
    intro a b c
    have h1 := synth_xor_mem (s := {a, b, c}) (f := b) (g := c) (by simp) (by simp)
    have h2 := synth_xor_mem (s := {a, b, c} ∪ {fun x => b x ^^ c x})
      (f := a) (g := fun x => b x ^^ c x) (by simp) (by simp)
    have h3 := synth_and_mem (s := {a, b, c} ∪ {fun x => b x ^^ c x})
      (f := b) (g := c) (by simp) (by simp)
    have h4 := synth_and_mem (s := {a, b, c} ∪ {fun x => b x ^^ c x})
      (f := a) (g := fun x => b x ^^ c x) (by simp) (by simp)
    have h5 := synth_xor_mem
      (s := ({a, b, c} ∪ {fun x => b x ^^ c x}) ∪
        ({fun x => a x ^^ (b x ^^ c x)} ∪ {fun x => b x && c x} ∪
          {fun x => a x && (b x ^^ c x)}))
      (f := fun x => b x && c x) (g := fun x => a x && (b x ^^ c x)) (by simp) (by simp)
    refine (h1.comp (((h2.union h3).union h4).comp h5)).mono subset_rfl ?_ (by norm_num)
    rintro f (rfl | rfl)
    · simp
    · refine Or.inr (Or.inr ?_)
      funext x
      cases a x <;> cases b x <;> cases c x <;> rfl

  have hpre : ∀ k, k ≤ w → Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      ({fun x => BitVec.carry k (A x) (B x) (cin x)} ∪
        {f | ∃ j < k, f = fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD j})
      (5 * k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine (Synthesis.of_subset ?_).mono subset_rfl subset_rfl (by simp)
      rintro f (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr (funext fun x => BitVec.carry_zero)
      · exact absurd hj (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk
      have hkw : k < w := by omega
      refine ((ih (by omega)).comp ((hFA (fun x => (A x).getLsbD k) (fun x => (B x).getLsbD k)
        (fun x => BitVec.carry k (A x) (B x) (cin x))).mono ?hsub subset_rfl le_rfl)).mono
          subset_rfl ?htgt (by omega)
      case hsub =>
        rintro f (rfl | rfl | rfl)
        · exact Or.inl (Or.inl (Or.inl ⟨⟨k, hkw⟩, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨k, hkw⟩, rfl⟩))
        · exact Or.inr (Or.inl rfl)
      case htgt =>
        rintro f (rfl | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inr (funext fun x => BitVec.carry_succ k (A x) (B x) (cin x)))
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
          · exact Or.inr (Or.inl
              (funext fun x => BitVec.getLsbD_add_add_bool hkw (A x) (B x) (cin x)))

  refine (hpre w le_rfl).mono subset_rfl ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact Or.inr ⟨i.val, i.isLt, rfl⟩

public theorem synth_addWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
      (wordBits fun x => A x + B x) (5 * w) := by
  refine (synth_adc A B (fun _ => false)).mono
    (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Or.inl rfl))) ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => by simp⟩

public theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := by
  have hk := wordBits_const_subset K (U := wordBits A ∪ constBits n) Set.subset_union_right
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ constBits n)
      {fun x => (A x ^^^ K).getLsbD i} 1 := by
    intro i
    simpa [BitVec.getLsbD_xor] using
      synth_xor_mem (s := wordBits A ∪ constBits n) (Or.inl ⟨i, rfl⟩) (hk ⟨i, rfl⟩)
  exact (Synthesis.family (fun (i : Fin w) x => (A x ^^^ K).getLsbD i)
    (fun _ => 1) hbit).mono subset_rfl subset_rfl (by simp)

public theorem synth_eqWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) {fun x => A x == B x} (3 * w) := by
  have ht : (fun _ : Fin n → Bool => true) ∈ wordBits A ∪ wordBits B ∪ constBits n :=
    Or.inr (Or.inr rfl)
  have he : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
      {fun x => !((A x).getLsbD i ^^ (B x).getLsbD i)} 2 := by
    intro i
    have hxor := synth_xor_mem (s := wordBits A ∪ wordBits B ∪ constBits n)
      (Or.inl (Or.inl ⟨i, rfl⟩)) (Or.inl (Or.inr ⟨i, rfl⟩))
    simpa [Bool.xor_true] using synth_xor hxor (Synthesis.of_mem ht)
  have hand : ∀ f g : (Fin n → Bool) → Bool,
      Synthesis gf2Interp {f, g} {fun x => f x && g x} 1 := fun f g =>
    synth_and_mem (s := {f, g}) (Set.mem_insert f {g}) (Set.mem_insert_of_mem f rfl)
  have hF := Synthesis.foldr (I := gf2Interp) (s := wordBits A ∪ wordBits B ∪ constBits n)
    (fun a b : Bool => a && b) 1 hand (List.finRange w)
    (f := fun i x => !((A x).getLsbD i ^^ (B x).getLsbD i)) (cost := fun _ => 2)
    (seed := fun _ => true) (Synthesis.of_mem ht) (fun i _ => he i)

  have hfold : ∀ (x : Fin n → Bool) (l : List (Fin w)),
      l.foldr (fun (i : Fin w) acc => (!((A x).getLsbD i ^^ (B x).getLsbD i)) && acc) true =
        l.all (fun i => !((A x).getLsbD i ^^ (B x).getLsbD i)) := by
    intro x l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons, List.all_cons, ih]

  have hfun : (fun x => A x == B x) = fun x => (List.finRange w).foldr
      (fun (i : Fin w) acc => (!((A x).getLsbD i ^^ (B x).getLsbD i)) && acc) true := by
    funext x
    rw [hfold, Bool.eq_iff_iff, beq_iff_eq, List.all_eq_true]
    constructor
    · intro h i _
      simp [h]
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hj' := h ⟨j, hj⟩ (List.mem_finRange _)
      revert hj'
      simp only
      cases (A x).getLsbD j <;> cases (B x).getLsbD j <;> simp
  refine hF.mono subset_rfl ?_ ?_
  · rw [Set.singleton_subset_iff, Set.mem_singleton_iff, hfun]
  · simp [List.map_const', List.sum_replicate]
    omega

public theorem synth_subWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
      (wordBits fun x => A x - B x) (6 * w) := by
  have hsub : ∀ a b : BitVec w,
      a - b = a + (b ^^^ BitVec.allOnes w) + (BitVec.ofBool true).setWidth w := by
    intro a b
    rw [BitVec.xor_allOnes, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp

  have h1 : Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
      (wordBits fun x => B x ^^^ BitVec.allOnes w) w :=
    (synth_xorConstWord B (BitVec.allOnes w)).mono (by subset_union) subset_rfl le_rfl

  have h2 : Synthesis gf2Interp
      (wordBits A ∪ wordBits B ∪ constBits n ∪ wordBits fun x => B x ^^^ BitVec.allOnes w)
      (wordBits fun x => A x - B x) (5 * w) := by
    have hfun : (fun x => A x - B x) = fun x =>
        A x + (B x ^^^ BitVec.allOnes w) + (BitVec.ofBool ((fun _ => true) x)).setWidth w := by
      funext x
      exact hsub (A x) (B x)
    rw [hfun]
    refine (synth_adc A (fun x => B x ^^^ BitVec.allOnes w) (fun _ => true)).mono
      (Set.union_subset (by subset_union) ?_) subset_rfl le_rfl
    have htrue : (fun _ : Fin n → Bool => true) ∈ constBits n := Or.inr rfl
    exact Set.singleton_subset_iff.mpr (by simp only [Set.mem_union, htrue, or_true, true_or])
  exact (Synthesis.trans h1 h2).mono subset_rfl subset_rfl (by omega)

@[expose] public def shiftSum {w : ℕ} (X : BitVec w) (p₀ : ℕ) (ps : List ℕ) : BitVec w :=
  ps.foldl (fun acc p => acc + (X <<< p)) (X <<< p₀)

@[expose] public def shiftSumCost (w : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => 5 * (w - p)).sum

public theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w) := by
  have hshl_mul : ∀ (Y : BitVec w) (p : ℕ), Y <<< p = Y * (1#w <<< p) := fun Y p =>
    BitVec.shiftLeft_eq_mul_twoPow Y p

  have hfold : ∀ (Y : BitVec w) (ps : List ℕ) (acc : BitVec w),
      ps.foldl (fun a p => a + (Y <<< p)) (Y * acc) =
        Y * ps.foldl (fun a p => a + (1#w <<< p)) acc := by
    intro Y ps
    induction ps with
    | nil => intro acc; rfl
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [hshl_mul Y p, ← BitVec.mul_add, ih]
  have hmul : ∀ (Y : BitVec w) (p₀ : ℕ) (ps : List ℕ),
      shiftSum Y p₀ ps = Y * shiftSum (1#w) p₀ ps := by
    intro Y p₀ ps
    unfold shiftSum
    rw [hshl_mul Y p₀, hfold]

  have hB : ∀ (a y : BitVec w) (p i : ℕ), p ≤ w → i < w →
      (a + (y <<< p)).getLsbD i =
        if i < p then a.getLsbD i
        else (a.extractLsb' p (w - p) + y.setWidth (w - p)).getLsbD (i - p) := by
    intro a y p i hp hi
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

  have haddShift : ∀ (A : (Fin n → Bool) → BitVec w) (p : ℕ),
      Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
        (wordBits fun x => A x + (X x <<< p)) (5 * (w - p)) := by
    intro A p
    by_cases hp : p ≤ w
    · have hadc' : Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
          (wordBits fun x => (A x).extractLsb' p (w - p) + (X x).setWidth (w - p))
          (5 * (w - p)) :=
        (synth_addWord (fun x => (A x).extractLsb' p (w - p))
          (fun x => (X x).setWidth (w - p))).mono
          (Set.union_subset (Set.union_subset
            (wordBits_extractLsb'_subset p (w - p) (by subset_union) (by subset_union))
            (wordBits_setWidth_subset (w - p) (by subset_union) (by subset_union)))
            (by subset_union)) subset_rfl le_rfl
      refine (hadc'.trans (Synthesis.of_subset ?_)).mono subset_rfl subset_rfl (by omega)
      rintro _ ⟨i, rfl⟩
      by_cases hip : (i : ℕ) < p
      · refine Or.inl (Or.inl (Or.inl ⟨i, ?_⟩))
        funext x
        beta_reduce
        rw [hB _ _ p i hp i.isLt]
        simp [hip]
      · refine Or.inr ⟨⟨i - p, by omega⟩, ?_⟩
        funext x
        beta_reduce
        rw [hB _ _ p i hp i.isLt]
        simp [hip]
    · have h0 : ∀ x, X x <<< p = 0#w := fun x => BitVec.shiftLeft_eq_zero (by omega)
      refine (Synthesis.of_subset ?_).mono subset_rfl subset_rfl (Nat.zero_le _)
      rintro _ ⟨i, rfl⟩
      exact Or.inl (Or.inl ⟨i, by funext x; simp [h0]⟩)

  have hchain : ∀ (ps : List ℕ) (A : (Fin n → Bool) → BitVec w),
      Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
        (wordBits fun x => ps.foldl (fun acc p => acc + (X x <<< p)) (A x))
        (shiftSumCost w ps) := by
    intro ps
    induction ps with
    | nil =>
      intro A
      exact (Synthesis.of_subset (Set.subset_union_left.trans Set.subset_union_left)).mono
        subset_rfl subset_rfl (Nat.zero_le _)
    | cons p ps ih =>
      intro A
      have h2 := (ih fun x => A x + (X x <<< p)).mono
        (s' := (wordBits A ∪ wordBits X ∪ constBits n) ∪ wordBits fun x => A x + (X x <<< p))
        (by subset_union) subset_rfl le_rfl
      exact ((haddShift A p).trans h2).mono subset_rfl subset_rfl (by simp [shiftSumCost])

  have hchainS : ∀ (q : ℕ) (qs : List ℕ), Synthesis gf2Interp (wordBits X ∪ constBits n)
      (wordBits fun x => shiftSum (X x) q qs) (shiftSumCost w qs) := fun q qs =>
    (hchain qs fun x => X x <<< q).mono
      (Set.union_subset (Set.union_subset
        (wordBits_shiftLeft_subset q Set.subset_union_right Set.subset_union_left)
        Set.subset_union_left) Set.subset_union_right)
      subset_rfl le_rfl

  have hS := synth_subWord (fun x => shiftSum (X x) p₀ ps) (fun x => shiftSum (X x) q₀ qs)
  have hfin := ((hchainS p₀ ps).union (hchainS q₀ qs)).trans
    (hS.mono (by subset_union) subset_rfl le_rfl)
  have hfun : (fun x => X x * K) = fun x => shiftSum (X x) p₀ ps - shiftSum (X x) q₀ qs := by
    funext x
    rw [← hK, BitVec.mul_sub, ← hmul, ← hmul]
  rw [hfun]
  exact hfin
