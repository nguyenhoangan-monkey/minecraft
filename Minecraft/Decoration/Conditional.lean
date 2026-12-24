module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.SeedSpace

open Cslib.Circuits

/-! ## 1. BitVec / GF(2) synthesis primitives and word rewiring -/

def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i

def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

/-- Close subset goals between nested `∪`-trees without unfolding set definitions. -/
local macro "subset_union" : tactic =>
  `(tactic| (repeat' refine Set.union_subset ?_ ?_
             all_goals (intro _ hf; simp only [Set.mem_union, hf, true_or, or_true])))

theorem synth_xor {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    {a b : ℕ} (hf : Synthesis gf2Interp s {f} a) (hg : Synthesis gf2Interp s {g} b) :
    Synthesis gf2Interp s {fun x => f x ^^ g x} (a + b + 1) := by
  simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.xor

theorem synth_and {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    {a b : ℕ} (hf : Synthesis gf2Interp s {f} a) (hg : Synthesis gf2Interp s {g} b) :
    Synthesis gf2Interp s {fun x => f x && g x} (a + b + 1) := by
  simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.and

theorem synth_xor_mem {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    (hf : f ∈ s) (hg : g ∈ s) : Synthesis gf2Interp s {fun x => f x ^^ g x} 1 :=
  synth_xor (Synthesis.of_mem hf) (Synthesis.of_mem hg)

theorem synth_and_mem {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    (hf : f ∈ s) (hg : g ∈ s) : Synthesis gf2Interp s {fun x => f x && g x} 1 :=
  synth_and (Synthesis.of_mem hf) (Synthesis.of_mem hg)

theorem synth_constBits {n : ℕ} (s : Set ((Fin n → Bool) → Bool)) :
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
theorem synth_step {n : ℕ} {Src S' T T' : Set ((Fin n → Bool) → Bool)} {a b : ℕ}
    (h₁ : Synthesis gf2Interp Src T a) (h₂ : Synthesis gf2Interp S' T' b) (hS : S' ⊆ Src ∪ T) :
    Synthesis gf2Interp Src (T ∪ T') (a + b) :=
  Synthesis.comp h₁ (h₂.mono hS subset_rfl le_rfl)

/-! ### Rewiring words

Shifts, rotations, slices and concatenations only move bits around, so their bits are already
available once the bits of their operands (and the two constants) are. -/

theorem wordBits_const_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)} (K : BitVec w)
    (hc : constBits n ⊆ U) : wordBits (fun _ : Fin n → Bool => K) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  cases h : K.getLsbD i
  · exact hc (Or.inl (funext fun _ => h))
  · exact hc (Or.inr (funext fun _ => h))

theorem wordBits_extractLsb'_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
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

theorem wordBits_ushiftRight_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {W : (Fin n → Bool) → BitVec w} (k : ℕ) (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) :
    wordBits (fun x => W x >>> k) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  have hf : (fun x => (W x >>> k).getLsbD i) = fun x => ((W x).extractLsb' k w).getLsbD i := by
    funext x
    simp [i.isLt]
  beta_reduce
  rw [hf]
  exact wordBits_extractLsb'_subset k w hc hW ⟨i, rfl⟩

theorem wordBits_setWidth_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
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

theorem wordBits_append_subset {n w₁ w₂ : ℕ} {U : Set ((Fin n → Bool) → Bool)}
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

theorem wordBits_rotl_subset {n : ℕ} {U : Set ((Fin n → Bool) → Bool)}
    {V : (Fin n → Bool) → u64} (r : ℕ) (hr : r ≤ 64) (hV : wordBits V ⊆ U) :
    wordBits (fun x => rotl (V x) r) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : (i : ℕ) < r
  · refine hV ⟨⟨64 - r + i, by omega⟩, ?_⟩
    funext x
    simp [rotl, hi]
  · refine hV ⟨⟨i - r, by omega⟩, ?_⟩
    funext x
    simp [rotl, hi, BitVec.getLsbD_of_ge (V x) (64 - r + i) (by omega)]
    exact BitVec.getLsbD_eq_getElem (by omega)

theorem wordBits_shiftLeft_subset {n w : ℕ} {U : Set ((Fin n → Bool) → Bool)}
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

theorem wordBits_ofBool_setWidth_subset {n : ℕ} {U : Set ((Fin n → Bool) → Bool)}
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

theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := by
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ wordBits B)
      {fun x => (A x ^^^ B x).getLsbD i} 1 := by
    intro i
    simpa [BitVec.getLsbD_xor] using
      synth_xor_mem (s := wordBits A ∪ wordBits B) (Or.inl ⟨i, rfl⟩) (Or.inr ⟨i, rfl⟩)
  exact (Synthesis.family (fun i : Fin w => fun x => (A x ^^^ B x).getLsbD i)
    (fun _ => 1) hbit).mono subset_rfl subset_rfl (by simp)

theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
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

theorem synth_addWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
      (wordBits fun x => A x + B x) (5 * w) := by
  refine (synth_adc A B (fun _ => false)).mono
    (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Or.inl rfl))) ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => by simp⟩

theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := by
  have hk := wordBits_const_subset K (U := wordBits A ∪ constBits n) Set.subset_union_right
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ constBits n)
      {fun x => (A x ^^^ K).getLsbD i} 1 := by
    intro i
    simpa [BitVec.getLsbD_xor] using
      synth_xor_mem (s := wordBits A ∪ constBits n) (Or.inl ⟨i, rfl⟩) (hk ⟨i, rfl⟩)
  exact (Synthesis.family (fun (i : Fin w) x => (A x ^^^ K).getLsbD i)
    (fun _ => 1) hbit).mono subset_rfl subset_rfl (by simp)

theorem synth_eqWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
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

theorem synth_subWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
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

def shiftSum {w : ℕ} (X : BitVec w) (p₀ : ℕ) (ps : List ℕ) : BitVec w :=
  ps.foldl (fun acc p => acc + (X <<< p)) (X <<< p₀)

def shiftSumCost (w : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => 5 * (w - p)).sum

theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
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

/-! ## 2. Radix-4 Booth multiplication by a world-border coordinate

`synth_mulConst` charges `5 * (w - p)` gates for each shift `p` after the first one on either
side. Radix-4 Booth recoding writes the 60-bit constant `K` as digits `a + b - 2c ∈ {-2, …, 2}`
at weights `4 ^ i`, where `a, b, c` are bits `2i - 1`, `2i`, `2i + 1` of `K`. Each nonzero digit is
one shift, at position `2i` or `2i + 1`. A world-border coordinate has `|K| < 2 ^ 21`, so digits
`0, …, 10` already give `K` modulo `2 ^ 60`. Digit `0` becomes the free head shift, and the
remaining ten shifts cost at most `∑ 5 * (60 - 2i) = 2450` gates.
-/

/-- The value `∑ 2 ^ p` of a list of shift positions. -/
def shiftVal (ps : List ℕ) : ℕ := (ps.map (2 ^ ·)).sum

theorem shiftVal_cons (p : ℕ) (ps : List ℕ) : shiftVal (p :: ps) = 2 ^ p + shiftVal ps := by
  simp [shiftVal]

theorem shiftVal_append (ps qs : List ℕ) : shiftVal (ps ++ qs) = shiftVal ps + shiftVal qs := by
  simp [shiftVal]

theorem shiftSumCost_append (w : ℕ) (ps qs : List ℕ) :
    shiftSumCost w (ps ++ qs) = shiftSumCost w ps + shiftSumCost w qs := by
  simp [shiftSumCost]

/-- The shift of a positive Booth digit `a + b - 2c` at index `i`: `+1` is `2 ^ (2i)` and `+2` is
`2 ^ (2i + 1)`. -/
def boothPos (a b c : Bool) (i : ℕ) : List ℕ :=
  match a, b, c with
  | true, false, false | false, true, false => [2 * i]
  | true, true, false => [2 * i + 1]
  | _, _, _ => []

/-- The shift of a negative Booth digit `a + b - 2c` at index `i`: `-1` is `-2 ^ (2i)` and `-2` is
`-2 ^ (2i + 1)`. -/
def boothNeg (a b c : Bool) (i : ℕ) : List ℕ :=
  match a, b, c with
  | true, false, true | false, true, true => [2 * i]
  | false, false, true => [2 * i + 1]
  | _, _, _ => []

/-- The shifts that `digit` (`boothPos` or `boothNeg`) picks from Booth digits `1, …, m` of `K`. -/
def boothTail (digit : Bool → Bool → Bool → ℕ → List ℕ) (K : BitVec 60) : ℕ → List ℕ
  | 0 => []
  | m + 1 => boothTail digit K m ++
      digit (K.getLsbD (2 * m + 1)) (K.getLsbD (2 * m + 2)) (K.getLsbD (2 * m + 3)) (m + 1)

/-- Booth digit `i` is worth `(a + b - 2c) * 4 ^ i`; this is that identity without subtraction. -/
theorem boothDigit_val (a b c : Bool) (i : ℕ) :
    shiftVal (boothPos a b c i) + 2 * 4 ^ i * c.toNat =
      shiftVal (boothNeg a b c i) + 4 ^ i * (a.toNat + b.toNat) := by
  have h0 : (2 : ℕ) ^ (2 * i) = 4 ^ i := by rw [pow_mul]; norm_num
  have h1 : (2 : ℕ) ^ (2 * i + 1) = 2 * 4 ^ i := by rw [pow_succ, h0, mul_comm]
  cases a <;> cases b <;> cases c <;> simp [boothPos, boothNeg, shiftVal, h0, h1] <;> ring

/-- A digit has at most one shift, at position at least `2i`, so it costs at most
`5 * (60 - 2i)`. -/
theorem boothDigit_cost (a b c : Bool) (i : ℕ) :
    shiftSumCost 60 (boothPos a b c i) + shiftSumCost 60 (boothNeg a b c i) ≤ 5 * (60 - 2 * i) := by
  cases a <;> cases b <;> cases c <;> simp [boothPos, boothNeg, shiftSumCost] <;> omega

theorem boothPos_length (a b c : Bool) (i : ℕ) : (boothPos a b c i).length ≤ 1 := by
  cases a <;> cases b <;> cases c <;> simp [boothPos]

theorem boothNeg_length (a b c : Bool) (i : ℕ) : (boothNeg a b c i).length ≤ 1 := by
  cases a <;> cases b <;> cases c <;> simp [boothNeg]

/-- Splitting off the base-4 digit `(b + 2c)` of `K` at index `i`, where `b` and `c` are bits
`2i` and `2i + 1`. -/
theorem toNat_mod_four_pow_succ {w : ℕ} (K : BitVec w) (i : ℕ) :
    K.toNat % 4 ^ (i + 1) = K.toNat % 4 ^ i +
      4 ^ i * ((K.getLsbD (2 * i)).toNat + 2 * (K.getLsbD (2 * i + 1)).toNat) := by
  have hbit : ∀ j, K.toNat % 2 ^ (j + 1) = K.toNat % 2 ^ j + 2 ^ j * (K.getLsbD j).toNat := by
    intro j
    rw [Nat.mod_pow_succ, ← BitVec.testBit_toNat, Nat.toNat_testBit]
  have h0 : (4 : ℕ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
  have h1 : (4 : ℕ) ^ (i + 1) = 2 ^ (2 * i + 1 + 1) := by rw [pow_succ, h0]; ring
  rw [h1, hbit, hbit, h0]
  ring

/--
The Booth digits `0, …, m` of `K` add up to `K` modulo `4 ^ (m + 1)`, up to the borrow
`k(2m+1) * 4 ^ (m + 1)` that the top digit takes from the next one. Positive and negative shifts
are kept on opposite sides so the identity stays in `ℕ`.
-/
theorem boothTail_val (K : BitVec 60) (m : ℕ) :
    shiftVal (boothPos false (K.getLsbD 0) (K.getLsbD 1) 0) + shiftVal (boothTail boothPos K m) +
        4 ^ (m + 1) * (K.getLsbD (2 * m + 1)).toNat =
      K.toNat % 4 ^ (m + 1) + shiftVal (boothNeg false (K.getLsbD 0) (K.getLsbD 1) 0) +
        shiftVal (boothTail boothNeg K m) := by
  induction m with
  | zero =>
    have hd := boothDigit_val false (K.getLsbD 0) (K.getLsbD 1) 0
    have hmod := toNat_mod_four_pow_succ K 0
    simp only [boothTail, shiftVal, List.map_nil, List.sum_nil, pow_zero, Nat.mod_one,
      Nat.mul_zero, Nat.add_zero, zero_add, pow_one, Bool.toNat_false] at hd hmod ⊢
    omega
  | succ m ih =>
    have hd := boothDigit_val (K.getLsbD (2 * m + 1)) (K.getLsbD (2 * m + 2))
      (K.getLsbD (2 * m + 3)) (m + 1)
    have hmod := toNat_mod_four_pow_succ K (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 + 1 = 2 * m + 3 by ring] at hmod
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    simp only [boothTail, shiftVal_append]
    generalize K.toNat % 4 ^ (m + 1 + 1) = r₂ at hmod ⊢
    generalize K.toNat % 4 ^ (m + 1) = r₁ at hmod ih ⊢
    rw [pow_succ 4 (m + 1)]
    generalize 4 ^ (m + 1) = q at hd hmod ih ⊢
    generalize K.getLsbD (2 * m + 1) = a at hd hmod ih ⊢
    generalize K.getLsbD (2 * m + 2) = b at hd hmod ih ⊢
    generalize K.getLsbD (2 * m + 3) = c at hd hmod ih ⊢
    cases a <;> cases b <;> cases c <;>
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
        Nat.zero_add] at hd hmod ih ⊢ <;> omega

/-- Digits `1, …, m` cost at most `∑ i ∈ [1, m], 5 * (60 - 2i) = 300 m - 5 m (m + 1)`. -/
theorem boothTail_cost (K : BitVec 60) (m : ℕ) (hm : m ≤ 10) :
    shiftSumCost 60 (boothTail boothPos K m) + shiftSumCost 60 (boothTail boothNeg K m) +
      5 * (m * (m + 1)) ≤ 300 * m := by
  induction m with
  | zero => simp [boothTail, shiftSumCost]
  | succ m ih =>
    have hd := boothDigit_cost (K.getLsbD (2 * m + 1)) (K.getLsbD (2 * m + 2))
      (K.getLsbD (2 * m + 3)) (m + 1)
    have hih := ih (by omega)
    have e : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    simp only [boothTail, shiftSumCost_append]
    rw [e]
    omega

/--
A world-border coordinate `X` satisfies `|X| < 2 ^ 21`. Its low 60 bits `K` therefore agree, modulo
`2 ^ 60`, with the 22-bit two's-complement number `K mod 4 ^ 11 - k21 * 4 ^ 11`: either exactly
(`X ≥ 0`, where `k21 = 0`) or after adding `2 ^ 60` (`X < 0`, where `k21 = 1`).
-/
theorem worldBorder_toNat_mod (X : u64) (hX : WorldBorder X) :
    (X.setWidth 60).toNat % 4 ^ 11 =
        (X.setWidth 60).toNat + 4 ^ 11 * ((X.setWidth 60).getLsbD 21).toNat ∨
      (X.setWidth 60).toNat % 4 ^ 11 + 2 ^ 60 =
        (X.setWidth 60).toNat + 4 ^ 11 * ((X.setWidth 60).getLsbD 21).toNat := by
  obtain ⟨h1, h2⟩ := hX
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  rw [← BitVec.testBit_toNat, Nat.toNat_testBit, BitVec.toNat_setWidth]
  have := X.isLt
  split_ifs at h1 h2 <;> omega

/-- `shiftSum (1#60) p₀ ps` is the number `2 ^ p₀ + ∑ 2 ^ p`, reduced modulo `2 ^ 60`. -/
theorem shiftSum_one_toNat (p₀ : ℕ) (ps : List ℕ) :
    (shiftSum (1#60) p₀ ps).toNat = ((1#60 <<< p₀).toNat + shiftVal ps) % 2 ^ 60 := by
  unfold shiftSum
  suffices h : ∀ acc : BitVec 60,
      (ps.foldl (fun acc p => acc + (1#60 <<< p)) acc).toNat = (acc.toNat + shiftVal ps) % 2 ^ 60
    from h _
  induction ps with
  | nil =>
    intro acc
    simp [shiftVal, Nat.mod_eq_of_lt acc.isLt]
  | cons p ps ih =>
    intro acc
    have hp : (1#60 <<< p).toNat = 2 ^ p % 2 ^ 60 := by
      simp [BitVec.toNat_shiftLeft, Nat.one_shiftLeft]
    rw [List.foldl_cons, ih, BitVec.toNat_add, hp, shiftVal_cons]
    generalize shiftVal ps = s
    generalize 2 ^ p = t
    omega

/-- A head shift taken from a list of at most one position; the empty list gives `1 <<< 60 = 0`. -/
theorem one_shiftLeft_headD_toNat (ps : List ℕ) (h : ps.length ≤ 1) :
    (1#60 <<< ps.headD 60).toNat = shiftVal ps % 2 ^ 60 := by
  match ps, h with
  | [], _ => simp [shiftVal]
  | [p], _ => simp [shiftVal, BitVec.toNat_shiftLeft, Nat.one_shiftLeft]
  | _ :: _ :: _, h => simp at h

/-- A world-border coordinate is a shift-and-add constant with at most `2450` gates of tail
shifts: Booth digit `0` gives the two head shifts, digits `1, …, 10` the tails. -/
theorem exists_booth_recoding (X : u64) (hX : WorldBorder X) :
    ∃ (p₀ q₀ : ℕ) (ps qs : List ℕ),
      shiftSum (1#60) p₀ ps - shiftSum (1#60) q₀ qs = X.setWidth 60 ∧
        shiftSumCost 60 ps + shiftSumCost 60 qs ≤ 2450 := by
  have hw := worldBorder_toNat_mod X hX
  generalize X.setWidth 60 = K at hw ⊢
  refine ⟨(boothPos false (K.getLsbD 0) (K.getLsbD 1) 0).headD 60,
    (boothNeg false (K.getLsbD 0) (K.getLsbD 1) 0).headD 60,
    boothTail boothPos K 10, boothTail boothNeg K 10, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    have hv := boothTail_val K 10
    have hp := one_shiftLeft_headD_toNat _ (boothPos_length false (K.getLsbD 0) (K.getLsbD 1) 0)
    have hq := one_shiftLeft_headD_toNat _ (boothNeg_length false (K.getLsbD 0) (K.getLsbD 1) 0)
    have hK := K.isLt
    rw [BitVec.toNat_sub, shiftSum_one_toNat, shiftSum_one_toNat, hp, hq]
    simp only [show 2 * 10 + 1 = 21 from rfl, show (10 : ℕ) + 1 = 11 from rfl] at hv
    omega
  · have := boothTail_cost K 10 le_rfl
    omega

/-- Multiplying a 60-bit word by a world-border coordinate costs at most `2450 + 6 * 60` gates. -/
theorem synth_mulBorder {n : ℕ} (V : (Fin n → Bool) → BitVec 60) (X : u64) (hX : WorldBorder X) :
    Synthesis gf2Interp (wordBits V ∪ constBits n) (wordBits fun x => V x * X.setWidth 60)
      2810 := by
  obtain ⟨p₀, q₀, ps, qs, hK, hcost⟩ := exists_booth_recoding X hX
  exact (synth_mulConst V _ p₀ q₀ ps qs hK).mono subset_rfl subset_rfl (by omega)

/-! ## 3. Differential sharing in `mix64` across a `v0World` coset

Evaluating `xSetSeed` on the three nonzero coset offsets `v0World δ` (`δ ∈ {1, 2, 3}`) shares
nearly all of the 64-bit multiplications inside `mix64`:
- For `lo = mix64 (x₀ ^^^ v0World δ)`, the offset puts the same two bits at positions `28..29`
  and `58..59`, so `x ^^^ (x >>> 30)` cancels the low copy and only touches the top 6 bits.
- For `hi = mix64 ((x₀ ^^^ v0World δ) + kGolden)`, pinning `x₀[28..29] = 0` lets `kGolden`'s
  `0b11` at bits `28..29` absorb the carry uniformly for every `δ ≠ 0`, sharing the entire first
  64-bit multiply by `kMix1`.
-/

/-- Multiplying by `kMix1` using its signed shift-add decomposition (3,664 gates). -/
theorem synth_mul_kMix1 {n : ℕ} (X : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * kMix1) 3664 :=
  (synth_mulConst X kMix1 0 3 [11, 16, 18, 24, 29, 32, 43, 46]
    [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] (by decide)).mono subset_rfl subset_rfl
    (by norm_num [shiftSumCost])

/-- Multiplying by `kMix2` using its signed shift-add decomposition (3,449 gates). -/
theorem synth_mul_kMix2 {n : ℕ} (X : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * kMix2) 3449 :=
  (synth_mulConst X kMix2 9 0 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63]
    [2, 4, 20, 24, 32, 34, 38, 54] (by decide)).mono subset_rfl subset_rfl
    (by norm_num [shiftSumCost])

/-- The second half of `mix64`: `(B ^^^ (B >>> 27)) * kMix2`, followed by `^^^ (· >>> 31)`. -/
theorem synth_mix64Tail {n : ℕ} (B : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits B ∪ constBits n)
      (wordBits fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^
        ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31) 3577 := by
  have g1 : Synthesis gf2Interp (wordBits B ∪ constBits n)
      (wordBits fun x => B x ^^^ (B x >>> 27)) 64 :=
    (synth_xorWord B (fun x => B x >>> 27)).mono
      (Set.union_subset Set.subset_union_left
        (wordBits_ushiftRight_subset 27 Set.subset_union_right Set.subset_union_left))
      subset_rfl le_rfl
  have c2 := synth_step g1 (synth_mul_kMix2 fun x => B x ^^^ (B x >>> 27)) (by subset_union)
  have c3 := synth_step c2
    (synth_xorWord (fun x => (B x ^^^ (B x >>> 27)) * kMix2)
      (fun x => ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31))
    (Set.union_subset (by subset_union)
      (wordBits_ushiftRight_subset 31 (by subset_union) (by subset_union)))
  exact c3.mono subset_rfl Set.subset_union_right (by norm_num)

/-- The 2-bit coset offset in world-seed coordinates: places `δ` at both bits `28..29` and
bits `58..59` (distance 30) so `x ^^^ (x >>> 30)` cancels the lower copy. -/
def v0World (δ : BitVec 2) : u64 :=
  (δ.setWidth 64 <<< 28) ||| (δ.setWidth 64 <<< 58)

/--
The per-member tail of `mix64 (x₀ ^^^ v0World δ)`. Flipping `x₀` by `v0World δ` only changes
the top six bits of `x₀ ^^^ (x₀ >>> 30)`, so the shared products `BLow` (first multiply of the
low 58 bits) and `P2` (second multiply of the low 31 bits) are reused, and each member only
recomputes a 6-bit and a 33-bit product on the high limbs.
-/
theorem synth_lo1 {n : ℕ} (A0 BLow P2 : (Fin n → Bool) → u64) (δ : BitVec 2) :
    Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits fun x =>
        let bTop : BitVec 6 := (BLow x).extractLsb' 58 6 +
          ((A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
        let cTop : BitVec 33 :=
          bTop ++ (BLow x).extractLsb' 37 21 ++ ((BLow x).extractLsb' 31 6 ^^^ bTop)
        let d : u64 :=
          ((P2 x).extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ (P2 x).extractLsb' 0 31
        d ^^^ (d >>> 31)) 1225 := by
  have hK3 : shiftSum (1#6) 0 [] - shiftSum (1#6) 3 [] = kMix1.setWidth 6 := by decide
  have hK4 : shiftSum (1#33) 9 [12, 16, 22, 26, 28, 32] - shiftSum (1#33) 0 [2, 4, 20, 24] =
      kMix2.setWidth 33 := by decide

  obtain ⟨AH, hAH⟩ : ∃ W : (Fin n → Bool) → BitVec 6,
      W = fun x => (A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ W : (Fin n → Bool) → BitVec 6,
      W = fun x => AH x * kMix1.setWidth 6 := ⟨_, rfl⟩
  obtain ⟨BT, hBT⟩ : ∃ W : (Fin n → Bool) → BitVec 6,
      W = fun x => (BLow x).extractLsb' 58 6 + U x := ⟨_, rfl⟩
  obtain ⟨CM, hCM⟩ : ∃ W : (Fin n → Bool) → BitVec 6,
      W = fun x => (BLow x).extractLsb' 31 6 ^^^ BT x := ⟨_, rfl⟩
  obtain ⟨CT, hCT⟩ : ∃ W : (Fin n → Bool) → BitVec (6 + 21 + 6),
      W = fun x => BT x ++ (BLow x).extractLsb' 37 21 ++ CM x := ⟨_, rfl⟩
  obtain ⟨WZ, hWZ⟩ : ∃ W : (Fin n → Bool) → BitVec 33,
      W = fun x => CT x * kMix2.setWidth 33 := ⟨_, rfl⟩
  obtain ⟨DT, hDT⟩ : ∃ W : (Fin n → Bool) → BitVec 33,
      W = fun x => (P2 x).extractLsb' 31 33 + WZ x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ W : (Fin n → Bool) → BitVec (33 + 31),
      W = fun x => DT x ++ (P2 x).extractLsb' 0 31 := ⟨_, rfl⟩

  have c1 : Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits AH) 6 := by
    rw [hAH]
    exact (synth_xorConstWord (fun x => (A0 x).extractLsb' 58 6) (δ.setWidth 6)).mono
      (Set.union_subset (wordBits_extractLsb'_subset 58 6 (by subset_union) (by subset_union))
        (by subset_union))
      subset_rfl le_rfl

  have e2 : Synthesis gf2Interp (wordBits AH ∪ constBits n) (wordBits U) 36 := by
    rw [hU]
    exact (synth_mulConst AH _ 0 3 [] [] hK3).mono subset_rfl subset_rfl
      (by norm_num [shiftSumCost])
  have c2 := synth_step c1 e2 (by subset_union)

  have e3 : Synthesis gf2Interp
      (wordBits (fun x => (BLow x).extractLsb' 58 6) ∪ wordBits U ∪ constBits n)
      (wordBits BT) 30 := by
    rw [hBT]
    exact (synth_addWord _ U).mono subset_rfl subset_rfl (by norm_num)
  have c3 := synth_step c2 e3 (Set.union_subset (Set.union_subset
    (wordBits_extractLsb'_subset 58 6 (by subset_union) (by subset_union))
    (by subset_union)) (by subset_union))

  have e4 : Synthesis gf2Interp (wordBits (fun x => (BLow x).extractLsb' 31 6) ∪ wordBits BT)
      (wordBits CM) 6 := by
    rw [hCM]
    exact synth_xorWord _ BT
  have c4 := synth_step c3 e4 (Set.union_subset
    (wordBits_extractLsb'_subset 31 6 (by subset_union) (by subset_union)) (by subset_union))

  have e5 : Synthesis gf2Interp (wordBits CT ∪ constBits n) (wordBits WZ) 918 := by
    rw [hWZ]
    exact (synth_mulConst CT _ 9 0 [12, 16, 22, 26, 28, 32] [2, 4, 20, 24] hK4).mono
      subset_rfl subset_rfl (by norm_num [shiftSumCost])
  have hCTsrc : wordBits CT ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM) := by
    rw [hCT]
    exact wordBits_append_subset
      (wordBits_append_subset (by subset_union)
        (wordBits_extractLsb'_subset 37 21 (by subset_union) (by subset_union)))
      (by subset_union)
  have c5 := synth_step c4 e5 (Set.union_subset hCTsrc (by subset_union))

  have e6 : Synthesis gf2Interp
      (wordBits (fun x => (P2 x).extractLsb' 31 33) ∪ wordBits WZ ∪ constBits n)
      (wordBits DT) 165 := by
    rw [hDT]
    exact (synth_addWord _ WZ).mono subset_rfl subset_rfl (by norm_num)
  have c6 := synth_step c5 e6 (Set.union_subset (Set.union_subset
    (wordBits_extractLsb'_subset 31 33 (by subset_union) (by subset_union))
    (by subset_union)) (by subset_union))

  have hDsrc : wordBits D ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM ∪ wordBits WZ ∪ wordBits DT) := by
    rw [hD]
    exact wordBits_append_subset (by subset_union)
      (wordBits_extractLsb'_subset 0 31 (by subset_union) (by subset_union))
  have c7 := synth_step c6 (synth_xorWord D fun x => D x >>> 31)
    (Set.union_subset hDsrc (wordBits_ushiftRight_subset 31 (by subset_union) hDsrc))

  refine c7.mono subset_rfl ?_ (by norm_num)
  subst hD hDT hWZ hCT hCM hBT hU hAH
  exact Set.subset_union_right

/-- Multiplying a concatenated word `H ++ Lo` by `K` splits into the low-limb product
`(0#m ++ Lo) * K` plus the high-limb product `H * K.setWidth m` added into the upper `m` bits. -/
theorem mul_append_split {m s : ℕ} (H : BitVec m) (Lo : BitVec s) (K : BitVec (m + s)) :
    (H ++ Lo) * K =
      (((0#m ++ Lo) * K).extractLsb' s m + H * K.setWidth m) ++
        ((0#m ++ Lo) * K).extractLsb' 0 s := by
  apply BitVec.eq_of_toNat_eq
  have hl := Lo.isLt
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

/-- Because `v0World δ` places the same two bits at offsets 28 and 58 (distance 30), the
right-shift-by-30 XOR cancels the lower copy, leaving only bits 58..59 flipped. -/
theorem xorShr30_v0World_split (x0 : u64) (δ : BitVec 2) :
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
        · simp [h28, show ¬ 30 + i < 58 by omega, h34,
            show i - 28 < 64 by omega, show 30 + i - 28 < 64 by omega,
            show 30 + i - 58 < 64 by omega, hδ (i - 28) (by omega),
            hδ (30 + i - 28) (by omega), hδ (30 + i - 58) (by omega)]
        · simp [h28, h34, show i - 28 < 64 by omega, hδ (i - 28) (by omega)]
  · simp only [h58, decide_false, ↓reduceIte]
    simp [show ¬ 30 + i < 64 by omega, show ¬ i < 28 by omega, hδ (i - 28) (by omega),
      hx (30 + i) (by omega),
      show i - 28 < 64 by omega, show i - 58 < 64 by omega, show i - 58 < 6 by omega,
      show 58 + (i - 58) = i by omega]

/-- Changing only the top 6 bits of a 64-bit word leaves bits `0..30` of `b ^^^ (b >>> 27)`
untouched and only XORs the new top 6 bits into bits `31..36`. -/
theorem xorShr27_append_split (bTop : BitVec 6) (bLow : u64) :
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
    · simp [h31, show i < 58 by omega, show ¬ 27 + i < 58 by omega,
        show i - 31 < 6 by omega,
        show 27 + i - 58 = i - 31 by omega,
        show 31 + (i - 31) = i by omega]
    · by_cases h58 : i < 58
      · simp [h31, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
          show i - 31 - 6 < 21 by omega, show 37 + (i - 31 - 6) = i by omega,
          hT (27 + i - 58) (by omega)]
      · simp [h31, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
          show ¬ i - 31 - 6 < 21 by omega,
          show i - 31 - 6 - 21 = i - 58 by omega, show i - 58 < 6 by omega,
          hT (27 + i - 58) (by omega)]

/-- Two-stage differential decomposition of `mix64 (x0 ^^^ v0World δ)`: the low-limb products
`bLow` and `P2` are independent of `δ`, leaving only a 6-bit and a 33-bit product per member. -/
theorem mix64_v0World_split (x0 : u64) (δ : BitVec 2) :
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
  rw [xorShr30_v0World_split x0 δ, mul_append_split (m := 6) (s := 58) _ _ kMix1,
    xorShr27_append_split, mul_append_split (m := 33) (s := 31) _ _ kMix2]

-- Exact: 7241 shared (64 + 3664 + 64 + 3449)
--   + 3 * 1225 per-member (6 + 36 + 30 + 6 + 918 + 165 + 64) = 10916
theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 10916 := by
  obtain ⟨A0, hA0⟩ : ∃ A0 : (Fin n → Bool) → u64, A0 = fun x => X0 x ^^^ (X0 x >>> 30) :=
    ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1 : (Fin n → Bool) → u64,
      M1 = fun x => (0#6 ++ (A0 x).extractLsb' 0 58 : u64) := ⟨_, rfl⟩
  obtain ⟨BLow, hBLow⟩ : ∃ B : (Fin n → Bool) → u64, B = fun x => M1 x * kMix1 := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ C : (Fin n → Bool) → u64, C = fun x => BLow x ^^^ (BLow x >>> 27) :=
    ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : (Fin n → Bool) → u64,
      M = fun x => (0#33 ++ (CB x).extractLsb' 0 31 : u64) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : (Fin n → Bool) → u64, P = fun x => M2 x * kMix2 := ⟨_, rfl⟩

  have c1 : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits A0) 64 := by
    rw [hA0]
    exact (synth_xorWord X0 (fun x => X0 x >>> 30)).mono
      (Set.union_subset Set.subset_union_left
        (wordBits_ushiftRight_subset 30 Set.subset_union_right Set.subset_union_left))
      subset_rfl le_rfl

  have hM1src : wordBits M1 ⊆ (wordBits X0 ∪ constBits n) ∪ wordBits A0 := by
    rw [hM1]
    exact wordBits_append_subset (wordBits_const_subset _ (by subset_union))
      (wordBits_extractLsb'_subset 0 58 (by subset_union) (by subset_union))
  have m1 := synth_mul_kMix1 M1
  rw [← hBLow] at m1
  have c2 := synth_step c1 m1 (Set.union_subset hM1src (by subset_union))

  have x3 := synth_xorWord BLow (fun x => BLow x >>> 27)
  rw [← hCB] at x3
  have c3 := synth_step c2 x3 (Set.union_subset (by subset_union)
    (wordBits_ushiftRight_subset 27 (by subset_union) (by subset_union)))

  have hM2src : wordBits M2 ⊆ (wordBits X0 ∪ constBits n) ∪
      (wordBits A0 ∪ wordBits BLow ∪ wordBits CB) := by
    rw [hM2]
    exact wordBits_append_subset (wordBits_const_subset _ (by subset_union))
      (wordBits_extractLsb'_subset 0 31 (by subset_union) (by subset_union))
  have m2 := synth_mul_kMix2 M2
  rw [← hP2] at m2
  have c4 := synth_step c3 m2 (Set.union_subset hM2src (by subset_union))

  have c5 := synth_step c4 (synth_lo1 A0 BLow P2 1) (by subset_union)
  have c6 := synth_step c5 (synth_lo1 A0 BLow P2 2) (by subset_union)
  have c7 := synth_step c6 (synth_lo1 A0 BLow P2 3) (by subset_union)

  refine c7.mono subset_rfl ?_ (by norm_num)
  subst hP2 hM2 hCB hBLow hM1 hA0
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · refine Or.inl (Or.inl (Or.inr ⟨i, ?_⟩))
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (mix64_v0World_split (X0 x) 1)).symm
  · refine Or.inl (Or.inr ⟨i, ?_⟩)
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (mix64_v0World_split (X0 x) 2)).symm
  · refine Or.inr ⟨i, ?_⟩
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (mix64_v0World_split (X0 x) 3)).symm

/-- When bits `28..29` of `x0` are pinned to `0`, XORing with `v0World δ` installs `δ` directly
at bits `28..29` and XORs `δ` into bits `58..59`. -/
theorem v0World_fields (x0 : u64) (δ : BitVec 2) (hpin0 : x0.extractLsb' 28 2 = 0) :
    x0 ^^^ v0World δ = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) ++
      (x0.extractLsb' 30 28 ++ (δ ++ x0.extractLsb' 0 28)) := by
  have h28 : x0[28] = false := by
    have := congrArg (fun v : BitVec 2 => v.getLsbD 0) hpin0
    simpa using this
  have h29 : x0[29] = false := by
    have := congrArg (fun v : BitVec 2 => v.getLsbD 1) hpin0
    simpa using this
  have hδ : ∀ j, 2 ≤ j → δ.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge δ j hj
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [v0World, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  by_cases hA : i < 28
  · simp [hA, show i < 58 by omega, show i < 30 by omega]
  · by_cases hB : i < 30
    · have : i = 28 ∨ i = 29 := by omega
      rcases this with rfl | rfl
      · simp [h28]
      · simp [h29]
    · by_cases hC : i < 58
      · simp [hA, hB, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
          show 30 + (i - 30) = i by omega, show i - 30 < 28 by omega]
      · simp [hA, hC, hδ (i - 28) (by omega), show i - 28 < 64 by omega,
          show i - 58 < 64 by omega, show i - 58 < 6 by omega, show 58 + (i - 58) = i by omega]

/--
Because `kGolden` has bits `28..29 = 3` (`0b11`), adding any nonzero `δ ∈ {1, 2, 3}` at bits
`28..29` always carries `1` into bit `30` regardless of whether `L` carried out of bit `27`.
Hence bits `30..57` and the carry `S[58]` into bit `58` are identical across all `δ ≠ 0`,
matching the single shared 59-bit sum `S` evaluated at `δ = 1`.
-/
theorem kGolden_carry (H6 : BitVec 6) (M L : BitVec 28) (δ : BitVec 2) (S : BitVec 59)
    (hδ : δ ≠ 0) (hS : S = (M ++ (1#2 ++ L)).setWidth 59 + (kGolden.setWidth 58).setWidth 59) :
    (H6 ++ (M ++ (δ ++ L))) + kGolden =
      ((H6 + kGolden.extractLsb' 58 6 + (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
        (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
  have happ : ∀ {a b : ℕ} (x : BitVec a) (y : BitVec b),
      (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
    intro a b x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  have hG : kGolden.toNat = 11400714819323198485 := rfl
  have hG58 : (kGolden.setWidth 58).toNat = 148760293 * 2 ^ 30 + 3 * 2 ^ 28 + 256539669 := by
    rw [BitVec.toNat_setWidth]
    rfl
  have hG6 : (kGolden.extractLsb' 58 6).toNat = 39 := rfl
  have h1 : (1#2).toNat = 1 := rfl
  have h1' : (1 : BitVec 2).toNat = 1 := rfl
  have hm := M.isLt
  have hl := L.isLt
  have hh := H6.isLt
  have hd := δ.isLt
  have hd0 : δ.toNat ≠ 0 := fun h => hδ (BitVec.eq_of_toNat_eq h)

  obtain ⟨c0, t, hc0, ht, hlt⟩ : ∃ c0 t, c0 ≤ 1 ∧ t < 2 ^ 28 ∧
      L.toNat + 256539669 = c0 * 2 ^ 28 + t :=
    ⟨(L.toNat + 256539669) / 2 ^ 28, (L.toNat + 256539669) % 2 ^ 28, by omega, by omega,
      by omega⟩
  obtain ⟨s58, u, hs58, hu, hmu⟩ : ∃ s58 u, s58 ≤ 1 ∧ u < 2 ^ 28 ∧
      M.toNat + 148760293 + 1 = s58 * 2 ^ 28 + u :=
    ⟨(M.toNat + 148760293 + 1) / 2 ^ 28, (M.toNat + 148760293 + 1) % 2 ^ 28, by omega,
      by omega, by omega⟩
  have hSn : S.toNat = s58 * 2 ^ 58 + u * 2 ^ 30 + c0 * 2 ^ 28 + t := by
    rw [hS, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hG58, happ, happ,
      h1]
    omega

  have hF0 : S.toNat % 2 ^ 28 = t := by rw [hSn]; omega
  have hF28 : S.toNat / 2 ^ 28 % 2 ^ 2 = c0 := by rw [hSn]; omega
  have hF30 : S.toNat / 2 ^ 30 % 2 ^ 28 = u := by rw [hSn]; omega
  have hF58 : S.toNat / 2 ^ 58 % 2 = s58 := by rw [hSn]; omega
  have h58 : (S.getLsbD 58).toNat = s58 := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, hF58]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs58 with h | h <;> subst h <;> rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hG, happ, happ, happ, happ, happ, happ, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool, h58, hG6, BitVec.toNat_add,
    BitVec.toNat_sub, h1', BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, hF0, hF28, hF30]
  omega

theorem hi_add_kGolden_split (x0 : u64) (δ : BitVec 2) (S : BitVec 59)
    (hpin0 : x0.extractLsb' 28 2 = 0) (hδ : δ ≠ 0)
    (hS : S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
        (kGolden.setWidth 58).setWidth 59) :
    (x0 ^^^ v0World δ) + kGolden =
      (((x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
        (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
  rw [v0World_fields x0 δ hpin0]
  exact kGolden_carry _ _ _ δ S hδ hS

/-- Splits `x ^^^ (x >>> 30)` on the `kGolden`-shifted word into a shared base (depending only on
`S`) plus a 36-bit per-`δ` correction shifted left by 28 on disjoint bit positions. -/
theorem hi_xorshift30_split (S : BitVec 59) (X28 : BitVec 2) (XHi : BitVec 6) :
    (XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) ^^^
        ((XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) >>> 30) =
      (0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) +
        ((XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi)) : BitVec 36).setWidth 64 <<<
          28) := by
  have hH : ∀ j, 6 ≤ j → XHi.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge XHi j hj
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    by_cases hA : i < 28
    · simp [hA, show i < 30 by omega, show i < 34 by omega, show ¬ 30 + i < 30 by omega,
        show 30 + i < 58 by omega, show 30 + i - 30 = i by omega, show i < 58 by omega]
    · by_cases hB : i < 30
      · have : i = 28 ∨ i = 29 := by omega
        rcases this with rfl | rfl <;> simp
      · by_cases hC : i < 34
        · have : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
        · by_cases hD : i < 58
          · simp [hA, hB, hC, hD, show ¬ i - 28 < 6 by omega,
              show i - 28 < 30 by omega, show i - 34 < 24 by omega,
              show 34 + (i - 34) = i by omega, show i - 28 < 64 by omega,
              show i - 30 < 28 by omega, show 30 + (i - 30) = i by omega,
              show ¬ 30 + i < 58 by omega, hH (30 + i - 58) (by omega)]
          · simp [hA, hD, show ¬ i - 28 < 30 by omega, show i - 28 - 30 = i - 58 by omega,
              show i - 28 < 64 by omega, show i - 58 < 6 by omega,
              show ¬ 30 + i < 58 by omega, hH (30 + i - 58) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    by_cases hA : i < 28
    · simp [hA]
    · by_cases hC : i < 34
      · simp [hA, hC, show i < 58 by omega]
      · by_cases hD : i < 58
        · simp [hA, hC, hD, show ¬ i - 28 < 6 by omega, show i - 28 < 30 by omega,
            show i - 28 < 64 by omega]
        · simp [hA, hD]

theorem getLsbD_add_setWidth_shiftLeft {w m s : ℕ} (M : BitVec w) (Y : BitVec m)
    (hsm : s + m = w) (i : ℕ) : (M + (Y.setWidth w <<< s)).getLsbD i =
      if i < s then M.getLsbD i else (M.extractLsb' s m + Y).getLsbD (i - s) := by
  subst hsm
  have hY := Y.isLt
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hle : 2 ^ m ≤ 2 ^ (s + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYs : Y.toNat * 2 ^ s < 2 ^ (s + m) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_lt_mul_of_pos_right hY hpos
  have hL : (M + (Y.setWidth (s + m) <<< s)).toNat =
      (M.toNat + Y.toNat * 2 ^ s) % 2 ^ (s + m) := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hY hle), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hYs]
  by_cases h : i < s
  · simp only [h, ↓reduceIte]
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hL]
    have key : ∀ x : ℕ, x.testBit i = (x % 2 ^ s).testBit i := by
      intro x
      rw [Nat.testBit_mod_two_pow]
      simp [h]
    rw [key, key M.toNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
      Nat.add_mul_mod_self_right]
  · simp only [h, ↓reduceIte]
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hL]
    have key : ∀ x : ℕ, x.testBit i = (x / 2 ^ s).testBit (i - s) := by
      intro x
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [key, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ hpos,
      BitVec.toNat_add, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_add_mod]

theorem setWidth_shiftLeft_mul {w m s : ℕ} (h : BitVec m) (K : BitVec w) (hsm : s + m = w) :
    (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s := by
  subst hsm
  apply BitVec.eq_of_toNat_eq
  have hh := h.isLt
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hle : 2 ^ m ≤ 2 ^ (s + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmod : ∀ x : ℕ, x % 2 ^ m * 2 ^ s < 2 ^ (s + m) := by
    intro x
    rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos m)) hpos
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hh hle), Nat.mod_mul_mod,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m)) hle),
    Nat.mul_mod_mod, Nat.mod_eq_of_lt (hmod _),
    show h.toNat * 2 ^ s * K.toNat = h.toNat * K.toNat * 2 ^ s by ring,
    Nat.pow_add, Nat.mul_comm (2 ^ s) (2 ^ m), Nat.mul_mod_mul_right]

/-- Differential decomposition of `mix64 ((x0 ^^^ v0World δ) + kGolden)`: the first 64-bit
multiply `BM` is shared across `δ ∈ {1, 2, 3}`, and each member only adds a 36-bit product on the
upper limb before running the `kMix2` tail. -/
theorem mix64_v0World_add_kGolden_split (x0 : u64) (δ : BitVec 2) (S : BitVec 59) (BM : u64)
    (X28 : BitVec 2) (XHi : BitVec 6) (hpin0 : x0.extractLsb' 28 2 = 0) (hδ : δ ≠ 0)
    (hS : S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
        (kGolden.setWidth 58).setWidth 59)
    (hBM : BM = (0#6 ++ (S.extractLsb' 34 24 ++
        (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) * kMix1)
    (hX28 : X28 = S.extractLsb' 28 2 + (δ - 1))
    (hXHi : XHi = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
        (BitVec.ofBool (S.getLsbD 58)).setWidth 6) :
    mix64 ((x0 ^^^ v0World δ) + kGolden) =
      (fun b : u64 => (b ^^^ (b >>> 27)) * kMix2 ^^^ ((b ^^^ (b >>> 27)) * kMix2) >>> 31)
        ((BM.extractLsb' 28 36 +
            (XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi))) * kMix1.setWidth 36) ++
          BM.extractLsb' 0 28) := by
  suffices hmul1 :
      (((x0 ^^^ v0World δ) + kGolden) ^^^ (((x0 ^^^ v0World δ) + kGolden) >>> 30)) * kMix1 =
        (BM.extractLsb' 28 36 +
            (XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi))) * kMix1.setWidth 36) ++
          BM.extractLsb' 0 28 by
    dsimp only [mix64]
    rw [hmul1]
  rw [hi_add_kGolden_split x0 δ S hpin0 hδ hS, ← hX28, ← hXHi, hi_xorshift30_split S X28 XHi,
    BitVec.add_mul, ← hBM, setWidth_shiftLeft_mul _ _ (show 28 + 36 = 64 from rfl)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_add_setWidth_shiftLeft BM _ (show 28 + 36 = 64 from rfl) i, BitVec.getLsbD_append]
  by_cases h : i < 28 <;> simp [h]

-- Exact: 3987 shared (295 + 28 + 3664)
--   + 3 * 4990 per-member (10 + 6 + 30 + 6 + 1181 + 180 + 3577) = 18957
theorem synth_hi3 {n : ℕ} (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 ((X0 x ^^^ v0World 1) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 2) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 3) + kGolden))) 18957 := by

  obtain ⟨A1, hA1⟩ : ∃ A1 : (Fin n → Bool) → BitVec 59, A1 = fun x =>
      ((X0 x).extractLsb' 30 28 ++ (1#2 ++ (X0 x).extractLsb' 0 28)).setWidth 59 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → Bool) → BitVec 59,
      S = fun x => A1 x + (kGolden.setWidth 58).setWidth 59 := ⟨_, rfl⟩
  obtain ⟨Plo, hPlo⟩ : ∃ Plo : (Fin n → Bool) → BitVec 28,
      Plo = fun x => (S x).extractLsb' 0 28 ^^^ (S x).extractLsb' 30 28 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → Bool) → u64,
      P = fun x => 0#6 ++ ((S x).extractLsb' 34 24 ++ (0#6 ++ Plo x)) := ⟨_, rfl⟩
  obtain ⟨BM, hBM⟩ : ∃ BM : (Fin n → Bool) → u64, BM = fun x => P x * kMix1 := ⟨_, rfl⟩

  have sS : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits S) 295 := by
    have hA1U : wordBits A1 ⊆ wordBits X0 ∪ constBits n := by
      rw [hA1]
      exact wordBits_setWidth_subset 59 Set.subset_union_right
        (wordBits_append_subset
          (wordBits_extractLsb'_subset 30 28 Set.subset_union_right Set.subset_union_left)
          (wordBits_append_subset (wordBits_const_subset _ Set.subset_union_right)
            (wordBits_extractLsb'_subset 0 28 Set.subset_union_right Set.subset_union_left)))
    rw [hS]
    exact (synth_addWord A1 (fun _ => (kGolden.setWidth 58).setWidth 59)).mono
      (Set.union_subset (Set.union_subset hA1U (wordBits_const_subset _ Set.subset_union_right))
        Set.subset_union_right) subset_rfl (by norm_num)
  have gPlo : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 0 28) ∪
      wordBits (fun x => (S x).extractLsb' 30 28)) (wordBits Plo) 28 := by
    rw [hPlo]
    exact synth_xorWord _ _
  have sPlo := synth_step sS gPlo (Set.union_subset
    (wordBits_extractLsb'_subset 0 28 (by subset_union) (by subset_union))
    (wordBits_extractLsb'_subset 30 28 (by subset_union) (by subset_union)))
  have gBM : Synthesis gf2Interp (wordBits P ∪ constBits n) (wordBits BM) 3664 := by
    rw [hBM]
    exact synth_mul_kMix1 P
  have hPU : wordBits P ⊆ wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo) := by
    rw [hP]
    exact wordBits_append_subset (wordBits_const_subset _ (by subset_union))
      (wordBits_append_subset
        (wordBits_extractLsb'_subset 34 24 (by subset_union) (by subset_union))
        (wordBits_append_subset (wordBits_const_subset _ (by subset_union)) (by subset_union)))
  have sh := synth_step sPlo gBM (Set.union_subset hPU (by subset_union))

  have member : ∀ δ : BitVec 2, δ ≠ 0 →
      Synthesis gf2Interp (wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM))
        (wordBits fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden)) 4990 := by
    intro δ hδ
    obtain ⟨X28, hX28⟩ : ∃ X28 : (Fin n → Bool) → BitVec 2,
        X28 = fun x => (S x).extractLsb' 28 2 + (δ - 1) := ⟨_, rfl⟩
    obtain ⟨xh, hxh⟩ : ∃ xh : (Fin n → Bool) → BitVec 6,
        xh = fun x => (X0 x).extractLsb' 58 6 ^^^ δ.setWidth 6 := ⟨_, rfl⟩
    obtain ⟨XHi, hXHi⟩ : ∃ XHi : (Fin n → Bool) → BitVec 6, XHi = fun x =>
        xh x + kGolden.extractLsb' 58 6 + (BitVec.ofBool ((S x).getLsbD 58)).setWidth 6 :=
      ⟨_, rfl⟩
    obtain ⟨AMid, hAMid⟩ : ∃ AMid : (Fin n → Bool) → BitVec 6,
        AMid = fun x => ((S x).extractLsb' 30 4 ++ X28 x) ^^^ XHi x := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : (Fin n → Bool) → BitVec 36,
        z = fun x => XHi x ++ (0#24 ++ AMid x) := ⟨_, rfl⟩
    obtain ⟨wz, hwz⟩ : ∃ wz : (Fin n → Bool) → BitVec 36,
        wz = fun x => z x * kMix1.setWidth 36 := ⟨_, rfl⟩
    obtain ⟨BTop, hBTop⟩ : ∃ BTop : (Fin n → Bool) → BitVec 36,
        BTop = fun x => (BM x).extractLsb' 28 36 + wz x := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : (Fin n → Bool) → u64,
        B = fun x => BTop x ++ (BM x).extractLsb' 0 28 := ⟨_, rfl⟩

    have hfun : (fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^
        ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31) =
        fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden) := by
      funext x
      have hSx : S x = ((X0 x).extractLsb' 30 28 ++ (1#2 ++ (X0 x).extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 := by
        subst hS hA1
        rfl
      have hBMx : BM x = (0#6 ++ ((S x).extractLsb' 34 24 ++
          (0#6 ++ ((S x).extractLsb' 0 28 ^^^ (S x).extractLsb' 30 28)))) * kMix1 := by
        subst hBM hP hPlo
        rfl
      have hX28x : X28 x = (S x).extractLsb' 28 2 + (δ - 1) := by
        subst hX28
        rfl
      have hXHix : XHi x = ((X0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool ((S x).getLsbD 58)).setWidth 6 := by
        subst hXHi hxh
        rfl
      rw [mix64_v0World_add_kGolden_split (X0 x) δ (S x) (BM x) (X28 x) (XHi x) (hpin x) hδ
        hSx hBMx hX28x hXHix]
      subst hB hBTop hwz hz hAMid
      rfl

    have g1 : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 28 2) ∪
        wordBits (fun _ : Fin n → Bool => δ - 1) ∪ constBits n) (wordBits X28) 10 := by
      rw [hX28]
      exact (synth_addWord _ _).mono subset_rfl subset_rfl (by norm_num)
    have g2 : Synthesis gf2Interp (wordBits (fun x => (X0 x).extractLsb' 58 6) ∪ constBits n)
        (wordBits xh) 6 := by
      rw [hxh]
      exact synth_xorConstWord _ _
    have g3 : Synthesis gf2Interp (wordBits xh ∪
        wordBits (fun _ : Fin n → Bool => kGolden.extractLsb' 58 6) ∪
        {fun x => (S x).getLsbD 58}) (wordBits XHi) 30 := by
      rw [hXHi]
      exact (synth_adc xh (fun _ => kGolden.extractLsb' 58 6) (fun x => (S x).getLsbD 58)).mono
        subset_rfl subset_rfl (by norm_num)
    have g4 : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 30 4 ++ X28 x) ∪
        wordBits XHi) (wordBits AMid) 6 := by
      rw [hAMid]
      exact synth_xorWord (fun x => (S x).extractLsb' 30 4 ++ X28 x) XHi
    have g5 : Synthesis gf2Interp (wordBits z ∪ constBits n) (wordBits wz) 1181 := by
      rw [hwz]
      exact (synth_mulConst z (kMix1.setWidth 36) 0 3 [11, 16, 18, 24, 29, 32]
        [6, 9, 13, 21, 26, 34] (by decide)).mono subset_rfl subset_rfl
        (by norm_num [shiftSumCost])
    have g6 : Synthesis gf2Interp (wordBits (fun x => (BM x).extractLsb' 28 36) ∪ wordBits wz ∪
        constBits n) (wordBits BTop) 180 := by
      rw [hBTop]
      exact (synth_addWord _ _).mono subset_rfl subset_rfl (by norm_num)
    have g7 := synth_mix64Tail B
    rw [hfun] at g7

    have hcS : constBits n ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) := by subset_union
    have hX0S : wordBits X0 ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) := by subset_union
    have hSS : wordBits S ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) := by subset_union
    have hBMS : wordBits BM ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) := by subset_union
    generalize wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) = Src
      at hcS hX0S hSS hBMS ⊢
    have c1 : Synthesis gf2Interp Src (wordBits X28) 10 :=
      g1.mono (Set.union_subset (Set.union_subset
        (wordBits_extractLsb'_subset 28 2 hcS hSS) (wordBits_const_subset _ hcS)) hcS)
        subset_rfl le_rfl
    have c2 := synth_step c1 g2 (Set.union_subset
      (wordBits_extractLsb'_subset 58 6 (hcS.trans Set.subset_union_left)
        (hX0S.trans Set.subset_union_left))
      (hcS.trans Set.subset_union_left))
    have c3 := synth_step c2 g3 (Set.union_subset (Set.union_subset (by subset_union)
      (wordBits_const_subset _ (hcS.trans Set.subset_union_left)))
      (Set.singleton_subset_iff.mpr ((hSS.trans Set.subset_union_left) ⟨⟨58, by norm_num⟩, rfl⟩)))
    have c4 := synth_step c3 g4 (Set.union_subset
      (wordBits_append_subset
        (wordBits_extractLsb'_subset 30 4 (hcS.trans Set.subset_union_left)
          (hSS.trans Set.subset_union_left))
        (by subset_union))
      (by subset_union))
    have hzU : wordBits z ⊆ Src ∪ (wordBits X28 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid) := by
      rw [hz]
      exact wordBits_append_subset (by subset_union)
        (wordBits_append_subset (wordBits_const_subset _ (hcS.trans Set.subset_union_left))
          (by subset_union))
    have c5 := synth_step c4 g5 (Set.union_subset hzU (hcS.trans Set.subset_union_left))
    have c6 := synth_step c5 g6 (Set.union_subset (Set.union_subset
      (wordBits_extractLsb'_subset 28 36 (hcS.trans Set.subset_union_left)
        (hBMS.trans Set.subset_union_left))
      (by subset_union)) (hcS.trans Set.subset_union_left))
    have hBU : wordBits B ⊆ Src ∪ (wordBits X28 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid ∪
        wordBits wz ∪ wordBits BTop) := by
      rw [hB]
      exact wordBits_append_subset (by subset_union)
        (wordBits_extractLsb'_subset 0 28 (hcS.trans Set.subset_union_left)
          (hBMS.trans Set.subset_union_left))
    have c7 := synth_step c6 g7 (Set.union_subset hBU (hcS.trans Set.subset_union_left))
    exact c7.mono subset_rfl Set.subset_union_right (by norm_num)

  have hall := Synthesis.comp sh
    (((member 1 (by decide)).union (member 2 (by decide))).union (member 3 (by decide)))
  exact hall.mono subset_rfl Set.subset_union_right (by norm_num)

/-! ## 4. `xoroshiro128++` and the `multGenHi59` consistency checker -/

/-- Bits `1..59` of `X * a + Z * b` produced from a SplitMix state `(lo, hi)`. Because
`decorationSeed` shifts this sum left by 4 before XORing `worldSeed`, checking `multGenHi59`
against `world[5..63] ^^^ o[5..63]` is equivalent to checking full `decorationSeed` equality. -/
def multGenHi59 (X Z lo hi : u64) : BitVec 59 :=
  let (a, b) := (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)
  ).run' (lo, hi)
  (X * a + Z * b).extractLsb' 1 59

/-- The output `rotl (lo + hi) 17 + lo` of `next64` at state `(lo, hi)`. -/
def xoroOut (s : u64 × u64) : u64 := rotl (s.1 + s.2) 17 + s.1

/-- The state that `next64` moves to from `(lo, hi)`. -/
def xoroNext (s : u64 × u64) : u64 × u64 :=
  (rotl s.1 49 ^^^ (s.2 ^^^ s.1) ^^^ ((s.2 ^^^ s.1) <<< 21), rotl (s.2 ^^^ s.1) 28)

/-- An output is two 64-bit additions. -/
theorem synth_xoroOut {n : ℕ} (LO HI : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ constBits n)
      (wordBits fun x => xoroOut (LO x, HI x)) 640 := by
  have h₂ := synth_addWord (fun x => rotl (LO x + HI x) 17) LO
  refine (Synthesis.trans (synth_addWord LO HI) (h₂.mono ?_ subset_rfl le_rfl)).mono subset_rfl
    subset_rfl (by norm_num)
  exact Set.union_subset (Set.union_subset
    (wordBits_rotl_subset 17 (by norm_num) (by subset_union)) (by subset_union)) (by subset_union)

/-- A state update is three 64-bit XORs; the rotations are free. -/
theorem synth_xoroNext {n : ℕ} (LO HI : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ constBits n)
      (wordBits (fun x => (xoroNext (LO x, HI x)).1) ∪
        wordBits (fun x => (xoroNext (LO x, HI x)).2)) 192 := by
  have c₁ := (synth_xorWord HI LO).mono (s' := wordBits LO ∪ wordBits HI ∪ constBits n)
    (by subset_union) subset_rfl le_rfl
  have c₂ := synth_step c₁ (synth_xorWord (fun x => rotl (LO x) 49) fun x => HI x ^^^ LO x)
    (Set.union_subset (wordBits_rotl_subset 49 (by norm_num) (by subset_union)) (by subset_union))
  have c₃ := synth_step c₂ (synth_xorWord (fun x => rotl (LO x) 49 ^^^ (HI x ^^^ LO x))
    fun x => (HI x ^^^ LO x) <<< 21)
    (Set.union_subset (by subset_union)
      (wordBits_shiftLeft_subset 21 (by subset_union) (by subset_union)))
  exact c₃.mono subset_rfl (Set.union_subset (fun _ hf => Or.inr hf)
    (wordBits_rotl_subset 28 (by norm_num) (by subset_union))) (by norm_num)

/-- The low 60 bits of the odd multiplier `nextLongJ ||| 1`, built from the two outputs `r₁, r₂`
that `nextLongJ` reads: the sign extension of the low half borrows `r₂[63]` from the high half. -/
def longJ60 (r₁ r₂ : u64) : BitVec 60 :=
  (r₁.extractLsb' 32 28 - (BitVec.ofBool (r₂.getLsbD 63)).setWidth 28) ++ r₂.extractLsb' 33 31 ++
    1#1

theorem nextLongJ_or_one_setWidth (s : u64 × u64) :
    ((nextLongJ.run s).1 ||| 1).setWidth 60 = longJ60 (xoroOut s) (xoroOut (xoroNext s)) := by
  have hJ : (nextLongJ.run s).1 = (((xoroOut s >>> 32).truncate 32).signExtend 64 <<< 32) +
      ((xoroOut (xoroNext s) >>> 32).truncate 32).signExtend 64 := rfl
  rw [hJ]
  generalize xoroOut s = r₁
  generalize xoroOut (xoroNext s) = r₂
  generalize hJ' : (((r₁ >>> 32).truncate 32).signExtend 64 <<< 32) +
    ((r₂ >>> 32).truncate 32).signExtend 64 = J
  -- Bits `1, …, 59` of `J` are the two halves, with the sign borrow.
  have hhigh : J.extractLsb' 1 59 =
      (r₁.extractLsb' 32 28 - (BitVec.ofBool (r₂.getLsbD 63)).setWidth 28) ++
        r₂.extractLsb' 33 31 := by
    subst hJ'
    apply BitVec.eq_of_toNat_eq
    have h1 := r₁.isLt
    have h2 := r₂.isLt
    have h63 : (r₂.getLsbD 63).toNat = r₂.toNat / 2 ^ 63 % 2 := by
      rw [← BitVec.testBit_toNat, Nat.toNat_testBit]
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)]
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_ushiftRight, BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.toNat_ofBool,
      h63, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    split_ifs <;> simp_all <;> omega
  rw [longJ60, ← hhigh]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0
    simp
  · simp [h0, show 1 + (i - 1) = i by omega, show i - 1 < 59 by omega,
      show (1#64).getLsbD i = false by
        simp [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow h0)]]

/--
`multGenHi59` only needs the low 60 bits of `X * a + Z * b`, so it is a 60-bit computation on
the four xoroshiro outputs that `a` and `b` are drawn from.
-/
theorem multGenHi59_eq (X Z lo hi : u64) :
    multGenHi59 X Z lo hi =
      (longJ60 (xoroOut (lo, hi)) (xoroOut (xoroNext (lo, hi))) * X.setWidth 60 +
        longJ60 (xoroOut (xoroNext (xoroNext (lo, hi))))
            (xoroOut (xoroNext (xoroNext (xoroNext (lo, hi))))) * Z.setWidth 60).extractLsb'
        1 59 := by
  have hM : multGenHi59 X Z lo hi = (X * ((nextLongJ.run (lo, hi)).1 ||| 1) +
      Z * ((nextLongJ.run (nextLongJ.run (lo, hi)).2).1 ||| 1)).extractLsb' 1 59 := rfl
  have hS : (nextLongJ.run (lo, hi)).2 = xoroNext (xoroNext (lo, hi)) := rfl
  rw [hM, hS, ← nextLongJ_or_one_setWidth, ← nextLongJ_or_one_setWidth]
  generalize (nextLongJ.run (lo, hi)).1 ||| 1 = a
  generalize (nextLongJ.run (xoroNext (xoroNext (lo, hi)))).1 ||| 1 = b
  have hlow : ∀ y : u64, y.extractLsb' 1 59 = (y.setWidth 60).extractLsb' 1 59 := by
    intro y
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show 1 + i < 60 by omega]
  rw [hlow, BitVec.setWidth_add _ _ (by norm_num), BitVec.setWidth_mul _ _ (by norm_num),
    BitVec.setWidth_mul _ _ (by norm_num), BitVec.mul_comm (X.setWidth 60),
    BitVec.mul_comm (Z.setWidth 60)]

-- Exact (60-bit truncation for X*a + Z*b, Booth recoding on |X|, |Z| < 2^21):
--   3 * 832 (xoroStep) + 640 (xoroOut) + 2 * 168 (28-bit sign-extend borrow)
--   + 2 * 2810 (60-bit synth_mulBorder: max tail 5 * 490 = 2450 + 6 * 60 = 360)
--   + 300 (60-bit add) + 177 (59-bit eq) = 9569
theorem synth_matchBitGen {n : ℕ} (X Z : u64) (hX : WorldBorder X) (hZ : WorldBorder Z)
    (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multGenHi59 X Z (LO x) (HI x) == T x} 9569 := by
  -- The xoroshiro states after one, two and three steps, and the four outputs.
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : (Fin n → Bool) → u64, L₁ = fun x => (xoroNext (LO x, HI x)).1 :=
    ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : (Fin n → Bool) → u64, H₁ = fun x => (xoroNext (LO x, HI x)).2 :=
    ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : (Fin n → Bool) → u64, L₂ = fun x => (xoroNext (L₁ x, H₁ x)).1 :=
    ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : (Fin n → Bool) → u64, H₂ = fun x => (xoroNext (L₁ x, H₁ x)).2 :=
    ⟨_, rfl⟩
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : (Fin n → Bool) → u64, L₃ = fun x => (xoroNext (L₂ x, H₂ x)).1 :=
    ⟨_, rfl⟩
  obtain ⟨H₃, hH₃⟩ : ∃ H₃ : (Fin n → Bool) → u64, H₃ = fun x => (xoroNext (L₂ x, H₂ x)).2 :=
    ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : (Fin n → Bool) → u64, R₁ = fun x => xoroOut (LO x, HI x) := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : (Fin n → Bool) → u64, R₂ = fun x => xoroOut (L₁ x, H₁ x) := ⟨_, rfl⟩
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : (Fin n → Bool) → u64, R₃ = fun x => xoroOut (L₂ x, H₂ x) := ⟨_, rfl⟩
  obtain ⟨R₄, hR₄⟩ : ∃ R₄ : (Fin n → Bool) → u64, R₄ = fun x => xoroOut (L₃ x, H₃ x) := ⟨_, rfl⟩
  -- The high 28 bits of the two multipliers, after the sign borrow, then the two products.
  obtain ⟨HA, hHA⟩ : ∃ HA : (Fin n → Bool) → BitVec 28, HA = fun x =>
      (R₁ x).extractLsb' 32 28 - (BitVec.ofBool ((R₂ x).getLsbD 63)).setWidth 28 := ⟨_, rfl⟩
  obtain ⟨HB, hHB⟩ : ∃ HB : (Fin n → Bool) → BitVec 28, HB = fun x =>
      (R₃ x).extractLsb' 32 28 - (BitVec.ofBool ((R₄ x).getLsbD 63)).setWidth 28 := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ PA : (Fin n → Bool) → BitVec 60, PA = fun x =>
      (HA x ++ (R₂ x).extractLsb' 33 31 ++ 1#1) * X.setWidth 60 := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ PB : (Fin n → Bool) → BitVec 60, PB = fun x =>
      (HB x ++ (R₄ x).extractLsb' 33 31 ++ 1#1) * Z.setWidth 60 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → Bool) → BitVec 60, S = fun x => PA x + PB x := ⟨_, rfl⟩
  have hfun : (fun x => multGenHi59 X Z (LO x) (HI x) == T x) =
      fun x => (S x).extractLsb' 1 59 == T x := by
    subst hS hPA hPB hHA hHB hR₁ hR₂ hR₃ hR₄ hL₃ hH₃ hL₂ hH₂ hL₁ hH₁
    funext x
    rw [multGenHi59_eq]
    rfl

  have st₁ : Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ constBits n) (wordBits R₁) 640 := by
    rw [hR₁]; exact synth_xoroOut LO HI
  have st₂ : Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ constBits n)
      (wordBits L₁ ∪ wordBits H₁) 192 := by
    rw [hL₁, hH₁]; exact synth_xoroNext LO HI
  have st₃ : Synthesis gf2Interp (wordBits L₁ ∪ wordBits H₁ ∪ constBits n) (wordBits R₂) 640 := by
    rw [hR₂]; exact synth_xoroOut L₁ H₁
  have st₄ : Synthesis gf2Interp (wordBits L₁ ∪ wordBits H₁ ∪ constBits n)
      (wordBits L₂ ∪ wordBits H₂) 192 := by
    rw [hL₂, hH₂]; exact synth_xoroNext L₁ H₁
  have st₅ : Synthesis gf2Interp (wordBits L₂ ∪ wordBits H₂ ∪ constBits n) (wordBits R₃) 640 := by
    rw [hR₃]; exact synth_xoroOut L₂ H₂
  have st₆ : Synthesis gf2Interp (wordBits L₂ ∪ wordBits H₂ ∪ constBits n)
      (wordBits L₃ ∪ wordBits H₃) 192 := by
    rw [hL₃, hH₃]; exact synth_xoroNext L₂ H₂
  have st₇ : Synthesis gf2Interp (wordBits L₃ ∪ wordBits H₃ ∪ constBits n) (wordBits R₄) 640 := by
    rw [hR₄]; exact synth_xoroOut L₃ H₃
  have st₈ : Synthesis gf2Interp (wordBits (fun x => (R₁ x).extractLsb' 32 28) ∪
      wordBits (fun x => (BitVec.ofBool ((R₂ x).getLsbD 63)).setWidth 28) ∪ constBits n)
      (wordBits HA) 168 := by
    rw [hHA]; exact synth_subWord _ _
  have st₉ : Synthesis gf2Interp (wordBits (fun x => (R₃ x).extractLsb' 32 28) ∪
      wordBits (fun x => (BitVec.ofBool ((R₄ x).getLsbD 63)).setWidth 28) ∪ constBits n)
      (wordBits HB) 168 := by
    rw [hHB]; exact synth_subWord _ _
  have st₁₀ : Synthesis gf2Interp
      (wordBits (fun x => HA x ++ (R₂ x).extractLsb' 33 31 ++ 1#1) ∪ constBits n)
      (wordBits PA) 2810 := by
    rw [hPA]; exact synth_mulBorder _ X hX
  have st₁₁ : Synthesis gf2Interp
      (wordBits (fun x => HB x ++ (R₄ x).extractLsb' 33 31 ++ 1#1) ∪ constBits n)
      (wordBits PB) 2810 := by
    rw [hPB]; exact synth_mulBorder _ Z hZ
  have st₁₂ : Synthesis gf2Interp (wordBits PA ∪ wordBits PB ∪ constBits n) (wordBits S) 300 := by
    rw [hS]; exact synth_addWord PA PB
  have st₁₃ := synth_eqWord (fun x => (S x).extractLsb' 1 59) T

  have h₂63 : (fun x => (R₂ x).getLsbD 63) ∈ wordBits R₂ := ⟨⟨63, by norm_num⟩, rfl⟩
  have h₄63 : (fun x => (R₄ x).getLsbD 63) ∈ wordBits R₄ := ⟨⟨63, by norm_num⟩, rfl⟩
  have c₁ := st₁.mono (s' := wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
    (by subset_union) subset_rfl le_rfl
  have c₂ := synth_step c₁ st₂ (by subset_union)
  have c₃ := synth_step c₂ st₃ (by subset_union)
  have c₄ := synth_step c₃ st₄ (by subset_union)
  have c₅ := synth_step c₄ st₅ (by subset_union)
  have c₆ := synth_step c₅ st₆ (by subset_union)
  have c₇ := synth_step c₆ st₇ (by subset_union)
  -- Every remaining source is a rewiring of words built so far.
  have c₈ := synth_step c₇ st₈ (Set.union_subset (Set.union_subset
    (wordBits_extractLsb'_subset 32 28 (by subset_union) (by subset_union))
    (wordBits_ofBool_setWidth_subset _ 28 (by simp only [Set.mem_union, h₂63, true_or, or_true])
      (by subset_union)))
    (by subset_union))
  have c₉ := synth_step c₈ st₉ (Set.union_subset (Set.union_subset
    (wordBits_extractLsb'_subset 32 28 (by subset_union) (by subset_union))
    (wordBits_ofBool_setWidth_subset _ 28 (by simp only [Set.mem_union, h₄63, true_or, or_true])
      (by subset_union)))
    (by subset_union))
  have c₁₀ := synth_step c₉ st₁₀ (Set.union_subset
    (wordBits_append_subset (wordBits_append_subset (by subset_union)
      (wordBits_extractLsb'_subset 33 31 (by subset_union) (by subset_union)))
      (wordBits_const_subset _ (by subset_union)))
    (by subset_union))
  have c₁₁ := synth_step c₁₀ st₁₁ (Set.union_subset
    (wordBits_append_subset (wordBits_append_subset (by subset_union)
      (wordBits_extractLsb'_subset 33 31 (by subset_union) (by subset_union)))
      (wordBits_const_subset _ (by subset_union)))
    (by subset_union))
  have c₁₂ := synth_step c₁₁ st₁₂ (by subset_union)
  have c₁₃ := synth_step c₁₂ st₁₃ (Set.union_subset (Set.union_subset
    (wordBits_extractLsb'_subset 1 59 (by subset_union) (by subset_union))
    (by subset_union)) (by subset_union))
  rw [hfun]
  exact c₁₃.mono subset_rfl Set.subset_union_right (by norm_num)

/-! ## 5. `NoTriple` 2-of-4 covering, `LUTCircuit` bridge, and main theorem

The 59 unknown high bits of `worldSeed` are partitioned into `2 ^ 57` cosets of size 4 via
`v0Target`. Under `NoTriple`, at most two members of any coset match the observed
`decorationSeed`; testing `δ ∈ {1, 2, 3}` and selecting with a single guess bit `t` (defaulting
to `δ = 0`) covers every coset in `2 * 2 ^ 57 = 2 ^ 58` guesses.
-/

/-- The coset offset in 59-bit target coordinates (world bits `5..63`). -/
def v0Target (δ : BitVec 2) : BitVec 59 :=
  (δ.setWidth 59 <<< 23) ||| (δ.setWidth 59 <<< 53)

/-- The canonical representative of coset `c`: splices `0b11` into target bits `23..24` (world
bits `28..29`), which cancels `kSilver[28..29] = 0b11` so `x0[28..29] = 0`. -/
def cosetRep (c : BitVec 57) : BitVec 59 :=
  (c.setWidth 23).setWidth 59 ||| (3#59 <<< 23) ||| ((c >>> 23).setWidth 59 <<< 25)

def candidate (c : BitVec 57) (δ : BitVec 2) : BitVec 59 :=
  cosetRep c ^^^ v0Target δ

/-- Bit `i` of the coset representative: the coset bits, with `1, 1` spliced in at 23 and 24. -/
theorem cosetRep_getLsbD (c : BitVec 57) {i : ℕ} (hi : i < 59) :
    (cosetRep c).getLsbD i =
      if i < 23 then c.getLsbD i else if i < 25 then true else c.getLsbD (i - 2) := by
  simp only [cosetRep, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h23 : i < 23
  · simp [h23, show ¬ 25 ≤ i by omega]
  · by_cases h25 : i < 25
    · obtain rfl | rfl : i = 23 ∨ i = 24 := by omega
      · simp
      · simp
        decide
    · have h3 : Nat.testBit 3 (i - 23) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h23, h25, h3, show 23 + (i - 25) = i - 2 by omega, show i - 25 < 59 by omega]

def pick3 (m1 m2 m3 t : Bool) : BitVec 2 :=
  let ms := [(1#2, m1), (2#2, m2), (3#2, m3)].filterMap fun (δ, m) => if m then some δ else none
  if t then ms[1]?.getD 0 else ms[0]?.getD 0

-- Exact: (11 + 1) + (13 + 1) + (11 + 1) + (13 + 1) = 52
theorem synth_pickOut {n : ℕ} (C : (Fin n → Bool) → BitVec 57)
    (m1 m2 m3 t : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ({m1, m2, m3, t} ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))) 52 := by
  set S : Set ((Fin n → Bool) → Bool) := {m1, m2, m3, t} ∪ wordBits C ∪ constBits n with hS

  have hm1 : m1 ∈ S := by simp [hS]
  have hm2 : m2 ∈ S := by simp [hS]
  have hm3 : m3 ∈ S := by simp [hS]
  have ht : t ∈ S := by simp [hS]
  have htrue : (fun _ : Fin n → Bool => true) ∈ S := by simp [hS, constBits]
  have hC : wordBits C ⊆ S := fun _ hf => Or.inl (Or.inr hf)
  have hc51 : (fun x => (C x).getLsbD 51) ∈ S := hC ⟨⟨51, by norm_num⟩, rfl⟩
  have hc52 : (fun x => (C x).getLsbD 52) ∈ S := hC ⟨⟨52, by norm_num⟩, rfl⟩

  have hv0 : ∀ (δ : BitVec 2) (i : ℕ), i < 59 → (v0Target δ).getLsbD i =
      if i = 23 then δ.getLsbD 0 else if i = 24 then δ.getLsbD 1
      else if i = 53 then δ.getLsbD 0 else if i = 54 then δ.getLsbD 1 else false := by
    intro δ i hi
    simp only [v0Target, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h23 : i < 23
    · simp [h23, show i < 53 by omega, show i ≠ 23 by omega, show i ≠ 24 by omega,
        show i ≠ 53 by omega, show i ≠ 54 by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl <;> simp
      · by_cases h53 : i < 53
        · simp [h23, h53, show i ≠ 23 by omega, show i ≠ 24 by omega,
            show i ≠ 53 by omega, show i ≠ 54 by omega,
            BitVec.getLsbD_of_ge δ (i - 23) (by omega)]
        · by_cases h55 : i < 55
          · have : i = 53 ∨ i = 54 := by omega
            rcases this with rfl | rfl <;> simp
          · simp [h23, h53, show i ≠ 23 by omega, show i ≠ 24 by omega,
              show i ≠ 53 by omega, show i ≠ 54 by omega,
              BitVec.getLsbD_of_ge δ (i - 23) (by omega),
              BitVec.getLsbD_of_ge δ (i - 53) (by omega)]
  have hcb : ∀ (c : BitVec 57) (δ : BitVec 2) (i : ℕ), i < 59 → (candidate c δ).getLsbD i =
      if i < 23 then c.getLsbD i
      else if i = 23 then (true ^^ δ.getLsbD 0)
      else if i = 24 then (true ^^ δ.getLsbD 1)
      else if i = 53 then (c.getLsbD 51 ^^ δ.getLsbD 0)
      else if i = 54 then (c.getLsbD 52 ^^ δ.getLsbD 1)
      else c.getLsbD (i - 2) := by
    intro c δ i hi
    rw [candidate, BitVec.getLsbD_xor, cosetRep_getLsbD c hi, hv0 δ i hi]
    by_cases h23 : i < 23
    · simp [h23, show i ≠ 23 by omega, show i ≠ 24 by omega, show i ≠ 53 by omega,
        show i ≠ 54 by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl <;> simp
      · by_cases h5355 : i = 53 ∨ i = 54
        · rcases h5355 with rfl | rfl <;> simp
        · simp [h23, h25, show i ≠ 23 by omega, show i ≠ 24 by omega,
            show i ≠ 53 by omega, show i ≠ 54 by omega]

  have L1 := Synthesis.of_mem (I := gf2Interp) hm1
  have L2 := Synthesis.of_mem (I := gf2Interp) hm2
  have L3 := Synthesis.of_mem (I := gf2Interp) hm3
  have Lt := Synthesis.of_mem (I := gf2Interp) ht
  have LT := Synthesis.of_mem (I := gf2Interp) htrue
  have L51 := Synthesis.of_mem (I := gf2Interp) hc51
  have L52 := Synthesis.of_mem (I := gf2Interp) hc52

  have hp0 : ∀ a b c d : Bool, (pick3 a b c d).getLsbD 0 =
      ((d && (c && (a ^^ b))) ^^ ((d ^^ true) && (a ^^ ((a ^^ true) && ((b ^^ true) && c))))) := by
    decide
  have hp1 : ∀ a b c d : Bool, (pick3 a b c d).getLsbD 1 =
      ((d && ((a && b) ^^ (c && (a ^^ b)))) ^^
        ((d ^^ true) && ((a ^^ true) && ((b ^^ c) ^^ (b && c))))) := by
    decide

  have hd0 : Synthesis gf2Interp S
      {fun x => (pick3 (m1 x) (m2 x) (m3 x) (t x)).getLsbD 0} 11 := by
    have D0t := synth_xor (synth_and Lt (synth_and L3 (synth_xor L1 L2)))
      (synth_and (synth_xor Lt LT)
        (synth_xor L1 (synth_and (synth_xor L1 LT) (synth_and (synth_xor L2 LT) L3))))
    refine D0t.mono subset_rfl ?_ (by norm_num)
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => hp0 (m1 x) (m2 x) (m3 x) (t x))
  have hd1 : Synthesis gf2Interp S
      {fun x => (pick3 (m1 x) (m2 x) (m3 x) (t x)).getLsbD 1} 13 := by
    have D1t := synth_xor
      (synth_and Lt (synth_xor (synth_and L1 L2) (synth_and L3 (synth_xor L1 L2))))
      (synth_and (synth_xor Lt LT)
        (synth_and (synth_xor L1 LT) (synth_xor (synth_xor L2 L3) (synth_and L2 L3))))
    refine D1t.mono subset_rfl ?_ (by norm_num)
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => hp1 (m1 x) (m2 x) (m3 x) (t x))

  have H := (Synthesis.of_subset (I := gf2Interp) hC).union
    ((((synth_xor LT hd0).union (synth_xor LT hd1)).union
      (synth_xor L51 hd0)).union (synth_xor L52 hd1))

  refine H.mono subset_rfl ?_ (by norm_num)
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  simp only [Set.mem_union, Set.mem_singleton_iff]
  by_cases h23 : i < 23
  · refine Or.inl ⟨⟨i, by omega⟩, funext fun x => ?_⟩
    rw [hcb _ _ i hi]
    simp [h23]
  · by_cases h25 : i < 25
    · have : i = 23 ∨ i = 24 := by omega
      rcases this with rfl | rfl
      · refine Or.inr (Or.inl (Or.inl (Or.inl (funext fun x => ?_))))
        rw [hcb _ _ 23 hi]
        simp
      · refine Or.inr (Or.inl (Or.inl (Or.inr (funext fun x => ?_))))
        rw [hcb _ _ 24 hi]
        simp
    · by_cases h53 : i = 53
      · subst h53
        refine Or.inr (Or.inl (Or.inr (funext fun x => ?_)))
        rw [hcb _ _ 53 hi]
        simp
      · by_cases h54 : i = 54
        · subst h54
          refine Or.inr (Or.inr (funext fun x => ?_))
          rw [hcb _ _ 54 hi]
          simp
        · refine Or.inl ⟨⟨i - 2, by omega⟩, funext fun x => ?_⟩
          rw [hcb _ _ i hi]
          simp [h23, h53, h54, show i ≠ 23 by omega, show i ≠ 24 by omega]

def worldOfGen (X Z o : u64) (x : BitVec 59) : u64 :=
  let mask4 : u64 := if (X + Z).getLsbD 0 then 16#64 else 0#64
  (x.setWidth 64 <<< 5) ||| ((o ^^^ mask4).setWidth 5).setWidth 64

theorem mul16_add_mul16 (X Z a b : u64) : 16 * X * a + 16 * Z * b = (X * a + Z * b) <<< 4 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm _ (BitVec.twoPow 64 4), BitVec.mul_add,
    ← BitVec.mul_assoc, ← BitVec.mul_assoc]
  rfl

/-- Odd multipliers do not change the parity of a sum: `X * a + Z * b ≡ X + Z (mod 2)`. -/
theorem getLsbD_zero_mul_add_mul (X Z a b : u64) (ha : a.getLsbD 0 = true)
    (hb : b.getLsbD 0 = true) : (X * a + Z * b).getLsbD 0 = (X + Z).getLsbD 0 := by
  have h1 : ∀ v : u64, v.getLsbD 0 = (v.setWidth 1).getLsbD 0 := fun v => by simp
  have hone : ∀ v : u64, v.getLsbD 0 = true → v.setWidth 1 = 1#1 := by
    intro v hv
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using hv
  rw [h1, h1 (X + Z), BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_mul _ _ (by omega),
    BitVec.setWidth_mul _ _ (by omega), hone a ha, hone b hb, BitVec.setWidth_add _ _ (by omega)]
  simp

/-- The low five bits of `worldOfGen`: `o` with bit 4 flipped exactly when `X + Z` is odd. -/
theorem worldOfGen_getLsbD_low (X Z o : u64) (x : BitVec 59) {i : ℕ} (hi : i < 5) :
    (worldOfGen X Z o x).getLsbD i = (o.getLsbD i ^^ (decide (i = 4) && (X + Z).getLsbD 0)) := by
  have h16 : ∀ i, i < 5 → (16#64).getLsbD i = decide (i = 4) := by decide
  simp only [worldOfGen, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_xor, hi, show i < 64 by omega, decide_true, Bool.true_and, Bool.not_true,
    Bool.and_false, Bool.false_and, Bool.false_or]
  cases (X + Z).getLsbD 0 <;> simp [h16 i hi]

/-- World bit `j + 5` is target bit `j`. -/
theorem worldOfGen_getLsbD_high (X Z o : u64) (x : BitVec 59) {j : ℕ} (hj : j < 59) :
    (worldOfGen X Z o x).getLsbD (5 + j) = x.getLsbD j := by
  simp [worldOfGen, show 5 + j < 64 by omega]

theorem worldOfGen_decorationSeed (X Z w : u64) :
    worldOfGen X Z (decorationSeed w X Z) (w.extractLsb' 5 59) = w := by
  have hlow := decorationSeed_xor_mask_setWidth w X Z (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hmask : (16 * X + 16 * Z : u64) = (X + Z) <<< 4 := by
    simpa using mul16_add_mul16 X Z 1 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h5 : i < 5
  · rw [worldOfGen_getLsbD_low X Z _ _ h5]
    have hb := congrArg (fun v => v.getLsbD i) hlow
    simp only [hmask, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      show i < 0 + 5 by omega, show i < 64 by omega, decide_true, Bool.true_and] at hb
    rw [← hb]
    by_cases h4 : i < 4
    · simp [h4, show i ≠ 4 by omega]
    · obtain rfl : i = 4 := by omega
      simp
  · rw [show i = 5 + (i - 5) by omega, worldOfGen_getLsbD_high X Z _ _ (by omega)]
    simp [show i - 5 < 59 by omega]

theorem worldOfGen_candidate (X Z o : u64) (c : BitVec 57) (δ : BitVec 2) :
    worldOfGen X Z o (candidate c δ) = worldOfGen X Z o (cosetRep c) ^^^ v0World δ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h5 : i < 5
  · rw [BitVec.getLsbD_xor, worldOfGen_getLsbD_low X Z _ _ h5, worldOfGen_getLsbD_low X Z _ _ h5]
    simp [v0World, show i < 28 by omega, show i < 58 by omega]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 5 + j := ⟨i - 5, by omega⟩
    rw [BitVec.getLsbD_xor, worldOfGen_getLsbD_high X Z _ _ (by omega),
      worldOfGen_getLsbD_high X Z _ _ (by omega)]
    simp only [candidate, v0World, v0Target, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, show j < 59 by omega, hi, decide_true,
      Bool.true_and]
    by_cases h23 : j < 23
    · simp [h23, show j < 53 by omega, show 5 + j < 58 by omega, show 5 + j < 28 by omega]
    · by_cases h53 : j < 53
      · simp [h23, h53, show ¬ 5 + j < 28 by omega, show 5 + j < 58 by omega,
          show j - 23 = 5 + j - 28 by omega, show 5 + j - 28 < 64 by omega,
          show 5 + j - 28 < 59 by omega]
      · simp [h23, h53, show ¬ 5 + j < 28 by omega, show ¬ 5 + j < 58 by omega,
          show j - 23 = 5 + j - 28 by omega, show j - 53 = 5 + j - 58 by omega,
          show 5 + j - 28 < 64 by omega, show 5 + j - 58 < 64 by omega,
          show 5 + j - 28 < 59 by omega, show 5 + j - 58 < 59 by omega]

theorem cosetRep_x0_pinned (X Z o : u64) (c : BitVec 57) :
    (worldOfGen X Z o (cosetRep c) ^^^ kSilver).extractLsb' 28 2 = 0 := by
  have hk28 : kSilver.getLsbD 28 = true := by decide
  have hk29 : kSilver.getLsbD 29 = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [worldOfGen, cosetRep, hk28]
  · simp [worldOfGen, cosetRep, hk29]

/-- The two odd multipliers `a` and `b` that `decorationSeed` draws from a SplitMix state. -/
def xoroMultipliers (s : u64 × u64) : u64 × u64 :=
  (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)
  ).run' s

/--
Comparing `16 * M ^^^ worldOfGen X Z o x` with `o` only tests the high 59 bits. The low four bits
of `16 * M` vanish, and bit 4 is `M[0]`, which is exactly the flip `worldOfGen` applied to `o[4]`.
-/
theorem shl4_xor_worldOfGen_beq (X Z o M : u64) (x : BitVec 59)
    (hM : M.getLsbD 0 = (X + Z).getLsbD 0) :
    ((M <<< 4) ^^^ worldOfGen X Z o x == o) = (M.extractLsb' 1 59 == x ^^^ o.extractLsb' 5 59) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb := congrArg (fun v : u64 => v.getLsbD (5 + j)) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, worldOfGen_getLsbD_high X Z o x hj,
      show 5 + j < 64 by omega, show ¬ 5 + j < 4 by omega, show 5 + j - 4 = 1 + j by omega,
      decide_true, decide_false, Bool.not_false, Bool.true_and] at hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hj, decide_true, Bool.true_and]
    rw [← hb]
    cases M.getLsbD (1 + j) <;> cases x.getLsbD j <;> rfl
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    by_cases h5 : i < 5
    · rw [worldOfGen_getLsbD_low X Z o x h5]
      by_cases h4 : i < 4
      · simp [h4, show i ≠ 4 by omega]
      · obtain rfl : i = 4 := by omega
        rw [show 4 - 4 = 0 from rfl, hM]
        cases o.getLsbD 4 <;> cases (X + Z).getLsbD 0 <;> simp
    · obtain ⟨j, rfl⟩ : ∃ j, i = 5 + j := ⟨i - 5, by omega⟩
      rw [worldOfGen_getLsbD_high X Z o x (by omega)]
      have hb := congrArg (fun v : BitVec 59 => v.getLsbD j) h
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, show j < 59 by omega,
        decide_true, Bool.true_and] at hb
      simp only [hi, show ¬ 5 + j < 4 by omega, show 5 + j - 4 = 1 + j by omega, decide_true,
        decide_false, Bool.not_false, Bool.true_and, hb]
      cases x.getLsbD j <;> cases o.getLsbD (5 + j) <;> rfl

theorem xoroMultipliers_odd (s : u64 × u64) :
    (xoroMultipliers s).1.getLsbD 0 = true ∧ (xoroMultipliers s).2.getLsbD 0 = true := by
  have h : xoroMultipliers s =
      ((nextLongJ.run s).1 ||| 1, (nextLongJ.run (nextLongJ.run s).2).1 ||| 1) := rfl
  simp [h]

/-- A world built by `worldOfGen` reproduces `o` exactly when its SplitMix state passes the
high-59 check of `multGenHi59`. -/
theorem decorationSeed_worldOfGen_beq (X Z o : u64) (x : BitVec 59) :
    (decorationSeed (worldOfGen X Z o x) X Z == o) =
      (multGenHi59 X Z (xSetSeed (worldOfGen X Z o x)).1 (xSetSeed (worldOfGen X Z o x)).2 ==
        (x ^^^ o.extractLsb' 5 59)) := by
  set s := xSetSeed (worldOfGen X Z o x)
  obtain ⟨ha, hb⟩ := xoroMultipliers_odd s
  have hD : decorationSeed (worldOfGen X Z o x) X Z =
      ((X * (xoroMultipliers s).1 + Z * (xoroMultipliers s).2) <<< 4) ^^^ worldOfGen X Z o x := by
    rw [← mul16_add_mul16]
    rfl
  have hM : multGenHi59 X Z s.1 s.2 =
      (X * (xoroMultipliers s).1 + Z * (xoroMultipliers s).2).extractLsb' 1 59 := rfl
  rw [hD, hM, shl4_xor_worldOfGen_beq _ _ _ _ _ (getLsbD_zero_mul_add_mul X Z _ _ ha hb)]

theorem consistent_candidate_eq (X Z o : u64) (c : BitVec 57) (δ : BitVec 2) :
    (decorationSeed (worldOfGen X Z o (candidate c δ)) X Z == o) =
      (multGenHi59 X Z (mix64 (worldOfGen X Z o (cosetRep c) ^^^ kSilver ^^^ v0World δ))
          (mix64 ((worldOfGen X Z o (cosetRep c) ^^^ kSilver ^^^ v0World δ) + kGolden)) ==
        (candidate c δ ^^^ o.extractLsb' 5 59)) := by
  have hx : worldOfGen X Z o (candidate c δ) ^^^ kSilver =
      worldOfGen X Z o (cosetRep c) ^^^ kSilver ^^^ v0World δ := by
    rw [worldOfGen_candidate, BitVec.xor_assoc, BitVec.xor_comm (v0World δ), ← BitVec.xor_assoc]
  rw [decorationSeed_worldOfGen_beq]
  simp only [xSetSeed, hx]


@[expose] public def NoTriple (X Z : u64) : Prop :=
  ∀ w : u64,
    (([0, 0x0400000010000000, 0x0800000020000000, 0x0c00000030000000] : List u64).filter
      fun m => decorationSeed (w ^^^ m) X Z == decorationSeed w X Z).length ≤ 2

def twoOfFourGen (X Z o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  let m (δ : BitVec 2) : Bool := decorationSeed (worldOfGen X Z o (candidate c δ)) X Z == o
  candidate c (pick3 (m 1) (m 2) (m 3) t)

/-- Every target is a member of some coset: fold out bits 23, 24 as the coordinate. -/
theorem candidate_surj (T : BitVec 59) : ∃ (c : BitVec 57) (δ : BitVec 2), candidate c δ = T := by
  refine ⟨(((T ^^^ v0Target (T.extractLsb' 23 2 ^^^ 3#2)).setWidth 23).setWidth 57 |||
      (((T ^^^ v0Target (T.extractLsb' 23 2 ^^^ 3#2)) >>> 25).setWidth 57 <<< 23)),
    T.extractLsb' 23 2 ^^^ 3#2, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [candidate, BitVec.getLsbD_xor, cosetRep_getLsbD _ hi]
  by_cases h23 : i < 23
  · simp only [h23, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, show i < 57 by omega, decide_true,
      Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    generalize T.getLsbD i = a
    generalize (v0Target (T.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
    cases a <;> cases b <;> rfl
  · by_cases h25 : i < 25
    · obtain rfl | rfl : i = 23 ∨ i = 24 := by omega
      · simp [v0Target]
      · simp [v0Target]
    · simp only [h23, h25, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor,
        show i - 2 < 57 by omega, show ¬ i - 2 < 23 by omega, show i - 2 - 23 < 57 by omega,
        show 25 + (i - 2 - 23) = i by omega, decide_true, decide_false, Bool.true_and,
        Bool.not_false, Bool.false_and, Bool.false_or]
      generalize T.getLsbD i = a
      generalize (v0Target (T.extractLsb' 23 2 ^^^ 3#2)).getLsbD i = b
      cases a <;> cases b <;> rfl

/-- `v0World` is linear: the two `δ` bits land on disjoint positions `28..29` and `58..59`. -/
theorem v0World_xor (a b : BitVec 2) : v0World (a ^^^ b) = v0World a ^^^ v0World b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [v0World, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h28 : i < 28
  · simp [h28, show i < 58 by omega]
  · by_cases h58 : i < 58
    · simp [h28, h58, show i - 28 < 64 by omega]
    · simp [h28, h58, show i - 58 < 64 by omega, BitVec.getLsbD_of_ge a (i - 28) (by omega),
        BitVec.getLsbD_of_ge b (i - 28) (by omega)]

theorem bitVec2_cases (δ : BitVec 2) : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 := by
  revert δ
  decide

/--
The two selector values reach every consistent member of a coset with at most two. Here `a k`
marks whether the member at offset `k` from the true target `δs` is consistent, so `a 0` holds.
-/
theorem pick3_covers_xor (δs : BitVec 2) (a : BitVec 2 → Bool) (ha0 : a 0 = true)
    (hlen : (([0, 1, 2, 3] : List (BitVec 2)).filter a).length ≤ 2) :
    ∃ t, pick3 (a (δs ^^^ 1)) (a (δs ^^^ 2)) (a (δs ^^^ 3)) t = δs := by
  rcases bitVec2_cases δs with rfl | rfl | rfl | rfl <;>
  cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
  simp_all [List.filter, pick3]

theorem twoOfFourGen_covers (X Z : u64) (htri : NoTriple X Z) :
    ∀ w : u64, ∃ (c : BitVec 57) (t : Bool),
      twoOfFourGen X Z (decorationSeed w X Z) c t = w.extractLsb' 5 59 := by
  intro w
  obtain ⟨c, δs, hc⟩ := candidate_surj (w.extractLsb' 5 59)
  -- The world behind member `δ` of the coset is `w` moved by `v0World (δs ^^^ δ)`.
  have hworld : ∀ δ, worldOfGen X Z (decorationSeed w X Z) (candidate c δ) =
      w ^^^ v0World (δs ^^^ δ) := by
    intro δ
    have hw := worldOfGen_decorationSeed X Z w
    rw [← hc, worldOfGen_candidate] at hw
    rw [worldOfGen_candidate]
    generalize worldOfGen X Z (decorationSeed w X Z) (cosetRep c) = W0 at hw ⊢
    rw [← hw, v0World_xor, BitVec.xor_assoc, ← BitVec.xor_assoc (v0World δs),
      BitVec.xor_self, BitVec.zero_xor]
  set a : BitVec 2 → Bool := fun k => decorationSeed (w ^^^ v0World k) X Z == decorationSeed w X Z
    with ha
  have ha0 : a 0 = true := by
    have h0 : v0World 0#2 = 0#64 := by decide
    simp [ha, h0]
  have hlen : (([0, 1, 2, 3] : List (BitVec 2)).filter a).length ≤ 2 := by
    have h := htri w
    have hmasks : ([0, 0x0400000010000000, 0x0800000020000000, 0x0c00000030000000] : List u64) =
        ([0, 1, 2, 3] : List (BitVec 2)).map v0World := by decide
    rwa [hmasks, List.filter_map, List.length_map] at h
  obtain ⟨t, ht⟩ := pick3_covers_xor δs a ha0 hlen
  refine ⟨c, t, ?_⟩
  simp only [twoOfFourGen, hworld]
  rw [ht, hc]

abbrev nIn : ℕ := 64 + digitWidth [2 ^ 57, 2]

def obsOf (x : Fin nIn → Bool) : u64 :=
  BitVec.ofFnLE fun i : Fin 64 => x (Fin.castAdd (digitWidth [2 ^ 57, 2]) i)

def cosetOf (x : Fin nIn → Bool) : BitVec 57 :=
  BitVec.ofFnLE fun i : Fin 57 =>
    x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
      (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm i)))

def selOf (x : Fin nIn → Bool) : Bool :=
  x (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 57))
    (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (Nat.clog_pow 2 1 Nat.one_lt_two).symm⟩ :
      Fin (digitWidth [2]))))

theorem obsOf_inputWires (o : u64) (g : Fin [2 ^ 57, 2].prod) :
    obsOf (inputWires [2 ^ 57, 2] o g) = o := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [obsOf, BitVec.getLsbD_ofFnLE, hi, dite_true]
  exact inputWires_castAdd [2 ^ 57, 2] o g ⟨i, hi⟩

/-- Guesses are `g = 2c + t` with `rs = [2^57, 2]`: the coset index, then the selector bit. -/
def guessCoset (g : Fin [2 ^ 57, 2].prod) : BitVec 57 :=
  BitVec.ofNat 57 (g.val / 2)

def guessSel (g : Fin [2 ^ 57, 2].prod) : Bool :=
  g.val % 2 == 1

/-- The first 57 guess wires carry the coset index, bit by bit. -/
theorem inputWires_guessCoset (o : u64) (g : Fin [2 ^ 57, 2].prod)
    (i : Fin (Nat.clog 2 (2 ^ 57))) :
    inputWires [2 ^ 57, 2] o g (Fin.natAdd 64 (Fin.castAdd (digitWidth [2]) i)) =
      (guessCoset g).getLsbD i := by
  have hi : (i : ℕ) < 57 := by
    have := i.isLt
    have h57 : Nat.clog 2 (2 ^ 57) = 57 := Nat.clog_pow 2 57 (by norm_num)
    omega
  refine (inputWires_natAdd [2 ^ 57, 2] o g _).trans ?_
  refine (digitBits_cons_castAdd _ _ g i).trans ?_
  simp only [guessCoset, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rfl

/-- The last guess wire carries the selector bit. -/
theorem inputWires_guessSel (o : u64) (g : Fin [2 ^ 57, 2].prod)
    (j : Fin (digitWidth [2])) :
    inputWires [2 ^ 57, 2] o g (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 57)) j)) =
      guessSel g := by
  have hj : (j : ℕ) = 0 := by
    have := j.isLt
    have h1 : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 (by norm_num)
    simp only [digitWidth] at this
    omega
  refine (inputWires_natAdd [2 ^ 57, 2] o g _).trans ?_
  refine (digitBits_cons_natAdd _ _ g j).trans ?_
  rw [digitBits_singleton, hj]
  show (g.val % 2).testBit 0 = (g.val % 2 == 1)
  rcases Nat.mod_two_eq_zero_or_one g.val with h | h <;> simp [h]

theorem exists_guess (o : u64) (c : BitVec 57) (t : Bool) :
    ∃ g : Fin [2 ^ 57, 2].prod,
      cosetOf (inputWires [2 ^ 57, 2] o g) = c ∧
      selOf (inputWires [2 ^ 57, 2] o g) = t := by
  have hc := c.isLt
  let g : Fin [2 ^ 57, 2].prod := ⟨2 * c.toNat + t.toNat, by cases t <;> simp [List.prod] <;> omega⟩
  have hgc : guessCoset g = c := by
    have ht := Bool.toNat_le t
    apply BitVec.eq_of_toNat_eq
    simp only [g, guessCoset, BitVec.toNat_ofNat]
    omega
  have hgs : guessSel g = t := by
    cases t <;> simp [g, guessSel]
  refine ⟨g, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [cosetOf, BitVec.getLsbD_ofFnLE, hi, dite_true, inputWires_guessCoset, hgc,
      Fin.val_cast]
  · rw [selOf, inputWires_guessSel, hgs]

/-- Each GF(2) gate is an affine-LUT gate of cost 1. -/
def gf2ToLUTProgram {n : ℕ} : {g : ℕ} → Program gf2Sig n g → Program affineLUTSig n g
  | _, .empty => .empty
  | _, .gate p ⟨op, wires⟩ => .gate (gf2ToLUTProgram p) ⟨AffineLUTOp.gate op, wires⟩

theorem gf2Circuit_to_lutCircuit {n m : ℕ} (d : Gf2Circuit n m) :
    ∃ c : LUTCircuit n m, c.eval affineLUTInterp = d.eval gf2Interp ∧
      c.program.cost affineLUTCost ≤ d.size := by
  have heval : ∀ {g : ℕ} (p : Program gf2Sig n g) (x : Fin n → Bool),
      (gf2ToLUTProgram p).eval affineLUTInterp x = p.eval gf2Interp x := by
    intro g p x
    induction p with
    | empty => rfl
    | gate p line ih =>
      obtain ⟨op, wires⟩ := line
      simp only [gf2ToLUTProgram]
      rw [Program.eval.eq_2, Program.eval.eq_2, ih]
      rfl
  have hcost : ∀ {g : ℕ} (p : Program gf2Sig n g),
      (gf2ToLUTProgram p).cost affineLUTCost = g := by
    intro g p
    induction p with
    | empty => rfl
    | gate p line ih =>
      obtain ⟨op, wires⟩ := line
      simp only [gf2ToLUTProgram]
      rw [Program.cost_gate, ih]
      rfl
  refine ⟨⟨gf2ToLUTProgram d.program, d.outputs⟩, ?_, (hcost d.program).le⟩
  funext x
  simp only [Circuit.eval, Program.trace, heval]

theorem decoration_seed_of_twoOfFourGen (X Z : u64) {budget : ℕ}
    (circ : LUTCircuit nIn 59)
    (hcost : circ.program.cost affineLUTCost ≤ budget)
    (hspec : ∀ (o : u64) (g : Fin [2 ^ 57, 2].prod),
      BitVec.ofFnLE (circ.eval affineLUTInterp (inputWires [2 ^ 57, 2] o g)) =
        twoOfFourGen X Z o (cosetOf (inputWires [2 ^ 57, 2] o g))
          (selOf (inputWires [2 ^ 57, 2] o g)))
    (htri : NoTriple X Z) :
    DecorationSeedTheorem X Z (budget + 2) (2 ^ 58) := by
  -- Output bits `0..4` are observation wires, with bit 4 flipped when `X + Z` is odd (the mask
  -- `16 * X + 16 * Z` has bit 4 equal to `(X + Z)[0]`). Output bits `5..63` come from `circ`.
  let b4 : Bool := (X + Z).getLsbD 0
  let low5 : LUTCircuit nIn 5 :=
    Circuit.wiring _ fun i : Fin 5 => Fin.castAdd (digitWidth [2 ^ 57, 2]) ⟨i.val, by omega⟩
  let c64 : LUTCircuit nIn 64 := (xorConstInto b4 (4 : Fin 64)).comp (low5.append circ)
  have hcost64 : c64.program.cost affineLUTCost ≤ budget + 2 := by
    simp only [c64, low5]
    rw [Circuit.cost_comp, Circuit.cost_append, Circuit.cost_wiring, cost_xorConstInto]
    omega
  let spec : AffineLUTSpec u64 [2 ^ 57, 2] 64 := ⟨c64⟩
  have heval : ∀ (o : u64) (g : Fin [2 ^ 57, 2].prod) (j : ℕ) (hj : j < 64),
      (spec.eval o g).getLsbD j =
        if j < 5 then (o.getLsbD j ^^ (decide (j = 4) && b4))
        else (twoOfFourGen X Z o (cosetOf (inputWires [2 ^ 57, 2] o g))
          (selOf (inputWires [2 ^ 57, 2] o g))).getLsbD (j - 5) := by
    intro o g j hj
    simp only [spec, AffineLUTSpec.eval, BitVec.getLsbD_ofFnLE, hj, ↓reduceDIte, c64,
      Circuit.eval_comp, eval_xorConstInto, Circuit.eval_append]
    by_cases h5 : j < 5
    · simp only [h5, ↓reduceIte]
      by_cases h4 : j = 4
      · subst h4
        change Function.update _ (4 : Fin 64) _ (4 : Fin 64) = _
        rw [Function.update_self]
        change (b4 ^^ Fin.append _ _ ⟨4, by omega⟩) = _
        rw [append_val_lt _ _ 4 (by omega) (by omega)]
        simp only [low5, Circuit.eval_wiring, Function.comp_apply, inputWires_castAdd]
        simp [Bool.xor_comm]
        rfl
      · have hne : (⟨j, hj⟩ : Fin 64) ≠ (4 : Fin 64) := fun h => h4 (congrArg Fin.val h)
        rw [Function.update_of_ne hne, append_val_lt _ _ j hj h5]
        simp only [low5, Circuit.eval_wiring, Function.comp_apply, inputWires_castAdd]
        simp [h4]
        rfl
    · have hne : (⟨j, hj⟩ : Fin 64) ≠ (4 : Fin 64) := fun h =>
        h5 (by have : j = 4 := congrArg Fin.val h; omega)
      rw [Function.update_of_ne hne, append_val_ge _ _ j hj (by omega)]
      simp only [h5, ↓reduceIte]
      have h := congrArg (fun v => v.getLsbD (j - 5)) (hspec o g)
      simpa [BitVec.getLsbD_ofFnLE, show j - 5 < 59 by omega] using h
  have hex : ∀ w : u64, ∃ g, spec.eval (decorationObs X Z w) g = w := by
    intro w
    obtain ⟨c, t, hct⟩ := twoOfFourGen_covers X Z htri w
    obtain ⟨g, hgc, hgs⟩ := exists_guess (decorationSeed w X Z) c t
    refine ⟨g, BitVec.eq_of_getLsbD_eq fun j hj => ?_⟩
    have hwj := congrArg (fun v => v.getLsbD j) (worldOfGen_decorationSeed X Z w)
    rw [decorationObs, heval _ _ j hj, hgc, hgs, hct]
    split_ifs with h5
    · rw [← hwj, worldOfGen_getLsbD_low _ _ _ _ h5]
    · obtain ⟨k, rfl⟩ : ∃ k, j = 5 + k := ⟨j - 5, by omega⟩
      rw [← hwj, worldOfGen_getLsbD_high _ _ _ _ (by omega), show 5 + k - 5 = k by omega]
  refine ⟨[2 ^ 57, 2].prod, by simp [List.prod],
    ⟨⟨spec.eval, fun w => Classical.choose (hex w), fun w => Classical.choose_spec (hex w)⟩,
      [2 ^ 57, 2], rfl, spec, hcost64, fun o g => rfl⟩⟩

/-- The SplitMix input `world ^^^ kSilver` of the coset representative. -/
def x0Gen (X Z o : u64) (c : BitVec 57) : u64 :=
  worldOfGen X Z o (cosetRep c) ^^^ kSilver

/--
`worldOfGen X Z o x ^^^ kSilver` is a wiring of the observation's low bits and the target bits,
XORed with a constant: the low-bit mask of `worldOfGen` folds into `kSilver`.
-/
theorem worldOfGen_xor_kSilver (X Z o : u64) (x : BitVec 59) :
    worldOfGen X Z o x ^^^ kSilver =
      ((x.setWidth 64 <<< 5) ||| (o.setWidth 5).setWidth 64) ^^^
        (kSilver ^^^ if (X + Z).getLsbD 0 then 16#64 else 0#64) := by
  have h16 : ∀ i, (16#64).getLsbD i = decide (i = 4) := by
    intro i
    by_cases hi : i < 64
    · simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h5 : i < 5
      · revert i; decide
      · have : Nat.testBit 16 i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 16 < 2 ^ 5)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [this, show i ≠ 4 by omega]
    · simp [BitVec.getLsbD_of_ge (16#64) i (by omega), show i ≠ 4 by omega]
  have hmask : ∀ i, (if (X + Z).getLsbD 0 then 16#64 else 0#64).getLsbD i =
      (decide (i = 4) && (X + Z).getLsbD 0) := by
    intro i
    cases (X + Z).getLsbD 0 <;> simp [h16]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, hmask]
  by_cases h5 : i < 5
  · rw [worldOfGen_getLsbD_low X Z o x h5]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h5, hi,
      decide_true, Bool.not_true, Bool.and_false, Bool.true_and]
    cases o.getLsbD i <;> cases kSilver.getLsbD i <;> cases decide (i = 4) <;>
      cases (X + Z).getLsbD 0 <;> rfl
  · obtain ⟨j, rfl⟩ : ∃ j, i = 5 + j := ⟨i - 5, by omega⟩
    rw [worldOfGen_getLsbD_high X Z o x (by omega)]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi,
      show ¬ 5 + j < 5 by omega, show 5 + j ≠ 4 by omega, show 5 + j - 5 = j by omega,
      show j < 64 by omega, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Bool.false_and, Bool.or_false, Bool.xor_false]

-- Exact: 2 (constBits) + 64 (x0Of) + 10916 (lo3) + 18957 (hi3)
--   + 59 (base target) + 3 * 59 (delta targets) + 3 * 9569 (matchBitGen) + 52 (pickOut) = 58934
theorem synth_twoOfFourGen (X Z : u64) (hX : WorldBorder X) (hZ : WorldBorder Z) :
    Synthesis gf2Interp (inputs nIn)
      (wordBits fun x => twoOfFourGen X Z (obsOf x) (cosetOf x) (selOf x)) 58934 := by
  have hin : ∀ k : Fin nIn, (fun x : Fin nIn → Bool => x k) ∈ inputs nIn ∪ constBits nIn :=
    fun k => Or.inl ⟨k, rfl⟩
  have htrue : (fun _ : Fin nIn → Bool => true) ∈ inputs nIn ∪ constBits nIn :=
    Or.inr (Or.inr rfl)
  have hobs : wordBits obsOf ⊆ inputs nIn ∪ constBits nIn := by
    rintro _ ⟨i, rfl⟩
    beta_reduce
    have hf : (fun x => (obsOf x).getLsbD i) = fun x => x (Fin.castAdd _ i) := by
      funext x
      simp [obsOf, i.isLt]
    rw [hf]
    exact hin _
  have hcos : wordBits cosetOf ⊆ inputs nIn ∪ constBits nIn := by
    rintro _ ⟨j, rfl⟩
    beta_reduce
    have hf : (fun x => (cosetOf x).getLsbD j) = fun x => x (Fin.natAdd 64
        (Fin.castAdd (digitWidth [2]) (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm j))) := by
      funext x
      simp [cosetOf, j.isLt]
    rw [hf]
    exact hin _
  have hR : wordBits (fun x => cosetRep (cosetOf x)) ⊆ inputs nIn ∪ constBits nIn := by
    rintro _ ⟨i, rfl⟩
    beta_reduce
    have hfun : (fun x => (cosetRep (cosetOf x)).getLsbD i) = fun x =>
        if (i : ℕ) < 23 then (cosetOf x).getLsbD i
        else if (i : ℕ) < 25 then true else (cosetOf x).getLsbD (i - 2) := by
      funext x
      exact cosetRep_getLsbD _ i.isLt
    rw [hfun]
    by_cases h23 : (i : ℕ) < 23
    · simp only [h23, ite_true]
      exact hcos ⟨⟨i, by omega⟩, rfl⟩
    · by_cases h25 : (i : ℕ) < 25
      · simp only [h23, h25, ite_true, ite_false]
        exact htrue
      · simp only [h23, h25, ite_false]
        exact hcos ⟨⟨i - 2, by omega⟩, rfl⟩
  have hraw : wordBits (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
      ((obsOf x).setWidth 5).setWidth 64) ⊆ inputs nIn ∪ constBits nIn := by
    rintro _ ⟨i, rfl⟩
    beta_reduce
    by_cases h5 : (i : ℕ) < 5
    · have hfun : (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
          ((obsOf x).setWidth 5).setWidth 64).getLsbD i) = fun x => (obsOf x).getLsbD i := by
        funext x
        simp [h5]
      rw [hfun]
      exact hobs ⟨i, rfl⟩
    · have hfun : (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
          ((obsOf x).setWidth 5).setWidth 64).getLsbD i) =
            fun x => (cosetRep (cosetOf x)).getLsbD (⟨i - 5, by omega⟩ : Fin 59) := by
        funext x
        simp [BitVec.getLsbD_setWidth, h5, show (i : ℕ) - 5 < 59 by omega]
      rw [hfun]
      exact hR ⟨_, rfl⟩

  -- The two constant wires.
  have c0 := synth_constBits (inputs nIn)

  -- The SplitMix input of the coset representative: wires XOR a constant.
  have hX0 : Synthesis gf2Interp
      (wordBits (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
        ((obsOf x).setWidth 5).setWidth 64) ∪ constBits nIn)
      (wordBits fun x => x0Gen X Z (obsOf x) (cosetOf x)) 64 := by
    refine (synth_xorConstWord (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
        ((obsOf x).setWidth 5).setWidth 64)
        (kSilver ^^^ if (X + Z).getLsbD 0 then 16#64 else 0#64)).mono subset_rfl ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp only [x0Gen, worldOfGen_xor_kSilver]
  have c1 := synth_step c0 hX0 (Set.union_subset hraw Set.subset_union_right)

  -- The six SplitMix outputs of the three tested members.
  have c2 := synth_step c1 (synth_lo3 fun x => x0Gen X Z (obsOf x) (cosetOf x)) (by subset_union)
  have c3 := synth_step c2 (synth_hi3 (fun x => x0Gen X Z (obsOf x) (cosetOf x))
      (fun x => cosetRep_x0_pinned X Z (obsOf x) (cosetOf x))) (by subset_union)

  -- The comparison targets `candidate c δ ^^^ o[5..63]`.
  have hBase : inputs nIn ∪ constBits nIn ⊆ inputs nIn ∪
      (constBits nIn ∪ wordBits (fun x => x0Gen X Z (obsOf x) (cosetOf x)) ∪
        (wordBits (fun x => mix64 (x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World 1)) ∪
          wordBits (fun x => mix64 (x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World 2)) ∪
          wordBits (fun x => mix64 (x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World 3))) ∪
        (wordBits (fun x => mix64 ((x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World 1) + kGolden)) ∪
          wordBits (fun x => mix64 ((x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World 2) + kGolden)) ∪
          wordBits (fun x => mix64 ((x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World 3) + kGolden)))) :=
    by subset_union
  have c4 := synth_step c3 (synth_xorWord (fun x => cosetRep (cosetOf x))
      (fun x => (obsOf x).extractLsb' 5 59))
    (Set.union_subset (hR.trans hBase)
      (wordBits_extractLsb'_subset 5 59 (by subset_union) (hobs.trans hBase)))

  have hT : ∀ δ : BitVec 2, Synthesis gf2Interp
      (wordBits (fun x => cosetRep (cosetOf x) ^^^ (obsOf x).extractLsb' 5 59) ∪ constBits nIn)
      (wordBits fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) 59 := by
    intro δ
    refine (synth_xorConstWord
      (fun x => cosetRep (cosetOf x) ^^^ (obsOf x).extractLsb' 5 59) (v0Target δ)).mono
        subset_rfl ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp only [candidate, BitVec.getLsbD_xor, Bool.xor_assoc, Bool.xor_comm,
      Bool.xor_left_comm]

  have c5 := synth_step c4 (hT 1) (by subset_union)
  have c6 := synth_step c5 (hT 2) (by subset_union)
  have c7 := synth_step c6 (hT 3) (by subset_union)

  -- The three consistency bits.
  have hM : ∀ δ : BitVec 2, Synthesis gf2Interp
      (wordBits (fun x => mix64 (x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World δ)) ∪
        wordBits (fun x => mix64 ((x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden)) ∪
        wordBits (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) ∪
        constBits nIn)
      {fun x => decorationSeed (worldOfGen X Z (obsOf x) (candidate (cosetOf x) δ)) X Z ==
        obsOf x} 9569 := by
    intro δ
    have hfun : (fun x => decorationSeed (worldOfGen X Z (obsOf x) (candidate (cosetOf x) δ)) X Z ==
        obsOf x) = fun x => multGenHi59 X Z (mix64 (x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World δ))
          (mix64 ((x0Gen X Z (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden)) ==
          (candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) := by
      funext x
      exact consistent_candidate_eq X Z (obsOf x) (cosetOf x) δ
    rw [hfun]
    exact synth_matchBitGen X Z hX hZ _ _ _
  have c8 := synth_step c7 (hM 1) (by subset_union)
  have c9 := synth_step c8 (hM 2) (by subset_union)
  have c10 := synth_step c9 (hM 3) (by subset_union)

  -- Select the output member.
  have c11 := synth_step c10 (synth_pickOut cosetOf
      (fun x => decorationSeed (worldOfGen X Z (obsOf x) (candidate (cosetOf x) 1)) X Z == obsOf x)
      (fun x => decorationSeed (worldOfGen X Z (obsOf x) (candidate (cosetOf x) 2)) X Z == obsOf x)
      (fun x => decorationSeed (worldOfGen X Z (obsOf x) (candidate (cosetOf x) 3)) X Z == obsOf x)
      selOf) (Set.union_subset (Set.union_subset (by
        rintro f (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl (Or.inl (Or.inr rfl)))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨_, rfl⟩)
      (hcos.trans (by subset_union))) (by subset_union))

  exact c11.mono subset_rfl Set.subset_union_right (by norm_num)

/--
When both chunk coordinates are even, the 2-adic argument reads world bits `0..5` off the
observation (bit 5 after undoing the constant mask bit), so the 58 remaining bits are the guess
and the decoder is one constant XOR.
-/
theorem decoration_seed_even_even (X Z : u64) (hx : X.getLsbD 0 = false)
    (hz : Z.getLsbD 0 = false) : DecorationSeedTheorem X Z 2 (2 ^ 58) := by
  have hwidth : digitWidth [2 ^ 58] = 58 := by
    simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
  have hdiv2 : ∀ {v : u64}, v.getLsbD 0 = false → 2 ∣ v.toNat := by
    intro v hv
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
      decide_eq_false_iff_not] at hv
    omega
  have hraw : ∀ o : u64, RawBits.toBits o = o := fun _ => rfl
  have hmask : (16 * X + 16 * Z : u64) = (X + Z) <<< 4 := by
    simpa using mul16_add_mul16 X Z 1 1
  have hmask4 : ∀ j < 5, (16 * X + 16 * Z : u64).getLsbD j = false := by
    intro j hj
    rw [hmask, BitVec.getLsbD_shiftLeft]
    by_cases h4 : j < 4
    · simp [h4]
    · obtain rfl : j = 4 := by omega
      rw [show (4 : ℕ) - 4 = 0 from rfl, BitVec.getLsbD_add (by omega), BitVec.carry_zero, hx, hz]
      rfl
  let wire : Fin 64 → Fin (64 + digitWidth [2 ^ 58]) := fun j =>
    if j.val < 6 then Fin.castAdd _ j else Fin.natAdd 64 ⟨j.val - 6, by rw [hwidth]; omega⟩
  let c64 : LUTCircuit (64 + digitWidth [2 ^ 58]) 64 :=
    (xorConstInto ((16 * X + 16 * Z : u64).getLsbD 5) (5 : Fin 64)).comp (Circuit.wiring _ wire)
  let spec : AffineLUTSpec u64 [2 ^ 58] 64 := ⟨c64⟩
  have hcost : spec.gateCost ≤ 2 := by
    simp only [spec, AffineLUTSpec.gateCost, c64]
    rw [Circuit.cost_comp, Circuit.cost_wiring, cost_xorConstInto]
  have hex : ∀ w : u64, ∃ g, spec.eval (decorationObs X Z w) g = w := by
    intro w
    have hlt : w.toNat / 64 < [2 ^ 58].prod := by
      have := w.isLt
      simp only [List.prod_singleton]
      omega
    refine ⟨⟨w.toNat / 64, hlt⟩, ?_⟩
    have hlow := decorationSeed_xor_mask_setWidth w X Z (k := 1) (by simpa using hdiv2 hx)
      (by simpa using hdiv2 hz)
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [spec, AffineLUTSpec.eval, decorationObs, BitVec.getLsbD_ofFnLE, hj, ↓reduceDIte,
      c64, Circuit.eval_comp, eval_xorConstInto, Circuit.eval_wiring]
    by_cases h6 : j < 6
    · have hb := congrArg (fun v => v.getLsbD j) hlow
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, show j < 1 + 5 by omega,
        decide_true, Bool.true_and] at hb
      rw [← hb]
      by_cases h5 : j = 5
      · subst h5
        rw [show (⟨5, hj⟩ : Fin 64) = 5 from rfl, Function.update_self, Function.comp_apply]
        simp only [wire, show (5 : Fin 64).val < 6 by decide, ↓reduceIte, inputWires_castAdd,
          hraw]
        exact Bool.xor_comm _ _
      · have hne : (⟨j, hj⟩ : Fin 64) ≠ (5 : Fin 64) := fun h =>
          h5 (by have : j = 5 := congrArg Fin.val h; omega)
        rw [Function.update_of_ne hne, Function.comp_apply]
        simp only [wire, h6, ↓reduceIte, inputWires_castAdd, hraw]
        rw [hmask4 j (by omega), Bool.xor_false]
    · have hne : (⟨j, hj⟩ : Fin 64) ≠ (5 : Fin 64) := fun h =>
        h6 (by have : j = 5 := congrArg Fin.val h; omega)
      rw [Function.update_of_ne hne, Function.comp_apply]
      simp only [wire, h6, ↓reduceIte, inputWires_natAdd, digitBits_singleton]
      rw [show w.toNat / 64 = w.toNat / 2 ^ 6 from rfl, Nat.testBit_div_two_pow,
        show j - 6 + 6 = j by omega, BitVec.testBit_toNat]
  refine ⟨[2 ^ 58].prod, by simp,
    ⟨⟨spec.eval, fun w => Classical.choose (hex w), fun w => Classical.choose_spec (hex w)⟩,
      [2 ^ 58], rfl, spec, hcost, fun o g => rfl⟩⟩

-- Exact: 58934 + 2 = 58936
public theorem decorationSeedTheorem_oddChunk (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (htri : NotEvenChunkCoords chunkX chunkZ → NoTriple chunkX chunkZ) :
    DecorationSeedTheorem chunkX chunkZ 58936 (2 ^ 58) := by
  cases hodd : (chunkX.getLsbD 0 || chunkZ.getLsbD 0)
  · -- Both coordinates even: the 2-adic decoder already needs only `2 ^ 58` guesses.
    simp only [Bool.or_eq_false_iff] at hodd
    obtain ⟨N, hN, R, rs, hrs, spec, hcost, hspec⟩ :=
      decoration_seed_even_even chunkX chunkZ hodd.1 hodd.2
    exact ⟨N, hN, R, rs, hrs, spec, hcost.trans (by norm_num), hspec⟩
  · -- Some coordinate odd: the 2-of-4 circuit, plus two gates for the low five bits.
    obtain ⟨d, hd, hsize⟩ := Synthesis.exists_circuit_outputs
      (f := fun (j : Fin 59) (x : Fin nIn → Bool) =>
        (twoOfFourGen chunkX chunkZ (obsOf x) (cosetOf x) (selOf x)).getLsbD j)
      (synth_twoOfFourGen chunkX chunkZ hX hZ)
    obtain ⟨c, hc, hcost⟩ := gf2Circuit_to_lutCircuit d
    refine decoration_seed_of_twoOfFourGen chunkX chunkZ c (hcost.trans hsize) (fun o g => ?_)
      (htri hodd)
    rw [hc, hd]
    simp only [obsOf_inputWires]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
