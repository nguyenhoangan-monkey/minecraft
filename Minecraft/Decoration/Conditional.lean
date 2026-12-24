module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.SeedSpace

open Cslib.Circuits

def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i

theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := by
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ wordBits B)
      {fun x => (A x ^^^ B x).getLsbD i} 1 := by
    intro i
    have hA : (fun x => (A x).getLsbD i) ∈ wordBits A ∪ wordBits B := Or.inl ⟨i, rfl⟩
    have hB : (fun x => (B x).getLsbD i) ∈ wordBits A ∪ wordBits B := Or.inr ⟨i, rfl⟩
    simpa [gf2Interp, BitVec.getLsbD_xor] using
      Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hA) (Synthesis.of_mem hB) Gf2Op.xor

  exact (Synthesis.family (fun i : Fin w => fun x => (A x ^^^ B x).getLsbD i)
    (fun _ => 1) hbit).mono subset_rfl subset_rfl (by simp)

theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w) := by
  have hxor : ∀ {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool},
      f ∈ s → g ∈ s → Synthesis gf2Interp s {fun x => f x ^^ g x} 1 := by
    intro s f g hf hg
    refine (Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg)
      Gf2Op.xor).mono subset_rfl ?_ le_rfl
    rintro _ rfl
    funext x
    simp [gf2Interp]
  have hand : ∀ {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool},
      f ∈ s → g ∈ s → Synthesis gf2Interp s {fun x => f x && g x} 1 := by
    intro s f g hf hg
    refine (Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg)
      Gf2Op.and).mono subset_rfl ?_ le_rfl
    rintro _ rfl
    funext x
    simp [gf2Interp]

  have hFA : ∀ a b c : (Fin n → Bool) → Bool, Synthesis gf2Interp {a, b, c}
      {fun x => a x ^^ (b x ^^ c x), fun x => Bool.atLeastTwo (a x) (b x) (c x)} 5 := by
    intro a b c
    have h1 := hxor (s := {a, b, c}) (f := b) (g := c) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    have h2 := hxor (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := a)
      (g := fun x => b x ^^ c x) (Or.inl (Or.inl rfl)) (Or.inr rfl)
    have h3 := hand (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := b) (g := c)
      (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr rfl)))
    have h4 := hand (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := a)
      (g := fun x => b x ^^ c x) (Or.inl (Or.inl rfl)) (Or.inr rfl)
    have h5 := hxor (s := ({a, b, c} ∪ {fun x => b x ^^ c x}) ∪
        ({fun x => a x ^^ (b x ^^ c x)} ∪ {fun x => b x && c x} ∪ {fun x => a x && (b x ^^ c x)}))
      (f := fun x => b x && c x) (g := fun x => a x && (b x ^^ c x))
      (Or.inr (Or.inl (Or.inr rfl))) (Or.inr (Or.inr rfl))
    refine (h1.comp (((h2.union h3).union h4).comp h5)).mono subset_rfl ?_ (by norm_num)
    rintro f (rfl | rfl)
    · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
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

def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := by
  have ha : ∀ i : Fin w, (fun x => (A x).getLsbD i) ∈ wordBits A ∪ constBits n :=
    fun i => Or.inl ⟨i, rfl⟩

  have hk : ∀ i : Fin w, (fun _ : Fin n → Bool => K.getLsbD i) ∈ wordBits A ∪ constBits n := by
    intro i
    right
    cases K.getLsbD i
    · exact Or.inl rfl
    · exact Or.inr rfl

  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ constBits n)
      {fun x => (A x ^^^ K).getLsbD i} 1 := by
    intro i
    have h := Synthesis.binary (I := gf2Interp) (Synthesis.of_mem (ha i))
      (Synthesis.of_mem (hk i)) Gf2Op.xor
    refine h.mono subset_rfl ?_ le_rfl
    rintro f rfl
    funext x
    simp [gf2Interp]

  have h := Synthesis.family (fun (i : Fin w) x => (A x ^^^ K).getLsbD i) (fun _ => 1) hbit
  exact h.mono subset_rfl subset_rfl (by simp)

theorem synth_eqWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) {fun x => A x == B x} (3 * w) := by
  have ht : (fun _ : Fin n → Bool => true) ∈ wordBits A ∪ wordBits B ∪ constBits n :=
    Or.inr (Or.inr rfl)

  have he : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
      {fun x => !((A x).getLsbD i ^^ (B x).getLsbD i)} 2 := by
    intro i
    have hA : (fun x => (A x).getLsbD i) ∈ wordBits A ∪ wordBits B ∪ constBits n :=
      Or.inl (Or.inl ⟨i, rfl⟩)
    have hB : (fun x => (B x).getLsbD i) ∈ wordBits A ∪ wordBits B ∪ constBits n :=
      Or.inl (Or.inr ⟨i, rfl⟩)
    have hxor := Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hA) (Synthesis.of_mem hB)
      Gf2Op.xor
    have hxnor := Synthesis.binary (I := gf2Interp) hxor (Synthesis.of_mem ht) Gf2Op.xor
    refine hxnor.mono subset_rfl ?_ le_rfl
    rintro f rfl
    rw [Set.mem_singleton_iff]
    funext x
    simp [gf2Interp]

  have hand : ∀ f g : (Fin n → Bool) → Bool,
      Synthesis gf2Interp {f, g} {fun x => (fun a b : Bool => a && b) (f x) (g x)} 1 := by
    intro f g
    have h := Synthesis.binary (I := gf2Interp) (Synthesis.of_mem (Set.mem_insert f {g}))
      (Synthesis.of_mem (Set.mem_insert_of_mem f rfl)) Gf2Op.and
    refine h.mono subset_rfl ?_ le_rfl
    rintro k rfl
    rw [Set.mem_singleton_iff]
    funext x
    simp [gf2Interp]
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
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x - B x) (6 * w) := by
  have hsub : ∀ a b : BitVec w,
      a - b = a + (b ^^^ BitVec.allOnes w) + (BitVec.ofBool true).setWidth w := by
    intro a b
    rw [BitVec.xor_allOnes, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp

  have h1 : Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
      (wordBits fun x => B x ^^^ BitVec.allOnes w) w := by
    refine (synth_xorConstWord B (BitVec.allOnes w)).mono ?_ subset_rfl le_rfl
    intro f hf
    rcases hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]

  have h2 : Synthesis gf2Interp
      (wordBits A ∪ wordBits B ∪ constBits n ∪ wordBits fun x => B x ^^^ BitVec.allOnes w)
      (wordBits fun x => A x - B x) (5 * w) := by
    have hfun : (fun x => A x - B x) = fun x =>
        A x + (B x ^^^ BitVec.allOnes w) + (BitVec.ofBool ((fun _ => true) x)).setWidth w := by
      funext x
      exact hsub (A x) (B x)
    rw [hfun]
    refine (synth_adc A (fun x => B x ^^^ BitVec.allOnes w) (fun _ => true)).mono ?_
      subset_rfl le_rfl
    have htrue : (fun _ : Fin n → Bool => true) ∈ constBits n := Or.inr rfl
    intro f hf
    rcases hf with (h | h) | h
    · simp only [Set.mem_union, h, true_or]
    · simp only [Set.mem_union, h, or_true]
    · rw [Set.mem_singleton_iff] at h
      subst h
      simp only [Set.mem_union, htrue, or_true, true_or]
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
    · have hadc := synth_adc (fun x => (A x).extractLsb' p (w - p))
        (fun x => (X x).setWidth (w - p)) (fun _ => false)
      have hadc' : Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
          (wordBits fun x => (A x).extractLsb' p (w - p) + (X x).setWidth (w - p))
          (5 * (w - p)) := by
        refine hadc.mono ?_ ?_ le_rfl
        · rintro f ((⟨j, rfl⟩ | ⟨j, rfl⟩) | hf)
          · refine Or.inl (Or.inl ⟨⟨p + j, by omega⟩, ?_⟩)
            funext x
            simp [j.isLt]
          · refine Or.inl (Or.inr ⟨⟨j, by omega⟩, ?_⟩)
            funext x
            simp [j.isLt]
          · rw [Set.mem_singleton_iff] at hf
            subst hf
            exact Or.inr (Or.inl rfl)
        · rintro _ ⟨j, rfl⟩
          exact ⟨j, by funext x; simp⟩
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
        (by rintro f ((h | h) | h) <;> simp only [Set.mem_union, h, true_or, or_true])
        subset_rfl le_rfl
      exact ((haddShift A p).trans h2).mono subset_rfl subset_rfl (by simp [shiftSumCost])

  have hseed : ∀ q : ℕ, wordBits (fun x => X x <<< q) ∪ wordBits X ∪ constBits n ⊆
      wordBits X ∪ constBits n := by
    intro q
    refine Set.union_subset (Set.union_subset ?_ Set.subset_union_left) Set.subset_union_right
    rintro _ ⟨i, rfl⟩
    by_cases hiq : (i : ℕ) < q
    · exact Or.inr (Or.inl (by funext x; simp [hiq]))
    · exact Or.inl ⟨⟨i - q, by omega⟩, by
      funext x
      simp [hiq, show (i : ℕ) - q < w by omega]⟩
  have hchainS : ∀ (q : ℕ) (qs : List ℕ), Synthesis gf2Interp (wordBits X ∪ constBits n)
      (wordBits fun x => shiftSum (X x) q qs) (shiftSumCost w qs) := fun q qs =>
    (hchain qs fun x => X x <<< q).mono (hseed q) subset_rfl le_rfl

  have hS := synth_subWord (fun x => shiftSum (X x) p₀ ps) (fun x => shiftSum (X x) q₀ qs)
  have hfin := ((hchainS p₀ ps).union (hchainS q₀ qs)).trans
    (hS.mono (by rintro f ((h | h) | h) <;> simp only [Set.mem_union, h, true_or, or_true])
      subset_rfl le_rfl)
  have hfun : (fun x => X x * K) = fun x => shiftSum (X x) p₀ ps - shiftSum (X x) q₀ qs := by
    funext x
    rw [← hK, BitVec.mul_sub, ← hmul, ← hmul]
  rw [hfun]
  exact hfin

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

  have hbit : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (F : (Fin n → Bool) → Bool) (j : ℕ),
      (∀ x, F x = (W x).getLsbD j) → F ∈ wordBits W ∪ constBits n := by
    intro w W F j hF
    have hF' : F = fun x => (W x).getLsbD j := funext hF
    subst hF'
    by_cases hj : j < w
    · exact Or.inl ⟨⟨j, hj⟩, rfl⟩
    · refine Or.inr (Or.inl ?_)
      funext x
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hwb : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (S : Set ((Fin n → Bool) → Bool)),
      (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S := by
    rintro w W S h _ ⟨i, rfl⟩
    exact h i

  have hA : ∀ (F : (Fin n → Bool) → Bool) (j : ℕ), (∀ x, F x = (A0 x).getLsbD j) →
      F ∈ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := by
    intro F j hF
    rcases hbit A0 F j hF with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr h
  have hB : ∀ (F : (Fin n → Bool) → Bool) (j : ℕ), (∀ x, F x = (BLow x).getLsbD j) →
      F ∈ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := by
    intro F j hF
    rcases hbit BLow F j hF with h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
  have hP : ∀ (F : (Fin n → Bool) → Bool) (j : ℕ), (∀ x, F x = (P2 x).getLsbD j) →
      F ∈ wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := by
    intro F j hF
    rcases hbit P2 F j hF with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hfalse : (fun _ : Fin n → Bool => false) ∈
      wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n := Or.inr (Or.inl rfl)

  have step : ∀ {S S' T : Set ((Fin n → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) S a →
      Synthesis gf2Interp S' T b →
      S' ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪ S →
      Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
        (S ∪ T) (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)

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
    refine (synth_xorConstWord (fun x => (A0 x).extractLsb' 58 6) (δ.setWidth 6)).mono
      (Set.union_subset (hwb _ _ fun i => hA _ (58 + i) fun x => ?_) (fun f hf => Or.inr hf))
      subset_rfl le_rfl
    simp [i.isLt]

  have e2 : Synthesis gf2Interp (wordBits AH ∪ constBits n) (wordBits U) 36 := by
    rw [hU]
    exact (synth_mulConst AH _ 0 3 [] [] hK3).mono subset_rfl subset_rfl
      (by norm_num [shiftSumCost])
  have c2 := step c1 e2 (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, true_or, or_true])

  have e3 : Synthesis gf2Interp
      (wordBits (fun x => (BLow x).extractLsb' 58 6) ∪ wordBits U ∪ {fun _ => false})
      (wordBits BT) 30 := by
    refine (synth_adc (fun x => (BLow x).extractLsb' 58 6) U fun _ => false).mono subset_rfl
      ?_ (by norm_num)
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp [hBT]
  have c3 := step c2 e3 (by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · exact hwb _ _ fun i => Or.inl (hB _ (58 + i) fun x => by
        simp [i.isLt])
    · intro f hf
      exact Or.inr (Or.inr hf)
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inl hfalse)

  have e4 : Synthesis gf2Interp (wordBits (fun x => (BLow x).extractLsb' 31 6) ∪ wordBits BT)
      (wordBits CM) 6 := by
    rw [hCM]
    exact synth_xorWord _ BT
  have c4 := step c3 e4 (by
    refine Set.union_subset ?_ ?_
    · exact hwb _ _ fun i => Or.inl (hB _ (31 + i) fun x => by
        simp [i.isLt])
    · intro f hf
      exact Or.inr (Or.inr hf))

  have e5 : Synthesis gf2Interp (wordBits CT ∪ constBits n) (wordBits WZ) 918 := by
    rw [hWZ]
    exact (synth_mulConst CT _ 9 0 [12, 16, 22, 26, 28, 32] [2, 4, 20, 24] hK4).mono
      subset_rfl subset_rfl (by norm_num [shiftSumCost])

  have hCTbit : ∀ x (j : ℕ), (CT x).getLsbD j =
      if j < 6 then (CM x).getLsbD j
      else if j - 6 < 21 then (BLow x).getLsbD (37 + (j - 6))
      else (BT x).getLsbD (j - 6 - 21) := by
    intro x j
    rw [hCT, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split_ifs <;> simp_all
  have hCTsrc : wordBits CT ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM) := by
    refine hwb _ _ fun i => ?_
    by_cases h6 : (i : ℕ) < 6
    · have hfun : (fun x => (CT x).getLsbD i) = fun x => (CM x).getLsbD i := by
        funext x
        rw [hCTbit]; simp only [h6, ↓reduceIte]
      rw [hfun]
      exact Or.inr (Or.inr ⟨⟨i, h6⟩, rfl⟩)
    · by_cases h27 : (i : ℕ) - 6 < 21
      · exact Or.inl (hB _ (37 + (i - 6)) fun x => by
          rw [hCTbit]; simp only [h6, h27, ↓reduceIte])
      · have hfun : (fun x => (CT x).getLsbD i) = fun x => (BT x).getLsbD (i - 6 - 21) := by
          funext x
          rw [hCTbit]; simp only [h6, h27, ↓reduceIte]
        rw [hfun]
        exact Or.inr (Or.inl (Or.inr ⟨⟨i - 6 - 21, by omega⟩, rfl⟩))
  have c5 := step c4 e5 (Set.union_subset hCTsrc (fun f hf => Or.inl (Or.inr hf)))

  have e6 : Synthesis gf2Interp
      (wordBits (fun x => (P2 x).extractLsb' 31 33) ∪ wordBits WZ ∪ {fun _ => false})
      (wordBits DT) 165 := by
    refine (synth_adc (fun x => (P2 x).extractLsb' 31 33) WZ fun _ => false).mono subset_rfl
      ?_ (by norm_num)
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp [hDT]
  have c6 := step c5 e6 (by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · exact hwb _ _ fun i => Or.inl (hP _ (31 + i) fun x => by
        simp [i.isLt])
    · intro f hf
      exact Or.inr (Or.inr hf)
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inl hfalse)

  have hDbit : ∀ x (j : ℕ), (D x).getLsbD j =
      if j < 31 then (P2 x).getLsbD j else (DT x).getLsbD (j - 31) := by
    intro x j
    rw [hD, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split_ifs with h <;> simp [h]
  have hDsrc : wordBits D ⊆ (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM ∪ wordBits WZ ∪ wordBits DT) := by
    refine hwb _ _ fun i => ?_
    by_cases h31 : (i : ℕ) < 31
    · exact Or.inl (hP _ i fun x => by rw [hDbit]; simp only [h31, ↓reduceIte])
    · have hfun : (fun x => (D x).getLsbD i) = fun x => (DT x).getLsbD (i - 31) := by
        funext x
        rw [hDbit]; simp only [h31, ↓reduceIte]
      rw [hfun]
      exact Or.inr (Or.inr ⟨⟨i - 31, by omega⟩, rfl⟩)

  have hDshr : wordBits (fun x => D x >>> 31) ⊆
      (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n) ∪
      (wordBits AH ∪ wordBits U ∪ wordBits BT ∪ wordBits CM ∪ wordBits WZ ∪ wordBits DT) := by
    refine hwb _ _ fun i => ?_
    rcases hbit DT (fun x => (D x >>> 31).getLsbD i) i (fun x => by
        rw [BitVec.getLsbD_ushiftRight, hDbit]; simp)
      with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  have c7 := step c6 (synth_xorWord D fun x => D x >>> 31) (Set.union_subset hDsrc hDshr)

  refine c7.mono subset_rfl ?_ (by norm_num)
  subst hD hDT hWZ hCT hCM hBT hU hAH
  rintro _ ⟨i, rfl⟩
  exact Or.inr ⟨i, rfl⟩

-- Exact: 7241 shared (64 + 3664 + 64 + 3449) + 3 * 1225 per-member (6 + 36 + 30 + 6 + 918 + 165 + 64) = 10916
theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 10916 := by


  have mul_append_split : ∀ {m s : ℕ} (H : BitVec m) (Lo : BitVec s) (K : BitVec (m + s)),
      (H ++ Lo) * K =
        (((0#m ++ Lo) * K).extractLsb' s m + H * K.setWidth m) ++
          ((0#m ++ Lo) * K).extractLsb' 0 s := by
    intro m s H Lo K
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

  have xorShr30_v0World_split : ∀ (x0 : u64) (δ : BitVec 2),
      ((x0 ^^^ v0World δ) ^^^ ((x0 ^^^ v0World δ) >>> 30) : u64) =
        ((x0 ^^^ (x0 >>> 30)).extractLsb' 58 6 ^^^ δ.setWidth 6) ++
          (x0 ^^^ (x0 >>> 30)).extractLsb' 0 58 := by
    intro x0 δ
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

  have xorShr27_append_split : ∀ (bTop : BitVec 6) (bLow : u64),
      (((bTop ++ bLow.extractLsb' 0 58) ^^^ ((bTop ++ bLow.extractLsb' 0 58) >>> 27)) : u64) =
        (bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)) ++
          (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31 := by
    intro bTop bLow
    have hT : ∀ j, 6 ≤ j → bTop.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge bTop j hj
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']
    by_cases h31 : i < 31
    · simp [h31, show i < 58 by omega, show 27 + i < 58 by omega, show 27 + i < 64 by omega]
    · by_cases h37 : i < 37
      · simp [h31, h37, show i < 58 by omega, show ¬ 27 + i < 58 by omega,
          show 27 + i < 64 by omega, show i - 31 < 6 by omega,
          show 27 + i - 58 = i - 31 by omega, show 27 + i - 58 < 6 by omega,
          show 31 + (i - 31) = i by omega]
      · by_cases h58 : i < 58
        · simp [h31, h37, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
            show i - 31 - 6 < 21 by omega, show 37 + (i - 31 - 6) = i by omega,
            show i - 31 < 27 by omega, show i - 31 < 33 by omega, hT (27 + i - 58) (by omega)]
        · simp [h31, h37, h58, show ¬ 27 + i < 58 by omega, show ¬ i - 31 < 6 by omega,
            show ¬ i - 31 - 6 < 21 by omega, show ¬ i - 31 < 27 by omega,
            show i - 31 - 6 - 21 = i - 58 by omega, show i - 58 < 6 by omega,
            show i - 31 < 33 by omega, show i - 58 < 64 by omega, hT (27 + i - 58) (by omega)]

  have hC6 : ∀ (x0 : u64) (δ : BitVec 2),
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
    intro x0 δ
    simp only [mix64]
    rw [xorShr30_v0World_split x0 δ, mul_append_split (m := 6) (s := 58) _ _ kMix1,
      xorShr27_append_split, mul_append_split (m := 33) (s := 31) _ _ kMix2]

  have hK1 : shiftSum (1#64) 0 [11, 16, 18, 24, 29, 32, 43, 46] -
      shiftSum (1#64) 3 [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] = kMix1 := by decide
  have hK2 : shiftSum (1#64) 9 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63] -
      shiftSum (1#64) 0 [2, 4, 20, 24, 32, 34, 38, 54] = kMix2 := by decide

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

  have hbit : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (F : (Fin n → Bool) → Bool) (j : ℕ),
      (∀ x, F x = (W x).getLsbD j) → F ∈ wordBits W ∪ constBits n := by
    intro w W F j hF
    have hF' : F = fun x => (W x).getLsbD j := funext hF
    subst hF'
    by_cases hj : j < w
    · exact Or.inl ⟨⟨j, hj⟩, rfl⟩
    · refine Or.inr (Or.inl ?_)
      funext x
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  have hfalse : ∀ F : (Fin n → Bool) → Bool, (∀ x, F x = false) → F ∈ constBits n :=
    fun F hF => Or.inl (funext hF)
  have hwb : ∀ {w : ℕ} (W : (Fin n → Bool) → BitVec w) (S : Set ((Fin n → Bool) → Bool)),
      (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S := by
    rintro w W S h _ ⟨i, rfl⟩
    exact h i

  have step : ∀ {S S' T : Set ((Fin n → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp (wordBits X0 ∪ constBits n) S a → Synthesis gf2Interp S' T b →
      S' ⊆ (wordBits X0 ∪ constBits n) ∪ S →
      Synthesis gf2Interp (wordBits X0 ∪ constBits n) (S ∪ T) (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)

  have hsh30 : wordBits (fun x => X0 x >>> 30) ⊆ wordBits X0 ∪ constBits n :=
    hwb _ _ fun i => hbit X0 _ (30 + i) fun x => by simp [BitVec.getLsbD_ushiftRight]
  have c1 : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits A0) 64 := by
    rw [hA0]
    exact (synth_xorWord X0 (fun x => X0 x >>> 30)).mono
      (Set.union_subset Set.subset_union_left hsh30) subset_rfl le_rfl

  have hM1src : wordBits M1 ⊆ wordBits A0 ∪ constBits n :=
    hwb _ _ fun i => by
      by_cases h : (i : ℕ) < 58
      · exact hbit A0 _ i fun x => by
          simp only [hM1, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_extractLsb',
            decide_true, Bool.true_and, Nat.zero_add]
      · exact Or.inr (hfalse _ fun x => by
          simp only [hM1, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_zero])
  have m1 := synth_mulConst M1 kMix1 0 3 [11, 16, 18, 24, 29, 32, 43, 46]
    [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] hK1
  rw [← hBLow] at m1
  have c2 := step c1 m1 (fun f hf => by
    rcases hf with hf | hf
    · rcases hM1src hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, hf, true_or, or_true])

  have hsh27 : wordBits (fun x => BLow x >>> 27) ⊆ wordBits BLow ∪ constBits n :=
    hwb _ _ fun i => hbit BLow _ (27 + i) fun x => by simp [BitVec.getLsbD_ushiftRight]
  have x3 := synth_xorWord BLow (fun x => BLow x >>> 27)
  rw [← hCB] at x3
  have c3 := step c2 x3 (fun f hf => by
    rcases hf with hf | hf
    · simp only [Set.mem_union, hf, true_or, or_true]
    · rcases hsh27 hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true])

  have hM2src : wordBits M2 ⊆ wordBits CB ∪ constBits n :=
    hwb _ _ fun i => by
      by_cases h : (i : ℕ) < 31
      · exact hbit CB _ i fun x => by
          simp only [hM2, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_extractLsb',
            decide_true, Bool.true_and, Nat.zero_add]
      · exact Or.inr (hfalse _ fun x => by
          simp only [hM2, BitVec.getLsbD_append, h, ↓reduceIte, BitVec.getLsbD_zero])
  have m2 := synth_mulConst M2 kMix2 9 0 [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63]
    [2, 4, 20, 24, 32, 34, 38, 54] hK2
  rw [← hP2] at m2
  have c4 := step c3 m2 (fun f hf => by
    rcases hf with hf | hf
    · rcases hM2src hf with h | h <;> simp only [Set.mem_union, h, true_or, or_true]
    · simp only [Set.mem_union, hf, true_or, or_true])

  have c5 := step c4 (synth_lo1 A0 BLow P2 1) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  have c6 := step c5 (synth_lo1 A0 BLow P2 2) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])
  have c7 := step c6 (synth_lo1 A0 BLow P2 3) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, true_or, or_true])

  refine c7.mono subset_rfl ?_ (by norm_num [shiftSumCost])
  subst hP2 hM2 hCB hBLow hM1 hA0
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · refine Or.inl (Or.inl (Or.inr ⟨i, ?_⟩))
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 1)).symm
  · refine Or.inl (Or.inr ⟨i, ?_⟩)
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 2)).symm
  · refine Or.inr ⟨i, ?_⟩
    funext x
    exact (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) 3)).symm

-- Exact: 3987 shared (295 + 28 + 3664) + 3 * 4990 per-member (10 + 6 + 30 + 6 + 1181 + 180 + 3577) = 18957
theorem synth_hi3 {n : ℕ} (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 ((X0 x ^^^ v0World 1) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 2) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 3) + kGolden))) 18957 := by

  have v0World_fields : ∀ (x0 : u64) (δ : BitVec 2), x0.extractLsb' 28 2 = 0 →
      x0 ^^^ v0World δ = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) ++
        (x0.extractLsb' 30 28 ++ (δ ++ x0.extractLsb' 0 28)) := by
    intro x0 δ hpin0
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

  have kGolden_carry : ∀ (H6 : BitVec 6) (M L : BitVec 28) (δ : BitVec 2) (S : BitVec 59),
      δ ≠ 0 → S = (M ++ (1#2 ++ L)).setWidth 59 + (kGolden.setWidth 58).setWidth 59 →
      (H6 ++ (M ++ (δ ++ L))) + kGolden =
        ((H6 + kGolden.extractLsb' 58 6 + (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
          (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
    intro H6 M L δ S hδ hS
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

  have hi_add_kGolden_split : ∀ (x0 : u64) (δ : BitVec 2) (S : BitVec 59),
      x0.extractLsb' 28 2 = 0 → δ ≠ 0 →
      S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 →
      (x0 ^^^ v0World δ) + kGolden =
        (((x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
            (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
          (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28))) := by
    intro x0 δ S hpin0 hδ hS
    rw [v0World_fields x0 δ hpin0]
    exact kGolden_carry _ _ _ δ S hδ hS

  have hi_xorshift30_split : ∀ (S : BitVec 59) (X28 : BitVec 2) (XHi : BitVec 6),
      (XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) ^^^
          ((XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) >>> 30) =
        (0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) +
          ((XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi)) : BitVec 36).setWidth 64 <<<
            28) := by
    intro S X28 XHi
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

  have getLsbD_add_setWidth_shiftLeft : ∀ {w m s : ℕ} (M : BitVec w) (Y : BitVec m),
      s + m = w → ∀ i : ℕ, (M + (Y.setWidth w <<< s)).getLsbD i =
        if i < s then M.getLsbD i else (M.extractLsb' s m + Y).getLsbD (i - s) := by
    intro w m s M Y hsm i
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

  have setWidth_shiftLeft_mul : ∀ {w m s : ℕ} (h : BitVec m) (K : BitVec w), s + m = w →
      (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s := by
    intro w m s h K hsm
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

  have e6core : ∀ (x0 : u64) (δ : BitVec 2) (S : BitVec 59) (BM : u64) (X28 : BitVec 2)
      (XHi : BitVec 6), x0.extractLsb' 28 2 = 0 → δ ≠ 0 →
      S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 →
      BM = (0#6 ++ (S.extractLsb' 34 24 ++
          (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) * kMix1 →
      X28 = S.extractLsb' 28 2 + (δ - 1) →
      XHi = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool (S.getLsbD 58)).setWidth 6 →
      (((x0 ^^^ v0World δ) + kGolden) ^^^ (((x0 ^^^ v0World δ) + kGolden) >>> 30)) * kMix1 =
        (BM.extractLsb' 28 36 +
            (XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi))) * kMix1.setWidth 36) ++
          BM.extractLsb' 0 28 := by
    intro x0 δ S BM X28 XHi hpin0 hδ hS hBM hX28 hXHi
    rw [hi_add_kGolden_split x0 δ S hpin0 hδ hS, ← hX28, ← hXHi, hi_xorshift30_split S X28 XHi,
      BitVec.add_mul, ← hBM, setWidth_shiftLeft_mul _ _ (show 28 + 36 = 64 from rfl)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_add_setWidth_shiftLeft BM _ (show 28 + 36 = 64 from rfl) i, BitVec.getLsbD_append]
    by_cases h : i < 28
    · simp [h]
    · simp [h]

  have e6 : ∀ (x0 : u64) (δ : BitVec 2) (S : BitVec 59) (BM : u64) (X28 : BitVec 2)
      (XHi : BitVec 6), x0.extractLsb' 28 2 = 0 → δ ≠ 0 →
      S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59 →
      BM = (0#6 ++ (S.extractLsb' 34 24 ++
          (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) * kMix1 →
      X28 = S.extractLsb' 28 2 + (δ - 1) →
      XHi = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool (S.getLsbD 58)).setWidth 6 →
      mix64 ((x0 ^^^ v0World δ) + kGolden) =
        (fun b : u64 => (b ^^^ (b >>> 27)) * kMix2 ^^^ ((b ^^^ (b >>> 27)) * kMix2) >>> 31)
          ((BM.extractLsb' 28 36 +
              (XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi))) * kMix1.setWidth 36) ++
            BM.extractLsb' 0 28) := by
    intro x0 δ S BM X28 XHi hpin0 hδ hS hBM hX28 hXHi
    rw [← e6core x0 δ S BM X28 XHi hpin0 hδ hS hBM hX28 hXHi]
    rfl


  have cK : ∀ {U : Set ((Fin n → Bool) → Bool)} {w : ℕ} (K : BitVec w),
      constBits n ⊆ U → wordBits (fun _ : Fin n → Bool => K) ⊆ U := by
    rintro U w K hc _ ⟨i, rfl⟩
    cases h : K.getLsbD i
    · exact hc (Or.inl (funext fun _ => h))
    · exact hc (Or.inr (funext fun _ => h))
  have cE : ∀ {U : Set ((Fin n → Bool) → Bool)} {w : ℕ} {W : (Fin n → Bool) → BitVec w}
      (s m : ℕ), constBits n ⊆ U → wordBits W ⊆ U →
      wordBits (fun x => (W x).extractLsb' s m) ⊆ U := by
    rintro U w W s m hc hW _ ⟨i, rfl⟩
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
  have cR : ∀ {U : Set ((Fin n → Bool) → Bool)} {w : ℕ} {W : (Fin n → Bool) → BitVec w}
      (k : ℕ), constBits n ⊆ U → wordBits W ⊆ U → wordBits (fun x => W x >>> k) ⊆ U := by
    rintro U w W k hc hW _ ⟨i, rfl⟩
    have hf : (fun x => (W x >>> k).getLsbD i) =
        fun x => ((W x).extractLsb' k w).getLsbD i := by
      funext x
      simp [i.isLt]
    beta_reduce
    rw [hf]
    exact cE k w hc hW ⟨i, rfl⟩
  have cA : ∀ {U : Set ((Fin n → Bool) → Bool)} {w₁ w₂ : ℕ} {A : (Fin n → Bool) → BitVec w₁}
      {B : (Fin n → Bool) → BitVec w₂}, wordBits A ⊆ U → wordBits B ⊆ U →
      wordBits (fun x => A x ++ B x) ⊆ U := by
    rintro U w₁ w₂ A B hA hB _ ⟨i, rfl⟩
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
  have cS : ∀ {U : Set ((Fin n → Bool) → Bool)} {w : ℕ} {W : (Fin n → Bool) → BitVec w}
      (m : ℕ), constBits n ⊆ U → wordBits W ⊆ U →
      wordBits (fun x => (W x).setWidth m) ⊆ U := by
    rintro U w W m hc hW _ ⟨i, rfl⟩
    by_cases h : (i : ℕ) < w
    · have hf : (fun x => ((W x).setWidth m).getLsbD i) =
          fun x => (W x).getLsbD (⟨i, h⟩ : Fin w) := by
        funext x
        simp [i.isLt]
      beta_reduce
      rw [hf]
      exact hW ⟨_, rfl⟩
    · have hf : (fun x => ((W x).setWidth m).getLsbD i) = fun _ => false := by
        funext x
        simp [BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt h)]
      beta_reduce
      rw [hf]
      exact hc (Or.inl rfl)

  have hadd : ∀ {w : ℕ} (A B : (Fin n → Bool) → BitVec w),
      Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
        (wordBits fun x => A x + B x) (5 * w) := by
    intro w A B
    refine (synth_adc A B (fun _ => false)).mono
      (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Or.inl rfl))) ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    exact ⟨i, funext fun x => by simp⟩

  have step : ∀ {Src S' T T' : Set ((Fin n → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp Src T a → Synthesis gf2Interp S' T' b →
      S' ⊆ Src ∪ T → Synthesis gf2Interp Src (T ∪ T') (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
  have up : ∀ {Src T A : Set ((Fin n → Bool) → Bool)}, A ⊆ Src → A ⊆ Src ∪ T :=
    fun h => h.trans Set.subset_union_left

  have mixTail : ∀ B : (Fin n → Bool) → u64, Synthesis gf2Interp (wordBits B ∪ constBits n)
      (wordBits fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^
        ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31) 3577 := by
    intro B
    have hc : constBits n ⊆ wordBits B ∪ constBits n := Set.subset_union_right
    have hb : wordBits B ⊆ wordBits B ∪ constBits n := Set.subset_union_left
    have g1 : Synthesis gf2Interp (wordBits B ∪ constBits n)
        (wordBits fun x => B x ^^^ (B x >>> 27)) 64 :=
      (synth_xorWord B (fun x => B x >>> 27)).mono (Set.union_subset hb (cR 27 hc hb))
        subset_rfl le_rfl
    have g2 : Synthesis gf2Interp (wordBits (fun x => B x ^^^ (B x >>> 27)) ∪ constBits n)
        (wordBits fun x => (B x ^^^ (B x >>> 27)) * kMix2) 3449 :=
      (synth_mulConst (fun x => B x ^^^ (B x >>> 27)) kMix2 9 0
        [12, 16, 22, 26, 28, 41, 43, 46, 52, 56, 58, 60, 63] [2, 4, 20, 24, 32, 34, 38, 54]
        (by decide)).mono subset_rfl subset_rfl (by norm_num [shiftSumCost])
    have c2 := step g1 g2 (Set.union_subset (fun f hf => Or.inr hf) (up hc))
    have hD : wordBits (fun x => (B x ^^^ (B x >>> 27)) * kMix2) ⊆
        wordBits B ∪ constBits n ∪ (wordBits (fun x => B x ^^^ (B x >>> 27)) ∪
          wordBits (fun x => (B x ^^^ (B x >>> 27)) * kMix2)) :=
      fun f hf => Or.inr (Or.inr hf)
    have c3 := step c2 (synth_xorWord (fun x => (B x ^^^ (B x >>> 27)) * kMix2)
      (fun x => ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31)) (Set.union_subset hD (cR 31 (up hc) hD))
    exact c3.mono subset_rfl Set.subset_union_right (by norm_num)

  obtain ⟨A1, hA1⟩ : ∃ A1 : (Fin n → Bool) → BitVec 59, A1 = fun x =>
      ((X0 x).extractLsb' 30 28 ++ (1#2 ++ (X0 x).extractLsb' 0 28)).setWidth 59 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → Bool) → BitVec 59,
      S = fun x => A1 x + (kGolden.setWidth 58).setWidth 59 := ⟨_, rfl⟩
  obtain ⟨Plo, hPlo⟩ : ∃ Plo : (Fin n → Bool) → BitVec 28,
      Plo = fun x => (S x).extractLsb' 0 28 ^^^ (S x).extractLsb' 30 28 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → Bool) → u64,
      P = fun x => 0#6 ++ ((S x).extractLsb' 34 24 ++ (0#6 ++ Plo x)) := ⟨_, rfl⟩
  obtain ⟨BM, hBM⟩ : ∃ BM : (Fin n → Bool) → u64, BM = fun x => P x * kMix1 := ⟨_, rfl⟩
  have hc0 : constBits n ⊆ wordBits X0 ∪ constBits n := Set.subset_union_right
  have hX0 : wordBits X0 ⊆ wordBits X0 ∪ constBits n := Set.subset_union_left
  have sS : Synthesis gf2Interp (wordBits X0 ∪ constBits n) (wordBits S) 295 := by
    have hA1U : wordBits A1 ⊆ wordBits X0 ∪ constBits n := by
      rw [hA1]
      exact cS 59 hc0 (cA (cE 30 28 hc0 hX0) (cA (cK _ hc0) (cE 0 28 hc0 hX0)))
    rw [hS]
    exact (hadd A1 (fun _ => (kGolden.setWidth 58).setWidth 59)).mono
      (Set.union_subset (Set.union_subset hA1U (cK _ hc0)) hc0) subset_rfl (by norm_num)
  have gPlo : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 0 28) ∪
      wordBits (fun x => (S x).extractLsb' 30 28)) (wordBits Plo) 28 := by
    rw [hPlo]
    exact synth_xorWord _ _
  have sPlo := step sS gPlo (Set.union_subset (cE 0 28 (up hc0) Set.subset_union_right)
    (cE 30 28 (up hc0) Set.subset_union_right))
  have gBM : Synthesis gf2Interp (wordBits P ∪ constBits n) (wordBits BM) 3664 := by
    rw [hBM]
    exact (synth_mulConst P kMix1 0 3 [11, 16, 18, 24, 29, 32, 43, 46]
      [6, 9, 13, 21, 26, 34, 36, 39, 51, 53, 55, 62] (by decide)).mono subset_rfl subset_rfl
      (by norm_num [shiftSumCost])
  have hPU : wordBits P ⊆ wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo) := by
    have hcU : constBits n ⊆ wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo) := up hc0
    rw [hP]
    exact cA (cK _ hcU) (cA (cE 34 24 hcU (fun f hf => Or.inr (Or.inl hf)))
      (cA (cK _ hcU) (fun f hf => Or.inr (Or.inr hf))))
  have sh := step sPlo gBM (Set.union_subset hPU (up hc0))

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

    have hfun : (fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^ ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31)
        = fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden) := by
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
      rw [e6 (X0 x) δ (S x) (BM x) (X28 x) (XHi x) (hpin x) hδ hSx hBMx hX28x hXHix]
      subst hB hBTop hwz hz hAMid
      rfl

    have g1 : Synthesis gf2Interp (wordBits (fun x => (S x).extractLsb' 28 2) ∪
        wordBits (fun _ : Fin n → Bool => δ - 1) ∪ constBits n) (wordBits X28) 10 := by
      rw [hX28]
      exact (hadd _ _).mono subset_rfl subset_rfl (by norm_num)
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
      exact (hadd _ _).mono subset_rfl subset_rfl (by norm_num)
    have g7 := mixTail B
    rw [hfun] at g7

    have hcS : constBits n ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) :=
      fun f hf => Or.inl (Or.inr hf)
    have hX0S : wordBits X0 ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) :=
      fun f hf => Or.inl (Or.inl hf)
    have hSS : wordBits S ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) :=
      fun f hf => Or.inr (Or.inl (Or.inl hf))
    have hBMS : wordBits BM ⊆
        wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) :=
      fun f hf => Or.inr (Or.inr hf)
    generalize wordBits X0 ∪ constBits n ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM) = Src
      at hcS hX0S hSS hBMS ⊢
    have c1 : Synthesis gf2Interp Src (wordBits X28) 10 :=
      g1.mono (Set.union_subset (Set.union_subset (cE 28 2 hcS hSS) (cK _ hcS)) hcS)
        subset_rfl le_rfl
    have c2 := step c1 g2 (Set.union_subset (cE 58 6 (up hcS) (up hX0S)) (up hcS))
    have c3 := step c2 g3 (Set.union_subset (Set.union_subset
      (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]) (cK _ (up hcS)))
      (Set.singleton_subset_iff.mpr (up hSS ⟨⟨58, by norm_num⟩, rfl⟩)))
    have c4 := step c3 g4 (Set.union_subset
      (cA (cE 30 4 (up hcS) (up hSS))
        (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]))
      (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]))
    have hzU : wordBits z ⊆ Src ∪ (wordBits X28 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid) := by
      rw [hz]
      exact cA (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true])
        (cA (cK _ (up hcS)) (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true]))
    have c5 := step c4 g5 (Set.union_subset hzU (up hcS))
    have c6 := step c5 g6 (Set.union_subset (Set.union_subset (cE 28 36 (up hcS) (up hBMS))
      (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true])) (up hcS))
    have hBU : wordBits B ⊆ Src ∪ (wordBits X28 ∪ wordBits xh ∪ wordBits XHi ∪ wordBits AMid ∪
        wordBits wz ∪ wordBits BTop) := by
      rw [hB]
      exact cA (fun f hf => by simp only [Set.mem_union, hf, true_or, or_true])
        (cE 0 28 (up hcS) (up hBMS))
    have c7 := step c6 g7 (Set.union_subset hBU (up hcS))
    exact c7.mono subset_rfl Set.subset_union_right (by norm_num)

  have hall := Synthesis.comp sh
    (((member 1 (by decide)).union (member 2 (by decide))).union (member 3 (by decide)))
  exact hall.mono subset_rfl Set.subset_union_right (by norm_num)

def multGenHi59 (X Z lo hi : u64) : BitVec 59 :=
  let (a, b) := (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)
  ).run' (lo, hi)
  (X * a + Z * b).extractLsb' 1 59

-- Exact (60-bit truncation for X*a + Z*b, NAF recoding on |X|,|Z| ≤ 2^21):
--   3 * 832 (xoroStep) + 640 (xoroOut) + 2 * 168 (28-bit sign-extend borrow)
--   + 2 * 2810 (60-bit synth_mulConst: max NAF tail cost 5*490 = 2450 + 6*60 = 360, hit at ±0x155555)
--   + 300 (60-bit add) + 177 (59-bit eq) = 9569
theorem synth_matchBitGen {n : ℕ} (X Z : u64) (hX : WorldBorder X) (hZ : WorldBorder Z)
    (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multGenHi59 X Z (LO x) (HI x) == T x} 9569 := by
  sorry

def v0Target (δ : BitVec 2) : BitVec 59 :=
  (δ.setWidth 59 <<< 23) ||| (δ.setWidth 59 <<< 53)

def cosetRep (c : BitVec 57) : BitVec 59 :=
  (c.setWidth 23).setWidth 59 ||| (3#59 <<< 23) ||| ((c >>> 23).setWidth 59 <<< 25)

def candidate (c : BitVec 57) (δ : BitVec 2) : BitVec 59 :=
  cosetRep c ^^^ v0Target δ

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

  have hrep : ∀ (c : BitVec 57) (i : ℕ), i < 59 → (cosetRep c).getLsbD i =
      if i < 23 then c.getLsbD i else if i < 25 then true else c.getLsbD (i - 2) := by
    intro c i hi
    simp only [cosetRep, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h23 : i < 23
    · simp [h23, show ¬ 25 ≤ i by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl
        · simp
        · simp; decide
      · have h3 : Nat.testBit 3 (i - 23) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h23, h25, h3, show 23 + (i - 25) = i - 2 by omega, show i - 25 < 59 by omega]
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
    rw [candidate, BitVec.getLsbD_xor, hrep c i hi, hv0 δ i hi]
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

  have sx : ∀ {f g : (Fin n → Bool) → Bool} {a b : ℕ},
      Synthesis gf2Interp S {f} a → Synthesis gf2Interp S {g} b →
      Synthesis gf2Interp S {fun x => f x ^^ g x} (a + b + 1) := fun hf hg => by
    simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.xor
  have sa : ∀ {f g : (Fin n → Bool) → Bool} {a b : ℕ},
      Synthesis gf2Interp S {f} a → Synthesis gf2Interp S {g} b →
      Synthesis gf2Interp S {fun x => f x && g x} (a + b + 1) := fun hf hg => by
    simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.and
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
    have D0t := sx (sa Lt (sa L3 (sx L1 L2)))
      (sa (sx Lt LT) (sx L1 (sa (sx L1 LT) (sa (sx L2 LT) L3))))
    refine D0t.mono subset_rfl ?_ (by norm_num)
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => hp0 (m1 x) (m2 x) (m3 x) (t x))
  have hd1 : Synthesis gf2Interp S
      {fun x => (pick3 (m1 x) (m2 x) (m3 x) (t x)).getLsbD 1} 13 := by
    have D1t := sx (sa Lt (sx (sa L1 L2) (sa L3 (sx L1 L2))))
      (sa (sx Lt LT) (sa (sx L1 LT) (sx (sx L2 L3) (sa L2 L3))))
    refine D1t.mono subset_rfl ?_ (by norm_num)
    rintro _ rfl
    exact Set.mem_singleton_iff.mpr (funext fun x => hp1 (m1 x) (m2 x) (m3 x) (t x))

  have H := (Synthesis.of_subset (I := gf2Interp) hC).union
    ((((sx LT hd0).union (sx LT hd1)).union (sx L51 hd0)).union (sx L52 hd1))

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

theorem worldOfGen_decorationSeed (X Z w : u64) :
    worldOfGen X Z (decorationSeed w X Z) (w.extractLsb' 5 59) = w := by
  sorry

theorem worldOfGen_candidate (X Z o : u64) (c : BitVec 57) (δ : BitVec 2) :
    worldOfGen X Z o (candidate c δ) = worldOfGen X Z o (cosetRep c) ^^^ v0World δ := by
  sorry

theorem cosetRep_x0_pinned (X Z o : u64) (c : BitVec 57) :
    (worldOfGen X Z o (cosetRep c) ^^^ kSilver).extractLsb' 28 2 = 0 := by
  sorry

theorem consistent_candidate_eq (X Z o : u64) (c : BitVec 57) (δ : BitVec 2) :
    (decorationSeed (worldOfGen X Z o (candidate c δ)) X Z == o) =
      (multGenHi59 X Z (mix64 (worldOfGen X Z o (cosetRep c) ^^^ kSilver ^^^ v0World δ))
          (mix64 ((worldOfGen X Z o (cosetRep c) ^^^ kSilver ^^^ v0World δ) + kGolden)) ==
        (candidate c δ ^^^ o.extractLsb' 5 59)) := by
  sorry

@[expose] public def NoTriple (X Z : u64) : Prop :=
  ∀ w : u64,
    (([0, 0x0400000010000000, 0x0800000020000000, 0x0c00000030000000] : List u64).filter
      fun m => decorationSeed (w ^^^ m) X Z == decorationSeed w X Z).length ≤ 2

def twoOfFourGen (X Z o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  let m (δ : BitVec 2) : Bool := decorationSeed (worldOfGen X Z o (candidate c δ)) X Z == o
  candidate c (pick3 (m 1) (m 2) (m 3) t)

theorem twoOfFourGen_covers (X Z : u64) (htri : NoTriple X Z) :
    ∀ w : u64, ∃ (c : BitVec 57) (t : Bool),
      twoOfFourGen X Z (decorationSeed w X Z) c t = w.extractLsb' 5 59 := by
  sorry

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
  sorry

theorem exists_guess (o : u64) (c : BitVec 57) (t : Bool) :
    ∃ g : Fin [2 ^ 57, 2].prod,
      cosetOf (inputWires [2 ^ 57, 2] o g) = c ∧
      selOf (inputWires [2 ^ 57, 2] o g) = t := by
  sorry

theorem gf2Circuit_to_lutCircuit {n m : ℕ} (d : Gf2Circuit n m) :
    ∃ c : LUTCircuit n m, c.eval affineLUTInterp = d.eval gf2Interp ∧
      c.program.cost affineLUTCost ≤ d.size := by
  sorry

theorem decoration_seed_of_twoOfFourGen (X Z : u64) {budget : ℕ}
    (circ : LUTCircuit nIn 59)
    (hcost : circ.program.cost affineLUTCost ≤ budget)
    (hspec : ∀ (o : u64) (g : Fin [2 ^ 57, 2].prod),
      BitVec.ofFnLE (circ.eval affineLUTInterp (inputWires [2 ^ 57, 2] o g)) =
        twoOfFourGen X Z o (cosetOf (inputWires [2 ^ 57, 2] o g))
          (selOf (inputWires [2 ^ 57, 2] o g)))
    (htri : NoTriple X Z) :
    DecorationSeedTheorem X Z (budget + 2) (2 ^ 58) := by
  sorry

-- Exact: 2 (constBits) + 64 (x0Of) + 10916 (lo3) + 18957 (hi3)
--        + 59 (base target) + 3 * 59 (delta targets) + 3 * 9569 (matchBitGen) + 52 (pickOut) = 58934
theorem synth_twoOfFourGen (X Z : u64) (hX : WorldBorder X) (hZ : WorldBorder Z) :
    Synthesis gf2Interp (inputs nIn)
      (wordBits fun x => twoOfFourGen X Z (obsOf x) (cosetOf x) (selOf x)) 58934 := by
  sorry

-- Exact: 58934 + 2 = 58936
public theorem decoration_seed_odd_chunk_proof (chunkX chunkZ : u64)
    (hX : WorldBorder chunkX) (hZ : WorldBorder chunkZ)
    (htri : (chunkX.getLsbD 0 || chunkZ.getLsbD 0) → NoTriple chunkX chunkZ) :
    DecorationSeedTheorem chunkX chunkZ 58936 (2 ^ 58) := by
  sorry
