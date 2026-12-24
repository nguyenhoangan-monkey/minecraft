import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i

def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

def xoroOut (lo hi : u64) : u64 :=
  rotl (lo + hi) 17 + lo

def multHi59 (lo hi : u64) : BitVec 59 :=
  let r1 := xoroOut lo hi
  let h := hi ^^^ lo
  let r2 := xoroOut (rotl lo 49 ^^^ h ^^^ (h <<< 21)) (rotl h 28)
  (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++ r2.extractLsb' 33 31

def x0Of (o : u64) (c : BitVec 57) : u64 :=
  worldOf o (cosetRep c) ^^^ kSilver

def matchBit (o : u64) (c : BitVec 57) (δ : BitVec 2) : Bool :=
  multHi59 (mix64 (x0Of o c ^^^ v0World δ)) (mix64 ((x0Of o c ^^^ v0World δ) + kGolden)) ==
    (candidate c δ ^^^ o.extractLsb' 5 59)

def pick3 (m1 m2 m3 t : Bool) : BitVec 2 :=
  pick (fun δ => if δ = 1 then m1 else if δ = 2 then m2 else m3) t

def fastTwoOfFour (o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  candidate c (pick3 (matchBit o c 1) (matchBit o c 2) (matchBit o c 3) t)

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

theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := sorry

theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := sorry

theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 12600 := sorry

theorem synth_hi3 {n : ℕ} (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 ((X0 x ^^^ v0World 1) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 2) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 3) + kGolden))) 21900 := sorry

theorem synth_matchBit {n : ℕ} (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multHi59 (LO x) (HI x) == T x} 2150 := sorry

theorem synth_pickOut {n : ℕ} (C : (Fin n → Bool) → BitVec 57)
    (m1 m2 m3 t : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ({m1, m2, m3, t} ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))) 80 := sorry

theorem asm_test : Synthesis gf2Interp (inputs nIn)
    (wordBits fun x => fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)) 42000 := by
  -- Input wires and the constant `true` are free sources.
  have hin : ∀ k : Fin nIn, (fun x : Fin nIn → Bool => x k) ∈ inputs nIn ∪ constBits nIn :=
    fun k => Or.inl ⟨k, rfl⟩
  have htrue : (fun _ : Fin nIn → Bool => true) ∈ inputs nIn ∪ constBits nIn :=
    Or.inr (Or.inr rfl)
  have hwb : ∀ {w : ℕ} (W : (Fin nIn → Bool) → BitVec w) (S : Set ((Fin nIn → Bool) → Bool)),
      (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S := by
    rintro w W S h _ ⟨i, rfl⟩
    exact h i
  -- Bits of the decoded words.
  have hobs : ∀ (i : ℕ) (hi : i < 64),
      (fun x => (obsOf x).getLsbD i) = fun x => x (Fin.castAdd _ ⟨i, hi⟩) := by
    intro i hi
    funext x
    simp [obsOf, BitVec.getLsbD_ofFnLE, hi]
  have hcos : ∀ (j : ℕ) (hj : j < 57),
      (fun x => (cosetOf x).getLsbD j) = fun x => x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
        (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm ⟨j, hj⟩))) := by
    intro j hj
    funext x
    simp [cosetOf, BitVec.getLsbD_ofFnLE, hj]
  have hrep : ∀ (c : BitVec 57) (i : ℕ), i < 59 → (cosetRep c).getLsbD i =
      if i < 23 then c.getLsbD i else if i < 25 then true else c.getLsbD (i - 2) := by
    intro c i hi
    simp only [cosetRep, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h23 : i < 23
    · simp [h23, show ¬ 25 ≤ i by omega]
    · by_cases h25 : i < 25
      · have : i = 23 ∨ i = 24 := by omega
        rcases this with rfl | rfl <;> simp <;> decide
      · have h3 : Nat.testBit 3 (i - 23) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h23, h25, h3, show 23 + (i - 25) = i - 2 by omega, show i - 25 < 59 by omega]
  have hR : ∀ i : Fin 59,
      (fun x => (cosetRep (cosetOf x)).getLsbD i) ∈ inputs nIn ∪ constBits nIn := by
    intro i
    have hfun : (fun x => (cosetRep (cosetOf x)).getLsbD i) = fun x =>
        if (i : ℕ) < 23 then (cosetOf x).getLsbD i
        else if (i : ℕ) < 25 then true else (cosetOf x).getLsbD (i - 2) := by
      funext x
      exact hrep _ _ i.isLt
    rw [hfun]
    by_cases h23 : (i : ℕ) < 23
    · simp only [h23, if_true]
      rw [hcos i (by omega)]
      exact hin _
    · by_cases h25 : (i : ℕ) < 25
      · simp only [h23, h25, if_true, if_false]
        exact htrue
      · simp only [h23, h25, if_false]
        rw [hcos (i - 2) (by omega)]
        exact hin _
  have hE : ∀ j : Fin 59,
      (fun x => ((obsOf x).extractLsb' 5 59).getLsbD j) ∈ inputs nIn ∪ constBits nIn := by
    intro j
    have hfun : (fun x => ((obsOf x).extractLsb' 5 59).getLsbD j) =
        fun x => (obsOf x).getLsbD (5 + j) := by
      funext x
      simp [BitVec.getLsbD_extractLsb', j.isLt]
    rw [hfun, hobs (5 + j) (by omega)]
    exact hin _
  -- The raw world word: observation bits 0..4, representative bits above.
  have hraw : ∀ i : Fin 64, (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
      ((obsOf x).setWidth 5).setWidth 64).getLsbD i) ∈ inputs nIn ∪ constBits nIn := by
    intro i
    by_cases h5 : (i : ℕ) < 5
    · have hfun : (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
          ((obsOf x).setWidth 5).setWidth 64).getLsbD i) = fun x => (obsOf x).getLsbD i := by
        funext x
        simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h5]
      rw [hfun, hobs i i.isLt]
      exact hin _
    · have hfun : (fun x => (((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
          ((obsOf x).setWidth 5).setWidth 64).getLsbD i) =
            fun x => (cosetRep (cosetOf x)).getLsbD (⟨i - 5, by omega⟩ : Fin 59) := by
        funext x
        simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h5,
          show (i : ℕ) - 5 < 59 by omega]
      rw [hfun]
      exact hR _
  -- One synthesis step: keep what is built, add what the next gadget makes.
  have step : ∀ {S S' T : Set ((Fin nIn → Bool) → Bool)} {a b : ℕ},
      Synthesis gf2Interp (inputs nIn) S a → Synthesis gf2Interp S' T b →
      S' ⊆ inputs nIn ∪ S → Synthesis gf2Interp (inputs nIn) (S ∪ T) (a + b) :=
    fun h1 h2 hS => Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)
  -- (0) The two constants.
  have c0 : Synthesis gf2Interp (inputs nIn) (constBits nIn) 2 := by
    have h1 := Synthesis.gate (I := gf2Interp) (s := inputs nIn) (Gf2Op.const false)
      (fun i => i.elim0) (fun i => i.elim0)
    have h2 := Synthesis.gate (I := gf2Interp) (s := inputs nIn) (Gf2Op.const true)
      (fun i => i.elim0) (fun i => i.elim0)
    refine (Synthesis.union h1 h2).mono subset_rfl ?_ le_rfl
    rintro f (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- (1) The SplitMix input of the representative.
  have hX0 : Synthesis gf2Interp
      (wordBits (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
        ((obsOf x).setWidth 5).setWidth 64) ∪ constBits nIn)
      (wordBits fun x => x0Of (obsOf x) (cosetOf x)) 64 := by
    refine (synth_xorConstWord (fun x => ((cosetRep (cosetOf x)).setWidth 64 <<< 5) |||
        ((obsOf x).setWidth 5).setWidth 64) (kSilver ^^^ 16#64)).mono subset_rfl ?_ le_rfl
    have hword : ∀ (Y o : u64), ((Y <<< 5) ||| ((o ^^^ 16).setWidth 5).setWidth 64) ^^^ kSilver =
        ((Y <<< 5) ||| (o.setWidth 5).setWidth 64) ^^^ (kSilver ^^^ 16#64) := by
      intro Y o
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_ofNat, hi, decide_true,
        Bool.true_and]
      by_cases h5 : i < 5
      · simp only [h5, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_and]
        generalize o.getLsbD i = a
        generalize kSilver.getLsbD i = b
        generalize Nat.testBit 16 i = c
        cases a <;> cases b <;> cases c <;> rfl
      · have h16 : Nat.testBit 16 i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num : 16 < 2 ^ 5)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h5, h16]
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    funext x
    simp only [x0Of, worldOf]
    rw [hword]
  have c1 := step c0 hX0 (Set.union_subset (hwb _ _ hraw) Set.subset_union_right)
  -- (2), (3) The shared first and second `mix64` stages.
  have c2 := step c1 (synth_lo3 fun x => x0Of (obsOf x) (cosetOf x))
    (Set.union_subset (fun f hf => Or.inr (Or.inr hf)) (fun f hf => Or.inr (Or.inl hf)))
  have c3 := step c2 (synth_hi3 (fun x => x0Of (obsOf x) (cosetOf x))
      (fun x => cosetRep_x0_pinned (obsOf x) (cosetOf x)))
    (Set.union_subset (fun f hf => Or.inr (Or.inl (Or.inr hf)))
      (fun f hf => Or.inr (Or.inl (Or.inl hf))))
  -- (4) The target base `cosetRep C ^^^ O[5..63]`.
  have hK3 : inputs nIn ∪ constBits nIn ⊆ inputs nIn ∪
      (((constBits nIn ∪ wordBits fun x => x0Of (obsOf x) (cosetOf x)) ∪
        (wordBits (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World 1)) ∪
          wordBits (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World 2)) ∪
          wordBits (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World 3)))) ∪
        (wordBits (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World 1) + kGolden)) ∪
          wordBits (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World 2) + kGolden)) ∪
          wordBits (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World 3) + kGolden)))) :=
    Set.union_subset_union_right _ (fun f hf => Or.inl (Or.inl (Or.inl hf)))
  have c4 := step c3 (synth_xorWord (fun x => cosetRep (cosetOf x))
      (fun x => (obsOf x).extractLsb' 5 59))
    (Set.union_subset ((hwb _ _ hR).trans hK3) ((hwb _ _ hE).trans hK3))
  -- (5) The three targets `candidate C δ ^^^ O[5..63]`.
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
    simp only [candidate, BitVec.getLsbD_xor, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  -- Every source of the next gadget is an input, a constant or an earlier target.
  have c5 := step c4 (hT 1) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, or_true, true_or])
  have c6 := step c5 (hT 2) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, or_true, true_or])
  have c7 := step c6 (hT 3) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with h | h <;> simp only [h, or_true, true_or])
  -- (6) The three consistency tests.
  have hM : ∀ δ : BitVec 2, Synthesis gf2Interp
      (wordBits (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World δ)) ∪
        wordBits (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden)) ∪
        wordBits (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59) ∪
        constBits nIn)
      {fun x => matchBit (obsOf x) (cosetOf x) δ} 2150 := fun δ =>
    synth_matchBit (fun x => mix64 (x0Of (obsOf x) (cosetOf x) ^^^ v0World δ))
      (fun x => mix64 ((x0Of (obsOf x) (cosetOf x) ^^^ v0World δ) + kGolden))
      (fun x => candidate (cosetOf x) δ ^^^ (obsOf x).extractLsb' 5 59)
  have c8 := step c7 (hM 1) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
  have c9 := step c8 (hM 2) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
  have c10 := step c9 (hM 3) (fun f hf => by
    simp only [Set.mem_union] at hf ⊢
    rcases hf with ((h | h) | h) | h <;> simp only [h, or_true, true_or])
  -- (7) The 2-of-4 output.
  have c11 := step c10 (synth_pickOut cosetOf (fun x => matchBit (obsOf x) (cosetOf x) 1)
      (fun x => matchBit (obsOf x) (cosetOf x) 2) (fun x => matchBit (obsOf x) (cosetOf x) 3)
      selOf) (by
        have hC : wordBits cosetOf ⊆ inputs nIn ∪ constBits nIn :=
          hwb _ _ fun i => by rw [hcos i i.isLt]; exact hin _
        intro f hf
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
        rcases hf with ((rfl | rfl | rfl | rfl) | hf) | hf
        · exact Or.inr (Or.inl (Or.inl (Or.inr rfl)))
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨_, rfl⟩
        · rcases hC hf with h | h
          · exact Or.inl h
          · simp only [Set.mem_union, h, or_true, true_or]
        · simp only [Set.mem_union, hf, or_true, true_or])
  exact c11.mono subset_rfl (fun f hf => Or.inr hf) (by norm_num)
