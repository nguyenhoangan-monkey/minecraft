module

public import Minecraft.Computability.Unranker
import Mathlib.Tactic.NormNum

/-!
# Word circuits over GF(2)

`Synthesis gf2Interp sources targets c` says that every bit function in `targets` can be built
from the bit functions in `sources` with at most `c` extra XOR, AND or constant gates, keeping
everything already built. A `w`-bit word computed from the circuit input is handled as the
family of its `w` bit functions (`wordBits`).

Rewiring is free: a shift, an extraction, an append or a zero-extension of an available word
only renames bits or inserts constants, so its bits are available as soon as the word's bits
and the two constants are. The first half of this file records those facts. The second half
builds the word gadgets used by the `(1, 0)` unranker: XOR, XOR with a constant, ripple-carry
addition, subtraction and an equality test.
-/

open Cslib.Circuits

variable {n : ℕ}

/-- The `w` bit functions of a word that is computed from the circuit input. -/
@[expose] public def wordBits {w : ℕ} (W : (Fin n → Bool) → BitVec w) :
    Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i

/-- The two constant bit functions. A circuit pays for them once, with two constant gates. -/
@[expose] public def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

section Rewiring

variable {U : Set ((Fin n → Bool) → Bool)}

/-- A word is available as soon as each of its bits is. -/
public theorem wordBits_subset {w : ℕ} {W : (Fin n → Bool) → BitVec w}
    (h : ∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ U) : wordBits W ⊆ U := by
  rintro _ ⟨i, rfl⟩
  exact h i

/--
Reading bit `j` of an available word is free at every index `j`: past the width of the word
the bit is the constant `false`, which is why the constants must be available too.
-/
theorem getLsbD_mem {w : ℕ} {W : (Fin n → Bool) → BitVec w}
    (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) {F : (Fin n → Bool) → Bool} (j : ℕ)
    (hF : ∀ x, F x = (W x).getLsbD j) : F ∈ U := by
  obtain rfl : F = fun x => (W x).getLsbD j := funext hF
  by_cases hj : j < w
  · exact hW ⟨⟨j, hj⟩, rfl⟩
  · exact hc (Or.inl (funext fun x => BitVec.getLsbD_of_ge _ _ (by omega)))

/-- A constant word only uses the two constant bit functions. -/
public theorem wordBits_const_subset {w : ℕ} (K : BitVec w) (hc : constBits n ⊆ U) :
    wordBits (fun _ : Fin n → Bool => K) ⊆ U := by
  rintro _ ⟨i, rfl⟩
  cases h : K.getLsbD i
  · exact hc (Or.inl (funext fun _ => h))
  · exact hc (Or.inr (funext fun _ => h))

public theorem wordBits_extractLsb'_subset {w : ℕ} {W : (Fin n → Bool) → BitVec w} (s m : ℕ)
    (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) :
    wordBits (fun x => (W x).extractLsb' s m) ⊆ U :=
  wordBits_subset fun i => getLsbD_mem hc hW (s + i) fun x => by simp [i.isLt]

public theorem wordBits_ushiftRight_subset {w : ℕ} {W : (Fin n → Bool) → BitVec w} (k : ℕ)
    (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) : wordBits (fun x => W x >>> k) ⊆ U :=
  wordBits_subset fun i => getLsbD_mem hc hW (k + i) fun _ => BitVec.getLsbD_ushiftRight _ _ _

public theorem wordBits_shiftLeft_subset {w : ℕ} {W : (Fin n → Bool) → BitVec w} (k : ℕ)
    (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) : wordBits (fun x => W x <<< k) ⊆ U := by
  refine wordBits_subset fun i => ?_
  by_cases hik : (i : ℕ) < k
  · exact hc (Or.inl (funext fun x => by simp [hik]))
  · exact getLsbD_mem hc hW (i - k) fun x => by
      simp only [BitVec.getLsbD_shiftLeft, i.isLt, hik, decide_true, decide_false, Bool.not_false,
        Bool.true_and]

public theorem wordBits_setWidth_subset {w : ℕ} {W : (Fin n → Bool) → BitVec w} (m : ℕ)
    (hc : constBits n ⊆ U) (hW : wordBits W ⊆ U) : wordBits (fun x => (W x).setWidth m) ⊆ U :=
  wordBits_subset fun i => getLsbD_mem hc hW i fun x => by simp [i.isLt]

public theorem wordBits_append_subset {w₁ w₂ : ℕ} {A : (Fin n → Bool) → BitVec w₁}
    {B : (Fin n → Bool) → BitVec w₂} (hA : wordBits A ⊆ U) (hB : wordBits B ⊆ U) :
    wordBits (fun x => A x ++ B x) ⊆ U := by
  refine wordBits_subset fun i => ?_
  by_cases h : (i : ℕ) < w₂
  · have hf : (fun x => (A x ++ B x).getLsbD i) = fun x => (B x).getLsbD (⟨i, h⟩ : Fin w₂) := by
      funext x
      simp only [BitVec.getLsbD_append, h, ↓reduceIte]
    rw [hf]
    exact hB ⟨_, rfl⟩
  · have hf : (fun x => (A x ++ B x).getLsbD i) =
        fun x => (A x).getLsbD (⟨i - w₂, by omega⟩ : Fin w₁) := by
      funext x
      simp only [BitVec.getLsbD_append, h, ↓reduceIte]
    rw [hf]
    exact hA ⟨_, rfl⟩

/-- A single bit `f`, zero-extended to a word, uses only `f` and the constant `false`. -/
public theorem wordBits_ofBool_subset {f : (Fin n → Bool) → Bool} (w : ℕ) (hf : f ∈ U)
    (hc : constBits n ⊆ U) : wordBits (fun x => (BitVec.ofBool (f x)).setWidth w) ⊆ U := by
  refine wordBits_subset fun i => ?_
  by_cases hi : (i : ℕ) = 0
  · convert hf using 1
    funext x
    simp [hi, Fin.pos i]
  · exact hc (Or.inl (funext fun x => by simp [BitVec.getLsbD_ofBool, hi]))

end Rewiring

/--
Building in stages: after building `T` from `Src`, a construction whose sources are already
available builds `T'`. The costs add, and the second stage may reuse every wire of the first.
-/
public theorem synthesis_step {Src T S' T' : Set ((Fin n → Bool) → Bool)} {a b : ℕ}
    (h₁ : Synthesis gf2Interp Src T a) (h₂ : Synthesis gf2Interp S' T' b)
    (hS : S' ⊆ Src ∪ T) : Synthesis gf2Interp Src (T ∪ T') (a + b) :=
  h₁.comp (h₂.mono hS subset_rfl le_rfl)

/-- Bitwise XOR of two words: one XOR gate per bit. -/
public theorem synth_xorWord {w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := by
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ wordBits B)
      {fun x => (A x ^^^ B x).getLsbD i} 1 := fun i => by
    simpa only [BitVec.getLsbD_xor] using
      synthesis_xor (s := wordBits A ∪ wordBits B) (Or.inl ⟨i, rfl⟩) (Or.inr ⟨i, rfl⟩)
  exact (Synthesis.family (fun i : Fin w => fun x => (A x ^^^ B x).getLsbD i)
    (fun _ => 1) hbit).mono subset_rfl subset_rfl (by simp)

/--
XOR with a constant word: one gate per bit, reading the constant's bit from `constBits`.
(Bits where the constant is `0` could be free, but the uniform bound is enough here.)
-/
public theorem synth_xorConstWord {w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := by
  have hK := wordBits_const_subset (U := wordBits A ∪ constBits n) K Set.subset_union_right
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ constBits n)
      {fun x => (A x ^^^ K).getLsbD i} 1 := fun i => by
    simpa only [BitVec.getLsbD_xor] using
      synthesis_xor (s := wordBits A ∪ constBits n) (Or.inl ⟨i, rfl⟩) (hK ⟨i, rfl⟩)
  exact (Synthesis.family (fun (i : Fin w) x => (A x ^^^ K).getLsbD i) (fun _ => 1) hbit).mono
    subset_rfl subset_rfl (by simp)

/--
One full adder in five gates: the sum bit `a ^^ (b ^^ c)` and the carry
`atLeastTwo a b c = (b && c) ^^ (a && (b ^^ c))`. The two AND terms cannot both be true, so
XOR computes their OR.
-/
theorem synth_fullAdder (a b c : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp {a, b, c}
      {fun x => a x ^^ (b x ^^ c x), fun x => Bool.atLeastTwo (a x) (b x) (c x)} 5 := by
  have h1 := synthesis_xor (s := {a, b, c}) (f := b) (g := c)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have h2 := synthesis_xor (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := a)
    (g := fun x => b x ^^ c x) (Or.inl (Or.inl rfl)) (Or.inr rfl)
  have h3 := synthesis_and (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := b) (g := c)
    (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr rfl)))
  have h4 := synthesis_and (s := {a, b, c} ∪ {fun x => b x ^^ c x}) (f := a)
    (g := fun x => b x ^^ c x) (Or.inl (Or.inl rfl)) (Or.inr rfl)
  have h5 := synthesis_xor (s := ({a, b, c} ∪ {fun x => b x ^^ c x}) ∪
      ({fun x => a x ^^ (b x ^^ c x)} ∪ {fun x => b x && c x} ∪ {fun x => a x && (b x ^^ c x)}))
    (f := fun x => b x && c x) (g := fun x => a x && (b x ^^ c x))
    (Or.inr (Or.inl (Or.inr rfl))) (Or.inr (Or.inr rfl))
  refine (h1.comp (((h2.union h3).union h4).comp h5)).mono subset_rfl ?_ (by norm_num)
  rintro f (rfl | rfl)
  · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
  · refine Or.inr (Or.inr ?_)
    funext x
    cases a x <;> cases b x <;> cases c x <;> rfl

/--
Ripple-carry addition with a carry-in bit: five gates per bit. The induction builds the low
`k` sum bits together with the carry into bit `k`, which is `BitVec.carry k`; one full adder
turns that into the next sum bit and the next carry.
-/
public theorem synth_adc {w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w) := by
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
      refine ((ih (by omega)).comp ((synth_fullAdder (fun x => (A x).getLsbD k)
        (fun x => (B x).getLsbD k) (fun x => BitVec.carry k (A x) (B x) (cin x))).mono ?hsub
          subset_rfl le_rfl)).mono subset_rfl ?htgt (by omega)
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

/-- Addition without carry-in: the adder above with the constant `false` as carry-in. -/
public theorem synth_addWord {w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n)
      (wordBits fun x => A x + B x) (5 * w) := by
  refine (synth_adc A B (fun _ => false)).mono
    (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr (Or.inl rfl))) ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, funext fun x => by simp⟩

/--
Subtraction, `a - b = a + ~b + 1`: invert `b` by XOR with all ones (`w` gates), then add with
carry-in `true` (`5w` gates).
-/
public theorem synth_subWord {w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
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

/--
Equality test: `w` XNOR gates (an XOR, then an XOR with `true`) and a chain of `w` AND gates,
three gates per bit. The AND chain is a right fold over the bit positions, seeded with `true`.
-/
public theorem synth_eqWord {w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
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
      Synthesis gf2Interp {f, g} {fun x => (fun a b : Bool => a && b) (f x) (g x)} 1 :=
    fun f g => synthesis_and (Set.mem_insert f {g}) (Set.mem_insert_of_mem f rfl)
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
