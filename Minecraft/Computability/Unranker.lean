module

public import Batteries.Data.BitVec.Basic
import Batteries.Data.BitVec.Lemmas
public import Minecraft.Computability.Reconstructor
public import Cslib.Computability.Circuit.Simulation
import Mathlib.Tactic.Lemma

open Cslib.Circuits (Signature Interpretation Program Synthesis Wire Line)

/--
The anticheat bound, you can't smuggle complex calcs here as O(1).

You are not allowed to fuck around with calc, you are only allowed to
convert guess index to k-bit guess vector for an external algo to evaluate
-/
public abbrev UnrankerClass (Obs : Type) := ∀ (N k : Nat), (Obs → Fin N → BitVec k) → Prop

/--
Whatever 'fast' means in your rulebook, reading a loop counter in binary
has to count as free and O(1)

> Note: Without a sanity check of what is sticked to UFast, someone could
plug in a bogus rulebook where literally nothing is allowed
-/
@[expose] public def AllowsRawUnrank {Obs : Type} (UFast : UnrankerClass Obs) : Prop :=
  ∀ (k : Nat), UFast (2 ^ k) k (fun _ g => BitVec.ofFin g)

public inductive Gf2Op where
  | const (b : Bool)
  | xor
  | and

public abbrev gf2Sig : Signature where
  Op := Gf2Op
  Arity
    | .const _ => 0
    | .xor | .and => 2

@[expose] public def gf2Interp : Interpretation gf2Sig Bool
  | .const b, _ => b
  | .xor, x => x 0 ^^ x 1
  | .and, x => x 0 && x 1

public abbrev Gf2Circuit (n m : Nat) := Cslib.Circuits.Circuit gf2Sig n m

public class RawBits (α : Type) (width : outParam Nat) where
  toBits : α → BitVec width

public instance {n : Nat} : RawBits (BitVec n) n := ⟨id⟩

@[expose] public def digitWidth : List Nat → Nat
  | [] => 0
  | r :: rs => Nat.clog 2 r + digitWidth rs

public def digitBits : (rs : List Nat) → Fin rs.prod → Fin (digitWidth rs) → Bool
  | [], _ => Fin.elim0
  | r :: rs, g =>
    Fin.append (fun i => (g.val / rs.prod).testBit i) (digitBits rs (Fin.modNat (m := r) g))

public theorem digitBits_cons_castAdd (r : Nat) (rs : List Nat) (g : Fin (r :: rs).prod)
    (i : Fin (Nat.clog 2 r)) :
    digitBits (r :: rs) g (Fin.castAdd (digitWidth rs) i) = (g.val / rs.prod).testBit i :=
  Fin.append_left _ _ i

public theorem digitBits_cons_natAdd (r : Nat) (rs : List Nat) (g : Fin (r :: rs).prod)
    (j : Fin (digitWidth rs)) :
    digitBits (r :: rs) g (Fin.natAdd (Nat.clog 2 r) j) = digitBits rs (Fin.modNat (m := r) g) j :=
  Fin.append_right _ _ j

public theorem append_val_lt {m n : Nat} {α : Type} (u : Fin m → α) (v : Fin n → α) (i : Nat)
    (h : i < m + n) (hi : i < m) : Fin.append u v ⟨i, h⟩ = u ⟨i, hi⟩ :=
  Fin.append_left u v ⟨i, hi⟩

public theorem append_val_ge {m n : Nat} {α : Type} (u : Fin m → α) (v : Fin n → α) (i : Nat)
    (h : i < m + n) (hi : m ≤ i) : Fin.append u v ⟨i, h⟩ = v ⟨i - m, by omega⟩ := by
  have := Fin.append_right u v ⟨i - m, by omega⟩
  simp only [Fin.natAdd_mk, Nat.add_sub_cancel' hi] at this
  exact this

@[expose] public def inputWires {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) : Fin (w + digitWidth rs) → Bool :=
  Fin.append (fun i => (RawBits.toBits o).getLsbD i) (digitBits rs g)

public theorem inputWires_castAdd {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) (i : Fin w) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = (RawBits.toBits o).getLsbD i.val :=
  Fin.append_left _ _ i

public theorem inputWires_natAdd {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) (j : Fin (digitWidth rs)) :
    inputWires rs o g (Fin.natAdd w j) = digitBits rs g j :=
  Fin.append_right _ _ j

public theorem digitBits_singleton (r : Nat) (g : Fin [r].prod) (j : Fin (digitWidth [r])) :
    digitBits [r] g j = g.val.testBit j := by
  change Fin.append _ Fin.elim0 j = _
  rw [Fin.append_elim0]
  simp [digitWidth]

@[expose] public def ConcreteUFast (Obs : Type) {w : Nat} [RawBits Obs w] (maxGates : Nat) :
    UnrankerClass Obs :=
  fun N k f => ∃ (rs : List Nat) (h : rs.prod = N) (c : Gf2Circuit (w + digitWidth rs) k),
    c.size ≤ maxGates ∧ ∀ o g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs o g)) = f o (g.cast h)

public theorem ConcreteUFast.mono {Obs : Type} {w : Nat} [RawBits Obs w] {G G' N k : Nat}
    {f : Obs → Fin N → BitVec k} (hG : G ≤ G') :
    ConcreteUFast Obs G N k f → ConcreteUFast Obs G' N k f
  | ⟨rs, h, c, hc, he⟩ => ⟨rs, h, c, hc.trans hG, he⟩

@[expose] public def CircuitDecoder (State Obs : Type) {wObs wState : Nat} [RawBits Obs wObs]
    [RawBits State wState] (maxGates : Nat) : perGuessCostClass State Obs :=
  fun N decode => Function.Injective (RawBits.toBits : State → BitVec wState) ∧
    ConcreteUFast Obs maxGates N wState fun o g => RawBits.toBits (decode o g)

public theorem circuitDecoder_bitVec_iff {Obs : Type} {wObs k G N : Nat} [RawBits Obs wObs]
    {decode : Obs → Fin N → BitVec k} :
    CircuitDecoder (BitVec k) Obs G N decode ↔ ConcreteUFast Obs G N k decode :=
  ⟨And.right, fun h => ⟨Function.injective_id, h⟩⟩

@[expose] public def ConcreteCostClass {Obs : Type} {w : Nat} [RawBits Obs w]
    (UFast : UnrankerClass Obs) (maxGates : Nat) : Prop :=
  AllowsRawUnrank UFast ∧
  ∀ (N k : Nat) (f : Obs → Fin N → BitVec k), UFast N k f → ConcreteUFast Obs maxGates N k f

theorem allowsRawUnrank_concreteUFast {Obs : Type} {w : Nat} [RawBits Obs w] (maxGates : Nat) :
    AllowsRawUnrank (ConcreteUFast Obs maxGates) := fun k => by
  have hw : digitWidth [2 ^ k] = k := by simp [digitWidth, Nat.clog_pow]
  refine ⟨[2 ^ k], by simp,
    Cslib.Circuits.Circuit.wiring _ fun i => Fin.natAdd w (i.cast hw.symm),
    Nat.zero_le _, fun o g => ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofFnLE, hi, ↓reduceDIte,
    Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply, inputWires_natAdd,
    digitBits_singleton]
  rfl

public theorem exists_concreteCostClass (Obs : Type) {w : Nat} [RawBits Obs w] (maxGates : Nat) :
    ∃ UFast : UnrankerClass Obs, ConcreteCostClass UFast maxGates :=
  ⟨ConcreteUFast Obs maxGates, allowsRawUnrank_concreteUFast maxGates, fun _ _ _ h => h⟩

variable {State Obs : Type}

public structure VerifiedUnranker (f : State → Obs) {k : Nat} (witness : State → BitVec k)
    (N : Nat) where
  valid         : Obs → BitVec k → Prop
  unrank        : Obs → Fin N → BitVec k
  witness_valid : ∀ s : State, valid (f s) (witness s)
  unrank_surj   : ∀ (out : Obs) (w : BitVec k),
                    valid out w → ∃ g : Fin N, unrank out g = w

/-! ### Word-level GF(2) synthesis -/

@[expose] public def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i

@[expose] public def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

@[expose] public def xorConstInto {m : Nat} (b : Bool) (k : Fin m) : Gf2Circuit m m :=
  ⟨.gate (.gate .empty ⟨.const b, Fin.elim0⟩)
    ⟨.xor, fun idx => if idx.val = 0 then .gate 0 else .input k⟩,
   fun j => if j = k then .gate 1 else .input j⟩

public theorem eval_xorConstInto {m : Nat} (b : Bool) (k : Fin m) (x : Fin m → Bool) :
    (xorConstInto b k).eval gf2Interp x = Function.update x k (b ^^ x k) := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp only [xorConstInto, Cslib.Circuits.Circuit.eval, Program.trace, Function.comp_apply,
      ↓reduceIte, Function.update_self]
    rfl
  · simp [xorConstInto, Cslib.Circuits.Circuit.eval, Program.trace, hj]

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

public theorem synth_step {n : ℕ} {Src S' T T' : Set ((Fin n → Bool) → Bool)} {a b : ℕ}
    (h₁ : Synthesis gf2Interp Src T a) (h₂ : Synthesis gf2Interp S' T' b) (hS : S' ⊆ Src ∪ T) :
    Synthesis gf2Interp Src (T ∪ T') (a + b) :=
  Synthesis.comp h₁ (h₂.mono hS subset_rfl le_rfl)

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

/-! ### Proof-only LUT compilation to GF(2) circuits -/

theorem Cslib.Circuits.Program.cost_append {σ : Signature} {n k g₁ g₂ : Nat}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (c : σ.Op → Nat) :
    (p.append feed q).cost c = p.cost c + q.cost c := by
  induction q with
  | empty => rfl
  | gate q line ih =>
    simp only [Program.append, Program.cost_gate, Cslib.Circuits.Line.mapWires_op, ih]
    omega

public theorem Cslib.Circuits.Circuit.cost_comp {σ : Signature} {n m p : Nat}
    (d : Cslib.Circuits.Circuit σ m p) (c : Cslib.Circuits.Circuit σ n m) (w : σ.Op → Nat) :
    (d.comp c).program.cost w = c.program.cost w + d.program.cost w :=
  Program.cost_append c.program c.outputs d.program w

public theorem Cslib.Circuits.Program.cost_mapInputs {σ : Signature} {n n' g : Nat}
    (f : Fin n → Fin n') (p : Program σ n g) (c : σ.Op → Nat) :
    (p.mapInputs f).cost c = p.cost c := by
  induction p with
  | empty => rfl
  | gate p l ih => simp only [Program.mapInputs_gate, Program.cost_gate, ih]; rfl

public theorem Cslib.Circuits.Circuit.cost_wiring {σ : Signature} {n m : Nat}
    (select : Fin m → Fin n) (w : σ.Op → Nat) :
    (Cslib.Circuits.Circuit.wiring σ select).program.cost w = 0 := rfl

public theorem Cslib.Circuits.Circuit.cost_append {σ : Signature} {n m p : Nat}
    (c : Cslib.Circuits.Circuit σ n m) (d : Cslib.Circuits.Circuit σ n p) (w : σ.Op → Nat) :
    (c.append d).program.cost w = c.program.cost w + d.program.cost w :=
  Program.cost_append c.program _ d.program w

theorem ofBits_eq_init_add_last {w : Nat} (x : Fin (w + 1) → Bool) :
    Nat.ofBits x = Nat.ofBits (Fin.init x) + 2 ^ w * (x (Fin.last w)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm (Nat.ofBits _), Nat.testBit_two_pow_mul_add _ (Nat.ofBits_lt_two_pow _),
    Nat.testBit_ofBits, Nat.testBit_ofBits]
  rcases Nat.lt_trichotomy i w with hi | rfl | hi
  · simp [hi, show i < w + 1 by omega, Fin.init]
  · simp
    exact (by decide : ∀ b : Bool, b = decide (b.toNat % 2 = 1)) _
  · have hb : (x (Fin.last w)).toNat < 2 ^ (i - w) :=
      lt_of_lt_of_le (Bool.toNat_lt _) (Nat.le_self_pow (by omega) 2)
    simp [show ¬ i < w by omega, show ¬ i < w + 1 by omega, Nat.testBit_lt_two_pow hb]

public inductive AffineLUTOp where
  | gate (op : Gf2Op)
  | lut (w : Nat) (table : BitVec (2 ^ w))

public abbrev affineLUTSig : Signature where
  Op := AffineLUTOp
  Arity
    | .gate op => gf2Sig.Arity op
    | .lut w _ => w

@[expose] public def affineLUTInterp : Interpretation affineLUTSig Bool
  | .gate op, x => gf2Interp op x
  | .lut _ t, x => t.getLsbD (Nat.ofBits x)

public abbrev LUTCircuit (n m : Nat) := Cslib.Circuits.Circuit affineLUTSig n m

@[expose] public def lutCost : {w : Nat} → BitVec (2 ^ w) → Nat
  | 0, _ => 1
  | w + 1, t =>
    let lo := t.extractLsb' 0 (2 ^ w)
    let hi := t.extractLsb' (2 ^ w) (2 ^ w)
    if lo = hi then lutCost lo
    else if lo = 0 ∧ hi = BitVec.allOnes _ then 0
    else if hi = ~~~lo then lutCost lo + 1
    else if lo = 0 then lutCost hi + 1
    else if hi = 0 then lutCost lo + 2
    else lutCost lo + lutCost hi + 3

theorem getLsbD_ofBits_succ {w : Nat} (t : BitVec (2 ^ (w + 1))) (x : Fin (w + 1) → Bool) :
    t.getLsbD (Nat.ofBits x) =
      if x (Fin.last w) then (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits (Fin.init x))
      else (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (Fin.init x)) := by
  have h := Nat.ofBits_lt_two_pow (Fin.init x)
  cases hx : x (Fin.last w) <;> simp [ofBits_eq_init_add_last, hx, h, Nat.add_comm]

section LUTSynthesisCombinators
variable {n c c₀ c₁ : Nat} {s : Set ((Fin n → Bool) → Bool)}
variable {f f₀ f₁ top : (Fin n → Bool) → Bool}

theorem synthesis_const (b : Bool) :
    Synthesis gf2Interp s {fun _ => b} 1 := by
  have h := Synthesis.gate (I := gf2Interp) (s := s) (Gf2Op.const b) Fin.elim0 (fun i => i.elim0)
  simpa [gf2Interp] using h

theorem synthesis_mux_xor (htop : top ∈ s) (hf : Synthesis gf2Interp s {f} c) :
    Synthesis gf2Interp s {fun x => if top x then !f x else f x} (c + 1) := by
  have heq : (fun x => if top x then !f x else f x) = fun x => f x ^^ top x := by
    funext x; cases top x <;> simp
  rw [heq]
  exact hf.trans (synth_xor_mem (f := f) (g := top) (by simp) (by simp [htop]))

theorem synthesis_mux_and (htop : top ∈ s) (hf : Synthesis gf2Interp s {f} c) :
    Synthesis gf2Interp s {fun x => if top x then f x else false} (c + 1) := by
  have heq : (fun x => if top x then f x else false) = fun x => top x && f x := by
    funext x; cases top x <;> simp
  rw [heq]
  exact hf.trans (synth_and_mem (f := top) (g := f) (by simp [htop]) (by simp))

theorem synthesis_mux_andNot (htop : top ∈ s) (hf : Synthesis gf2Interp s {f} c) :
    Synthesis gf2Interp s {fun x => if top x then false else f x} (c + 2) := by
  have heq : (fun x => if top x then false else f x) = fun x => f x ^^ (top x && f x) := by
    funext x; cases top x <;> simp
  rw [heq]
  exact hf.trans ((synth_and_mem (f := top) (g := f) (by simp [htop]) (by simp)).trans
    (synth_xor_mem (f := f) (g := fun x => top x && f x) (by simp) (by simp)))

theorem synthesis_mux (htop : top ∈ s)
    (h₀ : Synthesis gf2Interp s {f₀} c₀) (h₁ : Synthesis gf2Interp s {f₁} c₁) :
    Synthesis gf2Interp s {fun x => if top x then f₁ x else f₀ x} (c₀ + c₁ + 3) := by
  have heq : (fun x => if top x then f₁ x else f₀ x) =
      fun x => f₀ x ^^ (top x && (f₀ x ^^ f₁ x)) := by
    funext x; cases top x <;> cases f₀ x <;> simp
  rw [heq]
  exact ((h₀.union h₁).trans
    ((synth_xor_mem (f := f₀) (g := f₁) (by simp) (by simp)).trans
    ((synth_and_mem (f := top) (g := fun x => f₀ x ^^ f₁ x) (by simp [htop]) (by simp)).trans
    (synth_xor_mem (f := f₀) (g := fun x => top x && (f₀ x ^^ f₁ x)) (by simp) (by simp))))).mono
    subset_rfl subset_rfl (by omega)

end LUTSynthesisCombinators

theorem synthesis_lut : ∀ {w n : Nat} (t : BitVec (2 ^ w)) (select : Fin w → Fin n),
    Synthesis gf2Interp (Cslib.Circuits.inputs n) {fun x => t.getLsbD (Nat.ofBits (x ∘ select))}
      (lutCost t)
  | 0, _, t, select => by
    have h0 : (fun x => t.getLsbD (Nat.ofBits (x ∘ select))) = fun _ => t.getLsbD 0 := rfl
    rw [h0, lutCost]
    exact synthesis_const (t.getLsbD 0)
  | w + 1, n, t, select => by
    let rest := select ∘ Fin.castSucc
    let top : (Fin n → Bool) → Bool := fun x => x (select (Fin.last w))
    have htop : top ∈ Cslib.Circuits.inputs n := ⟨_, rfl⟩
    have h₀ := synthesis_lut (t.extractLsb' 0 (2 ^ w)) rest
    have h₁ := synthesis_lut (t.extractLsb' (2 ^ w) (2 ^ w)) rest
    have hsplit : (fun x => t.getLsbD (Nat.ofBits (x ∘ select))) =
        fun x => if top x then (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))
                 else (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest)) :=
      funext fun x => getLsbD_ofBits_succ t (x ∘ select)
    rw [hsplit, lutCost]
    dsimp only
    split_ifs with hconst hproj hxor hand handNot
    · simp only [← hconst, ite_self]
      exact h₀
    · have h0 : (fun x => if top x then (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))
          else (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))) = top := by
        funext x; simp [hproj.1, hproj.2, Nat.ofBits_lt_two_pow]
      rw [h0]
      exact Synthesis.of_mem htop
    · have hnot : (fun x => if top x then (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))
          else (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))) =
        fun x => if top x then !((t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest)))
                 else (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest)) := by
        funext x; simp [hxor, Nat.ofBits_lt_two_pow]
      rw [hnot]
      exact synthesis_mux_xor htop h₀
    · have hzero : (fun x => if top x then (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))
          else (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))) =
        fun x => if top x then (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest)) else false := by
        funext x; simp [hand]
      rw [hzero]
      exact synthesis_mux_and htop h₁
    · have hzero : (fun x => if top x then (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))
          else (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest))) =
        fun x => if top x then false else (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits (x ∘ rest)) := by
        funext x; simp [handNot]
      rw [hzero]
      exact synthesis_mux_andNot htop h₀
    · exact synthesis_mux htop h₀ h₁

@[expose] public def affineLUTCost : AffineLUTOp → Nat
  | .gate _ => 1
  | .lut _ t => lutCost t

theorem gf2_simulatesWithCost :
    gf2Interp.SimulatesWithCost affineLUTInterp affineLUTCost
  | .gate op => ⟨⟨.gate .empty ⟨op, Wire.input⟩, fun _ => .gate 0⟩, fun _ => rfl, le_rfl⟩
  | .lut _ t => (synthesis_lut t id).exists_circuit

theorem LUTCircuit.exists_gf2 {n m : Nat} (c : LUTCircuit n m) :
    ∃ d : Gf2Circuit n m, d.eval gf2Interp = c.eval affineLUTInterp ∧
      d.size ≤ c.program.cost affineLUTCost :=
  c.exists_simulationWithCost affineLUTCost gf2_simulatesWithCost

/-- Compile any `LUTCircuit` unranker into a `ConcreteUFast` GF(2) circuit of size at most its
`affineLUTCost`. -/
public theorem concreteUFast_of_lut {Obs : Type} {w : Nat} [RawBits Obs w] {G N k : Nat}
    {f : Obs → Fin N → BitVec k}
    (rs : List Nat) (h : rs.prod = N) (c : LUTCircuit (w + digitWidth rs) k)
    (hcost : c.program.cost affineLUTCost ≤ G)
    (heval : ∀ o g, BitVec.ofFnLE (c.eval affineLUTInterp (inputWires rs o g)) = f o (g.cast h)) :
    ConcreteUFast Obs G N k f := by
  obtain ⟨d, hd, hsize⟩ := c.exists_gf2
  exact ⟨rs, h, d, hsize.trans hcost, fun o g => by rw [hd]; exact heval o g⟩

public def lutLayer {n w : Nat} :
    (k : Nat) → (Fin k → Fin w → Fin n) → (Fin k → BitVec (2 ^ w)) → LUTCircuit n k
  | 0, _, _ => Cslib.Circuits.Circuit.wiring _ Fin.elim0
  | k + 1, sel, T =>
    (lutLayer k (fun j => sel j.castSucc) fun j => T j.castSucc).append
      ⟨.gate .empty ⟨.lut w (T (Fin.last k)), fun a => .input (sel (Fin.last k) a)⟩, fun _ => .gate 0⟩

public theorem eval_lutLayer {n w : Nat} :
    ∀ (k : Nat) (sel : Fin k → Fin w → Fin n) (T : Fin k → BitVec (2 ^ w))
      (x : Fin n → Bool) (j : Fin k),
      (lutLayer k sel T).eval affineLUTInterp x j = (T j).getLsbD (Nat.ofBits (x ∘ sel j))
  | 0, _, _, _, j => j.elim0
  | k + 1, sel, T, x, j => by
    rw [lutLayer, Cslib.Circuits.Circuit.eval_append]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact Fin.append_right _ _ (0 : Fin 1)
    · refine (Fin.append_left _ _ i).trans ?_
      exact eval_lutLayer k _ _ x i

lemma sum_map_finRange_succ {k : Nat} (f : Fin (k + 1) → Nat) :
    ((List.finRange (k + 1)).map f).sum =
      ((List.finRange k).map fun j => f j.castSucc).sum + f (Fin.last k) := by
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.sum_append]
  simp [Function.comp_def]

public theorem cost_lutLayer_eq {n w : Nat} :
    ∀ (k : Nat) (sel : Fin k → Fin w → Fin n) (T : Fin k → BitVec (2 ^ w)),
      (lutLayer k sel T).program.cost affineLUTCost =
        ((List.finRange k).map fun j => lutCost (T j)).sum
  | 0, _, _ => by
    rw [lutLayer, Cslib.Circuits.Circuit.cost_wiring]
    simp
  | k + 1, sel, T => by
    rw [lutLayer, Cslib.Circuits.Circuit.cost_append, cost_lutLayer_eq, sum_map_finRange_succ]
    simp [affineLUTCost]

lemma ofBits_testBit_of_lt {w i : Nat} (hi : i < 2 ^ w) :
    Nat.ofBits (fun a : Fin w => i.testBit a.val) = i := by
  rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt hi]

lemma eq_of_getLsbD_ofBits {w : Nat} {t u : BitVec (2 ^ w)}
    (h : ∀ x : Fin w → Bool, t.getLsbD (Nat.ofBits x) = u.getLsbD (Nat.ofBits x)) : t = u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hx := h fun a : Fin w => i.testBit a.val
  rwa [ofBits_testBit_of_lt hi] at hx

lemma ofBits_snoc {w : Nat} (x : Fin w → Bool) (b : Bool) :
    Nat.ofBits (Fin.snoc (α := fun _ => Bool) x b) =
      Nat.ofBits x + 2 ^ w * b.toNat := by
  simp [ofBits_eq_init_add_last, Fin.init_snoc, Fin.snoc_last]

lemma getLsbD_lutLo_ofBits {w : Nat} (t : BitVec (2 ^ (w + 1))) (x : Fin w → Bool) :
    (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits x) =
      t.getLsbD (Nat.ofBits (Fin.snoc (α := fun _ => Bool) x false)) := by
  have h := getLsbD_ofBits_succ t (Fin.snoc (α := fun _ => Bool) x false)
  simpa [Fin.snoc_last, Fin.init_snoc, ofBits_snoc] using h.symm

lemma getLsbD_lutHi_ofBits {w : Nat} (t : BitVec (2 ^ (w + 1))) (x : Fin w → Bool) :
    (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits x) =
      t.getLsbD (Nat.ofBits (Fin.snoc (α := fun _ => Bool) x true)) := by
  have h := getLsbD_ofBits_succ t (Fin.snoc (α := fun _ => Bool) x true)
  simpa [Fin.snoc_last, Fin.init_snoc, ofBits_snoc] using h.symm

lemma lutCost_allOnes : ∀ w : Nat, lutCost (BitVec.allOnes (2 ^ w)) = 1
  | 0 => by simp [lutCost.eq_1]
  | w + 1 => by
    have hlo : (BitVec.allOnes (2 ^ (w + 1))).extractLsb' 0 (2 ^ w) = BitVec.allOnes (2 ^ w) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi' : i < 2 ^ (w + 1) :=
        Nat.lt_trans hi (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w))
      simp [hi, hi']
    have hhi : (BitVec.allOnes (2 ^ (w + 1))).extractLsb' (2 ^ w) (2 ^ w) = BitVec.allOnes (2 ^ w) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hlt : 2 ^ w + i < 2 ^ (w + 1) := by
        rw [Nat.pow_succ]
        omega
      simp [hi, hlt]
    rw [lutCost.eq_2]
    dsimp only
    rw [hlo, hhi]
    simp [lutCost_allOnes w]

public theorem lutCost_eq_zero_of_proj {w : Nat} (t : BitVec (2 ^ w)) (i : Fin w)
    (ht : ∀ x : Fin w → Bool, t.getLsbD (Nat.ofBits x) = x i) : lutCost t = 0 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    rw [lutCost.eq_2]
    dsimp only
    by_cases hi : i = Fin.last w
    · subst hi
      have hlo : t.extractLsb' 0 (2 ^ w) = 0 := by
        apply eq_of_getLsbD_ofBits
        intro x
        rw [getLsbD_lutLo_ofBits, ht]
        simp [Fin.snoc_last]
      have hhi : t.extractLsb' (2 ^ w) (2 ^ w) = BitVec.allOnes _ := by
        apply eq_of_getLsbD_ofBits
        intro x
        rw [getLsbD_lutHi_ofBits, ht]
        simp [Fin.snoc_last, Nat.ofBits_lt_two_pow x]
      simp [hlo, hhi]
    · have hne : i.val ≠ w := fun h => hi (Fin.eq_of_val_eq h)
      have hlt : i.val < w := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne
      let j : Fin w := ⟨i.val, hlt⟩
      have ij : i = Fin.castSucc j := Fin.eq_of_val_eq rfl
      have hlo : ∀ x, (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits x) = x j := by
        intro x
        rw [getLsbD_lutLo_ofBits, ht, ij, Fin.snoc_castSucc]
      have hhi : ∀ x, (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits x) = x j := by
        intro x
        rw [getLsbD_lutHi_ofBits, ht, ij, Fin.snoc_castSucc]
      have heq : t.extractLsb' 0 (2 ^ w) = t.extractLsb' (2 ^ w) (2 ^ w) :=
        eq_of_getLsbD_ofBits fun x => (hlo x).trans (hhi x).symm
      simp [← heq]
      exact ih (t.extractLsb' 0 (2 ^ w)) j hlo

public theorem lutCost_eq_two_of_not_proj {w : Nat} (t : BitVec (2 ^ w)) (i : Fin w)
    (ht : ∀ x : Fin w → Bool, t.getLsbD (Nat.ofBits x) = !x i) : lutCost t = 2 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    rw [lutCost.eq_2]
    dsimp only
    by_cases hi : i = Fin.last w
    · subst hi
      have hlo : t.extractLsb' 0 (2 ^ w) = BitVec.allOnes _ := by
        apply eq_of_getLsbD_ofBits
        intro x
        rw [getLsbD_lutLo_ofBits, ht]
        simp [Fin.snoc_last, Nat.ofBits_lt_two_pow x]
      have hhi : t.extractLsb' (2 ^ w) (2 ^ w) = 0 := by
        apply eq_of_getLsbD_ofBits
        intro x
        rw [getLsbD_lutHi_ofBits, ht]
        simp [Fin.snoc_last]
      have hxor : t.extractLsb' (2 ^ w) (2 ^ w) = ~~~(t.extractLsb' 0 (2 ^ w)) := by
        rw [hlo, hhi]
        simp
      simp [hxor, hlo, lutCost_allOnes]
    · have hne : i.val ≠ w := fun h => hi (Fin.eq_of_val_eq h)
      have hlt : i.val < w := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne
      let j : Fin w := ⟨i.val, hlt⟩
      have ij : i = Fin.castSucc j := Fin.eq_of_val_eq rfl
      have hlo : ∀ x, (t.extractLsb' 0 (2 ^ w)).getLsbD (Nat.ofBits x) = !x j := by
        intro x
        rw [getLsbD_lutLo_ofBits, ht, ij, Fin.snoc_castSucc]
      have hhi : ∀ x, (t.extractLsb' (2 ^ w) (2 ^ w)).getLsbD (Nat.ofBits x) = !x j := by
        intro x
        rw [getLsbD_lutHi_ofBits, ht, ij, Fin.snoc_castSucc]
      have heq : t.extractLsb' 0 (2 ^ w) = t.extractLsb' (2 ^ w) (2 ^ w) :=
        eq_of_getLsbD_ofBits fun x => (hlo x).trans (hhi x).symm
      simp [← heq]
      exact ih (t.extractLsb' 0 (2 ^ w)) j hlo
