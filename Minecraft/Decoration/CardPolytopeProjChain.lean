module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/--
Reading the boolean inner product as an element of `ZMod 2` recovers the dot product
of the two bit vectors.
-/
lemma gf2InnerProduct_eq_dotProduct {m : Nat} (u v : BitVec m) :
    (if gf2InnerProduct u v then (1 : ZMod 2) else 0) = bvToVec u ⬝ᵥ bvToVec v := by
  have aux : ∀ j, (if gf2DotAux j u v then (1 : ZMod 2) else 0) =
      ∑ i ∈ Finset.range j, (if (u.getLsbD i && v.getLsbD i) then (1 : ZMod 2) else 0) := by
    intro j
    induction j with
    | zero => simp [gf2DotAux]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hxor : ∀ x p : Bool, (if (x ^^ p) = true then (1 : ZMod 2) else 0) =
          (if x = true then 1 else 0) + (if p = true then 1 else 0) := by decide
      exact hxor _ _
  unfold gf2InnerProduct
  rw [aux, ← Fin.sum_univ_eq_sum_range]
  simp only [dotProduct, bvToVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases u.getLsbD i <;> cases v.getLsbD i <;> simp

public def mkProjChain {k : Nat} : List (AffineBit k) → List (TetrahedronConstraint k)
  | f0 :: f1 :: rest => .proj f0 f1 :: mkProjChain (f1 :: rest)
  | _ => []

/--
A chain of adjacent projection constraints holds if and only if no two consecutive
affine bits evaluate to true. Forwards, the first triangle is the head of the chain
and the tail is the same statement on the remaining bits. Backwards, the pairwise
condition rebuilds that triangle and the tail.
-/
lemma satisfiesPolytope_mkProjChain_iff {k : Nat} (out : TwoOutputs) (w : BitVec k)
    (zs : List (AffineBit k)) :
    satisfiesPolytope (mkProjChain zs) out w = true ↔
      ∀ (i : Nat) (h : i + 1 < zs.length),
        ¬ ((zs[i]'(Nat.lt_of_succ_lt h)).eval out w = true ∧ (zs[i+1]'h).eval out w = true) := by
  induction zs with
  | cons a tl ih =>
    cases tl with
    | nil => simp [mkProjChain, satisfiesPolytope]
    | cons b rest =>
      simp only [mkProjChain, satisfiesPolytope, List.all_cons, Bool.and_eq_true] at ih ⊢
      rw [ih]
      constructor
      · rintro ⟨hhead, htail⟩ i h
        cases i with
        | zero =>
          cases ha : a.eval out w <;> cases hb : b.eval out w <;>
            simp_all [TetrahedronConstraint.holds, inTriangle]
        | succ j => exact htail j (by simp at h ⊢; omega)
      · intro h
        refine ⟨?_, fun j hj => h (j + 1) (by simp at hj ⊢; omega)⟩
        have h0 := h 0 (by simp)
        cases ha : a.eval out w <;> cases hb : b.eval out w <;>
          simp_all [TetrahedronConstraint.holds, inTriangle]
  | nil => simp [mkProjChain, satisfiesPolytope]

noncomputable section
open scoped Classical

/--
Boolean strings with no two consecutive `true`s are counted by a Fibonacci number.
A good string of length `n + 2` that starts with `false` is a good tail of length `n + 1`;
one that starts with `true` must continue with `false` and then a good tail of length `n`.
-/
lemma card_noAdjacentTrue_le_fib (n : Nat) :
    Fintype.card {u : Fin n → Bool // ∀ (i : Nat) (h : i + 1 < n),
      ¬ (u ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ u ⟨i + 1, h⟩ = true)} ≤ Nat.fib (n + 2) := by
  have tl : ∀ (m : Nat) (u : Fin (m + 1) → Bool),
      (∀ (i : Nat) (h : i + 1 < m + 1),
        ¬ (u ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ u ⟨i + 1, h⟩ = true)) →
      (∀ (i : Nat) (h : i + 1 < m),
        ¬ (Fin.tail u ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ Fin.tail u ⟨i + 1, h⟩ = true)) :=
    fun m u hu i h => hu (i + 1) (by omega)
  induction n using Nat.twoStepInduction with
  | zero => exact (Fintype.card_subtype_le _).trans (by simp)
  | one => exact (Fintype.card_subtype_le _).trans (by simp [Nat.fib])
  | more n ih1 ih2 =>
    let φ : {u : Fin (n + 2) → Bool // ∀ (i : Nat) (h : i + 1 < n + 2),
          ¬ (u ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ u ⟨i + 1, h⟩ = true)} →
        {u : Fin (n + 1) → Bool // ∀ (i : Nat) (h : i + 1 < n + 1),
          ¬ (u ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ u ⟨i + 1, h⟩ = true)} ⊕
        {u : Fin n → Bool // ∀ (i : Nat) (h : i + 1 < n),
          ¬ (u ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ u ⟨i + 1, h⟩ = true)} :=
      fun u => if u.1 0 = true then Sum.inr ⟨Fin.tail (Fin.tail u.1), tl _ _ (tl _ _ u.2)⟩
        else Sum.inl ⟨Fin.tail u.1, tl _ _ u.2⟩
    have hφ : Function.Injective φ := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ h
      apply Subtype.ext
      have hu1 : u 0 = true → u 1 = false := fun h0 => by
        have := hu 0 (by omega)
        cases h1 : u 1 <;> simp_all
      have hv1 : v 0 = true → v 1 = false := fun h0 => by
        have := hv 0 (by omega)
        cases h1 : v 1 <;> simp_all
      simp only [φ] at h
      funext i
      by_cases hu0 : u 0 = true <;> by_cases hv0 : v 0 = true <;> simp only [hu0, hv0] at h <;>
        simp at h
      · rcases i with ⟨_ | _ | j, hj⟩
        · exact hu0.trans hv0.symm
        · exact (hu1 hu0).trans (hv1 hv0).symm
        · exact congrFun h ⟨j, by omega⟩
      · rcases i with ⟨_ | j, hj⟩
        · simp only [Bool.not_eq_true] at hu0 hv0
          exact hu0.trans hv0.symm
        · exact congrFun h ⟨j, by omega⟩
    have hc := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_sum] at hc
    have hf : Nat.fib (n + 2 + 2) = Nat.fib (n + 2) + Nat.fib (n + 1 + 2) := Nat.fib_add_two
    omega

/--
Over `ZMod 2`, a fiber of a linear map given by `n` independent rows in `k` columns
has size `2 ^ (k - n)`, or is empty.
-/
lemma card_mulVec_fiber_le {k n : Nat} (M : Matrix (Fin n) (Fin k) (ZMod 2))
    (hM : LinearIndependent (ZMod 2) (fun i => M i)) (t : Fin n → ZMod 2) :
    Fintype.card {v : Fin k → ZMod 2 // Matrix.mulVec M v = t} ≤ 2 ^ (k - n) := by
  classical
  have hrank : M.rank = n := by
    rw [← Matrix.finrank_span_range_row]
    have hrow : M.row = fun i => M i := by funext i j; rfl
    rw [hrow, finrank_span_eq_card hM, Fintype.card_fin]
  have hker : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = k - n := by
    have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hrank, Module.finrank_fin_fun] at hdim
    omega
  have hcard : Fintype.card (LinearMap.ker M.mulVecLin) = 2 ^ (k - n) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hker, ZMod.card]
  by_cases hne : ∃ v0, Matrix.mulVec M v0 = t
  · obtain ⟨v0, hv0⟩ := hne
    rw [← hcard]
    refine Fintype.card_le_of_injective
      (fun v => (⟨v.1 - v0, ?_⟩ : LinearMap.ker M.mulVecLin)) ?_
    · simp [Matrix.mulVec_sub, v.2, hv0]
    · intro a b h
      apply Subtype.ext
      simpa using congrArg Subtype.val h
  · have : IsEmpty {v // Matrix.mulVec M v = t} := ⟨fun v => hne ⟨v.1, v.2⟩⟩
    simp

/--
Fixing the value of every affine bit in a linearly independent family leaves at most
`2 ^ (k - n)` witnesses: each prescribed value is one fiber of the guess-mask matrix.
-/
lemma card_affineBit_fiber_le {k : Nat} (ys : List (AffineBit k))
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin ys.length => bvToVec (ys[i].guessMask)))
    (out : TwoOutputs) (u : Fin ys.length → Bool) :
    Fintype.card {w : BitVec k // ∀ i : Fin ys.length, ys[i].eval out w = u i} ≤
      2 ^ (k - ys.length) := by
  let M : Matrix (Fin ys.length) (Fin k) (ZMod 2) :=
    Matrix.of fun i j => bvToVec (ys[i].guessMask) j
  let t : Fin ys.length → ZMod 2 := fun i =>
    (if u i then 1 else 0) - (if gf2InnerProduct ys[i].obsMask (packOut2 out) then 1 else 0) -
      (if ys[i].const then 1 else 0)
  have hχ : ∀ w : {w : BitVec k // ∀ i : Fin ys.length, ys[i].eval out w = u i},
      Matrix.mulVec M (bvToVec w.1) = t := by
    intro w
    funext i
    have hw := w.2 i
    have hdot := gf2InnerProduct_eq_dotProduct (ys[i].guessMask) w.1
    show bvToVec ys[i].guessMask ⬝ᵥ bvToVec w.1 = t i
    rw [← hdot]
    simp only [t, ← hw, AffineBit.eval]
    generalize gf2InnerProduct ys[i].obsMask (packOut2 out) = a
    generalize gf2InnerProduct ys[i].guessMask w.1 = b
    generalize ys[i].const = c
    revert a b c; decide
  have hinj : Function.Injective
      (fun w : {w : BitVec k // ∀ i : Fin ys.length, ys[i].eval out w = u i} =>
        (⟨bvToVec w.1, hχ w⟩ : {v : Fin k → ZMod 2 // Matrix.mulVec M v = t})) := by
    intro a b h
    apply Subtype.ext
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrFun (congrArg Subtype.val h) ⟨i, hi⟩
    simp only [bvToVec] at this
    revert this
    cases a.1.getLsbD i <;> cases b.1.getLsbD i <;> simp
  exact (Fintype.card_le_of_injective _ hinj).trans (card_mulVec_fiber_le M hind t)

public theorem card_satisfiesPolytope_projChain_le_fib {k : Nat}
    (ys : List (AffineBit k))
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin ys.length => bvToVec (ys[i].guessMask)))
    (out : TwoOutputs) :
    Fintype.card { w : BitVec k // satisfiesPolytope (mkProjChain ys) out w = true } ≤
      Nat.fib (ys.length + 2) * 2 ^ (k - ys.length) := by
  let e : BitVec k → (Fin ys.length → Bool) := fun w i => ys[i].eval out w
  have hsat : ∀ w, satisfiesPolytope (mkProjChain ys) out w = true ↔
      ∀ (i : Nat) (h : i + 1 < ys.length),
        ¬ (e w ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ e w ⟨i + 1, h⟩ = true) :=
    fun w => satisfiesPolytope_mkProjChain_iff out w ys
  rw [Fintype.card_subtype]
  set S := Finset.univ.filter (fun w => satisfiesPolytope (mkProjChain ys) out w = true) with hS
  have hfiber := Finset.card_le_mul_card_image (f := e) S (2 ^ (k - ys.length)) (by
    intro b _
    calc (S.filter (fun a => e a = b)).card
        ≤ (Finset.univ.filter (fun w => ∀ i : Fin ys.length, ys[i].eval out w = b i)).card := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_filter] at ha
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, fun i => congrFun ha.2 i⟩
      _ = Fintype.card {w // ∀ i : Fin ys.length, ys[i].eval out w = b i} :=
          (Fintype.card_subtype _).symm
      _ ≤ _ := card_affineBit_fiber_le ys hind out b)
  have hfib : (S.image e).card ≤ Nat.fib (ys.length + 2) := by
    calc (S.image e).card
        ≤ (Finset.univ.filter (fun u : Fin ys.length → Bool =>
            ∀ (i : Nat) (h : i + 1 < ys.length),
              ¬ (u ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ u ⟨i + 1, h⟩ = true))).card := by
          apply Finset.card_le_card
          intro u hu
          rw [Finset.mem_image] at hu
          obtain ⟨w, hw, rfl⟩ := hu
          rw [hS, Finset.mem_filter] at hw
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hsat w).1 hw.2⟩
      _ = Fintype.card {u : Fin ys.length → Bool // ∀ (i : Nat) (h : i + 1 < ys.length),
            ¬ (u ⟨i, Nat.lt_of_succ_lt h⟩ = true ∧ u ⟨i + 1, h⟩ = true)} :=
          (Fintype.card_subtype _).symm
      _ ≤ _ := card_noAdjacentTrue_le_fib _
  calc S.card ≤ 2 ^ (k - ys.length) * (S.image e).card := hfiber
    _ ≤ 2 ^ (k - ys.length) * Nat.fib (ys.length + 2) := Nat.mul_le_mul_left _ hfib
    _ = _ := mul_comm _ _

end
