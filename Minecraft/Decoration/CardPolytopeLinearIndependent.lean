module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

import Mathlib.Data.BitVec
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

public def constraintGuessVecs {k : Nat} : List (TetrahedronConstraint k) → List (Fin k → ZMod 2)
  | [] => []
  | .full f0 f1 f2 :: rest =>
      bvToVec f0.guessMask :: bvToVec f1.guessMask :: bvToVec f2.guessMask ::
        constraintGuessVecs rest
  | .proj f0 f1 :: rest =>
      bvToVec f0.guessMask :: bvToVec f1.guessMask :: constraintGuessVecs rest

public def countFull {k : Nat} (cs : List (TetrahedronConstraint k)) : Nat :=
  cs.countP fun | .full _ _ _ => true | .proj _ _ => false

public def countProj {k : Nat} (cs : List (TetrahedronConstraint k)) : Nat :=
  cs.countP fun | .full _ _ _ => false | .proj _ _ => true


-- holy, shitty, long AI proof
public theorem card_satisfiesPolytope_of_linearIndependent {k : Nat}
    (cs : List (TetrahedronConstraint k))
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin (constraintGuessVecs cs).length => (constraintGuessVecs cs)[i]))
    (out : TwoOutputs) :
    Fintype.card { w : BitVec k // satisfiesPolytope cs out w = true } ≤
      4 ^ countFull cs * 3 ^ countProj cs * 2 ^ (k - 3 * countFull cs - 2 * countProj cs) :=
by

  have hdotAux : ∀ (a b : BitVec k) (n : Nat),
      (if gf2DotAux n a b then 1 else 0 : ZMod 2) =
        ∑ i ∈ Finset.range n,
          (if a.getLsbD i then 1 else 0 : ZMod 2) * (if b.getLsbD i then 1 else 0) := by
    intro a b n
    induction n with
    | zero => simp [gf2DotAux]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [gf2DotAux]
      exact (by decide : ∀ x y z : Bool, (if (x ^^ (y && z)) = true then (1 : ZMod 2) else 0) =
        (if x = true then 1 else 0) + (if y = true then 1 else 0) * (if z = true then 1 else 0))
        _ _ _
  have hdict : ∀ a b : BitVec k,
      (if gf2InnerProduct a b then 1 else 0 : ZMod 2) = bvToVec a ⬝ᵥ bvToVec b := by
    intro a b
    rw [gf2InnerProduct, hdotAux, dotProduct]
    exact (Fin.sum_univ_eq_sum_range (fun i =>
      (if a.getLsbD i then 1 else 0 : ZMod 2) * (if b.getLsbD i then 1 else 0)) k).symm
  have hdict_eq : ∀ (a b : BitVec k) (c : Bool),
      bvToVec a ⬝ᵥ bvToVec b = (if c then 1 else 0) → gf2InnerProduct a b = c := by
    intro a b c h
    rw [← hdict] at h
    cases hab : gf2InnerProduct a b <;> cases c <;> simp_all

  have hcommAux : ∀ (a b : BitVec k) (n : Nat), gf2DotAux n a b = gf2DotAux n b a := by
    intro a b n
    induction n with
    | zero => rfl
    | succ n ih => simp only [gf2DotAux, ih, Bool.and_comm]
  have heval_xor : ∀ (f : AffineBit k) (w u : BitVec k),
      f.eval out (w ^^^ u) = (f.eval out w ^^ gf2InnerProduct f.guessMask u) := by
    intro f w u
    have hx : gf2InnerProduct f.guessMask (w ^^^ u) =
        (gf2InnerProduct f.guessMask w ^^ gf2InnerProduct f.guessMask u) := by
      simp only [gf2InnerProduct] at *
      rw [hcommAux f.guessMask (w ^^^ u), ← gf2InnerProduct, gf2Dot_xor, gf2InnerProduct,
        gf2InnerProduct, hcommAux w, hcommAux u]
    unfold AffineBit.eval
    rw [hx]
    cases gf2InnerProduct f.obsMask (packOut2 out) <;> cases gf2InnerProduct f.guessMask w <;>
      cases gf2InnerProduct f.guessMask u <;> cases f.const <;> rfl

  have hinv : ∀ (rest : List (TetrahedronConstraint k)) (u : BitVec k),
      (∀ g ∈ constraintGuessVecs rest, g ⬝ᵥ bvToVec u = 0) →
      ∀ w, satisfiesPolytope rest out (w ^^^ u) = satisfiesPolytope rest out w := by
    intro rest u
    induction rest with
    | nil => intro _ w; rfl
    | cons c rest ih =>
      intro h w
      have hf : ∀ f : AffineBit k, bvToVec f.guessMask ∈ constraintGuessVecs (c :: rest) →
          f.eval out (w ^^^ u) = f.eval out w := by
        intro f hf
        rw [heval_xor, hdict_eq f.guessMask u false (by simpa using h _ hf)]
        simp
      have h' : ∀ g ∈ constraintGuessVecs rest, g ⬝ᵥ bvToVec u = 0 := by
        intro g hg
        apply h g
        cases c <;> simp [constraintGuessVecs, hg]
      have ihw := ih h' w
      simp only [satisfiesPolytope, List.all_cons] at ihw ⊢
      rw [ihw]
      cases c with
      | full f0 f1 f2 =>
        simp only [TetrahedronConstraint.holds]
        rw [hf f0 (by simp [constraintGuessVecs]), hf f1 (by simp [constraintGuessVecs]),
          hf f2 (by simp [constraintGuessVecs])]
      | proj f0 f1 =>
        simp only [TetrahedronConstraint.holds]
        rw [hf f0 (by simp [constraintGuessVecs]), hf f1 (by simp [constraintGuessVecs])]

  have hcardBV : Fintype.card (BitVec k) = 2 ^ k := by
    rw [Fintype.card_congr BitVec.equivFin.toEquiv]; simp
  have hbv_surj : Function.Surjective (bvToVec : BitVec k → Fin k → ZMod 2) := by
    have hinj : Function.Injective (bvToVec : BitVec k → Fin k → ZMod 2) := by
      intro a b hab
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have := congrFun hab ⟨i, hi⟩
      simp only [bvToVec] at this
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcardBV]⟩).2

  have hlen_le : (constraintGuessVecs cs).length ≤ k := by
    have := hind.fintype_card_le_finrank
    simpa using this
  have hsurj0 : ∀ y : ℕ → ZMod 2, ∃ u : BitVec k, ∀ i (h : i < (constraintGuessVecs cs).length),
      (constraintGuessVecs cs)[i] ⬝ᵥ bvToVec u = y i := by
    intro y
    let M : Matrix (Fin (constraintGuessVecs cs).length) (Fin k) (ZMod 2) :=
      Matrix.of fun i j => (constraintGuessVecs cs)[i] j
    have hrank : M.rank = (constraintGuessVecs cs).length := by
      rw [← Matrix.finrank_span_range_row]
      have hrow : M.row = fun i : Fin (constraintGuessVecs cs).length => (constraintGuessVecs cs)[i] :=
        rfl
      rw [hrow, finrank_span_eq_card hind, Fintype.card_fin]
    have htop : LinearMap.range M.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Matrix.finrank_range_mulVecLin,
        hrank]
    obtain ⟨v, hv⟩ : ∃ v, M.mulVecLin v = fun i : Fin (constraintGuessVecs cs).length => y i := by
      rw [← LinearMap.mem_range, htop]; trivial
    obtain ⟨u, rfl⟩ := hbv_surj v
    refine ⟨u, fun i h => ?_⟩
    have := congrFun hv ⟨i, h⟩
    simpa [M, Matrix.mulVec] using this

  have horbit : ∀ (m : Nat) (e : BitVec k → Fin m → Bool) (Q : BitVec k → Bool)
      (good : (Fin m → Bool) → Bool),
      (∀ p : Fin m → Bool, ∃ u : BitVec k,
        (∀ w, e (w ^^^ u) = fun j => (e w j ^^ p j)) ∧ ∀ w, Q (w ^^^ u) = Q w) →
      (Finset.univ.filter fun w => Q w = true ∧ good (e w) = true).card * 2 ^ m =
        (Finset.univ.filter fun p => good p = true).card *
          (Finset.univ.filter fun w => Q w = true).card := by
    intro m e Q good htr
    have hCcard : ∀ p, (Finset.univ.filter fun w => Q w = true ∧ e w = p).card =
        (Finset.univ.filter fun w => Q w = true ∧ e w = fun _ => false).card := by
      intro p
      obtain ⟨u, he, hQ⟩ := htr p
      have hxx : ∀ w, w ^^^ u ^^^ u = w := fun w => by
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      symm
      apply Finset.card_nbij' (fun w => w ^^^ u) (fun w => w ^^^ u)
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
        refine ⟨by rw [hQ]; exact hw.1, ?_⟩
        rw [he, hw.2]; funext j; simp
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
        refine ⟨by rw [hQ]; exact hw.1, ?_⟩
        rw [he, hw.2]; funext j; simp
      · intro w _; exact hxx w
      · intro w _; exact hxx w
    have hQcard : (Finset.univ.filter fun w => Q w = true).card =
        2 ^ m * (Finset.univ.filter fun w => Q w = true ∧ e w = fun _ => false).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := e) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
      rw [Finset.sum_congr rfl fun p _ => by rw [Finset.filter_filter, hCcard p]]
      simp
    have hgood : (Finset.univ.filter fun w => Q w = true ∧ good (e w) = true).card =
        (Finset.univ.filter fun p => good p = true).card *
          (Finset.univ.filter fun w => Q w = true ∧ e w = fun _ => false).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := e) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
      rw [Finset.card_eq_sum_ones (Finset.univ.filter _), Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.filter_filter]
      split_ifs with hp
      · rw [one_mul, ← hCcard p]
        congr 1
        apply Finset.filter_congr
        intro w _
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hp⟩, h3⟩
      · rw [zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro w _ ⟨⟨_, h2⟩, h3⟩
        exact hp (h3 ▸ h2)
    rw [hgood, hQcard]; ring

  have hlenEq : ∀ cs : List (TetrahedronConstraint k),
      (constraintGuessVecs cs).length = 3 * countFull cs + 2 * countProj cs := by
    intro cs
    induction cs with
    | nil => simp [constraintGuessVecs, countFull, countProj]
    | cons c rest ih =>
      cases c <;> simp [constraintGuessVecs, countFull, countProj] at ih ⊢ <;>
        omega

  have main : ∀ cs : List (TetrahedronConstraint k),
      (∀ y : ℕ → ZMod 2, ∃ u : BitVec k, ∀ i (h : i < (constraintGuessVecs cs).length),
        (constraintGuessVecs cs)[i] ⬝ᵥ bvToVec u = y i) →
      (constraintGuessVecs cs).length ≤ k →
      Fintype.card {w : BitVec k // satisfiesPolytope cs out w = true} =
        4 ^ countFull cs * 3 ^ countProj cs * 2 ^ (k - 3 * countFull cs - 2 * countProj cs) := by
    intro cs
    induction cs with
    | nil =>
      intro _ _
      simp [satisfiesPolytope, countFull, countProj, hcardBV]
    | cons c rest ih =>
      intro hS hl
      have hlr := hlenEq rest
      cases c with
      | full f0 f1 f2 =>
        have hS' : ∀ y : ℕ → ZMod 2, ∃ u : BitVec k,
            ∀ i (h : i < (constraintGuessVecs rest).length),
              (constraintGuessVecs rest)[i] ⬝ᵥ bvToVec u = y i := by
          intro y
          obtain ⟨u, hu⟩ := hS (fun i => y (i - 3))
          refine ⟨u, fun i h => ?_⟩
          have := hu (i + 3) (by simp [constraintGuessVecs]; omega)
          simpa [constraintGuessVecs] using this
        have hl' : (constraintGuessVecs rest).length + 3 ≤ k := by
          simp [constraintGuessVecs] at hl; omega
        have IH := ih hS' (by omega)
        have hcount := horbit 3 (fun w => ![f0.eval out w, f1.eval out w, f2.eval out w])
          (satisfiesPolytope rest out) (fun p => inTetrahedron (p 0) (p 1) (p 2)) (by
            intro p
            obtain ⟨u, hu⟩ := hS (fun i => if h : i < 3 then (if p ⟨i, h⟩ then 1 else 0) else 0)
            have hp0 : gf2InnerProduct f0.guessMask u = p 0 :=
              hdict_eq _ _ _ (by simpa [constraintGuessVecs] using hu 0 (by simp [constraintGuessVecs]))
            have hp1 : gf2InnerProduct f1.guessMask u = p 1 :=
              hdict_eq _ _ _ (by simpa [constraintGuessVecs] using hu 1 (by simp [constraintGuessVecs]))
            have hp2 : gf2InnerProduct f2.guessMask u = p 2 :=
              hdict_eq _ _ _ (by simpa [constraintGuessVecs] using hu 2 (by simp [constraintGuessVecs]))
            refine ⟨u, fun w => ?_, fun w => hinv rest u ?_ w⟩
            · funext j
              fin_cases j <;> simp [heval_xor, hp0, hp1, hp2]
            · intro g hg
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
              have := hu (i + 3) (by simp [constraintGuessVecs]; omega)
              simpa [constraintGuessVecs] using this)
        have hgood : (Finset.univ.filter fun p : Fin 3 → Bool =>
            inTetrahedron (p 0) (p 1) (p 2) = true).card = 4 := by decide
        rw [hgood] at hcount
        rw [Fintype.card_subtype] at IH ⊢
        have hfilt : (Finset.univ.filter fun w =>
              satisfiesPolytope (TetrahedronConstraint.full f0 f1 f2 :: rest) out w = true) =
            (Finset.univ.filter fun w => satisfiesPolytope rest out w = true ∧
              inTetrahedron (f0.eval out w) (f1.eval out w) (f2.eval out w) = true) := by
          apply Finset.filter_congr
          intro w _
          simp only [satisfiesPolytope, List.all_cons, Bool.and_eq_true,
            TetrahedronConstraint.holds]
          exact and_comm
        have hcF : countFull (TetrahedronConstraint.full f0 f1 f2 :: rest) = countFull rest + 1 := by
          simp [countFull]
        have hcP : countProj (TetrahedronConstraint.full f0 f1 f2 :: rest) = countProj rest := by
          simp [countProj]
        rw [hfilt, hcF, hcP]
        have hr : k - 3 * countFull rest - 2 * countProj rest =
            (k - 3 * (countFull rest + 1) - 2 * countProj rest) + 3 := by omega
        rw [hr, pow_add] at IH
        apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2 ^ 3)
        refine hcount.trans ?_
        rw [IH]
        ring
      | proj f0 f1 =>
        have hS' : ∀ y : ℕ → ZMod 2, ∃ u : BitVec k,
            ∀ i (h : i < (constraintGuessVecs rest).length),
              (constraintGuessVecs rest)[i] ⬝ᵥ bvToVec u = y i := by
          intro y
          obtain ⟨u, hu⟩ := hS (fun i => y (i - 2))
          refine ⟨u, fun i h => ?_⟩
          have := hu (i + 2) (by simp [constraintGuessVecs]; omega)
          simpa [constraintGuessVecs] using this
        have hl' : (constraintGuessVecs rest).length + 2 ≤ k := by
          simp [constraintGuessVecs] at hl; omega
        have IH := ih hS' (by omega)
        have hcount := horbit 2 (fun w => ![f0.eval out w, f1.eval out w])
          (satisfiesPolytope rest out) (fun p => inTriangle (p 0) (p 1)) (by
            intro p
            obtain ⟨u, hu⟩ := hS (fun i => if h : i < 2 then (if p ⟨i, h⟩ then 1 else 0) else 0)
            have hp0 : gf2InnerProduct f0.guessMask u = p 0 :=
              hdict_eq _ _ _ (by simpa [constraintGuessVecs] using hu 0 (by simp [constraintGuessVecs]))
            have hp1 : gf2InnerProduct f1.guessMask u = p 1 :=
              hdict_eq _ _ _ (by simpa [constraintGuessVecs] using hu 1 (by simp [constraintGuessVecs]))
            refine ⟨u, fun w => ?_, fun w => hinv rest u ?_ w⟩
            · funext j
              fin_cases j <;> simp [heval_xor, hp0, hp1]
            · intro g hg
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
              have := hu (i + 2) (by simp [constraintGuessVecs]; omega)
              simpa [constraintGuessVecs] using this)
        have hgood : (Finset.univ.filter fun p : Fin 2 → Bool =>
            inTriangle (p 0) (p 1) = true).card = 3 := by decide
        rw [hgood] at hcount
        rw [Fintype.card_subtype] at IH ⊢
        have hfilt : (Finset.univ.filter fun w =>
              satisfiesPolytope (TetrahedronConstraint.proj f0 f1 :: rest) out w = true) =
            (Finset.univ.filter fun w => satisfiesPolytope rest out w = true ∧
              inTriangle (f0.eval out w) (f1.eval out w) = true) := by
          apply Finset.filter_congr
          intro w _
          simp only [satisfiesPolytope, List.all_cons, Bool.and_eq_true,
            TetrahedronConstraint.holds]
          exact and_comm
        have hcF : countFull (TetrahedronConstraint.proj f0 f1 :: rest) = countFull rest := by
          simp [countFull]
        have hcP : countProj (TetrahedronConstraint.proj f0 f1 :: rest) = countProj rest + 1 := by
          simp [countProj]
        rw [hfilt, hcF, hcP]
        have hr : k - 3 * countFull rest - 2 * countProj rest =
            (k - 3 * countFull rest - 2 * (countProj rest + 1)) + 2 := by omega
        rw [hr, pow_add] at IH
        apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2 ^ 2)
        refine hcount.trans ?_
        rw [IH]
        ring

  exact le_of_eq (main cs hsurj0 hlen_le)
