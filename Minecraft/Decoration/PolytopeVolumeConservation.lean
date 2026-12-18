module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

public abbrev TraceVec (sys : ArxGf2System) := Fin sys.nCols → ZMod 2
public abbrev WireSubspace (sys : ArxGf2System) := Submodule (ZMod 2) (TraceVec sys)

def carryShiftVecs (sys : ArxGf2System) :
    CarryRel → TraceVec sys × TraceVec sys × TraceVec sys
  | .carry2 dst x y =>
      (seedCarryVector sys x + seedCarryVector sys dst,
       seedCarryVector sys y + seedCarryVector sys dst,
       seedCarryVector sys dst)
  | .carry3 dst x y cin =>
      (seedCarryVector sys x + seedCarryVector sys dst,
       seedCarryVector sys y + seedCarryVector sys dst,
       seedCarryVector sys cin + seedCarryVector sys dst)

public def carryShiftSpan (sys : ArxGf2System) : WireSubspace sys :=
  Submodule.span (ZMod 2)
    { v : TraceVec sys |
      ∃ rel ∈ sys.carries,
        let (r0, r1, r2) := carryShiftVecs sys rel
        v = r0 ∨ v = r1 ∨ v = r2 }

public def constraintAffineBits {k : Nat} : List (TetrahedronConstraint k) → List (AffineBit k)
  | [] => []
  | .full f0 f1 f2 :: rest => f0 :: f1 :: f2 :: constraintAffineBits rest
  | .proj f0 f1 :: rest => f0 :: f1 :: constraintAffineBits rest


-- long af AI proof
public theorem polytope_volume_conservation {k : Nat} (guesses : List Nat)
    (hk : guesses.length = k)
    (cs : List (TetrahedronConstraint k))
    (out : TwoOutputs)
    (hobs_indep : ∀ m : BitVec k,
      bvToVec (linCombRows m guesses) ∈
        Submodule.span (ZMod 2)
          (xoroshiroSystem.obs.toFinset.image (seedCarryVector xoroshiroSystem) :
            Set (TraceVec xoroshiroSystem)) →
      m = 0)
    (hcs_mem : ∀ f ∈ constraintAffineBits cs,
      bvToVec (affineToRowVec guesses f) ∈ carryShiftSpan xoroshiroSystem)
    (hne : ∃ w0 : BitVec k, satisfiesPolytope cs out w0 = true) :
    let V : WireSubspace xoroshiroSystem :=
      Submodule.span (ZMod 2)
        ((xoroshiroSystem.obs.toFinset.image (seedCarryVector xoroshiroSystem) ∪
          guesses.toFinset.image (seedCarryVector xoroshiroSystem)) :
            Set (TraceVec xoroshiroSystem))
    let r : Nat := Module.finrank (ZMod 2) ↥(V ⊓ carryShiftSpan xoroshiroSystem)
    2 ^ (k - r) ≤
      Fintype.card { w : BitVec k // satisfiesPolytope cs out w = true } :=
by
  intro V r

  have hite_xor : ∀ p q : Bool, (if (Bool.xor p q) = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) + (if q = true then 1 else 0) := by decide
  have hxor : ∀ {N : Nat} (x y : BitVec N), bvToVec (x ^^^ y) = bvToVec x + bvToVec y := by
    intro N x y
    funext j
    simp only [bvToVec, BitVec.getLsbD_xor, Pi.add_apply]
    exact hite_xor _ _
  have hzero : ∀ {N : Nat}, bvToVec (0#N) = 0 := by
    intro N
    funext j
    simp [bvToVec]

  have hlin : ∀ {n : Nat} (m : BitVec n) (rs : List Nat),
      bvToVec (linCombRows m rs) =
        ∑ i : Fin n, bvToVec m i • seedCarryVector xoroshiroSystem (rs.getD i 0) := by
    intro n m rs
    have key : ∀ j : Nat, bvToVec ((List.range j).foldl
        (fun acc i => if m.getLsbD i then acc ^^^ xoroshiroSystem.row (rs.getD i 0) else acc)
        (0#xoroshiroSystem.nCols)) =
        ∑ i ∈ Finset.range j,
          (if m.getLsbD i then seedCarryVector xoroshiroSystem (rs.getD i 0) else 0) := by
      intro j
      induction j with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
        exact hzero
      | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, ← ih]
        by_cases hm : m.getLsbD j
        · simp only [hm, ↓reduceIte]
          rw [hxor]
          rfl
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, add_zero]
    unfold linCombRows
    rw [key, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [bvToVec]
    by_cases hm : m.getLsbD i.val <;> simp [hm]

  have hdot_xor : ∀ (j : Nat) (u v w : BitVec k),
      gf2DotAux j u (v ^^^ w) = Bool.xor (gf2DotAux j u v) (gf2DotAux j u w) := by
    intro j u v w
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [gf2DotAux, ih, BitVec.getLsbD_xor]
      exact (by decide : ∀ a b c d e : Bool,
        Bool.xor (Bool.xor a b) (c && Bool.xor d e) =
          Bool.xor (Bool.xor a (c && d)) (Bool.xor b (c && e))) _ _ _ _ _

  have hsat : ∀ (w z : BitVec k) (cs' : List (TetrahedronConstraint k)),
      (∀ f ∈ constraintAffineBits cs', gf2InnerProduct f.guessMask z = false) →
      satisfiesPolytope cs' out (w ^^^ z) = satisfiesPolytope cs' out w := by
    intro w z cs'
    have heval : ∀ f : AffineBit k, gf2InnerProduct f.guessMask z = false →
        f.eval out (w ^^^ z) = f.eval out w := by
      intro f hf
      simp only [AffineBit.eval, gf2InnerProduct] at hf ⊢
      rw [hdot_xor, hf, Bool.xor_false]
    induction cs' with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro h
      have hrest : ∀ f ∈ constraintAffineBits rest, gf2InnerProduct f.guessMask z = false := by
        intro f hf
        apply h
        cases c <;> simp [constraintAffineBits, hf]
      have ihr := ih hrest
      simp only [satisfiesPolytope, List.all_cons] at ihr ⊢
      rw [ihr]
      cases c with
      | full f0 f1 f2 =>
        simp only [TetrahedronConstraint.holds,
          heval f0 (h f0 (by simp [constraintAffineBits])),
          heval f1 (h f1 (by simp [constraintAffineBits])),
          heval f2 (h f2 (by simp [constraintAffineBits]))]
      | proj f0 f1 =>
        simp only [TetrahedronConstraint.holds,
          heval f0 (h f0 (by simp [constraintAffineBits])),
          heval f1 (h f1 (by simp [constraintAffineBits]))]

  have hdotv : ∀ (a z : BitVec k),
      (if gf2InnerProduct a z then (1 : ZMod 2) else 0) = bvToVec a ⬝ᵥ bvToVec z := by
    intro a z
    have key : ∀ j : Nat, (if gf2DotAux j a z then (1 : ZMod 2) else 0) =
        ∑ i ∈ Finset.range j, (if (a.getLsbD i && z.getLsbD i) then (1 : ZMod 2) else 0) := by
      intro j
      induction j with
      | zero => simp [gf2DotAux]
      | succ j ih =>
        rw [Finset.sum_range_succ, ← ih]
        simp only [gf2DotAux]
        exact hite_xor _ _
    rw [gf2InnerProduct, key, Finset.sum_range]
    simp only [dotProduct, bvToVec]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (by decide : ∀ p q : Bool, (if (p && q) = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) * (if q = true then 1 else 0)) _ _
  have hdotv' : ∀ (a z : BitVec k),
      gf2InnerProduct a z = false ↔ bvToVec a ⬝ᵥ bvToVec z = 0 := by
    intro a z
    rw [← hdotv]
    by_cases hg : gf2InnerProduct a z = true <;> simp [hg]

  have hinjbv : ∀ {n : Nat}, Function.Injective (bvToVec : BitVec n → Fin n → ZMod 2) := by
    intro n x y hxy
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h := congrFun hxy ⟨i, hi⟩
    simp only [bvToVec] at h
    exact (by decide : ∀ p q : Bool,
      (if p = true then (1 : ZMod 2) else 0) = (if q = true then 1 else 0) → p = q) _ _ h
  have hbij : Function.Bijective (bvToVec : BitVec k → Fin k → ZMod 2) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinjbv, ?_⟩
    rw [(Fintype.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ :
      BitVec k ≃ Fin (2 ^ k))).trans (Fintype.card_fin _)]
    simp
  let e : BitVec k ≃ (Fin k → ZMod 2) := Equiv.ofBijective _ hbij

  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (constraintAffineBits cs).length) (Fin k) (ZMod 2),
      A = Matrix.of fun i => bvToVec ((constraintAffineBits cs)[i]).guessMask := ⟨_, rfl⟩
  have hAi : ∀ i, A i = bvToVec ((constraintAffineBits cs)[i]).guessMask := by
    intro i
    rw [hA]
    rfl
  have hker : ∀ z : BitVec k,
      (∀ f ∈ constraintAffineBits cs, gf2InnerProduct f.guessMask z = false) ↔
        e z ∈ LinearMap.ker A.mulVecLin := by
    intro z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      funext i
      show A i ⬝ᵥ bvToVec z = 0
      rw [hAi, ← hdotv']
      exact h _ (List.getElem_mem _)
    · intro h f hf
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      have h' := congrFun h ⟨i, hi⟩
      change A ⟨i, hi⟩ ⬝ᵥ bvToVec z = 0 at h'
      rw [hAi, ← hdotv'] at h'
      exact h'
  have hK : 2 ^ (k - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.row))) ≤
      Fintype.card {z : BitVec k //
        ∀ f ∈ constraintAffineBits cs, gf2InnerProduct f.guessMask z = false} := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (e.subtypeEquiv hker),
      Matrix.finrank_span_range_row, ← Matrix.finrank_range_mulVecLin]
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at h1
    have h2 : Nat.card {x // x ∈ LinearMap.ker A.mulVecLin} =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2)
        (V := {x // x ∈ LinearMap.ker A.mulVecLin}), Nat.card_eq_fintype_card, ZMod.card]
    rw [h2]
    apply le_of_eq
    congr 1
    omega

  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (Fin k → ZMod 2) →ₗ[ZMod 2] TraceVec xoroshiroSystem,
      ∀ x, Φ x = ∑ i, x i • seedCarryVector xoroshiroSystem (guesses.getD i 0) :=
    ⟨Fintype.linearCombination (ZMod 2) _, fun x => Fintype.linearCombination_apply _ _ _⟩
  have hΦ : ∀ m : BitVec k, Φ (bvToVec m) = bvToVec (linCombRows m guesses) := by
    intro m
    rw [hΦdef, hlin]
  obtain ⟨O, hO⟩ : ∃ O : WireSubspace xoroshiroSystem, O = Submodule.span (ZMod 2)
      (xoroshiroSystem.obs.toFinset.image (seedCarryVector xoroshiroSystem) :
        Set (TraceVec xoroshiroSystem)) := ⟨_, rfl⟩
  rw [← hO] at hobs_indep
  have hinj : ∀ x, Φ x ∈ O → x = 0 := by
    intro x hx
    have hx' : bvToVec (e.symm x) = x := e.apply_symm_apply x
    have hm := hobs_indep (e.symm x) (by rw [← hΦ, hx']; exact hx)
    rw [← hx', hm]
    funext j
    simp [bvToVec]
  let ψ := O.mkQ ∘ₗ Φ
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    exact hinj x hx

  have hpack : ∀ i < 128, packOut2Rows.getD i 0 ∈ xoroshiroSystem.obs := by
    intro i hi
    have hsub : ∀ x ∈ packOut2Rows, x ∈ xoroshiroSystem.obs := by
      intro x hx
      rw [show xoroshiroSystem.obs = regIndices 7 ++ regIndices 11 from rfl]
      simp only [packOut2Rows, regIndices, List.mem_append, List.mem_range'_1] at hx ⊢
      omega
    have hlen : i < packOut2Rows.length := by simp [packOut2Rows]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact hsub _ (List.getElem_mem hlen)
  have hguess : ∀ i : Fin k, guesses.getD i 0 ∈ guesses := by
    intro i
    have hlen : i.val < guesses.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem hlen

  have hOV : O ≤ V := by
    rw [hO]
    exact Submodule.span_mono Set.subset_union_left
  have hΦV : ∀ x, Φ x ∈ V := by
    intro x
    rw [hΦdef]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    right
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (hguess i)))
  have hu : ∀ f ∈ constraintAffineBits cs,
      bvToVec (affineToRowVec guesses f) ∈ V ⊓ carryShiftSpan xoroshiroSystem ∧
        bvToVec (affineToRowVec guesses f) - Φ (bvToVec f.guessMask) ∈ O := by
    intro f hf
    have hdecomp : bvToVec (affineToRowVec guesses f) =
        bvToVec (linCombRows f.obsMask packOut2Rows) + Φ (bvToVec f.guessMask) := by
      unfold affineToRowVec
      rw [hxor, hΦ]
    have ho : bvToVec (linCombRows f.obsMask packOut2Rows) ∈ O := by
      rw [hlin, hO]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (hpack i i.2)))
    refine ⟨Submodule.mem_inf.mpr ⟨?_, hcs_mem f hf⟩, ?_⟩
    · rw [hdecomp]
      exact add_mem (hOV ho) (hΦV _)
    · rw [hdecomp, add_sub_cancel_right]
      exact ho

  have hd : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.row)) ≤ r := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ψ hψ _)]
    have hle : Submodule.map ψ (Submodule.span (ZMod 2) (Set.range A.row)) ≤
        Submodule.map O.mkQ (V ⊓ carryShiftSpan xoroshiroSystem) := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hf := List.getElem_mem (l := constraintAffineBits cs) i.2
      obtain ⟨huS, huO⟩ := hu _ hf
      rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_map]
      refine ⟨_, huS, ?_⟩
      rw [show A.row i = bvToVec ((constraintAffineBits cs)[i]).guessMask from hAi i]
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      exact (Submodule.Quotient.eq O).mpr huO
    calc Module.finrank (ZMod 2) (Submodule.map ψ (Submodule.span (ZMod 2) (Set.range A.row)))
        ≤ Module.finrank (ZMod 2)
            (Submodule.map O.mkQ (V ⊓ carryShiftSpan xoroshiroSystem)) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank (ZMod 2) ↥(V ⊓ carryShiftSpan xoroshiroSystem) :=
          Submodule.finrank_map_le _ _

  obtain ⟨w0, hw0⟩ := hne
  have hinjK : Function.Injective
      (fun z : {z : BitVec k //
          ∀ f ∈ constraintAffineBits cs, gf2InnerProduct f.guessMask z = false} =>
        (⟨w0 ^^^ z.1, (hsat w0 z.1 cs z.2).trans hw0⟩ :
          {w : BitVec k // satisfiesPolytope cs out w = true})) := by
    intro z1 z2 h
    apply Subtype.ext
    have h' : w0 ^^^ z1.1 = w0 ^^^ z2.1 := congrArg Subtype.val h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun v : BitVec k => v.getLsbD i) h'
    simpa [BitVec.getLsbD_xor] using this
  calc 2 ^ (k - r)
      ≤ 2 ^ (k - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.row))) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ Fintype.card {z : BitVec k //
          ∀ f ∈ constraintAffineBits cs, gf2InnerProduct f.guessMask z = false} := hK
    _ ≤ Fintype.card {w : BitVec k // satisfiesPolytope cs out w = true} :=
        Fintype.card_le_of_injective _ hinjK
