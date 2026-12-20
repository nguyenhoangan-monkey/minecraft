module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Minecraft.Xoroshiro.LinearCarry
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
Below is fully credited with the insight of my friend, Adam Benslama
at Stony Brook University, for proposing to write this. Instead of using
the AI proposed Steinitz exchange lemma, a Grassmann's dimension formula is
enough to show the exact codimension conservation along chains of subspaces.
This is from one of his math homework.

Consequently for Minecraft seed search, it determines why the the 768 trace rows
given to us by Pseudogravity are essential: they are irreducable under linear
conditions and no arbitrary GF(2)-linear guessing strategy can beat a named-row
mask of the same size.

This require us to do algebraic pruning to achieve better results.


(a) - codimGap_sup_add_joinSlack + codimGap_obs_add_overlap
Suppose that v_1, ..., v_k is a basis of V_1 ∩ V_2. This is an F-linearly
independent set, and stays so in V_1 and V_2. This linearly independent set
can be extended to form a basis of V_1 by u_1, ..., u_n. Similarly, one can
extend this by w_1, ..., w_m to form a basis of V_2.

Clearly v_1, ..., v_k, u_1, ..., u_n, w_1, ..., w_m forms a generating set of
V_1 + V_2 since it forms a generating set of V_1 and V_2 separately. To show
that this is linearly independent, suppose it is not, so for some a_i, b_j,
c_k not all zero,

  sum_{i=1}^k a_i v_i + sum_{i=1}^n b_i u_i + sum_{i=1}^m c_i w_i = 0
  => -sum_{i=1}^m c_i w_i = sum_{i=1}^k a_i v_i + sum_{i=1}^n b_i u_i

where both the RHS and LHS are linear expressions of a vector in V_1 ∩ V_2
and so can be written as a unique linear combination of v_1, ..., v_k.
Therefore all c_i and b_i are zero.

Since v_1, ..., v_k, u_1, ..., u_n, w_1, ..., w_m is a basis of V_1 + V_2,
counting the number of vectors, one gets that

  dim_F(V_1 + V_2) = dim_F(V_1) + dim_F(V_2) - dim_F(V_1 ∩ V_2).

(b) + greedyAdd_spec
This part follows immediately from (a). Consider the basis v_1, ..., v_k,
u_1, ..., u_n, w_1, ..., w_m and rename it to v_1, ..., v_k, v_{k+1}, ...,
v_{k+n}, v_{k+n+1}, ..., v_{k+n+m} to use the notation of the question. Then
this basis can be extended to a basis of V. Then I_1 = {1, 2, ..., k, k+1,
..., k+n} and I_2 = {1, 2, ..., k, k+n+1, ..., k+n+m}.

-/
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

noncomputable def codimGap (U W : Submodule (ZMod 2) V) : Nat := dim2 W - dim2 U
noncomputable def joinSlack (U W D : Submodule (ZMod 2) V) : Nat := dim2 (W ⊓ D) - dim2 (U ⊓ D)

variable [Module.Finite (ZMod 2) V]

lemma add_codimGap_eq {U M W : Submodule (ZMod 2) V} (hMW : M ≤ W) {k : Nat}
    (hdim : dim2 M = dim2 U + k) :
    k + codimGap M W = codimGap U W := by
  have hmono := Submodule.finrank_mono hMW
  dsimp only [codimGap, dim2] at hdim ⊢
  omega

theorem codimGap_sup_add_joinSlack {U W : Submodule (ZMod 2) V} (h : U ≤ W)
    (D : Submodule (ZMod 2) V) :
    codimGap (U ⊔ D) (W ⊔ D) + joinSlack U W D = codimGap U W := by
  have hU := Submodule.finrank_sup_add_finrank_inf_eq U D
  have hW := Submodule.finrank_sup_add_finrank_inf_eq W D
  have hUW := Submodule.finrank_mono h
  have hSup := Submodule.finrank_mono (sup_le_sup_right h D)
  have hInf := Submodule.finrank_mono (inf_le_inf_right D h)
  dsimp only [codimGap, joinSlack, dim2]
  omega

lemma codimGap_step {U M W : Submodule (ZMod 2) V} (hMW : M ≤ W)
    (D : Submodule (ZMod 2) V) {k : Nat} (hdim : dim2 M = dim2 U + k) :
    k + joinSlack M W D + codimGap (M ⊔ D) (W ⊔ D) = codimGap U W := by
  have hAdd := add_codimGap_eq hMW hdim
  have hJoin := codimGap_sup_add_joinSlack hMW D
  omega

lemma codimGap_obs_add_overlap (O S : Submodule (ZMod 2) V) :
    codimGap O (O ⊔ S) + dim2 (S ⊓ O) = dim2 S := by
  have hGrass := Submodule.finrank_sup_add_finrank_inf_eq S O
  have hMono := Submodule.finrank_mono (le_sup_left : O ≤ O ⊔ S)
  rw [sup_comm S O] at hGrass
  dsimp only [codimGap, dim2]
  omega

lemma codimGap_obs_add_redundancy (O S : Submodule (ZMod 2) V) {n : Nat}
    (hn : dim2 S ≤ n) :
    codimGap O (O ⊔ S) + (n - dim2 S) + dim2 (S ⊓ O) = n := by
  have hOverlap := codimGap_obs_add_overlap O S
  omega


lemma validCarryTrace_cons_append {sys : ArxGf2System} {rel : CarryRel}
    {rest : List CarryRel} {U U_end : WireSubspace sys} {add gs : List Nat}
    (hmem : rel ∈ sys.carries)
    (heq : U ⊔ determinedWireSpan sys add = U ⊔ determinedWireSpan sys (carryPreIndices rel))
    (htr : ValidCarryTrace sys
      (U ⊔ determinedWireSpan sys (carryPreIndices rel) ⊔ carryOutputSpan sys rel ⊔
        determinedWireSpan sys gs) rest U_end) :
    ValidCarryTrace sys (U ⊔ determinedWireSpan sys (add ++ gs)) (rel :: rest) U_end := by
  rw [rowSpan_append, ← sup_assoc, heq]
  refine ⟨hmem, ?_, ?_⟩
  · exact rowSpan_le_iff.mp (le_sup_right.trans le_sup_left)
  · rwa [sup_right_comm]

lemma greedyAdd_spec (sys : ArxGf2System) (rs : List Nat) (U : WireSubspace sys) :
    ∃ add : List Nat,
      (∀ r ∈ add, r ∈ rs) ∧
      U ⊔ determinedWireSpan sys add = U ⊔ determinedWireSpan sys rs ∧
      dim2 (U ⊔ determinedWireSpan sys rs) = dim2 U + add.length := by
  induction rs generalizing U with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨add, hsub, heq, hdim⟩ := ih (U ⊔ Submodule.span (ZMod 2) {seedCarryVector sys x})
    simp only [rowSpan_cons, ← sup_assoc]
    by_cases hx : seedCarryVector sys x ∈ U
    · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)] at heq hdim ⊢
      exact ⟨add, fun r hr => .tail x (hsub r hr), heq, hdim⟩
    · refine ⟨x :: add, ?_, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_cons] at hr ⊢
        exact hr.imp_right (hsub r)
      · rw [rowSpan_cons, ← sup_assoc, heq]
      · dsimp only [dim2] at hdim ⊢
        rw [hdim, Submodule.finrank_sup_span_singleton hx, List.length_cons,
          Nat.add_assoc, Nat.add_comm 1]

lemma greedyTrace_spec (sys : ArxGf2System) (hwf : SystemWellFormed sys)
    {W_end : WireSubspace sys} (htarg : targetSpan sys ≤ W_end)
    (rels : List CarryRel) (U W : WireSubspace sys)
    (hUW : U ≤ W) (htrace : ValidCarryTrace sys W rels W_end) :
    ∃ gs slack U_end,
      (∀ r ∈ gs, r < sys.nRows) ∧
      ValidCarryTrace sys (U ⊔ determinedWireSpan sys gs) rels U_end ∧
      targetSpan sys ≤ U_end ∧
      gs.length + slack + codimGap U_end W_end = codimGap U W := by
  induction rels generalizing U W with
  | nil =>
    obtain rfl : W = W_end := htrace
    obtain ⟨add, hsub, heq, hdim⟩ := greedyAdd_spec sys sys.targets U
    refine ⟨add, 0, U ⊔ targetSpan sys, ?_, heq, le_sup_right, ?_⟩
    · intro r hr
      exact hwf.targets_lt r (hsub r hr)
    · rw [Nat.add_zero]
      exact add_codimGap_eq (sup_le hUW htarg) hdim
  | cons rel rest ih =>
    obtain ⟨hmem, hpre, htail⟩ := htrace
    obtain ⟨add, hsub, heq, hdim⟩ := greedyAdd_spec sys (carryPreIndices rel) U
    let U' := U ⊔ determinedWireSpan sys (carryPreIndices rel)
    let D := carryOutputSpan sys rel
    have hU'W : U' ≤ W := sup_le hUW (rowSpan_le_iff.mpr hpre)
    obtain ⟨gs, sRest, U_end, hlt, htr, htg, hcons⟩ :=
      ih (U' ⊔ D) (W ⊔ D) (sup_le_sup_right hU'W D) htail
    refine ⟨add ++ gs, joinSlack U' W D + sRest, U_end, ?_, ?_, htg, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hadd | hgs
      · exact carryInputs_below_nRows (hwf.carries_inRange rel hmem) r (hsub r hadd)
      · exact hlt r hgs
    · exact validCarryTrace_cons_append hmem heq htr
    · rw [← codimGap_step hU'W D hdim, ← hcons, List.length_append]
      ac_rfl

theorem linear_guess_slack_conservation
    (sys : ArxGf2System) (hwf : SystemWellFormed sys)
    (G : Finset (TraceVec sys)) (hsol : SolvesLCS sys G) :
    ∃ gs slack, ∃ U_end W : WireSubspace sys,
      SolvesNamedIndices sys gs ∧
      gs.length + (G.card - dim2 (finsetSpan sys G)) +
        dim2 (finsetSpan sys G ⊓ obsSpan sys) + slack + codimGap U_end W = G.card := by
  obtain ⟨rels, W, htrace, htarg⟩ := hsol
  simp only [Submodule.span_union] at htrace
  obtain ⟨gs, slack, U_end, hlt, htr, htg, hcons⟩ :=
    greedyTrace_spec sys hwf htarg rels
      (obsSpan sys) (obsSpan sys ⊔ finsetSpan sys G) le_sup_left htrace
  have hcard : dim2 (finsetSpan sys G) ≤ G.card := by
    simpa only [Set.finrank] using finrank_span_finset_le_card (R := ZMod 2) G
  have hbudget := codimGap_obs_add_redundancy (obsSpan sys) (finsetSpan sys G) hcard
  refine ⟨gs, slack, U_end, W, ?_, by omega⟩
  exact ⟨hlt, rels, U_end, by rwa [Submodule.span_union], htg⟩

/--
With the application of Adam's proof of Grassmann's dimension formula,

guessing k arbitrary XOR combinations of wires reveals no more
information than guessing k individual wires

> by contrapositive, ruling out all k-wire masks (via the 2^40 check)
rules out every k-bit linear guessing strategy (k<40)
-/
public theorem named_mask_optimal_of_linear_guess
    (sys : ArxGf2System) (hwf : SystemWellFormed sys)
    (G : Finset (TraceVec sys)) (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card := by
  obtain ⟨gs, _, _, _, hnamed, hbudget⟩ := linear_guess_slack_conservation sys hwf G hsol
  exact ⟨gs, by omega, hnamed⟩
