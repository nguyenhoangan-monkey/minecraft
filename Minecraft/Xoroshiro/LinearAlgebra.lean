module

public import Mathlib.Algebra.Field.ZMod
public import Minecraft.Xoroshiro.Definition
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

-- GF(2): two elements, addition is XOR and multiplication is AND.
-- Every wire in the 2-round trace is a single vector in GF(2)^384
-- (128 initial seed bits + 4×64 carry bits from the 4 total additions).
-- Because the state transition linking Round 1 to Round 2 is purely GF(2)-linear
-- (only XOR, shifts, and rotations), Round 2 needs no extra transition variables,
-- and all 12 exposed 64-bit planes (768 trace rows) live inside the same GF(2)^384 space.
@[expose] public def bvToVec {n : Nat} (v : BitVec n) : Fin n → (ZMod 2) :=
  fun i => if v.getLsbD i.val then 1 else 0

@[expose] public def seedCarryVector (sys : ArxGf2System) (r : Nat) : Fin sys.nCols → (ZMod 2) :=
  bvToVec (sys.row r)

@[expose] public def carryOutputSpan (sys : ArxGf2System) :
    CarryRel → Submodule (ZMod 2) (Fin sys.nCols → (ZMod 2))
  | .carry2 dst _ _ | .carry3 dst _ _ _ =>
    Submodule.span (ZMod 2) ({seedCarryVector sys dst} : Set (Fin sys.nCols → (ZMod 2)))

/--
Proving the propagation via induction. Explaining what would a valid rule
does make us understand infinitely more than the actual proposition:

> there's carry operations to process (cons):
    - does the gates exist?
    - if the input bits is missing, then this is not valid, cancel
    - else, "expand the subspace", learn a nonlinear carry bit, then continue cons-ing
> no carry operations left (nil) :Nothing else is added to your known subspace,
and thus, every gate you fired along the way was legal
-/
@[expose] public def carryPreIndices : CarryRel → List Nat
  | .carry2 _ x y     => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

@[expose] public def ValidCarryTrace (sys : ArxGf2System) :
    Submodule (ZMod 2) (Fin sys.nCols → (ZMod 2)) → List CarryRel →
    Submodule (ZMod 2) (Fin sys.nCols → (ZMod 2)) → Prop
  | W, [], W_end => W = W_end
  | W, rel :: rest, W_end =>
    rel ∈ sys.carries ∧
    (∀ r ∈ carryPreIndices rel, seedCarryVector sys r ∈ W) ∧
    ValidCarryTrace sys (W ⊔ carryOutputSpan sys rel) rest W_end


/--
Does this specific guess set G suffice to fire carries and linearly
recover all 128 seed bits?
-/
@[expose] public def SolvesLCS (sys : ArxGf2System)
    (G : Finset (Fin sys.nCols → (ZMod 2))) : Prop :=
  ∃ rels W,
    ValidCarryTrace sys
      (Submodule.span (ZMod 2)
        ((sys.obs.toFinset.image (seedCarryVector sys) ∪ G) : Set (Fin sys.nCols → (ZMod 2))))
      rels W ∧
    Submodule.span (ZMod 2)
      (sys.targets.toFinset.image (seedCarryVector sys) : Set (Fin sys.nCols → (ZMod 2))) ≤ W

/--
Restricts my guesses from arbitrary math equations (∀ r ∈ gs) to
actual named rows in the 768-row circuit trace in the carry system
-/
@[expose] public def SolvesNamedIndices (sys : ArxGf2System) (gs : List Nat) : Prop :=
  (∀ r ∈ gs, r < sys.nRows) ∧
  SolvesLCS sys (gs.toFinset.image (seedCarryVector sys))

/--
Does a k-bit mask (an element of GF(2)^k) exist on the 768-row trace that
cracks the PRNG with at most 2^k guesses?" See why below
-/
@[expose] public def SolvesNamedMask (sys : ArxGf2System) (k : Nat) : Prop :=
  ∃ gs : List Nat, gs.length ≤ k ∧ SolvesNamedIndices sys gs

abbrev TraceVec (sys : ArxGf2System) := Fin sys.nCols → ZMod 2
abbrev WireSubspace (sys : ArxGf2System) := Submodule (ZMod 2) (TraceVec sys)

noncomputable abbrev dim2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (M : Submodule (ZMod 2) V) : Nat :=
  Module.finrank (ZMod 2) ↥M

def carryWiresInRange (nRows : Nat) : CarryRel → Prop
  | .carry2 dst x y     => dst < nRows ∧ x < nRows ∧ y < nRows
  | .carry3 dst x y cin => dst < nRows ∧ x < nRows ∧ y < nRows ∧ cin < nRows

/--
Observed wires, target wires, and carry gates all lie inside the GF(2) trace.
That is the hypothesis for matching the abstract carry system with a concrete
Xoroshiro circuit.
-/
structure SystemWellFormed (sys : ArxGf2System) : Prop where
  obs_lt          : ∀ r ∈ sys.obs, r < sys.nRows
  targets_lt      : ∀ r ∈ sys.targets, r < sys.nRows
  carries_inRange : ∀ rel ∈ sys.carries, carryWiresInRange sys.nRows rel


/--
Very concequential lowering of circuit wire selection into
our abstract representation GF(2). This has information loss though,
so that's why our proof is just an existential proof.

> This trades combinatorial explosion for linear rank, which
> is essentially the whole point why we go through the pain of
> GF(2)
-/
def determinedWireSpan (sys : ArxGf2System) (rs : List Nat) : WireSubspace sys :=
  Submodule.span (ZMod 2) ((rs.toFinset.image (seedCarryVector sys) : Finset _))

abbrev obsSpan (sys : ArxGf2System) : WireSubspace sys :=
  determinedWireSpan sys sys.obs

abbrev targetSpan (sys : ArxGf2System) : WireSubspace sys :=
  determinedWireSpan sys sys.targets

abbrev finsetSpan (sys : ArxGf2System) (G : Finset (TraceVec sys)) : WireSubspace sys :=
  Submodule.span (ZMod 2) (G : Set (TraceVec sys))

lemma rowSpan_nil (sys : ArxGf2System) : determinedWireSpan sys [] = ⊥ := by
  simp [determinedWireSpan]

lemma rowSpan_cons (sys : ArxGf2System) (r : Nat) (rs : List Nat) :
    determinedWireSpan sys (r :: rs) =
      Submodule.span (ZMod 2) {seedCarryVector sys r} ⊔ determinedWireSpan sys rs := by
  simp only [determinedWireSpan, List.toFinset_cons, Finset.image_insert, Finset.coe_insert,
    Set.insert_eq, Submodule.span_union]

lemma rowSpan_append (sys : ArxGf2System) (rs₁ rs₂ : List Nat) :
    determinedWireSpan sys (rs₁ ++ rs₂) =
      determinedWireSpan sys rs₁ ⊔ determinedWireSpan sys rs₂ := by
  simp only [determinedWireSpan, List.toFinset_append, Finset.image_union, Finset.coe_union,
    Submodule.span_union]

/--
To prove that every wire in a candidate 39-bit mask (for example) is already
determined by some smaller subspace of seed/carry bits, and unable to recover
all 128 seed bits, you only need to verify membership in seed bits + carry bits
row by row
-/
lemma rowSpan_le_iff {sys : ArxGf2System} {rs : List Nat} {M : WireSubspace sys} :
    determinedWireSpan sys rs ≤ M ↔ ∀ r ∈ rs, seedCarryVector sys r ∈ M := by
  simp [determinedWireSpan, Submodule.span_le, Set.subset_def]

lemma carryInputs_below_nRows {n : Nat} {rel : CarryRel} (h : carryWiresInRange n rel) :
    ∀ r ∈ carryPreIndices rel, r < n := by
  cases rel <;> simp_all [carryPreIndices, carryWiresInRange]

section Grassmann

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
  | nil => exact ⟨[], by simp, rfl, by simp [rowSpan_nil]⟩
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
theorem named_mask_optimal_of_linear_guess
    (sys : ArxGf2System) (hwf : SystemWellFormed sys)
    (G : Finset (TraceVec sys)) (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card := by
  obtain ⟨gs, _, _, _, hnamed, hbudget⟩ := linear_guess_slack_conservation sys hwf G hsol
  exact ⟨gs, by omega, hnamed⟩

end Grassmann

-- bitVecAsZMod2

lemma bvToVec_zero {n : Nat} : bvToVec (0#n) = 0 := by
  funext i; simp [bvToVec]

lemma bvToVec_xor {n : Nat} (u v : BitVec n) :
    bvToVec (u ^^^ v) = bvToVec u + bvToVec v := by
  funext i; simp [bvToVec]; grind

lemma bvToVec_injective {n : Nat} : Function.Injective (@bvToVec n) := fun _ _ h =>
  BitVec.eq_of_getLsbD_eq fun i hi => by
    have := congrFun h ⟨i, hi⟩; simp only [bvToVec] at this; grind

lemma bvToVec_foldl_xor (sys : ArxGf2System) (srcs : List Nat) (acc : BitVec sys.nCols) :
    bvToVec (srcs.foldl (fun a r => a ^^^ sys.row r) acc) =
      bvToVec acc + (srcs.map (seedCarryVector sys)).sum := by
  induction srcs generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih, seedCarryVector, add_assoc, bvToVec_xor]

def knownSubspace (sys : ArxGf2System) (k : BitVec sys.nRows) : WireSubspace sys :=
  Submodule.span (ZMod 2) (seedCarryVector sys '' {r | k.getLsbD r = true})

lemma known_mem_subspace (sys : ArxGf2System) {k : BitVec sys.nRows} {r : Nat}
    (hr : k.getLsbD r = true) : seedCarryVector sys r ∈ knownSubspace sys k :=
  Submodule.subset_span ⟨r, hr, rfl⟩

lemma knownSubspace_zero (sys : ArxGf2System) : knownSubspace sys (0#sys.nRows) = ⊥ := by
  simp [knownSubspace]

lemma knownSubspace_or_one_shiftLeft (sys : ArxGf2System)
    (k : BitVec sys.nRows) {r : Nat} (hr : r < sys.nRows) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r)) =
      knownSubspace sys k ⊔ Submodule.span (ZMod 2) {seedCarryVector sys r} := by
  have hset : {j | (k ||| (1#sys.nRows <<< r)).getLsbD j = true} =
      insert r {j | k.getLsbD j = true} := by ext j; simp; grind
  rw [knownSubspace, hset, Set.image_insert_eq, Set.insert_eq, Submodule.span_union, sup_comm]
  rfl

lemma knownSubspace_or_of_mem (sys : ArxGf2System) {k : BitVec sys.nRows} {r : Nat}
    (hr : r < sys.nRows) (hmem : seedCarryVector sys r ∈ knownSubspace sys k) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r)) = knownSubspace sys k := by
  rw [knownSubspace_or_one_shiftLeft sys k hr, sup_eq_left, Submodule.span_le]; simpa using hmem

lemma decideKnownBits_spec (sys : ArxGf2System) (rs : List Nat) (k : BitVec sys.nRows) :
    (∀ k', decideKnownBits sys.nRows rs k = some k' →
      (∀ r ∈ rs, r < sys.nRows) ∧
      knownSubspace sys k' = knownSubspace sys k ⊔ determinedWireSpan sys rs) ∧
    ((∀ r ∈ rs, r < sys.nRows) → ∃ k', decideKnownBits sys.nRows rs k = some k') := by
  induction rs generalizing k with
  | nil => simp [decideKnownBits, rowSpan_nil]
  | cons r rest ih =>
    by_cases hlt : r < sys.nRows
    · simpa only [decideKnownBits, hlt, ↓reduceIte, List.forall_mem_cons, true_and,
        rowSpan_cons, knownSubspace_or_one_shiftLeft sys k hlt, sup_assoc]
        using ih (k ||| (1#sys.nRows <<< r))
    · simp [decideKnownBits, hlt]

lemma checkSteps_append (sys : ArxGf2System) (s1 s2 : List CircuitStep)
    {k k1 k2 : BitVec sys.nRows}
    (h1 : checkSteps sys k s1 = some k1) (h2 : checkSteps sys k1 s2 = some k2) :
    checkSteps sys k (s1 ++ s2) = some k2 := by
  induction s1 generalizing k with
  | nil => simp_all [checkSteps]
  | cons s ss ih =>
    simp only [List.cons_append, checkSteps] at h1 ⊢
    cases hstep : checkStep sys k s <;> simp_all

def CarryRel.toStep : CarryRel → CircuitStep
  | .carry2 dst x y     => .carry2 dst x y
  | .carry3 dst x y cin => .carry3 dst x y cin

lemma exists_xor_srcs_of_mem_known (sys : ArxGf2System)
    (k : BitVec sys.nRows) {v : TraceVec sys} (hv : v ∈ knownSubspace sys k) :
    ∃ srcs : List Nat,
      (∀ r ∈ srcs, k.getLsbD r = true) ∧ (srcs.map (seedCarryVector sys)).sum = v := by
  rw [knownSubspace, Finsupp.mem_span_image_iff_linearCombination] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  refine ⟨l.support.toList, fun r hr => hl (Finset.mem_toList.mp hr), ?_⟩
  rw [← List.sum_toFinset (seedCarryVector sys) l.support.nodup_toList, Finset.toList_toFinset,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h1 : l r = 1 :=
    (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (Finsupp.mem_support_iff.mp hr)
  simp [h1]

lemma synth_rows_steps (sys : ArxGf2System) (rs : List Nat) (k : BitVec sys.nRows)
    (hrs : ∀ r ∈ rs, r < sys.nRows)
    (hmem : ∀ r ∈ rs, seedCarryVector sys r ∈ knownSubspace sys k) :
    ∃ steps k', checkSteps sys k steps = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ∧
      (∀ j, k.getLsbD j = true → k'.getLsbD j = true) ∧
      (∀ r ∈ rs, k'.getLsbD r = true) := by
  induction rs generalizing k with
  | nil => exact ⟨[], k, rfl, rfl, fun _ h => h, by simp⟩
  | cons r rest ih =>
    rw [List.forall_mem_cons] at hrs hmem
    obtain ⟨srcs, hsrcs, hsum⟩ := exists_xor_srcs_of_mem_known sys k hmem.1
    have hfold : srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) = sys.row r :=
      bvToVec_injective (by simpa [bvToVec_foldl_xor, seedCarryVector, bvToVec_zero] using hsum)
    have hstep : checkStep sys k (.xor r srcs) = some (k ||| (1#sys.nRows <<< r)) :=
      checkStep_eq_some_iff.mpr ⟨hrs.1, hsrcs, by simp [CircuitStep.justified, hfold], rfl⟩
    have hsub1 := knownSubspace_or_of_mem sys hrs.1 hmem.1
    obtain ⟨steps', k', hcheck', hsub', hmono', hrest'⟩ := ih _ hrs.2 (hsub1.symm ▸ hmem.2)
    exact ⟨.xor r srcs :: steps', k', by simpa [checkSteps, hstep] using hcheck',
      hsub'.trans hsub1, fun j hj => hmono' j (by simp [hj]),
      List.forall_mem_cons.mpr ⟨hmono' r (by simp [hrs.1]), hrest'⟩⟩

lemma synth_trace_to_targets (sys : ArxGf2System) (hwf : SystemWellFormed sys)
    (rels : List CarryRel) {k : BitVec sys.nRows} {W : WireSubspace sys}
    (htrace : ValidCarryTrace sys (knownSubspace sys k) rels W)
    (htarg : targetSpan sys ≤ W) :
    ∃ steps k', checkSteps sys k steps = some k' ∧ ∀ t ∈ sys.targets, k'.getLsbD t = true := by
  induction rels generalizing k with
  | nil =>
    obtain ⟨steps, k', hcheck, _, _, hbits⟩ :=
      synth_rows_steps sys sys.targets k hwf.targets_lt (rowSpan_le_iff.mp (htrace ▸ htarg))
    exact ⟨steps, k', hcheck, hbits⟩
  | cons rel rest ih =>
    obtain ⟨hmem, hpre, htail⟩ := htrace
    have hb := hwf.carries_inRange rel hmem
    obtain ⟨stepsPre, kPre, hcheckPre, hsubPre, _, hbitsPre⟩ :=
      synth_rows_steps sys (carryPreIndices rel) k (carryInputs_below_nRows hb) hpre
    have hdst : rel.toStep.dst < sys.nRows := by cases rel <;> exact hb.1
    have hstep : checkStep sys kPre rel.toStep = some (kPre ||| (1#sys.nRows <<< rel.toStep.dst)) :=
      checkStep_eq_some_iff.mpr ⟨hdst,
        by cases rel <;> simpa [CarryRel.toStep, CircuitStep.inputs, carryPreIndices] using hbitsPre,
        by cases rel <;> simp [CarryRel.toStep, CircuitStep.justified, hmem], rfl⟩
    have hkNext : knownSubspace sys (kPre ||| (1#sys.nRows <<< rel.toStep.dst)) =
        knownSubspace sys k ⊔ carryOutputSpan sys rel := by
      rw [knownSubspace_or_one_shiftLeft sys kPre hdst, hsubPre]
      cases rel <;> rfl
    obtain ⟨stepsRest, kEnd, hcheckRest, hbits⟩ := ih (hkNext.symm ▸ htail)
    exact ⟨stepsPre ++ rel.toStep :: stepsRest, kEnd,
      checkSteps_append sys stepsPre (rel.toStep :: stepsRest) hcheckPre
        (by simpa [checkSteps, hstep] using hcheckRest), hbits⟩

lemma decideObsAndGuesses_subspace (sys : ArxGf2System) (gs : List Nat)
    {k1 k2 : BitVec sys.nRows}
    (h1 : decideKnownBits sys.nRows sys.obs (0#sys.nRows) = some k1)
    (h2 : decideKnownBits sys.nRows gs k1 = some k2) :
    (∀ r ∈ gs, r < sys.nRows) ∧
    knownSubspace sys k2 =
      Submodule.span (ZMod 2)
        ((sys.obs.toFinset.image (seedCarryVector sys) ∪ gs.toFinset.image (seedCarryVector sys)) :
          Set _) := by
  have hs1 := (decideKnownBits_spec sys sys.obs (0#sys.nRows)).1 k1 h1
  have hs2 := (decideKnownBits_spec sys gs k1).1 k2 h2
  refine ⟨hs2.1, ?_⟩
  simp [hs2.2, hs1.2, knownSubspace_zero, determinedWireSpan, Submodule.span_union]

theorem checkedCircuit_of_linearCarry
    (sys : ArxGf2System) (hwf : SystemWellFormed sys)
    (gs : List Nat) (hsol : SolvesNamedIndices sys gs) :
    ∃ circ : Circuit, circ.guesses = gs ∧ circ.check sys = true := by
  obtain ⟨hgs_lt, rels, W, htrace, htarg⟩ := hsol
  obtain ⟨k1, hk1⟩ := (decideKnownBits_spec sys sys.obs (0#sys.nRows)).2 hwf.obs_lt
  obtain ⟨k2, hk2⟩ := (decideKnownBits_spec sys gs k1).2 hgs_lt
  have hsub := (decideObsAndGuesses_subspace sys gs hk1 hk2).2
  obtain ⟨steps, k3, hcheck, hbits⟩ := synth_trace_to_targets sys hwf rels (hsub.symm ▸ htrace) htarg
  exact ⟨{ guesses := gs, steps }, rfl,
    Circuit.check_eq_true_iff.mpr ⟨k1, k2, k3, hk1, hk2, hcheck, hbits⟩⟩

def extractCarries : List CircuitStep → List CarryRel
  | [] => []
  | .xor _ _ :: ss => extractCarries ss
  | .carry2 dst x y :: ss => .carry2 dst x y :: extractCarries ss
  | .carry3 dst x y cin :: ss => .carry3 dst x y cin :: extractCarries ss

lemma checkSteps_toValidCarryTrace (sys : ArxGf2System)
    (steps : List CircuitStep) {k k' : BitVec sys.nRows}
    (hcheck : checkSteps sys k steps = some k') :
    ValidCarryTrace sys (knownSubspace sys k) (extractCarries steps) (knownSubspace sys k') := by
  induction steps generalizing k with
  | nil => obtain rfl : k = k' := (by simpa [checkSteps] using hcheck); rfl
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some kMid =>
      obtain ⟨hdst, hinputs, hjust, rfl⟩ := checkStep_eq_some_iff.mp hstep
      have htail := ih (by simpa [hstep] using hcheck)
      cases s with
      | xor dst srcs =>
        simp only [CircuitStep.dst, CircuitStep.inputs, CircuitStep.justified, beq_iff_eq] at hdst hinputs hjust htail
        have hmem : seedCarryVector sys dst ∈ knownSubspace sys k := by
          rw [seedCarryVector, ← hjust, bvToVec_foldl_xor, bvToVec_zero, zero_add]
          exact list_sum_mem fun _ hv => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
            exact known_mem_subspace sys (hinputs r hr)
        rwa [knownSubspace_or_of_mem sys hdst hmem] at htail
      | carry2 dst x y | carry3 dst x y cin =>
        simp only [CircuitStep.dst] at hdst htail
        rw [knownSubspace_or_one_shiftLeft sys k hdst] at htail
        exact ⟨by simpa [CircuitStep.justified] using hjust,
          fun r hr => known_mem_subspace sys (hinputs r hr), htail⟩

public theorem linearCarry_of_checkedCircuit
    (sys : ArxGf2System) (circ : Circuit) (hcheck : circ.check sys = true) :
    SolvesNamedIndices sys circ.guesses := by
  obtain ⟨k1, k2, k3, h1, h2, h3, htargets⟩ := Circuit.check_eq_true_iff.mp hcheck
  obtain ⟨hgs_lt, hsub⟩ := decideObsAndGuesses_subspace sys circ.guesses h1 h2
  exact ⟨hgs_lt, extractCarries circ.steps, knownSubspace sys k3,
    hsub ▸ checkSteps_toValidCarryTrace sys circ.steps h3,
    rowSpan_le_iff.mpr fun t ht => known_mem_subspace sys (htargets t ht)⟩

/--
If a 39-bit linear-carry solution exists at all,
then a 39-bit `BitVec 768` mask exists too.
In every bit in the two-round trace is represented as a list of bits
telling you which basis bits are XORed together to produce that wire.
For xoroshiroSystem, there are 768 trace rows over 384 basis columns:
the 128 seed bits plus four 64-bit carry registers.

We want to see why this mask of 768 is sufficient for us to cover all
possible non-pruning, global solutions to the problem.
-/
public theorem circuit_check_gives_haveToGuess
    (circ : Circuit) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ circ.guesses.length) :=
  haveToGuessXTimes_of_checkedCircuit xoroshiroModel circ h

lemma xoroshiroSystem_wf : SystemWellFormed xoroshiroSystem := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_⟩
  · simp only [xoroshiroSystem, regIndices, Reg.idx, List.mem_append, List.mem_range'] at hr ⊢; omega
  · simp only [xoroshiroSystem, regIndices, Reg.idx, List.mem_append, List.mem_range'_1] at hr ⊢; omega
  · simp only [xoroshiroSystem, List.mem_append, or_assoc]
    rintro rel (h | h | h | h) <;>
      (simp only [carryChain, List.mem_cons, List.mem_map, List.mem_range] at h
       rcases h with rfl | ⟨k, hk, rfl⟩ <;> simp [carryWiresInRange, Reg.idx]; omega)

lemma solvesNamedIndices_of_obs_equiv (sys : ArxGf2System) {gs₁ gs₂ : List Nat}
    (hlt : ∀ r ∈ gs₁, r < sys.nRows)
    (heq : ∀ r, (r ∈ sys.obs ∨ r ∈ gs₁) ↔ (r ∈ sys.obs ∨ r ∈ gs₂))
    (hsol : SolvesNamedIndices sys gs₂) :
    SolvesNamedIndices sys gs₁ := by
  obtain ⟨_, rels, W, htrace, htarg⟩ := hsol
  have hset : (↑(sys.obs.toFinset.image (seedCarryVector sys)) : Set (TraceVec sys)) ∪
        ↑(gs₁.toFinset.image (seedCarryVector sys)) =
      ↑(sys.obs.toFinset.image (seedCarryVector sys)) ∪
        ↑(gs₂.toFinset.image (seedCarryVector sys)) := by
    simp only [← Finset.coe_union, ← Finset.image_union]
    refine congrArg (fun s : Finset Nat => (↑(s.image (seedCarryVector sys)) : Set (TraceVec sys))) ?_
    ext r; simpa using heq r
  exact ⟨hlt, rels, W, by rwa [hset], htarg⟩

def maskBitPos (r : Nat) : Nat := (11 - r / 64) * 64 + r % 64

def listToMask : List Nat → BitVec 768
  | [] => 0#768
  | r :: rs => BitVec.twoPow 768 (maskBitPos r) ||| listToMask rs

lemma getLsbD_listToMask (rs : List Nat) (j : Nat) :
    (listToMask rs).getLsbD j = true ↔ ∃ r ∈ rs, maskBitPos r = j := by
  induction rs with
  | nil => simp [listToMask]
  | cons r rest ih =>
    have hr : maskBitPos r < 768 := by unfold maskBitPos; omega
    simp [listToMask, ih, BitVec.getLsbD_twoPow, hr]

lemma mem_maskGuessIndices_listToMask {gs : List Nat}
    (hgs : ∀ r ∈ gs, r < 768) (r : Nat) :
    r ∈ guessesFromMask (listToMask gs) ↔ r ∈ gs ∧ r / 64 ≠ 7 ∧ r / 64 ≠ 11 := by
  simp only [guessesFromMask, List.mem_filter, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, ne_eq, getLsbD_listToMask]
  constructor
  · rintro ⟨hr, ⟨h7, h11⟩, x, hx, hEq⟩
    have hxr : x = r := by have := hgs x hx; unfold maskBitPos at hEq; omega
    exact ⟨hxr ▸ hx, h7, h11⟩
  · rintro ⟨hr, h7, h11⟩
    exact ⟨hgs r hr, ⟨h7, h11⟩, r, hr, rfl⟩

lemma solvesLCS_to_mask (k : Nat) (G : Finset (TraceVec xoroshiroSystem))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    ∃ mask : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
      (guessesFromMask mask).length ≤ k := by
  obtain ⟨gs, hlen, hnamed⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem xoroshiroSystem_wf G hsol
  have hmem := mem_maskGuessIndices_listToMask hnamed.1
  refine ⟨listToMask gs, solvesNamedIndices_of_obs_equiv xoroshiroSystem
    (fun r hr => hnamed.1 r ((hmem r).mp hr).1)
    (fun r => by
      rw [hmem r]
      refine ⟨Or.imp_right And.left, ?_⟩
      rintro (h | hr)
      · exact Or.inl h
      · by_cases hobs : r / 64 = 7 ∨ r / 64 = 11
        · left; simp only [xoroshiroSystem, regIndices, Reg.idx, List.mem_append, List.mem_range'_1]; omega
        · exact Or.inr ⟨hr, fun h => hobs (Or.inl h), fun h => hobs (Or.inr h)⟩)
    hnamed, ?_⟩
  have hcard_eq : (guessesFromMask (listToMask gs)).length =
      (guessesFromMask (listToMask gs)).toFinset.card :=
    (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
  have hle : (guessesFromMask (listToMask gs)).toFinset.card ≤ gs.toFinset.card :=
    Finset.card_le_card fun r hr => List.mem_toFinset.mpr ((hmem r).mp (List.mem_toFinset.mp hr)).1
  have := List.toFinset_card_le gs; omega

lemma iff_and_iff_of_cycle {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) (h3 : R → P) :
    (P ↔ Q) ∧ (Q ↔ R) :=
  ⟨⟨h1, h3 ∘ h2⟩, ⟨h2, h1 ∘ h3⟩⟩

lemma solvesLCS_of_checkedCircuit (sys : ArxGf2System) {k : Nat}
    (circ : Circuit) (hcheck : circ.check sys = true) (hlen : circ.guesses.length ≤ k) :
    ∃ G : Finset (TraceVec sys), G.card ≤ k ∧ SolvesLCS sys G :=
  let ⟨_, hsol⟩ := linearCarry_of_checkedCircuit sys circ hcheck
  ⟨circ.guesses.toFinset.image (seedCarryVector sys),
    Finset.card_image_le.trans ((List.toFinset_card_le _).trans hlen), hsol⟩

lemma padNamedGuesses_xoroshiro {gs : List Nat} {k : Nat} (hlen : gs.length ≤ k)
    (hnamed : SolvesNamedIndices xoroshiroSystem gs) :
    ∃ gs' : List Nat, gs'.length = k ∧ SolvesNamedIndices xoroshiroSystem gs' := by
  have h448 : 448 ∈ xoroshiroSystem.obs := by simp [xoroshiroSystem, regIndices, Reg.idx, List.mem_range']
  refine ⟨gs ++ List.replicate (k - gs.length) 448, by simp [Nat.add_sub_of_le hlen],
    solvesNamedIndices_of_obs_equiv xoroshiroSystem
      (fun r hr => by
        rcases List.mem_append.mp hr with hr | hr
        · exact hnamed.1 r hr
        · rw [(List.mem_replicate.mp hr).2]; decide)
      (fun r => by simp only [List.mem_append, List.mem_replicate]; grind) hnamed⟩

public theorem xoroshiroMaskSufficiency (k : Nat) :
    ((∃ G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)),
      G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) ↔
    (∃ mask : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
      (guessesFromMask mask).length ≤ k)) ∧
    ((∃ mask : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
      (guessesFromMask mask).length ≤ k) ↔
    (∃ circ : Circuit,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k)) := by
  refine iff_and_iff_of_cycle (fun ⟨G, hcard, hsol⟩ => solvesLCS_to_mask k G hcard hsol) ?_ ?_
  · rintro ⟨mask, hsol, hlen⟩
    obtain ⟨circ, hgs, hcheck⟩ :=
      checkedCircuit_of_linearCarry xoroshiroSystem xoroshiroSystem_wf _ hsol
    exact ⟨circ, hcheck, hgs ▸ hlen⟩
  · rintro ⟨circ, hcheck, hlen⟩
    exact solvesLCS_of_checkedCircuit xoroshiroSystem circ hcheck hlen

public theorem haveToGuessXTimes_of_solvesLCS
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ k) := by
  obtain ⟨gs, hlen, hnamed⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem xoroshiroSystem_wf G hsol
  obtain ⟨gs', hlen', hsol'⟩ := padNamedGuesses_xoroshiro (hlen.trans hcard) hnamed
  obtain ⟨circ, hgs, hcheck⟩ :=
    checkedCircuit_of_linearCarry xoroshiroSystem xoroshiroSystem_wf gs' hsol'
  simpa [hgs, hlen'] using circuit_check_gives_haveToGuess circ hcheck
