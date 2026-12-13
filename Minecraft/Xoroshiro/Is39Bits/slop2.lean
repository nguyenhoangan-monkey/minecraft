module

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Minecraft.Reconstructor
public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth
public import Minecraft.Xoroshiro.Is39Bits.Definition

-- # 2. if a 39-bit linear-carry solution exists at all
-- # then a 39-bit BitVec 768 mask exists too
-- here, we seperate the proof to two parts: showing why we
-- need to move beyond just "oh we need to find a 39 bit
-- linear global solution" and go to do selective pruning.
--
-- This also shows why is it insufficient for us to work
-- on the current mask and instead

open CircuitIR

-- In CircuitIR, every bit in the two-round trace is represented as a list of bits
-- telling you which basis bits are XORed together to produce that wire.
-- For xoroshiroSystem, there are 768 trace rows over 384 basis columns:
-- the 128 seed bits plus four 64-bit carry registers.
--
-- We want to see why this mask of 768 is sufficient for us to cover all
-- possible non-pruning, global solutions to the problem.
--
-- In this proof, we use the property of the Galois field of 2 elements
-- GF(2) and meaningfully link to it with why do we need to expose
-- twelve 64-bit planes. Doing so unlock one of the most powerful feature
-- of Lean, which is abstract algebra. Instead of searching, we use the work
-- of much more intelligent people to prove *global* properties.
public abbrev F2 := ZMod 2
public abbrev Mask := BitVec 768

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

-- Ok so ZMod 2 is a computable representation of GF(2)
theorem f2_is_galoisField2 : Nonempty (F2 ≃+* GaloisField 2 1) :=
  ⟨(GaloisField.equivZmodP 2).symm.toRingEquiv⟩

-- mechanical definitions that help us translate the carry system and
-- circuits into GF(2)/F2. don't worry about it too much.
--
-- GF(2) is basically boolean algebra. We have two elements = 0 and 1,
-- where addition is XOR and multiplication is AND. We have two interesting
-- conclusions that would collapse this to a linear subspace:
--
-- Every wire in the 2-round trace is a single vector in GF(2)^384
-- (128 initial seed bits + 4×64 carry bits from the 4 total additions).
-- Because the state transition linking Round 1 to Round 2 is purely GF(2)-linear
-- (only XOR, shifts, and rotations), Round 2 needs no extra transition variables,
-- and all 12 exposed 64-bit planes (768 trace rows) live inside the same GF(2)^384 space.
@[expose] public def bvToVec {n : Nat} (v : BitVec n) : Fin n → F2 :=
  fun i => if v.getLsbD i.val then 1 else 0

-- And this is the internal representation as 384-bit GF(2) vector
@[expose] public def rowVec (sys : LinearCarrySystem) (r : Nat) : Fin sys.nCols → F2 :=
  bvToVec (sys.row r)

-- This is where our proposed solution, 12 exposed 64-bit planes go
public def namedRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → F2) :=
  (Finset.range sys.nRows).image (rowVec sys)

public def obsRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → F2) :=
  sys.obs.toFinset.image (rowVec sys)

public def targetRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → F2) :=
  sys.targets.toFinset.image (rowVec sys)

-- In short, this means that we can sufficiently represent these operations using
-- a (768 trace rows × 384-bit GF(2) vector) matrix.
theorem exists_768row_384GF_matrix (sys : LinearCarrySystem) :
  ∃ M : Matrix (Fin sys.nRows) (Fin sys.nCols) F2,
    (∀ r c, M r c = rowVec sys r c) ∧
    M.rank ≤ min sys.nRows (Module.finrank F2 (Fin sys.nCols → F2)) := by
  refine ⟨Matrix.of fun r c => rowVec sys r c, fun _ _ => rfl, ?_⟩
  rw [Module.finrank_fin_fun]
  exact le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)

-- how do we model non-linear carries then? we can decompose them to finite set of
-- input wire vectors required to compute that carry, aka, this is the basis of how
-- pseudogravity's decomposition works.
public def carryPreRows (sys : LinearCarrySystem) :
    CarryRel → Finset (Fin sys.nCols → F2)
  | .carry2 _ x y     => {rowVec sys x, rowVec sys y}
  | .carry3 _ x y cin => {rowVec sys x, rowVec sys y, rowVec sys cin}

public def carryDstRow (sys : LinearCarrySystem) :
    CarryRel → (Fin sys.nCols → F2)
  | .carry2 dst _ _   => rowVec sys dst
  | .carry3 dst _ _ _ => rowVec sys dst

-- There are no out-of-bounds wire indices in our representation
public def carryInBounds (nRows : Nat) : CarryRel → Prop
  | .carry2 dst x y     => dst < nRows ∧ x < nRows ∧ y < nRows
  | .carry3 dst x y cin => dst < nRows ∧ x < nRows ∧ y < nRows ∧ cin < nRows

/--
All of our schizophrenic ranting above (should be) true:
> All observed wires are in bounds in our GF(2) representation
> All target wires are in bounds in our GF(2) representation
> All carry gates are in bounds in our GF(2) representation

This is a prerequisite (not a proof by itself) for showing that the abstract
GF(2) carry system is necessary and sufficient for our concrete Xoroshiro
circuits! Pack all of this to one spot makes the proof concise.
-/
public def SystemWellFormed (sys : LinearCarrySystem) : Prop :=
  (∀ r ∈ sys.obs, r < sys.nRows) ∧
  (∀ r ∈ sys.targets, r < sys.nRows) ∧
  (∀ rel ∈ sys.carries, carryInBounds sys.nRows rel)

-- ## 2.1 bruh, but why do we care?
-- This section now model the behavior of the carry system. The question
-- that fireSubspace solves is "what wires become known if we fire seq?", where
-- seq here is the ordered list of carry gates firing in succession.

/--
Essentially, this is a function that shows how would this firing takes place.
Given an initial set of bits and instructions, it loops through the list (foldl)
and adds each gate's output variable (dst) to the known set.
-/
public def fireSubspace (sys : LinearCarrySystem)
    (W0 : Submodule F2 (Fin sys.nCols → F2))
    (seq : List CarryRel) : Submodule F2 (Fin sys.nCols → F2) :=
  seq.foldl
    (fun W rel => W ⊔ Submodule.span F2 ({carryDstRow sys rel} : Set (Fin sys.nCols → F2)))
    W0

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
public inductive ValidFiring (sys : LinearCarrySystem) :
    Submodule F2 (Fin sys.nCols → F2) → List CarryRel → Prop
  | nil (W) : ValidFiring sys W []
  | cons {W rel rest}
      (hmem : rel ∈ sys.carries)
      (hpre : Submodule.span F2 (carryPreRows sys rel : Set (Fin sys.nCols → F2)) ≤ W)
      (hrest : ValidFiring sys
        (W ⊔ Submodule.span F2 ({carryDstRow sys rel} : Set (Fin sys.nCols → F2))) rest) :
      ValidFiring sys W (rel :: rest)

/--
Does this specific guess set G suffice to fire carries and linearly
recover all 128 seed bits?
-/
@[expose] public def SolvesLCS (sys : LinearCarrySystem)
    (G : Finset (Fin sys.nCols → F2)) : Prop :=
  ∃ seq,
    let W0 := Submodule.span F2 ((obsRows sys ∪ G : Finset _) : Set (Fin sys.nCols → F2))
    ValidFiring sys W0 seq ∧
    Submodule.span F2 (targetRows sys : Set (Fin sys.nCols → F2)) ≤ fireSubspace sys W0 seq

/--
Restricts my guesses from arbitrary math equations (∀ r ∈ gs) to
actual named rows in the 768-row circuit trace in the carry system
-/
@[expose] public def SolvesNamedIndices (sys : LinearCarrySystem) (gs : List Nat) : Prop :=
  (∀ r ∈ gs, r < sys.nRows) ∧
  SolvesLCS sys (gs.toFinset.image (rowVec sys))

/--
Does a k-bit mask (an element of GF(2)^k) exist on the 768-row trace that
cracks the PRNG with at most 2^k guesses?" See why below
-/
@[expose] public def SolvesNamedMask (sys : LinearCarrySystem) (k : Nat) : Prop :=
  ∃ gs : List Nat, gs.length ≤ k ∧ SolvesNamedIndices sys gs

-- ============================================================================
-- 1. Well-formedness of xoroshiroSystem
-- ============================================================================

theorem carryChain_inBounds (rc rx ry : Nat) (rotX : Bool)
    (hrc : rc < 12) (hrx : rx < 12) (hry : ry < 12) :
    ∀ rel ∈ carryChain rc rx ry rotX, carryInBounds 768 rel := by
  intro rel hrel
  simp only [carryChain, List.mem_cons, List.mem_map, List.mem_range] at hrel
  rcases hrel with rfl | ⟨k, hk, rfl⟩ <;> cases rotX <;> simp [carryInBounds] <;> omega

/--
Ok, enough babbling. we need to verify that our abstract construction is
equivilent to the concrete circuits that we have.
-/
public theorem xoroshiroSystem_wf : SystemWellFormed xoroshiroSystem := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [xoroshiroSystem, List.mem_append, List.mem_range'] at hr ⊢
    omega
  · intro r hr
    simp only [xoroshiroSystem, List.mem_range] at hr ⊢
    omega
  · intro rel hrel
    simp only [xoroshiroSystem, List.mem_append] at hrel
    rcases hrel with ((h | h) | h) | h
    · exact carryChain_inBounds 4 0 1 false (by decide) (by decide) (by decide) rel h
    · exact carryChain_inBounds 6 5 0 true  (by decide) (by decide) (by decide) rel h
    · exact carryChain_inBounds 8 2 3 false (by decide) (by decide) (by decide) rel h
    · exact carryChain_inBounds 10 9 2 true (by decide) (by decide) (by decide) rel h
-- ============================================================================
-- 2. Named-Row Optimality & Decomposition Invariance
-- ============================================================================

private theorem fireSubspace_mono (sys : LinearCarrySystem)
    {W₁ W₂ : Submodule F2 (Fin sys.nCols → F2)} (h : W₁ ≤ W₂) (seq : List CarryRel) :
    fireSubspace sys W₁ seq ≤ fireSubspace sys W₂ seq := by
  induction seq generalizing W₁ W₂ with
  | nil => exact h
  | cons rel rest ih => exact ih (sup_le_sup_right h _)

private theorem validFiring_mono (sys : LinearCarrySystem)
    {W₁ W₂ : Submodule F2 (Fin sys.nCols → F2)} {seq : List CarryRel}
    (h : W₁ ≤ W₂) (hv : ValidFiring sys W₁ seq) :
    ValidFiring sys W₂ seq := by
  induction hv generalizing W₂ with
  | nil _ => exact .nil W₂
  | cons hmem hpre _ ih => exact .cons hmem (hpre.trans h) (ih (sup_le_sup_right h _))

private theorem solvesLCS_of_span_le (sys : LinearCarrySystem)
    {G₁ G₂ : Finset (Fin sys.nCols → F2)}
    (hle : Submodule.span F2 ((obsRows sys ∪ G₁ : Finset _) : Set _) ≤
           Submodule.span F2 ((obsRows sys ∪ G₂ : Finset _) : Set _))
    (hsol : SolvesLCS sys G₁) :
    SolvesLCS sys G₂ := by
  obtain ⟨seq, hval, htarg⟩ := hsol
  exact ⟨seq, validFiring_mono sys hle hval, htarg.trans (fireSubspace_mono sys hle seq)⟩

private theorem finrank_sup_span_singleton_of_not_mem {n : Nat}
    (P : Submodule F2 (Fin n → F2)) (d : Fin n → F2) (hd : d ∉ P) :
    Module.finrank F2 (P ⊔ Submodule.span F2 ({d} : Set (Fin n → F2))) =
      Module.finrank F2 P + 1 := by
  have hinf : P ⊓ Submodule.span F2 ({d} : Set (Fin n → F2)) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxP, hxD⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxD
    fin_cases c <;> simp_all
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span F2 ({d} : Set _))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton (fun h0 => hd (h0 ▸ P.zero_mem))] at h1
  exact h1

private theorem finrank_sup_codim_le {n : Nat}
    {P Q : Submodule F2 (Fin n → F2)} (hPQ : P ≤ Q) (D : Submodule F2 (Fin n → F2)) :
    Module.finrank F2 (Q ⊔ D) + Module.finrank F2 P ≤
      Module.finrank F2 (P ⊔ D) + Module.finrank F2 Q := by
  have hP := Submodule.finrank_sup_add_finrank_inf_eq P D
  have hQ := Submodule.finrank_sup_add_finrank_inf_eq Q D
  have hinf := Submodule.finrank_mono (inf_le_inf_right D hPQ)
  omega

private def carryPreIndices : CarryRel → List Nat
  | .carry2 _ x y     => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

private def carryDstIdx : CarryRel → Nat
  | .carry2 dst _ _   => dst
  | .carry3 dst _ _ _ => dst

private def carryToStep : CarryRel → Step
  | .carry2 dst x y     => .carry2 dst x y
  | .carry3 dst x y cin => .carry3 dst x y cin

private theorem carryDstRow_eq (sys : LinearCarrySystem) (rel : CarryRel) :
    carryDstRow sys rel = rowVec sys (carryDstIdx rel) := by
  cases rel <;> rfl

private theorem carryPreRows_eq (sys : LinearCarrySystem) (rel : CarryRel) :
    carryPreRows sys rel = (carryPreIndices rel).toFinset.image (rowVec sys) := by
  cases rel <;> ext v <;> simp [carryPreRows, carryPreIndices]

private theorem carryDstIdx_lt {nRows : Nat} {rel : CarryRel}
    (h : carryInBounds nRows rel) : carryDstIdx rel < nRows := by
  cases rel <;> exact h.1

private theorem carryPreIndices_lt {nRows : Nat} {rel : CarryRel}
    (h : carryInBounds nRows rel) : ∀ r ∈ carryPreIndices rel, r < nRows := by
  cases rel with
  | carry2 _ _ _ =>
    intro r hr; simp only [carryPreIndices, List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [carryInBounds] at h
    rcases hr with rfl | rfl <;> omega
  | carry3 _ _ _ _ =>
    intro r hr; simp only [carryPreIndices, List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [carryInBounds] at h
    rcases hr with rfl | rfl | rfl <;> omega

private theorem carryPreRows_le_iff (sys : LinearCarrySystem)
    {W : Submodule F2 (Fin sys.nCols → F2)} {rel : CarryRel} :
    Submodule.span F2 (carryPreRows sys rel : Set _) ≤ W ↔
      ∀ r ∈ carryPreIndices rel, rowVec sys r ∈ W := by
  rw [carryPreRows_eq, Submodule.span_le]
  simp [Set.subset_def]

private theorem add_indices_greedy (sys : LinearCarrySystem)
    (rs : List Nat) (hrs : ∀ r ∈ rs, r < sys.nRows)
    (U W : Submodule F2 (Fin sys.nCols → F2))
    (hUW : U ≤ W)
    (hmemW : ∀ r ∈ rs, rowVec sys r ∈ W) :
    ∃ add : List Nat,
      (∀ r ∈ add, r < sys.nRows) ∧
      (let A := Submodule.span F2 ((add.toFinset.image (rowVec sys) : Finset _) : Set _)
       (∀ r ∈ rs, rowVec sys r ∈ U ⊔ A) ∧
       U ⊔ A ≤ W ∧
       Module.finrank F2 (U ⊔ A) = Module.finrank F2 U + add.length) := by
  induction rs generalizing U with
  | nil => exact ⟨[], by simp, by simp [hUW]⟩
  | cons r rest ih =>
    have hr_lt : r < sys.nRows := hrs r (by simp)
    have hr_W : rowVec sys r ∈ W := hmemW r (by simp)
    have hrest_lt : ∀ x ∈ rest, x < sys.nRows := fun x hx => hrs x (by simp [hx])
    have hrest_W : ∀ x ∈ rest, rowVec sys x ∈ W := fun x hx => hmemW x (by simp [hx])
    by_cases hrU : rowVec sys r ∈ U
    · obtain ⟨add, hadd_lt, hrest_in, hle, hrank⟩ := ih hrest_lt U hUW hrest_W
      refine ⟨add, hadd_lt, ?_, hle, hrank⟩
      rintro x (rfl | hx)
      · exact Submodule.mem_sup_left hrU
      · exact hrest_in x hx
    · let U1 := U ⊔ Submodule.span F2 ({rowVec sys r} : Set _)
      have hU1W : U1 ≤ W := sup_le hUW (Submodule.span_singleton_le_iff_mem.mpr hr_W)
      have hrank1 := finrank_sup_span_singleton_of_not_mem U (rowVec sys r) hrU
      obtain ⟨add, hadd_lt, hrest_in, hle, hrank⟩ := ih hrest_lt U1 hU1W hrest_W
      have hspan :
          U ⊔ Submodule.span F2 (((r :: add).toFinset.image (rowVec sys) : Finset _) : Set _) =
          U1 ⊔ Submodule.span F2 ((add.toFinset.image (rowVec sys) : Finset _) : Set _) := by
        simp only [List.toFinset_cons, Finset.image_insert, Finset.coe_insert, Set.insert_eq,
          Submodule.span_union, U1, sup_assoc]
      refine ⟨r :: add, ?_, ?_, ?_, ?_⟩
      · rintro x (rfl | hx)
        · exact hr_lt
        · exact hadd_lt x hx
      · rintro x (rfl | hx)
        · rw [hspan]
          exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))
        · rw [hspan]; exact hrest_in x hx
      · rwa [hspan]
      · rw [hspan, hrank, hrank1, List.length_cons]; omega

private theorem greedy_exchange_seq (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    {W : Submodule F2 (Fin sys.nCols → F2)} {seq : List CarryRel}
    (hval : ValidFiring sys W seq)
    (htarg : Submodule.span F2 (targetRows sys : Set _) ≤ fireSubspace sys W seq) :
    ∀ U : Submodule F2 (Fin sys.nCols → F2), U ≤ W →
    ∃ gs : List Nat,
      (∀ r ∈ gs, r < sys.nRows) ∧
      (let E := Submodule.span F2 ((gs.toFinset.image (rowVec sys) : Finset _) : Set _)
       ValidFiring sys (U ⊔ E) seq ∧
       Submodule.span F2 (targetRows sys : Set _) ≤ fireSubspace sys (U ⊔ E) seq ∧
       gs.length + Module.finrank F2 U ≤ Module.finrank F2 W) := by
  induction hval with
  | nil W =>
    intro U hUW
    have htargW : ∀ t ∈ sys.targets, rowVec sys t ∈ W := fun t ht =>
      htarg (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩)))
    obtain ⟨gs, hgs_lt, hin, hle, hrank⟩ :=
      add_indices_greedy sys sys.targets hwf.2.1 U W hUW htargW
    refine ⟨gs, hgs_lt, .nil _, ?_, ?_⟩
    · rw [fireSubspace, List.foldl_nil, Submodule.span_le]
      rintro v hv
      simp only [targetRows, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        List.mem_toFinset] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      exact hin t ht
    · have hmono := Submodule.finrank_mono hle
      omega
  | @cons W rel rest hmem hpre hrest ih =>
    intro U hUW
    obtain ⟨add1, hadd1_lt, hadd1_in, hadd1_le, hadd1_rank⟩ :=
      add_indices_greedy sys (carryPreIndices rel) (carryPreIndices_lt (hwf.2.2 rel hmem))
        U W hUW ((carryPreRows_le_iff sys).mp hpre)
    let A1 := Submodule.span F2 ((add1.toFinset.image (rowVec sys) : Finset _) : Set _)
    let D := Submodule.span F2 ({carryDstRow sys rel} : Set _)
    obtain ⟨add2, hadd2_lt, hval2, htarg2, hrank2⟩ :=
      ih htarg ((U ⊔ A1) ⊔ D) (sup_le_sup_right hadd1_le D)
    let A2 := Submodule.span F2 ((add2.toFinset.image (rowVec sys) : Finset _) : Set _)
    have hE :
        Submodule.span F2 (((add1 ++ add2).toFinset.image (rowVec sys) : Finset _) : Set _) =
        A1 ⊔ A2 := by
      simp only [List.toFinset_append, Finset.image_union, Finset.coe_union,
        Submodule.span_union, A1, A2]
    have hEq : (U ⊔ (A1 ⊔ A2)) ⊔ D = ((U ⊔ A1) ⊔ D) ⊔ A2 := by ac_rfl
    refine ⟨add1 ++ add2, ?_, ?_, ?_, ?_⟩
    · intro r hr
      exact (List.mem_append.mp hr).elim (hadd1_lt r) (hadd2_lt r)
    · rw [hE]
      refine .cons hmem ?_ (hEq ▸ hval2)
      exact ((carryPreRows_le_iff sys).mpr hadd1_in).trans (sup_le_sup_left le_sup_left U)
    · simp only [hE, fireSubspace, List.foldl_cons]
      change Submodule.span F2 (targetRows sys : Set _) ≤
        fireSubspace sys ((U ⊔ (A1 ⊔ A2)) ⊔ D) rest
      rw [hEq]
      exact htarg2
    · have hstep := finrank_sup_codim_le hadd1_le D
      rw [List.length_append]
      omega

public theorem named_mask_optimal_of_linear_guess
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (G : Finset (Fin sys.nCols → F2))
    (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card := by
  obtain ⟨seq, hval, htarg⟩ := hsol
  let O := Submodule.span F2 (obsRows sys : Set _)
  let W0 := Submodule.span F2 ((obsRows sys ∪ G : Finset _) : Set _)
  have hW0 : W0 = O ⊔ Submodule.span F2 (G : Set _) := by
    simp only [W0, O, Finset.coe_union, Submodule.span_union]
  obtain ⟨gs, hgs_lt, hval', htarg', hrank'⟩ :=
    greedy_exchange_seq sys hwf hval htarg O (hW0 ▸ le_sup_left)
  have hlen : gs.length ≤ G.card := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq O (Submodule.span F2 (G : Set _))
    have h2 : Module.finrank F2 (Submodule.span F2 (G : Set _)) ≤ G.card :=
      finrank_span_finset_le_card G
    rw [hW0] at hrank'
    omega
  refine ⟨gs, hlen, hgs_lt, seq, ?_, ?_⟩
  · simpa only [O, Finset.coe_union, Submodule.span_union] using hval'
  · simpa only [O, Finset.coe_union, Submodule.span_union] using htarg'

/--
Even if you allow guesses drawn from extra auxiliary equations,
aka, fitting more bits, you still cannot beat the bound of
∣G∣ named bit guesses (of 2^40 emperically checking)
-/
public theorem decomposition_invariance
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (extraRows G : Finset (Fin sys.nCols → F2))
    (_ : G ⊆ namedRows sys ∪ extraRows)
    (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card :=
  named_mask_optimal_of_linear_guess sys hwf G hsol

-- The full XOR-span of all 768 named trace wires
-- everything reachable from them linearly
public abbrev NamedSpan (sys : LinearCarrySystem) :
    Submodule F2 (Fin sys.nCols → F2) :=
  Submodule.span F2 (namedRows sys)

-- Subspace: Observed output wires are just a subset of the named wires,
-- so their span sits inside NamedSpan.
theorem obsRows_subset_namedRows
    (sys : LinearCarrySystem)
    (hwf : SystemWellFormed sys) :
    obsRows sys ⊆ namedRows sys :=
  Finset.image_subset_image (by intro r; simpa using hwf.1 r)

-- Subspace: since span O ⊆ NamedSpan, if o+g∈NamedSpan then
-- g itself must already lie in NamedSpan
public theorem obs_sup_guess_inf_named
    (sys : LinearCarrySystem)
    (hwf : SystemWellFormed sys)
    (G : Finset (Fin sys.nCols → F2)) :
    (Submodule.span F2 (obsRows sys) ⊔ Submodule.span F2 G) ⊓ NamedSpan sys =
      Submodule.span F2 (obsRows sys) ⊔ (Submodule.span F2 G ⊓ NamedSpan sys) :=
  sup_inf_assoc_of_le _
    (Submodule.span_mono (by exact_mod_cast obsRows_subset_namedRows sys hwf))

-- ============================================================================
-- 3. Equivalence between SolvesNamedIndices and Circuit.check
-- ============================================================================

private theorem bvToVec_zero {n : Nat} : bvToVec (0#n) = 0 := by
  funext i; simp [bvToVec]

private theorem bvToVec_xor {n : Nat} (u v : BitVec n) :
    bvToVec (u ^^^ v) = bvToVec u + bvToVec v := by
  funext i
  simp only [bvToVec, BitVec.getLsbD_xor, Pi.add_apply]
  cases u.getLsbD i.val <;> cases v.getLsbD i.val <;> decide

private theorem bvToVec_injective {n : Nat} : Function.Injective (@bvToVec n) := by
  intro u v h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' := congrFun h ⟨i, hi⟩
  simp only [bvToVec] at hi'
  cases hu : u.getLsbD i <;> cases hv : v.getLsbD i <;> simp [hu, hv] at hi' <;> rfl

private theorem bvToVec_foldl_xor (sys : LinearCarrySystem)
    (srcs : List Nat) (acc : BitVec sys.nCols) :
    bvToVec (srcs.foldl (fun a r => a ^^^ sys.row r) acc) =
      bvToVec acc + (srcs.map (rowVec sys)).sum := by
  induction srcs generalizing acc with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, bvToVec_xor, rowVec, add_assoc]

private theorem getLsbD_or_one_shiftLeft_local {n : Nat} (m : BitVec n) (r j : Nat) (hr : r < n) :
    (m ||| (1#n <<< r)).getLsbD j = (m.getLsbD j || decide (r = j)) := by
  change (m ||| BitVec.twoPow n r).getLsbD j = _
  simp [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, hr]

private def knownSet (n : Nat) (k : BitVec n) : Finset Nat :=
  (Finset.range n).filter fun r => k.getLsbD r

private def knownSubspace (sys : LinearCarrySystem) (k : BitVec sys.nRows) :
    Submodule F2 (Fin sys.nCols → F2) :=
  Submodule.span F2 (((knownSet sys.nRows k).image (rowVec sys) : Finset _) : Set _)

private theorem mem_knownSet_iff {n : Nat} {k : BitVec n} {r : Nat} :
    r ∈ knownSet n k ↔ k.getLsbD r = true := by
  simp only [knownSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hr
  by_contra hlt
  have hge := BitVec.getLsbD_ge k (Nat.le_of_not_lt hlt)
  simp [hge] at hr

private theorem knownSet_zero (n : Nat) : knownSet n (0#n) = ∅ := by
  ext r; simp [mem_knownSet_iff]

private theorem knownSet_or_one_shiftLeft {n : Nat} (k : BitVec n) {r : Nat} (hr : r < n) :
    knownSet n (k ||| (1#n <<< r)) = insert r (knownSet n k) := by
  ext j
  simp only [mem_knownSet_iff, Finset.mem_insert,
    getLsbD_or_one_shiftLeft_local k r j hr, Bool.or_eq_true, decide_eq_true_eq]
  tauto

private theorem knownSubspace_or_one_shiftLeft (sys : LinearCarrySystem)
    (k : BitVec sys.nRows) {r : Nat} (hr : r < sys.nRows) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r)) =
      knownSubspace sys k ⊔ Submodule.span F2 ({rowVec sys r} : Set _) := by
  simp only [knownSubspace, knownSet_or_one_shiftLeft k hr, Finset.image_insert,
    Finset.coe_insert, Set.insert_eq, Submodule.span_union, sup_comm]

private theorem markKnown_of_inBounds {n : Nat} (rs : List Nat) (k : BitVec n)
    (hrs : ∀ r ∈ rs, r < n) :
    ∃ k', markKnown n rs k = some k' ∧ knownSet n k' = knownSet n k ∪ rs.toFinset := by
  induction rs generalizing k with
  | nil => exact ⟨k, rfl, by simp⟩
  | cons r rest ih =>
    have hr : r < n := hrs r (by simp)
    obtain ⟨k', hk', hset⟩ := ih (k ||| (1#n <<< r)) (fun x hx => hrs x (by simp [hx]))
    refine ⟨k', by simp [markKnown, hr, hk'], ?_⟩
    rw [hset, knownSet_or_one_shiftLeft k hr, List.toFinset_cons]
    ext x; simp [or_left_comm, or_comm]

private theorem markKnown_eq_some {n : Nat} (rs : List Nat) (k k' : BitVec n)
    (h : markKnown n rs k = some k') :
    (∀ r ∈ rs, r < n) ∧ knownSet n k' = knownSet n k ∪ rs.toFinset := by
  induction rs generalizing k with
  | nil =>
    simp only [markKnown, Option.some.injEq] at h
    subst h; simp
  | cons r rest ih =>
    simp only [markKnown] at h
    split at h
    · rename_i hr
      obtain ⟨hrest, hset⟩ := ih (k ||| (1#n <<< r)) h
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [hr, hrest x hx], ?_⟩
      rw [hset, knownSet_or_one_shiftLeft k hr, List.toFinset_cons]
      ext x; simp [or_left_comm, or_comm]
    · cases h

private theorem hasCarry_of_mem {cs : List CarryRel} {rel : CarryRel}
    (h : rel ∈ cs) : hasCarry cs rel = true := by
  induction cs with
  | nil => cases h
  | cons c rest ih =>
    simp only [hasCarry]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl hne
      · exact ih h'

private theorem mem_of_hasCarry_local {cs : List CarryRel} {rel : CarryRel}
    (h : hasCarry cs rel = true) : rel ∈ cs := by
  induction cs with
  | nil => simp [hasCarry] at h
  | cons c rest ih =>
    simp only [hasCarry] at h
    split at h
    · subst_vars; simp
    · simp [ih h]

private theorem checkSteps_append (sys : LinearCarrySystem)
    (s1 s2 : List Step) {k k1 k2 : BitVec sys.nRows}
    (h1 : checkSteps sys k s1 = some k1)
    (h2 : checkSteps sys k1 s2 = some k2) :
    checkSteps sys k (s1 ++ s2) = some k2 := by
  induction s1 generalizing k with
  | nil =>
    simp only [checkSteps, Option.some.injEq] at h1
    subst h1; exact h2
  | cons s ss ih =>
    simp only [List.cons_append, checkSteps] at h1 ⊢
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at h1
    | some kMid => simp only [hstep] at h1 ⊢; exact ih h1

private theorem exists_xor_srcs_of_mem_span (sys : LinearCarrySystem)
    (S : Finset Nat) {v : Fin sys.nCols → F2}
    (hv : v ∈ Submodule.span F2 ((S.image (rowVec sys) : Finset _) : Set _)) :
    ∃ srcs : List Nat, (∀ r ∈ srcs, r ∈ S) ∧ (srcs.map (rowVec sys)).sum = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨[r], by simpa, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨s1, hs1, h1⟩ := ihx
    obtain ⟨s2, hs2, h2⟩ := ihy
    exact ⟨s1 ++ s2, fun r hr => (List.mem_append.mp hr).elim (hs1 r) (hs2 r),
      by simp [h1, h2]⟩
  | smul a _ _ ihx =>
    fin_cases a
    · exact ⟨[], by simp, by simp⟩
    · simpa using ihx

private theorem synth_row_step (sys : LinearCarrySystem)
    (k : BitVec sys.nRows) {dst : Nat}
    (hdst : dst < sys.nRows) (hmem : rowVec sys dst ∈ knownSubspace sys k) :
    ∃ srcs : List Nat,
      checkStep sys k (.xor dst srcs) = some (k ||| (1#sys.nRows <<< dst)) := by
  obtain ⟨srcs, hsrcs, hsum⟩ := exists_xor_srcs_of_mem_span sys (knownSet sys.nRows k) hmem
  refine ⟨srcs, ?_⟩
  have hall : srcs.all (fun r => k.getLsbD r) = true :=
    List.all_eq_true.mpr fun r hr => mem_knownSet_iff.mp (hsrcs r hr)
  have hfold : srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) = sys.row dst := by
    apply bvToVec_injective
    rw [bvToVec_foldl_xor, bvToVec_zero, zero_add]
    exact hsum
  simp [checkStep, hdst, hall, hfold]

private theorem synth_rows_steps (sys : LinearCarrySystem)
    (rs : List Nat) (k : BitVec sys.nRows)
    (hrs : ∀ r ∈ rs, r < sys.nRows)
    (hmem : ∀ r ∈ rs, rowVec sys r ∈ knownSubspace sys k) :
    ∃ steps k',
      checkSteps sys k steps = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ∧
      knownSet sys.nRows k ⊆ knownSet sys.nRows k' ∧
      ∀ r ∈ rs, k'.getLsbD r = true := by
  induction rs generalizing k with
  | nil => exact ⟨[], k, rfl, rfl, Finset.Subset.refl _, by simp⟩
  | cons r rest ih =>
    have hr_lt : r < sys.nRows := hrs r (by simp)
    have hr_mem : rowVec sys r ∈ knownSubspace sys k := hmem r (by simp)
    obtain ⟨srcs, hstep⟩ := synth_row_step sys k hr_lt hr_mem
    let k1 := k ||| (1#sys.nRows <<< r)
    have hsub1 : knownSubspace sys k1 = knownSubspace sys k := by
      rw [knownSubspace_or_one_shiftLeft sys k hr_lt,
          sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem.mpr hr_mem)]
    have hset1 : knownSet sys.nRows k ⊆ knownSet sys.nRows k1 := by
      rw [knownSet_or_one_shiftLeft k hr_lt]; exact Finset.subset_insert r _
    have hr1 : r ∈ knownSet sys.nRows k1 := by
      rw [knownSet_or_one_shiftLeft k hr_lt]; exact Finset.mem_insert_self r _
    obtain ⟨steps', k', hcheck', hsub', hset', hrest'⟩ :=
      ih k1 (fun x hx => hrs x (by simp [hx])) (fun x hx => hsub1.symm ▸ hmem x (by simp [hx]))
    refine ⟨.xor r srcs :: steps', k', by simp [checkSteps, hstep, hcheck'],
      hsub'.trans hsub1, hset1.trans hset', ?_⟩
    rintro x (rfl | hx)
    · exact mem_knownSet_iff.mp (hset' hr1)
    · exact hrest' x hx

private theorem checkStep_carryToStep (sys : LinearCarrySystem)
    (k : BitVec sys.nRows) (rel : CarryRel)
    (hdst : carryDstIdx rel < sys.nRows)
    (hpre : ∀ r ∈ carryPreIndices rel, k.getLsbD r = true)
    (hmem : rel ∈ sys.carries) :
    checkStep sys k (carryToStep rel) = some (k ||| (1#sys.nRows <<< carryDstIdx rel)) := by
  have hc := hasCarry_of_mem hmem
  cases rel with
  | carry2 dst x y =>
    simp [carryToStep, carryDstIdx, checkStep, hdst, hc,
      hpre x (by simp [carryPreIndices]), hpre y (by simp [carryPreIndices])]
  | carry3 dst x y cin =>
    simp [carryToStep, carryDstIdx, checkStep, hdst, hc,
      hpre x (by simp [carryPreIndices]), hpre y (by simp [carryPreIndices]),
      hpre cin (by simp [carryPreIndices])]

private theorem synth_firing_steps (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    {W : Submodule F2 (Fin sys.nCols → F2)} {seq : List CarryRel}
    (hval : ValidFiring sys W seq) :
    ∀ k : BitVec sys.nRows, knownSubspace sys k = W →
    ∃ steps k',
      checkSteps sys k steps = some k' ∧
      knownSubspace sys k' = fireSubspace sys W seq := by
  induction hval with
  | nil W => intro k hk; exact ⟨[], k, rfl, hk⟩
  | @cons W rel rest hmem hpre hrest ih =>
    intro k hk
    have hpre_mem : ∀ r ∈ carryPreIndices rel, rowVec sys r ∈ knownSubspace sys k :=
      fun r hr => hk.symm ▸ (carryPreRows_le_iff sys).mp hpre r hr
    obtain ⟨stepsPre, kPre, hcheckPre, hsubPre, _, hbitsPre⟩ :=
      synth_rows_steps sys (carryPreIndices rel) k (carryPreIndices_lt (hwf.2.2 rel hmem)) hpre_mem
    have hdst := carryDstIdx_lt (hwf.2.2 rel hmem)
    have hstep := checkStep_carryToStep sys kPre rel hdst hbitsPre hmem
    have hkNext : knownSubspace sys (kPre ||| (1#sys.nRows <<< carryDstIdx rel)) =
        W ⊔ Submodule.span F2 ({carryDstRow sys rel} : Set _) := by
      rw [knownSubspace_or_one_shiftLeft sys kPre hdst, hsubPre, hk, carryDstRow_eq]
    obtain ⟨stepsRest, kFinal, hcheckRest, hsubFinal⟩ :=
      ih (kPre ||| (1#sys.nRows <<< carryDstIdx rel)) hkNext
    exact ⟨stepsPre ++ (carryToStep rel :: stepsRest), kFinal,
      checkSteps_append sys stepsPre (carryToStep rel :: stepsRest) hcheckPre
        (by simp [checkSteps, hstep, hcheckRest]),
      hsubFinal⟩

/--
Whether the reduction I made to 384 basis bits GF(2) vectors
is enough to unlock the target seed? Is my carry modelling not
schizophrenic of abstract algebra and actually grounded?

> LinearCarrySystem → checked_circuit proves completeness
> that if we somehow found a valid guess list, it would lead to a
> real checked circuit

> checked_circuit → LinearCarrySystem proves soundness,
> that a checked circuit would fit to the abstract model we have
-/
public theorem lcs_to_checked_circuit
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (gs : List Nat) (hsol : SolvesNamedIndices sys gs) :
    ∃ circ : Circuit, circ.guesses = gs ∧ circ.check sys = true := by
  obtain ⟨hgs_lt, seq, hval, htarg⟩ := hsol
  obtain ⟨k1, hk1, hset1⟩ := markKnown_of_inBounds sys.obs (0#sys.nRows) hwf.1
  obtain ⟨k2, hk2, hset2⟩ := markKnown_of_inBounds gs k1 hgs_lt
  have hk2_sub : knownSubspace sys k2 =
      Submodule.span F2 ((obsRows sys ∪ gs.toFinset.image (rowVec sys) : Finset _) : Set _) := by
    simp only [knownSubspace, hset2, hset1, knownSet_zero, Finset.empty_union,
      Finset.image_union, obsRows]
  obtain ⟨steps1, k', hcheck1, hsub'⟩ := synth_firing_steps sys hwf hval k2 hk2_sub
  have htarg_mem : ∀ t ∈ sys.targets, rowVec sys t ∈ knownSubspace sys k' := fun t ht =>
    hsub' ▸ htarg (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩)))
  obtain ⟨stepsT, k3, hcheckT, _, _, hbitsT⟩ :=
    synth_rows_steps sys sys.targets k' hwf.2.1 htarg_mem
  refine ⟨{ guesses := gs, steps := steps1 ++ stepsT }, rfl, ?_⟩
  simp only [Circuit.check, hk1, hk2, checkSteps_append sys steps1 stepsT hcheck1 hcheckT,
    List.all_eq_true]
  exact hbitsT

private theorem known_mem_subspace (sys : LinearCarrySystem)
    {k : BitVec sys.nRows} {r : Nat} (hr : k.getLsbD r = true) :
    rowVec sys r ∈ knownSubspace sys k :=
  Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, mem_knownSet_iff.mpr hr, rfl⟩))

private theorem checkSteps_to_validFiring (sys : LinearCarrySystem)
    (steps : List Step) (k k' : BitVec sys.nRows)
    (hcheck : checkSteps sys k steps = some k') :
    ∃ seq,
      ValidFiring sys (knownSubspace sys k) seq ∧
      knownSubspace sys k' = fireSubspace sys (knownSubspace sys k) seq := by
  induction steps generalizing k with
  | nil =>
    simp only [checkSteps, Option.some.injEq] at hcheck
    subst hcheck; exact ⟨[], .nil _, rfl⟩
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some kMid =>
      simp only [hstep] at hcheck
      obtain ⟨seqRest, hvalRest, hsubRest⟩ := ih kMid hcheck
      cases s with
      | xor dst srcs =>
        simp only [checkStep] at hstep
        split at hstep
        · rename_i hcond
          cases hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hdst, hsrcs⟩, hvec⟩ := hcond
          have hdst_mem : rowVec sys dst ∈ knownSubspace sys k := by
            have hsum : rowVec sys dst = (srcs.map (rowVec sys)).sum := by
              rw [rowVec, ← hvec, bvToVec_foldl_xor, bvToVec_zero, zero_add]
            rw [hsum]
            exact Submodule.list_sum_mem _ fun v hv => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
              exact known_mem_subspace sys (hsrcs r hr)
          have hmid : knownSubspace sys (k ||| (1#sys.nRows <<< dst)) = knownSubspace sys k := by
            rw [knownSubspace_or_one_shiftLeft sys k hdst,
                sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem.mpr hdst_mem)]
          exact ⟨seqRest, hmid ▸ hvalRest, hmid ▸ hsubRest⟩
        · cases hstep
      | carry2 dst x y =>
        simp only [checkStep] at hstep
        split at hstep
        · rename_i hcond
          cases hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨hdst, hx⟩, hy⟩, hmem⟩ := hcond
          have hpre : Submodule.span F2 (carryPreRows sys (.carry2 dst x y) : Set _) ≤
              knownSubspace sys k :=
            (carryPreRows_le_iff sys).mpr fun r hr => by
              simp only [carryPreIndices, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> exact known_mem_subspace sys ‹_›
          have hmid := knownSubspace_or_one_shiftLeft sys k hdst
          exact ⟨.carry2 dst x y :: seqRest,
            .cons (mem_of_hasCarry_local hmem) hpre (hmid ▸ hvalRest),
            by simpa [fireSubspace, carryDstRow, hmid] using hsubRest⟩
        · cases hstep
      | carry3 dst x y cin =>
        simp only [checkStep] at hstep
        split at hstep
        · rename_i hcond
          cases hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨⟨hdst, hx⟩, hy⟩, hcin⟩, hmem⟩ := hcond
          have hpre : Submodule.span F2 (carryPreRows sys (.carry3 dst x y cin) : Set _) ≤
              knownSubspace sys k :=
            (carryPreRows_le_iff sys).mpr fun r hr => by
              simp only [carryPreIndices, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> exact known_mem_subspace sys ‹_›
          have hmid := knownSubspace_or_one_shiftLeft sys k hdst
          exact ⟨.carry3 dst x y cin :: seqRest,
            .cons (mem_of_hasCarry_local hmem) hpre (hmid ▸ hvalRest),
            by simpa [fireSubspace, carryDstRow, hmid] using hsubRest⟩
        · cases hstep

public theorem checked_circuit_to_lcs
    (sys : LinearCarrySystem) (circ : Circuit)
    (hcheck : circ.check sys = true) :
    SolvesNamedIndices sys circ.guesses := by
  unfold Circuit.check at hcheck
  cases h1 : markKnown sys.nRows sys.obs (0#sys.nRows) with
  | none => simp [h1] at hcheck
  | some k1 =>
    simp only [h1] at hcheck
    cases h2 : markKnown sys.nRows circ.guesses k1 with
    | none => simp [h2] at hcheck
    | some k2 =>
      simp only [h2] at hcheck
      cases h3 : checkSteps sys k2 circ.steps with
      | none => simp [h3] at hcheck
      | some k3 =>
        simp only [h3, List.all_eq_true] at hcheck
        obtain ⟨_, hset1⟩ := markKnown_eq_some sys.obs (0#sys.nRows) k1 h1
        obtain ⟨hgs_lt, hset2⟩ := markKnown_eq_some circ.guesses k1 k2 h2
        have hk2_sub : knownSubspace sys k2 =
            Submodule.span F2
              ((obsRows sys ∪ circ.guesses.toFinset.image (rowVec sys) : Finset _) : Set _) := by
          simp only [knownSubspace, hset2, hset1, knownSet_zero, Finset.empty_union,
            Finset.image_union, obsRows]
        obtain ⟨seq, hval, hsub3⟩ := checkSteps_to_validFiring sys circ.steps k2 k3 h3
        refine ⟨hgs_lt, seq, hk2_sub ▸ hval, ?_⟩
        rw [← hk2_sub, ← hsub3, Submodule.span_le]
        intro v hv
        simp only [targetRows, Finset.coe_image, Set.mem_image, Finset.mem_coe,
          List.mem_toFinset] at hv
        obtain ⟨t, ht, rfl⟩ := hv
        exact known_mem_subspace sys (hcheck t ht)

-- ============================================================================
-- 4. CircuitIRFast, Conjecture 1a, and Conjecture 1c
-- ============================================================================

/--
Characterization of what we mean by "cost". Very useful for later proofs that
invokes CSlib's cost constraints for RNG.

A decoder of search size N belongs to CircuitIRFast if there is a verified circuit
circ with k guessed bits.
-/
@[expose] public def CircuitIRFast : DecoderXoro :=
  fun N decode =>
    ∃ (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (mkXoroshiroSolution circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

/-- Replace the body below with `rfl` or your `Definition.lean` bridge lemma
    connecting `next64Double` and `CircuitIR.Xoroshiro`. -/
private theorem next64Double_eq_xoroshiro (s : In2) :
    next64Double s = Xoroshiro s :=
  sorry

/--
If there exists a valid CircuitIRFast, then the number of guesses it will
take is at most 2 ^ guess bits.
-/
public theorem circuit_check_gives_haveToGuess
    (circ : Circuit) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes next64Double CircuitIRFast (2 ^ circ.guesses.length) := by
  let sol := mkXoroshiroSolution circ h
  refine ⟨fun out g => sol.reconstruct out (BitVec.ofFin g),
    ⟨circ, h, rfl, rfl⟩, fun s => ?_⟩
  refine ⟨(sol.witness s).toFin, ?_⟩
  rw [BitVec.ofFin_toFin, next64Double_eq_xoroshiro s]
  exact sol.complete s

/--
Finally, the actual meat.
> assuming `AllowsRawUnrank UFast`, any set `G` of `≤ k` linear combinations
> of seed and carry bits that uniquely determines the state in our math model
> compiles into an executable `CircuitIRFast` decoder that cracks Xoroshiro
> in at most `2^k` guesses
-/
theorem Conjecture1a_NoPrune_LCSRealizability :
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → F2)),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes next64Double CircuitIRFast (2 ^ k) := by
  intro k G hcard hsol
  obtain ⟨gs, hlen, hgs_lt, hgs_sol⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem xoroshiroSystem_wf G hsol
  let gs' := gs ++ List.replicate (k - gs.length) 0
  have hgs'_len : gs'.length = k := by
    simp only [gs', List.length_append, List.length_replicate]; omega
  have hgs'_lt : ∀ r ∈ gs', r < xoroshiroSystem.nRows := by
    intro r hr
    simp only [gs', List.mem_append, List.mem_replicate] at hr
    rcases hr with h1 | ⟨_, rfl⟩
    · exact hgs_lt r h1
    · decide
  have hgs'_sol : SolvesNamedIndices xoroshiroSystem gs' := by
    refine ⟨hgs'_lt, solvesLCS_of_span_le xoroshiroSystem ?_ hgs_sol⟩
    apply Submodule.span_mono
    exact Finset.coe_subset.mpr (Finset.union_subset_union_right (Finset.image_subset_image (by
      intro r hr
      simp only [gs', List.mem_toFinset, List.mem_append] at hr ⊢
      exact Or.inl hr)))
  obtain ⟨circ, hguesses, hcheck⟩ :=
    lcs_to_checked_circuit xoroshiroSystem xoroshiroSystem_wf gs' hgs'_sol
  have hlen_circ : circ.guesses.length = k := by rw [hguesses, hgs'_len]
  rw [← hlen_circ]
  exact circuit_check_gives_haveToGuess circ hcheck

-- Extracts active bit indices, skipping 64-bit registers `7` and `11`
-- and indexing `mask`
public def maskGuessIndices (mask : BitVec 768) : List Nat :=
  (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)

private def flipReg (r : Nat) : Nat :=
  (11 - r / 64) * 64 + r % 64

private theorem flipReg_lt {r : Nat} (hr : r < 768) : flipReg r < 768 := by
  unfold flipReg; omega

private theorem flipReg_invol {r : Nat} (hr : r < 768) : flipReg (flipReg r) = r := by
  unfold flipReg; omega

private def maskOfIndices (gs : List Nat) : Mask :=
  (BitVec.ofBoolListLE (List.ofFn (n := 768) fun j => decide (flipReg j.val ∈ gs))).cast
    (by simp)

private theorem getLsbD_maskOfIndices (gs : List Nat) {j : Nat} (hj : j < 768) :
    (maskOfIndices gs).getLsbD j = decide (flipReg j ∈ gs) := by
  simp [maskOfIndices, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, hj]

private theorem mem_maskGuessIndices_maskOfIndices (gs : List Nat) (r : Nat) :
    r ∈ maskGuessIndices (maskOfIndices gs) ↔
      r ∈ gs ∧ r < 768 ∧ r / 64 ≠ 7 ∧ r / 64 ≠ 11 := by
  simp only [maskGuessIndices, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨hr, ⟨h7, h11⟩, hbit⟩
    change (maskOfIndices gs).getLsbD (flipReg r) = true at hbit
    rw [getLsbD_maskOfIndices gs (flipReg_lt hr), decide_eq_true_eq, flipReg_invol hr] at hbit
    exact ⟨hbit, hr, h7, h11⟩
  · rintro ⟨hrgs, hr, h7, h11⟩
    refine ⟨hr, ⟨h7, h11⟩, ?_⟩
    change (maskOfIndices gs).getLsbD (flipReg r) = true
    rw [getLsbD_maskOfIndices gs (flipReg_lt hr), decide_eq_true_eq, flipReg_invol hr]
    exact hrgs

/--
All of them are equivilent:
1. There exists any set `G` of at most `k` linear combinations of seed
   and carry bits that solves the carry system.
2. There exists a concrete `BitVec 768` mask selecting at most
   `k` active wires (excluding registers `7` and `11`) that solves the system.
3. There exists a verified `Circuit` with at most `k` guesses
   that passes `circ.check xoroshiroSystem`.
-/
theorem Conjecture1c_MaskSufficiency :
  ∀ (k : Nat),
    ((∃ G : Finset (Fin xoroshiroSystem.nCols → F2),
      G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) ↔
    (∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k)) ∧
    ((∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k) ↔
    (∃ circ : Circuit,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k)) := by
  intro k
  have h12 :
      (∃ G : Finset (Fin xoroshiroSystem.nCols → F2),
        G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) →
      (∃ m : Mask,
        SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
        (maskGuessIndices m).length ≤ k) := by
    rintro ⟨G, hcard, hsol⟩
    obtain ⟨gs, hlen, hgs_lt, hgs_sol⟩ :=
      named_mask_optimal_of_linear_guess xoroshiroSystem xoroshiroSystem_wf G hsol
    refine ⟨maskOfIndices gs, ⟨?_, ?_⟩, ?_⟩
    · intro r hr
      exact ((mem_maskGuessIndices_maskOfIndices gs r).mp hr).2.1
    · apply solvesLCS_of_span_le xoroshiroSystem _ hgs_sol
      apply Submodule.span_mono
      apply Finset.coe_subset.mpr
      intro v hv
      simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset] at hv ⊢
      rcases hv with hv | ⟨r, hr, rfl⟩
      · exact Or.inl hv
      · have hrlt : r < 768 := hgs_lt r hr
        by_cases h7 : r / 64 = 7
        · left
          simp only [obsRows, Finset.mem_image, List.mem_toFinset, xoroshiroSystem,
            List.mem_append, List.mem_range']
          exact ⟨r, Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩
        · by_cases h11 : r / 64 = 11
          · left
            simp only [obsRows, Finset.mem_image, List.mem_toFinset, xoroshiroSystem,
              List.mem_append, List.mem_range']
            exact ⟨r, Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩
          · right
            exact ⟨r, (mem_maskGuessIndices_maskOfIndices gs r).mpr ⟨hr, hrlt, h7, h11⟩, rfl⟩
    · have hnodup : (maskGuessIndices (maskOfIndices gs)).Nodup :=
        List.Nodup.filter _ List.nodup_range
      have hsub : (maskGuessIndices (maskOfIndices gs)).toFinset ⊆ gs.toFinset := by
        intro r hr
        simp only [List.mem_toFinset] at hr ⊢
        exact ((mem_maskGuessIndices_maskOfIndices gs r).mp hr).1
      calc (maskGuessIndices (maskOfIndices gs)).length
          = (maskGuessIndices (maskOfIndices gs)).toFinset.card :=
              (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ gs.toFinset.card := Finset.card_le_card hsub
        _ ≤ gs.length := List.toFinset_card_le gs
        _ ≤ G.card := hlen
        _ ≤ k := hcard
  have h23 :
      (∃ m : Mask,
        SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
        (maskGuessIndices m).length ≤ k) →
      (∃ circ : Circuit,
        circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k) := by
    rintro ⟨m, hsol, hlen⟩
    obtain ⟨circ, hguesses, hcheck⟩ :=
      lcs_to_checked_circuit xoroshiroSystem xoroshiroSystem_wf (maskGuessIndices m) hsol
    exact ⟨circ, hcheck, hguesses ▸ hlen⟩
  have h31 :
      (∃ circ : Circuit,
        circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k) →
      (∃ G : Finset (Fin xoroshiroSystem.nCols → F2),
        G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) := by
    rintro ⟨circ, hcheck, hlen⟩
    obtain ⟨_, hsol⟩ := checked_circuit_to_lcs xoroshiroSystem circ hcheck
    refine ⟨circ.guesses.toFinset.image (rowVec xoroshiroSystem), ?_, hsol⟩
    calc (circ.guesses.toFinset.image (rowVec xoroshiroSystem)).card
        ≤ circ.guesses.toFinset.card := Finset.card_image_le
      _ ≤ circ.guesses.length := List.toFinset_card_le circ.guesses
      _ ≤ k := hlen
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩
