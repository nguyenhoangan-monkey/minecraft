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






theorem finrank_sup_span_singleton_of_not_mem {n : Nat}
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

theorem finrank_sup_codim_le {n : Nat}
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


theorem carryPreRows_eq (sys : LinearCarrySystem) (rel : CarryRel) :
    carryPreRows sys rel = (carryPreIndices rel).toFinset.image (rowVec sys) := by
  cases rel <;> ext v <;> simp [carryPreRows, carryPreIndices]

theorem carryPreIndices_lt {nRows : Nat} {rel : CarryRel}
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

theorem carryPreRows_le_iff (sys : LinearCarrySystem)
    {W : Submodule F2 (Fin sys.nCols → F2)} {rel : CarryRel} :
    Submodule.span F2 (carryPreRows sys rel : Set _) ≤ W ↔
      ∀ r ∈ carryPreIndices rel, rowVec sys r ∈ W := by
  rw [carryPreRows_eq, Submodule.span_le]
  simp [Set.subset_def]

theorem add_indices_greedy (sys : LinearCarrySystem)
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

theorem greedy_exchange_seq (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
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
