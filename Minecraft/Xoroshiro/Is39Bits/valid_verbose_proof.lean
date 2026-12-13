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
-- aka the abstract representation of seed bits + carry bits
@[expose] public def rowVec (sys : LinearCarrySystem) (r : Nat) : Fin sys.nCols → F2 :=
  bvToVec (sys.row r)

-- This is where our proposed solution, 12 exposed 64-bit planes go
-- aka this is the abstract representation of the state of xoroshiro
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

-- CHANGED: repetition in the proofs make defining this valuable
public def carryDstSpan (sys : LinearCarrySystem) (rel : CarryRel) :
    Submodule F2 (Fin sys.nCols → F2) :=
  Submodule.span F2 ({carryDstRow sys rel} : Set (Fin sys.nCols → F2))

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

-- CHANGED
public def fireSubspace (sys : LinearCarrySystem)
    (W0 : Submodule F2 (Fin sys.nCols → F2))
    (seq : List CarryRel) : Submodule F2 (Fin sys.nCols → F2) :=
  seq.foldl (fun W rel => W ⊔ carryDstSpan sys rel) W0

@[simp] theorem fireSubspace_nil (sys : LinearCarrySystem)
    (W0 : Submodule F2 (Fin sys.nCols → F2)) :
    fireSubspace sys W0 [] = W0 := rfl

@[simp] theorem fireSubspace_cons (sys : LinearCarrySystem)
    (W0 : Submodule F2 (Fin sys.nCols → F2)) (rel : CarryRel) (rest : List CarryRel) :
    fireSubspace sys W0 (rel :: rest) =
      fireSubspace sys (W0 ⊔ carryDstSpan sys rel) rest := rfl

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
public def carryPreIndices : CarryRel → List Nat
  | .carry2 _ x y     => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

-- CHANGED
public inductive ValidFiring (sys : LinearCarrySystem) :
    Submodule F2 (Fin sys.nCols → F2) → List CarryRel → Prop
  | nil (W) : ValidFiring sys W []
  | cons {W rel rest}
      (hmem : rel ∈ sys.carries)
      (hpre : ∀ r ∈ carryPreIndices rel, rowVec sys r ∈ W)
      (hrest : ValidFiring sys (W ⊔ carryDstSpan sys rel) rest) :
      ValidFiring sys W (rel :: rest)

/--
Does this specific guess set G suffice to fire carries and linearly
recover all 128 seed bits?
-/
@[expose] public def SolvesLCS (sys : LinearCarrySystem)
    (G : Finset (Fin sys.nCols → F2)) : Prop :=
  ∃ seq,
    let W0 := Submodule.span F2 ((obsRows sys ∪ G) : Set (Fin sys.nCols → F2))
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






theorem finrank_sup_codim_le {n : Nat}
    {P Q : Submodule F2 (Fin n → F2)} (hPQ : P ≤ Q) (D : Submodule F2 (Fin n → F2)) :
    Module.finrank F2 ↥(Q ⊔ D) + Module.finrank F2 P ≤
      Module.finrank F2 ↥(P ⊔ D) + Module.finrank F2 Q := by
  linarith [Submodule.finrank_sup_add_finrank_inf_eq P D,
            Submodule.finrank_sup_add_finrank_inf_eq Q D,
            Submodule.finrank_mono (inf_le_inf_right D hPQ)]

-- simplification strategies of the cons-list
public def rowSpan (sys : LinearCarrySystem) (rs : List Nat) :
    Submodule F2 (Fin sys.nCols → F2) :=
  Submodule.span F2 ((rs.toFinset.image (rowVec sys) : Finset _))

@[simp] theorem rowSpan_nil (sys : LinearCarrySystem) :
    rowSpan sys [] = ⊥ := by
  simp [rowSpan]

@[simp] theorem rowSpan_cons (sys : LinearCarrySystem) (r : Nat) (rs : List Nat) :
    rowSpan sys (r :: rs) = Submodule.span F2 {rowVec sys r} ⊔ rowSpan sys rs := by
  simp only [rowSpan, List.toFinset_cons, Finset.image_insert, Finset.coe_insert,
    Set.insert_eq, Submodule.span_union]

@[simp] theorem rowSpan_append (sys : LinearCarrySystem) (rs₁ rs₂ : List Nat) :
    rowSpan sys (rs₁ ++ rs₂) = rowSpan sys rs₁ ⊔ rowSpan sys rs₂ := by
  simp only [rowSpan, List.toFinset_append, Finset.image_union, Finset.coe_union,
    Submodule.span_union]

theorem carryPreIndices_lt {n : Nat} {rel : CarryRel} (h : carryInBounds n rel) :
    ∀ r ∈ carryPreIndices rel, r < n := by
  cases rel <;> simp_all [carryPreIndices, carryInBounds]

theorem rowSpan_le_iff {sys : LinearCarrySystem} {rs : List Nat}
    {M : Submodule F2 (Fin sys.nCols → F2)} :
    rowSpan sys rs ≤ M ↔ ∀ r ∈ rs, rowVec sys r ∈ M := by
  simp [rowSpan, Submodule.span_le, Set.subset_def]


/--
Steinitz exchange lemma is used here:

Over GF(2) of seed bits + carry bits, the internal state of xoroshiro
forms a spanning set for the reachable linear equations.

For any set of equations or guess rows S smaller than that spanning set,
there is a set of vectors from the 768 trace rows outside S that can be
added to S to make S spanning as well, within the dimension budget.
-/
theorem add_indices_greedy (sys : LinearCarrySystem)
    (rs : List Nat) (hrs : ∀ r ∈ rs, r < sys.nRows)
    (U W : Submodule F2 (Fin sys.nCols → F2))
    (hUW : U ≤ W)
    (hmemW : rowSpan sys rs ≤ W) :
    ∃ add : List Nat,
      (∀ r ∈ add, r < sys.nRows) ∧
      rowSpan sys rs ≤ U ⊔ rowSpan sys add ∧
      U ⊔ rowSpan sys add ≤ W ∧
      Module.finrank F2 ↥(U ⊔ rowSpan sys add) = Module.finrank F2 U + add.length := by
  induction rs generalizing U with
  | nil => exact ⟨[], by rw [rowSpan_nil, sup_bot_eq]; simp [hUW]⟩
  | cons r _ ih =>
    rw [List.forall_mem_cons] at hrs
    rw [rowSpan_cons, sup_le_iff] at hmemW
    by_cases hrU : rowVec sys r ∈ U
    · obtain ⟨add, hadd_lt, hrest_in, hle, hrank⟩ := ih hrs.2 U hUW hmemW.2
      exact ⟨add, hadd_lt, by simp [Submodule.mem_sup_left hrU, hrest_in], hle, hrank⟩
    · let U1 := U ⊔ Submodule.span F2 {rowVec sys r}
      obtain ⟨add, _, hrest_in, _, hrank⟩ :=
        ih hrs.2 U1 (sup_le hUW hmemW.1) hmemW.2
      have hspan : U ⊔ rowSpan sys (r :: add) = U1 ⊔ rowSpan sys add := by
        simp only [rowSpan_cons, U1, sup_assoc]
      refine ⟨r :: add, ?bounds, ?cover, ?sub, ?rank⟩
      case bounds =>
        grind
      case cover =>
        simp only [rowSpan_cons, U1] at hrest_in ⊢
        order
      case sub =>
        rwa [hspan]
      case rank =>
        rw [hspan, hrank, Submodule.finrank_sup_span_singleton hrU, List.length_cons]
        omega

/--
I'm gonna be frank. I don't understand wtf is

> "greedily replace an arbitrary linear subspace of guesses
with individual named rows (wires) without increasing the total number of guesses"

so I don't just going to pretend.
-/
theorem greedy_exchange_seq (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    {W : Submodule F2 (Fin sys.nCols → F2)} {seq : List CarryRel}
    (hval : ValidFiring sys W seq)
    (htarg : Submodule.span F2 (targetRows sys) ≤ fireSubspace sys W seq) :
    ∀ U : Submodule F2 (Fin sys.nCols → F2), U ≤ W →
    ∃ gs : List Nat,
      (∀ r ∈ gs, r < sys.nRows) ∧
      ValidFiring sys (U ⊔ rowSpan sys gs) seq ∧
      Submodule.span F2 (targetRows sys) ≤ fireSubspace sys (U ⊔ rowSpan sys gs) seq ∧
      gs.length + Module.finrank F2 U ≤ Module.finrank F2 W := by
  induction hval with
  | nil W =>
    intro U hUW
    obtain ⟨gs, hgs_lt, hin, hle, hrank⟩ :=
      add_indices_greedy sys sys.targets hwf.2.1 U W hUW htarg
    exact ⟨gs, hgs_lt, .nil _, hin, by linarith [Submodule.finrank_mono hle]⟩
  | @cons W rel _ hmem hpre _ ih =>
    intro U hUW
    obtain ⟨add1, hadd1_lt, hadd1_in, hadd1_le, hadd1_rank⟩ :=
      add_indices_greedy sys (carryPreIndices rel) (carryPreIndices_lt (hwf.2.2 rel hmem))
        U W hUW (rowSpan_le_iff.mpr hpre)
    obtain ⟨add2, hadd2_lt, hval2, htarg2, hrank2⟩ :=
      ih htarg _ (sup_le_sup_right hadd1_le _)
    have hEq : U ⊔ rowSpan sys (add1 ++ add2) ⊔ carryDstSpan sys rel =
        U ⊔ rowSpan sys add1 ⊔ carryDstSpan sys rel ⊔ rowSpan sys add2 := by
      rw [rowSpan_append]; ac_rfl
    refine ⟨add1 ++ add2, ?bounds, ?valid, ?target, ?rank⟩
    case bounds =>
      grind
    case valid =>
      refine .cons hmem (rowSpan_le_iff.mp ?_) (by rwa [hEq])
      rw [rowSpan_append]
      order
    case target =>
      rwa [fireSubspace_cons, hEq]
    case rank =>
      simp only [List.length_append]
      linarith [finrank_sup_codim_le hadd1_le (carryDstSpan sys rel)]

public theorem named_mask_optimal_of_linear_guess
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (G : Finset (Fin sys.nCols → F2))
    (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card := by
  obtain ⟨seq, hval, htarg⟩ := hsol
  simp only [Submodule.span_union] at hval htarg
  set O := Submodule.span F2 (↑(obsRows sys) : Set (Fin sys.nCols → F2))
  obtain ⟨gs, hgs_lt, hval', htarg', hrank'⟩ :=
    greedy_exchange_seq sys hwf hval htarg O le_sup_left
  have hlen : gs.length ≤ G.card := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq O (Submodule.span F2 G)
    have h2 := finrank_span_finset_le_card (R := F2) G
    dsimp only [Set.finrank] at h2
    omega
  refine ⟨gs, hlen, hgs_lt, seq, ?_, ?_⟩ <;>
    (rwa [Submodule.span_union])








-- ============================================================
-- 1. BitVec ↔ F2 bridge & knownSubspace
-- ============================================================

theorem bvToVec_zero {n : Nat} : bvToVec (0#n) = 0 := by
  funext i; simp [bvToVec]

theorem bvToVec_xor {n : Nat} (u v : BitVec n) :
    bvToVec (u ^^^ v) = bvToVec u + bvToVec v := by
  funext i
  simp only [bvToVec, BitVec.getLsbD_xor, Pi.add_apply]
  cases u.getLsbD i.val <;> cases v.getLsbD i.val <;> decide

theorem bvToVec_injective {n : Nat} : Function.Injective (@bvToVec n) := fun u v h =>
  BitVec.eq_of_getLsbD_eq fun i hi => by
    have := congrFun h ⟨i, hi⟩
    revert this
    simp only [bvToVec]
    cases u.getLsbD i <;> cases v.getLsbD i <;> decide

theorem bvToVec_foldl_xor (sys : LinearCarrySystem)
    (srcs : List Nat) (acc : BitVec sys.nCols) :
    bvToVec (srcs.foldl (fun a r => a ^^^ sys.row r) acc) =
      bvToVec acc + (srcs.map (rowVec sys)).sum := by
  induction srcs generalizing acc with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, bvToVec_xor, rowVec, add_assoc]

theorem getLsbD_or_one_shiftLeft_local {n : Nat} (m : BitVec n) (r j : Nat) (hr : r < n) :
    (m ||| (1#n <<< r)).getLsbD j = (m.getLsbD j || decide (r = j)) := by
  change (m ||| BitVec.twoPow n r).getLsbD j = _
  simp [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, hr]

def knownSubspace (sys : LinearCarrySystem) (k : BitVec sys.nRows) :
    Submodule F2 (Fin sys.nCols → F2) :=
  Submodule.span F2 (rowVec sys '' {r | k.getLsbD r = true})

theorem known_mem_subspace (sys : LinearCarrySystem) {k : BitVec sys.nRows} {r : Nat}
    (hr : k.getLsbD r = true) : rowVec sys r ∈ knownSubspace sys k :=
  Submodule.subset_span ⟨r, hr, rfl⟩

theorem knownSubspace_zero (sys : LinearCarrySystem) :
    knownSubspace sys (0#sys.nRows) = ⊥ := by
  simp [knownSubspace]

theorem knownSubspace_or_one_shiftLeft (sys : LinearCarrySystem)
    (k : BitVec sys.nRows) {r : Nat} (hr : r < sys.nRows) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r)) =
      knownSubspace sys k ⊔ Submodule.span F2 ({rowVec sys r} : Set _) := by
  have hset : {j | (k ||| (1#sys.nRows <<< r)).getLsbD j = true} =
      insert r {j | k.getLsbD j = true} := by
    ext j; simp; grind
  simp only [knownSubspace, hset, Set.insert_eq, Set.image_union,
    Set.image_singleton, Submodule.span_union]
  exact sup_comm _ _

theorem rowSpan_obs_sup_eq (sys : LinearCarrySystem) (gs : List Nat) :
    rowSpan sys sys.obs ⊔ rowSpan sys gs =
      Submodule.span F2
        ((obsRows sys : Set _) ∪ (gs.toFinset.image (rowVec sys) : Set _)) := by
  simp only [rowSpan, obsRows, Submodule.span_union]

theorem markKnown_eq_some (sys : LinearCarrySystem)
    (rs : List Nat) (k k' : BitVec sys.nRows)
    (h : markKnown sys.nRows rs k = some k') :
    (∀ r ∈ rs, r < sys.nRows) ∧
      knownSubspace sys k' = knownSubspace sys k ⊔ rowSpan sys rs := by
  induction rs generalizing k with
  | nil => simp_all [markKnown]
  | cons r rest ih =>
    simp only [markKnown] at h
    split at h
    · obtain ⟨hrest, hsub⟩ := ih _ h
      refine ⟨by simp_all, ?_⟩
      rw [hsub, knownSubspace_or_one_shiftLeft sys k ‹_›, rowSpan_cons, sup_assoc]
    · cases h

theorem markKnown_exists {n : Nat} (rs : List Nat) (k : BitVec n)
    (hrs : ∀ r ∈ rs, r < n) : ∃ k', markKnown n rs k = some k' := by
  induction rs generalizing k with
  | nil => exact ⟨k, rfl⟩
  | cons r rest ih =>
    simp only [markKnown, hrs r (by simp), ↓reduceIte]
    exact ih _ fun x hx => hrs x (by simp [hx])

theorem markKnown_of_inBounds (sys : LinearCarrySystem)
    (rs : List Nat) (k : BitVec sys.nRows) (hrs : ∀ r ∈ rs, r < sys.nRows) :
    ∃ k', markKnown sys.nRows rs k = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ⊔ rowSpan sys rs :=
  let ⟨k', hk'⟩ := markKnown_exists rs k hrs
  ⟨k', hk', (markKnown_eq_some sys rs k k' hk').2⟩

theorem hasCarry_eq_true {cs : List CarryRel} {rel : CarryRel} :
    hasCarry cs rel = true ↔ rel ∈ cs := by
  induction cs with
  | nil => simp [hasCarry]
  | cons c rest ih =>
    simp only [hasCarry, List.mem_cons]
    split <;> grind

theorem checkSteps_append (sys : LinearCarrySystem)
    (s1 s2 : List Step) {k k1 k2 : BitVec sys.nRows}
    (h1 : checkSteps sys k s1 = some k1)
    (h2 : checkSteps sys k1 s2 = some k2) :
    checkSteps sys k (s1 ++ s2) = some k2 := by
  induction s1 generalizing k with
  | nil => simp_all [checkSteps]
  | cons s ss ih =>
    simp only [List.cons_append, checkSteps] at h1 ⊢
    cases hstep : checkStep sys k s <;> simp_all

-- ============================================================
-- 2. Completeness: LinearCarrySystem → checked Circuit
-- ============================================================

theorem exists_xor_srcs_of_mem_known (sys : LinearCarrySystem)
    (k : BitVec sys.nRows) {v : Fin sys.nCols → F2}
    (hv : v ∈ knownSubspace sys k) :
    ∃ srcs : List Nat,
      (∀ r ∈ srcs, k.getLsbD r = true) ∧ (srcs.map (rowVec sys)).sum = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨[r], by simpa, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨s1, hs1, h1⟩ := ihx
    obtain ⟨s2, hs2, h2⟩ := ihy
    exact ⟨s1 ++ s2, fun r hr => (List.mem_append.mp hr).elim (hs1 r) (hs2 r),
      by simp [h1, h2]⟩
  | smul a _ _ ihx =>
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl
    · exact ⟨[], by simp, by simp⟩
    · simpa using ihx

theorem synth_row_step (sys : LinearCarrySystem)
    (k : BitVec sys.nRows) {dst : Nat}
    (hdst : dst < sys.nRows) (hmem : rowVec sys dst ∈ knownSubspace sys k) :
    ∃ srcs : List Nat,
      checkStep sys k (.xor dst srcs) = some (k ||| (1#sys.nRows <<< dst)) := by
  obtain ⟨srcs, hsrcs, hsum⟩ := exists_xor_srcs_of_mem_known sys k hmem
  refine ⟨srcs, ?_⟩
  have hall : srcs.all (fun r => k.getLsbD r) = true :=
    List.all_eq_true.mpr hsrcs
  have hfold : srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) = sys.row dst := by
    apply bvToVec_injective
    rw [bvToVec_foldl_xor, bvToVec_zero, zero_add]
    exact hsum
  simp [checkStep, hdst, hall, hfold]

theorem synth_rows_steps (sys : LinearCarrySystem)
    (rs : List Nat) (k : BitVec sys.nRows)
    (hrs : ∀ r ∈ rs, r < sys.nRows)
    (hmem : ∀ r ∈ rs, rowVec sys r ∈ knownSubspace sys k) :
    ∃ steps k',
      checkSteps sys k steps = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ∧
      (∀ j, k.getLsbD j = true → k'.getLsbD j = true) ∧
      (∀ r ∈ rs, k'.getLsbD r = true) := by
  induction rs generalizing k with
  | nil => exact ⟨[], k, rfl, rfl, fun _ h => h, by simp⟩
  | cons r rest ih =>
    have hr_lt : r < sys.nRows := hrs r (by simp)
    have hr_mem : rowVec sys r ∈ knownSubspace sys k := hmem r (by simp)
    obtain ⟨srcs, hstep⟩ := synth_row_step sys k hr_lt hr_mem
    let k1 := k ||| (1#sys.nRows <<< r)
    have hsub1 : knownSubspace sys k1 = knownSubspace sys k := by
      rw [knownSubspace_or_one_shiftLeft sys k hr_lt,
          sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hr_mem))]
    have hmono1 : ∀ j, k.getLsbD j = true → k1.getLsbD j = true := fun j hj => by
      simp [k1, BitVec.getLsbD_or, hj]
    have hr1 : k1.getLsbD r = true := by
      simp [k1, getLsbD_or_one_shiftLeft_local k r r hr_lt]
    obtain ⟨steps', k', hcheck', hsub', hmono', hrest'⟩ :=
      ih k1 (fun x hx => hrs x (by simp [hx]))
        (fun x hx => hsub1.symm ▸ hmem x (by simp [hx]))
    refine ⟨.xor r srcs :: steps', k', by simpa [checkSteps, hstep, k1] using hcheck',
      hsub'.trans hsub1, fun j hj => hmono' j (hmono1 j hj), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hmono' x hr1
    · exact hrest' x hx

theorem exists_carry_step (sys : LinearCarrySystem)
    (k : BitVec sys.nRows) (rel : CarryRel)
    (hb : carryInBounds sys.nRows rel)
    (hpre : ∀ r ∈ carryPreIndices rel, k.getLsbD r = true)
    (hmem : rel ∈ sys.carries) :
    ∃ step k',
      checkStep sys k step = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ⊔ carryDstSpan sys rel := by
  have hc := hasCarry_eq_true.mpr hmem
  cases rel with
  | carry2 dst x y =>
    refine ⟨.carry2 dst x y, k ||| (1#sys.nRows <<< dst), ?_,
      knownSubspace_or_one_shiftLeft sys k hb.1⟩
    simp [checkStep, hb.1, hc,
      hpre x (by simp [carryPreIndices]),
      hpre y (by simp [carryPreIndices])]
  | carry3 dst x y cin =>
    refine ⟨.carry3 dst x y cin, k ||| (1#sys.nRows <<< dst), ?_,
      knownSubspace_or_one_shiftLeft sys k hb.1⟩
    simp [checkStep, hb.1, hc,
      hpre x (by simp [carryPreIndices]),
      hpre y (by simp [carryPreIndices]),
      hpre cin (by simp [carryPreIndices])]

theorem synth_firing_steps (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    {W : Submodule F2 (Fin sys.nCols → F2)} {seq : List CarryRel}
    (hval : ValidFiring sys W seq) :
    ∀ k : BitVec sys.nRows, knownSubspace sys k = W →
    ∃ steps k',
      checkSteps sys k steps = some k' ∧
      knownSubspace sys k' = fireSubspace sys W seq := by
  induction hval with
  | nil W => intro k hk; exact ⟨[], k, rfl, hk⟩
  | @cons W rel rest hmem hpre _ ih =>
    intro k hk
    obtain ⟨stepsPre, kPre, hcheckPre, hsubPre, _, hbitsPre⟩ :=
      synth_rows_steps sys (carryPreIndices rel) k
        (carryPreIndices_lt (hwf.2.2 rel hmem)) (fun r hr => hk.symm ▸ hpre r hr)
    obtain ⟨step, kNext, hstep, hkNext⟩ :=
      exists_carry_step sys kPre rel (hwf.2.2 rel hmem) hbitsPre hmem
    obtain ⟨stepsRest, kFinal, hcheckRest, hsubFinal⟩ :=
      ih kNext (by rw [hkNext, hsubPre, hk])
    exact ⟨stepsPre ++ step :: stepsRest, kFinal,
      checkSteps_append sys stepsPre (step :: stepsRest) hcheckPre
        (by simp [checkSteps, hstep, hcheckRest]),
      hsubFinal⟩

public theorem lcs_to_checked_circuit
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (gs : List Nat) (hsol : SolvesNamedIndices sys gs) :
    ∃ circ : Circuit, circ.guesses = gs ∧ circ.check sys = true := by
  obtain ⟨hgs_lt, seq, hval, htarg⟩ := hsol
  obtain ⟨k1, hk1, hsub1⟩ := markKnown_of_inBounds sys sys.obs (0#sys.nRows) hwf.1
  obtain ⟨k2, hk2, hsub2⟩ := markKnown_of_inBounds sys gs k1 hgs_lt
  have hk2_sub : knownSubspace sys k2 =
      Submodule.span F2
        ((obsRows sys : Set _) ∪ (gs.toFinset.image (rowVec sys) : Set _)) := by
    rw [hsub2, hsub1, knownSubspace_zero, bot_sup_eq, rowSpan_obs_sup_eq]
  obtain ⟨steps1, k3, hcheck1, hsub3⟩ := synth_firing_steps sys hwf hval k2 hk2_sub
  have htarg_mem : ∀ r ∈ sys.targets, rowVec sys r ∈ knownSubspace sys k3 := by
    rw [hsub3]
    exact rowSpan_le_iff.mp htarg
  obtain ⟨steps2, k4, hcheck2, _, _, hbits⟩ :=
    synth_rows_steps sys sys.targets k3 hwf.2.1 htarg_mem
  refine ⟨{ guesses := gs, steps := steps1 ++ steps2 }, rfl, ?_⟩
  have hcheck : checkSteps sys k2 (steps1 ++ steps2) = some k4 :=
    checkSteps_append sys steps1 steps2 hcheck1 hcheck2
  simpa [Circuit.check, hk1, hk2, hcheck, List.all_eq_true] using hbits

-- ============================================================
-- 3. Soundness: checked Circuit → LinearCarrySystem
-- ============================================================

theorem checkStep_sound (sys : LinearCarrySystem)
    (k k' : BitVec sys.nRows) (s : Step)
    (hstep : checkStep sys k s = some k') :
    knownSubspace sys k' = knownSubspace sys k ∨
    ∃ rel ∈ sys.carries,
      (∀ r ∈ carryPreIndices rel, rowVec sys r ∈ knownSubspace sys k) ∧
      knownSubspace sys k' = knownSubspace sys k ⊔ carryDstSpan sys rel := by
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
        exact list_sum_mem fun v hv => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
          exact known_mem_subspace sys (hsrcs r hr)
      left
      rw [knownSubspace_or_one_shiftLeft sys k hdst,
          sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hdst_mem))]
    · cases hstep
  | carry2 dst x y =>
    simp only [checkStep] at hstep
    split at hstep
    · rename_i hcond
      cases hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hdst, hx⟩, hy⟩, hmem⟩ := hcond
      refine Or.inr ⟨.carry2 dst x y, hasCarry_eq_true.mp hmem, ?_,
        knownSubspace_or_one_shiftLeft sys k hdst⟩
      intro r hr
      simp only [carryPreIndices, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact known_mem_subspace sys ‹_›
    · cases hstep
  | carry3 dst x y cin =>
    simp only [checkStep] at hstep
    split at hstep
    · rename_i hcond
      cases hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨⟨hdst, hx⟩, hy⟩, hcin⟩, hmem⟩ := hcond
      refine Or.inr ⟨.carry3 dst x y cin, hasCarry_eq_true.mp hmem, ?_,
        knownSubspace_or_one_shiftLeft sys k hdst⟩
      intro r hr
      simp only [carryPreIndices, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact known_mem_subspace sys ‹_›
    · cases hstep

theorem checkSteps_to_validFiring (sys : LinearCarrySystem)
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
      rcases checkStep_sound sys k kMid s hstep with hEq | ⟨rel, hmem, hpre, hEq⟩
      · exact ⟨seqRest, hEq ▸ hvalRest, hEq ▸ hsubRest⟩
      · exact ⟨rel :: seqRest, .cons hmem hpre (hEq ▸ hvalRest), by simpa [hEq] using hsubRest⟩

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
        obtain ⟨_, hsub1⟩ := markKnown_eq_some sys sys.obs (0#sys.nRows) k1 h1
        obtain ⟨hgs_lt, hsub2⟩ := markKnown_eq_some sys circ.guesses k1 k2 h2
        have hk2_sub : knownSubspace sys k2 =
            Submodule.span F2
              ((obsRows sys : Set _) ∪ (circ.guesses.toFinset.image (rowVec sys) : Set _)) := by
          rw [hsub2, hsub1, knownSubspace_zero, bot_sup_eq, rowSpan_obs_sup_eq]
        obtain ⟨seq, hval, hsub3⟩ := checkSteps_to_validFiring sys circ.steps k2 k3 h3
        refine ⟨hgs_lt, seq, hk2_sub ▸ hval, ?_⟩
        rw [← hk2_sub, ← hsub3]
        exact rowSpan_le_iff.mpr fun t ht => known_mem_subspace sys (hcheck t ht)
