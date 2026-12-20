module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Minecraft.Computability.CircuitIR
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

public abbrev TraceVec (sys : ArxGf2System) := Fin sys.nCols → ZMod 2
public abbrev WireSubspace (sys : ArxGf2System) := Submodule (ZMod 2) (TraceVec sys)

public noncomputable abbrev dim2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (M : Submodule (ZMod 2) V) : Nat :=
  Module.finrank (ZMod 2) ↥M

@[expose] public def carryWiresInRange (nRows : Nat) : CarryRel → Prop
  | .carry2 dst x y     => dst < nRows ∧ x < nRows ∧ y < nRows
  | .carry3 dst x y cin => dst < nRows ∧ x < nRows ∧ y < nRows ∧ cin < nRows

/--
Observed wires, target wires, and carry gates all lie inside the GF(2) trace.
That is the hypothesis for matching the abstract carry system with a concrete
Xoroshiro circuit.
-/
public structure SystemWellFormed (sys : ArxGf2System) : Prop where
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
@[expose] public def determinedWireSpan (sys : ArxGf2System) (rs : List Nat) : WireSubspace sys :=
  Submodule.span (ZMod 2) ((rs.toFinset.image (seedCarryVector sys) : Finset _))

public abbrev obsSpan (sys : ArxGf2System) : WireSubspace sys :=
  determinedWireSpan sys sys.obs

public abbrev targetSpan (sys : ArxGf2System) : WireSubspace sys :=
  determinedWireSpan sys sys.targets

public abbrev finsetSpan (sys : ArxGf2System) (G : Finset (TraceVec sys)) : WireSubspace sys :=
  Submodule.span (ZMod 2) (G : Set (TraceVec sys))

@[simp] public lemma rowSpan_nil (sys : ArxGf2System) : determinedWireSpan sys [] = ⊥ := by
  simp [determinedWireSpan]

@[simp] public lemma rowSpan_cons (sys : ArxGf2System) (r : Nat) (rs : List Nat) :
    determinedWireSpan sys (r :: rs) =
      Submodule.span (ZMod 2) {seedCarryVector sys r} ⊔ determinedWireSpan sys rs := by
  simp only [determinedWireSpan, List.toFinset_cons, Finset.image_insert, Finset.coe_insert,
    Set.insert_eq, Submodule.span_union]

@[simp] public lemma rowSpan_append (sys : ArxGf2System) (rs₁ rs₂ : List Nat) :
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
public lemma rowSpan_le_iff {sys : ArxGf2System} {rs : List Nat} {M : WireSubspace sys} :
    determinedWireSpan sys rs ≤ M ↔ ∀ r ∈ rs, seedCarryVector sys r ∈ M := by
  simp [determinedWireSpan, Submodule.span_le, Set.subset_def]

public lemma carryInputs_below_nRows {n : Nat} {rel : CarryRel} (h : carryWiresInRange n rel) :
    ∀ r ∈ carryPreIndices rel, r < n := by
  cases rel <;> simp_all [carryPreIndices, carryWiresInRange]
