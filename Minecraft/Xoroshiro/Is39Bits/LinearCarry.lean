module

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Minecraft.Reconstructor
public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth
public import Minecraft.Xoroshiro.Is39Bits.Definition

-- # 2. why we can decompose xoroshiro to "768 bits" and
-- # why a global, non-pruning search will NOT yield 39 bits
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

-- Ok so ZMod 2 is a computable representation of GF(2)
theorem f2_is_galoisField2 : Nonempty (F2 ≃+* GaloisField 2 1) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact ⟨(GaloisField.equivZmodP 2).symm.toRingEquiv⟩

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

-- This is where our proposed solution, 12 exposed 64-bit planes go
@[expose] public def rowVec (sys : LinearCarrySystem) (r : Nat) : Fin sys.nCols → F2 :=
  bvToVec (sys.row r)

-- And this is the internal representation as 384-bit GF(2) vector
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
def carryInBounds (nRows : Nat) : CarryRel → Prop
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

-- Hint, use Submodule.finrank_sup_add_finrank_inf_eq

/--
Proving the propagation via induction. Explaining what would a valid rule
does make us understand infinitely more than the actual proposition:

> there's carry operations to process (cons):
    - does the gates exist?
    - if the input bits is missing, then this is not valid, cancel
    - else, "expand the subspace", learn a new XOR combination, then continue cons-ing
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
Whether the reduction I made to 384 basis bits GF(2) vectors
is enough to unlock the target seed? Is my carry modelling not
schizophrenic of abstract algebra and actually grounded?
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

-- Hint: use finrank_span_finset_le_card and Module.card_eq_pow_finrank

/--
Ok, enough babbling. we need to verify that our abstract construction is
equivilent to the concrete circuits that we have.
-/
public theorem xoroshiroSystem_wf : SystemWellFormed xoroshiroSystem :=
  sorry


/--
Being clever with XOR equations never beats just picking plain wires
from the 768-wire list. So don't even try to hand-pick a the list of
wires in hoping that Z3 would lead to a better solution
-/
public theorem named_mask_optimal_of_linear_guess
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (G : Finset (Fin sys.nCols → F2))
    (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card :=
  sorry

-- The full XOR-span of all 768 named trace wires
-- everything reachable from them linearly
public abbrev NamedSpan (sys : LinearCarrySystem) :
    Submodule F2 (Fin sys.nCols → F2) :=
  Submodule.span F2 (namedRows sys)

-- Subspace: Observed output wires are just a subset of the named wires,
-- so their span sits inside `NamedSpan`.
theorem obsRows_subset_namedRows
    (sys : LinearCarrySystem)
    (hwf : SystemWellFormed sys) :
    obsRows sys ⊆ namedRows sys :=
  Finset.image_subset_image (by intro r; simpa using hwf.1 r)

-- Subspace: Intersecting with `NamedSpan` distributes over `⊔`,
-- so guess bits outside the 768-wire subspace can't combine with observed wires.
public theorem obs_sup_guess_inf_named
    (sys : LinearCarrySystem)
    (hwf : SystemWellFormed sys)
    (G : Finset (Fin sys.nCols → F2)) :
    (Submodule.span F2 (obsRows sys) ⊔ Submodule.span F2 G) ⊓ NamedSpan sys =
      Submodule.span F2 (obsRows sys) ⊔ (Submodule.span F2 G ⊓ NamedSpan sys) :=
  sup_inf_assoc_of_le _
    (Submodule.span_mono (by exact_mod_cast obsRows_subset_namedRows sys hwf))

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
  sorry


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
    ∃ circ : Circuit, circ.guesses = gs ∧ circ.check sys = true :=
  sorry

public theorem checked_circuit_to_lcs
    (sys : LinearCarrySystem) (circ : Circuit)
    (hcheck : circ.check sys = true) :
    SolvesNamedIndices sys circ.guesses :=
  sorry


/--
The anticheat bound, you can't smuggle complex calcs here as O(1).

You are not allowed to fuck around with calc, you are only allowed to
convert guess index to k-bit guess vector for an external algo to evaluate
-/
public abbrev UnrankerClass := ∀ (N k : Nat), (Out2 → Fin N → BitVec k) → Prop

/--
Whatever 'fast' means in your rulebook, reading a loop counter in binary
has to count as free and O(1)

> Note: Without a sanity check of what is sticked to UFast, someone could
plug in a bogus rulebook where literally nothing is allowed
-/
public def AllowsRawUnrank (UFast : UnrankerClass) : Prop :=
  ∀ (k : Nat), UFast (2 ^ k) k (fun _ g => BitVec.ofFin g)


/--
Characterization of what we mean by "cost". Very useful for later proofs that
invokes CSlib's cost constraints for RNG.

A decoder of search size  N belongs to CircuitIRFast if there is a verified circuit
circ with k guessed bits.
-/
@[expose] public def CircuitIRFast : DecoderXoro :=
  fun N decode =>
    ∃ (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (mkXoroshiroSolution circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))


/--
Finally, the actual meat.
> assuming `AllowsRawUnrank UFast`, any set `G` of `≤ k` linear combinations
> of seed and carry bits that uniquely determines the state in our math model
> compiles into an executable `CircuitIRFast` decoder that cracks Xoroshiro
> in at most `2^k` guesses

This informally implies:
> Searching for a 39-bit guess mask or annealing 40-bit masks in Python using Z3
> is computationally unviable because each candidate mask requires
> an expensive black-box SMT check over a massive search space.
-/
public def Conjecture1a_NoPrune_LCSRealizability (UFast : UnrankerClass) : Prop :=
  AllowsRawUnrank UFast →
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → F2)),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes next64Double CircuitIRFast (2 ^ k)

public theorem conjecture1a_noprune_holds (UFast : UnrankerClass) :
    Conjecture1a_NoPrune_LCSRealizability UFast :=
  sorry
