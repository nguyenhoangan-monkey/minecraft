module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Span.Basic

public import Minecraft.Xoroshiro.StateRecovery.Definition
public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth

public abbrev Mask := BitVec 768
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

/--
Characterization of what we mean by "cost". Very useful for later proofs that
invokes CSlib's cost constraints for RNG.

A decoder of search size  N belongs to ast if there is a verified circuit
circ with k guessed bits.
-/
@[expose] public def ast : DecoderXoro :=
  fun N decode =>
    ∃ (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (mkXoroshiroSolution circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

public structure VerifiedUnranker {k : Nat} (witness : SeedPair → BitVec k) (N : Nat) where
  valid         : TwoOutputs → BitVec k → Prop
  unrank        : TwoOutputs → Fin N → BitVec k
  witness_valid : ∀ s : SeedPair, valid (From2NextLongs s) (witness s)
  unrank_surj   : ∀ (out : TwoOutputs) (w : BitVec k),
                    valid out w → ∃ g : Fin N, unrank out g = w

/--
The anticheat bound, you can't smuggle complex calcs here as O(1).

You are not allowed to fuck around with calc, you are only allowed to
convert guess index to k-bit guess vector for an external algo to evaluate
-/
public abbrev UnrankerClass := ∀ (N k : Nat), (TwoOutputs → Fin N → BitVec k) → Prop

/--
Whatever 'fast' means in your rulebook, reading a loop counter in binary
has to count as free and O(1)

> Note: Without a sanity check of what is sticked to UFast, someone could
plug in a bogus rulebook where literally nothing is allowed
-/
@[expose] public def AllowsRawUnrank (UFast : UnrankerClass) : Prop :=
  ∀ (k : Nat), UFast (2 ^ k) k (fun _ g => BitVec.ofFin g)


@[expose] public def PrunedCircuitIRFast (UFast : UnrankerClass) : DecoderXoro :=
  fun N decode =>
    ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k)
      (unrank : TwoOutputs → Fin N → BitVec k),
      UFast N k unrank ∧
      decode = fun out g =>
        (hk ▸ mkXoroshiroSolution circ h).reconstruct out (unrank out g)



public theorem option_isSome_of_any {α : Type*} {o : Option α} {p : α → Bool}
    (h : o.any p = true) : o.isSome = true := by
  cases o <;> simp_all

public theorem option_get_of_any {α : Type*} {o : Option α} {p : α → Bool}
    (h : o.any p = true) : p (o.get (option_isSome_of_any h)) = true := by
  cases o <;> simp at h ⊢; exact h

public structure AffineLUTSpec (N k : Nat) where
  eval     : TwoOutputs → Fin N → BitVec k
  gateCost : Nat

/--
A single GF(2)-affine linear bit over `(out : TwoOutputs, w : BitVec k)`:
`eval out w = ⟨obsMask, out⟩ ⊕ ⟨guessMask, w⟩ ⊕ const`.
-/
public structure AffineBit (k : Nat) where
  obsMask   : BitVec 128
  guessMask : BitVec k
  const     : Bool

@[expose] public def packOut2 (out : TwoOutputs) : BitVec 128 := out.1 ++ out.2

@[expose] public def AffineBit.eval {k : Nat} (f : AffineBit k) (out : TwoOutputs) (w : BitVec k) : Bool :=
  gf2InnerProduct f.obsMask (packOut2 out) ^^ gf2InnerProduct f.guessMask w ^^ f.const


/--
Boolean tetrahedron `K = {000, 001, 010, 100}` (Hamming weight ≤ 1):
exact reparameterization of `cout = MAJ(a, b, cin)` via
`(a ⊕ cout, b ⊕ cout, cin ⊕ cout) ∈ K`.
-/
@[expose] public def InTetrahedron (u0 u1 u2 : Bool) : Bool :=
  !(u0 && u1) && !(u0 && u2) && !(u1 && u2)

/--
Projected triangle `{00, 01, 10}` (forbidding `11`):
2-coordinate projection of `K` when one adder input is unknown.
-/
@[expose] public def InTriangle (u0 u1 : Bool) : Bool :=
  !(u0 && u1)

public inductive TetrahedronConstraint (k : Nat) where
  | full (u0 u1 u2 : AffineBit k)
  | proj (u0 u1 : AffineBit k)

@[expose] public def TetrahedronConstraint.holds {k : Nat} (out : TwoOutputs) (w : BitVec k) :
    TetrahedronConstraint k → Bool
  | .full u0 u1 u2 => InTetrahedron (u0.eval out w) (u1.eval out w) (u2.eval out w)
  | .proj u0 u1    => InTriangle (u0.eval out w) (u1.eval out w)

@[expose] public def SatisfiesPolytope {k : Nat} (cs : List (TetrahedronConstraint k))
    (out : TwoOutputs) (w : BitVec k) : Bool :=
  cs.all (·.holds out w)
