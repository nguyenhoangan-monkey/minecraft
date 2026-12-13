module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Span.Basic

public import Minecraft.Xoroshiro.Is39Bits.Definition
public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth

-- to generate a black box solution
meta import Minecraft.Xoroshiro.Circuit.IR
meta import Minecraft.Xoroshiro.Circuit.Synth

@[expose] public section

abbrev Mask := BitVec 768
-- mechanical definitions that help us translate the carry system and
-- circuits into GF(2)/(ZMod 2). don't worry about it too much.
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
def bvToVec {n : Nat} (v : BitVec n) : Fin n → (ZMod 2) :=
  fun i => if v.getLsbD i.val then 1 else 0

-- And this is the internal representation as 384-bit GF(2) vector
-- aka the abstract representation of seed bits + carry bits
def rowVec (sys : LinearCarrySystem) (r : Nat) : Fin sys.nCols → (ZMod 2) :=
  bvToVec (sys.row r)

def obsRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → (ZMod 2)) :=
  sys.obs.toFinset.image (rowVec sys)

def targetRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → (ZMod 2)) :=
  sys.targets.toFinset.image (rowVec sys)

def carryDstRow (sys : LinearCarrySystem) :
    CarryRel → (Fin sys.nCols → (ZMod 2))
  | .carry2 dst _ _   => rowVec sys dst
  | .carry3 dst _ _ _ => rowVec sys dst

-- span unifies rows (known equations/wires) and columns (unknown state variables)
-- into the exact same data type: sets of bitvectors closed under bitwise XOR
def carryDstSpan (sys : LinearCarrySystem) (rel : CarryRel) :
    Submodule (ZMod 2) (Fin sys.nCols → (ZMod 2)) :=
  Submodule.span (ZMod 2) ({carryDstRow sys rel} : Set (Fin sys.nCols → (ZMod 2)))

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
def carryPreIndices : CarryRel → List Nat
  | .carry2 _ x y     => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

/-- One legal carry-gate firing expanding the known subspace `W` by `rel`'s carry bit. -/
inductive CarryStep (sys : LinearCarrySystem) :
    Submodule (ZMod 2) (Fin sys.nCols → (ZMod 2)) → Submodule (ZMod 2) (Fin sys.nCols → (ZMod 2)) → Prop
  | fire {W : Submodule (ZMod 2) (Fin sys.nCols → (ZMod 2))} (rel : CarryRel)
      (hmem : rel ∈ sys.carries)
      (hpre : ∀ r ∈ carryPreIndices rel, rowVec sys r ∈ W) :
      CarryStep sys W (W ⊔ carryDstSpan sys rel)

/-- Multi-step carry firing reachability between subspaces. -/
abbrev Reachable (sys : LinearCarrySystem) :=
  Relation.ReflTransGen (CarryStep sys)


/--
Does this specific guess set G suffice to fire carries and linearly
recover all 128 seed bits?
-/
def SolvesLCS (sys : LinearCarrySystem)
    (G : Finset (Fin sys.nCols → (ZMod 2))) : Prop :=
  ∃ W,
    Reachable sys (Submodule.span (ZMod 2) ((obsRows sys ∪ G) : Set (Fin sys.nCols → (ZMod 2)))) W ∧
    Submodule.span (ZMod 2) (targetRows sys : Set (Fin sys.nCols → (ZMod 2))) ≤ W

/--
Restricts my guesses from arbitrary math equations (∀ r ∈ gs) to
actual named rows in the 768-row circuit trace in the carry system
-/
def SolvesNamedIndices (sys : LinearCarrySystem) (gs : List Nat) : Prop :=
  (∀ r ∈ gs, r < sys.nRows) ∧
  SolvesLCS sys (gs.toFinset.image (rowVec sys))

/--
Does a k-bit mask (an element of GF(2)^k) exist on the 768-row trace that
cracks the PRNG with at most 2^k guesses?" See why below
-/
def SolvesNamedMask (sys : LinearCarrySystem) (k : Nat) : Prop :=
  ∃ gs : List Nat, gs.length ≤ k ∧ SolvesNamedIndices sys gs

-- Extracts active bit indices, skipping 64-bit registers `7` and `11`
-- and indexing `mask`
def maskGuessIndices (mask : BitVec 768) : List Nat :=
  (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)

/--
Characterization of what we mean by "cost". Very useful for later proofs that
invokes CSlib's cost constraints for RNG.

A decoder of search size  N belongs to ast if there is a verified circuit
circ with k guessed bits.
-/
def ast : DecoderXoro :=
  fun N decode =>
    ∃ (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (mkXoroshiroSolution circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

/-- Verified front-end unranker for a `k`-bit back-end witness map:
    - `valid`: pruned candidate domain (e.g. affine Boolean tetrahedron constraints)
    - `unrank`: maps a compact index `Fin N` into `BitVec k`
    - `witness_valid`: every true trace witness satisfies `valid`
    - `unrank_surj`: `unrank out` surjects onto all `valid out` candidates -/
structure VerifiedUnranker {k : Nat} (witness : In2 → BitVec k) (N : Nat) where
  valid         : Out2 → BitVec k → Prop
  unrank        : Out2 → Fin N → BitVec k
  witness_valid : ∀ s : In2, valid (Xoroshiro s) (witness s)
  unrank_surj   : ∀ (out : Out2) (w : BitVec k),
                    valid out w → ∃ g : Fin N, unrank out g = w

/--
The anticheat bound, you can't smuggle complex calcs here as O(1).

You are not allowed to fuck around with calc, you are only allowed to
convert guess index to k-bit guess vector for an external algo to evaluate
-/
abbrev UnrankerClass := ∀ (N k : Nat), (Out2 → Fin N → BitVec k) → Prop

/--
Whatever 'fast' means in your rulebook, reading a loop counter in binary
has to count as free and O(1)

> Note: Without a sanity check of what is sticked to UFast, someone could
plug in a bogus rulebook where literally nothing is allowed
-/
def AllowsRawUnrank (UFast : UnrankerClass) : Prop :=
  ∀ (k : Nat), UFast (2 ^ k) k (fun _ g => BitVec.ofFin g)


/-- Pruned decoder class: composes an admissible front-end unranker
    `unrank : Out2 → Fin N → BitVec k` with a verified ` back-end. -/
def PrunedCircuitIRFast (UFast : UnrankerClass) : DecoderXoro :=
  fun N decode =>
    ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k)
      (unrank : Out2 → Fin N → BitVec k),
      UFast N k unrank ∧
      decode = fun out g =>
        (hk ▸ mkXoroshiroSolution circ h).reconstruct out (unrank out g)



def explicitMask : Mask :=
  0x0008000000080000#64 ++  -- S1_lo
  0x0000801200000002#64 ++  -- S1_hi
  0x0004018300008000#64 ++  -- S2_lo
  0x14002a0000051001#64 ++  -- S2_hi
  0x0000400020005000#64 ++  -- S1_ca
  0x8006800880004001#64 ++  -- S1_is
  0x0000000000000000#64 ++  -- S1_cb
  0xffffffffffffffff#64 ++  -- S1_out
  0x0000000100004000#64 ++  -- S2_ca
  0x0001000000040000#64 ++  -- S2_is
  0x0002000080004000#64 ++  -- S2_cb
  0xffffffffffffffff#64    -- S2_out

def rawCircOpt : Option Circuit :=
  (synthCircuitFromMask explicitMask).toOption

set_option exponentiation.threshold 1024 in
theorem rawCircOpt_valid :
    (rawCircOpt.any fun c => c.check xoroshiroSystem && c.guesses.length == 40) = true := by
  native_decide

theorem exists_explicitCirc :
    ∃ c, rawCircOpt = some c ∧ c.check xoroshiroSystem = true ∧ c.guesses.length = 40 := by
  have h := rawCircOpt_valid
  cases hopt : rawCircOpt with
  | none => simp [hopt] at h
  | some c =>
    simp only [hopt, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨c, rfl, h.1, h.2⟩

theorem rawCircOpt_isSome : rawCircOpt.isSome = true := by
  obtain ⟨c, hopt, _⟩ := exists_explicitCirc
  simp [hopt]

def explicitCirc : Circuit :=
  rawCircOpt.get rawCircOpt_isSome

theorem explicitCirc_eq :
    ∃ c, explicitCirc = c ∧ c.check xoroshiroSystem = true ∧ c.guesses.length = 40 := by
  obtain ⟨c, hopt, hcheck, hlen⟩ := exists_explicitCirc
  have hsome : some explicitCirc = some c :=
    (Option.some_get rawCircOpt_isSome).trans hopt
  exact ⟨c, Option.some.inj hsome, hcheck, hlen⟩

theorem explicitCirc_check : explicitCirc.check xoroshiroSystem = true := by
  obtain ⟨_, rfl, hcheck, _⟩ := explicitCirc_eq
  exact hcheck

theorem explicitCirc_guesses_len : explicitCirc.guesses.length = 40 := by
  obtain ⟨_, rfl, _, hlen⟩ := explicitCirc_eq
  exact hlen

def explicitSol : BitReconstructor Xoroshiro 40 :=
  explicitCirc_guesses_len ▸ mkXoroshiroSolution explicitCirc explicitCirc_check

/--
An explicit, checkable affine-plus-LUT unranker representation:
splits `g : Fin N` into a small index fed into a constant table `lut` (of size ≤ `M`),
concatenates the remaining free bits, adds an output-dependent affine shift from `Out2`,
and applies an invertible `k × k` GF(2)-linear map.
-/
structure AffineLUTSpec (N k : Nat) where
  eval     : Out2 → Fin N → BitVec k
  gateCost : Nat

/--
A single GF(2)-affine linear bit over `(out : Out2, w : BitVec k)`:
`eval out w = ⟨obsMask, out⟩ ⊕ ⟨guessMask, w⟩ ⊕ const`.
-/
structure AffineBit (k : Nat) where
  obsMask   : BitVec 128
  guessMask : BitVec k
  const     : Bool

def packOut2 (out : Out2) : BitVec 128 := out.1 ++ out.2

def bvDot {n : Nat} (a b : BitVec n) : Bool :=
  (List.range n).foldl (fun acc i => acc ^^ (a.getLsbD i && b.getLsbD i)) false

def AffineBit.eval {k : Nat} (f : AffineBit k) (out : Out2) (w : BitVec k) : Bool :=
  bvDot f.obsMask (packOut2 out) ^^ bvDot f.guessMask w ^^ f.const


/--
Boolean tetrahedron `K = {000, 001, 010, 100}` (Hamming weight ≤ 1):
exact reparameterization of `cout = MAJ(a, b, cin)` via
`(a ⊕ cout, b ⊕ cout, cin ⊕ cout) ∈ K`.
-/
def InTetrahedron (u0 u1 u2 : Bool) : Prop :=
  (u0 && u1) = false ∧ (u0 && u2) = false ∧ (u1 && u2) = false

/--
Projected triangle `{00, 01, 10}` (forbidding `11`):
2-coordinate projection of `K` when one adder input is unknown.
-/
def InTriangle (u0 u1 : Bool) : Prop :=
  (u0 && u1) = false

/-- Local constraint derived from a full/half adder in the 2-round trace. -/
inductive TetrahedronConstraint (k : Nat) where
  | full (u0 u1 u2 : AffineBit k)
  | proj (u0 u1 : AffineBit k)

def TetrahedronConstraint.holds {k : Nat} (out : Out2) (w : BitVec k) :
    TetrahedronConstraint k → Prop
  | .full u0 u1 u2 => InTetrahedron (u0.eval out w) (u1.eval out w) (u2.eval out w)
  | .proj u0 u1    => InTriangle (u0.eval out w) (u1.eval out w)


def SatisfiesPolytope {k : Nat} (cs : List (TetrahedronConstraint k))
    (out : Out2) (w : BitVec k) : Prop :=
  ∀ c ∈ cs, c.holds out w

instance (u0 u1 u2 : Bool) : Decidable (InTetrahedron u0 u1 u2) :=
  inferInstanceAs (Decidable ((u0 && u1) = false ∧ (u0 && u2) = false ∧ (u1 && u2) = false))

instance (u0 u1 : Bool) : Decidable (InTriangle u0 u1) :=
  inferInstanceAs (Decidable ((u0 && u1) = false))

instance {k : Nat} (out : Out2) (w : BitVec k) (c : TetrahedronConstraint k) :
    Decidable (c.holds out w) :=
  match c with
  | .full u0 u1 u2 =>
      inferInstanceAs (Decidable (InTetrahedron (u0.eval out w) (u1.eval out w) (u2.eval out w)))
  | .proj u0 u1 =>
      inferInstanceAs (Decidable (InTriangle (u0.eval out w) (u1.eval out w)))

instance {k : Nat} (cs : List (TetrahedronConstraint k)) (out : Out2) (w : BitVec k) :
    Decidable (SatisfiesPolytope cs out w) :=
  inferInstanceAs (Decidable (∀ c ∈ cs, c.holds out w))
end
