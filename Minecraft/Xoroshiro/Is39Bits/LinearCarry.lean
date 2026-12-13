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

-- span unifies rows (known equations/wires) and columns (unknown state variables)
-- into the exact same data type: sets of bitvectors closed under bitwise XOR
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
public def fireSubspace (sys : LinearCarrySystem)
    (W0 : Submodule F2 (Fin sys.nCols → F2))
    (seq : List CarryRel) : Submodule F2 (Fin sys.nCols → F2) :=
  seq.foldl (fun W rel => W ⊔ carryDstSpan sys rel) W0

-- simplification strategies of the cons-list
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


-- every carry gate generated by carryChain for a 64-bit addition
-- references valid wire indices strictly below 768
theorem gate_carryChain_lt768 (rc rx ry : Nat) (rotX : Bool)
    (hrc : rc < 12) (hrx : rx < 12) (hry : ry < 12) :
    ∀ rel ∈ carryChain rc rx ry rotX, carryInBounds 768 rel := by
  intro rel hrel
  simp only [carryChain, List.mem_cons, List.mem_map, List.mem_range] at hrel
  rcases hrel with rfl | ⟨k, hk, rfl⟩ <;> cases rotX <;> simp [carryInBounds] <;> omega

/--
Ok, enough babbling. we need to verify that our abstract construction is
equivilent to the concrete circuits that we have.
-/
theorem xoroshiroSystem_wf : SystemWellFormed xoroshiroSystem := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_⟩
  · simp only [xoroshiroSystem, List.mem_append, List.mem_range'] at hr ⊢; omega
  · simp only [xoroshiroSystem, List.mem_range] at hr ⊢; omega
  · simp only [xoroshiroSystem, List.mem_append, or_assoc]
    rintro rel (h | h | h | h) <;>
      refine gate_carryChain_lt768 _ _ _ _ ?_ ?_ ?_ rel h <;> decide

-- introducing or projecting along carry subspace
-- D never increases the rank gap between two wire sets
-- essentially, bounding the information "gain"
theorem finrank_sup_codim_le {n : Nat}
    {P Q : Submodule F2 (Fin n → F2)} (hPQ : P ≤ Q) (D : Submodule F2 (Fin n → F2)) :
    Module.finrank F2 ↥(Q ⊔ D) + Module.finrank F2 P ≤
      Module.finrank F2 ↥(P ⊔ D) + Module.finrank F2 Q := by
  linarith [Submodule.finrank_sup_add_finrank_inf_eq P D,
            Submodule.finrank_sup_add_finrank_inf_eq Q D,
            Submodule.finrank_mono (inf_le_inf_right D hPQ)]

/--
Very concequential lowering of circuit wire selection into
our abstract representation GF(2). This has information loss though,
so that's why our proof is just an existential proof.

> This trades combinatorial explosion for linear rank, which
> is essentially the whole point why we go through the pain of
> GF(2)
-/
public def rowSpan (sys : LinearCarrySystem) (rs : List Nat) :
    Submodule F2 (Fin sys.nCols → F2) :=
  Submodule.span F2 ((rs.toFinset.image (rowVec sys) : Finset _))

-- simplification strategies of the cons-list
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

-- The carry equations linking additions across the trace
-- now connected to 768 trace rows
theorem carryPreIndices_lt {n : Nat} {rel : CarryRel} (h : carryInBounds n rel) :
    ∀ r ∈ carryPreIndices rel, r < n := by
  cases rel <;> simp_all [carryPreIndices, carryInBounds]

/--
To prove that every wire in a candidate 39-bit mask (for example) is already
determined by some smaller subspace of seed/carry bits, and unable to recover
all 128 seed bits, you only need to verify membership in seed bits + carry bits
row by row
-/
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

Well, why is it relevant here? because it essentially says:
> all of the 768 trace rows are essential and form the entirity of
> the space of all seeds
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

so I don't just going to pretend. it's AI generated of course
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

/--
With the application of Steinitz exchange lemma,

guessing k arbitrary XOR combinations of wires reveals no more
information than guessing k individual wires

> by contrapositive, ruling out all k-wire masks (via the 2^40 check)
rules out every k-bit linear guessing strategy (k<40)
-/
public theorem named_mask_optimal_of_linear_guess
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (G : Finset (Fin sys.nCols → F2))
    (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card := by
  obtain ⟨seq, hval, htarg⟩ := hsol
  simp only [Finset.coe_union, Submodule.span_union] at hval htarg
  set O := Submodule.span F2 (↑(obsRows sys) : Set (Fin sys.nCols → F2))
  obtain ⟨gs, hgs_lt, hval', htarg', hrank'⟩ :=
    greedy_exchange_seq sys hwf hval htarg O le_sup_left
  have hlen : gs.length ≤ G.card := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq O (Submodule.span F2 G)
    have h2 := finrank_span_finset_le_card (R := F2) G
    dsimp only [Set.finrank] at h2
    omega
  refine ⟨gs, hlen, hgs_lt, seq, ?_, ?_⟩ <;>
    (rwa [Finset.coe_union, Submodule.span_union])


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
If there exists a valid CircuitIRFast, then the number of guesses it will
take is at most 2 ^ guess bits.
-/
public theorem circuit_check_gives_haveToGuess
    (circ : Circuit) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes next64Double CircuitIRFast (2 ^ circ.guesses.length) :=
  sorry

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
theorem Conjecture1a_NoPrune_LCSRealizability :
  ∀ (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → F2)),
    G.card ≤ k →
    SolvesLCS xoroshiroSystem G →
    HaveToGuessXTimes next64Double CircuitIRFast (2 ^ k) :=
  sorry

-- Extracts active bit indices, skipping 64-bit registers `7` and `11`
-- and indexing `mask`
public def maskGuessIndices (mask : BitVec 768) : List Nat :=
  (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)


/--
All of them are equivilent:
1. There exists any set `G` of at most `k` linear combinations of seed
   and carry bits that solves the carry system.
2. There exists a concrete `BitVec 768` mask selecting at most
   `k` active wires (excluding registers `7` and `11`) that solves the system.
3. There exists a verified `Circuit` with at most `k` guesses
   that passes `circ.check xoroshiroSystem`.

> If any 39-bit solution exists at all, it can already be expressed
as a 768-bit register mask—restricting to masks loses no expressive power
compared to arbitrary GF(2) equations or general circuits,
and every valid mask compiles directly into a verified circuit.

In short, later, I'll show that a 39-bit solution cannot be
found by linear manipulation alone under this mask representation,
and therefore requires selective pruning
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
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k)) := sorry
