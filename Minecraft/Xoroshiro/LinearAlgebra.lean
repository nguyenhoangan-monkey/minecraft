module

public import Mathlib.Algebra.Field.ZMod
public import Minecraft.Xoroshiro.Definition
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TFAE
import Mathlib.Tactic.TypeStar

variable {nRows nCols : Nat}

/--
A wire of the trace, written as a vector over GF(2) (two elements, addition is XOR and
multiplication is AND) in the `nCols` basis bits: each coordinate says whether that basis
bit is XORed into the wire.

For `xoroshiroSystem`, `nCols = 384`: the 128 initial seed bits plus 4×64 carry bits from
the 4 additions. Because the state transition linking Round 1 to Round 2 is purely
GF(2)-linear (only XOR, shifts, and rotations), Round 2 needs no extra transition
variables, and all 12 exposed 64-bit planes (768 trace rows) live in the same GF(2)^384.
-/
public abbrev TraceVec (nCols : Nat) := Fin nCols → ZMod 2
public abbrev WireSubspace (nCols : Nat) := Submodule (ZMod 2) (TraceVec nCols)

noncomputable abbrev dim2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (M : Submodule (ZMod 2) V) : Nat :=
  Module.finrank (ZMod 2) ↥M

@[expose] public def bvToVec {n : Nat} (v : BitVec n) : Fin n → ZMod 2 :=
  fun i => if v.getLsbD i.val then 1 else 0

@[expose] public def seedCarryVector (sys : ArxGf2System nRows nCols) (r : Fin nRows) : TraceVec nCols :=
  bvToVec (sys.row r)

public abbrev finsetSpan {nCols : Nat} (G : Finset (TraceVec nCols)) : WireSubspace nCols :=
  Submodule.span (ZMod 2) (G : Set (TraceVec nCols))

/--
Very concequential lowering of circuit wire selection into
our abstract representation GF(2). This has information loss though,
so that's why our proof is just an existential proof.

> This trades combinatorial explosion for linear rank, which
> is essentially the whole point why we go through the pain of
> GF(2)
-/
@[expose] public def determinedWireSpan (sys : ArxGf2System nRows nCols) (rs : List (Fin nRows)) :
    WireSubspace nCols :=
  finsetSpan (rs.toFinset.image (seedCarryVector sys))

public abbrev obsSpan (sys : ArxGf2System nRows nCols) :
    WireSubspace nCols :=
  determinedWireSpan sys sys.obs

public abbrev targetSpan (sys : ArxGf2System nRows nCols) :
    WireSubspace nCols :=
  determinedWireSpan sys sys.targets

@[expose] public def carryOutputSpan (sys : ArxGf2System nRows nCols) : CarryRel nRows → WireSubspace nCols
  | .carry2 dst _ _ | .carry3 dst _ _ _ =>
    Submodule.span (ZMod 2) {seedCarryVector sys dst}

/-- The input rows a carry gate needs before it can fire. -/
@[expose] public def carryPreIndices : CarryRel nRows → List (Fin nRows)
  | .carry2 _ x y     => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

/--
`ValidCarryTrace sys W rels W_end` says that firing the carry gates `rels` in order,
starting from the known subspace `W`, is legal and ends at `W_end`.
Explaining what a valid trace does is clearer than reading the definition:

> there's carry operations to process (cons):
    - does the gate exist?
    - if an input bit is missing, then this is not valid, cancel
    - else, "expand the subspace", learn a nonlinear carry bit, then continue cons-ing
> no carry operations left (nil): Nothing else is added to your known subspace,
and thus, every gate you fired along the way was legal
-/
@[expose] public def ValidCarryTrace (sys : ArxGf2System nRows nCols) :
    WireSubspace nCols → List (CarryRel nRows) → WireSubspace nCols → Prop
  | W, [], W_end => W = W_end
  | W, rel :: rest, W_end =>
    rel ∈ sys.carries ∧
    (∀ r ∈ carryPreIndices rel, seedCarryVector sys r ∈ W) ∧
    ValidCarryTrace sys (W ⊔ carryOutputSpan sys rel) rest W_end


/--
I want to know: does this specific guess set G suffice to fire carries
and linearly determine all 128 seed bits?
-/
@[expose] public def SolvesLCS (sys : ArxGf2System nRows nCols) (G : Finset (TraceVec nCols)) : Prop :=
  ∃ rels W,
    ValidCarryTrace sys (obsSpan sys ⊔ finsetSpan G) rels W ∧
    targetSpan sys ≤ W

/--
Restricts my guesses from arbitrary math equations (∀ r ∈ gs) to
actual named rows in the 768-row circuit trace in the carry system
-/
@[expose] public def SolvesNamedIndices (sys : ArxGf2System nRows nCols) (gs : List (Fin nRows)) : Prop :=
  SolvesLCS sys (gs.toFinset.image (seedCarryVector sys))

/--
Does a k-bit mask (an element of GF(2)^k) exist on the 768-row trace that
lets me pin down the seed with at most 2^k guesses? See why below
-/
@[expose] public def SolvesNamedMask (sys : ArxGf2System nRows nCols) (k : Nat) : Prop :=
  ∃ gs : List (Fin nRows), gs.length ≤ k ∧ SolvesNamedIndices sys gs

lemma rowSpan_nil (sys : ArxGf2System nRows nCols) :
    determinedWireSpan sys [] = ⊥ := by
  simp [determinedWireSpan, finsetSpan]

lemma rowSpan_cons (sys : ArxGf2System nRows nCols)
    (r : Fin nRows) (rs : List (Fin nRows)) :
    determinedWireSpan sys (r :: rs) =
      Submodule.span (ZMod 2) {seedCarryVector sys r} ⊔ determinedWireSpan sys rs := by
  simp only [determinedWireSpan, finsetSpan, List.toFinset_cons, Finset.image_insert,
    Finset.coe_insert, Set.insert_eq, Submodule.span_union]

lemma rowSpan_append (sys : ArxGf2System nRows nCols)
    (rs₁ rs₂ : List (Fin nRows)) :
    determinedWireSpan sys (rs₁ ++ rs₂) =
      determinedWireSpan sys rs₁ ⊔ determinedWireSpan sys rs₂ := by
  simp only [determinedWireSpan, finsetSpan, List.toFinset_append, Finset.image_union,
    Finset.coe_union, Submodule.span_union]


/--
If I want to prove that every wire in a candidate 39-bit mask (for example) is
already determined by some smaller subspace of seed/carry bits, and unable to
determine all 128 seed bits, I only need to verify membership in seed bits +
carry bits row by row
-/
lemma rowSpan_le_iff {sys : ArxGf2System nRows nCols}
    {rs : List (Fin nRows)} {M : WireSubspace nCols} :
    determinedWireSpan sys rs ≤ M ↔ ∀ r ∈ rs, seedCarryVector sys r ∈ M := by
  simp [determinedWireSpan, finsetSpan, Submodule.span_le, Set.subset_def]

section Grassmann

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


lemma validCarryTrace_cons_append {sys : ArxGf2System nRows nCols} {rel : CarryRel nRows}
    {rest : List (CarryRel nRows)} {U U_end : WireSubspace nCols}
    {add gs : List (Fin nRows)}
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

lemma greedyAdd_spec (sys : ArxGf2System nRows nCols)
    (rs : List (Fin nRows)) (U : WireSubspace nCols) :
    ∃ add : List (Fin nRows),
      U ⊔ determinedWireSpan sys add = U ⊔ determinedWireSpan sys rs ∧
      dim2 (U ⊔ determinedWireSpan sys rs) = dim2 U + add.length := by
  induction rs generalizing U with
  | nil => exact ⟨[], rfl, by simp [rowSpan_nil]⟩
  | cons x xs ih =>
    obtain ⟨add, heq, hdim⟩ := ih (U ⊔ Submodule.span (ZMod 2) {seedCarryVector sys x})
    simp only [rowSpan_cons, ← sup_assoc]
    by_cases hx : seedCarryVector sys x ∈ U
    · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)] at heq hdim ⊢
      exact ⟨add, heq, hdim⟩
    · refine ⟨x :: add, ?_, ?_⟩
      · rw [rowSpan_cons, ← sup_assoc, heq]
      · dsimp only [dim2] at hdim ⊢
        rw [hdim, Submodule.finrank_sup_span_singleton hx, List.length_cons,
          Nat.add_assoc, Nat.add_comm 1]

lemma greedyTrace_spec (sys : ArxGf2System nRows nCols)
    {W_end : WireSubspace nCols} (htarg : targetSpan sys ≤ W_end)
    (rels : List (CarryRel nRows)) (U W : WireSubspace nCols)
    (hUW : U ≤ W) (htrace : ValidCarryTrace sys W rels W_end) :
    ∃ gs slack U_end,
      ValidCarryTrace sys (U ⊔ determinedWireSpan sys gs) rels U_end ∧
      targetSpan sys ≤ U_end ∧
      gs.length + slack + codimGap U_end W_end = codimGap U W := by
  induction rels generalizing U W with
  | nil =>
    obtain rfl : W = W_end := htrace
    obtain ⟨add, heq, hdim⟩ := greedyAdd_spec sys sys.targets U
    refine ⟨add, 0, U ⊔ targetSpan sys, heq, le_sup_right, ?_⟩
    rw [Nat.add_zero]
    exact add_codimGap_eq (sup_le hUW htarg) hdim
  | cons rel rest ih =>
    obtain ⟨hmem, hpre, htail⟩ := htrace
    obtain ⟨add, heq, hdim⟩ := greedyAdd_spec sys (carryPreIndices rel) U
    let U' := U ⊔ determinedWireSpan sys (carryPreIndices rel)
    let D := carryOutputSpan sys rel
    have hU'W : U' ≤ W := sup_le hUW (rowSpan_le_iff.mpr hpre)
    obtain ⟨gs, sRest, U_end, htr, htg, hcons⟩ :=
      ih (U' ⊔ D) (W ⊔ D) (sup_le_sup_right hU'W D) htail
    refine ⟨add ++ gs, joinSlack U' W D + sRest, U_end,
      validCarryTrace_cons_append hmem heq htr, htg, ?_⟩
    rw [← codimGap_step hU'W D hdim, ← hcons, List.length_append]
    ac_rfl

theorem linear_guess_slack_conservation (sys : ArxGf2System nRows nCols) (G : Finset (TraceVec nCols)) (hsol : SolvesLCS sys G) :
    ∃ gs slack, ∃ U_end W : WireSubspace nCols,
      SolvesNamedIndices sys gs ∧
      gs.length + (G.card - dim2 (finsetSpan G)) +
        dim2 (finsetSpan G ⊓ obsSpan sys) + slack + codimGap U_end W = G.card := by
  obtain ⟨rels, W, htrace, htarg⟩ := hsol
  obtain ⟨gs, slack, U_end, htr, htg, hcons⟩ :=
    greedyTrace_spec sys htarg rels
      (obsSpan sys) (obsSpan sys ⊔ finsetSpan G) le_sup_left htrace
  have hcard : dim2 (finsetSpan G) ≤ G.card := by
    simpa only [Set.finrank] using finrank_span_finset_le_card (R := ZMod 2) G
  have hbudget := codimGap_obs_add_redundancy (obsSpan sys) (finsetSpan G) hcard
  exact ⟨gs, slack, U_end, W, ⟨rels, U_end, htr, htg⟩, by omega⟩

/--
Guessing `k` arbitrary XOR combinations of wires reveals no more information than
guessing `k` individual wires. The counting comes from the dimension formula
`dim (U ⊔ W) + dim (U ⊓ W) = dim U + dim W` (Mathlib's
`Submodule.finrank_sup_add_finrank_inf_eq`), used in `linear_guess_slack_conservation`.

> by contrapositive, ruling out all k-wire masks rules out every
k-bit linear guessing strategy
-/
theorem named_mask_optimal_of_linear_guess (sys : ArxGf2System nRows nCols) (G : Finset (TraceVec nCols)) (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card := by
  obtain ⟨gs, _, _, _, hnamed, hbudget⟩ := linear_guess_slack_conservation sys G hsol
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

lemma bvToVec_foldl_xor (sys : ArxGf2System nRows nCols)
    (srcs : List (Fin nRows)) (acc : BitVec nCols) :
    bvToVec (srcs.foldl (fun a r => a ^^^ sys.row r) acc) =
      bvToVec acc + (srcs.map (seedCarryVector sys)).sum := by
  induction srcs generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih, seedCarryVector, add_assoc, bvToVec_xor]

def knownSubspace (sys : ArxGf2System nRows nCols)
    (k : BitVec nRows) : WireSubspace nCols :=
  Submodule.span (ZMod 2) (seedCarryVector sys '' {r : Fin nRows | k.getLsbD r.val = true})

lemma known_mem_subspace (sys : ArxGf2System nRows nCols)
    {k : BitVec nRows} {r : Fin nRows}
    (hr : k.getLsbD r.val = true) : seedCarryVector sys r ∈ knownSubspace sys k :=
  Submodule.subset_span ⟨r, hr, rfl⟩

lemma knownSubspace_zero (sys : ArxGf2System nRows nCols) :
    knownSubspace sys (0#nRows) = ⊥ := by
  simp [knownSubspace]

lemma knownSubspace_or (sys : ArxGf2System nRows nCols)
    (k₁ k₂ : BitVec nRows) :
    knownSubspace sys (k₁ ||| k₂) = knownSubspace sys k₁ ⊔ knownSubspace sys k₂ := by
  have hset : {r : Fin nRows | (k₁ ||| k₂).getLsbD r.val = true} =
      {r : Fin nRows | k₁.getLsbD r.val = true} ∪
        {r : Fin nRows | k₂.getLsbD r.val = true} := by
    ext r; simp
  rw [knownSubspace, hset, Set.image_union, Submodule.span_union]
  rfl

lemma knownSubspace_or_twoPow (sys : ArxGf2System nRows nCols)
    (k : BitVec nRows) (r : Fin nRows) :
    knownSubspace sys (k ||| BitVec.twoPow nRows r.val) =
      knownSubspace sys k ⊔ Submodule.span (ZMod 2) {seedCarryVector sys r} := by
  have hset : {j : Fin nRows | (k ||| BitVec.twoPow nRows r.val).getLsbD j.val = true} =
      insert r {j : Fin nRows | k.getLsbD j.val = true} := by
    ext j; simp [Fin.ext_iff, or_comm]
  rw [knownSubspace, hset, Set.image_insert_eq, Set.insert_eq, Submodule.span_union, sup_comm]
  rfl

lemma knownSubspace_or_of_mem (sys : ArxGf2System nRows nCols)
    {k : BitVec nRows} {r : Fin nRows}
    (hmem : seedCarryVector sys r ∈ knownSubspace sys k) :
    knownSubspace sys (k ||| BitVec.twoPow nRows r.val) = knownSubspace sys k := by
  rw [knownSubspace_or_twoPow sys k r, sup_eq_left, Submodule.span_le]; simpa using hmem

lemma knownSubspace_maskOfList (sys : ArxGf2System nRows nCols)
    (rs : List (Fin nRows)) :
    knownSubspace sys (maskOfList nRows rs) = determinedWireSpan sys rs := by
  induction rs with
  | nil => simp [maskOfList, knownSubspace_zero, rowSpan_nil]
  | cons r rest ih =>
    rw [maskOfList, BitVec.or_comm, knownSubspace_or_twoPow, ih, rowSpan_cons, sup_comm]

lemma knownSubspace_obs_or_guesses (sys : ArxGf2System nRows nCols)
    (gs : List (Fin nRows)) :
    knownSubspace sys (maskOfList nRows sys.obs ||| maskOfList nRows gs) =
      obsSpan sys ⊔ determinedWireSpan sys gs := by
  rw [knownSubspace_or, knownSubspace_maskOfList, knownSubspace_maskOfList]

lemma checkSteps_append (sys : ArxGf2System nRows nCols)
    (s1 s2 : List (CircuitStep nRows)) {k k1 k2 : BitVec nRows}
    (h1 : checkSteps sys k s1 = some k1) (h2 : checkSteps sys k1 s2 = some k2) :
    checkSteps sys k (s1 ++ s2) = some k2 := by
  induction s1 generalizing k with
  | nil => simp_all [checkSteps]
  | cons s ss ih =>
    simp only [List.cons_append, checkSteps] at h1 ⊢
    cases hstep : checkStep sys k s <;> simp_all

def CarryRel.toStep : CarryRel nRows → CircuitStep nRows
  | .carry2 dst x y     => .carry2 dst x y
  | .carry3 dst x y cin => .carry3 dst x y cin

lemma exists_xor_srcs_of_mem_known (sys : ArxGf2System nRows nCols)
    (k : BitVec nRows) {v : TraceVec nCols} (hv : v ∈ knownSubspace sys k) :
    ∃ srcs : List (Fin nRows),
      (∀ r ∈ srcs, k.getLsbD r.val = true) ∧ (srcs.map (seedCarryVector sys)).sum = v := by
  rw [knownSubspace, Finsupp.mem_span_image_iff_linearCombination] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  refine ⟨l.support.toList, fun r hr => hl (Finset.mem_toList.mp hr), ?_⟩
  rw [← List.sum_toFinset (seedCarryVector sys) l.support.nodup_toList, Finset.toList_toFinset,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h1 : l r = 1 :=
    (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (Finsupp.mem_support_iff.mp hr)
  simp [h1]

lemma synth_rows_steps (sys : ArxGf2System nRows nCols)
    (rs : List (Fin nRows)) (k : BitVec nRows)
    (hmem : ∀ r ∈ rs, seedCarryVector sys r ∈ knownSubspace sys k) :
    ∃ steps k', checkSteps sys k steps = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ∧
      (∀ j : Fin nRows, k.getLsbD j.val = true → k'.getLsbD j.val = true) ∧
      (∀ r ∈ rs, k'.getLsbD r.val = true) := by
  induction rs generalizing k with
  | nil => exact ⟨[], k, rfl, rfl, fun _ h => h, by simp⟩
  | cons r rest ih =>
    rw [List.forall_mem_cons] at hmem
    obtain ⟨srcs, hsrcs, hsum⟩ := exists_xor_srcs_of_mem_known sys k hmem.1
    have hfold : srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#nCols) = sys.row r :=
      bvToVec_injective (by simpa [bvToVec_foldl_xor, seedCarryVector, bvToVec_zero] using hsum)
    have hstep : checkStep sys k (.xor r srcs) = some (k ||| BitVec.twoPow nRows r.val) :=
      checkStep_eq_some_iff.mpr ⟨hsrcs, by simp [CircuitStep.justified, hfold], rfl⟩
    have hsub1 := knownSubspace_or_of_mem sys hmem.1
    obtain ⟨steps', k', hcheck', hsub', hmono', hrest'⟩ := ih _ (hsub1.symm ▸ hmem.2)
    exact ⟨.xor r srcs :: steps', k', by simpa [checkSteps, hstep] using hcheck',
      hsub'.trans hsub1, fun j hj => hmono' j (by simp [hj]),
      List.forall_mem_cons.mpr ⟨hmono' r (by simp), hrest'⟩⟩

lemma synth_trace_to_targets (sys : ArxGf2System nRows nCols)
    (rels : List (CarryRel nRows)) {k : BitVec nRows} {W : WireSubspace nCols}
    (htrace : ValidCarryTrace sys (knownSubspace sys k) rels W)
    (htarg : targetSpan sys ≤ W) :
    ∃ steps k', checkSteps sys k steps = some k' ∧
      ∀ t ∈ sys.targets, k'.getLsbD t.val = true := by
  induction rels generalizing k with
  | nil =>
    obtain ⟨steps, k', hcheck, _, _, hbits⟩ :=
      synth_rows_steps sys sys.targets k (rowSpan_le_iff.mp (htrace ▸ htarg))
    exact ⟨steps, k', hcheck, hbits⟩
  | cons rel rest ih =>
    obtain ⟨hmem, hpre, htail⟩ := htrace
    obtain ⟨stepsPre, kPre, hcheckPre, hsubPre, _, hbitsPre⟩ :=
      synth_rows_steps sys (carryPreIndices rel) k hpre
    have hstep : checkStep sys kPre rel.toStep =
        some (kPre ||| BitVec.twoPow nRows rel.toStep.dst.val) :=
      checkStep_eq_some_iff.mpr ⟨
        by cases rel <;> simpa [CarryRel.toStep, CircuitStep.inputs, carryPreIndices] using hbitsPre,
        by cases rel <;> simp [CarryRel.toStep, CircuitStep.justified, hmem], rfl⟩
    have hkNext : knownSubspace sys (kPre ||| BitVec.twoPow nRows rel.toStep.dst.val) =
        knownSubspace sys k ⊔ carryOutputSpan sys rel := by
      rw [knownSubspace_or_twoPow sys kPre rel.toStep.dst, hsubPre]
      cases rel <;> rfl
    obtain ⟨stepsRest, kEnd, hcheckRest, hbits⟩ := ih (hkNext.symm ▸ htail)
    exact ⟨stepsPre ++ rel.toStep :: stepsRest, kEnd,
      checkSteps_append sys stepsPre (rel.toStep :: stepsRest) hcheckPre
        (by simpa [checkSteps, hstep] using hcheckRest), hbits⟩

theorem checkedCircuit_of_linearCarry (sys : ArxGf2System nRows nCols) (gs : List (Fin nRows)) (hsol : SolvesNamedIndices sys gs) :
    ∃ circ : Circuit nRows, circ.guesses = gs ∧ circ.check sys = true := by
  obtain ⟨rels, W, htrace, htarg⟩ := hsol
  obtain ⟨steps, k3, hcheck, hbits⟩ :=
    synth_trace_to_targets sys rels ((knownSubspace_obs_or_guesses sys gs).symm ▸ htrace) htarg
  exact ⟨{ guesses := gs, steps }, rfl, Circuit.check_eq_true_iff.mpr ⟨k3, hcheck, hbits⟩⟩

def extractCarries : List (CircuitStep nRows) → List (CarryRel nRows)
  | [] => []
  | .xor _ _ :: ss => extractCarries ss
  | .carry2 dst x y :: ss => .carry2 dst x y :: extractCarries ss
  | .carry3 dst x y cin :: ss => .carry3 dst x y cin :: extractCarries ss

lemma checkSteps_toValidCarryTrace (sys : ArxGf2System nRows nCols)
    (steps : List (CircuitStep nRows)) {k k' : BitVec nRows}
    (hcheck : checkSteps sys k steps = some k') :
    ValidCarryTrace sys (knownSubspace sys k) (extractCarries steps) (knownSubspace sys k') := by
  induction steps generalizing k with
  | nil => obtain rfl : k = k' := (by simpa [checkSteps] using hcheck); rfl
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some kMid =>
      obtain ⟨hinputs, hjust, rfl⟩ := checkStep_eq_some_iff.mp hstep
      have htail := ih (by simpa [hstep] using hcheck)
      cases s with
      | xor dst srcs =>
        simp only [CircuitStep.dst, CircuitStep.inputs, CircuitStep.justified, beq_iff_eq]
          at hinputs hjust htail
        have hmem : seedCarryVector sys dst ∈ knownSubspace sys k := by
          rw [seedCarryVector, ← hjust, bvToVec_foldl_xor, bvToVec_zero, zero_add]
          exact list_sum_mem fun _ hv => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
            exact known_mem_subspace sys (hinputs r hr)
        rwa [knownSubspace_or_of_mem sys hmem] at htail
      | carry2 dst x y | carry3 dst x y cin =>
        simp only [CircuitStep.dst] at htail
        rw [knownSubspace_or_twoPow sys k dst] at htail
        exact ⟨by simpa [CircuitStep.justified] using hjust,
          fun r hr => known_mem_subspace sys (hinputs r hr), htail⟩

public theorem linearCarry_of_checkedCircuit (sys : ArxGf2System nRows nCols) (circ : Circuit nRows) (hcheck : circ.check sys = true) :
    SolvesNamedIndices sys circ.guesses := by
  obtain ⟨k3, h3, htargets⟩ := Circuit.check_eq_true_iff.mp hcheck
  exact ⟨extractCarries circ.steps, knownSubspace sys k3,
    knownSubspace_obs_or_guesses sys circ.guesses ▸ checkSteps_toValidCarryTrace sys circ.steps h3,
    rowSpan_le_iff.mpr fun t ht => known_mem_subspace sys (htargets t ht)⟩

/--
A checked circuit with `g` guessed wires gives a brute-force attack: try all `2 ^ g`
values of the guessed wires, and the circuit recovers the seed from each one.
-/
public theorem circuit_check_gives_haveToGuess
    (circ : Circuit 768) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ circ.guesses.length) :=
  haveToGuessXTimes_of_checkedCircuit xoroshiroModel circ h

lemma solvesNamedIndices_of_obs_equiv (sys : ArxGf2System nRows nCols)
    {gs₁ gs₂ : List (Fin nRows)}
    (heq : ∀ r : Fin nRows, (r ∈ sys.obs ∨ r ∈ gs₁) ↔ (r ∈ sys.obs ∨ r ∈ gs₂))
    (hsol : SolvesNamedIndices sys gs₂) :
    SolvesNamedIndices sys gs₁ := by
  obtain ⟨rels, W, htrace, htarg⟩ := hsol
  have hspan : obsSpan sys ⊔ determinedWireSpan sys gs₁ =
      obsSpan sys ⊔ determinedWireSpan sys gs₂ := by
    rw [← rowSpan_append, ← rowSpan_append]
    have hfin : (sys.obs ++ gs₁).toFinset = (sys.obs ++ gs₂).toFinset := by
      ext r; simpa [List.mem_append] using heq r
    rw [determinedWireSpan, determinedWireSpan, hfin]
  refine ⟨rels, W, ?_, htarg⟩
  change ValidCarryTrace sys (obsSpan sys ⊔ determinedWireSpan sys gs₁) rels W
  rw [hspan]
  exact htrace

def maskBitPos (r : Fin 768) : Nat := (11 - r.val / 64) * 64 + r.val % 64

def listToMask : List (Fin 768) → BitVec 768
  | [] => 0#768
  | r :: rs => BitVec.twoPow 768 (maskBitPos r) ||| listToMask rs

lemma getLsbD_listToMask (rs : List (Fin 768)) (j : Nat) :
    (listToMask rs).getLsbD j = true ↔ ∃ r ∈ rs, maskBitPos r = j := by
  induction rs with
  | nil => simp [listToMask]
  | cons r rest ih =>
    have hr : maskBitPos r < 768 := by have := r.isLt; unfold maskBitPos; omega
    simp [listToMask, ih, BitVec.getLsbD_twoPow, hr]

lemma mem_maskGuessIndices_listToMask (gs : List (Fin 768)) (r : Fin 768) :
    r ∈ guessesFromMask (listToMask gs) ↔ r ∈ gs ∧ r.val / 64 ≠ 7 ∧ r.val / 64 ≠ 11 := by
  simp only [guessesFromMask, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, bne_iff_ne, ne_eq, getLsbD_listToMask]
  constructor
  · rintro ⟨⟨h7, h11⟩, x, hx, hEq⟩
    have hxr : x = r := by
      have := x.isLt; have := r.isLt
      apply Fin.ext; unfold maskBitPos at hEq; omega
    exact ⟨hxr ▸ hx, h7, h11⟩
  · rintro ⟨hr, h7, h11⟩
    exact ⟨⟨h7, h11⟩, r, hr, rfl⟩

/--
Rows in register blocks 7 and 11 are the two observed outputs `o1` and `o2`, so they are
already known. This is why `guessesFromMask` skips them: guessing them gains nothing.
-/
lemma mem_obs_of_outputReg {r : Fin 768} (h : r.val / 64 = 7 ∨ r.val / 64 = 11) :
    r ∈ xoroshiroSystem.obs := by
  change r ∈ regIndices .o1 ++ regIndices .o2
  rw [List.mem_append]
  rcases h with h7 | h11
  · left; exact List.mem_map.mpr ⟨⟨r.val % 64, by omega⟩, List.mem_finRange _,
      Fin.ext (by dsimp [Reg.wire, Reg.idx]; omega)⟩
  · right; exact List.mem_map.mpr ⟨⟨r.val % 64, by omega⟩, List.mem_finRange _,
      Fin.ext (by dsimp [Reg.wire, Reg.idx]; omega)⟩

/--
Turning a guess list into a mask and reading it back only drops observed rows, so
together with the observations it names the same rows as before. Left to right, a row
read back from the mask was in `gs`. Right to left, a row of `gs` is either read back
or lies in an output register, and then it is observed.
-/
lemma obs_or_mem_guessesFromMask_listToMask (gs : List (Fin 768)) (r : Fin 768) :
    (r ∈ xoroshiroSystem.obs ∨ r ∈ guessesFromMask (listToMask gs)) ↔
      (r ∈ xoroshiroSystem.obs ∨ r ∈ gs) := by
  rw [mem_maskGuessIndices_listToMask]
  refine ⟨Or.imp_right And.left, ?_⟩
  rintro (h | hr)
  · exact Or.inl h
  · by_cases hobs : r.val / 64 = 7 ∨ r.val / 64 = 11
    · exact Or.inl (mem_obs_of_outputReg hobs)
    · exact Or.inr ⟨hr, fun h => hobs (Or.inl h), fun h => hobs (Or.inr h)⟩

lemma solvesLCS_to_mask (k : Nat) (G : Finset (TraceVec 384))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    ∃ mask : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
      (guessesFromMask mask).length ≤ k := by
  obtain ⟨gs, hlen, hnamed⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem G hsol
  have hmem := mem_maskGuessIndices_listToMask gs
  refine ⟨listToMask gs, solvesNamedIndices_of_obs_equiv xoroshiroSystem
    (obs_or_mem_guessesFromMask_listToMask gs) hnamed, ?_⟩
  have hcard_eq : (guessesFromMask (listToMask gs)).length =
      (guessesFromMask (listToMask gs)).toFinset.card :=
    (List.toFinset_card_of_nodup ((List.nodup_finRange 768).filter _)).symm
  have hle : (guessesFromMask (listToMask gs)).toFinset.card ≤ gs.toFinset.card :=
    Finset.card_le_card fun r hr => List.mem_toFinset.mpr ((hmem r).mp (List.mem_toFinset.mp hr)).1
  exact hcard_eq.le.trans (hle.trans ((List.toFinset_card_le gs).trans (hlen.trans hcard)))

lemma solvesLCS_of_checkedCircuit (sys : ArxGf2System nRows nCols) {k : Nat}
    (circ : Circuit nRows) (hcheck : circ.check sys = true)
    (hlen : circ.guesses.length ≤ k) :
    ∃ G : Finset (TraceVec nCols), G.card ≤ k ∧ SolvesLCS sys G :=
  ⟨circ.guesses.toFinset.image (seedCarryVector sys),
    Finset.card_image_le.trans ((List.toFinset_card_le _).trans hlen),
    linearCarry_of_checkedCircuit sys circ hcheck⟩

lemma padNamedGuesses_xoroshiro {gs : List (Fin 768)} {k : Nat} (hlen : gs.length ≤ k)
    (hnamed : SolvesNamedIndices xoroshiroSystem gs) :
    ∃ gs' : List (Fin 768), gs'.length = k ∧ SolvesNamedIndices xoroshiroSystem gs' := by
  have hobs : Reg.o1.wire 0 ∈ xoroshiroSystem.obs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩)
  refine ⟨gs ++ List.replicate (k - gs.length) (Reg.o1.wire 0),
    by simp [Nat.add_sub_of_le hlen],
    solvesNamedIndices_of_obs_equiv xoroshiroSystem
      (fun (r : Fin 768) =>
        ⟨fun h => h.elim Or.inl fun h => (List.mem_append.mp h).elim Or.inr fun h =>
            (List.mem_replicate.mp h).2 ▸ Or.inl hobs,
         fun h => h.imp_right (List.mem_append_left _)⟩)
      hnamed⟩

/--
Three ways to say "the seed can be recovered with at most `k` guessed bits" are
equivalent:
1. some `k` linear combinations of trace wires, together with the outputs, let the
   carries fire until the seed is determined;
2. some `BitVec 768` mask over the trace rows, with at most `k` unobserved bits set,
   does the same;
3. some circuit with at most `k` guesses passes `Circuit.check`.

Each wire of the two-round trace is a vector saying which of the 384 basis bits
(128 seed bits plus four 64-bit carry registers) are XORed together to produce it.
(1) → (2) is `named_mask_optimal_of_linear_guess`: arbitrary combinations are no better
than single wires. (2) → (3) builds the circuit step by step, and (3) → (1) reads the
carries back off a checked circuit. So searching masks of the 768 rows covers every
non-pruning, global solution, and a checked circuit is a certificate for all three.
-/
public theorem xoroshiroMaskSufficiency (k : Nat) :
    List.TFAE
      [∃ G : Finset (TraceVec 384), G.card ≤ k ∧ SolvesLCS xoroshiroSystem G,
       ∃ mask : BitVec 768,
         SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
         (guessesFromMask mask).length ≤ k,
       ∃ circ : Circuit 768, circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k] := by
  tfae_have 1 → 2
  | ⟨G, hcard, hsol⟩ => solvesLCS_to_mask k G hcard hsol
  tfae_have 2 → 3
  | ⟨mask, hsol, hlen⟩ => by
    obtain ⟨circ, hgs, hcheck⟩ := checkedCircuit_of_linearCarry xoroshiroSystem _ hsol
    exact ⟨circ, hcheck, hgs ▸ hlen⟩
  tfae_have 3 → 1
  | ⟨circ, hcheck, hlen⟩ => solvesLCS_of_checkedCircuit xoroshiroSystem circ hcheck hlen
  tfae_finish

public theorem haveToGuessXTimes_of_solvesLCS
    (k : Nat) (G : Finset (TraceVec 384))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ k) := by
  obtain ⟨gs, hlen, hnamed⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem G hsol
  obtain ⟨gs', hlen', hsol'⟩ := padNamedGuesses_xoroshiro (hlen.trans hcard) hnamed
  obtain ⟨circ, hgs, hcheck⟩ :=
    checkedCircuit_of_linearCarry xoroshiroSystem gs' hsol'
  simpa [hgs, hlen'] using circuit_check_gives_haveToGuess circ hcheck
