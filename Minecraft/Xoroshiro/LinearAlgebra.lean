module

public import Mathlib.Algebra.Field.ZMod
public import Minecraft.Xoroshiro.Definition
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/--
GF(2): two elements, addition is XOR and multiplication is AND.
Every wire in the 2-round trace is a single vector in GF(2)^384
(128 initial seed bits + 4×64 carry bits from the 4 total additions).
Because the state transition linking Round 1 to Round 2 is purely GF(2)-linear
(only XOR, shifts, and rotations), Round 2 needs no extra transition variables,
and all 12 exposed 64-bit planes (768 trace rows) live inside the same GF(2)^384 space.
-/
public abbrev TraceVec (sys : ArxGf2System) := Fin sys.nCols → ZMod 2
public abbrev WireSubspace (sys : ArxGf2System) := Submodule (ZMod 2) (TraceVec sys)

noncomputable abbrev dim2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (M : Submodule (ZMod 2) V) : Nat :=
  Module.finrank (ZMod 2) ↥M

@[expose] public def bvToVec {n : Nat} (v : BitVec n) : Fin n → ZMod 2 :=
  fun i => if v.getLsbD i.val then 1 else 0

@[expose] public def seedCarryVector (sys : ArxGf2System) (r : Fin sys.nRows) : TraceVec sys :=
  bvToVec (sys.row r)

public abbrev finsetSpan (sys : ArxGf2System) (G : Finset (TraceVec sys)) : WireSubspace sys :=
  Submodule.span (ZMod 2) (G : Set (TraceVec sys))

/--
Very concequential lowering of circuit wire selection into
our abstract representation GF(2). This has information loss though,
so that's why our proof is just an existential proof.

> This trades combinatorial explosion for linear rank, which
> is essentially the whole point why we go through the pain of
> GF(2)
-/
@[expose] public def determinedWireSpan (sys : ArxGf2System) (rs : List (Fin sys.nRows)) :
    WireSubspace sys :=
  finsetSpan sys (rs.toFinset.image (seedCarryVector sys))

public abbrev obsSpan (sys : ArxGf2System) : WireSubspace sys :=
  determinedWireSpan sys sys.obs

public abbrev targetSpan (sys : ArxGf2System) : WireSubspace sys :=
  determinedWireSpan sys sys.targets

@[expose] public def carryOutputSpan (sys : ArxGf2System) :
    CarryRel sys.nRows → WireSubspace sys
  | .carry2 dst _ _ | .carry3 dst _ _ _ =>
    Submodule.span (ZMod 2) {seedCarryVector sys dst}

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
@[expose] public def carryPreIndices {nRows : Nat} : CarryRel nRows → List (Fin nRows)
  | .carry2 _ x y     => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

@[expose] public def ValidCarryTrace (sys : ArxGf2System) :
    WireSubspace sys → List (CarryRel sys.nRows) → WireSubspace sys → Prop
  | W, [], W_end => W = W_end
  | W, rel :: rest, W_end =>
    rel ∈ sys.carries ∧
    (∀ r ∈ carryPreIndices rel, seedCarryVector sys r ∈ W) ∧
    ValidCarryTrace sys (W ⊔ carryOutputSpan sys rel) rest W_end


/--
Does this specific guess set G suffice to fire carries and linearly
recover all 128 seed bits?
-/
@[expose] public def SolvesLCS (sys : ArxGf2System) (G : Finset (TraceVec sys)) : Prop :=
  ∃ rels W,
    ValidCarryTrace sys (obsSpan sys ⊔ finsetSpan sys G) rels W ∧
    targetSpan sys ≤ W

/--
Restricts my guesses from arbitrary math equations (∀ r ∈ gs) to
actual named rows in the 768-row circuit trace in the carry system
-/
@[expose] public def SolvesNamedIndices (sys : ArxGf2System) (gs : List (Fin sys.nRows)) : Prop :=
  SolvesLCS sys (gs.toFinset.image (seedCarryVector sys))

/--
Does a k-bit mask (an element of GF(2)^k) exist on the 768-row trace that
cracks the PRNG with at most 2^k guesses?" See why below
-/
@[expose] public def SolvesNamedMask (sys : ArxGf2System) (k : Nat) : Prop :=
  ∃ gs : List (Fin sys.nRows), gs.length ≤ k ∧ SolvesNamedIndices sys gs

lemma rowSpan_nil (sys : ArxGf2System) : determinedWireSpan sys [] = ⊥ := by
  simp [determinedWireSpan, finsetSpan]

lemma rowSpan_cons (sys : ArxGf2System) (r : Fin sys.nRows) (rs : List (Fin sys.nRows)) :
    determinedWireSpan sys (r :: rs) =
      Submodule.span (ZMod 2) {seedCarryVector sys r} ⊔ determinedWireSpan sys rs := by
  simp only [determinedWireSpan, finsetSpan, List.toFinset_cons, Finset.image_insert,
    Finset.coe_insert, Set.insert_eq, Submodule.span_union]

lemma rowSpan_append (sys : ArxGf2System) (rs₁ rs₂ : List (Fin sys.nRows)) :
    determinedWireSpan sys (rs₁ ++ rs₂) =
      determinedWireSpan sys rs₁ ⊔ determinedWireSpan sys rs₂ := by
  simp only [determinedWireSpan, finsetSpan, List.toFinset_append, Finset.image_union,
    Finset.coe_union, Submodule.span_union]


/--
To prove that every wire in a candidate 39-bit mask (for example) is already
determined by some smaller subspace of seed/carry bits, and unable to recover
all 128 seed bits, you only need to verify membership in seed bits + carry bits
row by row
-/
lemma rowSpan_le_iff {sys : ArxGf2System} {rs : List (Fin sys.nRows)} {M : WireSubspace sys} :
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


lemma validCarryTrace_cons_append {sys : ArxGf2System} {rel : CarryRel sys.nRows}
    {rest : List (CarryRel sys.nRows)} {U U_end : WireSubspace sys}
    {add gs : List (Fin sys.nRows)}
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

lemma greedyAdd_spec (sys : ArxGf2System) (rs : List (Fin sys.nRows)) (U : WireSubspace sys) :
    ∃ add : List (Fin sys.nRows),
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

lemma greedyTrace_spec (sys : ArxGf2System)
    {W_end : WireSubspace sys} (htarg : targetSpan sys ≤ W_end)
    (rels : List (CarryRel sys.nRows)) (U W : WireSubspace sys)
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

theorem linear_guess_slack_conservation
    (sys : ArxGf2System) (G : Finset (TraceVec sys)) (hsol : SolvesLCS sys G) :
    ∃ gs slack, ∃ U_end W : WireSubspace sys,
      SolvesNamedIndices sys gs ∧
      gs.length + (G.card - dim2 (finsetSpan sys G)) +
        dim2 (finsetSpan sys G ⊓ obsSpan sys) + slack + codimGap U_end W = G.card := by
  obtain ⟨rels, W, htrace, htarg⟩ := hsol
  obtain ⟨gs, slack, U_end, htr, htg, hcons⟩ :=
    greedyTrace_spec sys htarg rels
      (obsSpan sys) (obsSpan sys ⊔ finsetSpan sys G) le_sup_left htrace
  have hcard : dim2 (finsetSpan sys G) ≤ G.card := by
    simpa only [Set.finrank] using finrank_span_finset_le_card (R := ZMod 2) G
  have hbudget := codimGap_obs_add_redundancy (obsSpan sys) (finsetSpan sys G) hcard
  exact ⟨gs, slack, U_end, W, ⟨rels, U_end, htr, htg⟩, by omega⟩

/--
With the application of Adam's proof of Grassmann's dimension formula,

guessing k arbitrary XOR combinations of wires reveals no more
information than guessing k individual wires

> by contrapositive, ruling out all k-wire masks (via the 2^40 check)
rules out every k-bit linear guessing strategy (k<40)
-/
theorem named_mask_optimal_of_linear_guess
    (sys : ArxGf2System) (G : Finset (TraceVec sys)) (hsol : SolvesLCS sys G) :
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

lemma bvToVec_foldl_xor (sys : ArxGf2System) (srcs : List (Fin sys.nRows))
    (acc : BitVec sys.nCols) :
    bvToVec (srcs.foldl (fun a r => a ^^^ sys.row r) acc) =
      bvToVec acc + (srcs.map (seedCarryVector sys)).sum := by
  induction srcs generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih, seedCarryVector, add_assoc, bvToVec_xor]

def knownSubspace (sys : ArxGf2System) (k : BitVec sys.nRows) : WireSubspace sys :=
  Submodule.span (ZMod 2) (seedCarryVector sys '' {r : Fin sys.nRows | k.getLsbD r.val = true})

lemma known_mem_subspace (sys : ArxGf2System) {k : BitVec sys.nRows} {r : Fin sys.nRows}
    (hr : k.getLsbD r.val = true) : seedCarryVector sys r ∈ knownSubspace sys k :=
  Submodule.subset_span ⟨r, hr, rfl⟩

lemma knownSubspace_zero (sys : ArxGf2System) : knownSubspace sys (0#sys.nRows) = ⊥ := by
  simp [knownSubspace]

lemma knownSubspace_or (sys : ArxGf2System) (k₁ k₂ : BitVec sys.nRows) :
    knownSubspace sys (k₁ ||| k₂) = knownSubspace sys k₁ ⊔ knownSubspace sys k₂ := by
  have hset : {r : Fin sys.nRows | (k₁ ||| k₂).getLsbD r.val = true} =
      {r : Fin sys.nRows | k₁.getLsbD r.val = true} ∪
        {r : Fin sys.nRows | k₂.getLsbD r.val = true} := by
    ext r; simp
  rw [knownSubspace, hset, Set.image_union, Submodule.span_union]
  rfl

lemma knownSubspace_or_one_shiftLeft (sys : ArxGf2System)
    (k : BitVec sys.nRows) (r : Fin sys.nRows) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r.val)) =
      knownSubspace sys k ⊔ Submodule.span (ZMod 2) {seedCarryVector sys r} := by
  have hset : {j : Fin sys.nRows | (k ||| (1#sys.nRows <<< r.val)).getLsbD j.val = true} =
      insert r {j : Fin sys.nRows | k.getLsbD j.val = true} := by
    ext j; have := r.isLt; have := j.isLt; simp [Fin.ext_iff]; grind
  rw [knownSubspace, hset, Set.image_insert_eq, Set.insert_eq, Submodule.span_union, sup_comm]
  rfl

lemma knownSubspace_or_of_mem (sys : ArxGf2System) {k : BitVec sys.nRows} {r : Fin sys.nRows}
    (hmem : seedCarryVector sys r ∈ knownSubspace sys k) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r.val)) = knownSubspace sys k := by
  rw [knownSubspace_or_one_shiftLeft sys k r, sup_eq_left, Submodule.span_le]; simpa using hmem

lemma knownSubspace_maskOfList (sys : ArxGf2System) (rs : List (Fin sys.nRows)) :
    knownSubspace sys (maskOfList sys.nRows rs) = determinedWireSpan sys rs := by
  induction rs with
  | nil => simp [maskOfList, knownSubspace_zero, rowSpan_nil]
  | cons r rest ih =>
    rw [maskOfList, knownSubspace_or_one_shiftLeft, ih, rowSpan_cons, sup_comm]

lemma knownSubspace_obs_or_guesses (sys : ArxGf2System) (gs : List (Fin sys.nRows)) :
    knownSubspace sys (maskOfList sys.nRows sys.obs ||| maskOfList sys.nRows gs) =
      obsSpan sys ⊔ determinedWireSpan sys gs := by
  rw [knownSubspace_or, knownSubspace_maskOfList, knownSubspace_maskOfList]

lemma checkSteps_append (sys : ArxGf2System) (s1 s2 : List (CircuitStep sys.nRows))
    {k k1 k2 : BitVec sys.nRows}
    (h1 : checkSteps sys k s1 = some k1) (h2 : checkSteps sys k1 s2 = some k2) :
    checkSteps sys k (s1 ++ s2) = some k2 := by
  induction s1 generalizing k with
  | nil => simp_all [checkSteps]
  | cons s ss ih =>
    simp only [List.cons_append, checkSteps] at h1 ⊢
    cases hstep : checkStep sys k s <;> simp_all

def CarryRel.toStep {nRows : Nat} : CarryRel nRows → CircuitStep nRows
  | .carry2 dst x y     => .carry2 dst x y
  | .carry3 dst x y cin => .carry3 dst x y cin

lemma exists_xor_srcs_of_mem_known (sys : ArxGf2System)
    (k : BitVec sys.nRows) {v : TraceVec sys} (hv : v ∈ knownSubspace sys k) :
    ∃ srcs : List (Fin sys.nRows),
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

lemma synth_rows_steps (sys : ArxGf2System) (rs : List (Fin sys.nRows)) (k : BitVec sys.nRows)
    (hmem : ∀ r ∈ rs, seedCarryVector sys r ∈ knownSubspace sys k) :
    ∃ steps k', checkSteps sys k steps = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ∧
      (∀ j : Fin sys.nRows, k.getLsbD j.val = true → k'.getLsbD j.val = true) ∧
      (∀ r ∈ rs, k'.getLsbD r.val = true) := by
  induction rs generalizing k with
  | nil => exact ⟨[], k, rfl, rfl, fun _ h => h, by simp⟩
  | cons r rest ih =>
    rw [List.forall_mem_cons] at hmem
    obtain ⟨srcs, hsrcs, hsum⟩ := exists_xor_srcs_of_mem_known sys k hmem.1
    have hfold : srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) = sys.row r :=
      bvToVec_injective (by simpa [bvToVec_foldl_xor, seedCarryVector, bvToVec_zero] using hsum)
    have hstep : checkStep sys k (.xor r srcs) = some (k ||| (1#sys.nRows <<< r.val)) :=
      checkStep_eq_some_iff.mpr ⟨hsrcs, by simp [CircuitStep.justified, hfold], rfl⟩
    have hsub1 := knownSubspace_or_of_mem sys hmem.1
    obtain ⟨steps', k', hcheck', hsub', hmono', hrest'⟩ := ih _ (hsub1.symm ▸ hmem.2)
    exact ⟨.xor r srcs :: steps', k', by simpa [checkSteps, hstep] using hcheck',
      hsub'.trans hsub1, fun j hj => hmono' j (by simp [hj]),
      List.forall_mem_cons.mpr ⟨hmono' r (by simp [r.isLt]), hrest'⟩⟩

lemma synth_trace_to_targets (sys : ArxGf2System)
    (rels : List (CarryRel sys.nRows)) {k : BitVec sys.nRows} {W : WireSubspace sys}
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
        some (kPre ||| (1#sys.nRows <<< rel.toStep.dst.val)) :=
      checkStep_eq_some_iff.mpr ⟨
        by cases rel <;> simpa [CarryRel.toStep, CircuitStep.inputs, carryPreIndices] using hbitsPre,
        by cases rel <;> simp [CarryRel.toStep, CircuitStep.justified, hmem], rfl⟩
    have hkNext : knownSubspace sys (kPre ||| (1#sys.nRows <<< rel.toStep.dst.val)) =
        knownSubspace sys k ⊔ carryOutputSpan sys rel := by
      rw [knownSubspace_or_one_shiftLeft sys kPre rel.toStep.dst, hsubPre]
      cases rel <;> rfl
    obtain ⟨stepsRest, kEnd, hcheckRest, hbits⟩ := ih (hkNext.symm ▸ htail)
    exact ⟨stepsPre ++ rel.toStep :: stepsRest, kEnd,
      checkSteps_append sys stepsPre (rel.toStep :: stepsRest) hcheckPre
        (by simpa [checkSteps, hstep] using hcheckRest), hbits⟩

theorem checkedCircuit_of_linearCarry
    (sys : ArxGf2System) (gs : List (Fin sys.nRows)) (hsol : SolvesNamedIndices sys gs) :
    ∃ circ : Circuit sys.nRows, circ.guesses = gs ∧ circ.check sys = true := by
  obtain ⟨rels, W, htrace, htarg⟩ := hsol
  obtain ⟨steps, k3, hcheck, hbits⟩ :=
    synth_trace_to_targets sys rels ((knownSubspace_obs_or_guesses sys gs).symm ▸ htrace) htarg
  exact ⟨{ guesses := gs, steps }, rfl, Circuit.check_eq_true_iff.mpr ⟨k3, hcheck, hbits⟩⟩


def extractCarries {nRows : Nat} : List (CircuitStep nRows) → List (CarryRel nRows)
  | [] => []
  | .xor _ _ :: ss => extractCarries ss
  | .carry2 dst x y :: ss => .carry2 dst x y :: extractCarries ss
  | .carry3 dst x y cin :: ss => .carry3 dst x y cin :: extractCarries ss

lemma checkSteps_toValidCarryTrace (sys : ArxGf2System)
    (steps : List (CircuitStep sys.nRows)) {k k' : BitVec sys.nRows}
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
        rw [knownSubspace_or_one_shiftLeft sys k dst] at htail
        exact ⟨by simpa [CircuitStep.justified] using hjust,
          fun r hr => known_mem_subspace sys (hinputs r hr), htail⟩

public theorem linearCarry_of_checkedCircuit
    (sys : ArxGf2System) (circ : Circuit sys.nRows) (hcheck : circ.check sys = true) :
    SolvesNamedIndices sys circ.guesses := by
  obtain ⟨k3, h3, htargets⟩ := Circuit.check_eq_true_iff.mp hcheck
  exact ⟨extractCarries circ.steps, knownSubspace sys k3,
    knownSubspace_obs_or_guesses sys circ.guesses ▸ checkSteps_toValidCarryTrace sys circ.steps h3,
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
    (circ : Circuit 768) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ circ.guesses.length) :=
  haveToGuessXTimes_of_checkedCircuit xoroshiroModel circ h

lemma solvesNamedIndices_of_obs_equiv (sys : ArxGf2System) {gs₁ gs₂ : List (Fin sys.nRows)}
    (heq : ∀ r : Fin sys.nRows, (r ∈ sys.obs ∨ r ∈ gs₁) ↔ (r ∈ sys.obs ∨ r ∈ gs₂))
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

lemma solvesLCS_to_mask (k : Nat) (G : Finset (TraceVec xoroshiroSystem))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    ∃ mask : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
      (guessesFromMask mask).length ≤ k := by
  obtain ⟨(gs : List (Fin 768)), hlen, hnamed⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem G hsol
  have hmem := mem_maskGuessIndices_listToMask gs
  refine ⟨listToMask gs, solvesNamedIndices_of_obs_equiv xoroshiroSystem
    (fun (r : Fin 768) => by
      change r ∈ regIndices .o1 ++ regIndices .o2 ∨ r ∈ guessesFromMask (listToMask gs) ↔
        r ∈ regIndices .o1 ++ regIndices .o2 ∨ r ∈ gs
      rw [hmem r]
      refine ⟨Or.imp_right And.left, ?_⟩
      rintro (h | hr)
      · exact Or.inl h
      · by_cases hobs : r.val / 64 = 7 ∨ r.val / 64 = 11
        · left
          rw [List.mem_append]
          rcases hobs with h7 | h11
          · left; exact List.mem_map.mpr ⟨⟨r.val % 64, by omega⟩, List.mem_finRange _,
              Fin.ext (by dsimp [Reg.wire, Reg.idx]; omega)⟩
          · right; exact List.mem_map.mpr ⟨⟨r.val % 64, by omega⟩, List.mem_finRange _,
              Fin.ext (by dsimp [Reg.wire, Reg.idx]; omega)⟩
        · exact Or.inr ⟨hr, fun h => hobs (Or.inl h), fun h => hobs (Or.inr h)⟩)
    hnamed, ?_⟩
  have hcard_eq : (guessesFromMask (listToMask gs)).length =
      (guessesFromMask (listToMask gs)).toFinset.card :=
    (List.toFinset_card_of_nodup ((List.nodup_finRange 768).filter _)).symm
  have hle : (guessesFromMask (listToMask gs)).toFinset.card ≤ gs.toFinset.card :=
    Finset.card_le_card fun r hr => List.mem_toFinset.mpr ((hmem r).mp (List.mem_toFinset.mp hr)).1
  exact hcard_eq.le.trans (hle.trans ((List.toFinset_card_le gs).trans (hlen.trans hcard)))

lemma iff_and_iff_of_cycle {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) (h3 : R → P) :
    (P ↔ Q) ∧ (Q ↔ R) :=
  ⟨⟨h1, h3 ∘ h2⟩, ⟨h2, h1 ∘ h3⟩⟩

lemma solvesLCS_of_checkedCircuit (sys : ArxGf2System) {k : Nat}
    (circ : Circuit sys.nRows) (hcheck : circ.check sys = true)
    (hlen : circ.guesses.length ≤ k) :
    ∃ G : Finset (TraceVec sys), G.card ≤ k ∧ SolvesLCS sys G :=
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
If a 39-bit linear-carry solution exists at all,
then a 39-bit `BitVec 768` mask exists too.
In every bit in the two-round trace is represented as a list of bits
telling you which basis bits are XORed together to produce that wire.
For xoroshiroSystem, there are 768 trace rows over 384 basis columns:
the 128 seed bits plus four 64-bit carry registers.

We want to see why this mask of 768 is sufficient for us to cover all
possible non-pruning, global solutions to the problem.
-/
public theorem xoroshiroMaskSufficiency (k : Nat) :
    ((∃ G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)),
      G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) ↔
    (∃ mask : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
      (guessesFromMask mask).length ≤ k)) ∧
    ((∃ mask : BitVec 768,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask mask) ∧
      (guessesFromMask mask).length ≤ k) ↔
    (∃ circ : Circuit 768,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k)) := by
  refine iff_and_iff_of_cycle (fun ⟨G, hcard, hsol⟩ => solvesLCS_to_mask k G hcard hsol) ?_ ?_
  · rintro ⟨mask, hsol, hlen⟩
    obtain ⟨(circ : Circuit 768), hgs, hcheck⟩ :=
      checkedCircuit_of_linearCarry xoroshiroSystem _ hsol
    exact ⟨circ, hcheck, hgs ▸ hlen⟩
  · rintro ⟨circ, hcheck, hlen⟩
    exact solvesLCS_of_checkedCircuit xoroshiroSystem circ hcheck hlen

public theorem haveToGuessXTimes_of_solvesLCS
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ k) := by
  obtain ⟨(gs : List (Fin 768)), hlen, hnamed⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem G hsol
  obtain ⟨gs', hlen', hsol'⟩ := padNamedGuesses_xoroshiro (hlen.trans hcard) hnamed
  obtain ⟨(circ : Circuit 768), hgs, hcheck⟩ :=
    checkedCircuit_of_linearCarry xoroshiroSystem gs' hsol'
  simpa [hgs, hlen'] using circuit_check_gives_haveToGuess circ hcheck
