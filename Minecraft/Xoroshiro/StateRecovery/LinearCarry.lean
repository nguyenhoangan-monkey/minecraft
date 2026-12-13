module

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public import Minecraft.Xoroshiro.StateRecovery.Model
public import Minecraft.Xoroshiro.StateRecovery.Statements

-- # 2. if a 39-bit linear-carry solution exists at all
-- # then a 39-bit BitVec 768 mask exists too
-- In every bit in the two-round trace is represented as a list of bits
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

-- This is where our proposed solution, 12 exposed 64-bit planes go
-- aka this is the abstract representation of the state of xoroshiro
public def namedRows (sys : LinearCarrySystem) : Finset (Fin sys.nCols → ZMod 2) :=
  (Finset.range sys.nRows).image (rowVec sys)

-- how do we model non-linear carries then? we can decompose them to finite set of
-- input wire vectors required to compute that carry, aka, this is the basis of how
-- pseudogravity's decomposition works.
public def carryPreRows (sys : LinearCarrySystem) :
    CarryRel → Finset (Fin sys.nCols → ZMod 2)
  | .carry2 _ x y     => {rowVec sys x, rowVec sys y}
  | .carry3 _ x y cin => {rowVec sys x, rowVec sys y, rowVec sys cin}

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

/--
Very concequential lowering of circuit wire selection into
our abstract representation GF(2). This has information loss though,
so that's why our proof is just an existential proof.

> This trades combinatorial explosion for linear rank, which
> is essentially the whole point why we go through the pain of
> GF(2)
-/
public def rowSpan (sys : LinearCarrySystem) (rs : List Nat) :
    Submodule (ZMod 2) (Fin sys.nCols → ZMod 2) :=
  Submodule.span (ZMod 2) ((rs.toFinset.image (rowVec sys) : Finset _))

-- simplification strategies of the cons-list
@[simp] theorem rowSpan_nil (sys : LinearCarrySystem) :
    rowSpan sys [] = ⊥ := by
  simp [rowSpan]

@[simp] theorem rowSpan_cons (sys : LinearCarrySystem) (r : Nat) (rs : List Nat) :
    rowSpan sys (r :: rs) = Submodule.span (ZMod 2) {rowVec sys r} ⊔ rowSpan sys rs := by
  simp only [rowSpan, List.toFinset_cons, Finset.image_insert, Finset.coe_insert,
    Set.insert_eq, Submodule.span_union]

@[simp] theorem rowSpan_append (sys : LinearCarrySystem) (rs₁ rs₂ : List Nat) :
    rowSpan sys (rs₁ ++ rs₂) = rowSpan sys rs₁ ⊔ rowSpan sys rs₂ := by
  simp only [rowSpan, List.toFinset_append, Finset.image_union, Finset.coe_union,
    Submodule.span_union]

/--
To prove that every wire in a candidate 39-bit mask (for example) is already
determined by some smaller subspace of seed/carry bits, and unable to recover
all 128 seed bits, you only need to verify membership in seed bits + carry bits
row by row
-/
public theorem rowSpan_le_iff {sys : LinearCarrySystem} {rs : List Nat}
    {M : Submodule (ZMod 2) (Fin sys.nCols → (ZMod 2))} :
    rowSpan sys rs ≤ M ↔ ∀ r ∈ rs, rowVec sys r ∈ M := by
  simp [rowSpan, Submodule.span_le, Set.subset_def]

-- The carry equations linking additions across the trace
-- now connected to 768 trace rows
theorem carryPreIndices_lt {n : Nat} {rel : CarryRel} (h : carryInBounds n rel) :
    ∀ r ∈ carryPreIndices rel, r < n := by
  cases rel <;> simp_all [carryPreIndices, carryInBounds]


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
    (U W : Submodule (ZMod 2) (Fin sys.nCols → ZMod 2))
    (hUW : U ≤ W) (hmemW : rowSpan sys rs ≤ W) :
    ∃ add : List Nat,
      (∀ r ∈ add, r < sys.nRows) ∧
      rowSpan sys rs ≤ U ⊔ rowSpan sys add ∧
      U ⊔ rowSpan sys add ≤ W ∧
      Module.finrank (ZMod 2) ↥(U ⊔ rowSpan sys add) = Module.finrank (ZMod 2) U + add.length := by
  induction rs generalizing U with
  | nil => exact ⟨[], by simp, by simp, by simpa using hUW, by rw [rowSpan_nil, sup_bot_eq]; simp⟩
  | cons r rs ih =>
    rw [List.forall_mem_cons] at hrs
    rw [rowSpan_cons, sup_le_iff] at hmemW
    by_cases hrU : rowVec sys r ∈ U
    · obtain ⟨add, hlt, hcov, hle, hrk⟩ := ih hrs.2 U hUW hmemW.2
      exact ⟨add, hlt, by simp [Submodule.mem_sup_left hrU, hcov], hle, hrk⟩
    · obtain ⟨add, hlt, hcov, hle, hrk⟩ :=
        ih hrs.2 (U ⊔ Submodule.span (ZMod 2) {rowVec sys r}) (sup_le hUW hmemW.1) hmemW.2
      have hEq : U ⊔ rowSpan sys (r :: add) =
          U ⊔ Submodule.span (ZMod 2) {rowVec sys r} ⊔ rowSpan sys add := by
        rw [rowSpan_cons]; ac_rfl
      refine ⟨r :: add, List.forall_mem_cons.mpr ⟨hrs.1, hlt⟩, ?_, hEq ▸ hle, ?_⟩
      · rw [hEq, rowSpan_cons]; order
      · rw [hEq, hrk, Submodule.finrank_sup_span_singleton hrU, List.length_cons]; omega

/--
I'm gonna be frank. I don't understand wtf is

> "greedily replace an arbitrary linear subspace of guesses
with individual named rows (wires) without increasing the total number of guesses"

so I don't just going to pretend. it's AI generated of course
-/
theorem greedy_exchange_reachable (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    {W W' : Submodule (ZMod 2) (Fin sys.nCols → ZMod 2)}
    (hreach : Reachable sys W W')
    (htarg : Submodule.span (ZMod 2) (targetRows sys : Set _) ≤ W') :
    ∀ U : Submodule (ZMod 2) (Fin sys.nCols → ZMod 2), U ≤ W →
    ∃ gs : List Nat,
      (∀ r ∈ gs, r < sys.nRows) ∧
      (∃ W1, Reachable sys (U ⊔ rowSpan sys gs) W1 ∧
        Submodule.span (ZMod 2) (targetRows sys : Set _) ≤ W1) ∧
      gs.length + Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) W := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro U hUW
    obtain ⟨gs, hgs_lt, hin, hle, hrank⟩ :=
      add_indices_greedy sys sys.targets hwf.2.1 U W' hUW htarg
    exact ⟨gs, hgs_lt, ⟨U ⊔ rowSpan sys gs, .refl, hin⟩,
      by linarith [Submodule.finrank_mono hle]⟩
  | @head W0 _ hstep _ ih =>
    intro U hUW
    cases hstep with
    | fire rel hmem hpre =>
      obtain ⟨add1, hadd1_lt, hadd1_in, hadd1_le, hadd1_rank⟩ :=
        add_indices_greedy sys (carryPreIndices rel) (carryPreIndices_lt (hwf.2.2 rel hmem))
          U _ hUW (rowSpan_le_iff.mpr hpre)
      obtain ⟨add2, hadd2_lt, ⟨W1, hreach2, htarg2⟩, hrank2⟩ :=
        ih (U ⊔ rowSpan sys add1 ⊔ carryDstSpan sys rel) (sup_le_sup_right hadd1_le _)
      have hEq : U ⊔ rowSpan sys (add1 ++ add2) ⊔ carryDstSpan sys rel =
          U ⊔ rowSpan sys add1 ⊔ carryDstSpan sys rel ⊔ rowSpan sys add2 := by
        rw [rowSpan_append]; ac_rfl
      refine ⟨add1 ++ add2, by grind, ⟨W1, ?_, htarg2⟩, ?_⟩
      · refine .head (.fire rel hmem (rowSpan_le_iff.mp ?_)) (hEq ▸ hreach2)
        rw [rowSpan_append]; order
      · simp only [List.length_append]
        linarith [Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ rowSpan sys add1) (carryDstSpan sys rel),
          Submodule.finrank_sup_add_finrank_inf_eq W0 (carryDstSpan sys rel),
          Submodule.finrank_mono (inf_le_inf_right (carryDstSpan sys rel) hadd1_le)]

/--
With the application of Steinitz exchange lemma,

guessing k arbitrary XOR combinations of wires reveals no more
information than guessing k individual wires

> by contrapositive, ruling out all k-wire masks (via the 2^40 check)
rules out every k-bit linear guessing strategy (k<40)
-/
public theorem named_mask_optimal_of_linear_guess
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (G : Finset (Fin sys.nCols → ZMod 2))
    (hsol : SolvesLCS sys G) :
    SolvesNamedMask sys G.card := by
  obtain ⟨W, hreach, htarg⟩ := hsol
  simp only [Submodule.span_union] at hreach
  set O := Submodule.span (ZMod 2) (↑(obsRows sys) : Set (Fin sys.nCols → ZMod 2))
  obtain ⟨gs, hgs_lt, ⟨W1, hreach', htarg'⟩, hrank'⟩ :=
    greedy_exchange_reachable sys hwf hreach htarg O le_sup_left
  have hlen : gs.length ≤ G.card := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq O (Submodule.span (ZMod 2) G)
    have h2 := finrank_span_finset_le_card (R := ZMod 2) G
    dsimp only [Set.finrank] at h2
    omega
  exact ⟨gs, hlen, hgs_lt, W1, by rwa [Submodule.span_union], htarg'⟩


-- ============================================================
-- 1. BitVec ↔ (ZMod 2) bridge & knownSubspace
-- ============================================================

@[simp] public theorem bvToVec_zero {n : Nat} : bvToVec (0#n) = 0 := by
  funext i; simp [bvToVec]

@[simp] public theorem bvToVec_xor {n : Nat} (u v : BitVec n) :
    bvToVec (u ^^^ v) = bvToVec u + bvToVec v := by
  funext i; simp [bvToVec]; grind

public theorem bvToVec_injective {n : Nat} : Function.Injective (@bvToVec n) := fun _ _ h =>
  BitVec.eq_of_getLsbD_eq fun i hi => by
    have := congrFun h ⟨i, hi⟩; simp only [bvToVec] at this; grind

theorem bvToVec_foldl_xor (sys : LinearCarrySystem)
    (srcs : List Nat) (acc : BitVec sys.nCols) :
    bvToVec (srcs.foldl (fun a r => a ^^^ sys.row r) acc) =
      bvToVec acc + (srcs.map (rowVec sys)).sum := by
  induction srcs generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih, rowVec, add_assoc]

def knownSubspace (sys : LinearCarrySystem) (k : BitVec sys.nRows) :
    Submodule (ZMod 2) (Fin sys.nCols → ZMod 2) :=
  Submodule.span (ZMod 2) (rowVec sys '' {r | k.getLsbD r = true})

theorem known_mem_subspace (sys : LinearCarrySystem) {k : BitVec sys.nRows} {r : Nat}
    (hr : k.getLsbD r = true) : rowVec sys r ∈ knownSubspace sys k :=
  Submodule.subset_span ⟨r, hr, rfl⟩

@[simp] theorem knownSubspace_zero (sys : LinearCarrySystem) :
    knownSubspace sys (0#sys.nRows) = ⊥ := by
  simp [knownSubspace]

theorem knownSubspace_or_one_shiftLeft (sys : LinearCarrySystem)
    (k : BitVec sys.nRows) {r : Nat} (hr : r < sys.nRows) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r)) =
      knownSubspace sys k ⊔ Submodule.span (ZMod 2) {rowVec sys r} := by
  have hset : {j | (k ||| (1#sys.nRows <<< r)).getLsbD j = true} =
      insert r {j | k.getLsbD j = true} := by
    ext j; simp; grind
  rw [knownSubspace, hset, Set.image_insert_eq, Set.insert_eq, Submodule.span_union, sup_comm]
  rfl

theorem knownSubspace_or_of_mem (sys : LinearCarrySystem)
    {k : BitVec sys.nRows} {r : Nat}
    (hr : r < sys.nRows) (hmem : rowVec sys r ∈ knownSubspace sys k) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r)) = knownSubspace sys k := by
  rw [knownSubspace_or_one_shiftLeft sys k hr, sup_eq_left, Submodule.span_le]
  simpa using hmem

theorem markKnown_spec (sys : LinearCarrySystem) (rs : List Nat) (k : BitVec sys.nRows) :
    match markKnown sys.nRows rs k with
    | none    => ¬∀ r ∈ rs, r < sys.nRows
    | some k' => (∀ r ∈ rs, r < sys.nRows) ∧
        knownSubspace sys k' = knownSubspace sys k ⊔ rowSpan sys rs := by
  induction rs generalizing k with
  | nil => simp [markKnown]
  | cons r rest ih =>
    simp only [markKnown]
    by_cases hr : r < sys.nRows
    · simp only [hr, ↓reduceIte]
      specialize ih (k ||| (1#sys.nRows <<< r))
      cases h : markKnown sys.nRows rest (k ||| (1#sys.nRows <<< r)) with
      | none =>
        rw [h] at ih
        intro hall
        exact ih fun x hx => hall x (List.mem_cons_of_mem r hx)
      | some k' =>
        rw [h] at ih
        exact ⟨List.forall_mem_cons.mpr ⟨hr, ih.1⟩,
          by rw [ih.2, knownSubspace_or_one_shiftLeft sys k hr, rowSpan_cons, sup_assoc]⟩
    · simp only [hr, ↓reduceIte]
      intro hall
      exact hr (hall r (by simp))

theorem markKnown_of_inBounds (sys : LinearCarrySystem)
    (rs : List Nat) (k : BitVec sys.nRows) (hrs : ∀ r ∈ rs, r < sys.nRows) :
    ∃ k', markKnown sys.nRows rs k = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ⊔ rowSpan sys rs := by
  have h := markKnown_spec sys rs k
  cases hk : markKnown sys.nRows rs k with
  | none => rw [hk] at h; exact absurd hrs h
  | some k' => rw [hk] at h; exact ⟨k', rfl, h.2⟩

@[simp] theorem hasCarry_eq_true {cs : List CarryRel} {rel : CarryRel} :
    hasCarry cs rel = true ↔ rel ∈ cs := by
  induction cs with
  | nil => simp [hasCarry]
  | cons c rest ih => simp only [hasCarry, List.mem_cons]; split <;> grind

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
    (k : BitVec sys.nRows) {v : Fin sys.nCols → ZMod 2}
    (hv : v ∈ knownSubspace sys k) :
    ∃ srcs : List Nat,
      (∀ r ∈ srcs, k.getLsbD r = true) ∧ (srcs.map (rowVec sys)).sum = v := by
  rw [knownSubspace, Finsupp.mem_span_image_iff_linearCombination] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  refine ⟨l.support.toList, fun r hr => hl (Finset.mem_toList.mp hr), ?_⟩
  rw [← List.sum_toFinset (rowVec sys) l.support.nodup_toList, Finset.toList_toFinset,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h1 : l r = 1 :=
    (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (Finsupp.mem_support_iff.mp hr)
  simp [h1]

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
    rw [List.forall_mem_cons] at hrs hmem
    obtain ⟨srcs, hsrcs, hsum⟩ := exists_xor_srcs_of_mem_known sys k hmem.1
    have hfold : srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) = sys.row r :=
      bvToVec_injective (by simpa [bvToVec_foldl_xor, rowVec] using hsum)
    have hstep : checkStep sys k (.xor r srcs) = some (k ||| (1#sys.nRows <<< r)) := by
      simp [checkStep, Step.dst, Step.inputs, Step.justified,
        hrs.1, List.all_eq_true.mpr hsrcs, hfold]
    have hsub1 := knownSubspace_or_of_mem sys hrs.1 hmem.1
    obtain ⟨steps', k', hcheck', hsub', hmono', hrest'⟩ :=
      ih _ hrs.2 (hsub1.symm ▸ hmem.2)
    exact ⟨.xor r srcs :: steps', k',
      by simpa [checkSteps, hstep] using hcheck',
      hsub'.trans hsub1,
      fun j hj => hmono' j (by simp [hj]),
      List.forall_mem_cons.mpr ⟨hmono' r (by simp [hrs.1]), hrest'⟩⟩

theorem synth_reachable_steps (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    {k : BitVec sys.nRows} {W : Submodule (ZMod 2) (Fin sys.nCols → ZMod 2)}
    (hreach : Reachable sys (knownSubspace sys k) W) :
    ∃ steps k', checkSteps sys k steps = some k' ∧ knownSubspace sys k' = W := by
  induction hreach with
  | refl => exact ⟨[], k, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨steps1, kMid, hcheck1, hkMid⟩ := ih
    cases hstep with
    | fire rel hmem hpre =>
      have hb := hwf.2.2 rel hmem
      obtain ⟨stepsPre, kPre, hcheckPre, hsubPre, _, hbitsPre⟩ :=
        synth_rows_steps sys (carryPreIndices rel) kMid
          (carryPreIndices_lt hb) (fun r hr => hkMid.symm ▸ hpre r hr)
      have hcarry : ∃ step kNext, checkStep sys kPre step = some kNext ∧
          knownSubspace sys kNext = knownSubspace sys kPre ⊔ carryDstSpan sys rel := by
        have hc := hasCarry_eq_true.mpr hmem
        cases rel with
        | carry2 dst x y =>
          exact ⟨.carry2 dst x y, _, by simp_all [carryPreIndices, checkStep, Step.dst, Step.inputs,
            Step.justified, carryInBounds], knownSubspace_or_one_shiftLeft sys kPre hb.1⟩
        | carry3 dst x y cin =>
          exact ⟨.carry3 dst x y cin, _, by simp_all [carryPreIndices, checkStep, Step.dst,
            Step.inputs, Step.justified, carryInBounds], knownSubspace_or_one_shiftLeft sys kPre hb.1⟩
      obtain ⟨step, kNext, hstep', hkNext⟩ := hcarry
      exact ⟨steps1 ++ stepsPre ++ [step], kNext,
        checkSteps_append sys (steps1 ++ stepsPre) [step]
          (checkSteps_append sys steps1 stepsPre hcheck1 hcheckPre) (by simp [checkSteps, hstep']),
        by rw [hkNext, hsubPre, hkMid]⟩

public theorem lcs_to_checked_circuit
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (gs : List Nat) (hsol : SolvesNamedIndices sys gs) :
    ∃ circ : Circuit, circ.guesses = gs ∧ circ.check sys = true := by
  obtain ⟨hgs_lt, W, hreach, htarg⟩ := hsol
  obtain ⟨k1, hk1, hsub1⟩ := markKnown_of_inBounds sys sys.obs (0#sys.nRows) hwf.1
  obtain ⟨k2, hk2, hsub2⟩ := markKnown_of_inBounds sys gs k1 hgs_lt
  have hk2_sub : knownSubspace sys k2 =
      Submodule.span (ZMod 2) ((obsRows sys : Set _) ∪ (gs.toFinset.image (rowVec sys) : Set _)) := by
    simp [hsub2, hsub1, rowSpan, obsRows, Submodule.span_union]
  obtain ⟨steps1, k3, hcheck1, hsub3⟩ := synth_reachable_steps sys hwf (hk2_sub.symm ▸ hreach)
  obtain ⟨steps2, k4, hcheck2, _, _, hbits⟩ :=
    synth_rows_steps sys sys.targets k3 hwf.2.1 (fun r hr => hsub3.symm ▸ rowSpan_le_iff.mp htarg r hr)
  exact ⟨{ guesses := gs, steps := steps1 ++ steps2 }, rfl, by
    simpa [Circuit.check, hk1, hk2, checkSteps_append sys steps1 steps2 hcheck1 hcheck2,
      List.all_eq_true] using hbits⟩

-- ============================================================
-- 3. Soundness: checked Circuit → LinearCarrySystem
-- ============================================================

theorem checkStep_sound (sys : LinearCarrySystem)
    (k k' : BitVec sys.nRows) (s : Step)
    (hstep : checkStep sys k s = some k') :
    Reachable sys (knownSubspace sys k) (knownSubspace sys k') := by
  simp only [checkStep, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hstep
  obtain ⟨hdst, hinputs, hjust, rfl⟩ := hstep
  cases s with
  | xor dst srcs =>
    simp only [Step.dst, Step.inputs, Step.justified, beq_iff_eq] at hdst hinputs hjust ⊢
    have hmem : rowVec sys dst ∈ knownSubspace sys k := by
      rw [rowVec, ← hjust, bvToVec_foldl_xor, bvToVec_zero, zero_add]
      exact list_sum_mem fun _ hv => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
        exact known_mem_subspace sys (hinputs r hr)
    rw [knownSubspace_or_of_mem sys hdst hmem]
  | carry2 dst x y =>
    rw [knownSubspace_or_one_shiftLeft sys k hdst]
    exact .single (.fire (.carry2 dst x y) (by simpa [Step.justified] using hjust)
      fun r hr => known_mem_subspace sys (hinputs r hr))
  | carry3 dst x y cin =>
    rw [knownSubspace_or_one_shiftLeft sys k hdst]
    exact .single (.fire (.carry3 dst x y cin) (by simpa [Step.justified] using hjust)
      fun r hr => known_mem_subspace sys (hinputs r hr))

theorem checkSteps_sound (sys : LinearCarrySystem)
    (steps : List Step) (k k' : BitVec sys.nRows)
    (hcheck : checkSteps sys k steps = some k') :
    Reachable sys (knownSubspace sys k) (knownSubspace sys k') := by
  induction steps generalizing k with
  | nil =>
    obtain rfl : k = k' := by simpa [checkSteps] using hcheck
    exact .refl
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some kMid =>
      exact (checkStep_sound sys k kMid s hstep).trans (ih kMid (by simpa [hstep] using hcheck))

public theorem checked_circuit_to_lcs
    (sys : LinearCarrySystem) (circ : Circuit)
    (hcheck : circ.check sys = true) :
    SolvesNamedIndices sys circ.guesses := by
  have hiff : circ.check sys = true ↔
      ∃ k1 k2 k3,
        markKnown sys.nRows sys.obs (0#sys.nRows) = some k1 ∧
        markKnown sys.nRows circ.guesses k1 = some k2 ∧
        checkSteps sys k2 circ.steps = some k3 ∧
        ∀ t ∈ sys.targets, k3.getLsbD t = true := by
    simp only [Circuit.check]; repeat (split <;> simp [*])
  obtain ⟨k1, k2, k3, h1, h2, h3, htargets⟩ := hiff.mp hcheck
  have hs1 := markKnown_spec sys sys.obs (0#sys.nRows); rw [h1] at hs1
  have hs2 := markKnown_spec sys circ.guesses k1; rw [h2] at hs2
  have hreach := checkSteps_sound sys circ.steps k2 k3 h3
  simp only [hs2.2, hs1.2, knownSubspace_zero, bot_sup_eq, rowSpan] at hreach
  rw [← obsRows, ← Submodule.span_union] at hreach
  exact ⟨hs2.1, knownSubspace sys k3, hreach,
    rowSpan_le_iff.mpr fun t ht => known_mem_subspace sys (htargets t ht)⟩

public theorem checked_circuit_iff_lcs
    (sys : LinearCarrySystem) (hwf : SystemWellFormed sys)
    (gs : List Nat) :
    SolvesNamedIndices sys gs ↔
      ∃ circ : Circuit, circ.guesses = gs ∧ circ.check sys = true :=
  ⟨lcs_to_checked_circuit sys hwf gs,
   fun ⟨circ, hgs, hcheck⟩ => hgs ▸ checked_circuit_to_lcs sys circ hcheck⟩

-- ============================================================
-- 4. Concrete Xoroshiro bridge & Mask Sufficiency
-- ============================================================

public theorem next64Double_eq_xoroshiro (s : In2) :
    next64Double s = Xoroshiro s := by
  rw [next64Double_iff_From2NextLongs]
  rcases s with ⟨lo, hi⟩
  simp only [From2NextLongs, Xoroshiro, regS, regL, regH, _root_.rotl, rotl]
  rw [BitVec.xor_comm hi lo]

public theorem circuit_check_gives_haveToGuess
    (circ : Circuit) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes next64Double ast (2 ^ circ.guesses.length) := by
  let sol := mkXoroshiroSolution circ h
  exact ⟨{
    reconstruct := fun y g => sol.reconstruct y (BitVec.ofFin g)
    witness     := fun x => (sol.witness x).toFin
    complete    := fun x => by rw [next64Double_eq_xoroshiro]; exact sol.complete x
    complexity  := ⟨circ, h, rfl, rfl⟩
  }, trivial⟩

theorem xoroshiroSystem_wf : SystemWellFormed xoroshiroSystem := by
  have hchain : ∀ rc rx ry rotX, rc < 12 → rx < 12 → ry < 12 →
      ∀ rel ∈ carryChain rc rx ry rotX, carryInBounds 768 rel := by
    intro rc rx ry rotX _ _ _ rel hrel
    simp only [carryChain, List.mem_cons, List.mem_map, List.mem_range] at hrel
    rcases hrel with rfl | ⟨k, hk, rfl⟩ <;> cases rotX <;> simp [carryInBounds] <;> omega
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_⟩
  · simp only [xoroshiroSystem, regIndices, List.mem_append, List.mem_range'] at hr ⊢; omega
  · simp only [xoroshiroSystem, regIndices, List.mem_append, List.mem_range'_1] at hr ⊢; omega
  · simp only [xoroshiroSystem, List.mem_append, or_assoc]
    rintro rel (h | h | h | h) <;> refine hchain _ _ _ _ ?_ ?_ ?_ rel h <;> decide

theorem obs_union_image_eq (sys : LinearCarrySystem) {gs₁ gs₂ : List Nat}
    (h : ∀ r, (r ∈ sys.obs ∨ r ∈ gs₁) ↔ (r ∈ sys.obs ∨ r ∈ gs₂)) :
    (↑(obsRows sys) : Set (Fin sys.nCols → ZMod 2)) ∪ ↑(gs₁.toFinset.image (rowVec sys)) =
      ↑(obsRows sys) ∪ ↑(gs₂.toFinset.image (rowVec sys)) := by
  simp only [obsRows, ← Finset.coe_union, ← Finset.image_union]
  refine congrArg (fun s : Finset Nat => (↑(s.image (rowVec sys)) : Set (Fin sys.nCols → ZMod 2))) ?_
  ext r; simpa using h r

def maskBitPos (r : Nat) : Nat := (11 - r / 64) * 64 + r % 64

def listToMask (rs : List Nat) : Mask :=
  rs.foldl (fun acc r => acc ||| (1#768 <<< maskBitPos r)) (0#768)

theorem getLsbD_listToMask_fold (rs : List Nat) (acc : Mask) (j : Nat) :
    (rs.foldl (fun m r => m ||| (1#768 <<< maskBitPos r)) acc).getLsbD j =
      (acc.getLsbD j || decide (∃ r ∈ rs, maskBitPos r = j)) := by
  induction rs generalizing acc with
  | nil => simp
  | cons r rest ih =>
    have hr : maskBitPos r < 768 := by unfold maskBitPos; omega
    have hbit : (acc ||| (1#768 <<< maskBitPos r)).getLsbD j =
        (acc.getLsbD j || decide (maskBitPos r = j)) := by
      change (acc ||| BitVec.twoPow 768 (maskBitPos r)).getLsbD j = _
      simp [BitVec.getLsbD_twoPow, hr]
    simp only [List.foldl_cons, ih, hbit]; grind

theorem mem_maskGuessIndices_listToMask {gs : List Nat}
    (hgs : ∀ r ∈ gs, r < 768) (r : Nat) :
    r ∈ maskGuessIndices (listToMask gs) ↔ r ∈ gs ∧ r / 64 ≠ 7 ∧ r / 64 ≠ 11 := by
  simp only [maskGuessIndices, List.mem_filter, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, ne_eq, listToMask, getLsbD_listToMask_fold,
    BitVec.getLsbD_zero, Bool.false_or, decide_eq_true_eq]
  constructor
  · rintro ⟨hr, ⟨h7, h11⟩, x, hx, hEq⟩
    have hxr : x = r := by have := hgs x hx; unfold maskBitPos at hEq; omega
    exact ⟨hxr ▸ hx, h7, h11⟩
  · rintro ⟨hr, h7, h11⟩
    exact ⟨hgs r hr, ⟨h7, h11⟩, r, hr, rfl⟩

theorem obs_of_plane_7_or_11 {r : Nat} (hr : r < 768)
    (h : r / 64 = 7 ∨ r / 64 = 11) : r ∈ xoroshiroSystem.obs := by
  simp only [xoroshiroSystem, regIndices, List.mem_append, List.mem_range'_1]
  omega

theorem solvesLCS_to_mask (k : Nat)
    (G : Finset (Fin xoroshiroSystem.nCols → ZMod 2))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    ∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (maskGuessIndices m) ∧
      (maskGuessIndices m).length ≤ k := by
  obtain ⟨gs, hlen, hgs_lt, W, hreach, htarg⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem xoroshiroSystem_wf G hsol
  let m := listToMask gs
  have hmem := mem_maskGuessIndices_listToMask hgs_lt
  have hset := obs_union_image_eq xoroshiroSystem (gs₁ := maskGuessIndices m) (gs₂ := gs) fun r => by
    simp only [m, hmem]
    by_cases hp : r / 64 = 7 ∨ r / 64 = 11
    · exact ⟨fun h => h.elim Or.inl (fun hr => Or.inr hr.1),
        fun h => h.elim Or.inl (fun hr => Or.inl (obs_of_plane_7_or_11 (hgs_lt r hr) hp))⟩
    · grind
  refine ⟨m, ⟨fun r hr => hgs_lt r ((hmem r).mp hr).1, W, by rwa [hset], htarg⟩, ?_⟩
  calc (maskGuessIndices m).length
      = (maskGuessIndices m).toFinset.card :=
        (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
    _ ≤ gs.toFinset.card := Finset.card_le_card fun r hr => by
        simp only [List.mem_toFinset, m, hmem] at hr ⊢; exact hr.1
    _ ≤ gs.length := List.toFinset_card_le gs
    _ ≤ G.card := hlen
    _ ≤ k := hcard

theorem iff_and_iff_of_cycle {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) (h3 : R → P) :
    (P ↔ Q) ∧ (Q ↔ R) :=
  ⟨⟨h1, h3 ∘ h2⟩, ⟨h2, h1 ∘ h3⟩⟩

public theorem solvesLCS_iff_mask_iff_circuit :
    Conjecture1c_MaskSufficiency := by
  intro k
  refine iff_and_iff_of_cycle (fun ⟨G, hcard, hsol⟩ => solvesLCS_to_mask k G hcard hsol) ?_ ?_
  · rintro ⟨m, hsol, hlen⟩
    obtain ⟨circ, hgs, hcheck⟩ :=
      lcs_to_checked_circuit xoroshiroSystem xoroshiroSystem_wf _ hsol
    exact ⟨circ, hcheck, hgs ▸ hlen⟩
  · rintro ⟨circ, hcheck, hlen⟩
    obtain ⟨_, W, hreach, htarg⟩ := checked_circuit_to_lcs xoroshiroSystem circ hcheck
    exact ⟨circ.guesses.toFinset.image (rowVec xoroshiroSystem),
      Finset.card_image_le.trans ((List.toFinset_card_le _).trans hlen),
      ⟨W, by simpa only [Finset.coe_union] using hreach, htarg⟩⟩

public theorem haveToGuessXTimes_of_solvesLCS :
    Conjecture1a_NoPrune_LCSRealizability := by
  intro k G hcard hsol
  obtain ⟨gs, hlen, hgs_lt, W, hreach, htarg⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem xoroshiroSystem_wf G hsol
  let gs' := gs ++ List.replicate (k - gs.length) 448
  have h448 : 448 ∈ xoroshiroSystem.obs := by
    simp [xoroshiroSystem, regIndices, List.mem_range']
  have hset := obs_union_image_eq xoroshiroSystem (gs₁ := gs') (gs₂ := gs) fun r => by
    simp only [gs', List.mem_append, List.mem_replicate]; grind
  have hsol' : SolvesNamedIndices xoroshiroSystem gs' :=
    ⟨fun r hr => by
      simp only [gs', List.mem_append, List.mem_replicate] at hr
      rcases hr with hr | ⟨_, rfl⟩
      · exact hgs_lt r hr
      · decide,
     W, by rwa [hset], htarg⟩
  obtain ⟨circ, hgs, hcheck⟩ :=
    lcs_to_checked_circuit xoroshiroSystem xoroshiroSystem_wf gs' hsol'
  have hlen' : circ.guesses.length = k := by
    simp [hgs, gs', Nat.add_sub_of_le (hlen.trans hcard)]
  simpa [hlen'] using circuit_check_gives_haveToGuess circ hcheck
