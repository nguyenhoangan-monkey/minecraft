module

public import Minecraft.Xoroshiro.LinearCarry
import all Minecraft.Xoroshiro.LinearCarry
import Mathlib.Tactic.Lemma

-- bitVecAsZMod2

@[simp] lemma bvToVec_zero {n : Nat} : bvToVec (0#n) = 0 := by
  funext i; simp [bvToVec]

@[simp] lemma bvToVec_xor {n : Nat} (u v : BitVec n) :
    bvToVec (u ^^^ v) = bvToVec u + bvToVec v := by
  funext i; simp [bvToVec]; grind

lemma bvToVec_injective {n : Nat} : Function.Injective (@bvToVec n) := fun _ _ h =>
  BitVec.eq_of_getLsbD_eq fun i hi => by
    have := congrFun h ⟨i, hi⟩; simp only [bvToVec] at this; grind

lemma bvToVec_foldl_xor (sys : ArxGf2System) (srcs : List Nat) (acc : BitVec sys.nCols) :
    bvToVec (srcs.foldl (fun a r => a ^^^ sys.row r) acc) =
      bvToVec acc + (srcs.map (seedCarryVector sys)).sum := by
  induction srcs generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih, seedCarryVector, add_assoc]

def knownSubspace (sys : ArxGf2System) (k : BitVec sys.nRows) : WireSubspace sys :=
  Submodule.span (ZMod 2) (seedCarryVector sys '' {r | k.getLsbD r = true})

lemma known_mem_subspace (sys : ArxGf2System) {k : BitVec sys.nRows} {r : Nat}
    (hr : k.getLsbD r = true) : seedCarryVector sys r ∈ knownSubspace sys k :=
  Submodule.subset_span ⟨r, hr, rfl⟩

@[simp] lemma knownSubspace_zero (sys : ArxGf2System) : knownSubspace sys (0#sys.nRows) = ⊥ := by
  simp [knownSubspace]

lemma knownSubspace_or_one_shiftLeft (sys : ArxGf2System)
    (k : BitVec sys.nRows) {r : Nat} (hr : r < sys.nRows) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r)) =
      knownSubspace sys k ⊔ Submodule.span (ZMod 2) {seedCarryVector sys r} := by
  have hset : {j | (k ||| (1#sys.nRows <<< r)).getLsbD j = true} =
      insert r {j | k.getLsbD j = true} := by ext j; simp; grind
  rw [knownSubspace, hset, Set.image_insert_eq, Set.insert_eq, Submodule.span_union, sup_comm]
  rfl

lemma knownSubspace_or_of_mem (sys : ArxGf2System) {k : BitVec sys.nRows} {r : Nat}
    (hr : r < sys.nRows) (hmem : seedCarryVector sys r ∈ knownSubspace sys k) :
    knownSubspace sys (k ||| (1#sys.nRows <<< r)) = knownSubspace sys k := by
  rw [knownSubspace_or_one_shiftLeft sys k hr, sup_eq_left, Submodule.span_le]; simpa using hmem

lemma decideKnownBits_spec (sys : ArxGf2System) (rs : List Nat) (k : BitVec sys.nRows) :
    (∀ k', decideKnownBits sys.nRows rs k = some k' →
      (∀ r ∈ rs, r < sys.nRows) ∧
      knownSubspace sys k' = knownSubspace sys k ⊔ determinedWireSpan sys rs) ∧
    ((∀ r ∈ rs, r < sys.nRows) → ∃ k', decideKnownBits sys.nRows rs k = some k') := by
  induction rs generalizing k with
  | nil => simp [decideKnownBits]
  | cons r rest ih =>
    by_cases hlt : r < sys.nRows
    · simpa only [decideKnownBits, hlt, ↓reduceIte, List.forall_mem_cons, true_and,
        rowSpan_cons, knownSubspace_or_one_shiftLeft sys k hlt, sup_assoc]
        using ih (k ||| (1#sys.nRows <<< r))
    · simp [decideKnownBits, hlt]

lemma checkSteps_append (sys : ArxGf2System) (s1 s2 : List CircuitStep)
    {k k1 k2 : BitVec sys.nRows}
    (h1 : checkSteps sys k s1 = some k1) (h2 : checkSteps sys k1 s2 = some k2) :
    checkSteps sys k (s1 ++ s2) = some k2 := by
  induction s1 generalizing k with
  | nil => simp_all [checkSteps]
  | cons s ss ih =>
    simp only [List.cons_append, checkSteps] at h1 ⊢
    cases hstep : checkStep sys k s <;> simp_all

def CarryRel.toStep : CarryRel → CircuitStep
  | .carry2 dst x y     => .carry2 dst x y
  | .carry3 dst x y cin => .carry3 dst x y cin

lemma exists_xor_srcs_of_mem_known (sys : ArxGf2System)
    (k : BitVec sys.nRows) {v : TraceVec sys} (hv : v ∈ knownSubspace sys k) :
    ∃ srcs : List Nat,
      (∀ r ∈ srcs, k.getLsbD r = true) ∧ (srcs.map (seedCarryVector sys)).sum = v := by
  rw [knownSubspace, Finsupp.mem_span_image_iff_linearCombination] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  refine ⟨l.support.toList, fun r hr => hl (Finset.mem_toList.mp hr), ?_⟩
  rw [← List.sum_toFinset (seedCarryVector sys) l.support.nodup_toList, Finset.toList_toFinset,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h1 : l r = 1 :=
    (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (Finsupp.mem_support_iff.mp hr)
  simp [h1]

lemma synth_rows_steps (sys : ArxGf2System) (rs : List Nat) (k : BitVec sys.nRows)
    (hrs : ∀ r ∈ rs, r < sys.nRows)
    (hmem : ∀ r ∈ rs, seedCarryVector sys r ∈ knownSubspace sys k) :
    ∃ steps k', checkSteps sys k steps = some k' ∧
      knownSubspace sys k' = knownSubspace sys k ∧
      (∀ j, k.getLsbD j = true → k'.getLsbD j = true) ∧
      (∀ r ∈ rs, k'.getLsbD r = true) := by
  induction rs generalizing k with
  | nil => exact ⟨[], k, rfl, rfl, fun _ h => h, by simp⟩
  | cons r rest ih =>
    rw [List.forall_mem_cons] at hrs hmem
    obtain ⟨srcs, hsrcs, hsum⟩ := exists_xor_srcs_of_mem_known sys k hmem.1
    have hfold : srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#sys.nCols) = sys.row r :=
      bvToVec_injective (by simpa [bvToVec_foldl_xor, seedCarryVector] using hsum)
    have hstep : checkStep sys k (.xor r srcs) = some (k ||| (1#sys.nRows <<< r)) :=
      checkStep_eq_some_iff.mpr ⟨hrs.1, hsrcs, by simp [CircuitStep.justified, hfold], rfl⟩
    have hsub1 := knownSubspace_or_of_mem sys hrs.1 hmem.1
    obtain ⟨steps', k', hcheck', hsub', hmono', hrest'⟩ := ih _ hrs.2 (hsub1.symm ▸ hmem.2)
    exact ⟨.xor r srcs :: steps', k', by simpa [checkSteps, hstep] using hcheck',
      hsub'.trans hsub1, fun j hj => hmono' j (by simp [hj]),
      List.forall_mem_cons.mpr ⟨hmono' r (by simp [hrs.1]), hrest'⟩⟩

lemma synth_trace_to_targets (sys : ArxGf2System) (hwf : SystemWellFormed sys)
    (rels : List CarryRel) {k : BitVec sys.nRows} {W : WireSubspace sys}
    (htrace : ValidCarryTrace sys (knownSubspace sys k) rels W)
    (htarg : targetSpan sys ≤ W) :
    ∃ steps k', checkSteps sys k steps = some k' ∧ ∀ t ∈ sys.targets, k'.getLsbD t = true := by
  induction rels generalizing k with
  | nil =>
    obtain ⟨steps, k', hcheck, _, _, hbits⟩ :=
      synth_rows_steps sys sys.targets k hwf.targets_lt (rowSpan_le_iff.mp (htrace ▸ htarg))
    exact ⟨steps, k', hcheck, hbits⟩
  | cons rel rest ih =>
    obtain ⟨hmem, hpre, htail⟩ := htrace
    have hb := hwf.carries_inRange rel hmem
    obtain ⟨stepsPre, kPre, hcheckPre, hsubPre, _, hbitsPre⟩ :=
      synth_rows_steps sys (carryPreIndices rel) k (carryInputs_below_nRows hb) hpre
    have hdst : rel.toStep.dst < sys.nRows := by cases rel <;> exact hb.1
    have hstep : checkStep sys kPre rel.toStep = some (kPre ||| (1#sys.nRows <<< rel.toStep.dst)) :=
      checkStep_eq_some_iff.mpr ⟨hdst,
        by cases rel <;> simpa [CarryRel.toStep, CircuitStep.inputs, carryPreIndices] using hbitsPre,
        by cases rel <;> simp [CarryRel.toStep, CircuitStep.justified, hmem], rfl⟩
    have hkNext : knownSubspace sys (kPre ||| (1#sys.nRows <<< rel.toStep.dst)) =
        knownSubspace sys k ⊔ carryOutputSpan sys rel := by
      rw [knownSubspace_or_one_shiftLeft sys kPre hdst, hsubPre]
      cases rel <;> rfl
    obtain ⟨stepsRest, kEnd, hcheckRest, hbits⟩ := ih (hkNext.symm ▸ htail)
    exact ⟨stepsPre ++ rel.toStep :: stepsRest, kEnd,
      checkSteps_append sys stepsPre (rel.toStep :: stepsRest) hcheckPre
        (by simpa [checkSteps, hstep] using hcheckRest), hbits⟩

lemma decideObsAndGuesses_subspace (sys : ArxGf2System) (gs : List Nat)
    {k1 k2 : BitVec sys.nRows}
    (h1 : decideKnownBits sys.nRows sys.obs (0#sys.nRows) = some k1)
    (h2 : decideKnownBits sys.nRows gs k1 = some k2) :
    (∀ r ∈ gs, r < sys.nRows) ∧
    knownSubspace sys k2 =
      Submodule.span (ZMod 2)
        ((sys.obs.toFinset.image (seedCarryVector sys) ∪ gs.toFinset.image (seedCarryVector sys)) :
          Set _) := by
  have hs1 := (decideKnownBits_spec sys sys.obs (0#sys.nRows)).1 k1 h1
  have hs2 := (decideKnownBits_spec sys gs k1).1 k2 h2
  refine ⟨hs2.1, ?_⟩
  simp [hs2.2, hs1.2, knownSubspace_zero, determinedWireSpan, Submodule.span_union]

theorem checkedCircuit_of_linearCarry
    (sys : ArxGf2System) (hwf : SystemWellFormed sys)
    (gs : List Nat) (hsol : SolvesNamedIndices sys gs) :
    ∃ circ : Circuit, circ.guesses = gs ∧ circ.check sys = true := by
  obtain ⟨hgs_lt, rels, W, htrace, htarg⟩ := hsol
  obtain ⟨k1, hk1⟩ := (decideKnownBits_spec sys sys.obs (0#sys.nRows)).2 hwf.obs_lt
  obtain ⟨k2, hk2⟩ := (decideKnownBits_spec sys gs k1).2 hgs_lt
  have hsub := (decideObsAndGuesses_subspace sys gs hk1 hk2).2
  obtain ⟨steps, k3, hcheck, hbits⟩ := synth_trace_to_targets sys hwf rels (hsub.symm ▸ htrace) htarg
  exact ⟨{ guesses := gs, steps }, rfl,
    Circuit.check_eq_true_iff.mpr ⟨k1, k2, k3, hk1, hk2, hcheck, hbits⟩⟩

def extractCarries : List CircuitStep → List CarryRel
  | [] => []
  | .xor _ _ :: ss => extractCarries ss
  | .carry2 dst x y :: ss => .carry2 dst x y :: extractCarries ss
  | .carry3 dst x y cin :: ss => .carry3 dst x y cin :: extractCarries ss

lemma checkSteps_toValidCarryTrace (sys : ArxGf2System)
    (steps : List CircuitStep) {k k' : BitVec sys.nRows}
    (hcheck : checkSteps sys k steps = some k') :
    ValidCarryTrace sys (knownSubspace sys k) (extractCarries steps) (knownSubspace sys k') := by
  induction steps generalizing k with
  | nil => obtain rfl : k = k' := (by simpa [checkSteps] using hcheck); rfl
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some kMid =>
      obtain ⟨hdst, hinputs, hjust, rfl⟩ := checkStep_eq_some_iff.mp hstep
      have htail := ih (by simpa [hstep] using hcheck)
      cases s with
      | xor dst srcs =>
        simp only [CircuitStep.dst, CircuitStep.inputs, CircuitStep.justified, beq_iff_eq] at hdst hinputs hjust htail
        have hmem : seedCarryVector sys dst ∈ knownSubspace sys k := by
          rw [seedCarryVector, ← hjust, bvToVec_foldl_xor, bvToVec_zero, zero_add]
          exact list_sum_mem fun _ hv => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
            exact known_mem_subspace sys (hinputs r hr)
        rwa [knownSubspace_or_of_mem sys hdst hmem] at htail
      | carry2 dst x y | carry3 dst x y cin =>
        simp only [CircuitStep.dst] at hdst htail
        rw [knownSubspace_or_one_shiftLeft sys k hdst] at htail
        exact ⟨by simpa [CircuitStep.justified] using hjust,
          fun r hr => known_mem_subspace sys (hinputs r hr), htail⟩

public theorem linearCarry_of_checkedCircuit
    (sys : ArxGf2System) (circ : Circuit) (hcheck : circ.check sys = true) :
    SolvesNamedIndices sys circ.guesses := by
  obtain ⟨k1, k2, k3, h1, h2, h3, htargets⟩ := Circuit.check_eq_true_iff.mp hcheck
  obtain ⟨hgs_lt, hsub⟩ := decideObsAndGuesses_subspace sys circ.guesses h1 h2
  exact ⟨hgs_lt, extractCarries circ.steps, knownSubspace sys k3,
    hsub ▸ checkSteps_toValidCarryTrace sys circ.steps h3,
    rowSpan_le_iff.mpr fun t ht => known_mem_subspace sys (htargets t ht)⟩
