module

public import Minecraft.Xoroshiro.SplitPlan
import Mathlib.Tactic.Lemma
meta import Minecraft.Xoroshiro.SplitPlan  -- shake: keep
meta import Minecraft.Xoroshiro.Tetrahedron  -- shake: keep

section Tri3

def tri3Shears : List ShearStep :=
  [ shearPivot 23 tri0a
  , shearPivot 25 tri1a
  , shearPivot 29 tri1b
  , shearPivot 39 tri2a
  , shearPivot 12 tri2b ]

abbrev tri3Plan : SplitPlan where
  decodedWidth := 6
  rawWidth := 34
  width_sum := rfl
  tailRadices := [3, 3, 3]
  steps := tri3Shears
  perm := permOfList (completePerm 40 [23, 19, 25, 29, 39, 12])
  decode := SplitPlan.wiredDecode [3, 3, 3] (by decide)

def tri3Valid (u : BitVec 6) : Bool :=
  inTriangle (u.getLsbD 0) (u.getLsbD 1) &&
    inTriangle (u.getLsbD 2) (u.getLsbD 3) &&
    inTriangle (u.getLsbD 4) (u.getLsbD 5)

lemma tri3Valid_digitsFit (u : BitVec 6) (hu : tri3Valid u = true) :
    DigitsFit [3, 3, 3] fun l => u.getLsbD l := by
  simp only [tri3Valid, Bool.and_eq_true] at hu
  exact ⟨digitFit_three _ hu.1.1, digitFit_three _ hu.1.2, digitFit_three _ hu.2, trivial⟩

lemma satisfiesPolytope_iff_tri3Valid (out : TwoOutputs) (w : GuessBits) :
    satisfiesPolytope tetraConstraints out w = true ↔
      tri3Valid (tri3Plan.equiv out w).1 = true := by
  rw [satisfiesPolytope_tetraConstraints_iff]
  simp (disch := decide) only [tri3Valid, inTriangle, Bool.and_eq_true, Bool.not_eq_true',
    and_assoc,
    SplitPlan.getLsbD_equiv_fst (P := tri3Plan) out w]
  rw [target_eval_eq_eval_applyShears tri3Shears (guessBit 23) tri0a,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 19) tri0b,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 25) tri1a,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 29) tri1b,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 39) tri2a,
    target_eval_eq_eval_applyShears tri3Shears (guessBit 12) tri2b]
  simp only [eval_guessBit]
  rfl

lemma tetraVolume_eq (out : TwoOutputs) :
    (Finset.univ.filter fun w : GuessBits => satisfiesPolytope tetraConstraints out w = true).card =
      27 * 2 ^ 34 := by
  calc
    _ = ((Finset.univ.filter fun u : BitVec 6 => tri3Valid u = true) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ 34)))).card :=
      Finset.card_equiv
        ((tri3Plan.equiv out).trans
          ((Equiv.refl _).prodCongr
            ⟨BitVec.toFin, BitVec.ofFin, fun _ => by simp, fun _ => by simp⟩))
        (by simp [satisfiesPolytope_iff_tri3Valid])
    _ = (Finset.univ.filter fun u : BitVec 6 => tri3Valid u = true).card * 2 ^ 34 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = 27 * 2 ^ 34 := by
      rw [show (Finset.univ.filter fun u : BitVec 6 => tri3Valid u = true).card = 27 by decide]

def tri3Unranker : VerifiedUnrankerXoro tetraWitness (27 * 2 ^ 34) :=
  tri3Plan.toVerified (fun out w => satisfiesPolytope tetraConstraints out w = true)
    tetraRelaxationSoundness fun out w hw =>
      tri3Plan.exists_decodeFn_wired (by decide) rfl out _
        (tri3Valid_digitsFit _ ((satisfiesPolytope_iff_tri3Valid out w).mp hw))

set_option maxRecDepth 100000 in
lemma tri3Plan_cost : tri3Plan.cost = 5 := by decide

lemma tri3Unranker_fast : ConcreteUFastXoro 16 (27 * 2 ^ 34) 40 tri3Unranker.unrank :=
  ConcreteUFast.mono (by rw [tri3Plan_cost]; decide) tri3Plan.concreteUFast

public theorem exists_worstCaseVolume :
    ∃ (k : Nat) (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
      (hk : circ.guesses.length = k) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      (∀ s : SeedPair,
        satisfiesPolytope cs (From2NextLongs s)
          ((hk ▸ makeXoroSolution circ h).witness s) = true) ∧
      ∀ out : TwoOutputs,
        (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N :=
  ⟨40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, 27 * 2 ^ 34,
    by decide, by decide, tetraRelaxationSoundness, fun out => (tetraVolume_eq out).le⟩

public theorem exists_fastTetraUnranker :
    ∃ (UFast : UnrankerXoro) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∃ (k : Nat) (circ : Circuit 768) (h : circ.check xoroshiroSystem = true)
        (hk : circ.guesses.length = k)
        (cs : List (TetrahedronConstraint k))
        (U : VerifiedUnrankerXoro (hk ▸ makeXoroSolution circ h).witness N),
        (∀ s : SeedPair,
          satisfiesPolytope cs (From2NextLongs s)
            ((hk ▸ makeXoroSolution circ h).witness s) = true) ∧
        (∀ out : TwoOutputs,
          (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N) ∧
        (∀ out w, U.valid out w ↔ satisfiesPolytope cs out w = true) ∧
        UFast N k U.unrank :=
  ⟨ConcreteUFastXoro 16, 27 * 2 ^ 34, by decide, by decide,
    40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, tri3Unranker,
    tetraRelaxationSoundness, fun out => (tetraVolume_eq out).le, fun _ _ => Iff.rfl,
    tri3Unranker_fast⟩

public theorem exists_unranker_tri3 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (27 * 2 ^ 34),
      ConcreteUFastXoro 16 (27 * 2 ^ 34) 40 U.unrank :=
  ⟨tri3Unranker, tri3Unranker_fast⟩

end Tri3

section Coupled14

def coupledTriGate : AffineBit 40 := obsBit 0
def coupledTriCond : AffineBit 40 := mkBit 0x0010000002#40
def coupledTriBase : AffineBit 40 := mkBit 0x1000000027#40 0x00000000000200000000000000000002#128
def coupledTriParity : AffineBit 40 := mkBit 0x0010000004#40 0x00000000000300000000000000000000#128

def coupledCertA : TripleCert :=
  { rel1 := .carry3 268 12 76 267, rel2 := .carry3 413 332 29 412
    a1 := mkBit 0x0000040000#40
    a2 := mkBit 0x00001c0100#40 0x00000000400000000000000000000000#128
    a3 := mkBit 0x0000840000#40 0x00000000200000000000000000000000#128
    mask1 := 0b000011#6, mask2 := 0b001100#6, mask3 := 0b110100#6 }

def coupledCertB : TripleCert :=
  { rel1 := .carry3 285 29 93 284, rel2 := .carry3 430 349 46 429
    a1 := mkBit 0x000000a001#40
    a2 := mkBit 0x008820a081#40 0x00008000000000000000000000000000#128
    a3 := mkBit 0x000400a001#40 0x00004000000000000000000000000000#128
    mask1 := 0b000011#6, mask2 := 0b001100#6, mask3 := 0b110100#6 }

def coupledTriRelA : CarryRel 768 := .carry3 400 383 16 399
def coupledTriRelB : CarryRel 768 := .carry2 640 623 128

def SatisfiesCoupled14 (out : TwoOutputs) (w : GuessBits) : Prop :=
  satisfiesPolytope tetraConstraints out w = true ∧
  inTriangle (coupledTriBase.eval out w ^^ (coupledTriGate.eval out w && coupledTriCond.eval out w))
    (!(coupledTriParity.eval out w)) = true ∧
  coupledCertA.holds out w ∧ coupledCertB.holds out w

def checkCoupled14 (gs : List (Fin 768)) : Bool :=
  hasCarry xoroshiroSystem.carries coupledTriRelA &&
  hasCarry xoroshiroSystem.carries coupledTriRelB &&
  (affineToRowVec gs coupledTriGate == tetPairCombine 0b011000#6 coupledTriRelA coupledTriRelB) &&
  (affineToRowVec gs coupledTriCond == tetPairCombine 0b110000#6 coupledTriRelA coupledTriRelB) &&
  (affineToRowVec gs coupledTriBase == tetPairCombine 0b010010#6 coupledTriRelA coupledTriRelB) &&
  (affineToRowVec gs coupledTriParity == tetPairCombine 0b000111#6 coupledTriRelA coupledTriRelB) &&
  coupledCertA.check gs && coupledCertB.check gs

lemma coupledTri_law : ∀ u0 u1 u2 v0 v1 v2 : Bool,
    inTetrahedron u0 u1 u2 = true → inTetrahedron v0 v1 v2 = true →
    let u : TetPoint := ⟨u0, u1, u2⟩
    let v : TetPoint := ⟨v0, v1, v2⟩
    ((tetPairDot 0b010010#6 u v ^^ (tetPairDot 0b011000#6 u v && tetPairDot 0b110000#6 u v)) &&
     !(tetPairDot 0b000111#6 u v)) = false := by
  decide

set_option maxRecDepth 100000 in
lemma coupled14_sound : ∀ s : SeedPair, SatisfiesCoupled14 (From2NextLongs s) (tetraWitness s) := by
  have hchk : checkCoupled14 tetraCirc.guesses = true :=
    tetraCirc_guesses.symm ▸ (by native_decide : checkCoupled14 tetraGuesses = true)
  simp only [checkCoupled14, Bool.and_eq_true, beq_iff_eq, and_assoc] at hchk
  rcases hchk with ⟨hrelA, hrelB, heGate, heCond, heBase, heParity, hcA, hcB⟩
  intro s
  refine ⟨tetraRelaxationSoundness s, ?_, coupledCertA.sound hcA s, coupledCertB.sound hcB s⟩
  simp only [inTriangle, Bool.not_eq_true', tetraWitness_eval s coupledTriGate,
    tetraWitness_eval s coupledTriCond, tetraWitness_eval s coupledTriBase,
    tetraWitness_eval s coupledTriParity, heGate, heCond, heBase, heParity, gf2Dot_tetPairCombine]
  exact coupledTri_law _ _ _ _ _ _
    (carryDots_inTet s coupledTriRelA (hasCarry_eq_true.mp hrelA))
    (carryDots_inTet s coupledTriRelB (hasCarry_eq_true.mp hrelB))

def coupledShears : List ShearStep :=
  [ shearPivot 31 coupledCertB.a2
  , shearPivot 26 coupledCertB.a3
  , shearPivot 13 coupledCertB.a1
  , { shearPivot 36 coupledTriBase with
      condObs := some 0, condMask := coupledTriCond.guessMask, hcond := by decide }
  , shearPivot 28 (AffineBit.not coupledTriParity)
  , shearPivot 8 coupledCertA.a2
  , shearPivot 29 tri1b
  , shearPivot 25 tri1a
  , shearPivot 24 tri0a
  , shearPivot 23 coupledCertA.a3
  , shearPivot 39 tri2a
  , shearPivot 12 tri2b ]

def coupledShearsAt (b : Bool) : List ShearStep := coupledShears.map (·.specialize b)

lemma applyShears_coupledShears_eq (out : TwoOutputs) :
    applyShears coupledShears out =
      applyShears (coupledShearsAt (coupledTriGate.eval out 0)) out := by
  refine applyShears_specialize _ _ _ fun s hs => ?_
  simp only [coupledShears, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr rfl
    | exact .inl (by simp [ShearStep.condBit, coupledTriGate, eval_obsBit])

lemma applyShears_coupledShears_lin (a target : AffineBit 40)
    (h : ∀ b : Bool, pullbackShears (coupledShearsAt b) a = target := by
      rintro (_ | _) <;> exact AffineBit.eq_of_fields)
    (out : TwoOutputs) (w : GuessBits) :
    target.eval out w = a.eval out (applyShears coupledShears out w) := by
  rw [applyShears_coupledShears_eq,
    eval_applyShears (coupledShearsAt _) (condMask_eq_zero_of_map_specialize coupledShears _), h]

lemma applyShears_coupledShears_bit36 (out : TwoOutputs) (w : GuessBits) :
    (applyShears coupledShears out w).getLsbD 36 =
      (coupledTriBase.eval out w ^^ (coupledTriGate.eval out w && coupledTriCond.eval out w)) := by
  calc (applyShears coupledShears out w).getLsbD 36
      = (guessBit 36).eval out (applyShears coupledShears out w) := (eval_guessBit 36 out _).symm
    _ = _ := by
      rw [applyShears_coupledShears_eq,
        eval_applyShears (coupledShearsAt _) (condMask_eq_zero_of_map_specialize coupledShears _)]
      simp only [coupledTriGate, eval_obsBit, Fin.val_zero]
      cases (packOut2 out).getLsbD 0 <;>
        simp [AffineBit.eval_xor,
          show pullbackShears (coupledShearsAt false) (guessBit 36) = coupledTriBase from
            AffineBit.eq_of_fields,
          show pullbackShears (coupledShearsAt true) (guessBit 36) =
            coupledTriBase ^^^ coupledTriCond from AffineBit.eq_of_fields]

lemma pullbackShears_coupledShears_eval (a : AffineBit 40)
    (h : pullbackShears (coupledShearsAt true) a = pullbackShears (coupledShearsAt false) a)
    (out : TwoOutputs) (w : GuessBits) :
    (pullbackShears (coupledShearsAt false) a).eval out w =
      a.eval out (applyShears coupledShears out w) :=
  applyShears_coupledShears_lin a (pullbackShears (coupledShearsAt false) a)
    (fun | false => rfl | true => h) out w

abbrev coupled14Plan : SplitPlan where
  decodedWidth := 14
  rawWidth := 26
  width_sum := rfl
  tailRadices := [3, 3, 3, 3, 7, 7]
  steps := coupledShears
  perm := permOfList (completePerm 40 [24, 19, 25, 29, 39, 12, 36, 28, 18, 8, 23, 13, 31, 26])
  decode := SplitPlan.wiredDecode [3, 3, 3, 3, 7, 7] (by decide)

def coupled14Valid (u : BitVec 14) : Bool :=
  inTriangle (u.getLsbD 0) (u.getLsbD 1) && inTriangle (u.getLsbD 2) (u.getLsbD 3) &&
  inTriangle (u.getLsbD 4) (u.getLsbD 5) && inTriangle (u.getLsbD 6) (u.getLsbD 7) &&
  !(u.getLsbD 8 && u.getLsbD 9 && u.getLsbD 10) && !(u.getLsbD 11 && u.getLsbD 12 && u.getLsbD 13)

lemma coupled14Valid_digitsFit (u : BitVec 14) (hu : coupled14Valid u = true) :
    DigitsFit [3, 3, 3, 3, 7, 7] fun l => u.getLsbD l := by
  simp only [coupled14Valid, Bool.and_eq_true] at hu
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hu
  exact ⟨digitFit_three _ h0, digitFit_three _ h1, digitFit_three _ h2, digitFit_three _ h3,
    digitFit_seven _ h4, digitFit_seven _ h5, trivial⟩

set_option maxRecDepth 100000 in
lemma satisfiesCoupled14_iff (out : TwoOutputs) (w : GuessBits) :
    SatisfiesCoupled14 out w ↔ coupled14Valid (coupled14Plan.equiv out w).1 = true := by
  rw [SatisfiesCoupled14, satisfiesPolytope_tetraConstraints_iff]
  simp (disch := decide) only [coupled14Valid, TripleCert.holds, inTriangle,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc,
    SplitPlan.getLsbD_equiv_fst (P := coupled14Plan) out w]
  rw [applyShears_coupledShears_lin (guessBit 24) tri0a,
    applyShears_coupledShears_lin (guessBit 19) tri0b,
    applyShears_coupledShears_lin (guessBit 25) tri1a,
    applyShears_coupledShears_lin (guessBit 29) tri1b,
    applyShears_coupledShears_lin (guessBit 39) tri2a,
    applyShears_coupledShears_lin (guessBit 12) tri2b]
  rw [← applyShears_coupledShears_bit36, ← AffineBit.eval_not coupledTriParity,
    applyShears_coupledShears_lin (guessBit 28) (AffineBit.not coupledTriParity)]
  rw [applyShears_coupledShears_lin (guessBit 18) coupledCertA.a1,
    applyShears_coupledShears_lin (guessBit 8) coupledCertA.a2,
    applyShears_coupledShears_lin (guessBit 23) coupledCertA.a3,
    applyShears_coupledShears_lin (guessBit 13) coupledCertB.a1,
    applyShears_coupledShears_lin (guessBit 31) coupledCertB.a2,
    applyShears_coupledShears_lin (guessBit 26) coupledCertB.a3]
  simp only [eval_guessBit, coupledCertA, coupledCertB, Bool.xor_false]
  rfl

set_option maxRecDepth 100000 in
lemma coupled14Plan_cost : coupled14Plan.cost = 38 := by decide

public theorem exists_unranker_coupled14 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (3969 * 2 ^ 26),
      ConcreteUFastXoro 38 (3969 * 2 ^ 26) 40 U.unrank :=
  ⟨coupled14Plan.toVerified SatisfiesCoupled14 coupled14_sound fun out w hw =>
      coupled14Plan.exists_decodeFn_wired (by decide) rfl out _
        (coupled14Valid_digitsFit _ ((satisfiesCoupled14_iff out w).mp hw)),
    coupled14Plan_cost ▸ coupled14Plan.concreteUFast⟩

end Coupled14

section Coupled18

def coupled18Certs : List TripleCert :=
  let rel3b : CarryRel 768 := .carry3 413 332 29 412
  let rel5a : CarryRel 768 := .carry3 285 29 93 284
  let rel142 : CarryRel 768 := .carry3 526 142 206 525
  let rel206 : CarryRel 768 := .carry3 654 637 142 653
  let pb := pullbackShears (coupledShearsAt false)
  let pb13 := pb (guessBit 13)
  let pb15_33 := pb (guessBit 15 ^^^ guessBit 33)
  let tail110 := guessBit 13 ^^^ guessBit 26 ^^^ obsBit 93 ^^^ obsBit 110
  let head29 := guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26
  [ { rel1 := rel5a, rel2 := rel3b
      a1 := pb13
      a2 := pb (guessBit 8 ^^^ guessBit 23 ^^^ tail110)
      a3 := pb tail110
      mask1 := 0b000011#6, mask2 := 0b010001#6, mask3 := 0b101001#6, neg1 := true }
  , { rel1 := rel5a, rel2 := rel142
      a1 := pb15_33
      a2 := pb13
      a3 := pb (head29 ^^^ guessBit 33 ^^^ obsBit 110)
      mask1 := 0b010000#6, mask2 := 0b000011#6, mask3 := 0b001001#6, neg2 := true }
  , { rel1 := rel5a, rel2 := rel206
      a1 := pb13
      a2 := pb (head29 ^^^ guessBit 37 ^^^ obsBit 110)
      a3 := pb (head29 ^^^ obsBit 14 ^^^ obsBit 110)
      mask1 := 0b000011#6, mask2 := 0b010001#6, mask3 := 0b101001#6, neg1 := true }
  , { rel1 := rel3b, rel2 := rel142
      a1 := pb15_33
      a2 := pb (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 33 ^^^ obsBit 93)
      a3 := pb (guessBit 29 ^^^ guessBit 33 ^^^ obsBit 93)
      mask1 := 0b010000#6, mask2 := 0b001010#6, mask3 := 0b001101#6 }
  , { rel1 := rel3b, rel2 := rel206
      a1 := pb (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 37 ^^^ obsBit 93)
      a2 := pb (guessBit 37 ^^^ obsBit 14)
      a3 := pb (guessBit 29 ^^^ guessBit 37 ^^^ obsBit 93)
      mask1 := 0b010010#6, mask2 := 0b111000#6, mask3 := 0b010101#6, neg2 := true }
  , { rel1 := rel142, rel2 := rel206
      a1 := pb15_33
      a2 := pb (guessBit 33 ^^^ guessBit 37)
      a3 := pb (guessBit 33 ^^^ obsBit 14)
      mask1 := 0b000010#6, mask2 := 0b010001#6, mask3 := 0b101001#6 }
  , { rel1 := rel142, rel2 := .carry3 671 590 159 670
      a1 := pb15_33
      a2 := pb (guessBit 38 ^^^ obsBit 31)
      a3 := pb (guessBit 15 ^^^ guessBit 38)
      mask1 := 0b000010#6, mask2 := 0b111000#6, mask3 := 0b001101#6, neg2 := true } ]

def SatisfiesCoupled18 (out : TwoOutputs) (w : GuessBits) : Prop :=
  SatisfiesCoupled14 out w ∧ ∀ c ∈ coupled18Certs, c.holds out w

lemma coupled18_sound :
    ∀ s : SeedPair, SatisfiesCoupled18 (From2NextLongs s) (tetraWitness s) :=
  have hvalid : coupled18Certs.all (·.check tetraCirc.guesses) = true :=
    tetraCirc_guesses.symm ▸ (by native_decide : coupled18Certs.all (·.check tetraGuesses) = true)
  fun s => ⟨coupled14_sound s, fun c hc => c.sound (List.all_eq_true.mp hvalid c hc) s⟩

def obs4Idx : List (Fin 128) := [93, 110, 14, 31]

def obs4Wire (i : Fin 4) : Fin 128 := obs4Idx.getD i.val 0

def obs4 (out : TwoOutputs) : BitVec 4 :=
  BitVec.ofBoolListLE (obs4Idx.map fun i => (packOut2 out).getLsbD i.val)

def lut12Valid (obs : BitVec 4) (u : BitVec 12) : Bool :=
  let v25 := u.getLsbD 0
  let v29 := u.getLsbD 1
  let v18 := u.getLsbD 2
  let v8 := u.getLsbD 3
  let v23 := u.getLsbD 4
  let v13 := u.getLsbD 5
  let v31 := u.getLsbD 6
  let v26 := u.getLsbD 7
  let v15 := u.getLsbD 8
  let v33 := u.getLsbD 9
  let v37 := u.getLsbD 10
  let v38 := u.getLsbD 11
  let o93 := obs.getLsbD 0
  let o110 := obs.getLsbD 1
  let o14 := obs.getLsbD 2
  let o31 := obs.getLsbD 3
  inTriangle v25 v29 &&
    !(v18 && v8 && v23) &&
    !(v13 && v31 && v26) &&
    !(!v13 && (v8 ^^ v23 ^^ v13 ^^ v26 ^^ o93 ^^ o110) && (v13 ^^ v26 ^^ o93 ^^ o110)) &&
    !((v15 ^^ v33) && !v13 && (v29 ^^ v13 ^^ v26 ^^ v33 ^^ o110)) &&
    !(!v13 && (v29 ^^ v13 ^^ v26 ^^ v37 ^^ o110) && (v29 ^^ v13 ^^ v26 ^^ o14 ^^ o110)) &&
    !((v15 ^^ v33) && (v29 ^^ v8 ^^ v23 ^^ v33 ^^ o93) && (v29 ^^ v33 ^^ o93)) &&
    !((v29 ^^ v8 ^^ v23 ^^ v37 ^^ o93) && !(v37 ^^ o14) && (v29 ^^ v37 ^^ o93)) &&
    !((v15 ^^ v33) && (v33 ^^ v37) && (v33 ^^ o14)) &&
    !((v15 ^^ v33) && !(v38 ^^ o31) && (v15 ^^ v38))

def lut12Lists : List (List (BitVec 12)) :=
  (List.range 16).map fun o => filterList (lut12Valid (BitVec.ofNat 4 o))

lemma lut12Lists_getD (o : BitVec 4) (d : Nat) :
    (lut12Lists.getD o.toNat []).getD d 0 = filterUnrank (lut12Valid o) d := by
  simp [lut12Lists, filterUnrank, List.getD_eq_getElem?_getD, o.isLt]

def lut12Table (j : Fin 12) : BitVec (2 ^ 15) :=
  bvOfFn fun idx => ((lut12Lists.getD (idx.val % 16) []).getD (idx.val / 16) 0).getLsbD j

abbrev coupled18Qs : List Nat := [3, 3, 3, 1311]

lemma coupled18_digitWidth : digitWidth coupled18Qs = 17 := by decide

def sel18 (i : Fin 15) : Fin (128 + digitWidth coupled18Qs) :=
  if h : i.val < 4 then Fin.castAdd _ (obs4Wire ⟨i, h⟩)
  else Fin.natAdd 128 ⟨6 + (i.val - 4), by rw [coupled18_digitWidth]; omega⟩

def decode18 : LUTCircuit (128 + digitWidth coupled18Qs) (6 + 12) :=
  (Cslib.Circuits.Circuit.wiring _ fun j : Fin 6 =>
      Fin.natAdd 128 ⟨j, by rw [coupled18_digitWidth]; omega⟩).append
    (lutLayer 12 (fun _ => sel18) lut12Table)

abbrev coupled18Plan : SplitPlan where
  decodedWidth := 18
  rawWidth := 22
  width_sum := rfl
  tailRadices := coupled18Qs
  steps := coupledShears
  perm := permOfList (completePerm 40
    [24, 19, 39, 12, 36, 28,
     25, 29, 18, 8, 23, 13, 31, 26, 15, 33, 37, 38])
  decode := decode18

set_option maxRecDepth 100000 in
lemma satisfiesCoupled18_iff (out : TwoOutputs) (w : GuessBits) :
    SatisfiesCoupled18 out w ↔
      tri3Valid ((coupled18Plan.equiv out w).1.extractLsb' 0 6) = true ∧
      lut12Valid (obs4 out) ((coupled18Plan.equiv out w).1.extractLsb' 6 12) = true := by
  rw [SatisfiesCoupled18, satisfiesCoupled14_iff]
  simp (disch := decide) only [coupled14Valid, coupled18Certs, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, TripleCert.holds, tri3Valid, lut12Valid, inTriangle,
    Bool.and_eq_true, Bool.not_eq_true', Bool.xor_false, Bool.xor_true, and_assoc, obs4, obs4Idx,
    BitVec.getLsbD_ofBoolListLE, BitVec.getLsbD_extractLsb',
    SplitPlan.getLsbD_equiv_fst (P := coupled14Plan) out w,
    SplitPlan.getLsbD_equiv_fst (P := coupled18Plan) out w]
  simp (disch := exact AffineBit.eq_of_fields) only [pullbackShears_coupledShears_eval]
  simp only [AffineBit.eval_xor, eval_guessBit, eval_obsBit, Bool.xor_assoc]
  exact ⟨fun ⟨h01, h23, h45, h67, rest⟩ => ⟨h01, h45, h67, h23, rest⟩,
         fun ⟨h01, h45, h67, h23, rest⟩ => ⟨h01, h23, h45, h67, rest⟩⟩

lemma bitsToNat_sel18 (out : TwoOutputs) (q : Fin coupled18Qs.prod) (d : Nat) (hd : d < 2 ^ 11)
    (hq : ∀ l : Fin (digitWidth coupled18Qs), 6 ≤ l.val →
      digitBits coupled18Qs q l = d.testBit (l.val - 6)) :
    bitsToNat (inputWires coupled18Qs out q ∘ sel18) = (obs4 out).toNat + 16 * d := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [testBit_bitsToNat, show (obs4 out).toNat + 16 * d = 2 ^ 4 * d + (obs4 out).toNat by omega,
    Nat.testBit_two_pow_mul_add _ (obs4 out).isLt]
  by_cases hk4 : k < 4
  · simp only [show k < 15 by omega, ↓reduceDIte, hk4, ↓reduceIte, Function.comp_apply, sel18]
    rw [inputWires_castAdd, BitVec.testBit_toNat]
    change (packOut2 out).getLsbD (obs4Wire ⟨k, hk4⟩).val = (obs4 out).getLsbD k
    simp only [obs4, obs4Wire, obs4Idx, BitVec.getLsbD_ofBoolListLE]
    interval_cases k <;> rfl
  · by_cases hk : k < 15
    · simp only [hk, ↓reduceDIte, hk4, ↓reduceIte, Function.comp_apply, sel18, inputWires_natAdd]
      rw [hq _ (by simp), Nat.add_sub_cancel_left]
    · simp only [hk, ↓reduceDIte, hk4, ↓reduceIte]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm

lemma lut12Valid_length_le (o : BitVec 4) : (filterList (lut12Valid o)).length ≤ 1311 := by
  revert o; native_decide

/-- The table entry at index `o + 16 d` is bit `j` of the `d`-th admissible 12-bit block for
observation `o`. -/
lemma lut12Table_getLsbD (o : BitVec 4) (d : Nat) (hd : d < 2 ^ 11) (j : Fin 12) :
    (lut12Table j).getLsbD (o.toNat + 16 * d) = (filterUnrank (lut12Valid o) d).getLsbD j := by
  have := o.isLt
  simp only [lut12Table, getLsbD_bvOfFn, show o.toNat + 16 * d < 2 ^ 15 by omega, ↓reduceDIte]
  rw [show (o.toNat + 16 * d) % 16 = o.toNat by omega,
    show (o.toNat + 16 * d) / 16 = d by omega, lut12Lists_getD]

lemma decode18_surj (out : TwoOutputs) (u : BitVec 18)
    (h6 : tri3Valid (u.extractLsb' 0 6) = true)
    (h12 : lut12Valid (obs4 out) (u.extractLsb' 6 12) = true) :
    ∃ q, coupled18Plan.decodeFn out q = u := by
  obtain ⟨d, hd, hdu⟩ := filterUnrank_surj _ (lut12Valid_length_le (obs4 out)) _ h12
  -- Digits: the three triangle digits are the low 6 bits of `u`; the last digit is the rank `d`.
  let t : Fin (digitWidth coupled18Qs) → Bool := fun l =>
    if l.val < 6 then (u.extractLsb' 0 6).getLsbD l else d.testBit (l.val - 6)
  simp only [tri3Valid, Bool.and_eq_true] at h6
  have ht : DigitsFit coupled18Qs t :=
    ⟨digitFit_three _ h6.1.1, digitFit_three _ h6.1.2, digitFit_three _ h6.2,
      (toNat_bvOfFn_eq _
        (fun i => by
          simp [t, Fin.natAdd, Fin.castAdd, show Nat.clog 2 3 = 2 by decide, ← Nat.add_assoc])
        (by rw [show Nat.clog 2 1311 = 11 by decide]; omega)).trans_lt hd, trivial⟩
  obtain ⟨q, hq⟩ := exists_digitBits_eq coupled18Qs t ht
  have hidx := bitsToNat_sel18 out q d (by omega) fun l hl => by
    rw [hq]; simp [t, show ¬l.val < 6 by omega]
  refine ⟨q, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  have hi18 : i < 18 := hi
  refine (SplitPlan.getLsbD_decodeFn _ _ _ _ hi).trans ?_
  simp only [coupled18Plan, decode18, Cslib.Circuits.Circuit.eval_append,
    Cslib.Circuits.Circuit.eval_wiring]
  by_cases hi6 : i < 6
  · refine (append_val_lt _ _ i (by omega) hi6).trans ?_
    simp only [Function.comp_apply, inputWires_natAdd, hq, t, hi6, ↓reduceIte,
      BitVec.getLsbD_extractLsb']
    simp
  · refine (append_val_ge _ _ i (by omega) (by omega)).trans ?_
    rw [eval_lutLayer, hidx, lut12Table_getLsbD _ _ (by omega), hdu, BitVec.getLsbD_extractLsb']
    simp [show i - 6 < 12 by omega, show 6 + (i - 6) = i by omega]

lemma coupled18Plan_cost : coupled18Plan.cost = 142855 := by native_decide

public theorem exists_unranker_coupled18 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (27 * 1311 * 2 ^ 22),
      ConcreteUFastXoro 142855 (27 * 1311 * 2 ^ 22) 40 U.unrank :=
  ⟨coupled18Plan.toVerified SatisfiesCoupled18 coupled18_sound fun out w hw =>
      have ⟨hu6, hu12⟩ := (satisfiesCoupled18_iff out w).mp hw
      decode18_surj out _ hu6 hu12,
    coupled18Plan_cost ▸ coupled18Plan.concreteUFast⟩

end Coupled18
