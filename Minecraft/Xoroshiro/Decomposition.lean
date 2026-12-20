module

public import Minecraft.Xoroshiro.Unranker

import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
meta import Minecraft.Xoroshiro.Unranker  -- shake: keep
/-! ## Generic Filter Unranker -/

def filterList {n : Nat} (p : BitVec n → Bool) : List (BitVec n) :=
  ((List.range (2 ^ n)).map (BitVec.ofNat n)).filter p

def filterUnrank {n : Nat} (p : BitVec n → Bool) (i : Nat) : BitVec n :=
  (filterList p).getD i 0

lemma filterUnrank_surj {n M : Nat} (p : BitVec n → Bool) (hlen : (filterList p).length ≤ M)
    (u : BitVec n) (hu : p u = true) :
    ∃ i < M, filterUnrank p i = u := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (show u ∈ filterList p by
    simp only [filterList, List.mem_filter, List.mem_map, List.mem_range]
    exact ⟨⟨u.toNat, BitVec.isLt u, by simp⟩, hu⟩)
  exact ⟨k, Nat.lt_of_lt_of_le hk hlen, by simp [filterUnrank, List.getD_eq_getElem?_getD, hk, hget]⟩

/-! ## 3-Triangle Decomposition (`27 * 2^34`) -/

lemma satisfiesPolytope_tetraConstraints_iff (out : TwoOutputs) (w : BitVec 40) :
    satisfiesPolytope tetraConstraints out w = true ↔
      inTriangle ((mkBit 0x0001800000#40).eval out w) ((mkBit 0x0000080000#40).eval out w) = true ∧
      inTriangle ((mkBit 0x0003000000#40).eval out w) ((mkBit 0x0021000000#40).eval out w) = true ∧
      inTriangle ((mkBit 0x8000001000#40).eval out w)
        ((mkBit 0x0000001000#40 0x00000000000000000002000000000000#128).eval out w) = true := by
  simp only [satisfiesPolytope, tetraConstraints, tetraCertList, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    TetrahedronConstraint.holds, mkBit]

def shears6 : List ShearStep :=
  [ { p := 23, mask := 0x0001000000#40 }
  , { p := 25, mask := 0x0001000000#40 }
  , { p := 29, mask := 0x0001000000#40 }
  , { p := 39, mask := 0x0000001000#40 }
  , { p := 12, mask := 0x0#40, obsMask := 0x00000000000000000002000000000000#128 } ]

def perm6 : Fin 40 ≃ Fin 40 := permOfList (completePerm 40 [23, 19, 25, 29, 39, 12])

def valid6 (u : BitVec 6) : Bool :=
  !(u.getLsbD 0 && u.getLsbD 1) && !(u.getLsbD 2 && u.getLsbD 3) && !(u.getLsbD 4 && u.getLsbD 5)

/-- Each pair of bits `valid6` constrains is one base-3 digit, so the decoder is pure wiring. -/
lemma valid6_digitsFit (u : BitVec 6) (hu : valid6 u = true) :
    DigitsFit [3, 3, 3] fun l => u.getLsbD l := by
  simp only [valid6, Bool.and_eq_true] at hu
  exact ⟨digitFit_three _ hu.1.1, digitFit_three _ hu.1.2, digitFit_three _ hu.2, trivial⟩

/-- The tri3 unranker: three base-3 digits wired onto the six constrained bits, 34 raw bits, and
the five shears of `shears6`. -/
def tri3Plan : SplitPlan where
  a := 6
  b := 34
  hab := rfl
  qs := [3, 3, 3]
  steps := shears6
  perm := perm6
  decode := SplitPlan.wiredDecode [3, 3, 3] (by decide)

def totalEquiv (out : TwoOutputs) : BitVec 40 ≃ BitVec 6 × BitVec 34 := tri3Plan.equiv out

lemma totalEquiv_coord (out : TwoOutputs) (w : BitVec 40) (j : Nat) (hj : j < 6) :
    (totalEquiv out w).1.getLsbD j = (applyShears shears6 out w).getLsbD (perm6 ⟨j, by omega⟩).1 :=
  tri3Plan.getLsbD_equiv_fst out w j hj

lemma satisfiesPolytope_iff_valid6 (out : TwoOutputs) (w : BitVec 40) :
    satisfiesPolytope tetraConstraints out w = true ↔ valid6 (totalEquiv out w).1 = true := by
  rw [satisfiesPolytope_tetraConstraints_iff]
  simp (disch := decide) only [valid6, inTriangle, Bool.and_eq_true, Bool.not_eq_true', and_assoc,
    totalEquiv_coord]
  rw [eval_applyShears_eq shears6 (guessBit 23) (mkBit 0x0001800000#40),
    eval_applyShears_eq shears6 (guessBit 19) (mkBit 0x0000080000#40),
    eval_applyShears_eq shears6 (guessBit 25) (mkBit 0x0003000000#40),
    eval_applyShears_eq shears6 (guessBit 29) (mkBit 0x0021000000#40),
    eval_applyShears_eq shears6 (guessBit 39) (mkBit 0x8000001000#40),
    eval_applyShears_eq shears6 (guessBit 12)
      (mkBit 0x0000001000#40 0x00000000000000000002000000000000#128)]
  simp only [eval_guessBit]
  rfl

lemma tetraVolume_eq (out : TwoOutputs) :
    (Finset.univ.filter fun w : BitVec 40 => satisfiesPolytope tetraConstraints out w = true).card =
      27 * 2 ^ 34 := by
  calc
    _ = ((Finset.univ.filter fun u : BitVec 6 => valid6 u = true) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ 34)))).card :=
      Finset.card_equiv
        ((totalEquiv out).trans
          ((Equiv.refl _).prodCongr
            ⟨BitVec.toFin, BitVec.ofFin, fun _ => by simp, fun _ => by simp⟩))
        (by simp [satisfiesPolytope_iff_valid6])
    _ = (Finset.univ.filter fun u : BitVec 6 => valid6 u = true).card * 2 ^ 34 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = 27 * 2 ^ 34 := by
      rw [show (Finset.univ.filter fun u : BitVec 6 => valid6 u = true).card = 27 by decide]

lemma tetraWorstCaseVolume :
    ∀ out : TwoOutputs,
      (Finset.univ.filter fun w : BitVec 40 =>
        satisfiesPolytope tetraConstraints out w = true).card ≤ 27 * 2 ^ 34 :=
  fun out => (tetraVolume_eq out).le

public theorem exists_worstCaseVolume :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∀ out : TwoOutputs,
        (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N :=
  ⟨40, tetraConstraints, 27 * 2 ^ 34, by decide, by decide, tetraWorstCaseVolume⟩

def tri3Unranker : VerifiedUnrankerXoro tetraWitness (27 * 2 ^ 34) :=
  tri3Plan.toVerified (fun out w => satisfiesPolytope tetraConstraints out w = true)
    tetraRelaxationSoundness fun out w hw =>
      tri3Plan.exists_decodeFn_wired (by decide) rfl out _
        (valid6_digitsFit _ ((satisfiesPolytope_iff_valid6 out w).mp hw))

set_option maxRecDepth 100000 in
/-- The tri3 unranker costs 5 gates: one XOR per shear, and nothing for the wired digits. -/
lemma tri3Plan_cost : tri3Plan.cost = 5 := by decide

lemma tri3Unranker_fast : ConcreteUFastXoro 16 (27 * 2 ^ 34) 40 tri3Unranker.unrank :=
  ConcreteUFast.mono (by rw [tri3Plan_cost]; decide) tri3Plan.fast

public theorem exists_fastTetraUnranker :
    ∃ (UFast : UnrankerXoro) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧
      ∃ (k : Nat) (circ : Circuit) (h : circ.check xoroshiroSystem = true)
        (hk : circ.guesses.length = k)
        (cs : List (TetrahedronConstraint k))
        (U : VerifiedUnrankerXoro (hk ▸ mkXoroshiroSolution circ h).witness N),
        (∀ s : SeedPair,
          satisfiesPolytope cs (From2NextLongs s)
            ((hk ▸ mkXoroshiroSolution circ h).witness s) = true) ∧
        (∀ out : TwoOutputs,
          (Finset.univ.filter fun w : BitVec k => satisfiesPolytope cs out w = true).card ≤ N) ∧
        (∀ out w, U.valid out w ↔ satisfiesPolytope cs out w = true) ∧
        UFast N k U.unrank :=
  ⟨ConcreteUFastXoro 16, 27 * 2 ^ 34, by decide, by decide,
    40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, tri3Unranker,
    tetraRelaxationSoundness, tetraWorstCaseVolume, fun _ _ => Iff.rfl,
    tri3Unranker_fast⟩

public theorem exists_unranker_tri3 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (27 * 2 ^ 34),
      ConcreteUFastXoro 16 (27 * 2 ^ 34) 40 U.unrank :=
  ⟨tri3Unranker, tri3Unranker_fast⟩

/-! ## 14-Bit Coupled Decomposition (`3969 * 2^26`) -/

def c9e0 : AffineBit 40 := mkBit 0x0000000000#40 0x00000000000000000000000000000001#128
def c9e1 : AffineBit 40 := mkBit 0x0010000002#40
def c9e2 : AffineBit 40 := mkBit 0x1000000027#40 0x00000000000200000000000000000002#128
def c9e3 : AffineBit 40 := mkBit 0x0010000004#40 0x00000000000300000000000000000000#128

def cert3 : TripleCert :=
  { rel1 := .carry3 268 12 76 267, rel2 := .carry3 413 332 29 412
    a1 := mkBit 0x0000040000#40
    a2 := mkBit 0x00001c0100#40 0x00000000400000000000000000000000#128
    a3 := mkBit 0x0000840000#40 0x00000000200000000000000000000000#128
    m1 := 0b000011#6, m2 := 0b001100#6, m3 := 0b110100#6 }

def cert5 : TripleCert :=
  { rel1 := .carry3 285 29 93 284, rel2 := .carry3 430 349 46 429
    a1 := mkBit 0x000000a001#40
    a2 := mkBit 0x008820a081#40 0x00008000000000000000000000000000#128
    a3 := mkBit 0x000400a001#40 0x00004000000000000000000000000000#128
    m1 := 0b000011#6, m2 := 0b001100#6, m3 := 0b110100#6 }

def SatisfiesDecomp38 (out : TwoOutputs) (w : BitVec 40) : Prop :=
  satisfiesPolytope tetraConstraints out w = true ∧
  inTriangle (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) (!(c9e3.eval out w)) = true ∧
  cert3.holds out w ∧ cert5.holds out w

lemma decomp38_sound : ∀ s : SeedPair, SatisfiesDecomp38 (From2NextLongs s) (tetraWitness s) := by
  let rel9a : CarryRel := .carry3 400 383 16 399
  let rel9b : CarryRel := .carry2 640 623 128
  let checkCoupledDecomp38 (gs : List Nat) : Bool :=
    hasCarry xoroshiroSystem.carries rel9a &&
    hasCarry xoroshiroSystem.carries rel9b &&
    (affineToRowVec gs c9e0 == combine6 0b011000#6 rel9a rel9b) &&
    (affineToRowVec gs c9e1 == combine6 0b110000#6 rel9a rel9b) &&
    (affineToRowVec gs c9e2 == combine6 0b010010#6 rel9a rel9b) &&
    (affineToRowVec gs c9e3 == combine6 0b000111#6 rel9a rel9b) &&
    cert3.check gs && cert5.check gs
  have hlaw : ∀ u0 u1 u2 v0 v1 v2 : Bool,
      inTetrahedron u0 u1 u2 = true → inTetrahedron v0 v1 v2 = true →
      let u : TetPoint := ⟨u0, u1, u2⟩
      let v : TetPoint := ⟨v0, v1, v2⟩
      ((dot6 0b010010#6 u v ^^ (dot6 0b011000#6 u v && dot6 0b110000#6 u v)) &&
       !(dot6 0b000111#6 u v)) = false := by decide
  have hchk := tetraCirc_of_guesses checkCoupledDecomp38 (by native_decide)
  simp only [checkCoupledDecomp38, Bool.and_eq_true, beq_iff_eq, and_assoc] at hchk
  rcases hchk with ⟨h9a, h9b, he90, he91, he92, he93, hc3, hc5⟩
  intro s
  refine ⟨tetraRelaxationSoundness s, ?_, cert3.sound hc3 s, cert5.sound hc5 s⟩
  simp only [inTriangle, Bool.not_eq_true', tetraWitness_eval s c9e0, tetraWitness_eval s c9e1,
    tetraWitness_eval s c9e2, tetraWitness_eval s c9e3, he90, he91, he92, he93, gf2Dot_combine6]
  exact hlaw _ _ _ _ _ _
    (carryDots_inTet s rel9a (hasCarry_eq_true.mp h9a))
    (carryDots_inTet s rel9b (hasCarry_eq_true.mp h9b))

/-- The coupled shears. The `p := 36` step is gated by observation bit 0 (the value of `c9e0`):
when that bit is set, the step also adds guess bits 1 and 28. -/
def shears38 : List ShearStep :=
  -- phi5
  [ { p := 31, mask := 0x000820a081#40, obsMask := cert5.a2.obsMask }
  , { p := 26, mask := 0x000000a001#40, obsMask := cert5.a3.obsMask }
  , { p := 13, mask := 0x0000008001#40 }
  -- phi9
  , { p := 36, mask := 0x0000000027#40, obsMask := c9e2.obsMask
      condObs := some 0, condMask := 0x0010000002#40 }
  , { p := 28, mask := 0x0000000004#40, obsMask := c9e3.obsMask, const := true }
  -- phi3
  , { p := 8,  mask := 0x00001c0000#40, obsMask := cert3.a2.obsMask }
  , { p := 29, mask := 0x0001000000#40 }
  , { p := 25, mask := 0x0001000000#40 }
  , { p := 24, mask := 0x0000800000#40 }
  , { p := 23, mask := 0x0000040000#40, obsMask := cert3.a3.obsMask }
  -- phi241
  , { p := 39, mask := 0x0000001000#40 }
  , { p := 12, mask := 0x0#40, obsMask := 0x00000000000000000002000000000000#128 } ]

/-- The coupled shears with the gate fixed to `b`: purely affine steps. -/
def shears38At (b : Bool) : List ShearStep := shears38.map (·.specialize b)

def phiEquiv38 (out : TwoOutputs) : BitVec 40 ≃ BitVec 40 :=
  applyShears shears38 out

lemma c9e0_eval (out : TwoOutputs) (w : BitVec 40) : c9e0.eval out w = (packOut2 out).getLsbD 0 := by
  rw [show c9e0 = obsBit 0 from AffineBit.eq_of_fields, eval_obsBit]
  rfl

/-- Fixing the gate to its actual value, `c9e0`, does not change the shears. -/
lemma phiEquiv38_eq (out : TwoOutputs) :
    phiEquiv38 out = applyShears (shears38At (c9e0.eval out 0)) out := by
  refine applyShears_specialize _ _ _ fun s hs => ?_
  simp only [shears38, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr rfl
    | exact .inl (by rw [c9e0_eval]; rfl)

lemma phiEquiv38_lin (a target : AffineBit 40)
    (h : ∀ b : Bool, pullbackShears (shears38At b) a = target := by
      rintro (_ | _) <;> exact AffineBit.eq_of_fields)
    (out : TwoOutputs) (w : BitVec 40) :
    target.eval out w = a.eval out (phiEquiv38 out w) := by
  rw [phiEquiv38_eq, eval_applyShears (shears38At _) (condMask_specialize shears38 _), h]

lemma phiEquiv38_bit36 (out : TwoOutputs) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 36 =
      (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) := by
  have h36 : (phiEquiv38 out w).getLsbD 36 = (guessBit 36).eval out (phiEquiv38 out w) :=
    (eval_guessBit 36 out _).symm
  rw [h36, phiEquiv38_eq, eval_applyShears (shears38At _) (condMask_specialize shears38 _),
    show c9e0.eval out w = c9e0.eval out 0 by rw [c9e0_eval, c9e0_eval]]
  cases c9e0.eval out 0
  · simp [show pullbackShears (shears38At false) (guessBit 36) = c9e2 from AffineBit.eq_of_fields]
  · simp [show pullbackShears (shears38At true) (guessBit 36) = c9e2 ^^^ c9e1 from
      AffineBit.eq_of_fields, AffineBit.eval_xor]

def perm14 : Fin 40 ≃ Fin 40 :=
  permOfList (completePerm 40 [24, 19, 25, 29, 39, 12, 36, 28, 18, 8, 23, 13, 31, 26])

/-- The coupled14 unranker: four base-3 and two base-7 digits wired onto the fourteen
constrained bits, 26 raw bits, and the gated shears. -/
def coupled14Plan : SplitPlan where
  a := 14
  b := 26
  hab := rfl
  qs := [3, 3, 3, 3, 7, 7]
  steps := shears38
  perm := perm14
  decode := SplitPlan.wiredDecode [3, 3, 3, 3, 7, 7] (by decide)

def totalEquiv38 (out : TwoOutputs) : BitVec 40 ≃ BitVec 14 × BitVec 26 := coupled14Plan.equiv out

def valid14 (u : BitVec 14) : Bool :=
  !(u.getLsbD 0 && u.getLsbD 1) && !(u.getLsbD 2 && u.getLsbD 3) &&
  !(u.getLsbD 4 && u.getLsbD 5) && !(u.getLsbD 6 && u.getLsbD 7) &&
  !(u.getLsbD 8 && u.getLsbD 9 && u.getLsbD 10) && !(u.getLsbD 11 && u.getLsbD 12 && u.getLsbD 13)

lemma totalEquiv38_coord (out : TwoOutputs) (w : BitVec 40) (j : Nat) (hj : j < 14) :
    (totalEquiv38 out w).1.getLsbD j = (phiEquiv38 out w).getLsbD (perm14 ⟨j, by omega⟩).1 :=
  coupled14Plan.getLsbD_equiv_fst out w j hj

lemma satisfiesDecomp38_iff_valid14 (out : TwoOutputs) (w : BitVec 40) :
    SatisfiesDecomp38 out w ↔ valid14 (totalEquiv38 out w).1 = true := by
  rw [SatisfiesDecomp38, satisfiesPolytope_tetraConstraints_iff]
  simp (disch := decide) only [valid14, TripleCert.holds, inTriangle,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc, totalEquiv38_coord]
  rw [phiEquiv38_lin (guessBit 24) (mkBit 0x0001800000#40),
    phiEquiv38_lin (guessBit 19) (mkBit 0x0000080000#40),
    phiEquiv38_lin (guessBit 25) (mkBit 0x0003000000#40),
    phiEquiv38_lin (guessBit 29) (mkBit 0x0021000000#40),
    phiEquiv38_lin (guessBit 39) (mkBit 0x8000001000#40),
    phiEquiv38_lin (guessBit 12) (mkBit 0x0000001000#40 0x00000000000000000002000000000000#128),
    ← phiEquiv38_bit36, ← eval_negBit c9e3, phiEquiv38_lin (guessBit 28) (negBit c9e3),
    phiEquiv38_lin (guessBit 18) cert3.a1, phiEquiv38_lin (guessBit 8) cert3.a2,
    phiEquiv38_lin (guessBit 23) cert3.a3, phiEquiv38_lin (guessBit 13) cert5.a1,
    phiEquiv38_lin (guessBit 31) cert5.a2, phiEquiv38_lin (guessBit 26) cert5.a3]
  simp only [eval_guessBit, cert3, cert5, Bool.xor_false]
  rfl

/-- Each block `valid14` constrains is one digit: four pairs in base 3, two triples in base 7. -/
lemma valid14_digitsFit (u : BitVec 14) (hu : valid14 u = true) :
    DigitsFit [3, 3, 3, 3, 7, 7] fun l => u.getLsbD l := by
  simp only [valid14, Bool.and_eq_true] at hu
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hu
  exact ⟨digitFit_three _ h0, digitFit_three _ h1, digitFit_three _ h2, digitFit_three _ h3,
    digitFit_seven _ h4, digitFit_seven _ h5, trivial⟩

set_option maxRecDepth 100000 in
/-- The coupled14 unranker's price: the gated shears, and nothing for the wired digits. -/
lemma coupled14Plan_cost : coupled14Plan.cost = 38 := by decide

public theorem exists_unranker_coupled14 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (3969 * 2 ^ 26),
      ConcreteUFastXoro 38 (3969 * 2 ^ 26) 40 U.unrank :=
  ⟨coupled14Plan.toVerified SatisfiesDecomp38 decomp38_sound fun out w hw =>
      coupled14Plan.exists_decodeFn_wired (by decide) rfl out _
        (valid14_digitsFit _ ((satisfiesDecomp38_iff_valid14 out w).mp hw)),
    coupled14Plan_cost ▸ coupled14Plan.fast⟩

/-! ## 18-Bit Coupled Decomposition (`27 * 1311 * 2^22`) -/

def pb38 (a : AffineBit 40) : AffineBit 40 := pullbackShears (shears38At false) a

lemma pb38_eval (a : AffineBit 40)
    (h : pullbackShears (shears38At true) a = pullbackShears (shears38At false) a)
    (out : TwoOutputs) (w : BitVec 40) :
    (pb38 a).eval out w = a.eval out (phiEquiv38 out w) :=
  phiEquiv38_lin a (pb38 a) (fun | false => rfl | true => h) out w

def certs148 : List TripleCert :=
  let rel3b : CarryRel := .carry3 413 332 29 412
  let rel5a : CarryRel := .carry3 285 29 93 284
  let rel142 : CarryRel := .carry3 526 142 206 525
  let rel206 : CarryRel := .carry3 654 637 142 653
  let c5 := pb38 (guessBit 13)
  let c6 := pb38 (guessBit 15 ^^^ guessBit 33)
  [ { rel1 := rel5a,  rel2 := rel3b,  a1 := c5, a2 := pb38 (guessBit 8 ^^^ guessBit 23 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ obsBit 93 ^^^ obsBit 110), a3 := pb38 (guessBit 13 ^^^ guessBit 26 ^^^ obsBit 93 ^^^ obsBit 110), n1 := true, m1 := 0b000011#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel5a,  rel2 := rel142, a1 := c6, a2 := c5, a3 := pb38 (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ guessBit 33 ^^^ obsBit 110), n2 := true, m1 := 0b010000#6, m2 := 0b000011#6, m3 := 0b001001#6 }
  , { rel1 := rel5a,  rel2 := rel206, a1 := c5, a2 := pb38 (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ guessBit 37 ^^^ obsBit 110), a3 := pb38 (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ obsBit 14 ^^^ obsBit 110), n1 := true, m1 := 0b000011#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel3b,  rel2 := rel142, a1 := c6, a2 := pb38 (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 33 ^^^ obsBit 93), a3 := pb38 (guessBit 29 ^^^ guessBit 33 ^^^ obsBit 93), m1 := 0b010000#6, m2 := 0b001010#6, m3 := 0b001101#6 }
  , { rel1 := rel3b,  rel2 := rel206, a1 := pb38 (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 37 ^^^ obsBit 93), a2 := pb38 (guessBit 37 ^^^ obsBit 14), a3 := pb38 (guessBit 29 ^^^ guessBit 37 ^^^ obsBit 93), n2 := true, m1 := 0b010010#6, m2 := 0b111000#6, m3 := 0b010101#6 }
  , { rel1 := rel142, rel2 := rel206, a1 := c6, a2 := pb38 (guessBit 33 ^^^ guessBit 37), a3 := pb38 (guessBit 33 ^^^ obsBit 14), m1 := 0b000010#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel142, rel2 := .carry3 671 590 159 670, a1 := c6, a2 := pb38 (guessBit 38 ^^^ obsBit 31), a3 := pb38 (guessBit 15 ^^^ guessBit 38), n2 := true, m1 := 0b000010#6, m2 := 0b111000#6, m3 := 0b001101#6 } ]

lemma decomp148_sound :
    ∀ s : SeedPair,
      SatisfiesDecomp38 (From2NextLongs s) (tetraWitness s) ∧
      ∀ c ∈ certs148, c.holds (From2NextLongs s) (tetraWitness s) :=
  have hvalid := tetraCirc_of_guesses (fun gs => certs148.all (·.check gs)) (by native_decide)
  fun s => ⟨decomp38_sound s, fun c hc => c.sound (List.all_eq_true.mp hvalid c hc) s⟩

def obs4 (out : TwoOutputs) : BitVec 4 :=
  let p := packOut2 out
  BitVec.ofBoolListLE [p.getLsbD 93, p.getLsbD 110, p.getLsbD 14, p.getLsbD 31]

def perm18 : Fin 40 ≃ Fin 40 :=
  permOfList (completePerm 40
    [24, 19, 39, 12, 36, 28, 25, 29, 18, 8, 23, 13, 31, 26, 15, 33, 37, 38])


def comp2Valid (o : BitVec 4) (u : BitVec 12) : Bool :=
  let v25 := u.getLsbD 0;  let v29 := u.getLsbD 1;  let v18 := u.getLsbD 2;  let v8  := u.getLsbD 3
  let v23 := u.getLsbD 4;  let v13 := u.getLsbD 5;  let v31 := u.getLsbD 6;  let v26 := u.getLsbD 7
  let v15 := u.getLsbD 8;  let v33 := u.getLsbD 9;  let v37 := u.getLsbD 10; let v38 := u.getLsbD 11
  let o93 := o.getLsbD 0;  let o110 := o.getLsbD 1; let o14 := o.getLsbD 2;  let o31 := o.getLsbD 3
  !(v25 && v29) &&
  !(v18 && v8 && v23) &&
  !(v13 && v31 && v26) &&
  !(!v13 && (v8 ^^ v23 ^^ v13 ^^ v26 ^^ o93 ^^ o110) && (v13 ^^ v26 ^^ o93 ^^ o110)) &&
  !((v15 ^^ v33) && !v13 && (v29 ^^ v13 ^^ v26 ^^ v33 ^^ o110)) &&
  !(!v13 && (v29 ^^ v13 ^^ v26 ^^ v37 ^^ o110) && (v29 ^^ v13 ^^ v26 ^^ o14 ^^ o110)) &&
  !((v15 ^^ v33) && (v29 ^^ v8 ^^ v23 ^^ v33 ^^ o93) && (v29 ^^ v33 ^^ o93)) &&
  !((v29 ^^ v8 ^^ v23 ^^ v37 ^^ o93) && !(v37 ^^ o14) && (v29 ^^ v37 ^^ o93)) &&
  !((v15 ^^ v33) && (v33 ^^ v37) && (v33 ^^ o14)) &&
  !((v15 ^^ v33) && !(v38 ^^ o31) && (v15 ^^ v38))

/-! ### The coupled18 decoder

The first six decoded bits are three base-3 digits, wired as in tri3. The other twelve depend on
four observation bits, so they come from lookup tables: row `o + 16 d` of table `j` holds bit `j`
of the `d`-th completion valid for observation bits `o`. -/

/-- The valid completions for each value of the four observation bits, computed once. -/
def comp2Lists : List (List (BitVec 12)) :=
  (List.range 16).map fun o => filterList (comp2Valid (BitVec.ofNat 4 o))

lemma comp2Lists_getD (o : BitVec 4) (d : Nat) :
    (comp2Lists.getD o.toNat []).getD d 0 = filterUnrank (comp2Valid o) d := by
  simp [comp2Lists, filterUnrank, List.getD_eq_getElem?_getD, o.isLt]

def comp2Table (j : Fin 12) : BitVec (2 ^ 15) :=
  bvOfFn fun idx => ((comp2Lists.getD (idx.val % 16) []).getD (idx.val / 16) 0).getLsbD j

lemma digitWidth18 : digitWidth [3, 3, 3, 1311] = 17 := by decide

/-- The observation bits `obs4` reads. -/
def obs4Wire (i : Fin 4) : Fin 128 := ⟨[93, 110, 14, 31].getD i.val 0, by revert i; decide⟩

/-- The table inputs: the four observation bits, then the eleven bits of the base-1311 digit. -/
def sel18 (i : Fin 15) : Fin (128 + digitWidth [3, 3, 3, 1311]) :=
  if h : i.val < 4 then Fin.castAdd _ (obs4Wire ⟨i, h⟩)
  else Fin.natAdd 128 ⟨6 + (i.val - 4), by rw [digitWidth18]; omega⟩

def decode18 : LUTCircuit (128 + digitWidth [3, 3, 3, 1311]) (6 + 12) :=
  (Cslib.Circuits.Circuit.wiring _ fun j : Fin 6 =>
      Fin.natAdd 128 ⟨j, by rw [digitWidth18]; omega⟩).append
    (lutLayer sel18 12 comp2Table)

/-- The coupled18 unranker: digits `[3, 3, 3, 1311]` decoded by `decode18`, 22 raw bits, and the
gated shears. -/
def coupled18Plan : SplitPlan where
  a := 18
  b := 22
  hab := rfl
  qs := [3, 3, 3, 1311]
  steps := shears38
  perm := perm18
  decode := decode18

def totalEquiv148 (out : TwoOutputs) : BitVec 40 ≃ BitVec 18 × BitVec 22 := coupled18Plan.equiv out

lemma totalEquiv148_coord (out : TwoOutputs) (w : BitVec 40) (j : Nat) (hj : j < 18) :
    (totalEquiv148 out w).1.getLsbD j = (phiEquiv38 out w).getLsbD (perm18 ⟨j, by omega⟩).1 :=
  coupled18Plan.getLsbD_equiv_fst out w j hj

lemma satisfiesDecomp148_iff (out : TwoOutputs) (w : BitVec 40) :
    (SatisfiesDecomp38 out w ∧ ∀ c ∈ certs148, c.holds out w) ↔
      valid6 ((totalEquiv148 out w).1.extractLsb' 0 6) = true ∧
      comp2Valid (obs4 out) ((totalEquiv148 out w).1.extractLsb' 6 12) = true := by
  rw [satisfiesDecomp38_iff_valid14]
  simp (disch := decide) only [valid14, certs148, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, TripleCert.holds, valid6, comp2Valid, Bool.and_eq_true,
    Bool.not_eq_true', Bool.xor_false, Bool.xor_true, and_assoc, obs4, BitVec.getLsbD_ofBoolListLE,
    BitVec.getLsbD_extractLsb', totalEquiv38_coord, totalEquiv148_coord]
  simp (disch := exact AffineBit.eq_of_fields) only [pb38_eval]
  simp only [AffineBit.eval_xor, eval_guessBit, eval_obsBit, Bool.xor_assoc]
  exact ⟨fun ⟨h01, h23, h45, h67, rest⟩ => ⟨h01, h45, h67, h23, rest⟩,
         fun ⟨h01, h45, h67, h23, rest⟩ => ⟨h01, h23, h45, h67, rest⟩⟩

/-- Bit `k` of the table row read for an index is observation bit `k` for `k < 4`, then bit
`k - 4` of the base-1311 digit. -/
lemma bitsToNat_sel18 (out : TwoOutputs) (q : Fin [3, 3, 3, 1311].prod) (d : Nat) (hd : d < 2 ^ 11)
    (hq : ∀ l : Fin (digitWidth [3, 3, 3, 1311]), 6 ≤ l.val →
      digitBits [3, 3, 3, 1311] q l = d.testBit (l.val - 6)) :
    bitsToNat (inputWires [3, 3, 3, 1311] out q ∘ sel18) = (obs4 out).toNat + 16 * d := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [testBit_bitsToNat, show (obs4 out).toNat + 16 * d = 2 ^ 4 * d + (obs4 out).toNat by omega,
    Nat.testBit_two_pow_mul_add _ (obs4 out).isLt]
  by_cases hk4 : k < 4
  · simp only [show k < 15 by omega, ↓reduceDIte, hk4, ↓reduceIte, Function.comp_apply, sel18]
    unfold inputWires
    rw [Fin.append_left, BitVec.testBit_toNat]
    change (packOut2 out).getLsbD (obs4Wire ⟨k, hk4⟩).val = (obs4 out).getLsbD k
    simp only [obs4, BitVec.getLsbD_ofBoolListLE]
    interval_cases k <;> rfl
  · by_cases hk : k < 15
    · simp only [hk, ↓reduceDIte, hk4, ↓reduceIte, Function.comp_apply, sel18, inputWires_natAdd]
      rw [hq _ (by simp)]
      congr 1
      show 6 + (k - 4) - 6 = k - 4
      omega
    · simp only [hk, ↓reduceDIte, hk4, ↓reduceIte]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Every bit pattern the coupled18 polytope allows is decoded from some index. -/
lemma decode18_surj (hlen : ∀ o : BitVec 4, (filterList (comp2Valid o)).length ≤ 1311)
    (out : TwoOutputs) (u : BitVec 18) (h6 : valid6 (u.extractLsb' 0 6) = true)
    (h12 : comp2Valid (obs4 out) (u.extractLsb' 6 12) = true) :
    ∃ q, coupled18Plan.decodeFn out q = u := by
  obtain ⟨d, hd, hdu⟩ := filterUnrank_surj _ (hlen (obs4 out)) _ h12
  set v := u.extractLsb' 0 6 with hv
  let t : Fin (digitWidth [3, 3, 3, 1311]) → Bool := fun l =>
    if l.val < 6 then v.getLsbD l else d.testBit (l.val - 6)
  have hlast : (bvOfFn fun i : Fin (Nat.clog 2 1311) =>
      t (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ i))))).toNat = d := by
    have h11 : Nat.clog 2 1311 = 11 := by decide
    have hc3 : Nat.clog 2 3 = 2 := by decide
    have hbits : (bvOfFn fun i : Fin (Nat.clog 2 1311) =>
        t (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ i))))) = BitVec.ofNat _ d :=
      BitVec.eq_of_getLsbD_eq fun i hi => by
        simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, t, BitVec.getLsbD_ofNat, decide_true,
          Bool.true_and, Fin.natAdd, Fin.castAdd, Fin.castLE, hc3]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show 2 + (2 + (2 + i)) - 6 = i by omega]
    rw [hbits, BitVec.toNat_ofNat, h11, Nat.mod_eq_of_lt (by omega)]
  simp only [valid6, Bool.and_eq_true] at h6
  have ht : DigitsFit [3, 3, 3, 1311] t :=
    ⟨digitFit_three _ h6.1.1, digitFit_three _ h6.1.2, digitFit_three _ h6.2,
      by rw [hlast]; exact hd, trivial⟩
  obtain ⟨q, hq⟩ := exists_digitBits_eq _ t ht
  have hidx := bitsToNat_sel18 out q d (by omega) fun l hl => by
    rw [hq]; simp [t, show ¬l.val < 6 by omega]
  refine ⟨q, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  have hi18 : i < 18 := hi
  refine (SplitPlan.getLsbD_decodeFn _ _ _ _ hi).trans ?_
  simp only [coupled18Plan, decode18, Cslib.Circuits.Circuit.eval_append,
    Cslib.Circuits.Circuit.eval_wiring]
  by_cases hi6 : i < 6
  · refine (append_val_lt _ _ i (by omega) hi6).trans ?_
    simp only [Function.comp_apply, inputWires_natAdd, hq, t, hi6, ↓reduceIte, hv,
      BitVec.getLsbD_extractLsb']
    simp
  · refine (append_val_ge _ _ i (by omega) (by omega)).trans ?_
    rw [eval_lutLayer, hidx]
    simp only [comp2Table, getLsbD_bvOfFn,
      show (obs4 out).toNat + 16 * d < 2 ^ 15 by have := (obs4 out).isLt; omega, ↓reduceDIte]
    rw [show ((obs4 out).toNat + 16 * d) % 16 = (obs4 out).toNat by omega,
      show ((obs4 out).toNat + 16 * d) / 16 = d by omega, comp2Lists_getD, hdu,
      BitVec.getLsbD_extractLsb']
    simp [show i - 6 < 12 by omega, show 6 + (i - 6) = i by omega]

/-- The coupled18 unranker's price: the 38-gate shears plus the twelve lookup tables, each priced
by its mux expansion. -/
lemma coupled18Plan_cost : coupled18Plan.cost = 142855 := by native_decide

public theorem exists_unranker_coupled18 :
    ∃ U : VerifiedUnrankerXoro tetraWitness (27 * 1311 * 2 ^ 22),
      ConcreteUFastXoro 142855 (27 * 1311 * 2 ^ 22) 40 U.unrank :=
  have hlen : ∀ i : Fin 16, (filterList (comp2Valid (BitVec.ofFin i))).length ≤ 1311 := by
    native_decide
  ⟨coupled18Plan.toVerified
      (fun out w => SatisfiesDecomp38 out w ∧ ∀ c ∈ certs148, c.holds out w)
      decomp148_sound fun out w hw => by
        obtain ⟨hu6, hu12⟩ := (satisfiesDecomp148_iff out w).mp hw
        exact decode18_surj (fun o => by simpa using hlen o.toFin) out _ hu6 hu12,
    coupled18Plan_cost ▸ coupled18Plan.fast⟩
