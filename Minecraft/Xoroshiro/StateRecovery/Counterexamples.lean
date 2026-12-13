module

public import Minecraft.Xoroshiro.StateRecovery.Statements
import Minecraft.Xoroshiro.StateRecovery.AntiCheat
import all Minecraft.Xoroshiro.StateRecovery.Tetrahedron
import all Minecraft.Xoroshiro.StateRecovery.Unranker

local instance : XorOp (AffineBit 40) := ⟨AffineBit.xor⟩

/-! ## Tier 1: 3-Triangle Polytope (`tetraN = 27 * 2^34`) -/

def tri0Bit : AffineBit 40 := mkBit 0x0001800000#40
def tri1Bit : AffineBit 40 := mkBit 0x0000080000#40
def tri2Bit : AffineBit 40 := mkBit 0x0003000000#40
def tri3Bit : AffineBit 40 := mkBit 0x0021000000#40
def tri4Bit : AffineBit 40 := mkBit 0x8000001000#40
def tri5Bit : AffineBit 40 := mkBit 0x0000001000#40 0x00000000000000000002000000000000#128

theorem satisfiesPolytope_tetraConstraints_iff (out : Out2) (w : BitVec 40) :
    SatisfiesPolytope tetraConstraints out w ↔
      InTriangle (tri0Bit.eval out w) (tri1Bit.eval out w) ∧
      InTriangle (tri2Bit.eval out w) (tri3Bit.eval out w) ∧
      InTriangle (tri4Bit.eval out w) (tri5Bit.eval out w) := by
  simp only [SatisfiesPolytope, tetraConstraints, tetraCertList, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    TetrahedronConstraint.holds, mkBit, tri0Bit, tri1Bit, tri2Bit, tri3Bit, tri4Bit, tri5Bit]

def shears6 : List ShearStep :=
  [ { p := 23, mask := 0x0001000000#40 }
  , { p := 25, mask := 0x0001000000#40 }
  , { p := 29, mask := 0x0001000000#40 }
  , { p := 39, mask := 0x0000001000#40 }
  , { p := 12, mask := 0x0#40, obsMask := tri5Bit.obsMask } ]

def perm6 : Fin 40 ≃ Fin 40 := permOfList (completePerm 40 [23, 19, 25, 29, 39, 12])

def totalEquiv (out : Out2) : BitVec 40 ≃ BitVec 6 × BitVec 34 :=
  (applyShears shears6 out).trans ((bvPermEquiv perm6).trans (bvSplitEquiv 6 34))

def Valid6 (u : BitVec 6) : Bool :=
  !(u.getLsbD 0 && u.getLsbD 1) && !(u.getLsbD 2 && u.getLsbD 3) && !(u.getLsbD 4 && u.getLsbD 5)

theorem totalEquiv_coord (out : Out2) (w : BitVec 40) (j : Nat) (hj : j < 6) :
    (totalEquiv out w).1.getLsbD j = (applyShears shears6 out w).getLsbD (perm6 ⟨j, by omega⟩).1 := by
  simp only [totalEquiv, Equiv.trans_apply]
  rw [getLsbD_bvSplitEquiv_fst 6 34 _ j hj, getLsbD_bvPermEquiv perm6 _ j (by omega)]

theorem satisfiesPolytope_iff_valid6 (out : Out2) (w : BitVec 40) :
    SatisfiesPolytope tetraConstraints out w ↔ Valid6 (totalEquiv out w).1 = true := by
  rw [satisfiesPolytope_tetraConstraints_iff]
  simp only [Valid6, InTriangle, Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  simp (disch := decide) only [totalEquiv_coord]
  rw [eval_applyShears_eq shears6 (guessBit 23) tri0Bit,
    eval_applyShears_eq shears6 (guessBit 19) tri1Bit,
    eval_applyShears_eq shears6 (guessBit 25) tri2Bit,
    eval_applyShears_eq shears6 (guessBit 29) tri3Bit,
    eval_applyShears_eq shears6 (guessBit 39) tri4Bit,
    eval_applyShears_eq shears6 (guessBit 12) tri5Bit]
  simp only [eval_guessBit]
  rfl

@[expose] public def tetraN : Nat := 27 * 2 ^ 34

theorem tetraVolume_eq (out : Out2) :
    (Finset.univ.filter fun w : BitVec 40 => SatisfiesPolytope tetraConstraints out w).card =
      tetraN := by
  rw [← Fintype.card_subtype]
  have e : { w : BitVec 40 // SatisfiesPolytope tetraConstraints out w } ≃
      { u : BitVec 6 // Valid6 u = true } × Fin (2 ^ 34) :=
    { toFun w := (⟨(totalEquiv out w.1).1, (satisfiesPolytope_iff_valid6 out w.1).mp w.2⟩,
        (totalEquiv out w.1).2.toFin)
      invFun p := ⟨(totalEquiv out).symm (p.1.1, BitVec.ofFin p.2),
        (satisfiesPolytope_iff_valid6 out _).mpr (by simp [p.1.2])⟩
      left_inv w := Subtype.ext (by simp)
      right_inv p := Prod.ext (Subtype.ext (by simp)) (by simp) }
  have hcard : Fintype.card { u : BitVec 6 // Valid6 u = true } = 27 := by
    rw [Fintype.card_subtype]; decide
  rw [Fintype.card_congr e, Fintype.card_prod, hcard, Fintype.card_fin]; rfl

theorem tetraWorstCaseVolume : Conjecture4a_WorstCaseVolume tetraConstraints tetraN :=
  fun out => le_of_eq (tetraVolume_eq out)

public theorem exists_worstCaseVolume :
    ∃ (k : Nat) (cs : List (TetrahedronConstraint k)) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧ Conjecture4a_WorstCaseVolume cs N :=
  ⟨40, tetraConstraints, tetraN, by decide, by decide, tetraWorstCaseVolume⟩

@[expose] public def tetraMaxGates : Nat := 16

def tri3LUT : Nat → Bool × Bool
  | 0 => (false, false)
  | 1 => (true, false)
  | _ => (false, true)

def unrankValid6 (q : Nat) : BitVec 6 :=
  let d0 := tri3LUT (q % 3)
  let d1 := tri3LUT ((q / 3) % 3)
  let d2 := tri3LUT (q / 9)
  BitVec.ofBoolListLE [d0.1, d0.2, d1.1, d1.2, d2.1, d2.2]

theorem unrankValid6_surj (u : BitVec 6) (hu : Valid6 u = true) :
    ∃ q < 27, unrankValid6 q = u :=
  have ⟨q, hq⟩ := (by decide : ∀ u : BitVec 6, Valid6 u = true → ∃ q : Fin 27, unrankValid6 q.1 = u) u hu
  ⟨q.1, q.2, hq⟩

def tetraUnranker : VerifiedUnranker tetraWitness tetraN :=
  mkSplitUnranker 27 rfl (SatisfiesPolytope tetraConstraints) totalEquiv (fun _ => unrankValid6)
    tetraRelaxationSoundness fun out w hw =>
      unrankValid6_surj _ ((satisfiesPolytope_iff_valid6 out w).mp hw)

def tetraUnrankSpec : AffineLUTSpec tetraN 40 := ⟨tetraUnranker.unrank, 6⟩

theorem fastTetraUnranker :
    Conjecture4b_FastTetraUnranker (ConcreteUFast tetraMaxGates) tetraN :=
  ⟨40, tetraCirc, tetraCirc_check, tetraCirc_guesses_len, tetraConstraints, tetraUnranker,
    tetraRelaxationSoundness, tetraWorstCaseVolume, fun _ _ => Iff.rfl,
    ⟨tetraUnrankSpec, by decide, rfl⟩⟩

public theorem exists_fastTetraUnranker :
    ∃ (UFast : UnrankerClass) (N : Nat),
      0 < N ∧ N < 2 ^ 40 ∧ Conjecture4b_FastTetraUnranker UFast N :=
  ⟨ConcreteUFast tetraMaxGates, tetraN, by decide, by decide, fastTetraUnranker⟩

def tetraUnranker2pow39 : VerifiedUnranker tetraWitness (2 ^ 39) :=
  tetraUnranker.pad (2 ^ 39)

def tetraUnrank2pow39Spec : AffineLUTSpec (2 ^ 39) 40 := ⟨tetraUnranker2pow39.unrank, 6⟩

/-! ## Tier 2: Coupled Decomposition (`tetraN38 = 3969 * 2^26`) -/

def rel9a : CarryRel := .carry3 400 383 16 399
def rel9b : CarryRel := .carry2 640 623 128
def rel3a : CarryRel := .carry3 268 12 76 267
def rel3b : CarryRel := .carry3 413 332 29 412
def rel5a : CarryRel := .carry3 285 29 93 284
def rel5b : CarryRel := .carry3 430 349 46 429

def c9e0 : AffineBit 40 := mkBit 0x0000000000#40 0x00000000000000000000000000000001#128
def c9e1 : AffineBit 40 := mkBit 0x0010000002#40
def c9e2 : AffineBit 40 := mkBit 0x1000000027#40 0x00000000000200000000000000000002#128
def c9e3 : AffineBit 40 := mkBit 0x0010000004#40 0x00000000000300000000000000000000#128

def c3a : AffineBit 40 := mkBit 0x0000040000#40
def c3b : AffineBit 40 := mkBit 0x00001c0100#40 0x00000000400000000000000000000000#128
def c3c : AffineBit 40 := mkBit 0x0000840000#40 0x00000000200000000000000000000000#128

def c5a : AffineBit 40 := mkBit 0x000000a001#40
def c5b : AffineBit 40 := mkBit 0x008820a081#40 0x00008000000000000000000000000000#128
def c5c : AffineBit 40 := mkBit 0x000400a001#40 0x00004000000000000000000000000000#128

def cert3 : TripleCert :=
  { rel1 := rel3a, rel2 := rel3b, a1 := c3a, a2 := c3b, a3 := c3c
    m1 := 0b000011#6, m2 := 0b001100#6, m3 := 0b110100#6 }

def cert5 : TripleCert :=
  { rel1 := rel5a, rel2 := rel5b, a1 := c5a, a2 := c5b, a3 := c5c
    m1 := 0b000011#6, m2 := 0b001100#6, m3 := 0b110100#6 }

def checkCoupledDecomp38 (gs : List Nat) : Bool :=
  hasCarry xoroshiroSystem.carries rel9a &&
  hasCarry xoroshiroSystem.carries rel9b &&
  (affineToRowVec gs c9e0 == combine6 0b011000#6 rel9a rel9b) &&
  (affineToRowVec gs c9e1 == combine6 0b110000#6 rel9a rel9b) &&
  (affineToRowVec gs c9e2 == combine6 0b010010#6 rel9a rel9b) &&
  (affineToRowVec gs c9e3 == combine6 0b000111#6 rel9a rel9b) &&
  cert3.check gs && cert5.check gs

theorem tetraCirc_coupled38_valid : checkCoupledDecomp38 tetraCirc.guesses = true :=
  tetraCirc_of_opt checkCoupledDecomp38 (by native_decide)

def SatisfiesDecomp38 (out : Out2) (w : BitVec 40) : Prop :=
  SatisfiesPolytope tetraConstraints out w ∧
  InTriangle (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) (!(c9e3.eval out w)) ∧
  cert3.holds out w ∧ cert5.holds out w

theorem decomp38_sound (s : In2) : SatisfiesDecomp38 (Xoroshiro s) (tetraWitness s) := by
  have hlaw : ∀ u v : Bool × Bool × Bool, inTet u = true → inTet v = true →
      ((dot6 0b010010#6 u v ^^ (dot6 0b011000#6 u v && dot6 0b110000#6 u v)) &&
       !(dot6 0b000111#6 u v)) = false := by decide
  have hchk := tetraCirc_coupled38_valid
  simp only [checkCoupledDecomp38, Bool.and_eq_true, beq_iff_eq, and_assoc] at hchk
  rcases hchk with ⟨h9a, h9b, he90, he91, he92, he93, hc3, hc5⟩
  refine ⟨tetraRelaxationSoundness s, ?_, cert3.sound hc3 s, cert5.sound hc5 s⟩
  simp only [InTriangle, tetraWitness_eval s c9e0, tetraWitness_eval s c9e1,
    tetraWitness_eval s c9e2, tetraWitness_eval s c9e3, he90, he91, he92, he93, gf2Dot_combine6]
  exact hlaw _ _
    (carryDots_inTet s rel9a (mem_of_hasCarry_local h9a))
    (carryDots_inTet s rel9b (mem_of_hasCarry_local h9b))

def shears38 (b : Bool) : List ShearStep :=
  -- phi5
  [ { p := 31, mask := 0x000820a081#40, obsMask := c5b.obsMask }
  , { p := 26, mask := 0x000000a001#40, obsMask := c5c.obsMask }
  , { p := 13, mask := 0x0000008001#40 }
  -- phi9
  , { p := 36
      mask := if b then 0x0010000025#40 else 0x0000000027#40
      obsMask := c9e2.obsMask
      hzero := by cases b <;> decide }
  , { p := 28, mask := 0x0000000004#40, obsMask := c9e3.obsMask, const := true }
  -- phi3
  , { p := 8,  mask := 0x00001c0000#40, obsMask := c3b.obsMask }
  , { p := 29, mask := 0x0001000000#40 }
  , { p := 25, mask := 0x0001000000#40 }
  , { p := 24, mask := 0x0000800000#40 }
  , { p := 23, mask := 0x0000040000#40, obsMask := c3c.obsMask }
  -- phi241
  , { p := 39, mask := 0x0000001000#40 }
  , { p := 12, mask := 0x0#40, obsMask := tri5Bit.obsMask } ]

def phiEquiv38 (out : Out2) : BitVec 40 ≃ BitVec 40 :=
  applyShears (shears38 (c9e0.eval out 0)) out

theorem phiEquiv38_lin (a target : AffineBit 40)
    (h : ∀ b : Bool, pullbackShears (shears38 b) a = target := by
      intro b; cases b <;> exact AffineBit.eq_of_fields)
    (out : Out2) (w : BitVec 40) :
    target.eval out w = a.eval out (phiEquiv38 out w) := by
  rw [phiEquiv38, eval_applyShears, h]

theorem phiEquiv38_bit36 (out : Out2) (w : BitVec 40) :
    (phiEquiv38 out w).getLsbD 36 =
      (c9e2.eval out w ^^ (c9e0.eval out w && c9e1.eval out w)) := by
  have heq : c9e0.eval out w = c9e0.eval out 0 := by simp [c9e0, mkBit, AffineBit.eval]
  have h36 : (phiEquiv38 out w).getLsbD 36 = (guessBit 36).eval out (phiEquiv38 out w) :=
    (eval_guessBit 36 out _).symm
  rw [h36, phiEquiv38, eval_applyShears, heq]
  cases c9e0.eval out 0
  · rw [show pullbackShears (shears38 false) (guessBit 36) = c9e2 from AffineBit.eq_of_fields]; simp
  · rw [show pullbackShears (shears38 true) (guessBit 36) = c9e2 ^^^ c9e1 from AffineBit.eq_of_fields]; simp

def perm14 : Fin 40 ≃ Fin 40 :=
  permOfList (completePerm 40 [24, 19, 25, 29, 39, 12, 36, 28, 18, 8, 23, 13, 31, 26])

def totalEquiv38 (out : Out2) : BitVec 40 ≃ BitVec 14 × BitVec 26 :=
  (phiEquiv38 out).trans ((bvPermEquiv perm14).trans (bvSplitEquiv 14 26))

def Valid14 (u : BitVec 14) : Bool :=
  !(u.getLsbD 0 && u.getLsbD 1) && !(u.getLsbD 2 && u.getLsbD 3) &&
  !(u.getLsbD 4 && u.getLsbD 5) && !(u.getLsbD 6 && u.getLsbD 7) &&
  !(u.getLsbD 8 && u.getLsbD 9 && u.getLsbD 10) && !(u.getLsbD 11 && u.getLsbD 12 && u.getLsbD 13)

theorem totalEquiv38_coord (out : Out2) (w : BitVec 40) (j : Nat) (hj : j < 14) :
    (totalEquiv38 out w).1.getLsbD j = (phiEquiv38 out w).getLsbD (perm14 ⟨j, by omega⟩).1 := by
  simp only [totalEquiv38, Equiv.trans_apply]
  rw [getLsbD_bvSplitEquiv_fst 14 26 _ j hj, getLsbD_bvPermEquiv perm14 _ j (by omega)]

theorem satisfiesDecomp38_iff_valid14 (out : Out2) (w : BitVec 40) :
    SatisfiesDecomp38 out w ↔ Valid14 (totalEquiv38 out w).1 = true := by
  rw [SatisfiesDecomp38, satisfiesPolytope_tetraConstraints_iff]
  simp only [Valid14, TripleCert.holds, cert3, cert5, InTriangle, Bool.and_eq_true,
    Bool.not_eq_true', Bool.xor_false, and_assoc]
  simp (disch := decide) only [totalEquiv38_coord]
  rw [phiEquiv38_lin (guessBit 24) tri0Bit, phiEquiv38_lin (guessBit 19) tri1Bit,
    phiEquiv38_lin (guessBit 25) tri2Bit, phiEquiv38_lin (guessBit 29) tri3Bit,
    phiEquiv38_lin (guessBit 39) tri4Bit, phiEquiv38_lin (guessBit 12) tri5Bit,
    ← phiEquiv38_bit36, ← eval_negBit c9e3, phiEquiv38_lin (guessBit 28) (negBit c9e3),
    phiEquiv38_lin (guessBit 18) c3a, phiEquiv38_lin (guessBit 8) c3b, phiEquiv38_lin (guessBit 23) c3c,
    phiEquiv38_lin (guessBit 13) c5a, phiEquiv38_lin (guessBit 31) c5b, phiEquiv38_lin (guessBit 26) c5c]
  simp only [eval_guessBit]
  rfl

public def tetraN38 : Nat := 3969 * 2 ^ 26
public def tetraMaxGates38 : Nat := 32

def tri7LUT (d : Nat) : Bool × Bool × Bool :=
  (d % 2 == 1, (d / 2) % 2 == 1, d / 4 == 1)

def unrankValid14 (q : Nat) : BitVec 14 :=
  let p0 := tri3LUT (q % 3)
  let p1 := tri3LUT ((q / 3) % 3)
  let p2 := tri3LUT ((q / 9) % 3)
  let p3 := tri3LUT ((q / 27) % 3)
  let t4 := tri7LUT ((q / 81) % 7)
  let t5 := tri7LUT (q / 567)
  BitVec.ofBoolListLE
    [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, t4.1, t4.2.1, t4.2.2, t5.1, t5.2.1, t5.2.2]

def rankTri3 (b0 b1 : Bool) : Nat := if b0 then 1 else if b1 then 2 else 0
def rankTri7 (b0 b1 b2 : Bool) : Nat := b0.toNat + 2 * b1.toNat + 4 * b2.toNat

def rankValid14 (u : BitVec 14) : Nat :=
  rankTri3 (u.getLsbD 0) (u.getLsbD 1) +
  3 * rankTri3 (u.getLsbD 2) (u.getLsbD 3) +
  9 * rankTri3 (u.getLsbD 4) (u.getLsbD 5) +
  27 * rankTri3 (u.getLsbD 6) (u.getLsbD 7) +
  81 * rankTri7 (u.getLsbD 8) (u.getLsbD 9) (u.getLsbD 10) +
  567 * rankTri7 (u.getLsbD 11) (u.getLsbD 12) (u.getLsbD 13)

theorem unrankValid14_surj (u : BitVec 14) (hu : Valid14 u = true) :
    ∃ q < 3969, unrankValid14 q = u := by
  have h : ∀ u : BitVec 14, Valid14 u = true →
      rankValid14 u < 3969 ∧ unrankValid14 (rankValid14 u) = u := by native_decide
  exact ⟨rankValid14 u, h u hu⟩

def tetraUnranker38 : VerifiedUnranker tetraWitness tetraN38 :=
  mkSplitUnranker 3969 rfl SatisfiesDecomp38 totalEquiv38 (fun _ => unrankValid14)
    decomp38_sound fun out w hw =>
      unrankValid14_surj _ ((satisfiesDecomp38_iff_valid14 out w).mp hw)

def tetraUnrank38Spec : AffineLUTSpec tetraN38 40 := ⟨tetraUnranker38.unrank, 24⟩

def tetraUnranker2pow38 : VerifiedUnranker tetraWitness (2 ^ 38) :=
  tetraUnranker38.pad (2 ^ 38)

def tetraUnrank2pow38Spec : AffineLUTSpec (2 ^ 38) 40 := ⟨tetraUnranker2pow38.unrank, 24⟩

/-! ## Tier 3: 148B Decomposition (`tetraN148 = 27 * 1311 * 2^22`) -/

def rel142 : CarryRel := .carry3 526 142 206 525
def rel206 : CarryRel := .carry3 654 637 142 653
def rel223 : CarryRel := .carry3 671 590 159 670

def c4f1  : AffineBit 40 := mkBit 0x0004980100#40 0x00000000400000000000000000000000#128
def c4f2  : AffineBit 40 := mkBit 0x0004000000#40 0x00000000200000000000000000000000#128
def c6f0  : AffineBit 40 := mkBit 0x0200008000#40
def c6f2  : AffineBit 40 := mkBit 0x0225000000#40
def c7f1  : AffineBit 40 := mkBit 0x2025000000#40
def c7f2  : AffineBit 40 := mkBit 0x0025000000#40 0x00000000000000000000000000004000#128
def c10f1 : AffineBit 40 := mkBit 0x0221980100#40 0x00000000400000000000000000000000#128
def c10f2 : AffineBit 40 := mkBit 0x0221000000#40 0x00000000200000000000000000000000#128
def c11f0 : AffineBit 40 := mkBit 0x2021980100#40 0x00000000400000000000000000000000#128
def c11f1 : AffineBit 40 := mkBit 0x2000000000#40 0x00000000000000000000000000004000#128
def c11f2 : AffineBit 40 := mkBit 0x2021000000#40 0x00000000200000000000000000000000#128
def c12f1 : AffineBit 40 := mkBit 0x2200000000#40
def c12f2 : AffineBit 40 := mkBit 0x0200000000#40 0x00000000000000000000000000004000#128
def c13f1 : AffineBit 40 := mkBit 0x4000000000#40 0x00000000000000000000000080000000#128
def c13f2 : AffineBit 40 := mkBit 0x4000008000#40

def certs148 : List TripleCert :=
  [ { rel1 := rel5a,  rel2 := rel3b,  a1 := c5a,   a2 := c4f1,  a3 := c4f2,  n1 := true,  m1 := 0b000011#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel5a,  rel2 := rel142, a1 := c6f0,  a2 := c5a,   a3 := c6f2,  n2 := true,  m1 := 0b010000#6, m2 := 0b000011#6, m3 := 0b001001#6 }
  , { rel1 := rel5a,  rel2 := rel206, a1 := c5a,   a2 := c7f1,  a3 := c7f2,  n1 := true,  m1 := 0b000011#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel3b,  rel2 := rel142, a1 := c6f0,  a2 := c10f1, a3 := c10f2,              m1 := 0b010000#6, m2 := 0b001010#6, m3 := 0b001101#6 }
  , { rel1 := rel3b,  rel2 := rel206, a1 := c11f0, a2 := c11f1, a3 := c11f2, n2 := true,  m1 := 0b010010#6, m2 := 0b111000#6, m3 := 0b010101#6 }
  , { rel1 := rel142, rel2 := rel206, a1 := c6f0,  a2 := c12f1, a3 := c12f2,              m1 := 0b000010#6, m2 := 0b010001#6, m3 := 0b101001#6 }
  , { rel1 := rel142, rel2 := rel223, a1 := c6f0,  a2 := c13f1, a3 := c13f2, n2 := true,  m1 := 0b000010#6, m2 := 0b111000#6, m3 := 0b001101#6 } ]

theorem tetraCirc_coupled148_valid : certs148.all (·.check tetraCirc.guesses) = true :=
  tetraCirc_of_opt (fun gs => certs148.all (·.check gs)) (by native_decide)

def SatisfiesDecomp148 (out : Out2) (w : BitVec 40) : Prop :=
  SatisfiesDecomp38 out w ∧ ∀ c ∈ certs148, c.holds out w

theorem decomp148_sound (s : In2) : SatisfiesDecomp148 (Xoroshiro s) (tetraWitness s) :=
  ⟨decomp38_sound s, fun c hc => c.sound (List.all_eq_true.mp tetraCirc_coupled148_valid c hc) s⟩

def obs4 (out : Out2) : BitVec 4 :=
  let p := packOut2 out
  BitVec.ofBoolListLE [p.getLsbD 93, p.getLsbD 110, p.getLsbD 14, p.getLsbD 31]

theorem getLsbD_obs4 (out : Out2) :
    (obs4 out).getLsbD 0 = (packOut2 out).getLsbD 93 ∧
    (obs4 out).getLsbD 1 = (packOut2 out).getLsbD 110 ∧
    (obs4 out).getLsbD 2 = (packOut2 out).getLsbD 14 ∧
    (obs4 out).getLsbD 3 = (packOut2 out).getLsbD 31 := by
  simp only [obs4, BitVec.getLsbD_ofBoolListLE]; exact ⟨rfl, rfl, rfl, rfl⟩

def perm18 : Fin 40 ≃ Fin 40 :=
  permOfList
    (completePerm 40 [24, 19, 39, 12, 36, 28, 25, 29, 18, 8, 23, 13, 31, 26, 15, 33, 37, 38])

def totalEquiv148 (out : Out2) : BitVec 40 ≃ (BitVec 6 × BitVec 12) × BitVec 22 :=
  (phiEquiv38 out).trans
    ((bvPermEquiv perm18).trans
      ((bvSplitEquiv 18 22).trans (Equiv.prodCongr (bvSplitEquiv 6 12) (Equiv.refl _))))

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

theorem totalEquiv148_fst (out : Out2) (w : BitVec 40) (j : Nat) (hj : j < 6) :
    (totalEquiv148 out w).1.1.getLsbD j = (phiEquiv38 out w).getLsbD (perm18 ⟨j, by omega⟩).1 := by
  simp only [totalEquiv148, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst]
  rw [getLsbD_bvSplitEquiv_fst 6 12 _ j hj, getLsbD_bvSplitEquiv_fst 18 22 _ j (by omega),
    getLsbD_bvPermEquiv perm18 _ j (by omega)]

theorem totalEquiv148_snd (out : Out2) (w : BitVec 40) (j : Nat) (hj : j < 12) :
    (totalEquiv148 out w).1.2.getLsbD j = (phiEquiv38 out w).getLsbD (perm18 ⟨6 + j, by omega⟩).1 := by
  simp only [totalEquiv148, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst]
  rw [getLsbD_bvSplitEquiv_snd 6 12 _ j hj, getLsbD_bvSplitEquiv_fst 18 22 _ (6 + j) (by omega),
    getLsbD_bvPermEquiv perm18 _ (6 + j) (by omega)]

theorem satisfiesDecomp148_iff (out : Out2) (w : BitVec 40) :
    SatisfiesDecomp148 out w ↔
      Valid6 (totalEquiv148 out w).1.1 = true ∧
      comp2Valid (obs4 out) (totalEquiv148 out w).1.2 = true := by
  rw [SatisfiesDecomp148, satisfiesDecomp38_iff_valid14]
  simp only [Valid14, certs148, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, TripleCert.holds, Valid6, comp2Valid, Bool.and_eq_true, Bool.not_eq_true',
    Bool.xor_false, Bool.xor_true, and_assoc, getLsbD_obs4]
  simp (disch := decide) only [totalEquiv38_coord, totalEquiv148_fst, totalEquiv148_snd]
  rw [phiEquiv38_lin (guessBit 13) c5a,
    phiEquiv38_lin (guessBit 8 ^^^ guessBit 23 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ obsBit 93 ^^^ obsBit 110) c4f1,
    phiEquiv38_lin (guessBit 13 ^^^ guessBit 26 ^^^ obsBit 93 ^^^ obsBit 110) c4f2,
    phiEquiv38_lin (guessBit 15 ^^^ guessBit 33) c6f0,
    phiEquiv38_lin (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ guessBit 33 ^^^ obsBit 110) c6f2,
    phiEquiv38_lin (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ guessBit 37 ^^^ obsBit 110) c7f1,
    phiEquiv38_lin (guessBit 29 ^^^ guessBit 13 ^^^ guessBit 26 ^^^ obsBit 14 ^^^ obsBit 110) c7f2,
    phiEquiv38_lin (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 33 ^^^ obsBit 93) c10f1,
    phiEquiv38_lin (guessBit 29 ^^^ guessBit 33 ^^^ obsBit 93) c10f2,
    phiEquiv38_lin (guessBit 29 ^^^ guessBit 8 ^^^ guessBit 23 ^^^ guessBit 37 ^^^ obsBit 93) c11f0,
    phiEquiv38_lin (guessBit 37 ^^^ obsBit 14) c11f1,
    phiEquiv38_lin (guessBit 29 ^^^ guessBit 37 ^^^ obsBit 93) c11f2,
    phiEquiv38_lin (guessBit 33 ^^^ guessBit 37) c12f1,
    phiEquiv38_lin (guessBit 33 ^^^ obsBit 14) c12f2,
    phiEquiv38_lin (guessBit 38 ^^^ obsBit 31) c13f1,
    phiEquiv38_lin (guessBit 15 ^^^ guessBit 38) c13f2]
  simp only [AffineBit.eval_xor, eval_guessBit, eval_obsBit, Bool.xor_assoc]
  exact ⟨fun ⟨h01, h23, h45, h67, rest⟩ => ⟨h01, h45, h67, h23, rest⟩,
         fun ⟨h01, h45, h67, h23, rest⟩ => ⟨h01, h23, h45, h67, rest⟩⟩

def comp2List (o : BitVec 4) : List (BitVec 12) :=
  ((List.range 4096).map (BitVec.ofNat 12)).filter (comp2Valid o)

def unrankComp2 (o : BitVec 4) (idx : Nat) : BitVec 12 :=
  (comp2List o).getD idx 0#12

theorem unrankComp2_surj (o : BitVec 4) (u : BitVec 12) (hu : comp2Valid o u = true) :
    ∃ idx < 1311, unrankComp2 o idx = u := by
  have hlen : ∀ i : Fin 16, (comp2List (BitVec.ofFin i)).length ≤ 1311 := by native_decide
  have hmem : u ∈ comp2List o := by
    simp only [comp2List, List.mem_filter, List.mem_map, List.mem_range]
    exact ⟨⟨u.toNat, BitVec.isLt u, by simp⟩, hu⟩
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  exact ⟨k, Nat.lt_of_lt_of_le hk (by simpa using hlen o.toFin),
    by simp [unrankComp2, List.getD_eq_getElem?_getD, hk, hget]⟩

public def tetraN148 : Nat := 27 * 1311 * 2 ^ 22
public def tetraMaxGates148 : Nat := 64

def tetraUnranker148 : VerifiedUnranker tetraWitness tetraN148 :=
  mkSplitUnranker (27 * 1311) rfl SatisfiesDecomp148 totalEquiv148
    (fun out q => (unrankValid6 (q / 1311), unrankComp2 (obs4 out) (q % 1311)))
    decomp148_sound fun out w hw => by
      obtain ⟨hu6, hu12⟩ := (satisfiesDecomp148_iff out w).mp hw
      obtain ⟨q, hq, h1, h2⟩ := prodUnrank_surj unrankValid6 (unrankComp2 (obs4 out))
        (unrankValid6_surj _ hu6) (unrankComp2_surj (obs4 out) _ hu12)
      exact ⟨q, hq, by rw [h1, h2]⟩

def tetraUnrank148Spec : AffineLUTSpec tetraN148 40 := ⟨tetraUnranker148.unrank, 48⟩
