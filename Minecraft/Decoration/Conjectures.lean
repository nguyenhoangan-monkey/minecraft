module

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

public import Minecraft.Decoration.SeedSpace
public import Minecraft.Reference
public import Minecraft.Xoroshiro.StateRecovery.Model
public import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

def fullAdderCarry (a b cin : Bool) : Bool :=
  (a && b) || (a && cin) || (b && cin)

-- trivial
theorem fullAdder_adaptive_linearization (a b cin : Bool) :
    let cout := fullAdderCarry a b cin
    let p := a ^^ b
    (p = false → a = b ∧ cout = a) ∧
    (p = true → b = !a ∧ cout = cin) := by
  sorry

-- trivial
theorem shiftedWire_asymmetric_branch {u0 u1 u2 : Bool} (h : inTetrahedron u0 u1 u2 = true) :
    (u0 = true → u1 = false ∧ u2 = false) ∧
    (u0 = false → inTriangle u1 u2 = true) := by
  sorry

abbrev TraceVec (sys : ArxGf2System) := Fin sys.nCols → ZMod 2
abbrev WireSubspace (sys : ArxGf2System) := Submodule (ZMod 2) (TraceVec sys)

def carryShiftVecs (sys : ArxGf2System) :
    CarryRel → TraceVec sys × TraceVec sys × TraceVec sys
  | .carry2 dst x y =>
      (seedCarryVector sys x + seedCarryVector sys dst,
       seedCarryVector sys y + seedCarryVector sys dst,
       seedCarryVector sys dst)
  | .carry3 dst x y cin =>
      (seedCarryVector sys x + seedCarryVector sys dst,
       seedCarryVector sys y + seedCarryVector sys dst,
       seedCarryVector sys cin + seedCarryVector sys dst)

inductive AdaptiveArxTree (sys : ArxGf2System) where
  | leaf
  | fireCarry (rel : CarryRel) (child : AdaptiveArxTree sys)
  | branchLinear (v : TraceVec sys) (left right : AdaptiveArxTree sys)
  | branchPropagate (rel : CarryRel) (left right : AdaptiveArxTree sys)
  | branchShiftedWire (rel : CarryRel) (left right : AdaptiveArxTree sys)

def AdaptiveArxTree.leafCount {sys : ArxGf2System} : AdaptiveArxTree sys → Nat
  | .leaf => 1
  | .fireCarry _ child => child.leafCount
  | .branchLinear _ left right => left.leafCount + right.leafCount
  | .branchPropagate _ left right => left.leafCount + right.leafCount
  | .branchShiftedWire _ left right => left.leafCount + right.leafCount

def AdaptiveArxTree.Valid (sys : ArxGf2System) :
    WireSubspace sys → List CarryRel → AdaptiveArxTree sys → Prop
  | U, _, .leaf =>
      Submodule.span (ZMod 2)
        (sys.targets.toFinset.image (seedCarryVector sys) : Set (TraceVec sys)) ≤ U
  | U, C, .fireCarry rel child =>
      rel ∈ sys.carries ∧
      (∀ r ∈ carryPreIndices rel, seedCarryVector sys r ∈ U) ∧
      child.Valid sys (U ⊔ carryOutputSpan sys rel) (C.filter (· != rel))
  | U, C, .branchLinear v left right =>
      let U' := U ⊔ Submodule.span (ZMod 2) {v}
      left.Valid sys U' C ∧ right.Valid sys U' C
  | U, C, .branchPropagate rel left right =>
      match rel with
      | .carry3 dst x y cin =>
          rel ∈ sys.carries ∧
          let p := seedCarryVector sys x + seedCarryVector sys y
          let U0 := U ⊔ Submodule.span (ZMod 2) {p, seedCarryVector sys dst + seedCarryVector sys x}
          let U1 := U ⊔ Submodule.span (ZMod 2) {p, seedCarryVector sys dst + seedCarryVector sys cin}
          let C' := C.filter (· != rel)
          left.Valid sys U0 C' ∧ right.Valid sys U1 C'
      | .carry2 _ _ _ => False
  | U, C, .branchShiftedWire rel left right =>
      rel ∈ sys.carries ∧
      let (u0, u1, u2) := carryShiftVecs sys rel
      let U0 := U ⊔ Submodule.span (ZMod 2) {u0}
      let U1 := U ⊔ Submodule.span (ZMod 2) {u0, u1, u2}
      left.Valid sys U0 C ∧ right.Valid sys U1 (C.filter (· != rel))

def AdaptiveArxTree.MeasureConquerBound (sys : ArxGf2System)
    (μ : WireSubspace sys → List CarryRel → ℝ) (α : ℝ) :
    WireSubspace sys → List CarryRel → AdaptiveArxTree sys → Prop
  | U, C, .leaf => 0 ≤ μ U C
  | U, C, .fireCarry rel child =>
      let U' := U ⊔ carryOutputSpan sys rel
      let C' := C.filter (· != rel)
      μ U' C' ≤ μ U C ∧ child.MeasureConquerBound sys μ α U' C'
  | U, C, .branchLinear v left right =>
      let U' := U ⊔ Submodule.span (ZMod 2) {v}
      let Δ := μ U C - μ U' C
      α ^ (-Δ) + α ^ (-Δ) ≤ 1 ∧
      left.MeasureConquerBound sys μ α U' C ∧
      right.MeasureConquerBound sys μ α U' C
  | U, C, .branchPropagate rel left right =>
      match rel with
      | .carry3 dst x y cin =>
          let p := seedCarryVector sys x + seedCarryVector sys y
          let U0 := U ⊔ Submodule.span (ZMod 2) {p, seedCarryVector sys dst + seedCarryVector sys x}
          let U1 := U ⊔ Submodule.span (ZMod 2) {p, seedCarryVector sys dst + seedCarryVector sys cin}
          let C' := C.filter (· != rel)
          let Δ0 := μ U C - μ U0 C'
          let Δ1 := μ U C - μ U1 C'
          α ^ (-Δ0) + α ^ (-Δ1) ≤ 1 ∧
          left.MeasureConquerBound sys μ α U0 C' ∧
          right.MeasureConquerBound sys μ α U1 C'
      | .carry2 _ _ _ => False
  | U, C, .branchShiftedWire rel left right =>
      let (u0, u1, u2) := carryShiftVecs sys rel
      let U0 := U ⊔ Submodule.span (ZMod 2) {u0}
      let U1 := U ⊔ Submodule.span (ZMod 2) {u0, u1, u2}
      let C1 := C.filter (· != rel)
      let Δ0 := μ U C - μ U0 C
      let Δ1 := μ U C - μ U1 C1
      α ^ (-Δ0) + α ^ (-Δ1) ≤ 1 ∧
      left.MeasureConquerBound sys μ α U0 C ∧
      right.MeasureConquerBound sys μ α U1 C1

-- clean induction/algebra
theorem measureConquer_leafCount_le {sys : ArxGf2System}
    (μ : WireSubspace sys → List CarryRel → ℝ) {α : ℝ} (hα : 1 < α)
    (U : WireSubspace sys) (C : List CarryRel) (t : AdaptiveArxTree sys)
    (hbound : t.MeasureConquerBound sys μ α U C) :
    (t.leafCount : ℝ) ≤ α ^ (μ U C) := by
  sorry

-- nontrivial
theorem exists_adaptive_xoroshiro_beats_static_polytope :
    ∃ t : AdaptiveArxTree xoroshiroSystem,
      t.Valid xoroshiroSystem
        (Submodule.span (ZMod 2)
          (xoroshiroSystem.obs.toFinset.image (seedCarryVector xoroshiroSystem) :
            Set (TraceVec xoroshiroSystem)))
        xoroshiroSystem.carries ∧
      t.leafCount < 3 ^ 3 * 2 ^ 34 := by
  sorry

-- trivial
theorem inTetrahedron_iff_stanleyReisner (u0 u1 u2 : Bool) :
    let x0 : ZMod 2 := if u0 then 1 else 0
    let x1 : ZMod 2 := if u1 then 1 else 0
    let x2 : ZMod 2 := if u2 then 1 else 0
    inTetrahedron u0 u1 u2 = true ↔ x0 * x1 = 0 ∧ x0 * x2 = 0 ∧ x1 * x2 = 0 := by
  sorry

def constraintGuessVecs {k : Nat} : List (TetrahedronConstraint k) → List (Fin k → ZMod 2)
  | [] => []
  | .full f0 f1 f2 :: rest =>
      bvToVec f0.guessMask :: bvToVec f1.guessMask :: bvToVec f2.guessMask ::
        constraintGuessVecs rest
  | .proj f0 f1 :: rest =>
      bvToVec f0.guessMask :: bvToVec f1.guessMask :: constraintGuessVecs rest

def countFull {k : Nat} (cs : List (TetrahedronConstraint k)) : Nat :=
  cs.countP fun | .full _ _ _ => true | .proj _ _ => false

def countProj {k : Nat} (cs : List (TetrahedronConstraint k)) : Nat :=
  cs.countP fun | .full _ _ _ => false | .proj _ _ => true

-- nontrivial
theorem card_satisfiesPolytope_of_linearIndependent {k : Nat}
    (cs : List (TetrahedronConstraint k))
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin (constraintGuessVecs cs).length => (constraintGuessVecs cs)[i]))
    (out : TwoOutputs) :
    Fintype.card { w : BitVec k // satisfiesPolytope cs out w = true } ≤
      4 ^ countFull cs * 3 ^ countProj cs * 2 ^ (k - 3 * countFull cs - 2 * countProj cs) := by
  sorry

def coupledChainCounts : List (Bool × Bool) → Nat × Nat
  | [] => (1, 1)
  | (p, q) :: rest =>
      let (a, b) := coupledChainCounts rest
      match p, q with
      | false, false => (a + b, a)
      | false, true  => (a, a + b)
      | true, false  => (a + b, b)
      | true, true   => (b, a + b)

-- clean induction/algebra
theorem coupledChainCounts_le_fib (obs : List (Bool × Bool)) :
    let (a, b) := coupledChainCounts obs
    a ≤ Nat.fib (obs.length + 2) ∧
    b ≤ Nat.fib (obs.length + 2) ∧
    a + b ≤ Nat.fib (obs.length + 3) := by
  sorry

def mkProjChain {k : Nat} : List (AffineBit k) → List (TetrahedronConstraint k)
  | f0 :: f1 :: rest => .proj f0 f1 :: mkProjChain (f1 :: rest)
  | _ => []

-- nontrivial
theorem card_satisfiesPolytope_projChain_le_fib {k : Nat}
    (ys : List (AffineBit k)) (hne : ys.length ≥ 1)
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin ys.length => bvToVec (ys[i].guessMask)))
    (out : TwoOutputs) :
    Fintype.card { w : BitVec k // satisfiesPolytope (mkProjChain ys) out w = true } ≤
      Nat.fib (ys.length + 2) * 2 ^ (k - ys.length) := by
  sorry

-- trivial
theorem rippleCarry2_propagate_tetrahedron (a0 b0 c0 a1 b1 : Bool) :
    let c1 := fullAdderCarry a0 b0 c0
    let c2 := fullAdderCarry a1 b1 c1
    (a1 ^^ b1) = true →
      inTetrahedron (a0 ^^ c2) (b0 ^^ c2) (c0 ^^ c2) = true := by
  sorry

-- clean induction/algebra
theorem decorationSeed_mod_pow36_depends_only_on_low_next64
    (world chunkX chunkZ : u64) :
    let s0 := xSetSeed world
    let (_, s1) := next64.run s0
    let (r1, s2) := next64.run s1
    let (_, s3) := next64.run s2
    let (r3, _) := next64.run s3
    let aLo : u64 := ((r1 >>> 32).truncate 32).zeroExtend 64 ||| 1
    let bLo : u64 := ((r3 >>> 32).truncate 32).zeroExtend 64 ||| 1
    (decorationSeed world chunkX chunkZ).setWidth 36 =
      ((16 * chunkX * aLo + 16 * chunkZ * bLo) ^^^ world).setWidth 36 := by
  sorry

def kMix2Inv   : u64 := 0x319642b2d24d8ec3

def mix64Ref (x : u64) : u64 :=
  let x := (x ^^^ (x >>> 30)) * kMix1
  let x := (x ^^^ (x >>> 27)) * kMix2
  x ^^^ (x >>> 31)

def xorshift30 (x : u64) : u64 := x ^^^ (x >>> 30)
def xorshift31 (x : u64) : u64 := x ^^^ (x >>> 31)
def unxorshift31 (z : u64) : u64 := z ^^^ (z >>> 31) ^^^ (z >>> 62)

-- trivial
theorem kMix2_mul_inv : kMix2 * kMix2Inv = 1 := by
  sorry

-- trivial
theorem unxorshift31_xorshift31 (x : u64) : unxorshift31 (xorshift31 x) = x := by
  sorry

-- trivial
theorem xorshift31_unxorshift31 (z : u64) : xorshift31 (unxorshift31 z) = z := by
  sorry

-- trivial
theorem xorshift31_upper31_eq (x2 : u64) :
    (xorshift31 x2) >>> 33 = x2 >>> 33 := by
  sorry

-- clean induction/algebra
theorem mix64_top27_collapse (x : u64) :
    let y1 := xorshift30 x
    let x2 := unxorshift31 (mix64Ref x)
    (x2 * kMix2Inv) >>> 37 = (y1 * kMix1) >>> 37 := by
  sorry

-- clean induction/algebra
theorem mix64_modular_proximity (x : u64) :
    let y1 := xorshift30 x
    let x2 := unxorshift31 (mix64Ref x)
    Int.natAbs (((x2 * kMix2Inv).toNat : Int) - ((y1 * kMix1).toNat : Int)) < 2 ^ 37 := by
  sorry

-- trivial
theorem xSetSeed_conjugation_top27 (s : u64) :
    let (lo, hi) := xSetSeed s
    let s' := s ^^^ kSilver
    (unxorshift31 lo * kMix2Inv) >>> 37 = (xorshift30 s' * kMix1) >>> 37 ∧
    (unxorshift31 hi * kMix2Inv) >>> 37 = (xorshift30 (s' + kGolden) * kMix1) >>> 37 := by
  sorry

def carryShiftSpan (sys : ArxGf2System) : WireSubspace sys :=
  Submodule.span (ZMod 2)
    { v : TraceVec sys |
      ∃ rel ∈ sys.carries,
        let (r0, r1, r2) := carryShiftVecs sys rel
        v = r0 ∨ v = r1 ∨ v = r2 }

def constraintAffineBits {k : Nat} : List (TetrahedronConstraint k) → List (AffineBit k)
  | [] => []
  | .full f0 f1 f2 :: rest => f0 :: f1 :: f2 :: constraintAffineBits rest
  | .proj f0 f1 :: rest => f0 :: f1 :: constraintAffineBits rest

-- nontrivial
theorem polytope_volume_conservation {k : Nat} (guesses : List Nat)
    (hk : guesses.length = k)
    (cs : List (TetrahedronConstraint k))
    (out : TwoOutputs)
    (hobs_indep : ∀ m : BitVec k,
      bvToVec (linCombRows m guesses) ∈
        Submodule.span (ZMod 2)
          (xoroshiroSystem.obs.toFinset.image (seedCarryVector xoroshiroSystem) :
            Set (TraceVec xoroshiroSystem)) →
      m = 0)
    (hcs_mem : ∀ f ∈ constraintAffineBits cs,
      bvToVec (affineToRowVec guesses f) ∈ carryShiftSpan xoroshiroSystem)
    (hne : ∃ w0 : BitVec k, satisfiesPolytope cs out w0 = true) :
    let V : WireSubspace xoroshiroSystem :=
      Submodule.span (ZMod 2)
        ((xoroshiroSystem.obs.toFinset.image (seedCarryVector xoroshiroSystem) ∪
          guesses.toFinset.image (seedCarryVector xoroshiroSystem)) :
            Set (TraceVec xoroshiroSystem))
    let r : Nat := Module.finrank (ZMod 2) ↥(V ⊓ carryShiftSpan xoroshiroSystem)
    2 ^ (k - r) ≤
      Fintype.card { w : BitVec k // satisfiesPolytope cs out w = true } := by
  sorry

def splitWorldSeed (k hBits lBits : Nat) (lowBits : u64)
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) : u64 :=
  (lowBits &&& ((1#64 <<< (5 + k)) - 1#64)) |||
  (BitVec.ofNat 64 l.val <<< (5 + k)) |||
  (BitVec.ofNat 64 h.val <<< (5 + k + lBits))

def decorationSeedBitMatrix (k hBits lBits j : Nat) (lowBits chunkX chunkZ : u64) :
    Matrix (Fin (2 ^ hBits)) (Fin (2 ^ lBits)) ℝ :=
  fun h l =>
    if (decorationSeed (splitWorldSeed k hBits lBits lowBits h l) chunkX chunkZ).getLsbD j
    then 1 else 0

noncomputable def approxRank {M N : Nat} (A : Matrix (Fin M) (Fin N) ℝ) (ε : ℝ) : Nat :=
  sInf { r : Nat | ∃ B : Matrix (Fin M) (Fin N) ℝ, B.rank ≤ r ∧ ∀ i j, |A i j - B i j| ≤ ε }

-- open problem
theorem splitState_approxRank_barrier_conjecture
    (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64) :
    (min (2 ^ hBits) (2 ^ lBits) : ℝ) ^ ((1 : ℝ) / 4) ≤
      (approxRank (decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ) (1 / 3) : ℝ) := by
  sorry
