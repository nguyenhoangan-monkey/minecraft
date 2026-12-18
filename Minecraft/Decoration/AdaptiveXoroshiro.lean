import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Minecraft.Xoroshiro.StateRecovery.Model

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

theorem exists_adaptive_xoroshiro_beats_static_polytope :
    ∃ t : AdaptiveArxTree xoroshiroSystem,
      t.Valid xoroshiroSystem
        (Submodule.span (ZMod 2)
          (xoroshiroSystem.obs.toFinset.image (seedCarryVector xoroshiroSystem) :
            Set (TraceVec xoroshiroSystem)))
        xoroshiroSystem.carries ∧
      t.leafCount < 3 ^ 3 * 2 ^ 34 := by
  sorry
