import Mathlib.Data.BitVec
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Minecraft.Xoroshiro.StateRecovery.Model
import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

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
