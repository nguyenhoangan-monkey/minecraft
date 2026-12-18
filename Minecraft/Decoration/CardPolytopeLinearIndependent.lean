import Mathlib.Data.BitVec
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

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

theorem card_satisfiesPolytope_of_linearIndependent {k : Nat}
    (cs : List (TetrahedronConstraint k))
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin (constraintGuessVecs cs).length => (constraintGuessVecs cs)[i]))
    (out : TwoOutputs) :
    Fintype.card { w : BitVec k // satisfiesPolytope cs out w = true } ≤
      4 ^ countFull cs * 3 ^ countProj cs * 2 ^ (k - 3 * countFull cs - 2 * countProj cs) := by
  sorry
