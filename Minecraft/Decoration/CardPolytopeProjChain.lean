import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Minecraft.Xoroshiro.StateRecovery.Tetrahedron

def coupledChainCounts : List (Bool × Bool) → Nat × Nat
  | [] => (1, 1)
  | (p, q) :: rest =>
      let (a, b) := coupledChainCounts rest
      match p, q with
      | false, false => (a + b, a)
      | false, true  => (a, a + b)
      | true, false  => (a + b, b)
      | true, true   => (b, a + b)

def mkProjChain {k : Nat} : List (AffineBit k) → List (TetrahedronConstraint k)
  | f0 :: f1 :: rest => .proj f0 f1 :: mkProjChain (f1 :: rest)
  | _ => []

theorem card_satisfiesPolytope_projChain_le_fib {k : Nat}
    (ys : List (AffineBit k)) (hne : ys.length ≥ 1)
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin ys.length => bvToVec (ys[i].guessMask)))
    (out : TwoOutputs) :
    Fintype.card { w : BitVec k // satisfiesPolytope (mkProjChain ys) out w = true } ≤
      Nat.fib (ys.length + 2) * 2 ^ (k - ys.length) := by
  sorry
