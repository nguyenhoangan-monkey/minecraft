module

-- Inversion of `f : In → Out` over an arbitrary guess space `Guess`
public structure Reconstructor {In Out : Type} (f : In → Out) (Guess : Type) where
  reconstruct : Out → Guess → In
  witness     : In → Guess
  complete    : ∀ x : In, reconstruct (f x) (witness x) = x

-- Fixed `k`-bit guessing space (`2^k` candidates)
public abbrev BitReconstructor {In Out : Type} (f : In → Out) (k : Nat) :=
  Reconstructor f (BitVec k)


-- Structural search tree? AI generated?
public inductive SearchTree (α : Type) where
  | prune
  | emit   (vals : List α)
  | branch (children : List (SearchTree α))

@[expose] public def SearchTree.results : SearchTree α → List α
  | .prune     => []
  | .emit vs   => vs
  | .branch cs => cs.flatMap SearchTree.results

@[expose] public def SearchTree.nodes : SearchTree α → Nat
  | .prune     => 1
  | .emit vs   => 1 + vs.length
  | .branch cs => 1 + (cs.map SearchTree.nodes).sum

public structure TreeReconstructor {In Out : Type} (f : In → Out) where
  search   : Out → SearchTree In
  complete : ∀ x : In, x ∈ (search (f x)).results
