module

public import Mathlib.Data.Finset.Card
public import Minecraft.XSetSeed.Definition

@[expose] public section

/-!
# XSetSeed Solver & Anti-Cheat Cost Models

Defines:
1. Space-time (MitM / lookup-table) decoder classes capping both per-query gate cost
   and precomputed table size (modeling the bounty's 24 GB RAM/VRAM budget).
2. Unranker & carry-polytope abstractions mirroring `Minecraft.Xoroshiro.StateRecovery.Model`.
3. Subspace decoupling (Grassmann MitM) and amortized block evaluation abstractions.
-/

/--
Two-phase space-time solver specification for a fixed constraint matrix:
- `tableSize`: number of precomputed entries stored in RAM/VRAM (`≤ maxTableEntries`).
- `onlineQueries`: number of online candidate evaluations (`≤ N - tableSize`).
- `gateCost`: per-query circuit cost (preventing search from being smuggled into `O(1)`).
-/
structure SpaceTimeSpec (N : Nat) where
  eval          : u64 → Fin N → u64
  tableSize     : Nat
  onlineQueries : Nat
  gateCost      : Nat
  work_le       : tableSize + onlineQueries ≤ N

/--
Abstract space-time decoder class parameterized by a gate bound and a table-size cap
(for instance, `maxTableEntries ≤ 2^31` for the bounty's 24 GB limit).
-/
abbrev SpaceTimeDecoderClass :=
  Nat → Nat → DecoderXSetSeed

/--
Sanity check analogous to `AllowsRawUnrank`: enumerating raw 64-bit seeds with zero
table memory must be admissible in any valid cost class.
-/
def AllowsRawSeedEnum (Fast : DecoderXSetSeed) : Prop :=
  Fast (2 ^ 64) (fun _ g => BitVec.ofFin g)

/--
Verified unranker for an `xSetSeed` witness map `witness : u64 → BitVec k`.
Every valid seed's witness satisfies `valid (f s) (witness s)` and is hit by `unrank`.
-/
structure VerifiedXSetSeedUnranker {k : Nat} (f : u64 → u64)
    (witness : u64 → BitVec k) (N : Nat) where
  valid         : u64 → BitVec k → Prop
  unrank        : u64 → Fin N → BitVec k
  witness_valid : ∀ s : u64, valid (f s) (witness s)
  unrank_surj   : ∀ (t : u64) (w : BitVec k),
                    valid t w → ∃ g : Fin N, unrank t g = w

abbrev XSetSeedUnrankerClass := ∀ (N k : Nat), (u64 → Fin N → BitVec k) → Prop

def AllowsRawXSetSeedUnrank (UFast : XSetSeedUnrankerClass) : Prop :=
  ∀ (k : Nat), UFast (2 ^ k) k (fun _ g => BitVec.ofFin g)

/--
Second-order differential decoupling of a linear functional `w ∈ GF(2)^128` on `xSetSeed`
over a coset `s₀ ⊕ U ⊕ V`:
`w(xSetSeed(s₀ ⊕ u ⊕ v)) = w(xSetSeed(s₀ ⊕ u)) + w(xSetSeed(s₀ ⊕ v)) + w(xSetSeed(s₀))`.
-/
def DecouplesOnCoset (w : Fin 128 → ZMod 2) (s₀ : u64) (U V : Finset u64) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V,
    evalFunctional w (xSetSeed (s₀ ^^^ u ^^^ v)) =
      evalFunctional w (xSetSeed (s₀ ^^^ u)) +
      evalFunctional w (xSetSeed (s₀ ^^^ v)) +
      evalFunctional w (xSetSeed s₀)

/--
Exact cube-sum (higher-order differential / integral) invariance of a linear functional
`w ∈ GF(2)^128` over a `d`-bit affine cube `s₀ ⊕ span(basis)`:
the XOR sum over all `2^d` cube points is constant (independent of `s₀`).
-/
def CubeSumConstant {d : Nat} (w : Fin 128 → ZMod 2) (basis : Fin d → u64) (c : ZMod 2) : Prop :=
  ∀ s₀ : u64,
    (∑ mask : Fin d → Bool,
      evalFunctional w (xSetSeed (s₀ ^^^
        (List.finRange d).foldl (fun acc i => if mask i then acc ^^^ basis i else acc) 0))) = c

/--
Concrete arithmetic operation count for evaluating `xSetSeedProj M` across a block of `B` seeds,
used to formalize amortized GPU speedups strictly below the baseline's 1 `mix64` + 1 matvec per seed.
-/
structure BlockEvalSpec (M : Mat64x128) (B : Nat) where
  blockSeeds : u64 → Fin B → u64
  evalBlock  : u64 → Fin B → u64
  sound      : ∀ base i, evalBlock base i = xSetSeedProj M (blockSeeds base i)
  mul64Ops   : Nat
  matVecOps  : Nat

end
