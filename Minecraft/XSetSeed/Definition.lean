module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.FinEnum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Cslib.Crypto.Primitives.PRG.Basic

public import Minecraft.Reference
public import Minecraft.Reconstructor

open Cslib.Crypto.PRG
open Cslib.Probability.PMF
open scoped NNReal

@[expose] public section

/-!
# XSetSeed Linear-Constraint Inversion: Core Definitions

Formalizes the Minecraft Xoroshiro128++ `xSetSeed` bounty problem:
given a 64 × 128 binary constraint matrix `M` over GF(2) and a 64-bit `target`,
recover all 64-bit seeds `s` satisfying `M @ xSetSeed(s) = target (mod 2)`.
-/

/-- 128 × 64 binary matrix represented as 128 rows of 64-bit words, matching the bounty format. -/
abbrev Mat64x128 := Fin 128 → u64

/-- 64 × 64 binary matrix represented as 64 rows of 64-bit words. -/
abbrev Mat64x64 := Fin 64 → u64

/--
Evaluate `A @ x (mod 2)` where row `0` multiplies the MSB of `x` (`bit 63`)
and row `63` multiplies the LSB of `x` (`bit 0`).
-/
def applyMat64 (A : Mat64x64) (x : u64) : u64 :=
  (List.finRange 64).foldl
    (fun acc i => if x.getLsbD (63 - i.val) then acc ^^^ A i else acc) 0

def matLo (M : Mat64x128) : Mat64x64 := fun i => M ⟨i.val, by omega⟩
def matHi (M : Mat64x128) : Mat64x64 := fun i => M ⟨i.val + 64, by omega⟩

/--
Evaluate `M @ {lo, hi} (mod 2)` matching the bounty specification:
row `0` is the MSB of `lo`, row `64` is the MSB of `hi`.
-/
def applyMat (M : Mat64x128) (st : u64 × u64) : u64 :=
  applyMat64 (matLo M) st.1 ^^^ applyMat64 (matHi M) st.2

/-- The `j`-th output-bit linear functional of `M` as a vector in `GF(2)^128`. -/
def matRowVec (M : Mat64x128) (j : Fin 64) : Fin 128 → ZMod 2 :=
  fun i => if (M i).getLsbD j.val then 1 else 0

/-- The `j`-th output-bit linear functional of `A` as a vector in `GF(2)^64`. -/
def mat64RowVec (A : Mat64x64) (j : Fin 64) : Fin 64 → ZMod 2 :=
  fun i => if (A i).getLsbD j.val then 1 else 0

/-- Row space of `M` inside `GF(2)^128`: all output parities directly determined by `target`. -/
def rowSpace (M : Mat64x128) : Submodule (ZMod 2) (Fin 128 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (matRowVec M))

noncomputable def matRank (M : Mat64x128) : Nat :=
  Module.finrank (ZMod 2) (rowSpace M)

noncomputable def mat64Rank (A : Mat64x64) : Nat :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (mat64RowVec A)))

/-- `A ∈ GL₆₄(GF(2))`: invertible 64 × 64 binary matrix. -/
def IsInvertible64 (A : Mat64x64) : Prop :=
  mat64Rank A = 64

/-- Pack `(lo, hi)` into `GF(2)^128` in MSB-first order matching `applyMat`. -/
def stateToVec128 (st : u64 × u64) : Fin 128 → ZMod 2 :=
  fun i =>
    if i.val < 64 then
      if st.1.getLsbD (63 - i.val) then 1 else 0
    else
      if st.2.getLsbD (127 - i.val) then 1 else 0

/-- Inner product of a linear functional `w ∈ GF(2)^128` with a 128-bit state. -/
def evalFunctional (w : Fin 128 → ZMod 2) (st : u64 × u64) : ZMod 2 :=
  ∑ i : Fin 128, w i * stateToVec128 st i

/-! ### Forward maps and round-reduced variants -/

def l30 (x : u64) : u64 := x ^^^ (x >>> 30)
def l27 (x : u64) : u64 := x ^^^ (x >>> 27)
def l31 (x : u64) : u64 := x ^^^ (x >>> 31)

/-- Full bounty forward map: `s ↦ M @ xSetSeed(s) (mod 2)`. -/
def xSetSeedProj (M : Mat64x128) (s : u64) : u64 :=
  applyMat M (xSetSeed s)

/-- 0-round stripped `xSetSeed` (no multiplications; only `s + kGolden` and `l30`). -/
def xSetSeed0 (s : u64) : u64 × u64 :=
  let s' := s ^^^ kSilver
  (l30 s', l30 (s' + kGolden))

def xSetSeed0Proj (M : Mat64x128) (s : u64) : u64 :=
  applyMat M (xSetSeed0 s)

/-- Stage-1 `mix64` (1 multiplication, dropping `kMix2` and `l31`). -/
def mix64Stage1 (x : u64) : u64 :=
  l30 x * kMix1

/-- 1-round reduced `xSetSeed`. -/
def xSetSeed1 (s : u64) : u64 × u64 :=
  let s' := s ^^^ kSilver
  (mix64Stage1 s', mix64Stage1 (s' + kGolden))

def xSetSeed1Proj (M : Mat64x128) (s : u64) : u64 :=
  applyMat M (xSetSeed1 s)

/-- 2-multiply core of `mix64` with the final GF(2)-linear `l31` peeled off. -/
def mix64Core (x : u64) : u64 :=
  l27 (mix64Stage1 x) * kMix2

/-- Canonical full-rank hard core: `mix64Core s ⊕ A · mix64Core (s + kGolden)`. -/
def canonicalXSetSeed (A : Mat64x64) (s : u64) : u64 :=
  mix64Core s ^^^ applyMat64 A (mix64Core (s + kGolden))

/-- Canonical 1-round hard core: `mix64Stage1 s ⊕ A · mix64Stage1 (s + kGolden)`. -/
def canonicalXSetSeed1 (A : Mat64x64) (s : u64) : u64 :=
  mix64Stage1 s ^^^ applyMat64 A (mix64Stage1 (s + kGolden))

/-! ### Cryptographic PRG interface (CSlib) -/

abbrev DecoderXSetSeed := DecoderClass u64 u64

/-- `xSetSeed` is directly a length-doubling PRG (`64 → 128` bits). -/
def xSetSeedGen : Generator u64 (u64 × u64) := ⟨xSetSeed⟩

/--
Single-shot distinguishing adversary backed by a `decode` for `M @ xSetSeed(s)`:
sample a uniform guess index `g : Fin N`, decode from `M @ out`, and test `xSetSeed s == out`.
-/
noncomputable def singleGuessXSetSeedAdversary
    {N : Nat} [NeZero N]
    (M : Mat64x128)
    (decode : u64 → Fin N → u64) : Adversary (u64 × u64) :=
  fun out =>
    (uniformOfFintype (Fin N)).map fun g =>
      decide (xSetSeed (decode (applyMat M out) g) = out)

def SingleShotAdmissibleXSetSeed
    (Fast : DecoderXSetSeed)
    (M : Mat64x128) : Adversary (u64 × u64) → Prop :=
  fun adv => ∃ (N : Nat) (_ : NeZero N) (decode : u64 → Fin N → u64),
    Fast N decode ∧ adv = singleGuessXSetSeedAdversary M decode

end
