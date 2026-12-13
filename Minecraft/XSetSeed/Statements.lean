module

public import Minecraft.XSetSeed.Definition
public import Minecraft.XSetSeed.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open NNReal

@[expose] public section

/-!
# XSetSeed Linear-Constraint Conjectures

Mirroring `Minecraft.Xoroshiro.StateRecovery.Statements`, this file states a
structured ladder of conjectures for recovering all 64-bit seeds `s` satisfying
`M @ xSetSeed(s) = target (mod 2)`:

- **X1a–X1c (Foundations & Calibration):** Free algebraic reductions (`l31` absorption,
  rank-deficiency `2^r` solver, reduction to canonical `A ∈ GL₆₄(GF(2))`), the direct
  CSlib PRG security bridge, and the 0-round `2^33` Meet-in-the-Middle baseline.
- **X2 (Anti-Cheat Cost Class):** Concrete space-time decoder class bounding both
  per-query gates and table memory (24 GB cap).
- **X3a–X3d (Cryptanalytic Attack Avenues):** 1-round sub-`2^64` testbed, Grassmann
  `(64 + r)`-dimensional subspace decoupling / integral invariants, exact carry-polytope
  relaxation, and amortized GPU block evaluation.
- **John Seed Theorems:** Universal sub-`2^64` recovery (and concrete `2^63` / `2^56` / `2^48`
  milestones) together with their CSlib PRG-insecurity consequences.
-/

/-! ### 1. Foundations, Free Reductions & Calibration -/

/--
Any `BoundedReconstructor (xSetSeedProj M) Fast N` yields a complete enumerator of
**all** matching 64-bit seeds (whether 0, 1, or multiple solutions exist).
-/
def ConjectureX1a_CompleteEnumeration : Prop :=
  ∀ (M : Mat64x128) (Fast : DecoderXSetSeed) (N : Nat)
    (R : BoundedReconstructor (xSetSeedProj M) Fast N) (t : u64),
    ∀ s : u64, xSetSeedProj M s = t →
      s ∈ (Finset.univ : Finset (Fin N)).image (R.reconstruct t)

/--
Free algebraic reductions on `xSetSeedProj M`:
1. Peeling `s ^^^ kSilver` and the final linear `l31`: for every `M`, there is an absorbed
   matrix `M'` such that `xSetSeedProj M s = applyMat M' (mix64Core (s ^^^ kSilver), mix64Core ((s ^^^ kSilver) + kGolden))`.
2. Rank-deficiency calibration: whenever `matRank M = 64` and `r = min (mat64Rank (matLo M)) (mat64Rank (matHi M))`,
   an `mix64⁻¹`-based reconstructor solves `xSetSeedProj M` in at most `2^r` guesses.
3. Canonical hard-core reduction: whenever both halves are invertible (`IsInvertible64 (matLo M)`
   and `IsInvertible64 (matHi M)`), solving `xSetSeedProj M` reduces with zero extra guesses
   to solving `canonicalXSetSeed A` for some `A ∈ GL₆₄(GF(2))`.
-/
def ConjectureX1a_CanonicalReduction (Fast : DecoderXSetSeed) : Prop :=
  (∀ M : Mat64x128, ∃ M' : Mat64x128, ∀ s : u64,
    let s' := s ^^^ kSilver
    xSetSeedProj M s = applyMat M' (mix64Core s', mix64Core (s' + kGolden))) ∧
  (∀ M : Mat64x128, matRank M = 64 →
    HaveToGuessXTimes (xSetSeedProj M) Fast (2 ^ min (mat64Rank (matLo M)) (mat64Rank (matHi M)))) ∧
  (∀ M : Mat64x128, IsInvertible64 (matLo M) → IsInvertible64 (matHi M) →
    ∃ A : Mat64x64, IsInvertible64 A ∧
      ∀ N : Nat,
        HaveToGuessXTimes (canonicalXSetSeed A) Fast N →
        HaveToGuessXTimes (xSetSeedProj M) Fast N)

/--
Civilian ↔ Military CSlib PRG bridge for `xSetSeedGen`:
Because `xSetSeed : u64 → u64 × u64` already doubles 64 bits to 128 bits,
any `N`-guess solver for `xSetSeedProj M` with `N < 2^64` immediately breaks
`xSetSeedGen.Secure` against `SingleShotAdmissibleXSetSeed Fast M` for every
`ε < N⁻¹ - (2^64)⁻¹` (sharp down to `N = 2^64 - 1`).
-/
def ConjectureX1b_PRGBridge (Fast : DecoderXSetSeed) : Prop :=
  ∀ (M : Mat64x128) (N : Nat) [NeZero N],
    HaveToGuessXTimes (xSetSeedProj M) Fast N →
    ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ xSetSeedGen.Secure (SingleShotAdmissibleXSetSeed Fast M) ε

/--
0-round stripped Meet-in-the-Middle calibration:
Without the multiplications `kMix1, kMix2`, splitting `s` at bit 32 and guessing the single
carry bit `c₃₂` of `s + kGolden` solves `xSetSeed0Proj M` for *every* matrix `M` in at most
`2^33` guesses (with a `2^32`-entry table, or `2^(max b (64 - b) + 1)` with a `2^(min b (64 - b))` table).
-/
def ConjectureX1c_ZeroRoundMitM (FastST : SpaceTimeDecoderClass) (maxGates : Nat) : Prop :=
  ∀ (b : Nat), b ≤ 64 →
    ∀ (M : Mat64x128),
      HaveToGuessXTimes (xSetSeed0Proj M)
        (FastST maxGates (2 ^ min b (64 - b)))
        (2 ^ (max b (64 - b) + 1))

/-! ### 2. Anti-Cheat Space-Time Cost Class -/

/--
Concrete anti-cheat cost class capping both per-query gate cost and precomputed table size
(matching the bounty's 24 GB RAM/VRAM limit and preventing `2^64` table smuggling).
-/
def ConjectureX2_ConcreteSpaceTimeClass
    (ConcreteST : SpaceTimeDecoderClass) (maxGates maxTableEntries : Nat) : Prop :=
  AllowsRawSeedEnum (ConcreteST maxGates maxTableEntries) ∧
  ∀ (N : Nat) (spec : SpaceTimeSpec N),
    spec.gateCost ≤ maxGates →
    spec.tableSize ≤ maxTableEntries →
    ConcreteST maxGates maxTableEntries N spec.eval

/-! ### 3. Cryptanalytic Attack Avenues -/

/--
1-round reduced testbed (keep `kMix1`, drop `kMix2` and `l31`):
Isolates the core obstacle of decoupling modular carries of `* kMix1` through an arbitrary
invertible GF(2) matrix `A`.
-/
def ConjectureX3a_OneRoundSub64
    (FastST : SpaceTimeDecoderClass) (maxGates maxTableEntries : Nat) : Prop :=
  ∃ N : Nat, 0 < N ∧ N < 2 ^ 64 ∧
    ∀ A : Mat64x64, IsInvertible64 A →
      HaveToGuessXTimes (canonicalXSetSeed1 A) (FastST maxGates maxTableEntries) N

/--
Grassmann `(64 + r)`-dimensional subspace decoupling:
If a `(64 + r)`-dimensional subspace `W ⊆ GF(2)^128` (`r ≥ 1`) decouples on a coset
`s₀ ⊕ U ⊕ V` (with `|U| = |V| = 2^d`), then by Grassmann's dimension formula
`dim (rowSpace M ∩ W) ≥ r` for *every* full-rank `M`, yielding `r` target-derived
MitM matching equations simultaneously for all matrices `M`.
-/
def ConjectureX3b_GrassmannDecoupling (r d : Nat) : Prop :=
  1 ≤ r ∧ 2 ≤ d ∧
  ∃ (W : Submodule (ZMod 2) (Fin 128 → ZMod 2)) (s₀ : u64) (U V : Finset u64),
    Module.finrank (ZMod 2) W ≥ 64 + r ∧
    U.card = 2 ^ d ∧ V.card = 2 ^ d ∧
    (∀ w ∈ W, DecouplesOnCoset w s₀ U V)

/--
Grassmann `(64 + r)`-dimensional cube-sum (integral) invariant:
Every linear functional in a `(64 + r)`-dimensional subspace `W ⊆ GF(2)^128` has a
constant XOR sum over a `d`-dimensional cube (`d < 64`), forcing `r` exact integral
equations in `rowSpace M ∩ W` for every full-rank `M`.
-/
def ConjectureX3b_GrassmannIntegral (r d : Nat) : Prop :=
  1 ≤ r ∧ d < 64 ∧
  ∃ (W : Submodule (ZMod 2) (Fin 128 → ZMod 2)) (basis : Fin d → u64) (c : (Fin 128 → ZMod 2) → ZMod 2),
    Module.finrank (ZMod 2) W ≥ 64 + r ∧
    (∀ w ∈ W, CubeSumConstant w basis (c w))

/--
Exact carry-polytope / witness-pruning hook for `canonicalXSetSeed A`
(direct analog of `Conjecture4b_FastTetraUnranker` in `StateRecovery`):
there is a `k`-bit witness map `witness : u64 → BitVec k`, a sound reconstructor,
and a fast `VerifiedXSetSeedUnranker` whose filtered candidate volume is `N < 2^64`.
-/
def ConjectureX3c_FastCarryUnranker
    (UFast : XSetSeedUnrankerClass) (A : Mat64x64) (N : Nat) : Prop :=
  0 < N ∧ N < 2 ^ 64 ∧
  ∃ (k : Nat) (R : BitReconstructor (canonicalXSetSeed A) k)
    (U : VerifiedXSetSeedUnranker (canonicalXSetSeed A) R.witness N),
    UFast N k U.unrank

/--
Amortized GPU block speedup (actionable even if worst-case query count remains `2^64`):
on carry-isolated blocks of size `B = 2^d` (`d ≥ 4`), evaluating `xSetSeedProj M` across
all `B` seeds requires strictly fewer than `2 * B` full 64-bit multiplications
(beating naive `2` per seed, or `< B` to beat the `s ↦ s + kGolden` chain baseline).
-/
def ConjectureX3d_AmortizedBlockSpeedup (d : Nat) : Prop :=
  4 ≤ d ∧
  ∀ M : Mat64x128,
    ∃ spec : BlockEvalSpec M (2 ^ d),
      spec.mul64Ops < 2 ^ d

/-! ### 4. John Seed Theorems -/

/--
General form for any certified worst-case bound `N < 2^64` across all canonical
invertible matrices `A ∈ GL₆₄(GF(2))` (and hence all full-rank `M : Mat64x128`),
paired with the CSlib PRG-insecurity corollary.
-/
def JohnSeedTheorem_XSetSeed_Tight
    (FastST : SpaceTimeDecoderClass) (maxGates maxTableEntries N : Nat) : Prop :=
  0 < N ∧ N < 2 ^ 64 ∧
  (∀ M : Mat64x128, matRank M = 64 →
    HaveToGuessXTimes (xSetSeedProj M) (FastST maxGates maxTableEntries) N) ∧
  (∀ M : Mat64x128, matRank M = 64 →
    ∀ ε : ℝ≥0, (ε : ℝ) < (N : ℝ)⁻¹ - ((2 ^ 64 : Nat) : ℝ)⁻¹ →
      ¬ xSetSeedGen.Secure
          (SingleShotAdmissibleXSetSeed (FastST maxGates maxTableEntries) M) ε)

def JohnSeedTheorem_XSetSeed_Sub2pow64
    (FastST : SpaceTimeDecoderClass) (maxGates maxTableEntries : Nat) : Prop :=
  ∃ N : Nat, JohnSeedTheorem_XSetSeed_Tight FastST maxGates maxTableEntries N

def JohnSeedTheorem_XSetSeed_2pow63
    (FastST : SpaceTimeDecoderClass) (maxGates maxTableEntries : Nat) : Prop :=
  JohnSeedTheorem_XSetSeed_Tight FastST maxGates maxTableEntries (2 ^ 63)

def JohnSeedTheorem_XSetSeed_2pow56
    (FastST : SpaceTimeDecoderClass) (maxGates maxTableEntries : Nat) : Prop :=
  JohnSeedTheorem_XSetSeed_Tight FastST maxGates maxTableEntries (2 ^ 56)

def JohnSeedTheorem_XSetSeed_2pow48
    (FastST : SpaceTimeDecoderClass) (maxGates maxTableEntries : Nat) : Prop :=
  JohnSeedTheorem_XSetSeed_Tight FastST maxGates maxTableEntries (2 ^ 48)

end
