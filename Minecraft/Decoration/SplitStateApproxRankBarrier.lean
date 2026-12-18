import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.BitVec
import Mathlib.LinearAlgebra.Matrix.Rank
import Minecraft.Decoration.SeedSpace
import Minecraft.Reference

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
