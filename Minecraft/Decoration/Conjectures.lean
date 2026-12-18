module

public import Minecraft.Decoration.SplitStateApproxRankBarrier
public import Minecraft.Decoration.ColumnGram

/-- **Rectangle quasi-randomness of a decoration-seed bit (open).** The sign matrix of bit `j`
has at most `7 m n (m + n)` signed rectangles, about seven times the count for a uniformly random
sign matrix. Computed instances give ratios between `0.99` and `1.02` of the random value, but no
proof is known: a structural argument would need a quasi-randomness theorem for the mix64-seeded
xoroshiro128++ output, and a computational one would have to visit all `2 ^ 64` world seeds. -/
public theorem decorationSeedBitMatrix_columnGram_bound
    (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64) :
    (∑ l, ∑ l', (∑ h, (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l - 1) *
        (2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l' - 1)) ^ 2) ≤
      7 * (2 : ℝ) ^ hBits * (2 : ℝ) ^ lBits * ((2 : ℝ) ^ hBits + (2 : ℝ) ^ lBits) := by
  sorry

/-- The split-state approximate-rank barrier, conditional on the rectangle bound above: every
matrix within `1/3` of the bit-`j` matrix has rank at least `min(2^hBits, 2^lBits)^(1/4)`. -/
public theorem splitState_approxRank_barrier_conjecture
    (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64) :
    (min (2 ^ hBits) (2 ^ lBits) : ℝ) ^ ((1 : ℝ) / 4) ≤
      (approxRank (decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ) (1 / 3) : ℝ) := by
  have h256 : ∀ b, 8 ≤ b → 256 ≤ 2 ^ b := fun b hb =>
    (Nat.pow_le_pow_right (by norm_num) hb : 2 ^ 8 ≤ 2 ^ b)
  have hT := decorationSeedBitMatrix_columnGram_bound k lowBits chunkX chunkZ hk hBits lBits
    hsplit hh hl j hj_lo hj_hi
  have := min_rpow_quarter_le_approxRank_of_rectangle_bound (h256 hBits hh) (h256 lBits hl) _
    (decorationSeedBitMatrix_eq_zero_or_one k hBits lBits j lowBits chunkX chunkZ)
    (by push_cast; exact hT)
  push_cast at this
  exact this
