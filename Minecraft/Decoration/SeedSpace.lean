module

import Mathlib.Data.BitVec
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

public import Minecraft.Reference

-- same as `x | 1LL`: force the low bit on, so the multiplier is odd
theorem odd_or_one (x : u64) : Odd (x ||| 1).toNat := by
  simp [Nat.odd_iff, BitVec.toNat_or]

-- drop the decorationSeed wrapper; only the odd pair `a, b` matters
theorem remove_rng (world chunkX chunkZ : u64) :
    ∃ a b : u64, Odd a.toNat ∧ Odd b.toNat ∧
      decorationSeed world chunkX chunkZ = (16 * chunkX * a + 16 * chunkZ * b) ^^^ world := by
  let s0 := xSetSeed world
  let x1 := (nextLongJ s0).1
  let s1 := (nextLongJ s0).2
  let x2 := (nextLongJ s1).1
  exact ⟨x1 ||| 1, x2 ||| 1, odd_or_one x1, odd_or_one x2, rfl⟩

-- Lean will not see through `ctz` on its own, so say it outright:
-- every `u64` with at least `k` trailing zeros is divisible by `2 ^ k`
theorem u64_divisible_by_pow2_of_ctz {x : u64} {k : Nat}
    (hk : k ≤ x.ctz.toNat) : 2 ^ k ∣ x.toNat := by
  rw [Nat.dvd_iff_mod_eq_zero, ← BitVec.toNat_setWidth]
  suffices x.setWidth k = 0 by simp [this]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  exact BitVec.getLsbD_false_of_lt_ctz (by omega)


theorem odd_u64_decomp {a : u64} (ha : Odd a.toNat) :
    ∃ r : u64, a = 2 * r + 1 := by
  rcases ha with ⟨r, hr⟩
  use BitVec.ofNat 64 r
  rw [(BitVec.toNat_eq_nat.mp hr).2, BitVec.ofNat_add, BitVec.ofNat_mul]
  rfl

-- `32 * x` vanishes on the low `k + 5` bits whenever `2 ^ k ∣ x.toNat` and `k ≤ 59`
theorem setWidth_32_mul_shiftLeft_eq_zero (x : u64) (k : Nat) :
    (32 * (x <<< k)).setWidth (k + 5) = 0 := by
  have hmul : (32 : u64) * (x <<< k) = (x <<< k) <<< 5 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq, mul_comm]
  rw [hmul, ← BitVec.shiftLeft_add]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem shiftLeft_ushiftRight_of_dvd {x : u64} {k : Nat}
    (hdiv : 2 ^ k ∣ x.toNat) : (x >>> k) <<< k = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel hdiv, Nat.mod_eq_of_lt x.isLt]


/--
This is the 2-adic step: strip the odd factor.
Roughly speaking this is the only algebra where `+`, `-`, `*` and the
bitwise ops `^^^`, `&&&`, `|||` act as one kind of operation (T-functions),
shifting the information up.

The invariant we care about is the *1-Lipschitz (congruence-preservation)*
property. Anything `decorationSeed` does keeps a shared factor of `2^k`.
Sound familiar... if `chunkX` and `chunkZ` share `2^k`, the search drops by `2^k`.

Why strip the odd factor? A 2-adic number splits in two: the `2^k`, and
everything before it.

00001001010101010010101011000000000
0000100101010101001010101|000000000
100101010101001010101 with 1 in the middle, and 9 zeros
2-adic: 100101010101001010101 with 9 zeros

Notice how we omitted the 1. The 1 is a barrier, so the number is an odd
multiplier times an exponent.
-/
theorem strip_odd (x a : u64) {k : Nat}
    (hk : k ≤ 59) (ha : Odd a.toNat) :
    (16 * (x <<< k) * a).setWidth (k + 5) = (16 * (x <<< k)).setWidth (k + 5) := by
  obtain ⟨r, rfl⟩ := odd_u64_decomp ha
  have hle : k + 5 ≤ 64 := by omega
  have hsplit : 16 * (x <<< k) * (2 * r + 1) = 32 * (x <<< k) * r + 16 * (x <<< k) := by ring
  rw [hsplit, BitVec.setWidth_add _ _ hle, BitVec.setWidth_mul _ _ hle,
    setWidth_32_mul_shiftLeft_eq_zero]
  simp


theorem two_adic_truncate (chunkX chunkZ a b : u64) {k : Nat}
    (hk : k ≤ 59) (ha : Odd a.toNat) (hb : Odd b.toNat) :
    (16 * (chunkX <<< k) * a + 16 * (chunkZ <<< k) * b).setWidth (k + 5) =
      (16 * (chunkX <<< k) + 16 * (chunkZ <<< k)).setWidth (k + 5) := by
  have hle : k + 5 ≤ 64 := by omega
  rw [BitVec.setWidth_add (16 * (chunkX <<< k) * a) (16 * (chunkZ <<< k) * b) hle,
    BitVec.setWidth_add (16 * (chunkX <<< k)) (16 * (chunkZ <<< k)) hle,
    strip_odd chunkX a hk ha, strip_odd chunkZ b hk hb]

/--
Whenever chunkX and chunkZ are both divisible by 2^k, you can directly recover
k bits of world (bits 5 through k + 4) from the public decorationSeed (D) and
mask = 16 * chunkX + 16 * chunkZ.

The theory behind it is, once again, 2-adic analysis and T-functions.
-/
theorem lipschitz_bit_recovery (world chunkX chunkZ : u64) {k : Nat}
    (hk : k ≤ 59) (hx : 2 ^ k ∣ chunkX.toNat) (hz : 2 ^ k ∣ chunkZ.toNat) :
    let D := decorationSeed world chunkX chunkZ
    let mask := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2 ^ k = ((D ^^^ mask) >>> 5).toNat % 2 ^ k := by
  intro D mask
  obtain ⟨a, b, ha, hb, hD⟩ := remove_rng world chunkX chunkZ

  -- confirmation of our truncation by k + 5 works
  have htruncate := by
    have h := two_adic_truncate (chunkX >>> k) (chunkZ >>> k) a b hk ha hb
    rwa [shiftLeft_ushiftRight_of_dvd hx, shiftLeft_ushiftRight_of_dvd hz] at h

  -- Linearize `decorationSeed` on the low `k + 5` bits
  have hlinearize :
      D.setWidth (k + 5) = mask.setWidth (k + 5) ^^^ world.setWidth (k + 5) := by
    simp only [D, mask, hD, BitVec.setWidth_xor, htruncate]

  -- Cancel `16 * chunkX + 16 * chunkZ` via XOR self-inverse on the low `k + 5` bits
  have hlow :
      (D ^^^ mask).setWidth (k + 5) = world.setWidth (k + 5) := by
    rw [BitVec.setWidth_xor, hlinearize,
      BitVec.xor_comm (mask.setWidth (k + 5)) (world.setWidth (k + 5)),
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

  -- Drop the bottom 5 bits via `>>> 5` to recover `(world >>> 5).toNat % 2 ^ k`
  have hdiv := congrArg (fun v => v.toNat / 2 ^ 5) hlow
  simpa only [D, mask, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul_left_div_self] using hdiv.symm


/-
# 2-adic theorem to reduce seed space (informally)
If I can represent chunk x-coordinate as 2^x and y-coordinate as 2^y,
there is min(x, y) bits of information that is leaked from the world seed
that we can directly access.

The expected information gained is (counting each bit revealed once each term):
x%2=0 + x%4=0 + x%8=0 + x%16=0 + ...
1/4   + 1/16  + 1/64  + 1/256  + ... = 1/3 bit

Reduction of roughly 20.63%, leaving 79.37% of 2^59 searchspace.

This property is best used strategically to reduce search space, i.e. go to a chunk
that has both coords a multiple of 16 or 32.
-/

-- **How many bits can we reduce?**
-- If chunkX and chunkZ share a factor of 2^k, then we can reduce
-- the search space by 2^k. As an example, if the two coordinates are even, then we
-- can reduce the search space by a factor of 2, bringing it down to 2^58.
-- However, if only one of them is even, it doesn't count.
public theorem exact_2adic_coord_partition
    (world chunkX chunkZ : u64) {k : Nat}
    (hk : k ≤ 59) (hx : k ≤ chunkX.ctz.toNat) (hz : k ≤ chunkZ.ctz.toNat) :
    let D := decorationSeed world chunkX chunkZ
    let offset := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2 ^ k = ((D ^^^ offset) >>> 5).toNat % 2 ^ k :=
  lipschitz_bit_recovery world chunkX chunkZ hk
    (u64_divisible_by_pow2_of_ctz hx) (u64_divisible_by_pow2_of_ctz hz)
