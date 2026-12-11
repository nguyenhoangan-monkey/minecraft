module

import Mathlib.Data.BitVec
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public import Minecraft.Reference
public import Minecraft.Reconstructor

-- # formalization of "x-bit" solutions
-- `2^k`-guess single-chunk `decorationSeed` for fixed coordinates
public abbrev DecorationReconstructor (chunkX chunkZ : u64) (k : Nat) :=
  BitReconstructor (fun w => decorationSeed w chunkX chunkZ) k

/-
# 2-adic theorem to reduce seed space
If I can represent chunk x-coordinate as 2^x and y-coordinate as 2^y,
there is min(x, y) bits of information that is leaked from the world seed
that we can directly access.

The expected information gained is (counting each bit revealed once each term):
x%2=0 + x%4=0 + x%8=0 + x%16=0 + ...
1/4   + 1/16  + 1/64  + 1/256  + ... = 1/3 bit

Reduction of roughly 20.63%, leaving 79.37% of 2^59 searchspace.

This property is best used strategicly to reduce search space, i.e. go to a chunk
that has both coords a multiple of 16 or 32.
-/

-- **How many bits can we reduce?**
-- If chunkX and chunkZ share a factor of 2^k, then we can reduce
-- the search space by 2^k. As an example, if the two coordinates are even, then we
-- can reduce the search space by a factor of 2, bringing it down to 2^58.
-- However, if only one of them are even, it doesn't count.
public def reducedBits (chunkX chunkZ : u64) : Nat :=
  chunkX.ctz.toNat
  |> min chunkZ.ctz.toNat
  |> min 59

-- **the theorem**
-- *If `chunkX` is divisible by `2^x` and `chunkZ` is divisible by `2^y`*
-- *(with `min(x, y) ≥ 1`), then `D ^^^ (16 * chunkX + 16 * chunkZ)` leaks*
-- *`min(x, y) + 5` low bits of `world`; shifting right by 5 isolates those*
-- *`min(x, y)` coordinate-dependent bits (bits `5 .. 4 + min(x, y)`).*
public abbrev Exact2AdicCoordPartition (chunkX chunkZ : u64) : Prop :=
  let k := reducedBits chunkX chunkZ
  let m := 2 ^ k
  m ≥ 2 ∧
    ∀ world : u64,
      let D := decorationSeed world chunkX chunkZ
      let offset := 16 * chunkX + 16 * chunkZ
      (world >>> 5).toNat % m = ((D ^^^ offset) >>> 5).toNat % m

/--
**theorem 1: isolate the RNG**

prng.xSetSeed(worldSeed);
int64_t a = prng.nextLongJ() | 1LL;
int64_t b = prng.nextLongJ() | 1LL;
int64_t decorationSeed = (16 * chunkX * a + 16 * chunkZ * b) ^ worldSeed;

you can see that the rng values are a and b, which is forced to be an odd number.
Minecraft compute decorationSeed -> worldSeed, however, here we are trying to
do worldSeed -> decorationSeed. The must beautiful thing about this proof is
that *literally any rng here doesn't matter*, and instead we can derive the
bound reduction purely from how this decorationseed is transformed. so, study the
function above carefully.
-/

-- First, we want to gut the RNG. to do so, we can prove that every single
-- decoration seed can be represented by a tuple of a and b. The main reason
-- is that we want Lean to be aware of these functions and simplify them.
-- this is also why I don't use mathlib's Odd since Lean's proof assistant
-- cannot see the "inside" of what's happening.

-- This also reveals the internal state of the 2-adic number. See more below

-- remove x | 1LL;
theorem odd_or_one (x : u64) : Odd (x ||| 1).toNat := by
  rw [Nat.odd_iff]
  apply of_decide_eq_true
  rw [← Nat.testBit_zero, BitVec.toNat_or, Nat.testBit_or]
  exact Bool.or_true _

-- remove the state monad that represent prng.nextLongJ()
theorem remove_monad {σ : Type} (f : StateM σ u64) (s : σ) :
    ∃ x1 x2 : u64,
      (do let a := (← f) ||| 1; let b := (← f) ||| 1; return (a, b)).run' s
        = (x1 ||| 1, x2 ||| 1) :=
  ⟨(f s).1, (f (f s).2).1, rfl⟩

-- remove the decorationSeed wrapper
theorem remove_rng (world chunkX chunkZ : u64) :
    ∃ a b : u64, Odd a.toNat ∧ Odd b.toNat ∧
      decorationSeed world chunkX chunkZ = (16 * chunkX * a + 16 * chunkZ * b) ^^^ world := by
  obtain ⟨x1, x2, h⟩ := remove_monad nextLongJ (xSetSeed world)
  exact ⟨x1 ||| 1, x2 ||| 1, odd_or_one x1, odd_or_one x2, by unfold decorationSeed; rw [h]⟩

-- Lean is dumb so we need to do this to make the downstream proofs visible
-- Every `u64` with at least `k` trailing zeros is divisible by `2 ^ k`
theorem u64_divisible_by_pow2_of_ctz {x : u64} {k : Nat}
    (hk : k ≤ x.ctz.toNat) : 2 ^ k ∣ x.toNat := by
  rw [Nat.dvd_iff_mod_eq_zero]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit,
    Bool.and_eq_false_imp, decide_eq_true_eq]
  exact fun hi => BitVec.getLsbD_false_of_lt_ctz (by omega)

/--
**theorem 2: define 2-adic algebra for u64**

This section define 2-adic algebra with some of our custom rules
since roughly speaking that's the only algebra where we can deal
both integer arithmetic (+, -, *) and bitwise operations (^^^, &&&, |||)
as if they are one kind of operation (T-functions), where it shift
the information up.

One of the invariants that we care about is the
*1-Lipschitz (congruence-preservation) property*.

Basically, this property said that all numbers in the 2-adic system that go
through operations in decorationSeed will preserve its shared factor of 2^k.
Sound familiar... it's also the reason why if chunkX and chunkZ share 2^k,
then we can reduce the search space by 2^k.

Why then earlier we strip away the odd factor? this is because any 2-adic
number can be broken apart to two parts: the 2^k, and everything "before":

00001001010101010010101011000000000
0000100101010101001010101|000000000
100101010101001010101 with 1 in the middle, and 9 zeros
2-adic: 100101010101001010101 with 9 zeros

notice how we omitted the 1! the 1 acts as a barrier. thus, we can thus
define all 2-adic numbers as the odd multiplier and exponent.
-/

abbrev TwoAdic (x : u64) (k : Nat) : Prop :=
  k ≤ 59 ∧ 2 ^ k ∣ x.toNat

-- Stripping an odd factor from 16 * x * a
theorem strip_odd (x a : u64) {k : Nat}
    (hx : TwoAdic x k) (ha : Odd a.toNat) :
    (16 * x * a).setWidth (k + 5) = (16 * x).setWidth (k + 5) := by
  rcases hx with ⟨hk, q, hq⟩
  rcases ha with ⟨r, hr⟩

  -- Lift `a.toNat = 2 * r + 1` from `Nat` into a `BitVec 64` equality
  -- Supply `a.toNat < 2 ^ 64` so `omega` knows `2 * r + 1` does not overflow
  have ha' : a = 2 * BitVec.ofNat 64 r + 1 := by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega

  -- Prove `32 * x` vanishes on the low `k + 5` bits because `2 ^ k ∣ x.toNat`
  have h32 : (32 * x).setWidth (k + 5) = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_setWidth,
      BitVec.toNat_mul, BitVec.toNat_ofNat, hq,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k + 5 ≤ 64))]
    exact Nat.dvd_iff_mod_eq_zero.mp ⟨q, by rw [Nat.pow_add]; ring⟩

  -- Ensure target width `k + 5` does not exceed 64 bits
  -- so `setWidth` distributes over `+` and `*`
  have hle : k + 5 ≤ 64 := by omega
  rw [ha', show 16 * x * (2 * BitVec.ofNat 64 r + 1) =
      32 * x * BitVec.ofNat 64 r + 16 * x by ring,
    BitVec.setWidth_add _ _ hle, BitVec.setWidth_mul _ _ hle, h32]
  simp

theorem two_adic_truncate (chunkX chunkZ a b : u64) {k : Nat}
  (hx : TwoAdic chunkX k) (hz : TwoAdic chunkZ k)
  (ha : Odd a.toNat) (hb : Odd b.toNat) :

  (16 * chunkX * a + 16 * chunkZ * b).setWidth (k + 5) =
    (16 * chunkX + 16 * chunkZ).setWidth (k + 5) := by

  -- Given `k + 5 ≤ 64` and a bunch of other expression rewrites, it works.
  have hle : k + 5 ≤ 64 := by omega
  rw [BitVec.setWidth_add _ _ hle, BitVec.setWidth_add _ _ hle,
    strip_odd chunkX a hx ha, strip_odd chunkZ b hz hb]

/--
**theorem 3: recover the truncated bits**
Whenever chunkX and chunkZ are both divisible by 2^k, you can directly recover
k bits of world (bits 5 through k + 4) from the public decorationSeed (D) and
mask = 16 * chunkX + 16 * chunkZ.

The theory behind it is... once again 2-adic analysis and T-functions.
-/
theorem lipschitz_bit_recovery (world chunkX chunkZ : u64) {k : Nat}
    (hx : TwoAdic chunkX k) (hz : TwoAdic chunkZ k) :
    let D := decorationSeed world chunkX chunkZ
    let mask := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2 ^ k = ((D ^^^ mask) >>> 5).toNat % 2 ^ k := by

  let D := decorationSeed world chunkX chunkZ
  let mask := 16 * chunkX + 16 * chunkZ

  obtain ⟨a, b, ha, hb, hD⟩ := remove_rng world chunkX chunkZ

  have htruncate := two_adic_truncate chunkX chunkZ a b hx hz ha hb

  -- Linearize `decorationSeed` on the low `k + 5` bits
  have hlinearize :
    D.setWidth (k + 5) = mask.setWidth (k + 5) ^^^ world.setWidth (k + 5) := by
    simp only [D, mask, hD, BitVec.setWidth_xor, htruncate]

  -- Cancel `16 * chunkX + 16 * chunkZ` via XOR self-inverse on the low `k + 5` bits
  have hlow :
    (D ^^^ mask).setWidth (k + 5) = world.setWidth (k + 5) := by
    rw [BitVec.setWidth_xor, hlinearize, BitVec.xor_comm _ (world.setWidth _),
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

  -- Drop the bottom 5 bits via `>>> 5` to recover `(world >>> 5).toNat % 2 ^ k`
  have hdiv := congrArg (fun v => v.toNat / 2 ^ 5) hlow

  simpa only [D, mask, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul_left_div_self] using hdiv.symm


/--
**theorem 4: the proof**
the two helper functions help it a bit more obvious what's happening
-/
-- oh god please Lean could just just be intelligent and...
theorem two_adic_of_ctz {x : u64} {k : Nat}
    (hk : k ≤ min (x.ctz.toNat) 59) : TwoAdic x k :=
  ⟨by omega, u64_divisible_by_pow2_of_ctz (by omega)⟩

-- bit pattern end with a zero is always even
public def IsEven (bits : u64) : Prop := 1 ≤ bits.ctz.toNat

public theorem exact_2adic_coord_partition
    (chunkX chunkZ : u64)
    (hEvenX : IsEven chunkX)
    (hEvenZ : IsEven chunkZ) :
    Exact2AdicCoordPartition chunkX chunkZ := by
  unfold Exact2AdicCoordPartition
  set k := reducedBits chunkX chunkZ with hk
  dsimp only [IsEven, reducedBits] at *
  constructor
  · have hkGeOne : 1 ≤ k := by omega
    have hPow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hkGeOne
    simpa using hPow
  · intro world
    refine lipschitz_bit_recovery world chunkX chunkZ ?_ ?_
    · exact two_adic_of_ctz (by omega)
    · exact two_adic_of_ctz (by omega)


/-
# 3-adic theorem to reduce seed space
-/
