module

public import Minecraft.Decoration.Definition

/-- same as `x | 1LL`: force the low bit on, so the multiplier is odd -/
theorem odd_or_one (x : u64) : Odd (x ||| 1).toNat := by
  simp [Nat.odd_iff, BitVec.toNat_or]

/-- drop the decorationSeed wrapper; only the odd pair `a, b` matters -/
theorem remove_rng (world chunkX chunkZ : u64) :
    ∃ a b : u64, Odd a.toNat ∧ Odd b.toNat ∧
      decorationSeed world chunkX chunkZ = (16 * chunkX * a + 16 * chunkZ * b) ^^^ world := by
  let s0 := xSetSeed world
  let x1 := (nextLongJ s0).1
  let s1 := (nextLongJ s0).2
  let x2 := (nextLongJ s1).1
  exact ⟨x1 ||| 1, x2 ||| 1, odd_or_one x1, odd_or_one x2, rfl⟩

/--
Let x be a binary number.
If there is k trailing zero bits in x, then 2^k divides x.
(obviously when k given to us is less than or equal to the
actual num of trailing zero bits)

Proof with two cases:
- base case of no zeros: binary number is divisible by 1
- induction that with additional zeros to the right, the binary number
is divisible by 2 times more (2 zeros, divisible by 4, etc.)
  + factor out 2^k using the induction hypothesis
  + bit k is 0
  + so 2^k * 2 ∣ 2^k * (x / 2^k) = x

This is obvious to us humans but Lean is kinda dumb, so we need to give it context
-/
theorem u64_divisible_by_pow2_of_ctz {x : u64} {k : Nat}
    (_ : k ≤ x.ctz.toNat := by omega) : 2 ^ k ∣ x.toNat := by
  induction k with
  | zero => exact Nat.one_dvd x.toNat
  | succ k ih =>
    have h_factor : 2 ^ k * (x.toNat / 2 ^ k) = x.toNat :=
      Nat.mul_div_cancel' (ih (by omega))
    have h_even : 2 ∣ x.toNat / 2 ^ k := by
      have h_bit_zero : x.getLsbD k = false :=
        BitVec.getLsbD_false_of_lt_ctz (by omega)
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not] at h_bit_zero
      omega
    rw [Nat.pow_succ, ← h_factor]
    exact Nat.mul_dvd_mul_left (2 ^ k) h_even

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
theorem strip_odd {w : Nat} (x a : BitVec w) {n : Nat}
    (hn : n + 1 ≤ w) (hx : 2 ^ n ∣ x.toNat) (ha : Odd a.toNat) :
    (x * a).setWidth (n + 1) = x.setWidth (n + 1) := by
  rcases hx with ⟨q, hq⟩
  rcases ha with ⟨m, hm⟩
  have hsplit : 2^n * q * (2*m+1) = 2^n * q + 2^(n+1) * (q*m) := by
    rw [Nat.pow_succ]; ring
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_mul,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn), hq, hm, hsplit,
    Nat.add_mul_mod_self_left]


lemma eq_zero_of_pow_dvd {w n : Nat} {x : BitVec w}
    (hwn : w ≤ n) (hx : 2 ^ n ∣ x.toNat) : x = 0 :=
  BitVec.eq_of_toNat_eq (Nat.eq_zero_of_dvd_of_lt ((Nat.pow_dvd_pow 2 hwn).trans hx) x.isLt)

lemma pow_dvd_mod_pow {p a m n : ℕ} (h : p ^ m ∣ a) :
    p ^ m ∣ a % p ^ n := by
  rcases le_total m n with hle | hge
  · rwa [Nat.dvd_mod_iff (Nat.pow_dvd_pow p hle)]
  · simp [Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p hge).trans h)]

theorem dvd_16_mul {x : u64} {k : Nat} (hx : 2 ^ k ∣ x.toNat) :
    2 ^ (k + 4) ∣ (16 * x).toNat := by
  rw [BitVec.toNat_mul]
  apply pow_dvd_mod_pow
  rw [add_comm, pow_add]
  exact mul_dvd_mul (by decide) hx


section Lipschitz
variable (world chunkX chunkZ : u64) {k : Nat}
  (hx : 2 ^ k ∣ chunkX.toNat) (hz : 2 ^ k ∣ chunkZ.toNat)
include hx hz

theorem lipschitz_recovery (a b : u64) (ha : Odd a.toNat) (hb : Odd b.toNat) :
    let x := 16 * chunkX
    let z := 16 * chunkZ
    (((x * a + z * b) ^^^ world) ^^^ (x + z)).setWidth (k + 5) = world.setWidth (k + 5) := by
  dsimp only
  have hx' := dvd_16_mul hx
  have hz' := dvd_16_mul hz
  by_cases hn : k + 5 ≤ 64
  · have htrunc : (16 * chunkX * a + 16 * chunkZ * b).setWidth (k + 5) =
        (16 * chunkX + 16 * chunkZ).setWidth (k + 5) := by
      rw [BitVec.setWidth_add _ _ hn, BitVec.setWidth_add _ _ hn,
        strip_odd (16 * chunkX) a hn hx' ha, strip_odd (16 * chunkZ) b hn hz' hb]
    rw [BitVec.setWidth_xor, BitVec.setWidth_xor, htrunc,
      BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rw [eq_zero_of_pow_dvd (by omega) hx', eq_zero_of_pow_dvd (by omega) hz']
    simp

theorem lipschitz_low_bits_eq :
    let D := decorationSeed world chunkX chunkZ
    let mask := 16 * chunkX + 16 * chunkZ
    (D ^^^ mask).setWidth (k + 5) = world.setWidth (k + 5) := by
  obtain ⟨a, b, ha, hb, hD⟩ := remove_rng world chunkX chunkZ
  simpa [hD] using lipschitz_recovery world chunkX chunkZ hx hz a b ha hb

theorem lipschitz_bit_recovery :
    let D := decorationSeed world chunkX chunkZ
    let mask := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2^k = ((D ^^^ mask) >>> 5).toNat % 2^k := by
  have hlow := lipschitz_low_bits_eq world chunkX chunkZ hx hz
  have hdiv := congrArg (fun v => v.toNat / 2 ^ 5) hlow
  simpa only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul_left_div_self] using hdiv.symm
end Lipschitz



/--
**2-adic theorem to reduce seed space (informally)**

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
public theorem exact_2adic_coord_partition
    (world chunkX chunkZ : u64) :
    let k := min chunkX.ctz.toNat chunkZ.ctz.toNat
    let D := decorationSeed world chunkX chunkZ
    let offset := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2^k = ((D ^^^ offset) >>> 5).toNat % 2^k :=
  lipschitz_bit_recovery world chunkX chunkZ
    (u64_divisible_by_pow2_of_ctz (by omega))
    (u64_divisible_by_pow2_of_ctz (by omega))


/-
**How many bits can we reduce?**
If chunkX and chunkZ share a factor of 2^k, then we can reduce
the search space by 2^k. As an example, if the two coordinates are even, then we
can reduce the search space by a factor of 2, bringing it down to 2^58.
However, if only one of them is even, it doesn't count.
-/
-- AI
public theorem decoration_seed_2pow59_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 65536 ((2 : ℝ) ^ (59 : ℕ)) := by
  sorry
