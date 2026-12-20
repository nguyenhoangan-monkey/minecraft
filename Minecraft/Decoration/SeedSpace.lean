module

public import Minecraft.Reference
public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Lemma

/-- same as `x | 1LL`: force the low bit on, so the multiplier is odd -/
lemma odd_or_one (x : u64) : Odd (x ||| 1).toNat := by
  simp [Nat.odd_iff, BitVec.toNat_or]

/--
**isolate the RNG**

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
lemma remove_rng (world chunkX chunkZ : u64) :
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
Multiplying by an odd number a does not change the bottom n + 1 bits of x,
provided x is divisible by 2 ^ n (has at least n trailing zeros).
-/
lemma strip_odd {w : Nat} (x a : BitVec w) {n : Nat}
    (hn : n + 1 ≤ w) (hx : 2 ^ n ∣ x.toNat) (ha : Odd a.toNat) :
    (x * a).setWidth (n + 1) = x.setWidth (n + 1) := by
  rcases hx with ⟨q, hq⟩
  rcases ha with ⟨m, hm⟩
  have hsplit : 2^n * q * (2*m + 1) = 2^n * q + 2^(n+1) * (q*m) := by
    rw [Nat.pow_succ]; ring
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_mul]
  -- explicit algebra
  calc (x.toNat * a.toNat % 2 ^ w) % 2 ^ (n + 1)
      = (x.toNat * a.toNat) % 2 ^ (n + 1) :=
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)
    _ = (2 ^ n * q * (2 * m + 1)) % 2 ^ (n + 1) := by
        rw [hq, hm]
    _ = (2 ^ n * q + 2 ^ (n + 1) * (q * m)) % 2 ^ (n + 1) := by
        rw [hsplit]
    _ = (2 ^ n * q) % 2 ^ (n + 1) :=
        Nat.add_mul_mod_self_left _ _ _
    _ = x.toNat % 2 ^ (n + 1) := by
        rw [← hq]

/--
identity: if n ≥ w, the only w-bit number divisible by 2^n must be 0.

a helper for `two_adic_bit_recovery` really
-/
lemma eq_zero_of_pow_dvd {w n : Nat} {x : BitVec w}
    (hx : 2 ^ n ∣ x.toNat) (hwn : w ≤ n := by omega) : x = 0 := by
  have hlt : x.toNat < 2 ^ n := calc
    x.toNat < 2 ^ w := x.isLt
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hwn
  apply BitVec.eq_of_toNat_eq
  exact Nat.eq_zero_of_dvd_of_lt hx hlt

/-- a modular identity that mathlib should have -/
lemma pow_dvd_mod_pow {p a m n : ℕ} (h : p ^ m ∣ a) :
    p ^ m ∣ a % p ^ n := by
  rcases le_total m n with hle | hge
  · rwa [Nat.dvd_mod_iff (Nat.pow_dvd_pow p hle)]
  · simp [Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p hge).trans h)]

/--
Multiplying by 16 = 2^4 adds 4 trailing zeros. Or in other words,
if 2^k divides x, then 2^(k + 4) divides 16 * x
-/
lemma dvd_16_mul {x : u64} {k : Nat} (hx : 2 ^ k ∣ x.toNat) :
    2 ^ (k + 4) ∣ (16 * x).toNat := by
  rw [BitVec.toNat_mul]
  apply pow_dvd_mod_pow
  rw [add_comm, pow_add]
  exact mul_dvd_mul (by decide) hx

/--
Whenever chunkX and chunkZ are both divisible by 2^k, the low k + 5 bits of
decorationSeed ^^^ mask (mask = 16 * chunkX + 16 * chunkZ) are exactly the low
k + 5 bits of world
-/
public theorem decorationSeed_xor_mask_setWidth (world chunkX chunkZ : u64) {k : Nat}
    (hx : 2 ^ k ∣ chunkX.toNat) (hz : 2 ^ k ∣ chunkZ.toNat) :
    (decorationSeed world chunkX chunkZ ^^^ (16 * chunkX + 16 * chunkZ)).setWidth (k + 5) =
      world.setWidth (k + 5) := by
  obtain ⟨a, b, ha, hb, hD⟩ := remove_rng world chunkX chunkZ

  -- confirmation of our truncation by k + 5 works
  have htruncate :
      (16 * chunkX * a + 16 * chunkZ * b).setWidth (k + 5) =
        (16 * chunkX + 16 * chunkZ).setWidth (k + 5) := by
    have hx' := dvd_16_mul hx
    have hz' := dvd_16_mul hz
    by_cases hn : k + 5 ≤ 64
    · rw [BitVec.setWidth_add _ _ hn, BitVec.setWidth_add _ _ hn,
        strip_odd _ a hn hx' ha, strip_odd _ b hn hz' hb]
    · rw [eq_zero_of_pow_dvd hx', eq_zero_of_pow_dvd hz']
      simp

  -- Linearize `decorationSeed` on the low `k + 5` bits
  have hlinearize :
      (decorationSeed world chunkX chunkZ).setWidth (k + 5) =
        (16 * chunkX + 16 * chunkZ).setWidth (k + 5) ^^^ world.setWidth (k + 5) := by
    simp only [hD, BitVec.setWidth_xor, htruncate]

  -- Cancel `mask` via XOR self-inverse on the low `k + 5` bits
  rw [BitVec.setWidth_xor, hlinearize,
    BitVec.xor_comm ((16 * chunkX + 16 * chunkZ).setWidth (k + 5)) (world.setWidth (k + 5)),
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/--
The same fact read as numbers: keeping the low `k + 5` bits is reducing mod `2 ^ (k + 5)`, so
`decorationSeed ^^^ mask` and `world` agree mod `2 ^ (k + 5)`.
-/
public theorem decorationSeed_xor_mask_toNat_mod (world chunkX chunkZ : u64) {k : Nat}
    (hx : 2 ^ k ∣ chunkX.toNat) (hz : 2 ^ k ∣ chunkZ.toNat) :
    (decorationSeed world chunkX chunkZ ^^^ (16 * chunkX + 16 * chunkZ)).toNat % 2 ^ (k + 5) =
      world.toNat % 2 ^ (k + 5) := by
  simpa only [BitVec.toNat_setWidth] using
    congrArg BitVec.toNat (decorationSeed_xor_mask_setWidth world chunkX chunkZ hx hz)

/--
Whenever chunkX and chunkZ are both divisible by 2^k, you can directly recover
k bits of world (bits 5 through k + 4) from the public decorationSeed (D) and
mask = 16 * chunkX + 16 * chunkZ.

Roughly speaking 2-adic is the only algebra where `+`, `-`, `*` and the
bitwise ops `^^^`, `&&&`, `|||` act as one kind of operation (T-functions),
shifting the information up.

Why strip the odd factor? A 2-adic number splits in two: the `2^k`, and
everything before it.

00001001010101010010101011000000000

0000100101010101001010101|000000000

100101010101001010101 with 1 in the middle, and 9 zeros

2-adic: 100101010101001010101 with 9 zeros

Notice how we omitted the 1. The 1 is a barrier, so the number is an odd
multiplier times an exponent.
-/
theorem two_adic_bit_recovery (world chunkX chunkZ : u64) {k : Nat}
    (hx : 2 ^ k ∣ chunkX.toNat) (hz : 2 ^ k ∣ chunkZ.toNat) :
    let D := decorationSeed world chunkX chunkZ
    let mask := 16 * chunkX + 16 * chunkZ
    (world >>> 5).toNat % 2 ^ k = ((D ^^^ mask) >>> 5).toNat % 2 ^ k := by
  intro D mask
  -- The low `k + 5` bits of `D ^^^ mask` are the low `k + 5` bits of `world`
  have hlow := decorationSeed_xor_mask_toNat_mod world chunkX chunkZ hx hz

  -- Drop the bottom 5 bits via `>>> 5` to recover `(world >>> 5).toNat % 2 ^ k`
  have hdiv := congrArg (· / 2 ^ 5) hlow
  simpa only [D, mask, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mod_mul_left_div_self] using hdiv.symm

/--
> If chunkX and chunkZ share a factor of 2^k, then we can reduce
> the search space by 2^k. As an example, if the two coordinates are even, then we
> can reduce the search space by a factor of 2, bringing it down to 2^58.
> However, if only one of them are even, it doesn't count.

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
  two_adic_bit_recovery world chunkX chunkZ
    (u64_divisible_by_pow2_of_ctz (by omega))
    (u64_divisible_by_pow2_of_ctz (by omega))
