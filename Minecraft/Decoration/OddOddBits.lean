module

public import Minecraft.Reference
import Minecraft.Decoration.SeedSpace
import Mathlib.Tactic.Conv
import Mathlib.Tactic.Lemma

/-- Four consecutive `next64` outputs produced from `xSetSeed world`. -/
public def oddOddRngSteps (world : u64) : u64 × u64 × u64 × u64 :=
  let (r0, s1) := next64.run (xSetSeed world)
  let (r1, s2) := next64.run s1
  let (r2, s3) := next64.run s2
  let (r3, _)  := next64.run s3
  (r0, r1, r2, r3)

/--
The odd-odd bit-5 residual depends only on the RNG, not on the chunk:
`a(world)[1] XOR b(world)[1] = r1[33] XOR r3[33]`.
-/
public def oddOddRngBit1Parity (world : u64) : Bool :=
  let (_, r1, _, r3) := oddOddRngSteps world
  r1.getLsbD 33 ^^ r3.getLsbD 33

lemma odd_of_getLsbD_zero {u : u64} (hu : u.getLsbD 0 = true) : u.toNat % 2 = 1 := by
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.pow_zero, Nat.div_one, decide_eq_true_eq] at hu
  exact hu

lemma mod_four_of_odd {u : u64} (hu : u.getLsbD 0 = true) :
    u.toNat % 4 = 1 + 2 * (u.getLsbD 1).toNat := by
  have h0 := odd_of_getLsbD_zero hu
  have h1 : (u.toNat / 2) % 2 = (u.getLsbD 1).toNat := by
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
    cases h : decide ((u.toNat / 2) % 2 = 1)
    · simp only [decide_eq_false_iff_not] at h
      simp; omega
    · simp only [decide_eq_true_eq] at h
      simp [h]
  omega

/--
`nextLongJ` followed by `||| 1` is odd, and its bit 1 is bit 1 of the low
32-bit half. The high half is shifted into bits `32..63`, so it cannot affect
these two bits.
-/
lemma nextLongJ_low_bits (hi32 lo32 : BitVec 32) :
    let v : u64 := ((hi32.signExtend 64 <<< 32) + lo32.signExtend 64) ||| 1
    v.getLsbD 0 = true ∧ v.getLsbD 1 = lo32.getLsbD 1 := by
  dsimp only
  constructor
  · simp
  · have h2 : ((hi32.signExtend 64 <<< 32) + lo32.signExtend 64).setWidth 2 =
        lo32.setWidth 2 := by
      rw [BitVec.setWidth_add _ _ (by omega)]
      have hhi : (hi32.signExtend 64 <<< 32).setWidth 2 = 0#2 := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_zero, show j < 32 by omega, decide_true, Bool.not_true,
          Bool.and_false, Bool.false_and]
      have hlo : (lo32.signExtend 64).setWidth 2 = lo32.setWidth 2 := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hj,
          show j < 64 by omega, show j < 32 by omega, decide_true, Bool.true_and, ↓reduceIte]
      rw [hhi, hlo, BitVec.zero_add]
    have hbit1 := congrArg (fun x => x.getLsbD 1) h2
    simp only [BitVec.getLsbD_setWidth, show (1 : Nat) < 2 by decide,
      decide_true, Bool.true_and] at hbit1
    rw [BitVec.getLsbD_or, hbit1]
    simp

/--
When both chunk coordinates are odd, `16 * chunkX * a + 16 * chunkZ * b` is
divisible by 32, so the low 5 bits of `decorationSeed` equal the low 5 bits of
the world seed.
-/
public theorem odd_odd_low5 (world chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5 := by
  let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
  have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0)
    (Nat.one_dvd _) (Nat.one_dvd _)
  have hx2 := odd_of_getLsbD_zero hx
  have hz2 := odd_of_getLsbD_zero hz
  have hmask0 : mask.setWidth 5 = 0#5 := by
    apply BitVec.eq_of_toNat_eq
    simp only [mask, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul]
    have h1 : ((16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 2 ^ 64) % 32 =
        (16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 32 :=
      Nat.mod_mod_of_dvd _ (by decide)
    change ((16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 2 ^ 64) % 32 = 0
    rw [h1, Nat.add_mod,
      Nat.mod_mod_of_dvd (16 * chunkX.toNat) (by decide : 32 ∣ 2 ^ 64),
      Nat.mod_mod_of_dvd (16 * chunkZ.toNat) (by decide : 32 ∣ 2 ^ 64),
      ← Nat.add_mod]
    omega
  have h' : (decorationSeed world chunkX chunkZ).setWidth 5 ^^^ mask.setWidth 5 =
      world.setWidth 5 := by
    simpa only [mask, BitVec.setWidth_xor] using hlow
  rwa [hmask0, BitVec.xor_zero] at h'

/--
On an odd-odd chunk, bit 5 of the world seed is bit 5 of the observation,
corrected by the chunk bits `chunkX[1]`, `chunkZ[1]` and by the RNG residual
`r1[33] XOR r3[33]`. Both multipliers are odd, so their bit 1 is exactly that
`next64` bit, and multiplying by 16 moves it into bit 5 of the mask.
-/
public theorem odd_odd_bit5 (world chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    world.getLsbD 5 =
      ((decorationSeed world chunkX chunkZ).getLsbD 5 ^^
        !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^
        oddOddRngBit1Parity world) := by
  let p0 := next64.run (xSetSeed world)
  let p1 := next64.run p0.2
  let p2 := next64.run p1.2
  let p3 := next64.run p2.2
  let a : u64 :=
    ((((p0.1 >>> 32).truncate 32).signExtend 64 <<< 32) +
      ((p1.1 >>> 32).truncate 32).signExtend 64) ||| 1
  let b : u64 :=
    ((((p2.1 >>> 32).truncate 32).signExtend 64 <<< 32) +
      ((p3.1 >>> 32).truncate 32).signExtend 64) ||| 1
  have hD_eq : decorationSeed world chunkX chunkZ =
      ((16 : u64) * chunkX * a + (16 : u64) * chunkZ * b) ^^^ world := rfl
  have hpar_eq : oddOddRngBit1Parity world = (p1.1.getLsbD 33 ^^ p3.1.getLsbD 33) := rfl
  have ha_bits := nextLongJ_low_bits ((p0.1 >>> 32).truncate 32) ((p1.1 >>> 32).truncate 32)
  have hb_bits := nextLongJ_low_bits ((p2.1 >>> 32).truncate 32) ((p3.1 >>> 32).truncate 32)
  have ha0 : a.getLsbD 0 = true := ha_bits.1
  have hb0 : b.getLsbD 0 = true := hb_bits.1
  have ha1 : a.getLsbD 1 = p1.1.getLsbD 33 := by
    dsimp only [a]
    rw [ha_bits.2]
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show (1 : Nat) < 32 by decide, decide_true, Bool.true_and]
  have hb1 : b.getLsbD 1 = p3.1.getLsbD 33 := by
    dsimp only [b]
    rw [hb_bits.2]
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show (1 : Nat) < 32 by decide, decide_true, Bool.true_and]
  let M : u64 := (16 : u64) * chunkX * a + (16 : u64) * chunkZ * b
  have hMmod64 : M.toNat % 64 =
      (16 * (chunkX.toNat % 4) * (a.toNat % 4) +
        16 * (chunkZ.toNat % 4) * (b.toNat % 4)) % 64 := by
    have hterm : ∀ x y : u64,
        ((16 : u64) * x * y).toNat % 64 = (16 * (x.toNat % 4) * (y.toNat % 4)) % 64 := by
      intro x y
      have h16 : (16 : u64).toNat = 16 := rfl
      simp only [BitVec.toNat_mul, h16]
      have h64 : (16 * x.toNat % 2 ^ 64 * y.toNat % 2 ^ 64) % 64 =
          (16 * x.toNat % 2 ^ 64 * y.toNat) % 64 :=
        Nat.mod_mod_of_dvd _ (by decide)
      rw [h64, Nat.mul_mod, Nat.mod_mod_of_dvd (16 * x.toNat) (by decide : 64 ∣ 2 ^ 64),
        ← Nat.mul_mod]
      have hx4 : x.toNat = 4 * (x.toNat / 4) + x.toNat % 4 := (Nat.div_add_mod _ _).symm
      have hy4 : y.toNat = 4 * (y.toNat / 4) + y.toNat % 4 := (Nat.div_add_mod _ _).symm
      have h1 : 16 * x.toNat * y.toNat =
          16 * (x.toNat % 4) * y.toNat + 64 * (x.toNat / 4 * y.toNat) := by
        conv_lhs => rw [hx4]
        rw [Nat.mul_add, Nat.add_mul, Nat.add_comm]
        congr 1
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have h2 : 16 * (x.toNat % 4) * y.toNat =
          16 * (x.toNat % 4) * (y.toNat % 4) + 64 * ((x.toNat % 4) * (y.toNat / 4)) := by
        conv_lhs => rw [hy4]
        rw [Nat.mul_add, Nat.add_comm]
        congr 1
        calc 16 * (x.toNat % 4) * (4 * (y.toNat / 4))
            = 16 * ((x.toNat % 4) * 4) * (y.toNat / 4) := by
              rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
          _ = 16 * (4 * (x.toNat % 4)) * (y.toNat / 4) := by
              rw [Nat.mul_comm (x.toNat % 4) 4]
          _ = 64 * ((x.toNat % 4) * (y.toNat / 4)) := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc]
      rw [h1, Nat.add_mul_mod_self_left, h2, Nat.add_mul_mod_self_left]
    dsimp only [M]
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64),
      Nat.add_mod, hterm chunkX a, hterm chunkZ b, ← Nat.add_mod]
  have hMbit5 : M.getLsbD 5 =
      (!(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^ (a.getLsbD 1 ^^ b.getLsbD 1)) := by
    have hdiv32 : (M.toNat / 32) % 2 = (M.toNat % 64) / 32 := by omega
    have hbit : M.getLsbD 5 = decide ((M.toNat % 64) / 32 = 1) := by
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        show (2 ^ 5 : Nat) = 32 by decide, hdiv32]
    rw [hbit, hMmod64, mod_four_of_odd hx, mod_four_of_odd ha0, mod_four_of_odd hz,
      mod_four_of_odd hb0]
    cases chunkX.getLsbD 1 <;> cases chunkZ.getLsbD 1 <;>
      cases a.getLsbD 1 <;> cases b.getLsbD 1 <;> decide
  have hD5 : (decorationSeed world chunkX chunkZ).getLsbD 5 =
      (M.getLsbD 5 ^^ world.getLsbD 5) := by
    rw [hD_eq, BitVec.getLsbD_xor]
  rw [hD5, hMbit5, ha1, hb1, hpar_eq]
  cases chunkX.getLsbD 1 <;> cases chunkZ.getLsbD 1 <;>
    cases p1.1.getLsbD 33 <;> cases p3.1.getLsbD 33 <;> cases world.getLsbD 5 <;> rfl
