module

public import Minecraft.Reference
import Minecraft.Decoration.SeedSpace
import Mathlib.Data.BitVec

public def oddOddRngBit1Parity (world : u64) : Bool :=
  let (_, s1) := next64.run (xSetSeed world)
  let (r1, s2) := next64.run s1
  let (_, s3) := next64.run s2
  let (r3, _) := next64.run s3
  r1.getLsbD 33 ^^ r3.getLsbD 33

def nextLongOdd (r0 r1 : u64) : u64 :=
  ((((r0 >>> 32).truncate 32).signExtend 64 <<< 32) +
    ((r1 >>> 32).truncate 32).signExtend 64) ||| 1

theorem nextLongOdd_low_bits (r0 r1 : u64) :
    (nextLongOdd r0 r1).getLsbD 0 = true ∧ (nextLongOdd r0 r1).getLsbD 1 = r1.getLsbD 33 := by
  simp [nextLongOdd, BitVec.getElem_add, BitVec.carry_succ, BitVec.truncate, BitVec.getElem_signExtend]

theorem mask_eq_shiftLeft (u v : u64) : (16 * u + 16 * v : u64) = (u + v) <<< 4 := by
  rw [← BitVec.mul_add, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  rfl

theorem odd_mul_add_bit1 : ∀ x z a b : BitVec 2,
    x.getLsbD 0 = true → z.getLsbD 0 = true → a.getLsbD 0 = true → b.getLsbD 0 = true →
    (x * a + z * b).getLsbD 1 =
      (!(x.getLsbD 1 ^^ z.getLsbD 1) ^^ (a.getLsbD 1 ^^ b.getLsbD 1)) := by
  decide

private theorem mask_bit5_of_odd {x z a b : u64} (hx : x.getLsbD 0 = true) (hz : z.getLsbD 0 = true)
    (ha : a.getLsbD 0 = true) (hb : b.getLsbD 0 = true) :
    (16 * x * a + 16 * z * b).getLsbD 5 =
      (!(x.getLsbD 1 ^^ z.getLsbD 1) ^^ (a.getLsbD 1 ^^ b.getLsbD 1)) := by
  have h2 := odd_mul_add_bit1 (x.setWidth 2) (z.setWidth 2) (a.setWidth 2) (b.setWidth 2)
    (by simpa using hx) (by simpa using hz) (by simpa using ha) (by simpa using hb)
  simp (disch := omega) only [← BitVec.setWidth_mul, ← BitVec.setWidth_add] at h2
  rw [BitVec.mul_assoc, BitVec.mul_assoc, mask_eq_shiftLeft, BitVec.getLsbD_shiftLeft]
  simpa using h2

public theorem odd_odd_low5 (world chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5 := by
  have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0) (by simp) (by simp)
  have hmask0 : (16 * chunkX + 16 * chunkZ).setWidth 5 = 0#5 := by
    rw [mask_eq_shiftLeft]
    ext i hi
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_shiftLeft]
    simp at hx hz
    rcases (by omega : i < 4 ∨ i = 4) with hi4 | rfl
    · simp [hi4]
    · simp [BitVec.getElem_add, hx, hz]
  rwa [BitVec.setWidth_xor, hmask0, BitVec.xor_zero] at hlow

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
  obtain ⟨ha0, ha1⟩ := nextLongOdd_low_bits p0.1 p1.1
  obtain ⟨hb0, hb1⟩ := nextLongOdd_low_bits p2.1 p3.1
  have hD : decorationSeed world chunkX chunkZ =
      (16 * chunkX * nextLongOdd p0.1 p1.1 + 16 * chunkZ * nextLongOdd p2.1 p3.1) ^^^ world := rfl
  have hpar : oddOddRngBit1Parity world = (p1.1.getLsbD 33 ^^ p3.1.getLsbD 33) := rfl
  rw [hD, BitVec.getLsbD_xor, mask_bit5_of_odd hx hz ha0 hb0, ha1, hb1, hpar]
  simp [Bool.xor_comm, Bool.xor_left_comm]
