import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 4000000

#check @LUTCircuit
#check @digitWidth
#check @affineLUTCost
#check @affineLUTInterp
#check @inputWires
#check @bvOfFn
#check @getLsbD_bvOfFn
#check @xorConstInto
#check @cost_xorConstInto
#check @eval_xorConstInto
#check @Cslib.Circuits.Circuit.wiring
#check @Cslib.Circuits.Circuit.append
#check @Cslib.Circuits.Circuit.cost_comp
#check @Cslib.Circuits.Circuit.cost_wiring
#check @Cslib.Circuits.Circuit.cost_append
#check @Cslib.Circuits.Circuit.eval_comp
#check @Cslib.Circuits.Circuit.eval_wiring
#check @Cslib.Circuits.Circuit.eval_append
#check @append_val_lt
#check @append_val_ge
#check @inputWires_castAdd
#check @inputWires_natAdd
#check @digitBits_singleton
#check @decorationSeed_xor_mask_setWidth
#check @BitVec.getLsbD_extractLsb'
#check @BitVec.getLsbD_setWidth
#check @Nat.clog_pow
#check @Nat.testBit_mod_two_pow
#check @Nat.testBit_shiftRight
#check @Nat.shiftRight_eq_div_pow

def chunkMask (chunkX chunkZ : u64) : u64 :=
  (16 : u64) * chunkX + (16 : u64) * chunkZ

def High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cHigh.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      bvOfFn (cHigh.eval affineLUTInterp
        (inputWires rs (decorationSeed world chunkX chunkZ) g)) =
        world.extractLsb' 5 59

lemma mask_low_bits_spec (chunkX chunkZ : u64) :
    (∀ j < 4, (chunkMask chunkX chunkZ).getLsbD j = false) ∧
    (chunkMask chunkX chunkZ).getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) ∧
    (chunkX.getLsbD 0 = false → 2 ∣ chunkX.toNat) ∧
    (chunkZ.getLsbD 0 = false → 2 ∣ chunkZ.toNat) := by
  have hmod32 : (chunkMask chunkX chunkZ).toNat % 32 =
      (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32 := by
    simp only [chunkMask, BitVec.toNat_add, BitVec.toNat_mul]
    have h1 : ((16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 2 ^ 64) % 32 =
        (16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 32 :=
      Nat.mod_mod_of_dvd _ (by decide)
    rw [h1, Nat.add_mod,
      Nat.mod_mod_of_dvd (16 * chunkX.toNat) (by decide : 32 ∣ 2 ^ 64),
      Nat.mod_mod_of_dvd (16 * chunkZ.toNat) (by decide : 32 ∣ 2 ^ 64),
      ← Nat.add_mod]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have hmod16 : (chunkMask chunkX chunkZ).toNat % 2 ^ 4 = 0 := by omega
    have hbit := congrArg (Nat.testBit · j) hmod16
    rw [Nat.testBit_mod_two_pow] at hbit
    rw [← BitVec.testBit_toNat]
    simpa [hj] using hbit
  · have h4 : (chunkMask chunkX chunkZ).getLsbD 4 =
        ((chunkMask chunkX chunkZ).toNat % 2 ^ 5).testBit 4 := by
      rw [Nat.testBit_mod_two_pow, ← BitVec.testBit_toNat]
      simp
    rw [h4, show (2 ^ 5 : Nat) = 32 by decide, hmod32]
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, Nat.testBit_zero, Nat.testBit_zero]
    have hx2 : chunkX.toNat % 2 = 0 ∨ chunkX.toNat % 2 = 1 := by omega
    have hz2 : chunkZ.toNat % 2 = 0 ∨ chunkZ.toNat % 2 = 1 := by omega
    rcases hx2 with hx | hx <;> rcases hz2 with hz | hz <;> simp [hx, hz] <;> decide
  · intro hx
    rw [← BitVec.testBit_toNat, Nat.testBit_zero] at hx
    have h0 : chunkX.toNat % 2 = 0 := by
      simp at hx
      omega
    exact Nat.dvd_of_mod_eq_zero h0
  · intro hz
    rw [← BitVec.testBit_toNat, Nat.testBit_zero] at hz
    have h0 : chunkZ.toNat % 2 = 0 := by
      simp at hz
      omega
    exact Nat.dvd_of_mod_eq_zero h0
