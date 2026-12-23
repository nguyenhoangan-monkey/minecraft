module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace

/--
Reconstruct a candidate 64-bit world seed from the observed `decorationSeed` `o`
and a 59-bit guess `g`:
- bits `0..4` come directly from `o ^^^ (16 * chunkX + 16 * chunkZ)`
- bits `5..63` come from the guess `g`
-/
@[expose] public def decorationCandidate (chunkX chunkZ : u64) (o : u64) (g : Nat) : u64 :=
  let mask := (16 : u64) * chunkX + (16 : u64) * chunkZ
  bvOfFn fun j : Fin 64 =>
    if j.val < 5 then (o ^^^ mask).getLsbD j.val else g.testBit (j.val - 5)

public theorem decorationCandidate_world (world chunkX chunkZ : u64) :
    decorationCandidate chunkX chunkZ (decorationSeed world chunkX chunkZ) (world.toNat / 32) =
      world := by
  have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0) (one_dvd _) (one_dvd _)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [decorationCandidate, getLsbD_bvOfFn, hj, ↓reduceDIte]
  by_cases hlow5 : j < 5
  · simp only [hlow5, ↓reduceIte]
    have hbit := congrArg (fun v => v.getLsbD j) hlow
    simpa [BitVec.getLsbD_setWidth, hlow5] using hbit
  · simp only [hlow5, ↓reduceIte]
    rw [← BitVec.testBit_toNat, show (32 : Nat) = 2 ^ 5 by norm_num,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    congr 1
    omega

@[expose] public def decorationInversion (chunkX chunkZ : u64) :
    GuessInversion (decorationObs chunkX chunkZ) (Fin (2 ^ 59)) where
  reconstruct o g := decorationCandidate chunkX chunkZ o g.val
  witness x := ⟨x.toNat / 32, by have := x.isLt; omega⟩
  complete x := decorationCandidate_world x chunkX chunkZ

/-- Bits `0..3` of `16 * chunkX + 16 * chunkZ` are zero because both terms are multiples of 16. -/
lemma mask_getLsbD_lt_four (chunkX chunkZ : u64) (j : Nat) (hj : j < 4) :
    ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j = false := by
  have hmod : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 2 ^ 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul]
    norm_num
  have hbit := congrArg (Nat.testBit · j) hmod
  rw [Nat.testBit_mod_two_pow] at hbit
  rw [← BitVec.testBit_toNat]
  simpa [hj] using hbit

theorem digitWidth_two_pow_59 : digitWidth [2 ^ 59] = 59 := by
  simp [digitWidth, Nat.clog_pow, -Nat.reducePow]

def decorationBitWire (j : Fin 64) : Fin (64 + digitWidth [2 ^ 59]) :=
  if j.val < 5 then Fin.castAdd _ j
  else Fin.natAdd 64 ⟨j.val - 5, by rw [digitWidth_two_pow_59]; omega⟩

def decorationWiring : LUTCircuit (64 + digitWidth [2 ^ 59]) 64 :=
  Cslib.Circuits.Circuit.wiring _ decorationBitWire

theorem decorationWiring_eval (o : u64) (g : Fin [2 ^ 59].prod) (i : Fin 64) :
    decorationWiring.eval affineLUTInterp (inputWires [2 ^ 59] o g) i =
      if i.val < 5 then o.getLsbD i.val else g.val.testBit (i.val - 5) := by
  rw [decorationWiring, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
  by_cases hlow : i.val < 5
  · simp only [decorationBitWire, hlow, ↓reduceIte]
    exact Fin.append_left _ _ _
  · simp only [decorationBitWire, hlow, ↓reduceIte]
    rw [inputWires_natAdd, digitBits_singleton]

public theorem decorationCandidate_concreteUFast (chunkX chunkZ : u64) :
    ConcreteUFast u64 65536 (2 ^ 59) 64
      (fun o (g : Fin (2 ^ 59)) => decorationCandidate chunkX chunkZ o g.val) := by
  let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
  refine ⟨[2 ^ 59], by simp, ⟨(xorConstInto (mask.getLsbD 4) (4 : Fin 64)).comp decorationWiring⟩,
    ?_, fun o g => ?_⟩
  · show ((xorConstInto (mask.getLsbD 4) (4 : Fin 64)).comp decorationWiring).program.cost
      affineLUTCost ≤ 65536
    rw [Cslib.Circuits.Circuit.cost_comp, decorationWiring, Cslib.Circuits.Circuit.cost_wiring]
    simp [xorConstInto, updateWire, affineLUTCost]
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [AffineLUTSpec.eval, decorationCandidate, getLsbD_bvOfFn, hj, ↓reduceDIte,
      Fin.val_cast, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto, Function.update_apply]
    by_cases hj4 : j = 4
    · subst hj4
      rw [decorationWiring_eval]
      simp [mask, Bool.xor_comm]
    · have hi4 : (⟨j, hj⟩ : Fin 64) ≠ 4 := fun h => hj4 (congrArg Fin.val h)
      simp only [hi4, ↓reduceIte, decorationWiring_eval]
      by_cases hlow : j < 5
      · simp only [hlow, ↓reduceIte, BitVec.getLsbD_xor,
          mask_getLsbD_lt_four chunkX chunkZ j (by omega), Bool.xor_false]
      · simp only [hlow, ↓reduceIte]
