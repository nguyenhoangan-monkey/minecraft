module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Mathlib.Tactic.Linter.Style

--
@[expose] public def decorationCandidate (chunkX chunkZ : u64) (o : u64) (g : Nat) : u64 :=
  ((o ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)) &&& 31#64) ||| (BitVec.ofNat 64 g <<< 5)

def FromDecorationSeed (chunkX chunkZ : u64) (worldSeed : u64) (g : Nat) : u64 :=
  (((16 * chunkX + 16 * chunkZ) ^^^ worldSeed) &&& 31#64) ||| (BitVec.ofNat 64 g <<< 5)

theorem test_iff : decorationCandidate = FromDecorationSeed := by sorry


public theorem decorationCandidate_world (world chunkX chunkZ : u64) :
    decorationCandidate chunkX chunkZ (decorationSeed world chunkX chunkZ) (world.toNat / 32) =
      world := by
  have hl := decorationSeed_xor_mask_toNat_mod (k := 0) world chunkX chunkZ (one_dvd _) (one_dvd _)
  have hw := world.isLt
  unfold decorationCandidate
  generalize decorationSeed world chunkX chunkZ ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ) = X
    at hl ⊢
  apply BitVec.eq_of_toNat_eq
  have hlo : X.toNat &&& 31 = X.toNat % 2 ^ 5 := Nat.and_two_pow_sub_one_eq_mod _ 5
  have hhi : (world.toNat / 32 % 2 ^ 64) <<< 5 % 2 ^ 64 = 2 ^ 5 * (world.toNat / 32) := by
    rw [Nat.shiftLeft_eq]
    omega
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    hlo, hhi]
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))]
  omega

theorem mask_getLsbD_lt_five (chunkX chunkZ : u64) (j : Nat) (hj : j < 5) :
    ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j =
      (decide (j = 4) && (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)) := by
  have hm : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32 =
      16 * ((chunkX.toNat + chunkZ.toNat) % 2) := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul]
    norm_num
    omega
  have hbit : ∀ (x : u64) (k : Nat), k < 5 → x.getLsbD k = (x.toNat % 32).testBit k := by
    intro x k hk
    rw [show (32 : Nat) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
    simp [hk]
  have hc : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) =
      decide ((chunkX.toNat + chunkZ.toNat) % 2 = 1) := by
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one chunkX.toNat with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one chunkZ.toNat with h2 | h2 <;>
    simp [h1, h2, Nat.add_mod]
  rw [hbit _ j hj, hm, hc]
  rcases Nat.mod_two_eq_zero_or_one (chunkX.toNat + chunkZ.toNat) with h | h <;>
  · rw [h]
    interval_cases j <;> decide

theorem decorationCandidate_getLsbD (chunkX chunkZ o : u64) (g j : Nat) (hj : j < 64) :
    (decorationCandidate chunkX chunkZ o g).getLsbD j =
      if j < 5 then (o.getLsbD j ^^ (decide (j = 4) && (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0)))
      else g.testBit (j - 5) := by
  simp only [decorationCandidate, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases h : j < 5
  · have h31 : Nat.testBit 31 j = true := by interval_cases j <;> rfl
    rw [mask_getLsbD_lt_five chunkX chunkZ j h]
    simp [h31, h, hj]
  · have h31 : Nat.testBit 31 j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 31 < 2 ^ 5)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h31, h, hj, show j - 5 < 64 by omega]

@[expose] public def decorationInversion (chunkX chunkZ : u64) :
    GuessInversion (decorationObs chunkX chunkZ) (Fin (2 ^ 59)) where
  reconstruct o g := decorationCandidate chunkX chunkZ o g.val
  witness x := ⟨x.toNat / 32, by have := x.isLt; omega⟩
  complete x := decorationCandidate_world x chunkX chunkZ

theorem digitWidth_two_pow_59 : digitWidth [2 ^ 59] = 59 := by
  simp [digitWidth, Nat.clog_pow, -Nat.reducePow]

def decorationSel (j : Fin 64) : Fin (64 + digitWidth [2 ^ 59]) :=
  if j.val < 5 then Fin.castAdd _ ⟨j.val, by omega⟩
  else Fin.natAdd 64 ⟨j.val - 5, by rw [digitWidth_two_pow_59]; omega⟩

def decorationWiring : LUTCircuit (64 + digitWidth [2 ^ 59]) 64 :=
  Cslib.Circuits.Circuit.wiring _ decorationSel

theorem decorationWiring_eval (o : u64) (g : Fin [2 ^ 59].prod) (j : Nat) (hj : j < 64) :
    decorationWiring.eval affineLUTInterp (inputWires [2 ^ 59] o g) ⟨j, hj⟩ =
      if j < 5 then o.getLsbD j else g.val.testBit (j - 5) := by
  rw [decorationWiring, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
  by_cases h : j < 5
  · simp only [decorationSel, h, ↓reduceIte]
    exact Fin.append_left _ _ _
  · simp only [decorationSel, h, ↓reduceIte]
    rw [inputWires_natAdd, digitBits_singleton]

public theorem decorationCandidate_concreteUFast (chunkX chunkZ : u64) :
    ConcreteUFast u64 65536 (2 ^ 59) 64
      (fun o (g : Fin (2 ^ 59)) => decorationCandidate chunkX chunkZ o g.val) := by
  have hidx : ∀ j (hj : j < 64), ((⟨j, hj⟩ : Fin 64) = 4) ↔ j = 4 := by
    intro j hj; simp [Fin.ext_iff]
  by_cases hc : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true
  · refine ⟨[2 ^ 59], by simp, ⟨(notInto (4 : Fin 64)).comp decorationWiring⟩, ?_,
      fun o g => ?_⟩
    · show ((notInto (4 : Fin 64)).comp decorationWiring).program.cost affineLUTCost ≤ 65536
      rw [Cslib.Circuits.Circuit.cost_comp, decorationWiring, Cslib.Circuits.Circuit.cost_wiring]
      decide
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hj, dite_true]
      rw [decorationCandidate_getLsbD _ _ _ _ j hj, Fin.val_cast, hc,
        Cslib.Circuits.Circuit.eval_comp, eval_notInto, Function.update_apply]
      simp only [hidx j hj]
      by_cases hj4 : j = 4
      · subst hj4
        have h4 : (4 : Fin 64) = ⟨4, by norm_num⟩ := rfl
        rw [h4, decorationWiring_eval]
        simp
      · simp only [hj4, ↓reduceIte, decorationWiring_eval]
        by_cases h : j < 5 <;> simp [h]
  · refine ⟨[2 ^ 59], by simp, ⟨decorationWiring⟩, ?_, fun o g => ?_⟩
    · show decorationWiring.program.cost affineLUTCost ≤ 65536
      rw [decorationWiring, Cslib.Circuits.Circuit.cost_wiring]
      omega
    · apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hj, dite_true]
      simp only [Bool.not_eq_true] at hc
      rw [decorationCandidate_getLsbD _ _ _ _ j hj, Fin.val_cast, hc, decorationWiring_eval]
      by_cases h : j < 5 <;> simp [h]
