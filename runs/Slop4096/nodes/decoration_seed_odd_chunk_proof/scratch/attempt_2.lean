import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 4000000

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
  have h16 : (16 : u64).toNat = 16 := rfl
  have hmod32 : (chunkMask chunkX chunkZ).toNat % 32 =
      (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32 := by
    simp only [chunkMask, BitVec.toNat_add, BitVec.toNat_mul, h16]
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

lemma decoration_seed_of_high59_unranker (chunkX chunkZ : u64)
    (hmask : ∀ j < 4, (chunkMask chunkX chunkZ).getLsbD j = false)
    (hunrank : High59Unranker chunkX chunkZ
      (if (chunkMask chunkX chunkZ).getLsbD 4 then 4094 else 4096)) :
    DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) := by
  obtain ⟨rs, cHigh, hpos, hle, hcost, hsurj⟩ := hunrank
  let low5 : LUTCircuit (64 + digitWidth rs) 5 :=
    Cslib.Circuits.Circuit.wiring _ fun i : Fin 5 =>
      Fin.castAdd (digitWidth rs) ⟨i.val, by omega⟩
  let base64 : LUTCircuit (64 + digitWidth rs) 64 := low5.append cHigh
  let c64 : LUTCircuit (64 + digitWidth rs) 64 :=
    if (chunkMask chunkX chunkZ).getLsbD 4 then
      (xorConstInto true (4 : Fin 64)).comp base64
    else base64
  have hcost64 : c64.program.cost affineLUTCost ≤ 4096 := by
    dsimp only [c64, base64, low5]
    cases hb4 : (chunkMask chunkX chunkZ).getLsbD 4
    · simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hcost
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_wiring, Nat.zero_add]
      exact hcost
    · simp only [hb4, ↓reduceIte] at hcost
      simp only [↓reduceIte]
      rw [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_append,
        Cslib.Circuits.Circuit.cost_wiring, cost_xorConstInto, Nat.zero_add]
      omega
  let spec : AffineLUTSpec u64 rs 64 := ⟨c64⟩
  have hex : ∀ world : u64, ∃ g : Fin rs.prod,
      spec.eval (decorationObs chunkX chunkZ world) g = world := by
    intro world
    obtain ⟨g, hg⟩ := hsurj world
    refine ⟨g, ?_⟩
    have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0)
      (Nat.one_dvd _) (Nat.one_dvd _)
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [spec, AffineLUTSpec.eval, decorationObs, getLsbD_bvOfFn, hj, ↓reduceDIte]
    have hbase : ∀ (i : Nat) (hi : i < 64),
        base64.eval affineLUTInterp (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i, hi⟩ =
          if hi5 : i < 5 then (decorationSeed world chunkX chunkZ).getLsbD i
          else cHigh.eval affineLUTInterp
            (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i - 5, by omega⟩ := by
      intro i hi
      dsimp only [base64, low5]
      rw [Cslib.Circuits.Circuit.eval_append]
      by_cases hi5 : i < 5
      · simp only [hi5, ↓reduceDIte]
        rw [append_val_lt _ _ i hi hi5, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply,
          inputWires_castAdd]
        rfl
      · simp only [hi5, ↓reduceDIte]
        exact append_val_ge _ _ i hi (by omega)
    by_cases hj5 : j < 5
    · have hbit : (decorationSeed world chunkX chunkZ ^^^ chunkMask chunkX chunkZ).getLsbD j =
          world.getLsbD j := by
        have h' := congrArg (fun v => v.getLsbD j) hlow
        simpa [chunkMask, BitVec.getLsbD_setWidth, hj5] using h'
      by_cases hj4 : j = 4
      · subst hj4
        dsimp only [c64]
        cases hb4 : (chunkMask chunkX chunkZ).getLsbD 4
        · simp only [Bool.false_eq_true, ↓reduceIte, hbase 4 hj, hj5, ↓reduceDIte]
          rw [← hbit, BitVec.getLsbD_xor, hb4, Bool.xor_false]
        · simp only [↓reduceIte, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto]
          change (Function.update _ (4 : Fin 64) _) (4 : Fin 64) = _
          rw [Function.update_self]
          have h4 := hbase 4 hj
          simp only [hj5, ↓reduceDIte] at h4
          change (true ^^ base64.eval affineLUTInterp
            (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨4, hj⟩) = world.getLsbD 4
          rw [h4, ← hbit, BitVec.getLsbD_xor, hb4, Bool.xor_comm]
      · have hne4 : (⟨j, hj⟩ : Fin 64) ≠ (4 : Fin 64) := fun h => by
          have := congrArg Fin.val h; exact hj4 this
        have hmj : (chunkMask chunkX chunkZ).getLsbD j = false := hmask j (by omega)
        dsimp only [c64]
        cases hb4 : (chunkMask chunkX chunkZ).getLsbD 4
        · simp only [Bool.false_eq_true, ↓reduceIte, hbase j hj, hj5, ↓reduceDIte]
          rw [← hbit, BitVec.getLsbD_xor, hmj, Bool.xor_false]
        · simp only [↓reduceIte, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto,
            Function.update_of_ne hne4, hbase j hj, hj5, ↓reduceDIte]
          rw [← hbit, BitVec.getLsbD_xor, hmj, Bool.xor_false]
    · have hne4 : (⟨j, hj⟩ : Fin 64) ≠ (4 : Fin 64) := fun h => by
        have hv : j = 4 := congrArg Fin.val h
        omega
      have hhigh : cHigh.eval affineLUTInterp
          (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨j - 5, by omega⟩ =
          world.getLsbD j := by
        have h' := congrArg (fun v => v.getLsbD (j - 5)) hg
        simp only [getLsbD_bvOfFn, show j - 5 < 59 by omega, ↓reduceDIte,
          BitVec.getLsbD_extractLsb', decide_true, Bool.true_and] at h'
        rwa [show 5 + (j - 5) = j by omega] at h'
      dsimp only [c64]
      cases hb4 : (chunkMask chunkX chunkZ).getLsbD 4
      · simp only [Bool.false_eq_true, ↓reduceIte, hbase j hj, hj5, ↓reduceDIte, hhigh]
      · simp only [↓reduceIte, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto,
          Function.update_of_ne hne4, hbase j hj, hj5, ↓reduceDIte, hhigh]
  refine ⟨fun N decode => ConcreteUFast u64 4096 N 64 decode, rfl, rs.prod, hpos, ?_, ?_⟩
  · have hcast : (rs.prod : ℝ) ≤ ((2 ^ 58 : Nat) : ℝ) := Nat.cast_le.mpr hle
    simpa [Nat.cast_pow] using hcast
  · let R : GuessInversion (decorationObs chunkX chunkZ) (Fin rs.prod) :=
      { reconstruct := spec.eval
        witness := fun w => Classical.choose (hex w)
        complete := fun w => Classical.choose_spec (hex w) }
    exact ⟨R, rs, rfl, spec, hcost64, fun o g => rfl⟩

lemma even_even_high59_unranker (chunkX chunkZ : u64)
    (hx : 2 ∣ chunkX.toNat) (hz : 2 ∣ chunkZ.toNat) :
    High59Unranker chunkX chunkZ 4096 := by
  have hwidth : digitWidth [2 ^ 58] = 58 := by
    simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
  let wireEvenHigh : Fin 59 → Fin (64 + digitWidth [2 ^ 58]) := fun i =>
    if i.val = 0 then Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64)
    else Fin.natAdd 64 ⟨i.val - 1, by rw [hwidth]; omega⟩
  let cHigh : LUTCircuit (64 + digitWidth [2 ^ 58]) 59 :=
    (xorConstInto ((chunkMask chunkX chunkZ).getLsbD 5) (0 : Fin 59)).comp
      (Cslib.Circuits.Circuit.wiring _ wireEvenHigh)
  refine ⟨[2 ^ 58], cHigh, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · dsimp only [cHigh]
    rw [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring, cost_xorConstInto]
    omega
  · intro world
    have hlt : world.toNat / 64 < [2 ^ 58].prod := by
      have hw := world.isLt
      simp only [List.prod_singleton]
      omega
    refine ⟨⟨world.toNat / 64, hlt⟩, ?_⟩
    have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 1)
      (by simpa using hx) (by simpa using hz)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, BitVec.getLsbD_extractLsb', decide_true,
      Bool.true_and, cHigh, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto,
      Cslib.Circuits.Circuit.eval_wiring]
    by_cases hi0 : i = 0
    · subst hi0
      change (Function.update _ (0 : Fin 59) _) (0 : Fin 59) = _
      rw [Function.update_self]
      have hw0 : wireEvenHigh (0 : Fin 59) = Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64) := rfl
      rw [Function.comp_apply, hw0, inputWires_castAdd]
      have hbit5 := congrArg (fun v => v.getLsbD 5) hlow
      simp only [BitVec.getLsbD_setWidth, show (5 : Nat) < 1 + 5 by omega, decide_true,
        Bool.true_and, BitVec.getLsbD_xor] at hbit5
      change ((chunkMask chunkX chunkZ).getLsbD 5 ^^
        (decorationSeed world chunkX chunkZ).getLsbD 5) = world.getLsbD (5 + 0)
      rw [Bool.xor_comm, show 5 + 0 = 5 by omega]
      exact hbit5
    · have hne0 : (⟨i, hi⟩ : Fin 59) ≠ (0 : Fin 59) := fun h => hi0 (congrArg Fin.val h)
      rw [Function.update_of_ne hne0]
      simp only [Function.comp_apply, wireEvenHigh, hi0, ↓reduceIte, inputWires_natAdd,
        digitBits_singleton]
      change (world.toNat / 2 ^ 6).testBit (i - 1) = world.getLsbD (5 + i)
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        ← BitVec.testBit_toNat, show 6 + (i - 1) = 5 + i by omega]
