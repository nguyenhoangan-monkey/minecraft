module

public import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.SeedSpace
import Mathlib.Tactic.Lemma

open Cslib.Circuits

/--
The mask `16 * chunkX + 16 * chunkZ` always has four trailing zeros. Bit 4 is
the XOR of the two chunk parities: it is set exactly when one coordinate is
odd and the other is even. An even coordinate is divisible by 2, which is the
hypothesis that lets the 2-adic argument read one extra bit of the world seed.
-/
theorem mask_low_bits_spec (chunkX chunkZ : u64) :
    let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
    (∀ j < 4, mask.getLsbD j = false) ∧
    mask.getLsbD 4 = (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) ∧
    (chunkX.getLsbD 0 = false → 2 ∣ chunkX.toNat) ∧
    (chunkZ.getLsbD 0 = false → 2 ∣ chunkZ.toNat) := by
  dsimp only
  have h16 : (16 : u64).toNat = 16 := rfl
  have hmod32 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32 =
      (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, h16]
    have h1 : ((16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 2 ^ 64) % 32 =
        (16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 32 :=
      Nat.mod_mod_of_dvd _ (by decide)
    rw [h1, Nat.add_mod,
      Nat.mod_mod_of_dvd (16 * chunkX.toNat) (by decide : 32 ∣ 2 ^ 64),
      Nat.mod_mod_of_dvd (16 * chunkZ.toNat) (by decide : 32 ∣ 2 ^ 64),
      ← Nat.add_mod]
    omega
  have hdiv2 : ∀ {x : u64}, x.getLsbD 0 = false → 2 ∣ x.toNat := by
    intro x hx
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
      Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not] at hx
    omega
  refine ⟨?_, ?_, hdiv2, hdiv2⟩
  · have hlow4 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).setWidth 4 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      change ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 2 ^ 4 = 0
      omega
    intro j hj
    have h := congrArg (fun v => v.getLsbD j) hlow4
    simpa [BitVec.getLsbD_setWidth, hj] using h
  · have hdiv16 : (((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat / 16) % 2 =
        (chunkX.toNat % 2 + chunkZ.toNat % 2) % 2 := by
      have hdiv : (((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32) / 16 =
          (((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat / 16) % 2 := by omega
      omega
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 4 : Nat) = 16 by decide,
      Nat.pow_zero, Nat.div_one, hdiv16]
    have hx2 : chunkX.toNat % 2 = 0 ∨ chunkX.toNat % 2 = 1 := by omega
    have hz2 : chunkZ.toNat % 2 = 0 ∨ chunkZ.toNat % 2 = 1 := by omega
    rcases hx2 with hx | hx <;> rcases hz2 with hz | hz <;> simp [hx, hz]

/--
Lift a high-59 unranker to a full `decorationSeed` decoder.

The low 5 bits of the world seed are recovered from `decorationSeed XOR mask`.
When the two chunk coordinates have opposite parity, bit 4 of that recovered
value is flipped, so the lift spends two extra gates on `xorConstInto`. The
guess count is unchanged: at most `2^58`.
-/
public theorem decoration_seed_of_high59_unranker (chunkX chunkZ : u64) {budget maxGates : Nat}
    (hfit : budget + (if ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 then 2 else 0) ≤
      maxGates)
    (hunrank : High59Unranker chunkX chunkZ budget) :
    DecorationSeedTheorem chunkX chunkZ maxGates ((2 : ℝ) ^ (58 : ℕ)) := by
  let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
  obtain ⟨hmask, _, _, _⟩ := mask_low_bits_spec chunkX chunkZ
  obtain ⟨rs, cHigh, hpos, hle, hcost, hsurj⟩ := hunrank
  let low5 : LUTCircuit (64 + digitWidth rs) 5 :=
    Circuit.wiring _ fun i : Fin 5 =>
      Fin.castAdd (digitWidth rs) ⟨i.val, by omega⟩
  let base64 : LUTCircuit (64 + digitWidth rs) 64 := low5.append cHigh
  let c64 : LUTCircuit (64 + digitWidth rs) 64 :=
    if mask.getLsbD 4 then (xorConstInto true (4 : Fin 64)).comp base64 else base64
  have hfit' : budget + (if mask.getLsbD 4 then 2 else 0) ≤ maxGates := by
    simpa [mask] using hfit
  have hcost64 : c64.program.cost affineLUTCost ≤ maxGates := by
    dsimp only [c64, base64, low5]
    cases hb4 : mask.getLsbD 4
    · simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hfit'
      rw [ite_eq_right (fun h => Bool.false_ne_true h),
        Circuit.cost_append, Circuit.cost_wiring, Nat.zero_add]
      exact hcost.trans hfit'
    · simp only [hb4, ↓reduceIte] at hfit'
      rw [ite_eq_left rfl, Circuit.cost_comp, Circuit.cost_append,
        Circuit.cost_wiring, cost_xorConstInto, Nat.zero_add]
      omega
  let spec : AffineLUTSpec u64 rs 64 := ⟨c64⟩
  have hex : ∀ world : u64, ∃ g : Fin rs.prod,
      spec.eval (decorationObs chunkX chunkZ world) g = world := by
    intro world
    obtain ⟨g, hg⟩ := hsurj world
    refine ⟨g, ?_⟩
    have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0)
      (Nat.one_dvd _) (Nat.one_dvd _)
    have hbase : ∀ (i : Nat) (hi : i < 64),
        base64.eval affineLUTInterp
          (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i, hi⟩ =
          if hi5 : i < 5 then (decorationSeed world chunkX chunkZ).getLsbD i
          else cHigh.eval affineLUTInterp
            (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i - 5, by omega⟩ := by
      intro i hi
      dsimp only [base64, low5]
      rw [Circuit.eval_append]
      by_cases hi5 : i < 5
      · simp only [hi5, ↓reduceDIte]
        rw [append_val_lt _ _ i hi hi5, Circuit.eval_wiring,
          Function.comp_apply, inputWires_castAdd]
        rfl
      · simp only [hi5, ↓reduceDIte]
        exact append_val_ge _ _ i hi (by omega)
    have hc64 : ∀ (i : Nat) (hi : i < 64),
        c64.eval affineLUTInterp
          (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i, hi⟩ =
          ((if i = 4 then mask.getLsbD 4 else false) ^^
            base64.eval affineLUTInterp
              (inputWires rs (decorationSeed world chunkX chunkZ) g) ⟨i, hi⟩) := by
      intro i hi
      dsimp only [c64]
      cases hb4 : mask.getLsbD 4
      · simp only [Bool.false_eq_true, ↓reduceIte, ite_self, Bool.false_xor]
      · simp only [↓reduceIte, Circuit.eval_comp, eval_xorConstInto]
        by_cases hi4 : i = 4
        · subst hi4
          simp only
          change (Function.update _ (4 : Fin 64) _) (4 : Fin 64) = _
          rw [Function.update_self]
          rfl
        · have hne4 : (⟨i, hi⟩ : Fin 64) ≠ (4 : Fin 64) := fun h => hi4 (congrArg Fin.val h)
          simp only [Function.update_of_ne hne4, ite_eq_right hi4, Bool.false_xor]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [spec, AffineLUTSpec.eval, decorationObs, getLsbD_bvOfFn, hj, ↓reduceDIte]
    rw [hc64 j hj, hbase j hj]
    by_cases hj5 : j < 5
    · simp only [hj5, ↓reduceDIte]
      have hbit : (decorationSeed world chunkX chunkZ ^^^ mask).getLsbD j = world.getLsbD j := by
        have h' := congrArg (fun v => v.getLsbD j) hlow
        simpa [mask, BitVec.getLsbD_setWidth, hj5] using h'
      have hmj : (if j = 4 then mask.getLsbD 4 else false) = mask.getLsbD j := by
        by_cases hj4 : j = 4
        · simp [hj4]
        · simpa [mask, hj4] using hmask j (by omega)
      rw [hmj, ← hbit, BitVec.getLsbD_xor, Bool.xor_comm]
    · have hj4 : j ≠ 4 := by omega
      simp only [hj5, hj4, ↓reduceDIte, ↓reduceIte, Bool.false_xor]
      have h' := congrArg (fun v => v.getLsbD (j - 5)) hg
      simp only [getLsbD_bvOfFn, show j - 5 < 59 by omega, ↓reduceDIte,
        BitVec.getLsbD_extractLsb', decide_true, Bool.true_and] at h'
      rwa [show 5 + (j - 5) = j by omega] at h'
  refine ⟨fun N decode => ConcreteUFast u64 maxGates N 64 decode, rfl, rs.prod, hpos, ?_, ?_⟩
  · have hcast : (rs.prod : ℝ) ≤ ((2 ^ 58 : Nat) : ℝ) := Nat.cast_le.mpr hle
    have hpow : ((2 ^ 58 : Nat) : ℝ) = (2 : ℝ) ^ (58 : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hcast.trans_eq hpow
  · let R : GuessInversion (decorationObs chunkX chunkZ) (Fin rs.prod) :=
      { reconstruct := spec.eval
        witness := fun w => Classical.choose (hex w)
        complete := fun w => Classical.choose_spec (hex w) }
    exact ⟨R, rs, rfl, spec, hcost64, fun o g => rfl⟩

/--
When both chunk coordinates are even, bits `0..5` of the world seed are
readable from `decorationSeed`. The remaining 58 bits are the guess, and bit 5
of the high-59 target is recovered by XOR with `mask[5]`. The circuit costs
two gates.
-/
public theorem even_even_high59_unranker (chunkX chunkZ : u64)
    (hx : 2 ∣ chunkX.toNat) (hz : 2 ∣ chunkZ.toNat) :
    High59Unranker chunkX chunkZ 2 := by
  let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
  have hwidth : digitWidth [2 ^ 58] = 58 := by
    simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
  let wireEvenHigh : Fin 59 → Fin (64 + digitWidth [2 ^ 58]) := fun i =>
    if i.val = 0 then Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64)
    else Fin.natAdd 64 ⟨i.val - 1, by rw [hwidth]; omega⟩
  let cHigh : LUTCircuit (64 + digitWidth [2 ^ 58]) 59 :=
    (xorConstInto (mask.getLsbD 5) (0 : Fin 59)).comp
      (Circuit.wiring _ wireEvenHigh)
  refine ⟨[2 ^ 58], cHigh, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · dsimp only [cHigh]
    rw [Circuit.cost_comp, Circuit.cost_wiring, cost_xorConstInto]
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
      Bool.true_and, cHigh, Circuit.eval_comp, eval_xorConstInto,
      Circuit.eval_wiring]
    by_cases hi0 : i = 0
    · subst hi0
      change (Function.update _ (0 : Fin 59) _) (0 : Fin 59) = _
      rw [Function.update_self]
      have hw0 : wireEvenHigh (0 : Fin 59) = Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64) :=
        rfl
      rw [Function.comp_apply, hw0, inputWires_castAdd]
      have hbit5 := congrArg (fun v => v.getLsbD 5) hlow
      simp only [BitVec.getLsbD_setWidth, show (5 : Nat) < 1 + 5 by omega, decide_true,
        Bool.true_and, BitVec.getLsbD_xor] at hbit5
      change (mask.getLsbD 5 ^^ (decorationSeed world chunkX chunkZ).getLsbD 5) =
        world.getLsbD (5 + 0)
      rw [Bool.xor_comm, show 5 + 0 = 5 by omega]
      exact hbit5
    · have hne0 : (⟨i, hi⟩ : Fin 59) ≠ (0 : Fin 59) := fun h => hi0 (congrArg Fin.val h)
      rw [Function.update_of_ne hne0]
      simp only [Function.comp_apply, wireEvenHigh, hi0, ↓reduceIte, inputWires_natAdd,
        digitBits_singleton]
      change (world.toNat / 2 ^ 6).testBit (i - 1) = world.getLsbD (5 + i)
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        ← BitVec.testBit_toNat, show 6 + (i - 1) = 5 + i by omega]

/--
Even-even chunks already satisfy the `4096`-gate, `2^58`-guess decoration
theorem. Both coordinates even make `mask[4] = 0`, so the high-59 lift spends
no extra gates.
-/
public theorem decoration_seed_even_even (chunkX chunkZ : u64)
    (hx : 2 ∣ chunkX.toNat) (hz : 2 ∣ chunkZ.toNat) :
    DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) := by
  have hbit4 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 = false := by
    obtain ⟨_, h4, _, _⟩ := mask_low_bits_spec chunkX chunkZ
    have hx0 : chunkX.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
      exact decide_eq_false (by omega)
    have hz0 : chunkZ.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
      exact decide_eq_false (by omega)
    rw [h4, hx0, hz0]
    rfl
  refine decoration_seed_of_high59_unranker chunkX chunkZ (budget := 2) (maxGates := 4096) ?_
    (even_even_high59_unranker chunkX chunkZ hx hz)
  rw [hbit4]
  decide
