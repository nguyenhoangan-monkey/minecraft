-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 4000000
def High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cHigh.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      bvOfFn (cHigh.eval affineLUTInterp
        (inputWires rs (decorationSeed world chunkX chunkZ) g)) =
        world.extractLsb' 5 59
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
/-- Lift a 59-bit shift `Δ` into bits `5..63` of a `u64` (bits `0..4` are `false`). -/
def oddOddShift5 (Δ : BitVec 59) : u64 :=
  bvOfFn fun j : Fin 64 => if j.val < 5 then false else Δ.getLsbD (j.val - 5)

/-- Low-5-bit coset index `w.toNat % 32` as `Fin 32`. -/
def oddOddCosetIdx (w : u64) : Fin 32 :=
  ⟨w.toNat % 32, Nat.mod_lt _ (by decide)⟩

/-- Canonical bit-5-zero representative of `{w, w ^^^ oddOddShift5 (Δ (oddOddCosetIdx w))}`. -/
def oddOddPerCosetRep (Δ : Fin 32 → BitVec 59) (w : u64) : u64 :=
  if w.getLsbD 5 then w ^^^ oddOddShift5 (Δ (oddOddCosetIdx w)) else w

/-- 58-bit guess index encoding bits `6..63` of `oddOddPerCosetRep Δ w`. -/
def oddOddPerCosetGuess (Δ : Fin 32 → BitVec 59) (w : u64) : Fin [2 ^ 58].prod :=
  ⟨(oddOddPerCosetRep Δ w).toNat / 64, by
    have hw := (oddOddPerCosetRep Δ w).isLt
    simp only [List.prod_singleton]
    omega⟩

/-- All `(coset L, wire k)` pairs (`1 ≤ k ≤ 58`) where `(Δ L).getLsbD k = true` (nodup). -/
def oddOddPerCosetPairs (Δ : Fin 32 → BitVec 59) : List (Fin 32 × Fin 59) :=
  (List.finRange 32).flatMap fun L =>
    (List.finRange 58).filterMap fun j =>
      if (Δ L).getLsbD (j.val + 1) then some (L, ⟨j.val + 1, by omega⟩) else none

/-- Four consecutive `next64` outputs produced from `xSetSeed world`. -/
def oddOddRngSteps (world : u64) : u64 × u64 × u64 × u64 :=
  let (r0, s1) := next64.run (xSetSeed world)
  let (r1, s2) := next64.run s1
  let (r2, s3) := next64.run s2
  let (r3, _)  := next64.run s3
  (r0, r1, r2, r3)

/-- Chunk-independent odd-odd bit-5 RNG residual: `a(world)[1] ^^ b(world)[1] = r1[33] ^^ r3[33]`. -/
def oddOddRngBit1Parity (world : u64) : Bool :=
  let (_, r1, _, r3) := oddOddRngSteps world
  r1.getLsbD 33 ^^ r3.getLsbD 33

/-- Exact gate cost (`1` or `3`) to recover `world[5]` from `cPar` via `o[5] ^^ mask5 ^^ cPar`. -/
def oddOddBit5NormCost (chunkX chunkZ : u64) : Nat :=
  if !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) then 3 else 1
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
lemma odd_odd_per_coset_low_weight_shift (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    ∃ Δ : Fin 32 → BitVec 59,
      (∀ L : Fin 32, (Δ L).getLsbD 0 = true) ∧
      (oddOddPerCosetPairs Δ).length ≤ 96 ∧
      ∀ world : u64,
        decorationSeed world chunkX chunkZ ≠
          decorationSeed (world ^^^ oddOddShift5 (Δ (oddOddCosetIdx world))) chunkX chunkZ := sorry

lemma odd_odd_per_coset_parity_separator (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true)
    (Δ : Fin 32 → BitVec 59)
    (hΔ0 : ∀ L : Fin 32, (Δ L).getLsbD 0 = true)
    (hwt : (oddOddPerCosetPairs Δ).length ≤ 96)
    (hcf : ∀ world : u64,
      decorationSeed world chunkX chunkZ ≠
        decorationSeed (world ^^^ oddOddShift5 (Δ (oddOddCosetIdx world))) chunkX chunkZ) :
    ∃ cPar : LUTCircuit (64 + digitWidth [2 ^ 58]) 1,
      cPar.program.cost affineLUTCost + 62 + (oddOddPerCosetPairs Δ).length +
          oddOddBit5NormCost chunkX chunkZ ≤ 4096 ∧
      ∀ world : u64,
        cPar.eval affineLUTInterp
          (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
            (oddOddPerCosetGuess Δ world)) 0 =
          oddOddRngBit1Parity world := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096 :=
by
  -- [s1] Strategy C: exact 5-bit coset invariance and chunk-normalized bit-5 RNG parity.
  have hbit5_spec : ∀ world : u64,
      (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5 ∧
      world.getLsbD 5 =
        ((decorationSeed world chunkX chunkZ).getLsbD 5 ^^
          !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^
          oddOddRngBit1Parity world) := by
    intro world
    have hmod2 : ∀ {u : u64}, u.getLsbD 0 = true → u.toNat % 2 = 1 := by
      intro u hu
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        Nat.pow_zero, Nat.div_one, decide_eq_true_eq] at hu
      exact hu
    have hmod4 : ∀ {u : u64}, u.getLsbD 0 = true →
        u.toNat % 4 = 1 + 2 * (u.getLsbD 1).toNat := by
      intro u hu
      have h0 := hmod2 hu
      have h1 : (u.toNat / 2) % 2 = (u.getLsbD 1).toNat := by
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
        cases h : decide ((u.toNat / 2) % 2 = 1)
        · simp only [decide_eq_false_iff_not] at h
          simp; omega
        · simp only [decide_eq_true_eq] at h
          simp [h]
      omega
    have hlow5 : (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5 := by
      let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
      have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0)
        (Nat.one_dvd _) (Nat.one_dvd _)
      have hx2 := hmod2 hx
      have hz2 := hmod2 hz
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
    refine ⟨hlow5, ?_⟩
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
    have hlong_bits : ∀ (hi32 lo32 : BitVec 32),
        let v : u64 := ((hi32.signExtend 64 <<< 32) + lo32.signExtend 64) ||| 1
        v.getLsbD 0 = true ∧ v.getLsbD 1 = lo32.getLsbD 1 := by
      intro hi32 lo32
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
    have ha_bits := hlong_bits ((p0.1 >>> 32).truncate 32) ((p1.1 >>> 32).truncate 32)
    have hb_bits := hlong_bits ((p2.1 >>> 32).truncate 32) ((p3.1 >>> 32).truncate 32)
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
      rw [hbit, hMmod64, hmod4 hx, hmod4 ha0, hmod4 hz, hmod4 hb0]
      cases chunkX.getLsbD 1 <;> cases chunkZ.getLsbD 1 <;>
        cases a.getLsbD 1 <;> cases b.getLsbD 1 <;> decide
    have hD5 : (decorationSeed world chunkX chunkZ).getLsbD 5 =
        (M.getLsbD 5 ^^ world.getLsbD 5) := by
      rw [hD_eq, BitVec.getLsbD_xor]
    rw [hD5, hMbit5, ha1, hb1, hpar_eq]
    cases chunkX.getLsbD 1 <;> cases chunkZ.getLsbD 1 <;>
      cases p1.1.getLsbD 33 <;> cases p3.1.getLsbD 33 <;> cases world.getLsbD 5 <;> rfl

  -- [s2] Strategy A + C: 62-gate gated 5-to-32 demux + sparse per-coset shift lifting.
  have hlift_per_coset :
      ∀ (Δ : Fin 32 → BitVec 59) (mask5 : Bool) (par : u64 → Bool)
        (cPar : LUTCircuit (64 + digitWidth [2 ^ 58]) 1),
        (∀ world : u64, (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5) →
        (∀ world : u64, world.getLsbD 5 =
          ((decorationSeed world chunkX chunkZ).getLsbD 5 ^^ mask5 ^^ par world)) →
        cPar.program.cost affineLUTCost + 62 + (oddOddPerCosetPairs Δ).length +
          (if mask5 then 3 else 1) ≤ 4096 →
        (∀ world : u64,
          cPar.eval affineLUTInterp
            (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
              (oddOddPerCosetGuess Δ world)) 0 = par world) →
        High59Unranker chunkX chunkZ 4096 := by
    intro Δ mask5 par cPar hlow5 hbit5 hcost heval
    have hwidth : digitWidth [2 ^ 58] = 58 := by
      simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
    have hcost_xorInto : ∀ {m : Nat} (i k : Fin m),
        (xorInto i k).program.cost affineLUTCost = 1 := by
      intro m i k
      simp [xorInto, updateWire, affineLUTCost]
    have heval_xorInto_of_ne : ∀ {m : Nat} (i k : Fin m), i ≠ k → ∀ (x : Fin m → Bool),
        (xorInto i k).eval affineLUTInterp x = Function.update x k (x k ^^ x i) := by
      intro m i k hik x
      have h := eval_xorList [i] k (by simp [hik.symm]) x
      simpa [xorList, parity, Cslib.Circuits.Circuit.eval_comp,
        Cslib.Circuits.Circuit.eval_wiring] using h
    -- 2-gate demux cell `(x, b) ↦ (x && !b, x && b)`.
    let demuxCell : LUTCircuit 2 2 :=
      ⟨.gate (.gate .empty ⟨.gate .and, pairWires (.input 0) (.input 1)⟩)
             ⟨.gate .xor, pairWires (.input 0) (.gate 0)⟩,
       fun j => if j.val = 0 then .gate 1 else .gate 0⟩
    have hcost_demuxCell : demuxCell.program.cost affineLUTCost = 2 := by
      simp [demuxCell, affineLUTCost]
    have heval_demuxCell : ∀ (v : Fin 2 → Bool) (j : Fin 2),
        demuxCell.eval affineLUTInterp v j =
          if j.val = 0 then v 0 && !v 1 else v 0 && v 1 := by
      intro v j
      rcases j with ⟨j, hj⟩
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · change (v 0 ^^ (v 0 && v 1)) = (v 0 && !v 1)
        cases v 0 <;> cases v 1 <;> rfl
      · rfl
    -- Layer of `k` demux cells sharing control wire `k` (cost `2 * k`).
    let demuxCells : (k : Nat) → LUTCircuit (k + 1) (2 * k) :=
      Nat.rec (motive := fun k => LUTCircuit (k + 1) (2 * k))
        (Cslib.Circuits.Circuit.wiring _ Fin.elim0)
        (fun k ih =>
          let prev : LUTCircuit (k + 2) (2 * k) :=
            ih.comp (Cslib.Circuits.Circuit.wiring _ fun i : Fin (k + 1) =>
              if h : i.val < k then ⟨i.val, by omega⟩ else Fin.last (k + 1))
          let cur : LUTCircuit (k + 2) 2 :=
            demuxCell.comp (Cslib.Circuits.Circuit.wiring _ fun j : Fin 2 =>
              if j.val = 0 then ⟨k, by omega⟩ else Fin.last (k + 1))
          prev.append cur)
    have hcost_demuxCells : ∀ k : Nat, (demuxCells k).program.cost affineLUTCost = 2 * k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change ((demuxCells k).comp _ |>.append (demuxCell.comp _)).program.cost affineLUTCost =
          2 * (k + 1)
        rw [Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_comp,
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring,
          Cslib.Circuits.Circuit.cost_wiring, ih, hcost_demuxCell]
        omega
    have heval_demuxCells : ∀ (k : Nat) (v : Fin (k + 1) → Bool) (i : Fin (2 * k)),
        (demuxCells k).eval affineLUTInterp v i =
          if i.val % 2 = 0 then v ⟨i.val / 2, by omega⟩ && !v (Fin.last k)
          else v ⟨i.val / 2, by omega⟩ && v (Fin.last k) := by
      intro k
      induction k with
      | zero => intro v i; exact Fin.elim0 i
      | succ k ih =>
        intro v i
        rcases i with ⟨i, hi_lt⟩
        change ((demuxCells k).comp _ |>.append (demuxCell.comp _)).eval affineLUTInterp v
          ⟨i, hi_lt⟩ = _
        rw [Cslib.Circuits.Circuit.eval_append]
        by_cases hi : i < 2 * k
        · rw [append_val_lt _ _ i hi_lt hi, Cslib.Circuits.Circuit.eval_comp,
            Cslib.Circuits.Circuit.eval_wiring, ih]
          have hdiv : i / 2 < k := by omega
          simp [hdiv]
        · have hi_ge : 2 * k ≤ i := by omega
          rw [append_val_ge _ _ i hi_lt hi_ge, Cslib.Circuits.Circuit.eval_comp,
            Cslib.Circuits.Circuit.eval_wiring, heval_demuxCell]
          have hdiv : i / 2 = k := by omega
          have hcases : i = 2 * k ∨ i = 2 * k + 1 := by omega
          rcases hcases with heq | heq
          · have hsub : i - 2 * k = 0 := by omega
            have hmod : i % 2 = 0 := by omega
            simp [hsub, hmod, hdiv]
          · have hsub : i - 2 * k = 1 := by omega
            have hmod : i % 2 ≠ 0 := by omega
            simp [hsub, hmod, hdiv]
    -- Recursive gated `d`-to-`2^d` demux on `(b_0, ..., b_{d-1}, s)` (cost `2 * (2^d - 1)`).
    let gatedDemux : (d : Nat) → LUTCircuit (d + 1) (2 ^ d) :=
      Nat.rec (motive := fun d => LUTCircuit (d + 1) (2 ^ d))
        (Cslib.Circuits.Circuit.wiring _ id)
        (fun d ih =>
          let tail : LUTCircuit (d + 2) (2 ^ d) :=
            ih.comp (Cslib.Circuits.Circuit.wiring _ fun i : Fin (d + 1) => ⟨i.val + 1, by omega⟩)
          let b0 : LUTCircuit (d + 2) 1 :=
            Cslib.Circuits.Circuit.wiring _ fun _ => (0 : Fin (d + 2))
          let split : LUTCircuit (d + 2) (2 * 2 ^ d) :=
            (demuxCells (2 ^ d)).comp (tail.append b0)
          (Cslib.Circuits.Circuit.wiring _ fun i : Fin (2 ^ (d + 1)) =>
            i.cast (by rw [Nat.pow_succ, Nat.mul_comm])).comp split)
    have hcost_gatedDemux : ∀ d : Nat,
        (gatedDemux d).program.cost affineLUTCost = 2 * (2 ^ d - 1) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        change ((Cslib.Circuits.Circuit.wiring _ _).comp
          ((demuxCells (2 ^ d)).comp (((gatedDemux d).comp _).append _))).program.cost
            affineLUTCost = 2 * (2 ^ (d + 1) - 1)
        rw [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring,
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_append,
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring,
          Cslib.Circuits.Circuit.cost_wiring, ih, hcost_demuxCells]
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
    have hbits_cons : ∀ {d : Nat} (x : Fin (d + 1) → Bool),
        bitsToNat x = 2 * bitsToNat (fun i : Fin d => x ⟨i.val + 1, by omega⟩) + (x 0).toNat := by
      intro d x
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_bitsToNat]
      cases j with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
        cases hx0 : x 0 <;> simp [hx0, Nat.testBit_eq_decide_div_mod_eq]
      | succ j =>
        have htb : ∀ (N : Nat) (b : Bool), (2 * N + b.toNat).testBit (j + 1) = N.testBit j := by
          intro N b
          simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ]
          have hdiv : (2 * N + b.toNat) / (2 ^ j * 2) = N / 2 ^ j := by
            rw [Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
            have : (2 * N + b.toNat) / 2 = N := by
              cases b
              · simp
              · simp; omega
            rw [this]
          simp only [hdiv]
        rw [htb, testBit_bitsToNat]
        by_cases hj : j < d
        · simp [hj, show j + 1 < d + 1 by omega]
        · simp [hj, show ¬(j + 1 < d + 1) by omega]
    have heval_gatedDemux : ∀ (d : Nat) (v : Fin (d + 1) → Bool) (L : Fin (2 ^ d)),
        (gatedDemux d).eval affineLUTInterp v L =
          (v (Fin.last d) && decide (L.val = bitsToNat (fun i : Fin d => v i.castSucc))) := by
      intro d
      induction d with
      | zero =>
        intro v L
        have hL : L = 0 := Fin.ext (by have := L.isLt; simp at this; omega)
        subst hL
        simp [gatedDemux, Cslib.Circuits.Circuit.eval_wiring, bitsToNat, Fin.last]
      | succ d ih =>
        intro v L
        change ((Cslib.Circuits.Circuit.wiring _ _).comp
          ((demuxCells (2 ^ d)).comp
            (((gatedDemux d).comp _).append _))).eval affineLUTInterp v L = _
        rw [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring,
          Function.comp_apply, Cslib.Circuits.Circuit.eval_comp, heval_demuxCells]
        have hLlt : L.val < 2 ^ d * 2 := by simpa [Nat.pow_succ] using L.isLt
        have hdiv : L.val / 2 < 2 ^ d := by omega
        have hlast : (((gatedDemux d).comp
            (Cslib.Circuits.Circuit.wiring _ fun i : Fin (d + 1) => ⟨i.val + 1, by omega⟩)).append
            (Cslib.Circuits.Circuit.wiring _ fun _ : Fin 1 => (0 : Fin (d + 2)))).eval
              affineLUTInterp v (Fin.last (2 ^ d)) = v 0 := by
          rw [Cslib.Circuits.Circuit.eval_append]
          change Fin.append _ _ (Fin.natAdd (2 ^ d) (0 : Fin 1)) = v 0
          rw [Fin.append_right, Cslib.Circuits.Circuit.eval_wiring]
          rfl
        have hhead : (((gatedDemux d).comp
            (Cslib.Circuits.Circuit.wiring _ fun i : Fin (d + 1) => ⟨i.val + 1, by omega⟩)).append
            (Cslib.Circuits.Circuit.wiring _ fun _ : Fin 1 => (0 : Fin (d + 2)))).eval
              affineLUTInterp v ⟨L.val / 2, by omega⟩ =
            (v (Fin.last (d + 1)) &&
              decide (L.val / 2 = bitsToNat (fun i : Fin d => v ⟨i.val + 1, by omega⟩))) := by
          rw [Cslib.Circuits.Circuit.eval_append,
            append_val_lt _ _ (L.val / 2) (by omega) hdiv,
            Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring, ih]
          rfl
        have hcast_val : (L.cast (by rw [Nat.pow_succ, Nat.mul_comm])).val = L.val := rfl
        simp only [hcast_val]
        rw [hhead, hlast]
        rw [hbits_cons (fun i : Fin (d + 1) => v i.castSucc)]
        have hcast0 : v (Fin.castSucc (0 : Fin (d + 1))) = v 0 := rfl
        have hcastTail :
            (fun i : Fin d => v (⟨i.val + 1, by omega⟩ : Fin (d + 1)).castSucc) =
            (fun i : Fin d => v ⟨i.val + 1, by omega⟩) := rfl
        simp only [hcast0, hcastTail]
        set N := bitsToNat (fun i : Fin d => v ⟨i.val + 1, by omega⟩)
        by_cases hmod : L.val % 2 = 0
        · simp only [hmod, ↓reduceIte]
          cases hv0 : v 0
          · simp only [Bool.not_false, Bool.and_true, Bool.toNat_false, Nat.add_zero]
            have heq : (L.val / 2 = N) ↔ (L.val = 2 * N) := by omega
            simp [heq]
          · simp only [Bool.not_true, Bool.and_false, Bool.toNat_true]
            have hne : L.val ≠ 2 * N + 1 := by omega
            simp [hne]
        · simp only [hmod, ↓reduceIte]
          cases hv0 : v 0
          · simp only [Bool.and_false, Bool.toNat_false, Nat.add_zero]
            have hne : L.val ≠ 2 * N := by omega
            simp [hne]
          · simp only [Bool.and_true, Bool.toNat_true]
            have heq : (L.val / 2 = N) ↔ (L.val = 2 * N + 1) := by omega
            simp [heq]
    -- Properties of `oddOddPerCosetPairs Δ` and sparse per-coset shift layer.
    have hpairs_pos : ∀ p ∈ oddOddPerCosetPairs Δ, p.2 ≠ 0 := by
      intro p hp
      simp only [oddOddPerCosetPairs, List.mem_flatMap, List.mem_filterMap,
        List.mem_finRange, true_and] at hp
      rcases hp with ⟨L, j, hj⟩
      by_cases hbit : (Δ L).getLsbD (j.val + 1) = true
      · simp only [hbit, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        intro h0
        have := congrArg Fin.val h0
        simp at this
      · simp [hbit] at hj
    have hpairs_nodup : (oddOddPerCosetPairs Δ).Nodup := by
      rw [oddOddPerCosetPairs, List.nodup_flatMap]
      constructor
      · intro L _
        apply List.Nodup.filterMap _ (List.nodup_finRange 58)
        intro j₁ j₂ b hb₁ hb₂
        simp only [Option.mem_def] at hb₁ hb₂
        by_cases h1 : (Δ L).getLsbD (j₁.val + 1) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hb₁
          by_cases h2 : (Δ L).getLsbD (j₂.val + 1) = true
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hb₂
            have hpair := hb₁.trans hb₂.symm
            have hval := congrArg (fun p : Fin 32 × Fin 59 => p.2.val) hpair
            dsimp only at hval
            exact Fin.ext (by omega)
          · simp [h2] at hb₂
        · simp [h1] at hb₁
      · refine (List.nodup_finRange 32).imp ?_
        intro L₁ L₂ hne p hp₁ hp₂
        simp only [List.mem_filterMap, List.mem_finRange, true_and] at hp₁ hp₂
        rcases hp₁ with ⟨j₁, hj₁⟩
        rcases hp₂ with ⟨j₂, hj₂⟩
        have hp1_eq : p.1 = L₁ := by
          by_cases h1 : (Δ L₁).getLsbD (j₁.val + 1) = true
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hj₁
            rw [← hj₁]
          · simp [h1] at hj₁
        have hp2_eq : p.1 = L₂ := by
          by_cases h2 : (Δ L₂).getLsbD (j₂.val + 1) = true
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hj₂
            rw [← hj₂]
          · simp [h2] at hj₂
        exact hne (hp1_eq.symm.trans hp2_eq)
    have hpairs_mem : ∀ (L : Fin 32) (j : Fin 58),
        (L, ⟨j.val + 1, by omega⟩) ∈ oddOddPerCosetPairs Δ ↔
          (Δ L).getLsbD (j.val + 1) = true := by
      intro L j
      simp only [oddOddPerCosetPairs, List.mem_flatMap, List.mem_filterMap,
        List.mem_finRange, true_and]
      constructor
      · rintro ⟨L', j', hj'⟩
        by_cases hbit : (Δ L').getLsbD (j'.val + 1) = true
        · simp only [hbit, ↓reduceIte, Option.some.injEq] at hj'
          have hL : L' = L := congrArg Prod.fst hj'
          have hjval : j'.val + 1 = j.val + 1 := congrArg (fun p => p.2.val) hj'
          subst hL
          rwa [show j'.val + 1 = j.val + 1 from hjval] at hbit
        · simp [hbit] at hj'
      · intro hbit
        exact ⟨L, j, by simp [hbit]⟩
    let xorLayerOf : List (Fin 32 × Fin 59) → LUTCircuit (32 + 59) (32 + 59) := fun ps =>
      ps.foldr
        (fun p c => (xorInto (Fin.castAdd 59 p.1) (Fin.natAdd 32 p.2)).comp c)
        (Cslib.Circuits.Circuit.wiring _ id)
    have hcost_xorLayerOf : ∀ ps : List (Fin 32 × Fin 59),
        (xorLayerOf ps).program.cost affineLUTCost = ps.length := by
      intro ps
      induction ps with
      | nil => rfl
      | cons p rest ih =>
        simp only [xorLayerOf, List.foldr_cons, Cslib.Circuits.Circuit.cost_comp,
          hcost_xorInto, List.length_cons] at ih ⊢
        omega
    have heval_xorLayerOf : ∀ (ps : List (Fin 32 × Fin 59)),
        (∀ p ∈ ps, p.2 ≠ 0) → ps.Nodup →
        ∀ (L₀ : Fin 32) (v : Fin (32 + 59) → Bool),
          (∀ L : Fin 32, L ≠ L₀ → v (Fin.castAdd 59 L) = false) →
          (∀ L : Fin 32, (xorLayerOf ps).eval affineLUTInterp v (Fin.castAdd 59 L) =
            v (Fin.castAdd 59 L)) ∧
          (xorLayerOf ps).eval affineLUTInterp v (Fin.natAdd 32 0) = v (Fin.natAdd 32 0) ∧
          (∀ k : Fin 59, k ≠ 0 →
            (xorLayerOf ps).eval affineLUTInterp v (Fin.natAdd 32 k) =
              if (L₀, k) ∈ ps then v (Fin.castAdd 59 L₀) ^^ v (Fin.natAdd 32 k)
              else v (Fin.natAdd 32 k)) := by
      intro ps
      induction ps with
      | nil =>
        intro _ _ L₀ v _
        refine ⟨fun L => rfl, rfl, fun k _ => by simp [xorLayerOf, Cslib.Circuits.Circuit.eval_wiring]⟩
      | cons p rest ih =>
        intro hpos hnd L₀ v hone
        have hp_pos : p.2 ≠ 0 := hpos p List.mem_cons_self
        have hrest_pos : ∀ q ∈ rest, q.2 ≠ 0 := fun q hq => hpos q (List.mem_cons_of_mem p hq)
        rw [List.nodup_cons] at hnd
        obtain ⟨hp_not_mem, hrest_nd⟩ := hnd
        obtain ⟨ih_cast, ih_zero, ih_pos⟩ := ih hrest_pos hrest_nd L₀ v hone
        have hne_cn : ∀ (L : Fin 32) (k : Fin 59), Fin.castAdd 59 L ≠ Fin.natAdd 32 k := by
          intro L k h
          have := congrArg Fin.val h
          simp at this
          omega
        have hstep : (xorLayerOf (p :: rest)).eval affineLUTInterp v =
            Function.update ((xorLayerOf rest).eval affineLUTInterp v) (Fin.natAdd 32 p.2)
              ((xorLayerOf rest).eval affineLUTInterp v (Fin.natAdd 32 p.2) ^^
                (xorLayerOf rest).eval affineLUTInterp v (Fin.castAdd 59 p.1)) := by
          simp only [xorLayerOf, List.foldr_cons, Cslib.Circuits.Circuit.eval_comp]
          exact heval_xorInto_of_ne _ _ (hne_cn p.1 p.2) _
        refine ⟨?_, ?_, ?_⟩
        · intro L
          rw [hstep, Function.update_of_ne (hne_cn L p.2), ih_cast L]
        · have hne0 : Fin.natAdd 32 (0 : Fin 59) ≠ Fin.natAdd 32 p.2 := fun h =>
            hp_pos (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          rw [hstep, Function.update_of_ne hne0, ih_zero]
        · intro k hk
          by_cases hkp : k = p.2
          · subst hkp
            rw [hstep, Function.update_self, ih_cast p.1]
            by_cases hp1 : p.1 = L₀
            · have hp_eq : p = (L₀, p.2) := Prod.ext hp1 rfl
              have hnot_rest : (L₀, p.2) ∉ rest := hp_eq ▸ hp_not_mem
              have hmem_head : (L₀, p.2) ∈ p :: rest := by rw [hp_eq]; exact List.mem_cons_self
              have hih := ih_pos p.2 hk
              simp only [hnot_rest, ↓reduceIte] at hih
              simp only [hmem_head, ↓reduceIte]
              rw [hih, hp1, Bool.xor_comm]
            · rw [hone p.1 hp1, Bool.xor_false, ih_pos p.2 hk]
              have hne_pair : (L₀, p.2) ≠ p := fun h => hp1 (congrArg Prod.fst h).symm
              simp [List.mem_cons, hne_pair]
          · have hne_k : Fin.natAdd 32 k ≠ Fin.natAdd 32 p.2 := fun h =>
              hkp (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            rw [hstep, Function.update_of_ne hne_k, ih_pos k hk]
            have hne_pair : (L₀, k) ≠ p := fun h => hkp (congrArg Prod.snd h)
            simp [List.mem_cons, hne_pair]
    let applyPerCosetShifts : LUTCircuit (32 + 59) 59 :=
      (Cslib.Circuits.Circuit.wiring _ fun i : Fin 59 => Fin.natAdd 32 i).comp
        (xorLayerOf (oddOddPerCosetPairs Δ))
    -- Zero-duplication 3-stage assembly of `cHigh`.
    let n := 64 + digitWidth [2 ^ 58]
    let o5 : LUTCircuit n 1 :=
      Cslib.Circuits.Circuit.wiring _ fun _ => Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64)
    let xored : LUTCircuit n 2 :=
      (xorInto (1 : Fin 2) (0 : Fin 2)).comp (cPar.append o5)
    let withMask : LUTCircuit n 2 :=
      if mask5 then (xorConstInto true (0 : Fin 2)).comp xored else xored
    let cSel : LUTCircuit n 1 :=
      (Cslib.Circuits.Circuit.wiring _ fun _ : Fin 1 => (0 : Fin 2)).comp withMask
    have hcost_cSel : cSel.program.cost affineLUTCost =
        cPar.program.cost affineLUTCost + (if mask5 then 3 else 1) := by
      dsimp only [cSel, withMask, xored, o5]
      cases mask5
      · rw [ite_eq_right (fun h => Bool.false_ne_true h),
          ite_eq_right (fun h => Bool.false_ne_true h),
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring,
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_append,
          Cslib.Circuits.Circuit.cost_wiring, hcost_xorInto]
      · rw [ite_eq_left rfl, ite_eq_left rfl,
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring,
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_comp,
          Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_wiring,
          hcost_xorInto, cost_xorConstInto]
    have heval_cSel : ∀ world : u64,
        cSel.eval affineLUTInterp
          (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
            (oddOddPerCosetGuess Δ world)) 0 = world.getLsbD 5 := by
      intro world
      have hxored0 : xored.eval affineLUTInterp
          (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
            (oddOddPerCosetGuess Δ world)) 0 =
          (par world ^^ (decorationSeed world chunkX chunkZ).getLsbD 5) := by
        dsimp only [xored, o5]
        rw [Cslib.Circuits.Circuit.eval_comp, heval_xorInto_of_ne (1 : Fin 2) (0 : Fin 2) (by decide)]
        rw [Function.update_self, Cslib.Circuits.Circuit.eval_append]
        have h0 : Fin.append
            (cPar.eval affineLUTInterp (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
              (oddOddPerCosetGuess Δ world)))
            ((Cslib.Circuits.Circuit.wiring _ fun _ : Fin 1 =>
              Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64)).eval affineLUTInterp
              (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
                (oddOddPerCosetGuess Δ world))) (0 : Fin 2) = par world := by
          change Fin.append _ _ (Fin.castAdd 1 (0 : Fin 1)) = par world
          rw [Fin.append_left]
          exact heval world
        have h1 : Fin.append
            (cPar.eval affineLUTInterp (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
              (oddOddPerCosetGuess Δ world)))
            ((Cslib.Circuits.Circuit.wiring _ fun _ : Fin 1 =>
              Fin.castAdd (digitWidth [2 ^ 58]) (5 : Fin 64)).eval affineLUTInterp
              (inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
                (oddOddPerCosetGuess Δ world))) (1 : Fin 2) =
            (decorationSeed world chunkX chunkZ).getLsbD 5 := by
          change Fin.append _ _ (Fin.natAdd 1 (0 : Fin 1)) = _
          rw [Fin.append_right, Cslib.Circuits.Circuit.eval_wiring,
            Function.comp_apply, inputWires_castAdd]
          rfl
        rw [h0, h1]
      dsimp only [cSel, withMask]
      rw [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
      cases hm : mask5
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hxored0, hbit5 world, hm]
        cases (decorationSeed world chunkX chunkZ).getLsbD 5 <;> cases par world <;> rfl
      · simp only [↓reduceIte, Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto]
        rw [Function.update_self, hxored0, hbit5 world, hm]
        cases (decorationSeed world chunkX chunkZ).getLsbD 5 <;> cases par world <;> rfl
    let oLow5 : LUTCircuit n 5 :=
      Cslib.Circuits.Circuit.wiring _ fun i : Fin 5 =>
        Fin.castAdd (digitWidth [2 ^ 58]) ⟨i.val, by omega⟩
    let guess58 : LUTCircuit n 58 :=
      Cslib.Circuits.Circuit.wiring _ fun j : Fin 58 =>
        Fin.natAdd 64 (j.cast hwidth.symm)
    let stage1 : LUTCircuit n (6 + 58) := (oLow5.append cSel).append guess58
    let demuxPart : LUTCircuit (6 + 58) 32 :=
      (gatedDemux 5).comp (Cslib.Circuits.Circuit.wiring _ fun i : Fin 6 => Fin.castAdd 58 i)
    let passSG : LUTCircuit (6 + 58) 59 :=
      Cslib.Circuits.Circuit.wiring _ fun i : Fin 59 => ⟨5 + i.val, by omega⟩
    let stage2 : LUTCircuit (6 + 58) (32 + 59) := demuxPart.append passSG
    let cHigh : LUTCircuit n 59 := applyPerCosetShifts.comp (stage2.comp stage1)
    refine ⟨[2 ^ 58], cHigh, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp only [cHigh, applyPerCosetShifts, stage2, demuxPart, passSG, stage1, oLow5, guess58,
        Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_append,
        Cslib.Circuits.Circuit.cost_wiring, hcost_xorLayerOf, hcost_gatedDemux, hcost_cSel]
      omega
    · intro world
      refine ⟨oddOddPerCosetGuess Δ world, ?_⟩
      let inp := inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
        (oddOddPerCosetGuess Δ world)
      let v1 := stage1.eval affineLUTInterp inp
      let v2 := stage2.eval affineLUTInterp v1
      have hv1_low : ∀ (i : Fin 5), v1 ⟨i.val, by omega⟩ =
          (decorationSeed world chunkX chunkZ).getLsbD i.val := by
        intro i
        dsimp only [v1, stage1, oLow5, inp]
        rw [Cslib.Circuits.Circuit.eval_append, append_val_lt _ _ i.val (by omega) (by omega),
          Cslib.Circuits.Circuit.eval_append, append_val_lt _ _ i.val (by omega) i.isLt,
          Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply, inputWires_castAdd]
        rfl
      have hv1_sel : v1 ⟨5, by omega⟩ = world.getLsbD 5 := by
        dsimp only [v1, stage1]
        rw [Cslib.Circuits.Circuit.eval_append, append_val_lt _ _ 5 (by omega) (by decide),
          Cslib.Circuits.Circuit.eval_append, append_val_ge _ _ 5 (by omega) (by decide)]
        exact heval_cSel world
      have hv1_guess : ∀ (j : Fin 58), v1 ⟨6 + j.val, by omega⟩ =
          (oddOddPerCosetRep Δ world).getLsbD (6 + j.val) := by
        intro j
        dsimp only [v1, stage1, guess58, inp]
        rw [Cslib.Circuits.Circuit.eval_append, append_val_ge _ _ (6 + j.val) (by omega) (by omega),
          Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply,
          show (⟨6 + j.val - 6, by omega⟩ : Fin 58) = j from Fin.ext (by dsimp only; omega),
          inputWires_natAdd, digitBits_singleton]
        change ((oddOddPerCosetRep Δ world).toNat / 2 ^ 6).testBit j.val =
          (oddOddPerCosetRep Δ world).getLsbD (6 + j.val)
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, ← BitVec.testBit_toNat]
      have hcoset_eq : oddOddCosetIdx (decorationSeed world chunkX chunkZ) =
          oddOddCosetIdx world := by
        apply Fin.ext
        have h := congrArg BitVec.toNat (hlow5 world)
        simpa only [oddOddCosetIdx, BitVec.toNat_setWidth] using h
      have hbits5 : bitsToNat (fun i : Fin 5 => (decorationSeed world chunkX chunkZ).getLsbD i.val) =
          (oddOddCosetIdx world).val := by
        rw [← hcoset_eq]
        apply Nat.eq_of_testBit_eq
        intro j
        rw [testBit_bitsToNat]
        change (if h : j < 5 then (decorationSeed world chunkX chunkZ).getLsbD j else false) =
          ((decorationSeed world chunkX chunkZ).toNat % 2 ^ 5).testBit j
        rw [Nat.testBit_mod_two_pow, ← BitVec.testBit_toNat]
        by_cases hj : j < 5 <;> simp [hj]
      have hv2_cast : ∀ L : Fin 32,
          v2 (Fin.castAdd 59 L) = (world.getLsbD 5 && decide (L = oddOddCosetIdx world)) := by
        intro L
        dsimp only [v2, stage2, demuxPart]
        rw [Cslib.Circuits.Circuit.eval_append, Fin.append_left,
          Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring, heval_gatedDemux]
        have hlast5 : (v1 ∘ fun i : Fin 6 => Fin.castAdd 58 i) (Fin.last 5) = world.getLsbD 5 :=
          hv1_sel
        have hfun5 : (fun i : Fin 5 => (v1 ∘ fun j : Fin 6 => Fin.castAdd 58 j) i.castSucc) =
            (fun i : Fin 5 => (decorationSeed world chunkX chunkZ).getLsbD i.val) := by
          funext i
          exact hv1_low i
        rw [hlast5, hfun5, hbits5]
        have hiff : (L.val = (oddOddCosetIdx world).val) ↔ (L = oddOddCosetIdx world) :=
          ⟨Fin.ext, congrArg Fin.val⟩
        simp [hiff]
      have hv2_zero : v2 (Fin.natAdd 32 0) = world.getLsbD 5 := by
        dsimp only [v2, stage2, passSG]
        rw [Cslib.Circuits.Circuit.eval_append, Fin.append_right,
          Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
        exact hv1_sel
      have hv2_pos : ∀ j : Fin 58,
          v2 (Fin.natAdd 32 ⟨j.val + 1, by omega⟩) =
            (oddOddPerCosetRep Δ world).getLsbD (6 + j.val) := by
        intro j
        dsimp only [v2, stage2, passSG]
        rw [Cslib.Circuits.Circuit.eval_append, Fin.append_right,
          Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
        simpa [show 5 + (j.val + 1) = 6 + j.val by omega] using hv1_guess j
      have hone : ∀ L : Fin 32, L ≠ oddOddCosetIdx world → v2 (Fin.castAdd 59 L) = false := by
        intro L hne
        rw [hv2_cast L]
        simp [hne]
      obtain ⟨_, hlayer_zero, hlayer_pos⟩ :=
        heval_xorLayerOf (oddOddPerCosetPairs Δ) hpairs_pos hpairs_nodup
          (oddOddCosetIdx world) v2 hone
      have hcHigh_eval : cHigh.eval affineLUTInterp inp =
          applyPerCosetShifts.eval affineLUTInterp v2 := by
        dsimp only [cHigh, v2, v1]
        rw [Cslib.Circuits.Circuit.eval_comp applyPerCosetShifts (stage2.comp stage1),
          Cslib.Circuits.Circuit.eval_comp stage2 stage1]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, BitVec.getLsbD_extractLsb', decide_true,
        Bool.true_and]
      rw [show inputWires [2 ^ 58] (decorationSeed world chunkX chunkZ)
          (oddOddPerCosetGuess Δ world) = inp from rfl, hcHigh_eval]
      dsimp only [applyPerCosetShifts]
      rw [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
      by_cases hi0 : i = 0
      · subst hi0
        exact hlayer_zero.trans hv2_zero
      · let j : Fin 58 := ⟨i - 1, by omega⟩
        have hk_eq : (⟨i, hi⟩ : Fin 59) = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hk_ne0 : (⟨j.val + 1, by omega⟩ : Fin 59) ≠ 0 := by
          intro h0; have := congrArg Fin.val h0; simp at this
        rw [hk_eq, hlayer_pos ⟨j.val + 1, by omega⟩ hk_ne0]
        have hmem := hpairs_mem (oddOddCosetIdx world) j
        have hv2_L0 : v2 (Fin.castAdd 59 (oddOddCosetIdx world)) = world.getLsbD 5 := by
          rw [hv2_cast (oddOddCosetIdx world)]
          simp
        rw [hv2_L0, hv2_pos j]
        have h6j : 6 + j.val = 5 + i := by dsimp [j]; omega
        rw [h6j]
        have hrep_bit : (oddOddPerCosetRep Δ world).getLsbD (5 + i) =
            if world.getLsbD 5 then
              world.getLsbD (5 + i) ^^ (Δ (oddOddCosetIdx world)).getLsbD (j.val + 1)
            else world.getLsbD (5 + i) := by
          dsimp only [oddOddPerCosetRep]
          cases hw5 : world.getLsbD 5
          · simp
          · simp only [↓reduceIte, BitVec.getLsbD_xor, oddOddShift5, getLsbD_bvOfFn,
              show 5 + i < 64 by omega, ↓reduceDIte, show ¬(5 + i < 5) by omega]
            congr 2
            dsimp [j]; omega
        rw [hrep_bit]
        by_cases hΔbit : (Δ (oddOddCosetIdx world)).getLsbD (j.val + 1) = true
        · have hmem' : (oddOddCosetIdx world, ⟨j.val + 1, by omega⟩) ∈ oddOddPerCosetPairs Δ :=
            hmem.mpr hΔbit
          simp only [hmem', hΔbit, ↓reduceIte]
          cases world.getLsbD 5 <;> cases world.getLsbD (5 + i) <;> rfl
        · have hnotmem : (oddOddCosetIdx world, ⟨j.val + 1, by omega⟩) ∉ oddOddPerCosetPairs Δ :=
            fun h => hΔbit (hmem.mp h)
          have hΔfalse : (Δ (oddOddCosetIdx world)).getLsbD (j.val + 1) = false := by
            cases h : (Δ (oddOddCosetIdx world)).getLsbD (j.val + 1)
            · rfl
            · exact False.elim (hΔbit h)
          simp only [hnotmem, hΔfalse, ↓reduceIte, Bool.xor_false, ite_self]

  -- [s5] Combine inline `[s1]` + `[s2]` with the two isolated open cruxes `[s3]` and `[s4]`.
  obtain ⟨Δ, hΔ0, hwt, hcf⟩ := odd_odd_per_coset_low_weight_shift chunkX chunkZ hx hz
  obtain ⟨cPar, hcost, heval⟩ :=
    odd_odd_per_coset_parity_separator chunkX chunkZ hx hz Δ hΔ0 hwt hcf
  exact hlift_per_coset Δ (!(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1)) oddOddRngBit1Parity cPar
    (fun world => (hbit5_spec world).1)
    (fun world => (hbit5_spec world).2)
    hcost
    heval
-- [END_PROOF]
