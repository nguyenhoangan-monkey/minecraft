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
def oddOddShift5 (Δ : BitVec 59) : u64 :=
  bvOfFn fun j : Fin 64 => if j.val < 5 then false else Δ.getLsbD (j.val - 5)


def oddOddCosetIdx (w : u64) : Fin 32 :=
  ⟨w.toNat % 32, Nat.mod_lt _ (by decide)⟩


def oddOddPerCosetRep (Δ : Fin 32 → BitVec 59) (w : u64) : u64 :=
  if w.getLsbD 5 then w ^^^ oddOddShift5 (Δ (oddOddCosetIdx w)) else w


def oddOddPerCosetGuess (Δ : Fin 32 → BitVec 59) (w : u64) : Fin [2 ^ 58].prod :=
  ⟨(oddOddPerCosetRep Δ w).toNat / 64, by
    have hw := (oddOddPerCosetRep Δ w).isLt
    simp only [List.prod_singleton]
    omega⟩


def oddOddPerCosetPairs (Δ : Fin 32 → BitVec 59) : List (Fin 32 × Fin 59) :=
  (List.finRange 32).flatMap fun L =>
    (List.finRange 58).filterMap fun j =>
      if (Δ L).getLsbD (j.val + 1) then some (L, ⟨j.val + 1, by omega⟩) else none


def oddOddRngSteps (world : u64) : u64 × u64 × u64 × u64 :=
  let (r0, s1) := next64.run (xSetSeed world)
  let (r1, s2) := next64.run s1
  let (r2, s3) := next64.run s2
  let (r3, _)  := next64.run s3
  (r0, r1, r2, r3)


def oddOddRngBit1Parity (world : u64) : Bool :=
  let (_, r1, _, r3) := oddOddRngSteps world
  r1.getLsbD 33 ^^ r3.getLsbD 33


def oddOddBit5NormCost (chunkX chunkZ : u64) : Nat :=
  if !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) then 3 else 1
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
def mixedParityXoroOut (st : u64 × u64) : u64 :=
  rotl (st.1 + st.2) 17 + st.1

def mixedParityXoroStep (st : u64 × u64) : u64 × u64 :=
  let h := st.2 ^^^ st.1
  (rotl st.1 49 ^^^ h ^^^ (h <<< 21), rotl h 28)

def mixedParityNextLongJNorm (hi32 lo32 : BitVec 32) : u64 :=
  let hiAdj : BitVec 32 := hi32 - if lo32.getLsbD 31 then 1#32 else 0#32
  (hiAdj.setWidth 64 <<< 32) ||| lo32.setWidth 64

def mixedParityNormMultipliers (w : u64) : u64 × u64 :=
  let s0 := xSetSeed w
  let r1 := mixedParityXoroOut s0
  let s1 := mixedParityXoroStep s0
  let r2 := mixedParityXoroOut s1
  let s2 := mixedParityXoroStep s1
  let r3 := mixedParityXoroOut s2
  let s3 := mixedParityXoroStep s2
  let r4 := mixedParityXoroOut s3
  let a := mixedParityNextLongJNorm (r1.extractLsb' 32 32) (r2.extractLsb' 32 32) ||| 1
  let b := mixedParityNextLongJNorm (r3.extractLsb' 32 32) (r4.extractLsb' 32 32) ||| 1
  (a, b)

def mixedParityNormSeed (w : u64) (cX cZ : BitVec 60) : u64 :=
  let (a, b) := mixedParityNormMultipliers w
  ((16 : u64) * cX.setWidth 64 * (a.setWidth 60).setWidth 64 +
    (16 : u64) * cZ.setWidth 64 * (b.setWidth 60).setWidth 64) ^^^ w

def mixedParityShiftHiWeight (δ : BitVec 59) : Nat :=
  ((List.finRange 58).filter fun j => δ.getLsbD (j.val + 1)).length

def mixedParityPairGuess (Δ : BitVec 5 → BitVec 59) (w : u64) : Fin [2 ^ 58].prod :=
  let x : BitVec 59 := w.extractLsb' 5 59
  let u : BitVec 59 := if w.getLsbD 5 then x ^^^ Δ (w.setWidth 5) else x
  ⟨(u.extractLsb' 1 58).toNat, by rw [List.prod_singleton]; exact (u.extractLsb' 1 58).isLt⟩
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
axiom mixed_parity_exists_low_weight_odd_shift (cX cZ : BitVec 60)
    (hparity : (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true) :
    ∃ Δ : BitVec 5 → BitVec 59,
      (∀ L : BitVec 5, (Δ L).getLsbD 0 = true) ∧
      (∀ L : BitVec 5, mixedParityShiftHiWeight (Δ L) ≤ 3) ∧
      (∀ w : u64,
        mixedParityNormSeed w cX cZ ≠
          mixedParityNormSeed (w ^^^ ((Δ (w.setWidth 5)).setWidth 64 <<< 5)) cX cZ)
axiom mixed_parity_low_weight_coset_selector (cX cZ : BitVec 60)
    (hparity : (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true)
    (Δ : BitVec 5 → BitVec 59)
    (hodd : ∀ L : BitVec 5, (Δ L).getLsbD 0 = true)
    (hwt : ∀ L : BitVec 5, mixedParityShiftHiWeight (Δ L) ≤ 3)
    (hcf : ∀ w : u64,
      mixedParityNormSeed w cX cZ ≠
        mixedParityNormSeed (w ^^^ ((Δ (w.setWidth 5)).setWidth 64 <<< 5)) cX cZ) :
    ∃ cSel : LUTCircuit (64 + digitWidth [2 ^ 58]) 1,
      cSel.program.cost affineLUTCost ≤ 3936 ∧
      ∀ w : u64,
        cSel.eval affineLUTInterp
          (inputWires [2 ^ 58] (mixedParityNormSeed w cX cZ) (mixedParityPairGuess Δ w)) 0 =
          w.getLsbD 5
-- [END_SUBGOALS]

-- [START_PROOF]
theorem mixed_parity_high59_unranker (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    High59Unranker chunkX chunkZ 4094 :=
by
  
  let cX : BitVec 60 := chunkX.setWidth 60
  let cZ : BitVec 60 := chunkZ.setWidth 60
  have hnorm_anf :
      (∀ w : u64, decorationSeed w chunkX chunkZ = mixedParityNormSeed w cX cZ) ∧
      (∀ w : u64, (mixedParityNormSeed w cX cZ).setWidth 5 = w.setWidth 5 ^^^ 16#5) ∧
      (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true := by
    have htrunc32 : ∀ x : u64, ((x >>> 32).truncate 32) = x.extractLsb' 32 32 := by
      intro x
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have hsh32_toNat : ∀ u : BitVec 32, (u.setWidth 64 <<< 32).toNat = u.toNat * 2 ^ 32 := by
      intro u
      have hu : u.toNat < 2 ^ 32 := u.isLt
      have hu64 : u.toNat < 2 ^ 64 := Nat.lt_trans hu (by decide)
      have hmul : u.toNat * 2 ^ 32 < 2 ^ 64 :=
        Nat.mul_lt_mul_of_pos_right hu (by decide)
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt hu64, Nat.mod_eq_of_lt hmul]
    have hsw32_toNat : ∀ v : BitVec 32, (v.setWidth 64).toNat = v.toNat := by
      intro v
      have hv64 : v.toNat < 2 ^ 64 := Nat.lt_trans v.isLt (by decide)
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv64]
    have hpack_add : ∀ u v : BitVec 32,
        (u.setWidth 64 <<< 32) ||| v.setWidth 64 = (u.setWidth 64 <<< 32) + v.setWidth 64 := by
      intro u v
      have hu : u.toNat < 2 ^ 32 := u.isLt
      have hv : v.toNat < 2 ^ 32 := v.isLt
      have hsum_lt : 2 ^ 32 * u.toNat + v.toNat < 2 ^ 64 := by
        have h1 : 2 ^ 32 * u.toNat + v.toNat < 2 ^ 32 * u.toNat + 2 ^ 32 :=
          Nat.add_lt_add_left hv _
        have h2 : 2 ^ 32 * u.toNat + 2 ^ 32 = 2 ^ 32 * (u.toNat + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have h3 : 2 ^ 32 * (u.toNat + 1) ≤ 2 ^ 32 * 2 ^ 32 :=
          Nat.mul_le_mul_left _ hu
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3
      have hsum_toNat :
          ((u.setWidth 64 <<< 32) + v.setWidth 64).toNat = 2 ^ 32 * u.toNat + v.toNat := by
        rw [BitVec.toNat_add, hsh32_toNat, hsw32_toNat, Nat.mul_comm u.toNat (2 ^ 32),
          Nat.mod_eq_of_lt hsum_lt]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        ← BitVec.testBit_toNat ((u.setWidth 64 <<< 32) + v.setWidth 64),
        hsum_toNat, Nat.testBit_two_pow_mul_add _ hv i,
        BitVec.testBit_toNat, BitVec.testBit_toNat]
      by_cases hi32 : i < 32
      · simp [hi, hi32]
      · have hvge : v.getLsbD i = false := by
          rw [← BitVec.testBit_toNat]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, hi32, hvge, show i - 32 < 64 by omega]
    have hnextLongJ : ∀ hi32 lo32 : BitVec 32,
        (hi32.signExtend 64 <<< 32) + lo32.signExtend 64 = mixedParityNextLongJNorm hi32 lo32 := by
      intro hi32 lo32
      have hhi_shift : hi32.signExtend 64 <<< 32 = hi32.setWidth 64 <<< 32 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
        by_cases hi32' : i < 32
        · simp [hi, hi32']
        · simp [hi, hi32', show i - 32 < 32 by omega]
      dsimp only [mixedParityNextLongJNorm]
      rw [hhi_shift]
      cases hlo : lo32.getLsbD 31
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
        have hlo_ext : lo32.signExtend 64 = lo32.setWidth 64 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last,
            show (32 - 1 : Nat) = 31 by rfl, hlo]
          by_cases hi32' : i < 32
          · simp [hi, hi32']
          · have hge : lo32.getLsbD i = false := by
              rw [← BitVec.testBit_toNat]
              exact Nat.testBit_lt_two_pow
                (Nat.lt_of_lt_of_le lo32.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hi, hi32', hge]
        rw [hlo_ext, ← hpack_add]
      · simp only [↓reduceIte]
        have hlo_ext : lo32.signExtend 64 =
            ((BitVec.allOnes 32).setWidth 64 <<< 32) ||| lo32.setWidth 64 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.msb_eq_getLsbD_last,
            show (32 - 1 : Nat) = 31 by rfl, hlo]
          by_cases hi32' : i < 32
          · simp [hi, hi32']
          · simp [hi, hi32', show i - 32 < 32 by omega, show i - 32 < 64 by omega]
        have hsub_shift :
            (hi32.setWidth 64 <<< 32) + ((BitVec.allOnes 32).setWidth 64 <<< 32) =
              (hi32 - 1#32).setWidth 64 <<< 32 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hsh32_toNat, hsh32_toNat, hsh32_toNat,
            BitVec.toNat_allOnes, BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [← Nat.add_mul, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by rfl,
            Nat.mul_mod_mul_right, Nat.add_comm hi32.toNat (2 ^ 32 - 1)]
        rw [hlo_ext, hpack_add, ← BitVec.add_assoc, hsub_shift, ← hpack_add]
    have hnext64_run : ∀ st : u64 × u64,
        next64.run st = (mixedParityXoroOut st, mixedParityXoroStep st) := by
      rintro ⟨lo, hi⟩; rfl
    have hnextLongJ_run : ∀ st : u64 × u64,
        nextLongJ.run st =
          (mixedParityNextLongJNorm ((mixedParityXoroOut st).extractLsb' 32 32)
            ((mixedParityXoroOut (mixedParityXoroStep st)).extractLsb' 32 32),
           mixedParityXoroStep (mixedParityXoroStep st)) := by
      intro st
      change (match next64.run st with
        | (r1, s1) =>
          match next64.run s1 with
          | (r2, s2) =>
            ((((r1 >>> 32).truncate 32).signExtend 64 <<< 32) +
              ((r2 >>> 32).truncate 32).signExtend 64, s2)) = _
      rw [hnext64_run st]
      dsimp only
      rw [hnext64_run (mixedParityXoroStep st)]
      dsimp only
      rw [htrunc32, htrunc32, hnextLongJ]
    have hmul60 : ∀ x y : u64,
        (16 : u64) * x * y =
          (16 : u64) * (x.setWidth 60).setWidth 64 * (y.setWidth 60).setWidth 64 := by
      intro x y
      apply BitVec.eq_of_toNat_eq
      have h16 : (16 : u64).toNat = 16 := rfl
      have hmod16 : ∀ n : Nat, (16 * n) % 2 ^ 64 = (16 * (n % 2 ^ 60)) % 2 ^ 64 := by
        intro n
        rw [show (2 ^ 64 : Nat) = 16 * 2 ^ 60 by rfl, Nat.mul_mod_mul_left,
          Nat.mul_mod_mul_left, Nat.mod_mod]
      have hxw : ((x.setWidth 60).setWidth 64).toNat = x.toNat % 2 ^ 60 := by
        simp only [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      have hyw : ((y.setWidth 60).setWidth 64).toNat = y.toNat % 2 ^ 60 := by
        simp only [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      simp only [BitVec.toNat_mul, h16, hxw, hyw]
      calc
        (16 * x.toNat % 2 ^ 64 * y.toNat) % 2 ^ 64
            = (16 * (x.toNat % 2 ^ 60) % 2 ^ 64 * y.toNat) % 2 ^ 64 := by rw [hmod16]
        _ = (16 * (x.toNat % 2 ^ 60) * y.toNat) % 2 ^ 64 := by rw [Nat.mod_mul_mod]
        _ = (16 * y.toNat * (x.toNat % 2 ^ 60)) % 2 ^ 64 := by rw [Nat.mul_right_comm]
        _ = (16 * y.toNat % 2 ^ 64 * (x.toNat % 2 ^ 60)) % 2 ^ 64 := by rw [Nat.mod_mul_mod]
        _ = (16 * (y.toNat % 2 ^ 60) % 2 ^ 64 * (x.toNat % 2 ^ 60)) % 2 ^ 64 := by rw [hmod16]
        _ = (16 * (y.toNat % 2 ^ 60) * (x.toNat % 2 ^ 60)) % 2 ^ 64 := by rw [Nat.mod_mul_mod]
        _ = (16 * (x.toNat % 2 ^ 60) * (y.toNat % 2 ^ 60)) % 2 ^ 64 := by rw [Nat.mul_right_comm]
        _ = (16 * (x.toNat % 2 ^ 60) % 2 ^ 64 * (y.toNat % 2 ^ 60)) % 2 ^ 64 := by
          rw [Nat.mod_mul_mod]
    have hmult_gen : ∀ s0 : u64 × u64,
        (do
          let a := (← nextLongJ) ||| 1
          let b := (← nextLongJ) ||| 1
          return (a, b)).run' s0 =
          let r1 := mixedParityXoroOut s0
          let s1 := mixedParityXoroStep s0
          let r2 := mixedParityXoroOut s1
          let s2 := mixedParityXoroStep s1
          let r3 := mixedParityXoroOut s2
          let s3 := mixedParityXoroStep s2
          let r4 := mixedParityXoroOut s3
          (mixedParityNextLongJNorm (r1.extractLsb' 32 32) (r2.extractLsb' 32 32) ||| 1,
           mixedParityNextLongJNorm (r3.extractLsb' 32 32) (r4.extractLsb' 32 32) ||| 1) := by
      intro s0
      change (match nextLongJ.run s0 with
        | (a0, s2) =>
          match nextLongJ.run s2 with
          | (b0, _) => (a0 ||| 1, b0 ||| 1)) = _
      rw [hnextLongJ_run s0]
      dsimp only
      rw [hnextLongJ_run (mixedParityXoroStep (mixedParityXoroStep s0))]
    have hnorm : ∀ w : u64, decorationSeed w chunkX chunkZ = mixedParityNormSeed w cX cZ := by
      intro w
      have hmult :
          (do
            let a := (← nextLongJ) ||| 1
            let b := (← nextLongJ) ||| 1
            return (a, b)).run' (xSetSeed w) = mixedParityNormMultipliers w :=
        hmult_gen (xSetSeed w)
      unfold decorationSeed mixedParityNormSeed
      rw [hmult]
      dsimp only
      rw [hmul60 chunkX (mixedParityNormMultipliers w).1,
        hmul60 chunkZ (mixedParityNormMultipliers w).2]
    have hcoset : ∀ w : u64,
        (mixedParityNormSeed w cX cZ).setWidth 5 = w.setWidth 5 ^^^ 16#5 := by
      intro w
      rw [← hnorm w]
      have hlow := decorationSeed_xor_mask_setWidth w chunkX chunkZ (k := 0)
        (Nat.one_dvd _) (Nat.one_dvd _)
      have hmask16 : ((16 : u64) * chunkX + (16 : u64) * chunkZ).setWidth 5 = 16#5 := by
        apply BitVec.eq_of_toNat_eq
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
        have hpar_nat : chunkX.toNat % 2 + chunkZ.toNat % 2 = 1 := by
          simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero,
            Nat.div_one] at hparity
          have hx2 : chunkX.toNat % 2 = 0 ∨ chunkX.toNat % 2 = 1 := by omega
          have hz2 : chunkZ.toNat % 2 = 0 ∨ chunkZ.toNat % 2 = 1 := by omega
          rcases hx2 with hx | hx <;> rcases hz2 with hz | hz <;> simp [hx, hz] at hparity ⊢
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        change ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32 = 16
        rw [hmod32, hpar_nat]
      rw [BitVec.setWidth_xor, hmask16] at hlow
      have hxor := congrArg (fun v : BitVec 5 => v ^^^ 16#5) hlow
      simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using hxor
    have hpar60 : (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true := by
      simpa only [cX, cZ, BitVec.getLsbD_setWidth, show (0 : Nat) < 60 by decide,
        decide_true, Bool.true_and] using hparity
    exact ⟨hnorm, hcoset, hpar60⟩

  
  have hlift_selector : ∀ (D : u64 → u64) (Δ : BitVec 5 → BitVec 59)
      (cSel : LUTCircuit (64 + digitWidth [2 ^ 58]) 1),
      (∀ w : u64, (D w).setWidth 5 = w.setWidth 5 ^^^ 16#5) →
      (∀ L : BitVec 5, (Δ L).getLsbD 0 = true) →
      (∀ L : BitVec 5, mixedParityShiftHiWeight (Δ L) ≤ 3) →
      cSel.program.cost affineLUTCost ≤ 3936 →
      (∀ w : u64,
        cSel.eval affineLUTInterp (inputWires [2 ^ 58] (D w) (mixedParityPairGuess Δ w)) 0 =
          w.getLsbD 5) →
      ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
        0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
        cHigh.program.cost affineLUTCost ≤ 4094 ∧
        ∀ world : u64, ∃ g : Fin rs.prod,
          bvOfFn (cHigh.eval affineLUTInterp (inputWires rs (D world) g)) =
            world.extractLsb' 5 59 := by
    intro D Δ cSel hcoset _hodd hwt hcost hsep
    have hwidth : digitWidth [2 ^ 58] = 58 := by
      simp [digitWidth, Nat.clog_pow, -Nat.reducePow]
    
    let cLow5 : LUTCircuit (64 + digitWidth [2 ^ 58]) 5 :=
      Cslib.Circuits.Circuit.wiring _ fun i : Fin 5 =>
        Fin.castAdd (digitWidth [2 ^ 58]) ⟨i.val, by omega⟩
    let cGuess58 : LUTCircuit (64 + digitWidth [2 ^ 58]) 58 :=
      Cslib.Circuits.Circuit.wiring _ fun j : Fin 58 =>
        Fin.natAdd 64 ⟨j.val, by rw [hwidth]; omega⟩
    let cStage1 : LUTCircuit (64 + digitWidth [2 ^ 58]) 64 :=
      (cLow5.append cSel).append cGuess58
    have hcost_stage1 : cStage1.program.cost affineLUTCost = cSel.program.cost affineLUTCost := by
      dsimp only [cStage1, cLow5, cGuess58]
      rw [Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_append,
        Cslib.Circuits.Circuit.cost_wiring, Cslib.Circuits.Circuit.cost_wiring]
      omega
    have heval_stage1_lt5 : ∀ (o : u64) (g : Fin [2 ^ 58].prod) (i : Nat) (hi : i < 5),
        cStage1.eval affineLUTInterp (inputWires [2 ^ 58] o g) ⟨i, by omega⟩ = o.getLsbD i := by
      intro o g i hi
      dsimp only [cStage1, cLow5]
      rw [Cslib.Circuits.Circuit.eval_append, append_val_lt _ _ i (by omega) (by omega),
        Cslib.Circuits.Circuit.eval_append, append_val_lt _ _ i (by omega) hi,
        Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply, inputWires_castAdd]
      rfl
    have heval_stage1_5 : ∀ (o : u64) (g : Fin [2 ^ 58].prod),
        cStage1.eval affineLUTInterp (inputWires [2 ^ 58] o g) ⟨5, by omega⟩ =
          cSel.eval affineLUTInterp (inputWires [2 ^ 58] o g) 0 := by
      intro o g
      dsimp only [cStage1]
      rw [Cslib.Circuits.Circuit.eval_append, append_val_lt _ _ 5 (by omega) (by omega),
        Cslib.Circuits.Circuit.eval_append, append_val_ge _ _ 5 (by omega) (by omega)]
      rfl
    have heval_stage1_ge6 : ∀ (o : u64) (g : Fin [2 ^ 58].prod) (j : Fin 58),
        cStage1.eval affineLUTInterp (inputWires [2 ^ 58] o g) ⟨j.val + 6, by omega⟩ =
          g.val.testBit j.val := by
      intro o g j
      dsimp only [cStage1, cGuess58]
      rw [Cslib.Circuits.Circuit.eval_append, append_val_ge _ _ (j.val + 6) (by omega) (by omega),
        Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
      have hsub : j.val + 6 - 6 = j.val := by omega
      simp only [hsub, inputWires_natAdd, digitBits_singleton]
    
    let splitWire : LUTCircuit 2 2 :=
      ⟨.gate (.gate .empty ⟨.gate .and, pairWires (.input 0) (.input 1)⟩)
        ⟨.gate .xor, pairWires (.input 0) (.gate 0)⟩,
        fun idx => if idx.val = 0 then .gate 1 else .gate 0⟩
    have hcost_splitWire : splitWire.program.cost affineLUTCost = 2 := by
      simp [splitWire, affineLUTCost]
    have heval_splitWire0 : ∀ x : Fin 2 → Bool,
        splitWire.eval affineLUTInterp x ⟨0, by omega⟩ = (x 0 && !(x 1)) := by
      intro x
      change (x 0 ^^ (x 0 && x 1)) = (x 0 && !(x 1))
      cases x 0 <;> cases x 1 <;> rfl
    have heval_splitWire1 : ∀ x : Fin 2 → Bool,
        splitWire.eval affineLUTInterp x ⟨1, by omega⟩ = (x 0 && x 1) := by
      intro x
      rfl
    let splitPairs : (k : Nat) → LUTCircuit (1 + k) (2 * k) :=
      Nat.rec
        (motive := fun k => LUTCircuit (1 + k) (2 * k))
        (Cslib.Circuits.Circuit.wiring _ Fin.elim0)
        (fun k rec =>
          let left : LUTCircuit (1 + (k + 1)) (2 * k) :=
            rec.comp (Cslib.Circuits.Circuit.wiring _ fun i : Fin (1 + k) => ⟨i.val, by omega⟩)
          let right : LUTCircuit (1 + (k + 1)) 2 :=
            splitWire.comp (Cslib.Circuits.Circuit.wiring _ fun idx : Fin 2 =>
              if idx.val = 0 then ⟨k + 1, by omega⟩ else ⟨0, by omega⟩)
          left.append right)
    have hcost_splitPairs : ∀ k : Nat, (splitPairs k).program.cost affineLUTCost = 2 * k := by
      intro k
      induction k with
      | zero => exact Cslib.Circuits.Circuit.cost_wiring _ _
      | succ k ih =>
        change (((splitPairs k).comp _).append (splitWire.comp _)).program.cost affineLUTCost = _
        rw [Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_comp,
          Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring,
          Cslib.Circuits.Circuit.cost_wiring, ih, hcost_splitWire]
        omega
    have heval_splitPairs : ∀ (k : Nat) (x : Fin (1 + k) → Bool) (j : Fin k),
        (splitPairs k).eval affineLUTInterp x ⟨2 * j.val, by omega⟩ =
          (x ⟨j.val + 1, by omega⟩ && !(x 0)) ∧
        (splitPairs k).eval affineLUTInterp x ⟨2 * j.val + 1, by omega⟩ =
          (x ⟨j.val + 1, by omega⟩ && x 0) := by
      intro k
      induction k with
      | zero => intro _ j; exact j.elim0
      | succ k ih =>
        intro x j
        by_cases hjk : j.val < k
        · have hih := ih (fun i : Fin (1 + k) => x ⟨i.val, by omega⟩) ⟨j.val, hjk⟩
          constructor
          · change (((splitPairs k).comp _).append _).eval affineLUTInterp x ⟨2 * j.val, _⟩ = _
            rw [Cslib.Circuits.Circuit.eval_append,
              append_val_lt _ _ (2 * j.val) (by omega) (by omega),
              Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring]
            exact hih.1
          · change (((splitPairs k).comp _).append _).eval affineLUTInterp x ⟨2 * j.val + 1, _⟩ = _
            rw [Cslib.Circuits.Circuit.eval_append,
              append_val_lt _ _ (2 * j.val + 1) (by omega) (by omega),
              Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring]
            exact hih.2
        · have hjk_eq : j.val = k := by omega
          constructor
          · change (((splitPairs k).comp _).append _).eval affineLUTInterp x ⟨2 * j.val, _⟩ = _
            rw [Cslib.Circuits.Circuit.eval_append,
              append_val_ge _ _ (2 * j.val) (by omega) (by omega),
              Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring]
            have hidx : (⟨2 * j.val - 2 * k, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [hidx, heval_splitWire0]
            simp [hjk_eq]
          · change (((splitPairs k).comp _).append _).eval affineLUTInterp x ⟨2 * j.val + 1, _⟩ = _
            rw [Cslib.Circuits.Circuit.eval_append,
              append_val_ge _ _ (2 * j.val + 1) (by omega) (by omega),
              Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring]
            have hidx : (⟨2 * j.val + 1 - 2 * k, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [hidx, heval_splitWire1]
            simp [hjk_eq]
    let splitLayer (k : Nat) : LUTCircuit (1 + k) (2 * k) :=
      (Cslib.Circuits.Circuit.wiring _ fun r : Fin (2 * k) =>
        if h : r.val < k then ⟨2 * r.val, by omega⟩
        else ⟨2 * (r.val - k) + 1, by omega⟩).comp (splitPairs k)
    have hcost_splitLayer : ∀ k : Nat, (splitLayer k).program.cost affineLUTCost = 2 * k := by
      intro k
      dsimp only [splitLayer]
      rw [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring, hcost_splitPairs,
        Nat.add_zero]
    have heval_splitLayer_lt : ∀ (k : Nat) (x : Fin (1 + k) → Bool) (r : Nat) (hr : r < k),
        (splitLayer k).eval affineLUTInterp x ⟨r, by omega⟩ =
          (x ⟨r + 1, by omega⟩ && !(x 0)) := by
      intro k x r hr
      dsimp only [splitLayer]
      rw [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
      simp only [hr, ↓reduceDIte]
      exact (heval_splitPairs k x ⟨r, hr⟩).1
    have heval_splitLayer_ge : ∀ (k : Nat) (x : Fin (1 + k) → Bool) (r : Nat)
        (hr1 : k ≤ r) (hr2 : r < 2 * k),
        (splitLayer k).eval affineLUTInterp x ⟨r, hr2⟩ =
          (x ⟨r - k + 1, by omega⟩ && x 0) := by
      intro k x r hr1 hr2
      dsimp only [splitLayer]
      rw [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
      have hnlt : ¬ r < k := by omega
      simp only [hnlt, ↓reduceDIte]
      exact (heval_splitPairs k x ⟨r - k, by omega⟩).2
    let gatedMintermTree : (d : Nat) → LUTCircuit (d + 1) (2 ^ d) :=
      Nat.rec
        (motive := fun d => LUTCircuit (d + 1) (2 ^ d))
        (Cslib.Circuits.Circuit.wiring _ id)
        (fun d rec =>
          let wBd : LUTCircuit (d + 2) 1 :=
            Cslib.Circuits.Circuit.wiring _ fun _ => ⟨d, by omega⟩
          let wSub : Fin (d + 1) → Fin (d + 2) := fun i =>
            if i.val < d then ⟨i.val, by omega⟩ else ⟨d + 1, by omega⟩
          let cSub : LUTCircuit (d + 2) (2 ^ d) :=
            rec.comp (Cslib.Circuits.Circuit.wiring _ wSub)
          let castOut : LUTCircuit (2 * 2 ^ d) (2 ^ (d + 1)) :=
            Cslib.Circuits.Circuit.wiring _ fun r =>
              ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (by rw [Nat.pow_succ, Nat.mul_comm])⟩
          castOut.comp ((splitLayer (2 ^ d)).comp (wBd.append cSub)))
    have hcost_tree : ∀ d : Nat,
        (gatedMintermTree d).program.cost affineLUTCost = 2 * (2 ^ d - 1) := by
      intro d
      induction d with
      | zero => exact Cslib.Circuits.Circuit.cost_wiring _ _
      | succ d ih =>
        change (_ : LUTCircuit (d + 2) (2 ^ (d + 1))).program.cost affineLUTCost = _
        dsimp only [gatedMintermTree]
        rw [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_comp,
          Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_comp,
          Cslib.Circuits.Circuit.cost_wiring, Cslib.Circuits.Circuit.cost_wiring,
          Cslib.Circuits.Circuit.cost_wiring, hcost_splitLayer, ih]
        have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
    have heval_tree : ∀ (d : Nat) (x : Fin (d + 1) → Bool) (r : Fin (2 ^ d)),
        (gatedMintermTree d).eval affineLUTInterp x r =
          (x ⟨d, by omega⟩ && decide (∀ i : Fin d, x ⟨i.val, by omega⟩ = r.val.testBit i.val)) := by
      intro d
      induction d with
      | zero =>
        intro x r
        change x r = (x ⟨0, by omega⟩ && decide (∀ i : Fin 0, _))
        have hr0 : r = ⟨0, by omega⟩ := by apply Fin.ext; have := r.isLt; omega
        subst hr0
        simp
      | succ d ih =>
        intro x r
        let wSub : Fin (d + 1) → Fin (d + 2) := fun i =>
          if i.val < d then ⟨i.val, by omega⟩ else ⟨d + 1, by omega⟩
        have hstep_eval :
            (gatedMintermTree (d + 1)).eval affineLUTInterp x r =
              (splitLayer (2 ^ d)).eval affineLUTInterp
                ((Cslib.Circuits.Circuit.wiring affineLUTSig
                    (fun _ : Fin 1 => (⟨d, by omega⟩ : Fin (d + 2)))).append
                  ((gatedMintermTree d).comp (Cslib.Circuits.Circuit.wiring affineLUTSig wSub))
                |>.eval affineLUTInterp x)
                ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (by rw [Nat.pow_succ, Nat.mul_comm])⟩ := by
          change (((Cslib.Circuits.Circuit.wiring _ _).comp _).eval affineLUTInterp x r) = _
          rw [Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring,
            Cslib.Circuits.Circuit.eval_comp]
          rfl
        rw [hstep_eval]
        set v := ((Cslib.Circuits.Circuit.wiring affineLUTSig
            (fun _ : Fin 1 => (⟨d, by omega⟩ : Fin (d + 2)))).append
          ((gatedMintermTree d).comp (Cslib.Circuits.Circuit.wiring affineLUTSig wSub))).eval
          affineLUTInterp x
        have hv0 : v 0 = x ⟨d, by omega⟩ := by
          have hpos : 0 < 1 + 2 ^ d :=
            Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 (2 ^ d))
          dsimp only [v]
          rw [Cslib.Circuits.Circuit.eval_append]
          change Fin.append _ _ ⟨0, hpos⟩ = _
          rw [append_val_lt _ _ 0 hpos Nat.zero_lt_one, Cslib.Circuits.Circuit.eval_wiring]
          rfl
        have hv_succ : ∀ (q : Nat) (hq : q < 2 ^ d),
            v ⟨q + 1, by omega⟩ =
              (x ⟨d + 1, by omega⟩ &&
                decide (∀ i : Fin d, x ⟨i.val, by omega⟩ = q.testBit i.val)) := by
          intro q hq
          dsimp only [v]
          rw [Cslib.Circuits.Circuit.eval_append, append_val_ge _ _ (q + 1) (by omega) (by omega),
            Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring]
          have hqsub : (⟨q + 1 - 1, by omega⟩ : Fin (2 ^ d)) = ⟨q, hq⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hqsub, ih]
          have hwlast : (x ∘ wSub) ⟨d, by omega⟩ = x ⟨d + 1, by omega⟩ := by
            simp [wSub]
          have hwlt : ∀ i : Fin d, (x ∘ wSub) ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ := by
            intro i; simp [wSub, i.isLt]
          simp only [hwlast, hwlt]
        by_cases hr : r.val < 2 ^ d
        · rw [heval_splitLayer_lt (2 ^ d) v r.val hr, hv0, hv_succ r.val hr]
          have htb_d : r.val.testBit d = false := Nat.testBit_lt_two_pow hr
          have hiff : (∀ i : Fin (d + 1), x ⟨i.val, by omega⟩ = r.val.testBit i.val) ↔
              ((∀ i : Fin d, x ⟨i.val, by omega⟩ = r.val.testBit i.val) ∧
                x ⟨d, by omega⟩ = false) := by
            constructor
            · intro h
              exact ⟨fun i => h ⟨i.val, by omega⟩, (h ⟨d, by omega⟩).trans htb_d⟩
            · rintro ⟨h1, h2⟩ i
              by_cases hid : i.val < d
              · exact h1 ⟨i.val, hid⟩
              · have hid_eq : i.val = d := by omega
                simp only [hid_eq, htb_d]
                exact h2
          rw [Bool.and_assoc]
          congr 1
          by_cases hP : ∀ i : Fin d, x ⟨i.val, by omega⟩ = r.val.testBit i.val <;>
            cases hxd : x ⟨d, by omega⟩ <;> simp [hiff, hP, hxd]
        · have hr_ge : 2 ^ d ≤ r.val := by omega
          have hr_lt : r.val < 2 * 2 ^ d :=
            Nat.lt_of_lt_of_eq r.isLt (by rw [Nat.pow_succ, Nat.mul_comm])
          rw [heval_splitLayer_ge (2 ^ d) v r.val hr_ge hr_lt, hv0,
            hv_succ (r.val - 2 ^ d) (by omega)]
          have hdecomp : r.val = 2 ^ d * 1 + (r.val - 2 ^ d) := by omega
          have hqlt : r.val - 2 ^ d < 2 ^ d := by omega
          have htb_lt : ∀ i : Fin d, r.val.testBit i.val = (r.val - 2 ^ d).testBit i.val := by
            intro i
            rw [hdecomp, Nat.testBit_two_pow_mul_add 1 hqlt i.val]
            simp [i.isLt]
          have htb_d : r.val.testBit d = true := by
            rw [hdecomp, Nat.testBit_two_pow_mul_add 1 hqlt d]
            simp
          have hiff : (∀ i : Fin (d + 1), x ⟨i.val, by omega⟩ = r.val.testBit i.val) ↔
              ((∀ i : Fin d, x ⟨i.val, by omega⟩ = (r.val - 2 ^ d).testBit i.val) ∧
                x ⟨d, by omega⟩ = true) := by
            constructor
            · intro h
              exact ⟨fun i => (h ⟨i.val, by omega⟩).trans (htb_lt i),
                (h ⟨d, by omega⟩).trans htb_d⟩
            · rintro ⟨h1, h2⟩ i
              by_cases hid : i.val < d
              · rw [htb_lt ⟨i.val, hid⟩]
                exact h1 ⟨i.val, hid⟩
              · have hid_eq : i.val = d := by omega
                simp only [hid_eq, htb_d]
                exact h2
          rw [Bool.and_assoc]
          congr 1
          by_cases hP : ∀ i : Fin d, x ⟨i.val, by omega⟩ = (r.val - 2 ^ d).testBit i.val <;>
            cases hxd : x ⟨d, by omega⟩ <;> simp [hiff, hP, hxd]
    
    let cPass : LUTCircuit 64 59 :=
      Cslib.Circuits.Circuit.wiring _ fun i : Fin 59 => ⟨i.val + 5, by omega⟩
    let cMin : LUTCircuit 64 32 :=
      (gatedMintermTree 5).comp (Cslib.Circuits.Circuit.wiring _ fun i : Fin 6 => ⟨i.val, by omega⟩)
    let cTree : LUTCircuit 64 91 := cPass.append cMin
    have hcost_cTree : cTree.program.cost affineLUTCost = 62 := by
      dsimp only [cTree, cPass, cMin]
      rw [Cslib.Circuits.Circuit.cost_append, Cslib.Circuits.Circuit.cost_comp,
        Cslib.Circuits.Circuit.cost_wiring, Cslib.Circuits.Circuit.cost_wiring, hcost_tree 5]
      rfl
    
    let activeMintermWires (j : Fin 58) : List (Fin 91) :=
      ((List.finRange 32).filter fun r : Fin 32 =>
        (Δ (BitVec.ofNat 5 r.val ^^^ 16#5)).getLsbD (j.val + 1)).map
        fun r => ⟨59 + r.val, by omega⟩
    let foldXor (js : List (Fin 58)) : LUTCircuit 91 91 :=
      js.foldr
        (fun j acc => (xorList (activeMintermWires j) ⟨j.val + 1, by omega⟩).comp acc)
        (Cslib.Circuits.Circuit.wiring _ id)
    let cSparseXor : LUTCircuit 91 91 := foldXor (List.finRange 58)
    have hcost_xorInto : ∀ (i k : Fin 91), (xorInto i k).program.cost affineLUTCost = 1 := by
      intro i k; simp [xorInto, updateWire, affineLUTCost]
    have hcost_xorList : ∀ (ts : List (Fin 91)) (k : Fin 91),
        (xorList ts k).program.cost affineLUTCost = ts.length := by
      intro ts k
      induction ts with
      | nil => simp [xorList]
      | cons i ts ih =>
        simp only [xorList, List.foldr_cons, Cslib.Circuits.Circuit.cost_comp, hcost_xorInto,
          List.length_cons] at ih ⊢
        omega
    have hcost_foldXor : ∀ js : List (Fin 58),
        (foldXor js).program.cost affineLUTCost =
          (js.map fun j => (activeMintermWires j).length).sum := by
      intro js
      induction js with
      | nil => simp [foldXor]
      | cons j js ih =>
        simp only [foldXor, List.foldr_cons, Cslib.Circuits.Circuit.cost_comp, hcost_xorList,
          List.map_cons, List.sum_cons] at ih ⊢
        omega
    
    have hfilter_len_sum : ∀ {α : Type} (l : List α) (q : α → Bool),
        (l.filter q).length = (l.map fun a => if q a then 1 else 0).sum := by
      intro α l q
      induction l with
      | nil => simp
      | cons a l ih =>
        cases hq : q a <;> simp [hq, ih, Nat.add_comm]
    have hsum_add : ∀ {α : Type} (l : List α) (f g : α → Nat),
        (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
      intro α l f g
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have hdouble_count : ∀ {α β : Type} (l1 : List α) (l2 : List β) (P : α → β → Bool),
        (l1.map fun a => (l2.filter (P a)).length).sum =
          (l2.map fun b => (l1.filter fun a => P a b).length).sum := by
      intro α β l1 l2 P
      induction l1 with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
        induction l2 with
        | nil => rfl
        | cons _ l2 ih2 => rw [List.map_cons, List.sum_cons, Nat.zero_add, ← ih2]
      | cons a l1 ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hstep : (l2.map fun b => ((a :: l1).filter fun x => P x b).length) =
            (l2.map fun b => (if P a b then 1 else 0) + (l1.filter fun x => P x b).length) :=
          congrArg (fun f => l2.map f) (funext fun b => by
            cases hP : P a b <;> simp [hP, Nat.add_comm])
        rw [hstep, hsum_add, ← hfilter_len_sum]
    have hsum_le_mul : ∀ {α : Type} (l : List α) (f : α → Nat) (B : Nat),
        (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
      intro α l f B hB
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ha := hB a List.mem_cons_self
        have hl := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
        omega
    have hcost_sparseXor : cSparseXor.program.cost affineLUTCost ≤ 96 := by
      dsimp only [cSparseXor]
      rw [hcost_foldXor]
      have hmap_eq : ((List.finRange 58).map fun j => (activeMintermWires j).length) =
          ((List.finRange 58).map fun j =>
            ((List.finRange 32).filter fun r : Fin 32 =>
              (Δ (BitVec.ofNat 5 r.val ^^^ 16#5)).getLsbD (j.val + 1)).length) :=
        congrArg (fun f => (List.finRange 58).map f) (funext fun j => List.length_map _)
      rw [hmap_eq, hdouble_count]
      have hle := hsum_le_mul (List.finRange 32)
        (fun r : Fin 32 => mixedParityShiftHiWeight (Δ (BitVec.ofNat 5 r.val ^^^ 16#5))) 3
        (fun r _ => hwt _)
      rw [List.length_finRange] at hle
      exact hle
    
    have heval_foldXor : ∀ (js : List (Fin 58)), js.Nodup → ∀ (st : Fin 91 → Bool),
        ((foldXor js).eval affineLUTInterp st ⟨0, by omega⟩ = st ⟨0, by omega⟩) ∧
        (∀ (k : Fin 91), 59 ≤ k.val → (foldXor js).eval affineLUTInterp st k = st k) ∧
        (∀ (j : Fin 58),
          (foldXor js).eval affineLUTInterp st ⟨j.val + 1, by omega⟩ =
            if j ∈ js then st ⟨j.val + 1, by omega⟩ ^^ parity st (activeMintermWires j)
            else st ⟨j.val + 1, by omega⟩) := by
      intro js hnd st
      induction js with
      | nil =>
        refine ⟨rfl, fun _ _ => rfl, fun j => by simp [foldXor]⟩
      | cons j0 js ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨h0, h0_ge59, h0_j⟩ := ih hnd.2
        have hnotmem : (⟨j0.val + 1, by omega⟩ : Fin 91) ∉ activeMintermWires j0 := by
          simp only [activeMintermWires, List.mem_map, not_exists, not_and]
          intro r _ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          omega
        have hstep : (foldXor (j0 :: js)).eval affineLUTInterp st =
            Function.update ((foldXor js).eval affineLUTInterp st) ⟨j0.val + 1, by omega⟩
              (((foldXor js).eval affineLUTInterp st) ⟨j0.val + 1, by omega⟩ ^^
                parity ((foldXor js).eval affineLUTInterp st) (activeMintermWires j0)) := by
          simp only [foldXor, List.foldr_cons, Cslib.Circuits.Circuit.eval_comp]
          exact eval_xorList (activeMintermWires j0) ⟨j0.val + 1, by omega⟩ hnotmem _
        have hpar_eq : parity ((foldXor js).eval affineLUTInterp st) (activeMintermWires j0) =
            parity st (activeMintermWires j0) := by
          apply parity.congr
          intro w hw
          simp only [activeMintermWires, List.mem_map] at hw
          rcases hw with ⟨r, _, rfl⟩
          exact h0_ge59 ⟨59 + r.val, by omega⟩ (Nat.le_add_right 59 r.val)
        rw [hpar_eq] at hstep
        refine ⟨?_, ?_, ?_⟩
        · rw [hstep, Function.update_of_ne
            (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
          exact h0
        · intro k hk
          rw [hstep, Function.update_of_ne
            (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
          exact h0_ge59 k hk
        · intro j
          by_cases hj : j = j0
          · subst hj
            rw [hstep, Function.update_self, h0_j j]
            simp [hnd.1]
          · have hne : (⟨j.val + 1, by omega⟩ : Fin 91) ≠ ⟨j0.val + 1, by omega⟩ := by
              intro h
              apply hj
              apply Fin.ext
              have := congrArg Fin.val h
              dsimp only at this
              omega
            rw [hstep, Function.update_of_ne hne, h0_j j]
            simp [hj]
    
    have hparity_singleton : ∀ (r0 : Fin 32) (s : Bool) (l : List (Fin 32)), l.Nodup →
        parity (fun r : Fin 32 => if r = r0 then s else false) l =
          if r0 ∈ l then s else false := by
      intro r0 s l hnd
      induction l with
      | nil => simp [parity]
      | cons r l ih =>
        rw [List.nodup_cons] at hnd
        simp only [parity, List.foldr_cons] at ih ⊢
        rw [ih hnd.2]
        by_cases hrr : r = r0
        · subst hrr
          simp [hnd.1]
        · have hne : r0 ≠ r := Ne.symm hrr
          simp [hrr, hne]
    
    let cProj : LUTCircuit 91 59 :=
      Cslib.Circuits.Circuit.wiring _ fun i : Fin 59 => ⟨i.val, by omega⟩
    let cHigh : LUTCircuit (64 + digitWidth [2 ^ 58]) 59 :=
      cProj.comp (cSparseXor.comp (cTree.comp cStage1))
    refine ⟨[2 ^ 58], cHigh, ?_, ?_, ?_, ?_⟩
    · rw [List.prod_singleton]; exact Nat.one_le_two_pow
    · rw [List.prod_singleton]
    · dsimp only [cHigh, cProj]
      rw [Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_comp,
        Cslib.Circuits.Circuit.cost_comp, Cslib.Circuits.Circuit.cost_wiring,
        hcost_stage1, hcost_cTree]
      omega
    · intro world
      let g : Fin [2 ^ 58].prod := mixedParityPairGuess Δ world
      refine ⟨g, ?_⟩
      set o := D world
      set st1 := cStage1.eval affineLUTInterp (inputWires [2 ^ 58] o g)
      set st2 := cTree.eval affineLUTInterp st1
      set r0 : Fin 32 := ⟨(o.setWidth 5).toNat, (o.setWidth 5).isLt⟩
      have hs : st1 ⟨5, by omega⟩ = world.getLsbD 5 := by
        dsimp only [st1]
        rw [heval_stage1_5 o g]
        exact hsep world
      have hst2_0 : st2 ⟨0, by omega⟩ = world.getLsbD 5 := by
        dsimp only [st2, cTree, cPass]
        rw [Cslib.Circuits.Circuit.eval_append, append_val_lt _ _ 0 (by omega) (by omega),
          Cslib.Circuits.Circuit.eval_wiring]
        exact hs
      have hst2_j : ∀ j : Fin 58, st2 ⟨j.val + 1, by omega⟩ = g.val.testBit j.val := by
        intro j
        dsimp only [st2, cTree, cPass]
        rw [Cslib.Circuits.Circuit.eval_append, append_val_lt _ _ (j.val + 1) (by omega) (by omega),
          Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
        exact heval_stage1_ge6 o g j
      have hst2_min : ∀ r : Fin 32,
          st2 ⟨59 + r.val, by omega⟩ = if r = r0 then world.getLsbD 5 else false := by
        intro r
        dsimp only [st2, cTree, cMin]
        rw [Cslib.Circuits.Circuit.eval_append, append_val_ge _ _ (59 + r.val) (by omega) (by omega),
          Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring]
        have hidx : (⟨59 + r.val - 59, by omega⟩ : Fin 32) = r := by
          apply Fin.ext; dsimp only; omega
        rw [hidx, heval_tree 5]
        have hlast : (st1 ∘ fun i : Fin 6 => (⟨i.val, by omega⟩ : Fin 64)) ⟨5, by omega⟩ =
            world.getLsbD 5 := hs
        have hbits : ∀ i : Fin 5,
            (st1 ∘ fun k : Fin 6 => (⟨k.val, by omega⟩ : Fin 64)) ⟨i.val, by omega⟩ =
              o.getLsbD i.val := fun i => heval_stage1_lt5 o g i.val i.isLt
        simp only [hlast, hbits]
        have hiff : (∀ i : Fin 5, o.getLsbD i.val = r.val.testBit i.val) ↔ r = r0 := by
          constructor
          · intro h
            have hbv : o.setWidth 5 = BitVec.ofNat 5 r.val := by
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
                Bool.true_and]
              exact h ⟨i, hi⟩
            apply Fin.ext
            have htn := congrArg BitVec.toNat hbv
            simp only [BitVec.toNat_ofNat] at htn
            have hrlt : r.val < 2 ^ 5 := r.isLt
            rw [Nat.mod_eq_of_lt hrlt] at htn
            exact htn.symm
          · intro h
            subst h
            intro i
            dsimp only [r0]
            rw [BitVec.testBit_toNat, BitVec.getLsbD_setWidth]
            simp [i.isLt]
        have hdec : decide (∀ i : Fin 5, o.getLsbD i.val = r.val.testBit i.val) =
            decide (r = r0) := decide_eq_decide.mpr hiff
        rw [hdec]
        by_cases hrr : r = r0 <;> simp [hrr]
      have hL : BitVec.ofNat 5 r0.val ^^^ 16#5 = world.setWidth 5 := by
        have hof : BitVec.ofNat 5 r0.val = o.setWidth 5 := by
          dsimp only [r0]
          simpa only [BitVec.setWidth_eq] using BitVec.ofNat_toNat 5 (o.setWidth 5)
        rw [hof, hcoset world, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      obtain ⟨hsp0, _, hsp_j⟩ := heval_foldXor (List.finRange 58) (List.nodup_finRange 58) st2
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, BitVec.getLsbD_extractLsb', decide_true,
        Bool.true_and, cHigh, cProj, Cslib.Circuits.Circuit.eval_comp,
        Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
      cases i with
      | zero =>
        change (cSparseXor.eval affineLUTInterp st2) ⟨0, by omega⟩ = world.getLsbD (5 + 0)
        rw [show cSparseXor = foldXor (List.finRange 58) from rfl, hsp0, hst2_0]
      | succ j =>
        have hj : j < 58 := by omega
        change (cSparseXor.eval affineLUTInterp st2) ⟨j + 1, by omega⟩ =
          world.getLsbD (5 + (j + 1))
        rw [show cSparseXor = foldXor (List.finRange 58) from rfl,
          hsp_j ⟨j, hj⟩, hst2_j ⟨j, hj⟩]
        simp only [List.mem_finRange, ↓reduceIte]
        have hpar : parity st2 (activeMintermWires ⟨j, hj⟩) =
            (world.getLsbD 5 && (Δ (world.setWidth 5)).getLsbD (j + 1)) := by
          dsimp only [activeMintermWires]
          rw [parity.map]
          have hcongr : parity (st2 ∘ fun r : Fin 32 => (⟨59 + r.val, by omega⟩ : Fin 91))
              ((List.finRange 32).filter fun r : Fin 32 =>
                (Δ (BitVec.ofNat 5 r.val ^^^ 16#5)).getLsbD (j + 1)) =
              parity (fun r : Fin 32 => if r = r0 then world.getLsbD 5 else false)
              ((List.finRange 32).filter fun r : Fin 32 =>
                (Δ (BitVec.ofNat 5 r.val ^^^ 16#5)).getLsbD (j + 1)) :=
            parity.congr (fun r _ => hst2_min r)
          rw [hcongr, hparity_singleton r0 (world.getLsbD 5) _
            ((List.nodup_finRange 32).filter _)]
          simp only [List.mem_filter, List.mem_finRange, true_and, hL]
          cases (Δ (world.setWidth 5)).getLsbD (j + 1) <;> simp
        rw [hpar]
        have hg_bit : g.val.testBit j =
            (if world.getLsbD 5 then
              (world.extractLsb' 5 59 ^^^ Δ (world.setWidth 5)).getLsbD (j + 1)
            else (world.extractLsb' 5 59).getLsbD (j + 1)) := by
          dsimp only [g, mixedParityPairGuess]
          rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
          simp only [hj, decide_true, Bool.true_and, show 1 + j = j + 1 by omega]
          cases world.getLsbD 5 <;> rfl
        rw [hg_bit]
        have hx_bit : (world.extractLsb' 5 59).getLsbD (j + 1) = world.getLsbD (5 + (j + 1)) := by
          rw [BitVec.getLsbD_extractLsb']
          simp [show j + 1 < 59 by omega]
        cases hw5 : world.getLsbD 5
        · simp [hx_bit]
        · simp [BitVec.getLsbD_xor, hx_bit]

  
  obtain ⟨hnorm, hcoset, hpar60⟩ := hnorm_anf
  obtain ⟨Δ, hodd, hwt, hcf⟩ := mixed_parity_exists_low_weight_odd_shift cX cZ hpar60
  obtain ⟨cSel, hcost, hsep⟩ :=
    mixed_parity_low_weight_coset_selector cX cZ hpar60 Δ hodd hwt hcf
  obtain ⟨rs, cHigh, hpos, hle, hcostHigh, hsurj⟩ :=
    hlift_selector (fun w => mixedParityNormSeed w cX cZ) Δ cSel hcoset hodd hwt hcost hsep
  refine ⟨rs, cHigh, hpos, hle, hcostHigh, fun world => ?_⟩
  obtain ⟨g, hg⟩ := hsurj world
  exact ⟨g, by rwa [hnorm world]⟩
-- [END_PROOF]