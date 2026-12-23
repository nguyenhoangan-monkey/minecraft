import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 200000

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

theorem test_s1 (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    let cX := chunkX.setWidth 60
    let cZ := chunkZ.setWidth 60
    (∀ w : u64, decorationSeed w chunkX chunkZ = mixedParityNormSeed w cX cZ) ∧
    (∀ w : u64, (mixedParityNormSeed w cX cZ).setWidth 5 = w.setWidth 5 ^^^ 16#5) ∧
    (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true := by
  intro cX cZ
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
    have hmul : u.toNat * 2 ^ 32 < 2 ^ 64 := by
      have : u.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
        Nat.mul_lt_mul_of_pos_right hu (by decide)
      exact this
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
    have hsum_toNat : ((u.setWidth 64 <<< 32) + v.setWidth 64).toNat = 2 ^ 32 * u.toNat + v.toNat := by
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
