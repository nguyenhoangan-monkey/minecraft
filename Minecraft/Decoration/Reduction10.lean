module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Std.Tactic.BVDecide
import Mathlib.Tactic.Lemma

set_option maxHeartbeats 4000000

open Cslib.Circuits

/--
A decoder for the high 59 bits of the world seed, at a fixed chunk and gate budget.

The observation is `decorationSeed`. The low 5 bits of the world seed are already
readable from that observation, so the remaining target is `world.extractLsb' 5 59`.
The guess list `rs` may name at most `2^58` candidates: half of the `2^59` strings
that remain after the low 5 bits are known.
-/
@[expose] public def High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cHigh.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      bvOfFn (cHigh.eval affineLUTInterp
        (inputWires rs (decorationSeed world chunkX chunkZ) g)) =
        world.extractLsb' 5 59

/-- One `next64` output, written without the `StateM` wrapper. -/
def mixedParityXoroOut (st : u64 × u64) : u64 :=
  rotl (st.1 + st.2) 17 + st.1

/-- One `next64` state update, written without the `StateM` wrapper. -/
def mixedParityXoroStep (st : u64 × u64) : u64 × u64 :=
  let h := st.2 ^^^ st.1
  (rotl st.1 49 ^^^ h ^^^ (h <<< 21), rotl h 28)

/--
`nextLongJ` rebuilt from the two 32-bit halves, with the sign-extend of `lo32`
rewritten as a borrow into `hi32`. The two forms agree because a negative
`lo32` contributes `0xffffffff00000000`, which is exactly subtracting 1 from
the high half after the shift.
-/
def mixedParityNextLongJNorm (hi32 lo32 : BitVec 32) : u64 :=
  let hiAdj : BitVec 32 := hi32 - if lo32.getLsbD 31 then 1#32 else 0#32
  (hiAdj.setWidth 64 <<< 32) ||| lo32.setWidth 64

/--
The two odd multipliers of `decorationSeed`, computed from the four `next64`
outputs and then forced odd by `||| 1`.
-/
public def mixedParityNormMultipliers (w : u64) : u64 × u64 :=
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

/--
`decorationSeed` after the multipliers have been truncated to 60 bits. Multiplying
by 16 kills the top 4 bits of each multiplier, so this truncation is lossless.
-/
def mixedParityNormSeed (w : u64) (cX cZ : BitVec 60) : u64 :=
  let (a, b) := mixedParityNormMultipliers w
  ((16 : u64) * cX.setWidth 64 * (a.setWidth 60).setWidth 64 +
    (16 : u64) * cZ.setWidth 64 * (b.setWidth 60).setWidth 64) ^^^ w


/--
When `chunkX` and `chunkZ` have opposite parity, `decorationSeed` equals the
60-bit truncated form, and the low 5 bits of that form are the low 5 bits of
the world seed XOR `16`. Opposite parity is what makes the mask contribute
exactly `16` in those bits.
-/
theorem hnorm_anf_spec (chunkX chunkZ : u64) (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    (∀ w : u64, decorationSeed w chunkX chunkZ = mixedParityNormSeed w (chunkX.setWidth 60) (chunkZ.setWidth 60)) ∧
    (∀ w : u64, (mixedParityNormSeed w (chunkX.setWidth 60) (chunkZ.setWidth 60)).setWidth 5 = w.setWidth 5 ^^^ 16#5) := by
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
  exact ⟨hnorm_anf.1, hnorm_anf.2.1⟩

/--
At chunk `(1, 0)` the second multiplier drops out, so
`decorationSeed w 1 0 = (16 * a(w)) ^^^ w`.
-/
public theorem decorationSeed_1_0_norm (w : u64) :
    decorationSeed w 1 0 = (16 : u64) * ((mixedParityNormMultipliers w).1) ^^^ w := by
  have h0 := (hnorm_anf_spec 1 0 (by decide)).1 w
  have h : decorationSeed w 1 0 =
      mixedParityNormSeed w (1 : BitVec 60) (0 : BitVec 60) := by
    simpa using h0
  rw [h]
  have h16 : (16 : u64) * ((mixedParityNormMultipliers w).1.setWidth 60).setWidth 64 =
      (16 : u64) * (mixedParityNormMultipliers w).1 := by
    bv_omega
  simpa [mixedParityNormSeed] using h16

/-- Multiplying by `16 = 2^4` shifts bits `1..59` of `a` into bits `5..63`. -/
theorem mul16_extractLsb_5_59 (a : u64) :
    ((16 : u64) * a).extractLsb' 5 59 = a.extractLsb' 1 59 := by
  unfold BitVec.extractLsb'
  bv_omega

/--
The high 59 bits of the world seed are the high 59 bits of the observation
XOR bits `1..59` of the first multiplier. Bit `0` of `a` is forced to `1` and
lands in bit `4` of `16 * a`, which is already known from the observation.
-/
theorem high59_eq_xor_multA10 (w : u64) :
    w.extractLsb' 5 59 =
      (decorationSeed w 1 0).extractLsb' 5 59 ^^^ ((mixedParityNormMultipliers w).1).extractLsb' 1 59 := by
  rw [decorationSeed_1_0_norm, BitVec.extractLsb'_xor, mul16_extractLsb_5_59]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  generalize (w.getLsbD _) = p
  generalize (((mixedParityNormMultipliers w).1).getLsbD _) = q
  cases p <;> cases q <;> rfl

/-- At `(1, 0)`, the low 5 bits of the observation are the low 5 bits of the world XOR `16`. -/
theorem low5_1_0 (w : u64) :
    (decorationSeed w 1 0).setWidth 5 = w.setWidth 5 ^^^ 16#5 := by
  have hlow := decorationSeed_xor_mask_setWidth w 1 0 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hm : (16 : u64) * 1 + (16 : u64) * 0 = (16 : u64) := by decide
  rw [hm] at hlow
  have hlow2 : (decorationSeed w 1 0).setWidth 5 ^^^ (16#5 : BitVec 5) = w.setWidth 5 := by
    have hm5 : (16#5 : BitVec 5) = (16 : u64).setWidth 5 := by decide
    rw [hm5, ← BitVec.setWidth_xor]
    exact hlow
  generalize (decorationSeed w 1 0).setWidth 5 = x at hlow2 ⊢
  generalize w.setWidth 5 = y at hlow2 ⊢
  revert x y
  decide

/-- Bits `1..59` of the first odd multiplier at `(1, 0)`. -/
public def multAHi59 (w : u64) : BitVec 59 :=
  ((mixedParityNormMultipliers w).1).extractLsb' 1 59

/-- Same identity as `high59_eq_xor_multA10`, written with `multAHi59`. -/
public theorem high59_eq_obs_xor_multAHi59 (w : u64) :
    w.extractLsb' 5 59 =
      (decorationSeed w 1 0).extractLsb' 5 59 ^^^ multAHi59 w :=
  high59_eq_xor_multA10 w

def xorGateC {n : Nat} (i j : Fin n) : LUTCircuit n 1 :=
  ⟨.gate .empty ⟨.gate .xor, pairWires (.input i) (.input j)⟩, fun _ => .gate 0⟩

theorem cost_xorGateC {n : Nat} (i j : Fin n) :
    (xorGateC i j).program.cost affineLUTCost = 1 := by
  simp [xorGateC, affineLUTCost]

theorem eval_xorGateC {n : Nat} (i j : Fin n) (x : Fin n → Bool) :
    (xorGateC i j).eval affineLUTInterp x 0 = (x i ^^ x j) := by
  rfl

def xorStage {n : Nat} : (k : Nat) → (ia ib : Fin k → Fin n) → LUTCircuit n k
  | 0, _, _ => Circuit.wiring _ Fin.elim0
  | k + 1, ia, ib =>
    (xorStage k (fun j => ia j.castSucc) (fun j => ib j.castSucc)).append
      (xorGateC (ia (Fin.last k)) (ib (Fin.last k)))

theorem eval_xorStage {n : Nat} :
    ∀ (k : Nat) (ia ib : Fin k → Fin n) (x : Fin n → Bool) (j : Fin k),
      (xorStage k ia ib).eval affineLUTInterp x j = (x (ia j) ^^ x (ib j))
  | 0, _, _, _, j => j.elim0
  | k + 1, ia, ib, x, j => by
    rw [xorStage, Circuit.eval_append]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (Fin.append_right _ _ (0 : Fin 1)).trans (eval_xorGateC _ _ x)
    · refine (Fin.append_left _ _ i).trans ?_
      exact eval_xorStage k _ _ x i

theorem cost_xorStage {n : Nat} :
    ∀ (k : Nat) (ia ib : Fin k → Fin n),
      (xorStage k ia ib).program.cost affineLUTCost = k
  | 0, _, _ => by
    rw [xorStage, Circuit.cost_wiring]
  | k + 1, ia, ib => by
    rw [xorStage, Circuit.cost_append, cost_xorGateC,
      cost_xorStage k (fun j => ia j.castSucc) (fun j => ib j.castSucc)]

/-- XORs `cA`'s 59 outputs with observation input wires `5..63`. -/
def high59XorObs {n : Nat} (hn : 64 ≤ n) (cA : LUTCircuit n 59) : LUTCircuit n 59 :=
  (xorStage 59 (fun j => Fin.castAdd 59 j) (fun j => Fin.natAdd 59 j)).comp
    (cA.append (Circuit.wiring _ (fun j : Fin 59 =>
      (⟨j.val + 5, by omega⟩ : Fin n))))

theorem cost_high59XorObs {n : Nat} (hn : 64 ≤ n) (cA : LUTCircuit n 59) :
    (high59XorObs hn cA).program.cost affineLUTCost =
      cA.program.cost affineLUTCost + 59 := by
  rw [high59XorObs, Circuit.cost_comp, cost_xorStage, Circuit.cost_append,
    Circuit.cost_wiring]

theorem eval_high59XorObs {n : Nat} (hn : 64 ≤ n) (cA : LUTCircuit n 59)
    (x : Fin n → Bool) (j : Fin 59) :
    (high59XorObs hn cA).eval affineLUTInterp x j =
      (cA.eval affineLUTInterp x j ^^ x ⟨j.val + 5, by omega⟩) := by
  rw [high59XorObs, Circuit.eval_comp, eval_xorStage, Circuit.eval_append]
  refine congrArg₂ (fun u v => (u ^^ v)) (Fin.append_left _ _ j) ?_
  refine (Fin.append_right _ _ j).trans ?_
  simp [Circuit.eval_wiring]

/--
Sufficient condition: an unranker for bits `1..59` of `a` at cost `+ 59 ≤ budget`
lifts to a `High59Unranker 1 0 budget`. The extra 59 gates XOR the observation
bits `5..63` back onto the recovered multiplier bits.
-/
public theorem high59Unranker_of_multAHi59 (budget : Nat)
    (rs : List Nat) (cA : LUTCircuit (64 + digitWidth rs) 59)
    (hpos : 0 < rs.prod) (hN : rs.prod ≤ 2 ^ 58)
    (hcost : cA.program.cost affineLUTCost + 59 ≤ budget)
    (hcA : ∀ world : u64, ∃ g : Fin rs.prod,
      bvOfFn (cA.eval affineLUTInterp
        (inputWires rs (decorationSeed world 1 0) g)) = multAHi59 world) :
    High59Unranker 1 0 budget := by
  refine ⟨rs, high59XorObs (Nat.le_add_right 64 _) cA, hpos, hN, ?_, ?_⟩
  · rw [cost_high59XorObs]; exact hcost
  · intro world
    obtain ⟨g, hg⟩ := hcA world
    refine ⟨g, ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi64 : i + 5 < 64 := by omega
    have hiN : i + 5 < 64 + digitWidth rs := by omega
    simp only [getLsbD_bvOfFn, hi, ↓reduceDIte]
    rw [eval_high59XorObs]
    have hca_bit := congrArg (fun v : BitVec 59 => v.getLsbD i) hg
    simp only [getLsbD_bvOfFn, hi, ↓reduceDIte] at hca_bit
    rw [hca_bit]
    have hobs : (inputWires rs (decorationSeed world 1 0) g)
        (⟨(⟨i, hi⟩ : Fin 59).val + 5, by omega⟩ : Fin (64 + digitWidth rs)) =
        (decorationSeed world 1 0).getLsbD (i + 5) := by
      exact inputWires_castAdd rs (decorationSeed world 1 0) g (⟨i + 5, hi64⟩ : Fin 64)
    rw [hobs]
    have hd5 : ((decorationSeed world 1 0).extractLsb' 5 59).getLsbD i =
        (decorationSeed world 1 0).getLsbD (i + 5) := by
      simp [hi, show 5 + i = i + 5 from by omega]
    have hbit2 := congrArg (fun v : BitVec 59 => v.getLsbD i) (high59_eq_obs_xor_multAHi59 world)
    simp only [BitVec.getLsbD_xor] at hbit2
    rw [hbit2, hd5]
    generalize ((multAHi59 world).getLsbD i) = q
    generalize ((decorationSeed world 1 0).getLsbD (i + 5)) = r
    cases q <;> cases r <;> rfl

/--
Reverse direction: any `High59Unranker 1 0 budget` yields an unranker for
`multAHi59` at cost `budget + 59`. The same 59 XOR gates convert a recovered
high-59 target back into the multiplier bits.
-/
public theorem multAHi59_of_high59Unranker (budget : Nat) :
    High59Unranker 1 0 budget →
    ∃ (rs : List Nat) (cA : LUTCircuit (64 + digitWidth rs) 59),
      0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
      cA.program.cost affineLUTCost ≤ budget + 59 ∧
      ∀ world : u64, ∃ g : Fin rs.prod,
        bvOfFn (cA.eval affineLUTInterp
          (inputWires rs (decorationSeed world 1 0) g)) = multAHi59 world := by
  rintro ⟨rs, cHigh, hpos, hN, hcost, hc⟩
  refine ⟨rs, high59XorObs (Nat.le_add_right 64 _) cHigh, hpos, hN, ?_, ?_⟩
  · rw [cost_high59XorObs]; omega
  · intro world
    obtain ⟨g, hg⟩ := hc world
    refine ⟨g, ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi64 : i + 5 < 64 := by omega
    have hiN : i + 5 < 64 + digitWidth rs := by omega
    simp only [getLsbD_bvOfFn, hi, ↓reduceDIte]
    rw [eval_high59XorObs]
    have hc_bit := congrArg (fun v : BitVec 59 => v.getLsbD i) hg
    simp only [getLsbD_bvOfFn, hi, ↓reduceDIte] at hc_bit
    rw [hc_bit]
    have hobs : (inputWires rs (decorationSeed world 1 0) g)
        (⟨(⟨i, hi⟩ : Fin 59).val + 5, by omega⟩ : Fin (64 + digitWidth rs)) =
        (decorationSeed world 1 0).getLsbD (i + 5) := by
      exact inputWires_castAdd rs (decorationSeed world 1 0) g (⟨i + 5, hi64⟩ : Fin 64)
    rw [hobs]
    have hd5 : ((decorationSeed world 1 0).extractLsb' 5 59).getLsbD i =
        (decorationSeed world 1 0).getLsbD (i + 5) := by
      simp [hi, show 5 + i = i + 5 from by omega]
    have hbit2 := congrArg (fun v : BitVec 59 => v.getLsbD i) (high59_eq_obs_xor_multAHi59 world)
    simp only [BitVec.getLsbD_xor] at hbit2
    rw [hbit2, hd5]
    generalize ((multAHi59 world).getLsbD i) = q
    generalize ((decorationSeed world 1 0).getLsbD (i + 5)) = r
    cases q <;> cases r <;> rfl

/-! ## Raw PRNG slice decomposition of `multAHi59` -/

/-- First RNG output `r1` (top 32 bits feed `hi32` of `a`). -/
def firstR1 (w : u64) : u64 := mixedParityXoroOut (xSetSeed w)

/-- Second RNG output `r2` (top 32 bits feed `lo32` of `a`). -/
public def secondR2 (w : u64) : u64 :=
  mixedParityXoroOut (mixedParityXoroStep (xSetSeed w))

theorem multA_eq_norm_or (w : u64) :
    (mixedParityNormMultipliers w).1 =
      mixedParityNextLongJNorm ((firstR1 w).extractLsb' 32 32)
        ((secondR2 w).extractLsb' 32 32) ||| 1 := rfl

/-- Borrow-adjusted high 32 bits `hiAdj = hi32 - lo32[31]` used in `a`. -/
public def hiAdj10 (w : u64) : BitVec 32 :=
  (firstR1 w).extractLsb' 32 32 -
    (if ((secondR2 w).extractLsb' 32 32).getLsbD 31 then 1#32 else 0#32)

/--
Bits `0..30` of `multAHi59` (that is, `a[1..31]`) equal `r2[33..63]` alone.
The first RNG output does not enter these bits: they are the top 31 bits of
the second `next64` output, which `nextLongJ` copies into the low half of `a`
and then `||| 1` leaves bits `1..31` unchanged.
-/
public theorem multAHi59_low31 (w : u64) :
    (multAHi59 w).extractLsb' 0 31 = (secondR2 w).extractLsb' 33 31 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi31 : i < 31 := by omega
  interval_cases i <;>
    simp [multAHi59, multA_eq_norm_or, mixedParityNextLongJNorm]

/--
Bits `31..58` of `multAHi59` (that is, `a[32..59]`) equal `hiAdj[0..27]`.
Those 28 bits are the low 28 bits of `r1[32..63] - r2[63]`; `lo32` enters
only through the single borrow bit.
-/
public theorem multAHi59_high28 (w : u64) :
    (multAHi59 w).extractLsb' 31 28 = (hiAdj10 w).extractLsb' 0 28 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi28 : i < 28 := by omega
  interval_cases i <;>
    simp [multAHi59, multA_eq_norm_or, mixedParityNextLongJNorm, hiAdj10]

/-! ## Fiber injectivity and half-space cardinality boundary -/

/--
Low 5 bits of `D(w, 1, 0)` determine `w`'s low 5 bits: from `D(w₁) = D(w₂)`
we get `w₁ ≡ w₂ (mod 32)`.
-/
theorem low5_eq_of_D_eq {w₁ w₂ : u64}
    (hD : decorationSeed w₁ 1 0 = decorationSeed w₂ 1 0) :
    w₁.setWidth 5 = w₂.setWidth 5 := by
  have h1 := low5_1_0 w₁
  have h2 := low5_1_0 w₂
  rw [hD] at h1
  have hx : w₁.setWidth 5 ^^^ (16#5 : BitVec 5) = w₂.setWidth 5 ^^^ (16#5 : BitVec 5) := by
    rw [← h1, ← h2]
  generalize (w₁.setWidth 5) = a at hx ⊢
  generalize (w₂.setWidth 5) = b at hx ⊢
  revert a b
  decide

/--
`world ↦ world.extractLsb' 5 59` is injective on every fiber of `D(·, 1, 0)`:
two worlds with the same `D` and the same high 59 bits are equal. The low 5
bits are already fixed by `D`, so the high 59 bits determine the rest.
-/
public theorem eq_of_D_eq_of_high59_eq {w₁ w₂ : u64}
    (hD : decorationSeed w₁ 1 0 = decorationSeed w₂ 1 0)
    (hhigh : w₁.extractLsb' 5 59 = w₂.extractLsb' 5 59) :
    w₁ = w₂ := by
  have hlow := low5_eq_of_D_eq hD
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hi5 : i < 5
  · have hb := congrArg (fun v : BitVec 5 => v.getLsbD i) hlow
    simpa [BitVec.getLsbD_setWidth, hi5, show i < 64 by omega] using hb
  · have hib := congrArg (fun v : BitVec 59 => v.getLsbD (i - 5)) hhigh
    simp only [BitVec.getLsbD_extractLsb', show i - 5 < 59 by omega, decide_true,
      Bool.true_and] at hib
    rw [show 5 + (i - 5) = i by omega] at hib
    exact hib

/--
For any fixed observation `o` and guess list `rs`, the image of `cHigh` over
all guesses `g : Fin rs.prod` is a `Finset` of cardinality at most `rs.prod`.
-/
public def attainableImage (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59)
    (o : u64) : Finset (BitVec 59) :=
  Finset.image (fun g : Fin rs.prod =>
    bvOfFn (cHigh.eval affineLUTInterp (inputWires rs o g))) Finset.univ

/-- The attainable image has at most `rs.prod` elements, one per guess. -/
public theorem attainableImage_card_le (rs : List Nat)
    (cHigh : LUTCircuit (64 + digitWidth rs) 59) (o : u64) :
    (attainableImage rs cHigh o).card ≤ rs.prod := by
  have h := Finset.card_image_le (s := Finset.univ) (f := fun g : Fin rs.prod =>
    bvOfFn (cHigh.eval affineLUTInterp (inputWires rs o g)))
  simpa [attainableImage] using h

/--
Every `High59Unranker` forces each fiber's target set to sit inside the
attainable image of size at most `rs.prod ≤ 2^58`: at most half of the `2^59`
possible 59-bit values. Combined with fiber injectivity, a successful decoder
must cover every distinct high-59 target that appears on a fiber.
-/
public theorem high59Unranker_fiber_subset (chunkX chunkZ : u64) (budget : Nat)
    (h : High59Unranker chunkX chunkZ budget) :
    ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
      0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
      cHigh.program.cost affineLUTCost ≤ budget ∧
      ∀ world : u64,
        world.extractLsb' 5 59 ∈ attainableImage rs cHigh (decorationSeed world chunkX chunkZ) := by
  obtain ⟨rs, cHigh, hpos, hN, hcost, hspec⟩ := h
  refine ⟨rs, cHigh, hpos, hN, hcost, fun world => ?_⟩
  obtain ⟨g, hg⟩ := hspec world
  rw [attainableImage, Finset.mem_image]
  exact ⟨g, Finset.mem_univ g, hg⟩

/-- Membership in the attainable image is exact `∃ g` output equality. -/
public theorem mem_attainableImage_iff (rs : List Nat)
    (cHigh : LUTCircuit (64 + digitWidth rs) 59) (o : u64) (u : BitVec 59) :
    u ∈ attainableImage rs cHigh o ↔
      ∃ g : Fin rs.prod, bvOfFn (cHigh.eval affineLUTInterp (inputWires rs o g)) = u := by
  simp [attainableImage]
