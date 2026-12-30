module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.SymbolicTier2
public import Minecraft.Computability.CircuitIR
import Minecraft.Decoration.SeedSpace
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
open Cslib.Circuits

def decA (w : u64) : u64 :=
  (nextLongJ.run (xSetSeed w)).1 ||| 1#64

def decB (w : u64) : u64 :=
  (nextLongJ.run (nextLongJ.run (xSetSeed w)).2).1 ||| 1#64

def decSumAx (x z w : u64) : u64 :=
  x * decA w + z * decB w

lemma decA_odd (w : u64) : (decA w).getLsbD 0 = true := by
  unfold decA
  simp

lemma decB_odd (w : u64) : (decB w).getLsbD 0 = true := by
  unfold decB
  simp

lemma ax_sixteen_mul_add_eq_shiftLeft (x z a b : u64) :
    (16 : u64) * x * a + (16 : u64) * z * b = (x * a + z * b) <<< 4 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_mul,
    BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
  change (((16 * x.toNat % 2 ^ 64 * a.toNat % 2 ^ 64) +
      (16 * z.toNat % 2 ^ 64 * b.toNat % 2 ^ 64)) % 2 ^ 64) =
    (((x.toNat * a.toNat % 2 ^ 64 + z.toNat * b.toNat % 2 ^ 64) % 2 ^ 64) <<< 4) % 2 ^ 64
  rw [Nat.shiftLeft_eq]
  simp only [Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  ring

lemma decorationObs_eq_decSumAx (x z w : u64) :
    decorationObs x z w = (decSumAx x z w <<< 4) ^^^ w := by
  change (16 * x * decA w + 16 * z * decB w) ^^^ w = (decSumAx x z w <<< 4) ^^^ w
  rw [decSumAx]
  congr 1
  exact ax_sixteen_mul_add_eq_shiftLeft x z (decA w) (decB w)

lemma ax_getLsbD_zero_eq_mod2 (u : u64) : u.getLsbD 0 = decide (u.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

lemma decSumAx_getLsbD_zero (x z w : u64) :
    (decSumAx x z w).getLsbD 0 = (x + z).getLsbD 0 := by
  have ha : (decA w).toNat % 2 = 1 := by
    have h := decA_odd w
    rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq] at h
    exact h
  have hb : (decB w).toNat % 2 = 1 := by
    have h := decB_odd w
    rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq] at h
    exact h
  rw [ax_getLsbD_zero_eq_mod2, ax_getLsbD_zero_eq_mod2, decSumAx, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_add]
  have hmod2 : ∀ n : ℕ, (n % 2 ^ 64) % 2 = n % 2 := fun n =>
    Nat.mod_mod_of_dvd n (by decide : 2 ∣ 2 ^ 64)
  rw [hmod2, hmod2, Nat.add_mod, hmod2, hmod2,
    Nat.mul_mod x.toNat, ha, Nat.mul_mod z.toNat, hb]
  simp [Nat.add_mod]

lemma ax_setWidth_sub {w : ℕ} (a b : BitVec w) {n : ℕ} (hn : n ≤ w) :
    (a - b).setWidth n = a.setWidth n - b.setWidth n := by
  have h : (a - b).setWidth n + b.setWidth n = a.setWidth n := by
    rw [← BitVec.setWidth_add _ _ hn, BitVec.sub_add_cancel]
  have h2 := congrArg (· + -(b.setWidth n)) h
  rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero] at h2
  rw [h2, ← BitVec.sub_eq_add_neg]

lemma ax_setWidth_zero_of_le {u : u64} {m n : ℕ} (hmn : m ≤ n) (h : u.setWidth n = 0) :
    u.setWidth m = 0 := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth] at h1
  have h2 : u.toNat % 2 ^ n = 0 := by simpa using h1
  rw [BitVec.toNat_setWidth]
  change u.toNat % 2 ^ m = 0
  exact Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 hmn) (Nat.dvd_of_mod_eq_zero h2))

lemma ax_setWidth_mul_of_dvd {a b : u64} {m : ℕ} (hm : m < 64)
    (ha : a.setWidth m = 0) (hb : b.setWidth 1 = 0) :
    (a * b).setWidth (m + 1) = 0 := by
  have hm1 : m + 1 ≤ 64 := by omega
  have ha' : 2 ^ m ∣ a.toNat := by
    have h := congrArg BitVec.toNat ha
    rw [BitVec.toNat_setWidth] at h
    exact Nat.dvd_of_mod_eq_zero (by simpa using h)
  have hb' : 2 ∣ b.toNat := by
    have h := congrArg BitVec.toNat hb
    rw [BitVec.toNat_setWidth] at h
    exact Nat.dvd_of_mod_eq_zero (by simpa using h)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm1)]
  change (a.toNat * b.toNat) % 2 ^ (m + 1) = 0
  apply Nat.mod_eq_zero_of_dvd
  rw [Nat.pow_succ]
  exact Nat.mul_dvd_mul ha' hb'

lemma ax_setWidth1_sub_odd {a b : u64} (ha : a.getLsbD 0 = true) (hb : b.getLsbD 0 = true) :
    (b - a).setWidth 1 = 0 := by
  rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq] at ha hb
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, Nat.pow_one,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  change (2 ^ 64 - a.toNat + b.toNat) % 2 = 0
  omega

lemma ax_getLsbD_eq_of_sub_setWidth_zero {u v : u64} {m : ℕ} (hm : m < 64)
    (heq : (v - u).setWidth (m + 1) = 0) {j : ℕ} (hjm : j ≤ m) :
    v.getLsbD j = u.getLsbD j := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hsub : v.setWidth (m + 1) - u.setWidth (m + 1) = 0 := by
    rw [← ax_setWidth_sub v u hm1]
    exact heq
  have heq' : v.setWidth (m + 1) = u.setWidth (m + 1) := by
    rw [← BitVec.sub_add_cancel (v.setWidth (m + 1)) (u.setWidth (m + 1)), hsub]
    simp
  have hbit := congrArg (fun b => b.getLsbD j) heq'
  have hjlt : j < m + 1 := by omega
  simp only [BitVec.getLsbD_setWidth, hjlt, decide_true, Bool.true_and] at hbit
  exact hbit

lemma ax_getLsbD_of_sub_setWidth_twoPow {u v : u64} {m : ℕ} (hm : m < 64)
    (hdiff : (v - u).setWidth (m + 1) = BitVec.twoPow (m + 1) m) :
    (∀ j < m, v.getLsbD j = u.getLsbD j) ∧ v.getLsbD m = !(u.getLsbD m) := by
  have hm1 : m + 1 ≤ 64 := by omega
  let u' : BitVec (m + 1) := u.setWidth (m + 1)
  let v' : BitVec (m + 1) := v.setWidth (m + 1)
  have hv_eq : v' = u' + BitVec.twoPow (m + 1) m := by
    have hsub : v' - u' = BitVec.twoPow (m + 1) m := by
      dsimp only [u', v']
      rw [← ax_setWidth_sub v u hm1]
      exact hdiff
    rw [← hsub, BitVec.add_comm, BitVec.sub_add_cancel]
  have htp_nat : (BitVec.twoPow (m + 1) m).toNat = 2 ^ m := by
    rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  have hv_nat : v'.toNat = (u'.toNat + 2 ^ m) % 2 ^ (m + 1) := by
    rw [hv_eq, BitVec.toNat_add, htp_nat]
  have hu_lt : u'.toNat < 2 ^ (m + 1) := u'.isLt
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  constructor
  · intro j hjm
    have hjlt : j < m + 1 := by omega
    have hmul : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have h2 : 2 ∣ 2 ^ (m - j) := dvd_pow_self 2 (by omega)
    have hbit : v'.getLsbD j = u'.getLsbD j := by
      rw [BitVec.getLsbD, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      by_cases hlt : u'.toNat < 2 ^ m
      · have hmod : v'.toNat = u'.toNat + 2 ^ m := by
          rw [hv_nat, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
          Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, Nat.add_zero, Nat.mod_mod]
      · have hmod : v'.toNat = u'.toNat - 2 ^ m := by
          have hsub : u'.toNat + 2 ^ m = 2 ^ (m + 1) + (u'.toNat - 2 ^ m) := by omega
          rw [hv_nat, hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hadd : u'.toNat = v'.toNat + 2 ^ m := by omega
        have hstep : (v'.toNat + 2 ^ m) / 2 ^ j % 2 = v'.toNat / 2 ^ j % 2 := by
          rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
            Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, Nat.add_zero, Nat.mod_mod]
        rw [hadd, hstep]
    dsimp only [u', v'] at hbit
    simp only [BitVec.getLsbD_setWidth, hjlt, decide_true, Bool.true_and] at hbit
    exact hbit
  · have hmlt : m < m + 1 := by omega
    have hbit : v'.getLsbD m = !(u'.getLsbD m) := by
      rw [BitVec.getLsbD, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      by_cases hlt : u'.toNat < 2 ^ m
      · have hmod : v'.toNat = u'.toNat + 2 ^ m := by
          rw [hv_nat, Nat.mod_eq_of_lt (by omega)]
        have hu0 : u'.toNat / 2 ^ m = 0 := Nat.div_eq_of_lt hlt
        have hv1 : v'.toNat / 2 ^ m = 1 := by
          rw [hmod, Nat.add_div_right _ (Nat.two_pow_pos m), hu0]
        rw [hu0, hv1]
        decide
      · have hmod : v'.toNat = u'.toNat - 2 ^ m := by
          have hsub : u'.toNat + 2 ^ m = 2 ^ (m + 1) + (u'.toNat - 2 ^ m) := by omega
          rw [hv_nat, hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hv0 : v'.toNat / 2 ^ m = 0 := Nat.div_eq_of_lt (by omega)
        have hu1 : u'.toNat / 2 ^ m = 1 := by
          have hadd : u'.toNat = v'.toNat + 2 ^ m := by omega
          rw [hadd, Nat.add_div_right _ (Nat.two_pow_pos m), hv0]
        rw [hu1, hv0]
        decide
    dsimp only [u', v'] at hbit
    simp only [BitVec.getLsbD_setWidth, hmlt, decide_true, Bool.true_and] at hbit
    exact hbit

lemma odd_mul_twoPow {u : u64} {m : ℕ} (hm : m < 64) (hu : u.getLsbD 0 = true) :
    u.setWidth (m + 1) * BitVec.twoPow (m + 1) m = BitVec.twoPow (m + 1) m := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hu0 : (u.setWidth (m + 1)).toNat % 2 = 1 := by
    rw [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
    rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq] at hu
    exact hu
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_twoPow,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  rcases Nat.odd_iff.mpr hu0 with ⟨q, hq⟩
  rw [hq]
  have hsplit : (2 * q + 1) * 2 ^ m = 2 ^ m + 2 ^ (m + 1) * q := by
    rw [Nat.pow_succ]; ring
  rw [hsplit, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]

lemma decSumAx_obs_xor_eq_of_z_dvd {x z w₁ w₂ : u64}
    (hz : z.setWidth 59 = 0) (ha : (decA w₂ - decA w₁).setWidth 60 = 0) :
    decorationObs x z w₂ ^^^ decorationObs x z w₁ = w₂ ^^^ w₁ := by
  have hzb : (z * (decB w₂ - decB w₁)).setWidth 60 = 0 :=
    ax_setWidth_mul_of_dvd (by decide) hz (ax_setWidth1_sub_odd (decB_odd w₁) (decB_odd w₂))
  have hdiff : (decSumAx x z w₂ - decSumAx x z w₁).setWidth 60 = 0 := by
    have hrew : decSumAx x z w₂ - decSumAx x z w₁ =
        x * (decA w₂ - decA w₁) + z * (decB w₂ - decB w₁) := by
      dsimp only [decSumAx]
      rw [BitVec.mul_sub, BitVec.mul_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_mul _ _ (by decide), ha, hzb]
    simp
  have hsh : decSumAx x z w₂ <<< 4 = decSumAx x z w₁ <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases hj4 : j < 4
    · simp [hj4]
    · have hbit := ax_getLsbD_eq_of_sub_setWidth_zero (m := 59) (by decide) hdiff (j := j - 4) (by omega)
      simp [hj, hj4, hbit]
  rw [decorationObs_eq_decSumAx, decorationObs_eq_decSumAx, hsh]
  have hcancel : ∀ a b c : u64, (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := fun a b c => by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_xor]
    exact (by decide : ∀ p q r : Bool, ((p ^^ q) ^^ (p ^^ r)) = (q ^^ r)) _ _ _
  exact hcancel _ _ _

lemma decSumAx_diff_of_z_dvd {x z w₁ w₂ : u64} {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 59)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (ha : (decA w₂ - decA w₁).setWidth (m + 1) = BitVec.twoPow (m + 1) m) :
    (∀ j < m, (decSumAx x z w₂).getLsbD j = (decSumAx x z w₁).getLsbD j) ∧
      (decSumAx x z w₂).getLsbD m = !((decSumAx x z w₁).getLsbD m) := by
  have hm64 : m + 1 ≤ 64 := by omega
  have hzm : z.setWidth m = 0 := ax_setWidth_zero_of_le hm hz
  have hzb : (z * (decB w₂ - decB w₁)).setWidth (m + 1) = 0 :=
    ax_setWidth_mul_of_dvd (by omega) hzm (ax_setWidth1_sub_odd (decB_odd w₁) (decB_odd w₂))
  have hdiff : (decSumAx x z w₂ - decSumAx x z w₁).setWidth (m + 1) = BitVec.twoPow (m + 1) m := by
    have hrew : decSumAx x z w₂ - decSumAx x z w₁ =
        x * (decA w₂ - decA w₁) + z * (decB w₂ - decB w₁) := by
      dsimp only [decSumAx]
      rw [BitVec.mul_sub, BitVec.mul_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ hm64, BitVec.setWidth_mul _ _ hm64, ha, hzb,
      odd_mul_twoPow (by omega) hx]
    simp
  exact ax_getLsbD_of_sub_setWidth_twoPow (by omega) hdiff

lemma decSumAx_obs_xor_eq_of_x_dvd {x z w₁ w₂ : u64}
    (hx : x.setWidth 59 = 0) (hb : (decB w₂ - decB w₁).setWidth 60 = 0) :
    decorationObs x z w₂ ^^^ decorationObs x z w₁ = w₂ ^^^ w₁ := by
  have hxa : (x * (decA w₂ - decA w₁)).setWidth 60 = 0 :=
    ax_setWidth_mul_of_dvd (by decide) hx (ax_setWidth1_sub_odd (decA_odd w₁) (decA_odd w₂))
  have hdiff : (decSumAx x z w₂ - decSumAx x z w₁).setWidth 60 = 0 := by
    have hrew : decSumAx x z w₂ - decSumAx x z w₁ =
        x * (decA w₂ - decA w₁) + z * (decB w₂ - decB w₁) := by
      dsimp only [decSumAx]
      rw [BitVec.mul_sub, BitVec.mul_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ (by decide), hxa, BitVec.setWidth_mul _ _ (by decide), hb]
    simp
  have hsh : decSumAx x z w₂ <<< 4 = decSumAx x z w₁ <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases hj4 : j < 4
    · simp [hj4]
    · have hbit := ax_getLsbD_eq_of_sub_setWidth_zero (m := 59) (by decide) hdiff (j := j - 4) (by omega)
      simp [hj, hj4, hbit]
  rw [decorationObs_eq_decSumAx, decorationObs_eq_decSumAx, hsh]
  have hcancel : ∀ a b c : u64, (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := fun a b c => by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_xor]
    exact (by decide : ∀ p q r : Bool, ((p ^^ q) ^^ (p ^^ r)) = (q ^^ r)) _ _ _
  exact hcancel _ _ _

lemma decSumAx_diff_of_x_dvd {x z w₁ w₂ : u64} {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 59)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (hb : (decB w₂ - decB w₁).setWidth (m + 1) = BitVec.twoPow (m + 1) m) :
    (∀ j < m, (decSumAx x z w₂).getLsbD j = (decSumAx x z w₁).getLsbD j) ∧
      (decSumAx x z w₂).getLsbD m = !((decSumAx x z w₁).getLsbD m) := by
  have hm64 : m + 1 ≤ 64 := by omega
  have hxm : x.setWidth m = 0 := ax_setWidth_zero_of_le hm hx
  have hxa : (x * (decA w₂ - decA w₁)).setWidth (m + 1) = 0 :=
    ax_setWidth_mul_of_dvd (by omega) hxm (ax_setWidth1_sub_odd (decA_odd w₁) (decA_odd w₂))
  have hdiff : (decSumAx x z w₂ - decSumAx x z w₁).setWidth (m + 1) = BitVec.twoPow (m + 1) m := by
    have hrew : decSumAx x z w₂ - decSumAx x z w₁ =
        x * (decA w₂ - decA w₁) + z * (decB w₂ - decB w₁) := by
      dsimp only [decSumAx]
      rw [BitVec.mul_sub, BitVec.mul_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ hm64, hxa, BitVec.setWidth_mul _ _ hm64, hb,
      odd_mul_twoPow (by omega) hz]
    simp
  exact ax_getLsbD_of_sub_setWidth_twoPow (by omega) hdiff

def xorCombAux (vecs : Vector u64 64) (d : u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => xorCombAux vecs d k ^^^
      if h : k < 64 then (if d.getLsbD k then vecs[k] else 0#64) else 0#64

lemma gf2Dot_xorComb_false (u : u64) (vecs : Vector u64 64) (d : u64)
    (h : ∀ r : Fin 64, gf2InnerProduct u vecs[r] = false) :
    gf2InnerProduct u (xorCombAux vecs d 64) = false := by
  suffices hs : ∀ k ≤ 64, gf2InnerProduct u (xorCombAux vecs d k) = false from hs 64 le_rfl
  intro k hk
  induction k with
  | zero => exact gf2Dot_zero_right u
  | succ k ih =>
    have hklt : k < 64 := by omega
    rw [xorCombAux]
    simp only [hklt, ↓reduceDIte]
    rw [gf2Dot_xor_right, ih (by omega), gf2Dot_ite_zero_right]
    have hkv : gf2InnerProduct u (vecs[k]'hklt) = false := h ⟨k, hklt⟩
    rw [hkv]
    simp

lemma gf2Dot_eq_of_unique_bit (u v : u64) (b : Fin 64)
    (h : ∀ j : Fin 64, j ≠ b → (u.getLsbD j.val && v.getLsbD j.val) = false) :
    gf2InnerProduct u v = (u.getLsbD b.val && v.getLsbD b.val) := by
  suffices hs : ∀ k ≤ 64, gf2DotAux k u v =
      if b.val < k then (u.getLsbD b.val && v.getLsbD b.val) else false by
    have h64 := hs 64 le_rfl
    simpa [gf2InnerProduct, b.isLt] using h64
  intro k
  induction k with
  | zero => intro _; simp [gf2DotAux]
  | succ k ih =>
    intro hk
    have hklt : k < 64 := by omega
    rw [gf2DotAux, ih (by omega)]
    by_cases hkb : k = b.val
    · subst hkb
      simp
    · have hne : (⟨k, hklt⟩ : Fin 64) ≠ b := fun heq => hkb (congrArg Fin.val heq)
      rw [h ⟨k, hklt⟩ hne, Bool.xor_false]
      have hiff : b.val < k + 1 ↔ b.val < k := by omega
      simp [hiff]

lemma decObs_affine_eq_generic {x z : u64} (hodd : (x + z).getLsbD 0 = true)
    (eqPairs : Vector (u64 × u64) 64) (invRows : Vector u64 64) (diffPairs : Vector (u64 × u64) 59)
    (heq : ∀ r : Fin 64,
      decorationObs x z eqPairs[r].2 ^^^ decorationObs x z eqPairs[r].1 =
        eqPairs[r].2 ^^^ eqPairs[r].1)
    (hinv : ∀ j : Fin 64,
      xorCombAux (Vector.ofFn fun r : Fin 64 => eqPairs[r].2 ^^^ eqPairs[r].1) invRows[j] 64 =
        BitVec.twoPow 64 j.val)
    (hdiff : ∀ m0 : Fin 59,
      (∀ j < m0.val + 1,
        (decSumAx x z diffPairs[m0].2).getLsbD j = (decSumAx x z diffPairs[m0].1).getLsbD j) ∧
      (decSumAx x z diffPairs[m0].2).getLsbD (m0.val + 1) =
        !((decSumAx x z diffPairs[m0].1).getLsbD (m0.val + 1)))
    (S T : u64) (c : Bool)
    (h : ∀ w : u64, (gf2InnerProduct S (decorationObs x z w) ^^ c) = gf2InnerProduct T w) :
    S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4 := by
  let deltas : Vector u64 64 := Vector.ofFn fun r : Fin 64 => eqPairs[r].2 ^^^ eqPairs[r].1
  have hST_zero : ∀ r : Fin 64, gf2InnerProduct (S ^^^ T) deltas[r] = false := by
    intro r
    have h1 := h eqPairs[r].1
    have h2 := h eqPairs[r].2
    have hxor : gf2InnerProduct S (decorationObs x z eqPairs[r].2 ^^^ decorationObs x z eqPairs[r].1) =
        gf2InnerProduct T (eqPairs[r].2 ^^^ eqPairs[r].1) := by
      rw [gf2Dot_xor_right, gf2Dot_xor_right]
      have hbool : ∀ a b t₁ t₂ c : Bool, (a ^^ c) = t₁ → (b ^^ c) = t₂ → (b ^^ a) = (t₂ ^^ t₁) := by
        decide
      exact hbool _ _ _ _ _ h1 h2
    rw [heq r] at hxor
    have hd : deltas[r] = eqPairs[r].2 ^^^ eqPairs[r].1 := by simp [deltas]
    rw [hd, gf2Dot_xor, hxor, Bool.xor_self]
  have hST : S = T := by
    have hxor0 : S ^^^ T = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      let jf : Fin 64 := ⟨j, hj⟩
      have h0 := gf2Dot_xorComb_false (S ^^^ T) deltas invRows[jf] hST_zero
      rw [hinv jf, gf2Dot_unit_right] at h0
      rw [h0, BitVec.getLsbD_zero]
    have := congrArg (· ^^^ T) hxor0
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
    exact this
  subst hST
  have hFconst : ∀ w : u64, gf2InnerProduct S (decSumAx x z w <<< 4) = c := by
    intro w
    have hw := h w
    rw [decorationObs_eq_decSumAx, gf2Dot_xor_right] at hw
    have hbool : ∀ a b c : Bool, ((a ^^ b) ^^ c) = b → a = c := by decide
    exact hbool _ _ _ hw
  have hhi : ∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false := by
    by_contra hne
    push Not at hne
    let P : Finset (Fin 64) := Finset.univ.filter (fun j : Fin 64 => 5 ≤ j.val ∧ S.getLsbD j.val = true)
    have hPne : P.Nonempty := by
      obtain ⟨j, hj5, hjb⟩ := hne
      have hjt : S.getLsbD j.val = true := by cases h' : S.getLsbD j.val <;> simp_all
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj5, hjt⟩⟩
    let b : Fin 64 := P.max' hPne
    have hbmem := Finset.mem_filter.mp (P.max'_mem hPne)
    have hb5 : 5 ≤ b.val := hbmem.2.1
    have hbS : S.getLsbD b.val = true := hbmem.2.2
    have hbmax : ∀ j : Fin 64, b.val < j.val → S.getLsbD j.val = false := by
      intro j hj
      cases hjb : S.getLsbD j.val
      · rfl
      · exfalso
        have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hjb⟩
        have hle : j ≤ b := P.le_max' j hjP
        exact absurd hj (not_lt.mpr hle)
    let m0 : Fin 59 := ⟨b.val - 5, by omega⟩
    obtain ⟨hpres, hflip⟩ := hdiff m0
    have hm_eq : m0.val + 1 = b.val - 4 := by dsimp only [m0]; omega
    rw [hm_eq] at hpres hflip
    let D : u64 := (decSumAx x z diffPairs[m0].2 <<< 4) ^^^ (decSumAx x z diffPairs[m0].1 <<< 4)
    have hD_zero : gf2InnerProduct S D = false := by
      dsimp only [D]
      rw [gf2Dot_xor_right, hFconst, hFconst, Bool.xor_self]
    have hD_b : D.getLsbD b.val = true := by
      dsimp only [D]
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      have hnot4 : ¬ (b.val < 4) := by omega
      simp only [b.isLt, hnot4, decide_true, decide_false, Bool.not_false, Bool.true_and, hflip]
      cases (decSumAx x z diffPairs[m0].1).getLsbD (b.val - 4) <;> decide
    have hD_uniq : ∀ j : Fin 64, j ≠ b → (S.getLsbD j.val && D.getLsbD j.val) = false := by
      intro j hjb
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjb) with hlt | hgt
      · have hDj : D.getLsbD j.val = false := by
          dsimp only [D]
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
          by_cases hj4 : j.val < 4
          · simp [hj4]
          · simp only [j.isLt, hj4, decide_true, decide_false, Bool.not_false, Bool.true_and,
              hpres (j.val - 4) (by omega), Bool.xor_self]
        rw [hDj, Bool.and_false]
      · rw [hbmax j hgt, Bool.false_and]
    have hD_one : gf2InnerProduct S D = true := by
      rw [gf2Dot_eq_of_unique_bit S D b hD_uniq, hbS, hD_b]
      rfl
    rw [hD_zero] at hD_one
    exact Bool.noConfusion hD_one
  refine ⟨rfl, hhi, ?_⟩
  have hc := hFconst 0#64
  have huniq4 : ∀ j : Fin 64, j ≠ ⟨4, by decide⟩ →
      (S.getLsbD j.val && (decSumAx x z 0#64 <<< 4).getLsbD j.val) = false := by
    intro j hj4
    have hne : j.val ≠ 4 := fun heq => hj4 (Fin.ext heq)
    by_cases hlt4 : j.val < 4
    · rw [BitVec.getLsbD_shiftLeft]
      simp [hlt4]
    · rw [hhi j (by omega), Bool.false_and]
  rw [gf2Dot_eq_of_unique_bit S _ ⟨4, by decide⟩ huniq4] at hc
  have hsh4 : (decSumAx x z 0#64 <<< 4).getLsbD 4 = true := by
    rw [BitVec.getLsbD_shiftLeft]
    simp only [show 4 < 64 by decide, show ¬ (4 < 4) by decide, decide_true, decide_false,
      Bool.not_false, Bool.true_and, Nat.sub_self, decSumAx_getLsbD_zero, hodd]
  rw [hsh4, Bool.and_true] at hc
  exact hc.symm

def eqPairsA60 : Vector (u64 × u64) 64 := #v[
  (0x419c6292899146aa#64, 0xa6af7fd066c50e52#64),
  (0xa018d528769150db#64, 0xa8cc5f230fff6ff2#64),
  (0xaab72b819562f2c4#64, 0xd438f78cd4af23bd#64),
  (0x1e53666f199affd6#64, 0x36a13b79d27bd817#64),
  (0x2081599267cb0d8d#64, 0x79f9ee01f8cf09a0#64),
  (0x07ed8fb659b23ab7#64, 0x8530b740a424cae8#64),
  (0x414ab1f6caa4c055#64, 0xfd082eb4b4ef2f10#64),
  (0xd8dfe59136cc4f42#64, 0xf912df68b506906d#64),
  (0x6b7d115eb05e765e#64, 0x815412ecaeae62cc#64),
  (0x16a7c4b65c3bd3b2#64, 0x4061ea6d1148bbd7#64),
  (0x6d2d6ac2ba8d2641#64, 0xad254448f6654915#64),
  (0x273eb58dfad6c871#64, 0xc4319a64f61fbd77#64),
  (0x2f939bccb10288ed#64, 0xb39c581f385e7f44#64),
  (0x1edc0896f4b3c010#64, 0x43b4ec60d7ec4e72#64),
  (0x115998870575c457#64, 0xa1f2fa9adc818192#64),
  (0xa39ab157097e0129#64, 0xe1c781f99cc09e2e#64),
  (0x458bbfa0413e78b7#64, 0xac97664418cb148e#64),
  (0x369539c4c2067934#64, 0x44eb027e27d2f4af#64),
  (0x1fe4b8197727d369#64, 0xbea15469899d977d#64),
  (0x2be47fabad54ce48#64, 0x350ff8f94f1fc600#64),
  (0x1a400cc38916ceb7#64, 0x4a8b9627cf83a9df#64),
  (0x4c7a3817413f2656#64, 0xefd85ba4681ae17f#64),
  (0xac258627fa1eb02d#64, 0xbd2c54f3a24f38fe#64),
  (0x5c3bfa29f123e61e#64, 0x97c37377ab0be670#64),
  (0x540ba437b0267c94#64, 0x890b0dd16cf1c1fc#64),
  (0x28cdb06345e8d61b#64, 0x93e5d11432809068#64),
  (0x3321c54d14464ae5#64, 0x7703d90ec3c73e75#64),
  (0x0e619e26247c829b#64, 0x41ba0ae34b86725d#64),
  (0x699447d600f080ab#64, 0xfdc94b8264691183#64),
  (0x29a7190e07507467#64, 0x6ccede6e497bd3bc#64),
  (0xa033bd5c4e0334dc#64, 0xc1d5c08f78d2cbe2#64),
  (0x9551a2bd9adb29e5#64, 0x97b73c1ea3b083cc#64),
  (0xc874c6d1a4dbb106#64, 0xf91a35c439207b02#64),
  (0x6aa381f3136bd65c#64, 0xa48e666827ba5b7b#64),
  (0x9f97b85ad45aa258#64, 0xcc9f0f6a8eef509b#64),
  (0x95bb9350062f0607#64, 0xfdf1497b873dbbdb#64),
  (0x3b616be7459ac551#64, 0xb541e1e08da921c8#64),
  (0x02645b4473b78df3#64, 0xbf16856259f96c49#64),
  (0xd7dcd594483ac4d1#64, 0xdd8cdb66c37e3c68#64),
  (0x0fc2f083e98cd9b1#64, 0xf5dd918b45f3089a#64),
  (0x852e5c4ba1d79704#64, 0xd007339b7bd140e6#64),
  (0x56def6cd4d7b6b6f#64, 0xec77c4e112ca2330#64),
  (0x0205b0c2af427e7d#64, 0x17686ffc5844b44a#64),
  (0x0b305567f2656d4d#64, 0x3c6059b0ded4a3ce#64),
  (0x262046d72ec57106#64, 0x446bc49bfe526b3c#64),
  (0x534dc1a2f5e603fa#64, 0xc167d6dd7378e3d4#64),
  (0x57266e9ef878577f#64, 0x71b7d52648be84e2#64),
  (0x5f78e73ddad2643f#64, 0x5f99829d241d8d7c#64),
  (0x0649dc83e17b7369#64, 0x0932fe411d21d5d5#64),
  (0x42adf128ca1b3edd#64, 0x4d860db6e6b723fc#64),
  (0x26fba2f1e88a1cbb#64, 0x3b0d0c346a636045#64),
  (0x75b9fb5605dad991#64, 0xb08b0bd664024754#64),
  (0x5b91bf80ff719e25#64, 0x76c1b678c66c0779#64),
  (0x674321024a64185f#64, 0x6f4283af3af4c477#64),
  (0xce275f7221243f4a#64, 0xfd56bde48cc78c94#64),
  (0xa2b0fa57f3dd5aa1#64, 0xb6e5a40272876436#64),
  (0x22c97a2aa3213ecf#64, 0xd6b2102241509663#64),
  (0x96bf1086a7fd937a#64, 0xca40782c70e9fd2f#64),
  (0x1f405788744036da#64, 0xe5a1f3fc942354cd#64),
  (0x14dc15adb1802997#64, 0x2549a1ab6f3b7088#64),
  (0xadf10d608ea3f19e#64, 0xd7b8c2bf8585192a#64),
  (0x30fbb438b8263175#64, 0xf2928ce3019b86ba#64),
  (0x1116857bb99b72b2#64, 0xc3f991a08ce2eb24#64),
  (0x12aa72ca48137357#64, 0x6d6bd2bcc9dd2c9e#64)
]

def invRowsA60 : Vector u64 64 := #v[
  0x5e122f0ce0319e89#64, 0xc172ee5f45d87bf8#64, 0xfb616e66cb777811#64, 0x1c99356e538bfcdf#64,
  0x2c67253dc5a76e26#64, 0x1062070d21df6774#64, 0x41bd86569e01e531#64, 0xfddbacf935e6d3ff#64,
  0x4a47d120d3639301#64, 0x73685272ac01ed77#64, 0x22ad1a8e86c6bfd5#64, 0x8cb52efe24f47887#64,
  0xf97343c89ee97e2f#64, 0xf1c3145bc6ccfeb1#64, 0xb2f27edeeab77e6f#64, 0xc21b42dffb20485d#64,
  0x74d2a90e6fe4084e#64, 0xf44c51044c329e94#64, 0x4d6f7617061b0697#64, 0xc7faf8e1692876f0#64,
  0x55089f5ede731d7d#64, 0xf5c99f2c08fd538e#64, 0xa27c8e1871a18d62#64, 0xfe64c1b35f2a624d#64,
  0xab265c460bede6e3#64, 0x9801786955693162#64, 0x8a806eb0564c888b#64, 0xee996aba4a1c47c6#64,
  0x2548f9d1ee3c5b6c#64, 0x47a066966b81f59a#64, 0x904c2fb982b6cf6a#64, 0x7078097d0b0e97ed#64,
  0xec28a93ed8cdc005#64, 0xf46511b369063b31#64, 0x8c6059ca3e1a40ad#64, 0xc1b1dae0bb1f1bed#64,
  0x8109ed3ec6849a61#64, 0x57eb593fce70e90c#64, 0x0b2a33c41ee426e9#64, 0x87789f46d36e7f81#64,
  0xe35c8c34cef92cf6#64, 0x05793db0cf6b56e0#64, 0x29fd4e857b398c02#64, 0x74ef8970a4ca77b4#64,
  0xd5221906b29ff67c#64, 0x4f6b5f80ddcf9c6a#64, 0x96b708bca2812291#64, 0x70ae76141f458558#64,
  0x60b25ae84643e216#64, 0x90fd58547baeeac9#64, 0xbf474367798fa22e#64, 0xba3e3157b908e450#64,
  0x3c1aa20502d8bb47#64, 0x43fb2483714b73d9#64, 0x075a90c1e5c9f3f4#64, 0x562f51683927c830#64,
  0xf919a218dee52fa3#64, 0xa1679ab9ee81a41a#64, 0x675939f78219a5a1#64, 0x59f53568d23eaa44#64,
  0x0d182db526176bc6#64, 0x0bf74cd3366dbaf5#64, 0x903657aad52826b9#64, 0x576784521042a802#64
]

def diffPairsA : Vector (u64 × u64) 59 := #v[
  (0x29b1566240215318#64, 0x959035a502e282af#64),
  (0x6021e7b99e6a760b#64, 0xddff8f736f1388c1#64),
  (0x1cc20f26f3e2ceb9#64, 0x8b602b70220311d3#64),
  (0x264914a0834383d2#64, 0xfb33139ca863466b#64),
  (0xf9425a4a60f8cb1b#64, 0x228f372b840b639b#64),
  (0xae558fea7a6b71b5#64, 0xf47f09fa0646b3b3#64),
  (0xc129b1e6bb31da48#64, 0xccb949220d851504#64),
  (0xf170fae185947821#64, 0x7f10d45b0e47df34#64),
  (0xf46cd2cfc84cec79#64, 0x1db2fa98aa1c3833#64),
  (0x1edf99986db6fda8#64, 0xb2b242f1a5d404b2#64),
  (0xce29cd0b4c972db2#64, 0x16cce0019d831e35#64),
  (0xf84f332645ac5c2d#64, 0x389f137b44260c0d#64),
  (0xdf882a460ccb3503#64, 0x18476fc2cb911d78#64),
  (0x72440403c646cabd#64, 0xd17f22e2ebb6beae#64),
  (0xa31429eb978f3e23#64, 0x3a333931afc8d1f7#64),
  (0xebe102a9c4c3de0f#64, 0xdf98ba8a5c5a2589#64),
  (0x6c49b6b8909dbe61#64, 0x6a2f9296db800192#64),
  (0x9db336ec39876c1c#64, 0xce9ca74247c1b497#64),
  (0xd1ac78c1fd195f69#64, 0x22254ed668d20f7a#64),
  (0x4375d8f0d159dbf1#64, 0x1b5bc7408348dad0#64),
  (0x678152cad96e1256#64, 0xd1288dff5c317ee0#64),
  (0x19229b986c75ddfe#64, 0xdfaa285a44c39621#64),
  (0xa66f3b050de9d776#64, 0x8257b8bcd0ba6d3c#64),
  (0x2c1124a27a42359e#64, 0x2263427ca33f617e#64),
  (0x855411af74f83489#64, 0xd05bf269bb4ff6ce#64),
  (0x7e36685f5f4cfc53#64, 0x509131c1727fed3d#64),
  (0xa9f1f279eee2f442#64, 0x33901654e93c6601#64),
  (0x847e914fe5a6a9f6#64, 0x16598ff22b4659cb#64),
  (0xc30bb129a0ef0a06#64, 0xe3dc65e68885bea5#64),
  (0x0e4021929dcdf832#64, 0xa75814b3d8cce588#64),
  (0x0e3091823bf9abd1#64, 0x347275e6000062ea#64),
  (0xec182cd40a1790f7#64, 0x06eec02188e19ca9#64),
  (0x580cf26c867d69a8#64, 0xfea0ef547d4f9fa7#64),
  (0x20122470079f020a#64, 0xd9e51813c8501c60#64),
  (0x6a28eba17d44333b#64, 0xd1375035a927a5ba#64),
  (0x4df7f23d457ad5f7#64, 0xb362dfa03af782e1#64),
  (0xd60948a60dd3463f#64, 0xeb17a7184cf499cd#64),
  (0x345497dc1a08cd17#64, 0x7f5ef350dc6a07a7#64),
  (0xf5ab9183daae60dc#64, 0xa4740fd1d929e2b6#64),
  (0x1fd41f7709525fec#64, 0x1bb48110cbf033f9#64),
  (0x66d60c97435a2875#64, 0x2413b5d90b9d00ea#64),
  (0x2055dfba6657211d#64, 0xf8ed388fbc73dc8a#64),
  (0xcc2eb25133b538d2#64, 0x99b06bd1807e96d5#64),
  (0xfb6f18b8bbaebf25#64, 0xff2772b2b8ad98e8#64),
  (0x97d5d15afadbf421#64, 0x6eead4da1d63749e#64),
  (0xff4c7dff5fc1931c#64, 0x89120bba0ddd209c#64),
  (0xf52da6e5b7540a07#64, 0x67595538c1765bb0#64),
  (0x32bf4ee955cc6f59#64, 0xe3afbbbc3b4500ab#64),
  (0x507e47945073de75#64, 0xe24dc7178a53f709#64),
  (0xce9150afa30402dd#64, 0xd51fdaaf7c986944#64),
  (0x4f50e339212f5180#64, 0x6d1acef29fb5e8d5#64),
  (0xa87c9ac7a5d6a3f0#64, 0x444a9c548ab02550#64),
  (0x162aed5de62eaceb#64, 0xb27042cf025bbee2#64),
  (0xc657faf1aefcff69#64, 0x64c3d41bbec81abe#64),
  (0x96bbb008c2dd809c#64, 0x8485aa5b40594fbb#64),
  (0xfca55066a6b733ef#64, 0x70bdabf9308aa811#64),
  (0xe0f722a728b387d7#64, 0x1d92d0e658c43b28#64),
  (0x076824645708b568#64, 0x623aac972f956776#64),
  (0xf9e7f508f0b9026d#64, 0x73eb52fd5e5b3760#64)
]

def eqPairsB60 : Vector (u64 × u64) 64 := #v[
  (0x69c0020774a17ee3#64, 0xb195f3623250d143#64),
  (0x77369f3e4291014c#64, 0xd9d3d87508201d41#64),
  (0x1aaf320d219642f2#64, 0xf44b0d2506079280#64),
  (0x7613311441c8d6ce#64, 0xe55aba07f9f14b60#64),
  (0x499fbc1bd4af0d8f#64, 0xe0ac8d6aff370932#64),
  (0x866bbcd7ddb2a85f#64, 0xbd9bbe3742a1bd62#64),
  (0x65876f3fa0cfe771#64, 0xb9d3fa948c7de0b3#64),
  (0x724d5d1833fd2cf3#64, 0xc27570d5b6534fcf#64),
  (0x018a0bff335552c2#64, 0xc924499de05f2f8a#64),
  (0x37405743f04ead71#64, 0x8ae6f5e520971345#64),
  (0xb0501280296f3afe#64, 0xce33162dfe63854e#64),
  (0x2a99efd2a44c4dc9#64, 0x78fbfd7d42cdb0ea#64),
  (0xa37f52ed7b5e2cb0#64, 0xd00196f0812bad98#64),
  (0x37d4a54bc6dd93a1#64, 0x74ab28cb8e15fd53#64),
  (0xbd51f291f915057a#64, 0xdd2a6adb45f872cc#64),
  (0x2dc5536f6775d451#64, 0x7955efe62c0ecac7#64),
  (0xce70dd3d65dd3deb#64, 0xf38ab04fa98260b4#64),
  (0x07c4d8a800fabd09#64, 0x2ce2c7081b6bdb25#64),
  (0x16870d2a2a27ee46#64, 0xc104821a1ea870b7#64),
  (0x41fa7d43c5cf72e0#64, 0x5e11455e1e535158#64),
  (0x17ba5f0ea42242b0#64, 0xbc38b9690cab7f0d#64),
  (0x1d9ba71c26c2cd63#64, 0xdd2f082d7f73acf0#64),
  (0xc6e08864c6f27e32#64, 0xc717d5ce026e7ead#64),
  (0x15abacc16a34d8e7#64, 0xeff39d34fa728615#64),
  (0x4617cabc744b0554#64, 0x6745332d7e2006e2#64),
  (0x95aad22df58c4239#64, 0xa1aab24a5751b2a9#64),
  (0x285ee926ed8fcc15#64, 0x99927c6d6aaba194#64),
  (0x3a034d6f0e49466e#64, 0x57f336c2cf4a8190#64),
  (0x12e51fdb9a8339b0#64, 0x67f62ad9ce0d5dbc#64),
  (0x7cbb9cad66639e70#64, 0xbd96a1280d9db8c1#64),
  (0x53384e0178434f64#64, 0x8bb28038283ede4b#64),
  (0x57cdd3e00ba77330#64, 0xa26a5218376839d5#64),
  (0x3331dea035e4c023#64, 0xd7a3bcdf9aea013f#64),
  (0x97defde58241618d#64, 0xba6ae170ed63c8f9#64),
  (0x395dfd238d692fe7#64, 0xb39eb6ed9e529a39#64),
  (0x6ac164bbe8624321#64, 0xea7006b37cb4b206#64),
  (0x4e35579befde771e#64, 0x985ca5d4c8e5527b#64),
  (0x5690f6520950aa23#64, 0xb5dc0d71db14f1ff#64),
  (0x3450b740829544dd#64, 0xf783f2e5ca26fa07#64),
  (0x65f23464678f4b31#64, 0xb755350c2566060f#64),
  (0xb2dd63e0c443dce2#64, 0xb361c5be690ab6c6#64),
  (0xbbccc61497c9d3b9#64, 0xc9112a862a20ae46#64),
  (0x848800253b5d6b88#64, 0xd8744c2088542b0b#64),
  (0x1012719ba14c111d#64, 0x84b03f83de503db3#64),
  (0x07c4f331bb112235#64, 0x4f70ad261dce1cfa#64),
  (0x818fb190cce79c40#64, 0xe2daaee8b3cac935#64),
  (0x2c6638883e388692#64, 0x8ec6a79953df6918#64),
  (0x3bac079d5fe3345d#64, 0x7b564710b10afa35#64),
  (0x1f9c50973d539fb0#64, 0x2856619c7acad65c#64),
  (0x23fde81b0e086fb9#64, 0x9345140d2b7538e2#64),
  (0xaf61b0db979cfd69#64, 0xdb8a99c7be153b2d#64),
  (0x9e179dd8eb114532#64, 0xc341f5827fb25c7f#64),
  (0xa325cd710ab5702f#64, 0xc8039ab5b42e1ffa#64),
  (0x9e9bcec5727bf958#64, 0xfbc4d0d0921b7daa#64),
  (0x27cfbb7c3b075762#64, 0x6559059998a418f0#64),
  (0x53b5e4c4fb7af6a4#64, 0x91bd968cc9dddcc9#64),
  (0x11b140a107b2de96#64, 0x772b2a60df117fc9#64),
  (0x4b49a31e84c1a414#64, 0xb53f8032be362b3e#64),
  (0xbd35140703f3bc17#64, 0xcf5794702fec5ee9#64),
  (0x142d42d49da98903#64, 0x57a341580f148f88#64),
  (0x59f4c858989939df#64, 0xfce2b00067c3d378#64),
  (0x0003e7aba976f21c#64, 0x349fb8f677a9654f#64),
  (0x901b974ef5e70575#64, 0xb40e80224e7adda4#64),
  (0xe50a5ad916191c37#64, 0xeaa60ad41bb3a34c#64)
]

def invRowsB60 : Vector u64 64 := #v[
  0x695619e5aeaf2f8f#64, 0x166972576e23337b#64, 0x2e756a4bda0f5ce4#64, 0x6ffea5438ba61cdf#64,
  0x6563ca8352147bbf#64, 0x1c2a2ff51dfe307f#64, 0xc97386a054b80b95#64, 0xe246a0f5a018507e#64,
  0x683c1eda42634c54#64, 0x23abb442c082ff10#64, 0x547af8ce44cfde27#64, 0x2430a0fff0fac273#64,
  0xe644057dbe9a4444#64, 0x6f0b48464a7a38b2#64, 0xa46e198d1421db48#64, 0x505597d942e7cbea#64,
  0xacdb8e926fb8e9fd#64, 0x75e9bb58a5e05675#64, 0x862e669f6f3968ce#64, 0x372d74312284d6ae#64,
  0xdbd612c6079ed769#64, 0x2fd24ddff70549ee#64, 0x26c872787c1d1b99#64, 0x389fbd0ce78afaf4#64,
  0xdee9be0c4432f42c#64, 0xa623f6d35383738c#64, 0x0735461e6058c762#64, 0xa59b1da8830472aa#64,
  0x3d086eafabd50cf5#64, 0x37aabb0f4e459394#64, 0x7f831db55d440a73#64, 0x9931adb24c7da136#64,
  0xdbd4ce3f4ddf3398#64, 0x8493ff3264f3d7fd#64, 0x4b6783fdf04d1b7d#64, 0xc05df03e912099fb#64,
  0x64c942b43a7697b6#64, 0x4c66c90204bbfef4#64, 0xde7b9bcdc1efe53c#64, 0x3d1354803139269f#64,
  0xa226bd94f654afcf#64, 0x521c38d4d411e3eb#64, 0xf223b0f7e4cc2148#64, 0x6204071662a184e8#64,
  0x74ec450a5b020d55#64, 0xdbd4c1eb9526b8f3#64, 0x64935b470fc6dc9c#64, 0xb15e6766523b6c24#64,
  0x8710c9a1b145e752#64, 0x2847fdd3e25f0b55#64, 0x6ec4a36cfaad4d6a#64, 0xbfa79e73ade716f8#64,
  0x8073028d93edc6f1#64, 0x9df44d9a9102ebba#64, 0xe384a8349192ebeb#64, 0xf0b06be93584592c#64,
  0xd2b918d35443fbfe#64, 0x3197159f9d13f241#64, 0x4a800e5790e03186#64, 0xbeeae4aa32249bbd#64,
  0xf4a38bed350b5a30#64, 0xade9f7d09ea38c2b#64, 0xf2a66d05d59074aa#64, 0x8a43c9de6fe7bf3b#64
]

def diffPairsB : Vector (u64 × u64) 59 := #v[
  (0xb027749053a1e25f#64, 0x4320baec8a56a102#64),
  (0x8680c3da443780e1#64, 0x8954e9f045dd9839#64),
  (0x2fba46ea4150ce89#64, 0xb7dd7dff845fe637#64),
  (0xcd303a063ea2eac3#64, 0xeb66345e3f5c2fea#64),
  (0x27aeef5f05ab6bd1#64, 0x05c85f5508134ba3#64),
  (0xb58dc9900e92ca25#64, 0xf30a8ef3b740325e#64),
  (0x598617af6fb11524#64, 0xcf78017692b5e75e#64),
  (0x6cb14d6826aa9cd4#64, 0x67cccb753f230c25#64),
  (0x4129f7e4a01532c6#64, 0x63858c1794e82f1c#64),
  (0x62086175cb58baaf#64, 0x804515051927cdb2#64),
  (0x3b20dd9c48728bbe#64, 0x42508b5a4fda0bc3#64),
  (0xfddb30502a22732f#64, 0xcd10906ffaf48bfb#64),
  (0x12911476f649c525#64, 0x29be8fd142286d5a#64),
  (0xfb053f3a2ef906de#64, 0x84c31d0df2640560#64),
  (0x1ff5215c5e2452ac#64, 0xf22a72251cbfcfa8#64),
  (0x8dcf2fd41c5a5179#64, 0x5ff2c30bdd49ca53#64),
  (0x98455ad5882f2e41#64, 0x91689ac4704a8e9f#64),
  (0xe5716e5be5025508#64, 0x3ea0a5b814eb9b83#64),
  (0x137bae7729733915#64, 0xebd42c96a62d48d9#64),
  (0xd626de39939dd07e#64, 0xd891a288ba4a3dcd#64),
  (0xa0e309f3694fcde6#64, 0x044239983aac7fad#64),
  (0x3e5789dce05a9376#64, 0x85a94396f137b232#64),
  (0xccd3fbe1cc8d234b#64, 0x759977adbc9550be#64),
  (0xa10ae556e209c9be#64, 0xdf1c35c352886090#64),
  (0x57b46789ba6ff946#64, 0x4ffabfbe4eb650f7#64),
  (0x75b88074fbac0ea8#64, 0x41bd6701424ff1f6#64),
  (0xa90a8ab387a9c07d#64, 0x59d6c4d7c4da651c#64),
  (0x08ccdda2e670254b#64, 0xe4c369c595b20bb5#64),
  (0x266dfbe3ec0f51d2#64, 0xabb02f5745c09926#64),
  (0x3d077a447dc95311#64, 0xe2ed08be41bb6ed4#64),
  (0x265aefe69363eb93#64, 0xee5b6832c73e9acc#64),
  (0xf1acb159c5e7ce47#64, 0x729a2feea0864750#64),
  (0x6924595630c97f39#64, 0xbd77d45c5835af7d#64),
  (0x6e3b569986b0a0aa#64, 0xb5c50543ddb51138#64),
  (0xdc6309b3ede6fabf#64, 0xc75c0a09db9b3830#64),
  (0x0ca72217c3239c4f#64, 0x0dcd6053c1f4ad4e#64),
  (0xdfd5e2e2cae62a2f#64, 0xe7e7f951c9dbca5c#64),
  (0x93a7591640af37c4#64, 0x7dea25e81eaf6b8f#64),
  (0xe2f072256067fa20#64, 0x280d9951e56331cc#64),
  (0xc49a57e496f95a72#64, 0x455c647997649128#64),
  (0x9a861eb7b3bfcd30#64, 0x3e27a557e9ff74e7#64),
  (0x9f995cc7bd998728#64, 0x145c72a17bdc92f7#64),
  (0xb61c5d073c152fe3#64, 0x1657eb7dfa49715f#64),
  (0x8d04bb8a57d02819#64, 0xfb10db0b63564468#64),
  (0x8d9b9a3c22aa0f05#64, 0x667214c962417110#64),
  (0x14db9b049ff55b2d#64, 0x467e61c30b33fd15#64),
  (0x10cd0f572f96b27f#64, 0xd39acb80ab847066#64),
  (0x2daf5ebcaf3d2c59#64, 0x63f3044b912a412d#64),
  (0x436163b88dd22022#64, 0xa8e9fea8db6a6816#64),
  (0xce37608e89bb9ea4#64, 0xdfac7e1a536ba308#64),
  (0x14868004cc99e140#64, 0xe75cebbbf74c3f79#64),
  (0xc662422e921118f7#64, 0x7aca320d01e3c20b#64),
  (0x25c5db9b843da675#64, 0x4db22b445d7a1ed9#64),
  (0x278b3f4668277790#64, 0x9c58883d5b960c17#64),
  (0xcdc574150426ce84#64, 0x8882134809c4eba6#64),
  (0x79c2577724fb4cb7#64, 0x66d6693b07779427#64),
  (0xa5d5b5755056fe30#64, 0x9ff039b6b3aa3dcb#64),
  (0xd30fa4889b4220a1#64, 0xe765ed7b1bf4afb4#64),
  (0x03301dcfab195c7a#64, 0xe358e7a4fadb7c1a#64)
]


def checkEqPairA60 (p : u64 × u64) : Bool :=
  (decA p.2 - decA p.1).setWidth 60 == 0#60

lemma eqPairsA60_ok_0 : ∀ r : Fin 13, checkEqPairA60 (eqPairsA60[r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsA60_ok_1 : ∀ r : Fin 13, checkEqPairA60 (eqPairsA60[13 + r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsA60_ok_2 : ∀ r : Fin 13, checkEqPairA60 (eqPairsA60[26 + r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsA60_ok_3 : ∀ r : Fin 13, checkEqPairA60 (eqPairsA60[39 + r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsA60_ok_4 : ∀ r : Fin 12, checkEqPairA60 (eqPairsA60[52 + r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsA60_ok (r : Fin 64) : (decA eqPairsA60[r].2 - decA eqPairsA60[r].1).setWidth 60 = 0#60 := by
  have h : checkEqPairA60 eqPairsA60[r] = true := by
    by_cases h1 : r.val < 13
    · exact eqPairsA60_ok_0 ⟨r.val, h1⟩
    · by_cases h2 : r.val < 26
      · simpa [show 13 + (r.val - 13) = r.val by omega] using eqPairsA60_ok_1 ⟨r.val - 13, by omega⟩
      · by_cases h3 : r.val < 39
        · simpa [show 26 + (r.val - 26) = r.val by omega] using eqPairsA60_ok_2 ⟨r.val - 26, by omega⟩
        · by_cases h4 : r.val < 52
          · simpa [show 39 + (r.val - 39) = r.val by omega] using eqPairsA60_ok_3 ⟨r.val - 39, by omega⟩
          · simpa [show 52 + (r.val - 52) = r.val by omega] using eqPairsA60_ok_4 ⟨r.val - 52, by omega⟩
  simpa [checkEqPairA60] using h

lemma invRowsA60_ok :
    ∀ j : Fin 64,
      xorCombAux (Vector.ofFn fun r : Fin 64 => eqPairsA60[r].2 ^^^ eqPairsA60[r].1) invRowsA60[j] 64 =
        BitVec.twoPow 64 j.val := by
  decide +kernel

def checkDiffPairA (idx : Fin 59) : Bool :=
  let m := idx.val + 1
  let p := diffPairsA[idx]
  (decA p.2 - decA p.1).setWidth (m + 1) == BitVec.twoPow (m + 1) m

lemma diffPairsA_ok_0 : ∀ r : Fin 12, checkDiffPairA ⟨r.val, by omega⟩ = true := by decide +kernel
lemma diffPairsA_ok_1 : ∀ r : Fin 12, checkDiffPairA ⟨12 + r.val, by omega⟩ = true := by decide +kernel
lemma diffPairsA_ok_2 : ∀ r : Fin 12, checkDiffPairA ⟨24 + r.val, by omega⟩ = true := by decide +kernel
lemma diffPairsA_ok_3 : ∀ r : Fin 12, checkDiffPairA ⟨36 + r.val, by omega⟩ = true := by decide +kernel
lemma diffPairsA_ok_4 : ∀ r : Fin 11, checkDiffPairA ⟨48 + r.val, by omega⟩ = true := by decide +kernel

lemma diffPairsA_ok (idx : Fin 59) :
    (decA diffPairsA[idx].2 - decA diffPairsA[idx].1).setWidth (idx.val + 2) =
      BitVec.twoPow (idx.val + 2) (idx.val + 1) := by
  have h : checkDiffPairA idx = true := by
    by_cases h1 : idx.val < 12
    · exact diffPairsA_ok_0 ⟨idx.val, h1⟩
    · by_cases h2 : idx.val < 24
      · have := diffPairsA_ok_1 ⟨idx.val - 12, by omega⟩
        rwa [show (⟨12 + (idx.val - 12), _⟩ : Fin 59) = idx from Fin.ext (by simp; omega)] at this
      · by_cases h3 : idx.val < 36
        · have := diffPairsA_ok_2 ⟨idx.val - 24, by omega⟩
          rwa [show (⟨24 + (idx.val - 24), _⟩ : Fin 59) = idx from Fin.ext (by simp; omega)] at this
        · by_cases h4 : idx.val < 48
          · have := diffPairsA_ok_3 ⟨idx.val - 36, by omega⟩
            rwa [show (⟨36 + (idx.val - 36), _⟩ : Fin 59) = idx from Fin.ext (by simp; omega)] at this
          · have := diffPairsA_ok_4 ⟨idx.val - 48, by omega⟩
            rwa [show (⟨48 + (idx.val - 48), _⟩ : Fin 59) = idx from Fin.ext (by simp; omega)] at this
  simpa [checkDiffPairA] using h

lemma ax_oddSum_of_x_odd_z_dvd {x z : u64} (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0) :
    (x + z).getLsbD 0 = true := by
  have hz0 : z.toNat % 2 = 0 := by
    have h := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth] at h
    have h0 : z.toNat % 2 ^ 59 = 0 := by simpa using h
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self 2 (by decide)) (Nat.dvd_of_mod_eq_zero h0))
  rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq] at hx ⊢
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

public theorem decObs_affine_eq_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (S T : u64) (c : Bool)
    (h : ∀ w : u64, (gf2InnerProduct S (decorationObs x z w) ^^ c) = gf2InnerProduct T w) :
    S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4 :=
  decObs_affine_eq_generic (ax_oddSum_of_x_odd_z_dvd hx hz) eqPairsA60 invRowsA60 diffPairsA
    (fun r => decSumAx_obs_xor_eq_of_z_dvd hz (eqPairsA60_ok r))
    invRowsA60_ok
    (fun m0 => decSumAx_diff_of_z_dvd (m := m0.val + 1) (by omega) (by omega) hx hz (diffPairsA_ok m0))
    S T c h

public theorem decObs_affine_eq_oddX_zeroZ (x : u64) (hx : Odd x.toNat)
    (S T : u64) (c : Bool)
    (h : ∀ w : u64, (gf2InnerProduct S (decorationObs x 0 w) ^^ c) = gf2InnerProduct T w) :
    S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4 :=
  decObs_affine_eq_of_z_dvd x 0
    (by rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq]; exact Nat.odd_iff.mp hx)
    (by decide) S T c h

def checkEqPairB60 (p : u64 × u64) : Bool :=
  (decB p.2 - decB p.1).setWidth 60 == 0#60

lemma eqPairsB60_ok_0 : ∀ r : Fin 13, checkEqPairB60 (eqPairsB60[r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsB60_ok_1 : ∀ r : Fin 13, checkEqPairB60 (eqPairsB60[13 + r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsB60_ok_2 : ∀ r : Fin 13, checkEqPairB60 (eqPairsB60[26 + r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsB60_ok_3 : ∀ r : Fin 13, checkEqPairB60 (eqPairsB60[39 + r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsB60_ok_4 : ∀ r : Fin 12, checkEqPairB60 (eqPairsB60[52 + r.val]'(by omega)) = true := by
  decide +kernel

lemma eqPairsB60_ok (r : Fin 64) : (decB eqPairsB60[r].2 - decB eqPairsB60[r].1).setWidth 60 = 0#60 := by
  have h : checkEqPairB60 eqPairsB60[r] = true := by
    by_cases h1 : r.val < 13
    · exact eqPairsB60_ok_0 ⟨r.val, h1⟩
    · by_cases h2 : r.val < 26
      · simpa [show 13 + (r.val - 13) = r.val by omega] using eqPairsB60_ok_1 ⟨r.val - 13, by omega⟩
      · by_cases h3 : r.val < 39
        · simpa [show 26 + (r.val - 26) = r.val by omega] using eqPairsB60_ok_2 ⟨r.val - 26, by omega⟩
        · by_cases h4 : r.val < 52
          · simpa [show 39 + (r.val - 39) = r.val by omega] using eqPairsB60_ok_3 ⟨r.val - 39, by omega⟩
          · simpa [show 52 + (r.val - 52) = r.val by omega] using eqPairsB60_ok_4 ⟨r.val - 52, by omega⟩
  simpa [checkEqPairB60] using h

lemma invRowsB60_ok :
    ∀ j : Fin 64,
      xorCombAux (Vector.ofFn fun r : Fin 64 => eqPairsB60[r].2 ^^^ eqPairsB60[r].1) invRowsB60[j] 64 =
        BitVec.twoPow 64 j.val := by
  decide +kernel

def checkDiffPairB (idx : Fin 59) : Bool :=
  let m := idx.val + 1
  let p := diffPairsB[idx]
  (decB p.2 - decB p.1).setWidth (m + 1) == BitVec.twoPow (m + 1) m

lemma diffPairsB_ok_0 : ∀ r : Fin 12, checkDiffPairB ⟨r.val, by omega⟩ = true := by decide +kernel
lemma diffPairsB_ok_1 : ∀ r : Fin 12, checkDiffPairB ⟨12 + r.val, by omega⟩ = true := by decide +kernel
lemma diffPairsB_ok_2 : ∀ r : Fin 12, checkDiffPairB ⟨24 + r.val, by omega⟩ = true := by decide +kernel
lemma diffPairsB_ok_3 : ∀ r : Fin 12, checkDiffPairB ⟨36 + r.val, by omega⟩ = true := by decide +kernel
lemma diffPairsB_ok_4 : ∀ r : Fin 11, checkDiffPairB ⟨48 + r.val, by omega⟩ = true := by decide +kernel

lemma diffPairsB_ok (idx : Fin 59) :
    (decB diffPairsB[idx].2 - decB diffPairsB[idx].1).setWidth (idx.val + 2) =
      BitVec.twoPow (idx.val + 2) (idx.val + 1) := by
  have h : checkDiffPairB idx = true := by
    by_cases h1 : idx.val < 12
    · exact diffPairsB_ok_0 ⟨idx.val, h1⟩
    · by_cases h2 : idx.val < 24
      · have := diffPairsB_ok_1 ⟨idx.val - 12, by omega⟩
        rwa [show (⟨12 + (idx.val - 12), _⟩ : Fin 59) = idx from Fin.ext (by simp; omega)] at this
      · by_cases h3 : idx.val < 36
        · have := diffPairsB_ok_2 ⟨idx.val - 24, by omega⟩
          rwa [show (⟨24 + (idx.val - 24), _⟩ : Fin 59) = idx from Fin.ext (by simp; omega)] at this
        · by_cases h4 : idx.val < 48
          · have := diffPairsB_ok_3 ⟨idx.val - 36, by omega⟩
            rwa [show (⟨36 + (idx.val - 36), _⟩ : Fin 59) = idx from Fin.ext (by simp; omega)] at this
          · have := diffPairsB_ok_4 ⟨idx.val - 48, by omega⟩
            rwa [show (⟨48 + (idx.val - 48), _⟩ : Fin 59) = idx from Fin.ext (by simp; omega)] at this
  simpa [checkDiffPairB] using h

lemma ax_oddSum_of_z_odd_x_dvd {x z : u64} (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0) :
    (x + z).getLsbD 0 = true := by
  have hx0 : x.toNat % 2 = 0 := by
    have h := congrArg BitVec.toNat hx
    rw [BitVec.toNat_setWidth] at h
    have h0 : x.toNat % 2 ^ 59 = 0 := by simpa using h
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self 2 (by decide)) (Nat.dvd_of_mod_eq_zero h0))
  rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq] at hz ⊢
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

public theorem decObs_affine_eq_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (S T : u64) (c : Bool)
    (h : ∀ w : u64, (gf2InnerProduct S (decorationObs x z w) ^^ c) = gf2InnerProduct T w) :
    S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4 :=
  decObs_affine_eq_generic (ax_oddSum_of_z_odd_x_dvd hz hx) eqPairsB60 invRowsB60 diffPairsB
    (fun r => decSumAx_obs_xor_eq_of_x_dvd hx (eqPairsB60_ok r))
    invRowsB60_ok
    (fun m0 => decSumAx_diff_of_x_dvd (m := m0.val + 1) (by omega) (by omega) hz hx (diffPairsB_ok m0))
    S T c h

public theorem decObs_affine_eq_zeroX_oddZ (z : u64) (hz : Odd z.toNat)
    (S T : u64) (c : Bool)
    (h : ∀ w : u64, (gf2InnerProduct S (decorationObs 0 z w) ^^ c) = gf2InnerProduct T w) :
    S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4 :=
  decObs_affine_eq_of_x_dvd 0 z
    (by rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq]; exact Nat.odd_iff.mp hz)
    (by decide) S T c h

lemma ax_twoPow_getLsbD (a b : Fin 64) :
    (BitVec.twoPow 64 a.val).getLsbD b.val = decide (a = b) := by
  rw [BitVec.getLsbD_twoPow, decide_eq_true a.isLt, Bool.true_and]
  simp [Fin.ext_iff]

lemma obs_gf2Dot_ne_highBit_of_aff {obs : u64 → u64}
    (haff : ∀ S T : u64, ∀ c : Bool,
      (∀ w : u64, (gf2InnerProduct S (obs w) ^^ c) = gf2InnerProduct T w) →
      S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4)
    (S : u64) (k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, gf2InnerProduct S (obs w) = w.getLsbD k.val := by
  intro h
  obtain ⟨hST, hhi, hc⟩ := haff S (BitVec.twoPow 64 k.val) false fun w => by
    rw [Bool.xor_false, gf2Dot_unit, h w]
  have hSk : S.getLsbD k.val = true := by
    rw [hST, ax_twoPow_getLsbD k k, decide_eq_true rfl]
  rcases (show k.val = 4 ∨ 5 ≤ k.val by omega) with hk4 | hk5
  · rw [hk4] at hSk
    rw [hSk] at hc
    exact Bool.noConfusion hc
  · rw [hhi k hk5] at hSk
    exact Bool.noConfusion hSk

lemma obs_ne_highBit_of_aff {obs : u64 → u64}
    (haff : (∀ S T : u64, ∀ c : Bool,
      (∀ w : u64, (gf2InnerProduct S (obs w) ^^ c) = gf2InnerProduct T w) →
      S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4))
    (i k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD k.val := fun h =>
  obs_gf2Dot_ne_highBit_of_aff haff (BitVec.twoPow 64 i.val) k hk fun w => by
    rw [gf2Dot_unit, h w]

lemma obs_gf2Dot_ne_xor_seedBits_of_aff {obs : u64 → u64}
    (haff : ∀ S T : u64, ∀ c : Bool,
      (∀ w : u64, (gf2InnerProduct S (obs w) ^^ c) = gf2InnerProduct T w) →
      S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4)
    (S : u64) (a m : Fin 64) (ha : 4 ≤ a.val) (ham : a ≠ m) :
    ¬ ∀ w : u64, gf2InnerProduct S (obs w) = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  intro h
  obtain ⟨hST, hhi, hc⟩ := haff S (BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 m.val) false fun w => by
    rw [Bool.xor_false, gf2Dot_xor, gf2Dot_unit, gf2Dot_unit, h w]
  have hSa : S.getLsbD a.val = true := by
    rw [hST, BitVec.getLsbD_xor, ax_twoPow_getLsbD a a, ax_twoPow_getLsbD m a,
      decide_eq_true rfl, decide_eq_false ham.symm, Bool.xor_false]
  rcases (show a.val = 4 ∨ 5 ≤ a.val by omega) with ha4 | ha5
  · rw [ha4] at hSa
    rw [hSa] at hc
    exact Bool.noConfusion hc
  · rw [hhi a ha5] at hSa
    exact Bool.noConfusion hSa

public theorem obs_xor_obs_ne_highBit_allBits_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (i j k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val ^^ (decorationObs x z w).getLsbD j.val) =
      w.getLsbD k.val := fun h =>
  obs_gf2Dot_ne_highBit_of_aff (decObs_affine_eq_of_z_dvd x z hx hz)
    (BitVec.twoPow 64 i.val ^^^ BitVec.twoPow 64 j.val) k hk fun w => by
      rw [gf2Dot_xor, gf2Dot_unit, gf2Dot_unit]; exact h w

public theorem obs_xor_obs_ne_xor_highSeedBits_allBits_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (i₀ i₁ a b : Fin 64) (ha : 4 ≤ a.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i₀.val ^^ (decorationObs x z w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := fun h =>
  obs_gf2Dot_ne_xor_seedBits_of_aff (decObs_affine_eq_of_z_dvd x z hx hz)
    (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val) a b ha hab fun w => by
      rw [gf2Dot_xor, gf2Dot_unit, gf2Dot_unit]; exact h w

public theorem obs_tripleXor_ne_highSeedBit_allBits_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (l i j k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, w.getLsbD k.val =
      ((decorationObs x z w).getLsbD l.val ^^
        ((decorationObs x z w).getLsbD i.val ^^ (decorationObs x z w).getLsbD j.val)) := fun h =>
  obs_gf2Dot_ne_highBit_of_aff (decObs_affine_eq_of_z_dvd x z hx hz)
    (BitVec.twoPow 64 l.val ^^^ (BitVec.twoPow 64 i.val ^^^ BitVec.twoPow 64 j.val)) k hk fun w => by
      rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_unit, gf2Dot_unit, gf2Dot_unit]; exact (h w).symm

public theorem obs_xor_obs_ne_highBit_allBits_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (i j k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val ^^ (decorationObs x z w).getLsbD j.val) =
      w.getLsbD k.val := fun h =>
  obs_gf2Dot_ne_highBit_of_aff (decObs_affine_eq_of_x_dvd x z hz hx)
    (BitVec.twoPow 64 i.val ^^^ BitVec.twoPow 64 j.val) k hk fun w => by
      rw [gf2Dot_xor, gf2Dot_unit, gf2Dot_unit]; exact h w

public theorem obs_xor_obs_ne_xor_highSeedBits_allBits_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (i₀ i₁ a b : Fin 64) (ha : 4 ≤ a.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i₀.val ^^ (decorationObs x z w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := fun h =>
  obs_gf2Dot_ne_xor_seedBits_of_aff (decObs_affine_eq_of_x_dvd x z hz hx)
    (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val) a b ha hab fun w => by
      rw [gf2Dot_xor, gf2Dot_unit, gf2Dot_unit]; exact h w

public theorem obs_tripleXor_ne_highSeedBit_allBits_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (l i j k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, w.getLsbD k.val =
      ((decorationObs x z w).getLsbD l.val ^^
        ((decorationObs x z w).getLsbD i.val ^^ (decorationObs x z w).getLsbD j.val)) := fun h =>
  obs_gf2Dot_ne_highBit_of_aff (decObs_affine_eq_of_x_dvd x z hz hx)
    (BitVec.twoPow 64 l.val ^^^ (BitVec.twoPow 64 i.val ^^^ BitVec.twoPow 64 j.val)) k hk fun w => by
      rw [gf2Dot_xor, gf2Dot_xor, gf2Dot_unit, gf2Dot_unit, gf2Dot_unit]; exact (h w).symm

def axBoolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

lemma ax_highBit_ne_bit_and {b m : Fin 64} (hmb : m ≠ b) (Y : u64 → Bool) :
    ¬ ∀ x : u64, x.getLsbD b.val = (x.getLsbD m.val && Y x) := by
  intro h
  have h' := h (BitVec.twoPow 64 b.val)
  rw [ax_twoPow_getLsbD b b, ax_twoPow_getLsbD b m, decide_eq_true rfl,
    decide_eq_false hmb.symm, Bool.false_and] at h'
  exact Bool.noConfusion h'

@[ext]
structure AxWireClass where
  hasObs : Bool
  hasGuess : Bool
  deriving DecidableEq

namespace AxWireClass

abbrev const : AxWireClass := ⟨false, false⟩
abbrev obs : AxWireClass := ⟨true, false⟩
abbrev guess : AxWireClass := ⟨false, true⟩
abbrev mix : AxWireClass := ⟨true, true⟩

def join (a b : AxWireClass) : AxWireClass :=
  ⟨a.hasObs || b.hasObs, a.hasGuess || b.hasGuess⟩

def ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) : AxWireClass :=
  ⟨decide (∃ i ∈ s, i.val < 64), decide (∃ i ∈ s, 64 ≤ i.val)⟩

lemma ofSupport_union {D : ℕ} (s t : Finset (Fin (64 + D))) :
    ofSupport (s ∪ t) = (ofSupport s).join (ofSupport t) := by
  ext <;> simp [join, ofSupport, Finset.mem_union, or_and_right, exists_or]

lemma ofSupport_eq_const_iff {D : ℕ} (s : Finset (Fin (64 + D))) :
    ofSupport s = .const ↔ s = ∅ := by
  constructor
  · intro h
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    by_cases hlt : i.val < 64
    · have ho : (ofSupport s).hasObs = true := by simp [ofSupport]; exact ⟨i, hi, hlt⟩
      rw [h] at ho; exact Bool.noConfusion ho
    · have hg : (ofSupport s).hasGuess = true := by simp [ofSupport]; exact ⟨i, hi, by omega⟩
      rw [h] at hg; exact Bool.noConfusion hg
  · rintro rfl
    simp [ofSupport]

end AxWireClass

def axWireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) : AxWireClass :=
  AxWireClass.ofSupport (c.program.wireSupport v)

lemma axWireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    axWireClass c (.input (Fin.castAdd D i)) = .obs := by
  ext <;> simp [axWireClass, AxWireClass.ofSupport, Program.wireSupport, i.isLt]

lemma axWireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    axWireClass c (.input (Fin.natAdd 64 j)) = .guess := by
  ext <;> simp [axWireClass, AxWireClass.ofSupport, Program.wireSupport]

def axGatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : AxWireClass) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r => axWireClass c (.gate r) = k)

def axOutputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : AxWireClass) : Finset (Fin 64) :=
  Finset.univ.filter (fun i => axWireClass c (c.outputs i) = k)

def axGuessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k ∈ axOutputsOf c .guess, c.outputs k = .input (Fin.natAdd 64 j))

lemma ax_wire_cases {D s : ℕ} (v : Wire (64 + D) s) :
    (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨
    (∃ k : Fin s, v = .gate k) := by
  cases v with
  | input ι =>
    exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) ι
  | gate k => exact Or.inr (Or.inr ⟨k, rfl⟩)

lemma ax_card_wireClass_partition {α : Type*} [Fintype α] (f : α → AxWireClass) :
    (Finset.univ.filter (f · = .const)).card + (Finset.univ.filter (f · = .obs)).card +
      (Finset.univ.filter (f · = .guess)).card + (Finset.univ.filter (f · = .mix)).card =
      Fintype.card α := by
  have hsplit : ∀ b : Bool,
      (Finset.univ.filter (f · = ⟨b, false⟩)).card + (Finset.univ.filter (f · = ⟨b, true⟩)).card =
        (Finset.univ.filter (fun x => (f x).hasObs = b)).card := fun b => by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x => (f x).hasObs = b)) (fun x => (f x).hasGuess = true)
    simp only [Finset.filter_filter, Bool.not_eq_true] at h
    have hf : ∀ g : Bool, Finset.univ.filter (fun x => (f x).hasObs = b ∧ (f x).hasGuess = g) =
        Finset.univ.filter (f · = ⟨b, g⟩) := fun g => by ext x; simp [AxWireClass.ext_iff]
    rw [hf true, hf false] at h; omega
  have htop := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun x => (f x).hasObs = true)
  simp only [Finset.card_univ, Bool.not_eq_true] at htop
  have h0 := hsplit false; have h1 := hsplit true
  dsimp only [AxWireClass.const, AxWireClass.obs, AxWireClass.guess, AxWireClass.mix]
  omega

lemma ax_digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M := by
  induction rs generalizing M with
  | nil =>
    have h1 : (2 : ℕ) ^ M = 1 := by simpa using h.symm
    rcases Nat.pow_eq_one.mp h1 with h2 | h2
    · omega
    · simp [digitWidth, h2]
  | cons r rs ih =>
    have hmul : r * rs.prod = 2 ^ M := by simpa [List.prod_cons] using h
    obtain ⟨a, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
    obtain ⟨b, -, hP⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hmul)
    have hab : a + b = M :=
      Nat.pow_right_injective (le_refl 2) (by simp only [pow_add, ← hr, ← hP, hmul])
    subst hr
    show Nat.clog 2 (2 ^ a) + digitWidth rs = M
    rw [Nat.clog_pow 2 a Nat.one_lt_two, ih b hP, hab]

lemma ax_program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g) (h : (p.lines r).wires a = Wire.gate j) : j < r := by
  suffices ∀ {g : ℕ} (p : Program gf2Sig n g)
      (r : Fin g) a (j : Fin g), (p.lines r).wires a = Wire.gate j → j < r from
    this p r a j h
  intro g p
  induction p with
  | empty => intro r; exact r.elim0
  | @gate g q line ih =>
    intro r
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = line.mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < Fin.last g := by
        rintro _ rfl a j h
        change Wire.Renaming.castSucc.apply (line.wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : line.wires a with
        | input _ => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h; simp [Wire.castSucc] at h; subst h
          exact Fin.castSucc_lt_last j'
      exact key _ (Program.lines_gate_last q line)
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = (q.lines r').mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < r'.castSucc := by
        rintro _ rfl a j h
        change Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : (q.lines r').wires a with
        | input _ => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h; simp [Wire.castSucc] at h; subst h
          exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
      exact key _ (Program.lines_gate_castSucc q line r')

structure AxInvCircuit where
  obs : u64 → u64
  rs : List ℕ
  c : Gf2Circuit (64 + digitWidth rs) 64
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

namespace AxInvCircuit

abbrev env (I : AxInvCircuit) (w : u64) : Fin (64 + digitWidth I.rs) → Bool :=
  inputWires I.rs (I.obs w) (I.guess w)

abbrev tr (I : AxInvCircuit) (w : u64) (v : Wire (64 + digitWidth I.rs) I.c.size) : Bool :=
  I.c.program.trace gf2Interp (I.env w) v

lemma tr_output (I : AxInvCircuit) (w : u64) (k : Fin 64) :
    I.tr w (I.c.outputs k) = w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (I.eval_eq w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

lemma outputs_injective (I : AxInvCircuit) : Function.Injective I.c.outputs := by
  intro k₁ k₂ heq
  have h1 := I.tr_output (BitVec.twoPow 64 k₁.val) k₁
  have h2 := I.tr_output (BitVec.twoPow 64 k₁.val) k₂
  rw [heq, h2] at h1
  by_cases hk : k₂ = k₁
  · exact hk.symm
  · rw [ax_twoPow_getLsbD k₁ k₂, ax_twoPow_getLsbD k₁ k₁, decide_eq_true rfl,
      decide_eq_false (Ne.symm hk)] at h1
    exact Bool.noConfusion h1

lemma outputsOf_const_empty (I : AxInvCircuit) : axOutputsOf I.c .const = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun k _ hconst => ?_
  have hemp : I.c.program.wireSupport (I.c.outputs k) = ∅ :=
    (AxWireClass.ofSupport_eq_const_iff _).mp hconst
  have htr : I.tr 0#64 (I.c.outputs k) = I.tr (BitVec.allOnes 64) (I.c.outputs k) := by
    apply Program.trace_congr
    intro i hi
    exact absurd (hemp ▸ hi) (Finset.notMem_empty i)
  rw [I.tr_output, I.tr_output, BitVec.getLsbD_zero, BitVec.getLsbD_allOnes,
    decide_eq_true k.isLt] at htr
  exact Bool.noConfusion htr

lemma two_pow_outputsOf_guess_le (I : AxInvCircuit) :
    2 ^ (axOutputsOf I.c .guess).card ≤ I.rs.prod := by
  have hsurj : Function.Surjective fun (g : Fin I.rs.prod) (k : axOutputsOf I.c .guess) =>
      I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val) := by
    intro f
    let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
      if h : k ∈ axOutputsOf I.c .guess then f ⟨k, h⟩ else false
    refine ⟨I.guess w, funext fun ⟨k, hk⟩ => ?_⟩
    have hnobs : (axWireClass I.c (I.c.outputs k)).hasObs = false := by
      rw [(Finset.mem_filter.mp hk).2]
    have htr : I.c.program.trace gf2Interp (inputWires I.rs (I.obs w) (I.guess w)) (I.c.outputs k) =
        I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k) := by
      apply Program.trace_congr
      intro i hi
      have hge : 64 ≤ i.val := by
        by_contra hlt
        have ho : (axWireClass I.c (I.c.outputs k)).hasObs = true := by
          simp [axWireClass, AxWireClass.ofSupport]; exact ⟨i, hi, by omega⟩
        rw [hnobs] at ho; exact Bool.noConfusion ho
      have hi' : i = Fin.natAdd 64 (⟨i.val - 64, by omega⟩ : Fin (digitWidth I.rs)) :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      rw [hi', inputWires_natAdd, inputWires_natAdd]
    dsimp only
    rw [← htr]
    have hout := I.tr_output w k
    dsimp only [AxInvCircuit.tr, AxInvCircuit.env] at hout
    rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]
  have hcard := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard
  exact hcard

end AxInvCircuit

lemma ax_card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (S : Finset (Fin 64)) (G : Finset (Fin c.size))
    (hSG : ∀ k ∈ S, ∃ r ∈ G, c.outputs k = Wire.gate r) : S.card ≤ G.card := by
  have hsub : S.image c.outputs ⊆ G.image Wire.gate := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, hout⟩ := hSG k hk
    exact Finset.mem_image.mpr ⟨r, hr, hout.symm⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (fun a b h => Wire.gate.inj h)] at hcard

lemma ax_high_obs_output_is_gate (I : AxInvCircuit)
    (h_ne : ∀ i k : Fin 64, 4 ≤ k.val → ¬ ∀ w : u64, (I.obs w).getLsbD i.val = w.getLsbD k.val) :
    ∀ k ∈ (axOutputsOf I.c .obs).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ axGatesOf I.c .obs, I.c.outputs k = Wire.gate r := by
  intro k hk
  obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
  have hmem : axWireClass I.c (I.c.outputs k) = .obs := (Finset.mem_filter.mp hkS).2
  rcases ax_wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · exfalso
    exact h_ne i k hk4 fun w => by
      have hbit := I.tr_output w k
      rw [hi] at hbit
      dsimp only [AxInvCircuit.tr, AxInvCircuit.env] at hbit
      rw [Program.trace_input, inputWires_castAdd] at hbit
      exact hbit
  · rw [hj, axWireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hmem⟩, hr⟩

lemma ax_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ axOutputsOf c .mix, ∃ r ∈ axGatesOf c .mix, c.outputs k = .gate r := by
  intro k hk
  have hmem : axWireClass c (c.outputs k) = .mix := (Finset.mem_filter.mp hk).2
  rcases ax_wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · rw [hi, axWireClass_castAdd] at hmem; simp at hmem
  · rw [hj, axWireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ▸ hmem⟩, hr⟩

lemma ax_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (axOutputsOf c .obs).card ≤ 4 + ((axOutputsOf c .obs).filter (fun k => 4 ≤ k.val)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := axOutputsOf c .obs)
    (fun k : Fin 64 => 4 ≤ k.val)
  have hsub : (axOutputsOf c .obs).filter (fun k : Fin 64 => ¬ 4 ≤ k.val) ⊆
      Finset.univ.filter (fun k : Fin 64 => k.val < 4) := fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hk).2; omega⟩
  have hcard4 : (Finset.univ.filter (fun k : Fin 64 => k.val < 4)).card = 4 :=
    Fin.card_filter_val_lt.trans (by decide)
  have hle := (Finset.card_le_card hsub).trans_eq hcard4
  omega

lemma ax_card_guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hG : (axGatesOf c .guess).card = 0) :
    (axGuessInIndices c).card = (axOutputsOf c .guess).card := by
  let φ : Fin D → Wire (64 + D) c.size := fun j => .input (Fin.natAdd 64 j)
  have hφ : Function.Injective φ := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
  have hG0 : axGatesOf c .guess = ∅ := Finset.card_eq_zero.mp hG
  have himg : (axGuessInIndices c).image φ = (axOutputsOf c .guess).image c.outputs := by
    ext x
    simp only [axGuessInIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
      exact ⟨k, hk, hkj⟩
    · rintro ⟨k, hk, rfl⟩
      have hmem : axWireClass c (c.outputs k) = .guess := (Finset.mem_filter.mp hk).2
      rcases ax_wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
      · rw [hi, axWireClass_castAdd] at hmem; simp at hmem
      · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
      · exact absurd (hG0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr ▸ hmem⟩) (Finset.notMem_empty r)
  calc (axGuessInIndices c).card
      = ((axGuessInIndices c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
    _ = ((axOutputsOf c .guess).image c.outputs).card := congrArg Finset.card himg
    _ = (axOutputsOf c .guess).card := Finset.card_image_of_injective _ hinj

lemma ax_gate0_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hr₀ : r₀.val = 0) (hne : axWireClass c (.gate r₀) ≠ .const) :
    ∃ (isXor : Bool) (u v : Fin (64 + D)),
      axWireClass c (.gate r₀) = (axWireClass c (.input u)).join (axWireClass c (.input v)) ∧
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (.gate r₀) = axBoolBin isXor (x u) (x v) := by
  have htrace : ∀ {U : Type} (I : Interpretation gf2Sig U) (x : Fin (64 + D) → U),
      c.program.trace I x (.gate r₀) =
        I (c.program.lines r₀).op (fun a => c.program.trace I x ((c.program.lines r₀).wires a)) :=
    fun I x => by show c.program.eval I x r₀ = _; rw [← Program.lines_eval]; rfl
  have hs : c.program.wireSupport (.gate r₀) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r₀).wires a)) :=
    htrace (supportInterpretation gf2Sig (64 + D)) (fun i => {i})
  have hv := fun x => htrace gf2Interp x
  have ho : ∀ a (k : Fin c.size), (c.program.lines r₀).wires a ≠ Wire.gate k := fun a k h => by
    have hlt : k.val < r₀.val := ax_program_wire_gate_lt c.program r₀ a k h
    omega
  generalize c.program.lines r₀ = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  cases op with
  | const b =>
    have hemp : c.program.wireSupport (.gate r₀) = ∅ := by
      rw [hs]; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; rintro ⟨a, _⟩; exact Fin.elim0 a
    exact absurd ((AxWireClass.ofSupport_eq_const_iff _).mpr hemp) hne
  | xor =>
    have hw0 : ∃ u, ws 0 = .input u := by
      cases h0 : ws 0 with
      | input u => exact ⟨u, rfl⟩
      | gate k => exact absurd h0 (ho 0 k)
    have hw1 : ∃ v, ws 1 = .input v := by
      cases h1 : ws 1 with
      | input v => exact ⟨v, rfl⟩
      | gate k => exact absurd h1 (ho 1 k)
    obtain ⟨u, hu⟩ := hw0
    obtain ⟨v, hv'⟩ := hw1
    refine ⟨true, u, v, ?_, fun x => ?_⟩
    · rw [axWireClass, axWireClass, axWireClass, hs, Finset.univ_fin2,
        Finset.biUnion_insert, Finset.singleton_biUnion]
      dsimp only
      rw [hu, hv', AxWireClass.ofSupport_union]
    · exact (hv x).trans (by simp [hu, hv', Program.trace_input, axBoolBin, gf2Interp])
  | and =>
    have hw0 : ∃ u, ws 0 = .input u := by
      cases h0 : ws 0 with
      | input u => exact ⟨u, rfl⟩
      | gate k => exact absurd h0 (ho 0 k)
    have hw1 : ∃ v, ws 1 = .input v := by
      cases h1 : ws 1 with
      | input v => exact ⟨v, rfl⟩
      | gate k => exact absurd h1 (ho 1 k)
    obtain ⟨u, hu⟩ := hw0
    obtain ⟨v, hv'⟩ := hw1
    refine ⟨false, u, v, ?_, fun x => ?_⟩
    · rw [axWireClass, axWireClass, axWireClass, hs, Finset.univ_fin2,
        Finset.biUnion_insert, Finset.singleton_biUnion]
      dsimp only
      rw [hu, hv', AxWireClass.ofSupport_union]
    · exact (hv x).trans (by simp [hu, hv', Program.trace_input, axBoolBin, gf2Interp])

lemma ax_group1_const_le_one (I : AxInvCircuit) (hsize : I.c.size ≤ 3) (hle : I.rs.prod ≤ 2 ^ 58)
    (h_aff : ∀ S T : u64, ∀ c : Bool,
      (∀ w : u64, (gf2InnerProduct S (I.obs w) ^^ c) = gf2InnerProduct T w) →
      S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4) :
    (Finset.univ.filter (fun r : Fin I.c.size => I.c.program.wireSupport (.gate r) = ∅)).card ≤ 1 := by
  have h_ne := obs_ne_highBit_of_aff h_aff
  have hsum : (axOutputsOf I.c .obs).card + (axOutputsOf I.c .guess).card +
      (axOutputsOf I.c .mix).card = 64 := by
    have hpart := ax_card_wireClass_partition (fun k => axWireClass I.c (I.c.outputs k))
    have h0 : (axOutputsOf I.c .const).card = 0 := by rw [I.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hpart
    unfold axOutputsOf at h0 ⊢; omega
  have hS58 : (axOutputsOf I.c .guess).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (I.two_pow_outputsOf_guess_le.trans hle)
  have hmix := ax_card_le_of_outputs_are_gates I.c I.outputs_injective _ _ (ax_mix_output_is_gate I.c)
  have hT := ax_card_le_of_outputs_are_gates I.c I.outputs_injective _ _
    (ax_high_obs_output_is_gate I h_ne)
  have hobsT := ax_obs_card_le_four_add_high I.c
  have hG : (axGatesOf I.c .const).card + (axGatesOf I.c .obs).card +
      (axGatesOf I.c .guess).card + (axGatesOf I.c .mix).card = I.c.size := by
    simpa [axGatesOf, Fintype.card_fin] using
      ax_card_wireClass_partition (fun r => axWireClass I.c (.gate r))
  have heq : Finset.univ.filter (fun r : Fin I.c.size => I.c.program.wireSupport (.gate r) = ∅) =
      axGatesOf I.c .const := by
    ext r
    simp only [axGatesOf, Finset.mem_filter, Finset.mem_univ, true_and, axWireClass,
      AxWireClass.ofSupport_eq_const_iff]
  rw [heq]
  omega

lemma not_decoder_of_semantic_props {obs : u64 → u64}
    (h_and : ∀ i k : Fin 64, 4 ≤ k.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD k.val)
    (h_aff : ∀ S T : u64, ∀ c : Bool,
      (∀ w : u64, (gf2InnerProduct S (obs w) ^^ c) = gf2InnerProduct T w) →
      S = T ∧ (∀ j : Fin 64, 5 ≤ j.val → S.getLsbD j.val = false) ∧ c = S.getLsbD 4)
    (g M : ℕ) (hM : M ≤ 59) (hsum : g + M ≤ 60) :
    ¬ ∃ N ≤ 2 ^ M, HaveToGuessXTimes obs (CircuitDecoder u64 u64 g) N := by
  have h_ne := obs_ne_highBit_of_aff h_aff
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  let I : AxInvCircuit := {
    obs := obs
    rs := rs
    c := c
    guess := fun w => (R.witness w).cast hrs.symm
    eval_eq := fun w => by
      rw [heval]
      have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [hcast]
      exact R.complete w
  }
  have hle : I.rs.prod ≤ 2 ^ M := hrs ▸ hNle
  have hcap : 2 ^ (axOutputsOf I.c .guess).card ≤ I.rs.prod := I.two_pow_outputsOf_guess_le
  have hSG_le : (axOutputsOf I.c .guess).card ≤ M :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (hcap.trans hle)
  have hpart : (axOutputsOf I.c .obs).card + (axOutputsOf I.c .guess).card +
      (axOutputsOf I.c .mix).card = 64 := by
    have hp := ax_card_wireClass_partition (fun k => axWireClass I.c (I.c.outputs k))
    have h0 : (axOutputsOf I.c .const).card = 0 := by rw [I.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hp
    unfold axOutputsOf at h0 ⊢; omega
  have hmix := ax_card_le_of_outputs_are_gates I.c I.outputs_injective _ _ (ax_mix_output_is_gate I.c)
  let Tset : Finset (Fin 64) := (axOutputsOf I.c .obs).filter (fun k => 4 ≤ k.val)
  have hT : Tset.card ≤ (axGatesOf I.c .obs).card :=
    ax_card_le_of_outputs_are_gates I.c I.outputs_injective _ _
      (ax_high_obs_output_is_gate I h_ne)
  have hobsT : (axOutputsOf I.c .obs).card ≤ 4 + Tset.card := ax_obs_card_le_four_add_high I.c
  have hG : (axGatesOf I.c .const).card + (axGatesOf I.c .obs).card +
      (axGatesOf I.c .guess).card + (axGatesOf I.c .mix).card = I.c.size := by
    simpa [axGatesOf, Fintype.card_fin] using
      ax_card_wireClass_partition (fun r => axWireClass I.c (.gate r))
  have hsize' : I.c.size ≤ g := hsize
  have hsize_eq : I.c.size = g := by omega
  have hGc0 : (axGatesOf I.c .const).card = 0 := by omega
  have hGg0 : (axGatesOf I.c .guess).card = 0 := by omega
  have hSG_eq : (axOutputsOf I.c .guess).card = M := by omega
  have hprod_eq : I.rs.prod = 2 ^ (axOutputsOf I.c .guess).card := by
    rw [hSG_eq] at hcap ⊢; omega
  have hT_eq : Tset.card = (axGatesOf I.c .obs).card := by omega
  have hM_eq : (axOutputsOf I.c .mix).card = (axGatesOf I.c .mix).card := by omega
  have hdisj : Disjoint Tset (axOutputsOf I.c .mix) := by
    rw [Finset.disjoint_left]
    intro k hkT hkM
    have h1 : axWireClass I.c (I.c.outputs k) = .obs :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hkT).1).2
    have h2 : axWireClass I.c (I.c.outputs k) = .mix := (Finset.mem_filter.mp hkM).2
    rw [h1] at h2; simp at h2
  have hall_img : (Tset ∪ axOutputsOf I.c .mix).image I.c.outputs = Finset.univ.image Wire.gate := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp hk with hkT | hkM
      · obtain ⟨r, -, hr⟩ := ax_high_obs_output_is_gate I h_ne k hkT
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr.symm⟩
      · obtain ⟨r, -, hr⟩ := ax_mix_output_is_gate I.c k hkM
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr.symm⟩
    · rw [Finset.card_image_of_injective _ I.outputs_injective,
        Finset.card_image_of_injective _ (fun a b h => Wire.gate.inj h),
        Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin]
      omega
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  have hr₀_mem : Wire.gate r₀ ∈ (Tset ∪ axOutputsOf I.c .mix).image I.c.outputs := by
    rw [hall_img]
    exact Finset.mem_image.mpr ⟨r₀, Finset.mem_univ _, rfl⟩
  obtain ⟨k, hkU, hkout⟩ := Finset.mem_image.mp hr₀_mem
  have hobs_low4 : (axOutputsOf I.c .obs).filter (fun x : Fin 64 => ¬ 4 ≤ x.val) =
      Finset.univ.filter (fun x : Fin 64 => x.val < 4) := by
    have hsub : (axOutputsOf I.c .obs).filter (fun x : Fin 64 => ¬ 4 ≤ x.val) ⊆
        Finset.univ.filter (fun x : Fin 64 => x.val < 4) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hx).2; omega⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := axOutputsOf I.c .obs)
      (fun x : Fin 64 => 4 ≤ x.val)
    have hcard4 : (Finset.univ.filter (fun x : Fin 64 => x.val < 4)).card = 4 :=
      Fin.card_filter_val_lt.trans (by decide)
    exact Finset.eq_of_subset_of_card_le hsub (by change Tset.card + _ = _ at hsplit; omega)
  have hk4 : 4 ≤ k.val := by
    rcases Finset.mem_union.mp hkU with hkT | hkM
    · exact (Finset.mem_filter.mp hkT).2
    · by_contra hlt4
      have hmem : k ∈ (axOutputsOf I.c .obs).filter (fun x : Fin 64 => ¬ 4 ≤ x.val) := by
        rw [hobs_low4]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have h1 : axWireClass I.c (I.c.outputs k) = .obs :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
      have h2 : axWireClass I.c (I.c.outputs k) = .mix := (Finset.mem_filter.mp hkM).2
      rw [h1] at h2; simp at h2
  have hr₀_ne_const : axWireClass I.c (.gate r₀) ≠ .const := fun h =>
    Finset.notMem_empty r₀ ((Finset.card_eq_zero.mp hGc0) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hr₀_ne_guess : axWireClass I.c (.gate r₀) ≠ .guess := fun h =>
    Finset.notMem_empty r₀ ((Finset.card_eq_zero.mp hGg0) ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨isXor, u, v, hjoin, htr0⟩ := ax_gate0_shape I.c (r₀ := r₀) rfl hr₀_ne_const
  have hval : ∀ w : u64, w.getLsbD k.val = axBoolBin isXor (I.env w u) (I.env w v) := fun w => by
    have h1 := I.tr_output w k
    rw [hkout, AxInvCircuit.tr, htr0] at h1
    exact h1.symm
  have hguess_seed : ∀ j : Fin (digitWidth I.rs),
      ∃ m : Fin 64, m ≠ k ∧ ∀ w : u64, I.env w (Fin.natAdd 64 j) = w.getLsbD m.val := by
    intro j
    have hD : (axOutputsOf I.c .guess).card = digitWidth I.rs :=
      (ax_digitWidth_of_prod_eq_two_pow I.rs _ hprod_eq).symm
    have huniv : axGuessInIndices I.c = Finset.univ :=
      Finset.eq_univ_of_card _
        (by rw [ax_card_guessInIndices I.c I.outputs_injective hGg0, hD, Fintype.card_fin])
    obtain ⟨m, -, hm⟩ := (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ j)).2
    have hmk : m ≠ k := fun heq => by subst heq; rw [hkout] at hm; cases hm
    refine ⟨m, hmk, fun w => ?_⟩
    have h1 := I.tr_output w m
    rw [hm, AxInvCircuit.tr, Program.trace_input] at h1
    exact h1
  have henv_obs : ∀ (w : u64) (i : Fin 64),
      I.env w (Fin.castAdd (digitWidth I.rs) i) = (obs w).getLsbD i.val := fun w i => by
    rw [AxInvCircuit.env, inputWires_castAdd]; rfl
  have hobs_mix : ∀ (i : Fin 64) (j : Fin (digitWidth I.rs)),
      (∀ w : u64, w.getLsbD k.val = axBoolBin isXor ((obs w).getLsbD i.val) (I.env w (Fin.natAdd 64 j))) →
      False := by
    intro i j hfun
    obtain ⟨m, hmk, hmw⟩ := hguess_seed j
    cases isXor
    · exact ax_highBit_ne_bit_and hmk (fun w => (obs w).getLsbD i.val) fun w => by
        have hw := hfun w
        rw [hmw w] at hw
        simpa [axBoolBin, Bool.and_comm] using hw
    · exact obs_gf2Dot_ne_xor_seedBits_of_aff h_aff (BitVec.twoPow 64 i.val) k m hk4 hmk.symm fun w => by
        have hw := hfun w
        rw [hmw w] at hw
        simp only [axBoolBin, ↓reduceIte] at hw
        rw [gf2Dot_unit, hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hfin_split : ∀ x : Fin (64 + digitWidth I.rs),
      (∃ i : Fin 64, x = Fin.castAdd (digitWidth I.rs) i) ∨
      (∃ j : Fin (digitWidth I.rs), x = Fin.natAdd 64 j) := fun x =>
    Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) x
  rcases hfin_split u with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases hfin_split v with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · cases isXor
    · exact h_and i k hk4 (fun w => (obs w).getLsbD i'.val) fun w => by
        have hw := hval w
        rw [henv_obs w i, henv_obs w i'] at hw
        exact hw.symm
    · exact obs_gf2Dot_ne_highBit_of_aff h_aff
        (BitVec.twoPow 64 i.val ^^^ BitVec.twoPow 64 i'.val) k hk4 fun w => by
        have hw := hval w
        rw [henv_obs w i, henv_obs w i'] at hw
        simp only [axBoolBin, ↓reduceIte] at hw
        rw [gf2Dot_xor, gf2Dot_unit, gf2Dot_unit]
        exact hw.symm
  · exact hobs_mix i j' fun w => by
      have hw := hval w
      rw [henv_obs w i] at hw
      exact hw
  · exact hobs_mix i' j fun w => by
      have hw := hval w
      rw [henv_obs w i'] at hw
      cases isXor
      · rw [axBoolBin] at hw ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        rw [Bool.and_comm] at hw
        exact hw
      · rw [axBoolBin] at hw ⊢
        simp only [↓reduceIte] at hw ⊢
        rw [Bool.xor_comm] at hw
        exact hw
  · rw [axWireClass_natAdd, axWireClass_natAdd] at hjoin
    exact hr₀_ne_guess hjoin

public theorem group1_const_le_one_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (guess : u64 → Fin rs.prod)
    (heval : ∀ w : u64,
      BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (decorationObs x z w) (guess w))) = w)
    (hsize : c.size ≤ 3) (hle : rs.prod ≤ 2 ^ 58) :
    (Finset.univ.filter (fun r : Fin c.size => c.program.wireSupport (.gate r) = ∅)).card ≤ 1 :=
  ax_group1_const_le_one ⟨decorationObs x z, rs, c, guess, heval⟩ hsize hle
    (decObs_affine_eq_of_z_dvd x z hx hz)

public theorem group1_const_le_one_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (guess : u64 → Fin rs.prod)
    (heval : ∀ w : u64,
      BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (decorationObs x z w) (guess w))) = w)
    (hsize : c.size ≤ 3) (hle : rs.prod ≤ 2 ^ 58) :
    (Finset.univ.filter (fun r : Fin c.size => c.program.wireSupport (.gate r) = ∅)).card ≤ 1 :=
  ax_group1_const_le_one ⟨decorationObs x z, rs, c, guess, heval⟩ hsize hle
    (decObs_affine_eq_of_x_dvd x z hz hx)

public theorem not_decorationSeedTheorem_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (g M : ℕ) (hM : M ≤ 59) (hsum : g + M ≤ 60) :
    ¬ DecorationSeedTheorem x z g (2 ^ M) :=
  not_decoder_of_semantic_props
    (obs_and_ne_highBit_allBits_of_z_dvd x z hx hz)
    (decObs_affine_eq_of_z_dvd x z hx hz)
    g M hM hsum

public theorem not_decorationSeedTheorem_oddX_zeroZ (x : u64) (hx : Odd x.toNat)
    (g M : ℕ) (hM : M ≤ 59) (hsum : g + M ≤ 60) :
    ¬ DecorationSeedTheorem x 0 g (2 ^ M) :=
  not_decorationSeedTheorem_of_z_dvd x 0
    (by rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq]; exact Nat.odd_iff.mp hx)
    (by decide) g M hM hsum

public theorem not_decorationSeedTheorem_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (g M : ℕ) (hM : M ≤ 59) (hsum : g + M ≤ 60) :
    ¬ DecorationSeedTheorem x z g (2 ^ M) :=
  not_decoder_of_semantic_props
    (obs_and_ne_highBit_allBits_of_x_dvd x z hz hx)
    (decObs_affine_eq_of_x_dvd x z hz hx)
    g M hM hsum

public theorem not_decorationSeedTheorem_zeroX_oddZ (z : u64) (hz : Odd z.toNat)
    (g M : ℕ) (hM : M ≤ 59) (hsum : g + M ≤ 60) :
    ¬ DecorationSeedTheorem 0 z g (2 ^ M) :=
  not_decorationSeedTheorem_of_x_dvd 0 z
    (by rw [ax_getLsbD_zero_eq_mod2, decide_eq_true_eq]; exact Nat.odd_iff.mp hz)
    (by decide) g M hM hsum

public theorem not_decorationSeedTheorem_oddX_zeroZ_g1_2pow59 (x : u64) (hx : Odd x.toNat) :
    ¬ DecorationSeedTheorem x 0 1 (2 ^ 59) :=
  not_decorationSeedTheorem_oddX_zeroZ x hx 1 59 (by decide) (by decide)

public theorem not_decorationSeedTheorem_oddX_zeroZ_g2_2pow58 (x : u64) (hx : Odd x.toNat) :
    ¬ DecorationSeedTheorem x 0 2 (2 ^ 58) :=
  not_decorationSeedTheorem_oddX_zeroZ x hx 2 58 (by decide) (by decide)

public theorem not_decorationSeedTheorem_zeroX_oddZ_g1_2pow59 (z : u64) (hz : Odd z.toNat) :
    ¬ DecorationSeedTheorem 0 z 1 (2 ^ 59) :=
  not_decorationSeedTheorem_zeroX_oddZ z hz 1 59 (by decide) (by decide)

public theorem not_decorationSeedTheorem_zeroX_oddZ_g2_2pow58 (z : u64) (hz : Odd z.toNat) :
    ¬ DecorationSeedTheorem 0 z 2 (2 ^ 58) :=
  not_decorationSeedTheorem_zeroX_oddZ z hz 2 58 (by decide) (by decide)
