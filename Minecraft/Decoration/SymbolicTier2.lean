module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.Example_1_0
import Minecraft.Decoration.SeedSpace
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma

def decAB (w : u64) : u64 × u64 :=
  (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)).run' (xSetSeed w)

def decSum (x z w : u64) : u64 :=
  x * (decAB w).1 + z * (decAB w).2

lemma decorationObs_eq_decAB (x z w : u64) :
    decorationObs x z w = (16 * x * (decAB w).1 + 16 * z * (decAB w).2) ^^^ w := rfl

lemma decAB_fst_getLsbD_zero (w : u64) : (decAB w).1.getLsbD 0 = true := by
  change ((nextLongJ.run (xSetSeed w)).1 ||| 1#64).getLsbD 0 = true
  simp

lemma decAB_snd_getLsbD_zero (w : u64) : (decAB w).2.getLsbD 0 = true := by
  change ((nextLongJ.run (nextLongJ.run (xSetSeed w)).2).1 ||| 1#64).getLsbD 0 = true
  simp

lemma twoPow_getLsbD_fin (a b : Fin 64) :
    (BitVec.twoPow 64 a.val).getLsbD b.val = decide (a = b) := by
  rw [BitVec.getLsbD_twoPow, decide_eq_true a.isLt, Bool.true_and]
  simp [Fin.ext_iff]

lemma setWidth_sub {w : ℕ} (a b : BitVec w) {n : ℕ} (hn : n ≤ w) :
    (a - b).setWidth n = a.setWidth n - b.setWidth n := by
  have h : (a - b).setWidth n + b.setWidth n = a.setWidth n := by
    rw [← BitVec.setWidth_add _ _ hn, BitVec.sub_add_cancel]
  have h2 := congrArg (· + -(b.setWidth n)) h
  rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero] at h2
  rw [h2, ← BitVec.sub_eq_add_neg]

lemma sixteen_mul_add_eq_shiftLeft (x z a b : u64) :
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

lemma decorationObs_eq_decSum (x z w : u64) :
    decorationObs x z w = (decSum x z w <<< 4) ^^^ w := by
  rw [decorationObs_eq_decAB, decSum]
  congr 1
  exact sixteen_mul_add_eq_shiftLeft x z (decAB w).1 (decAB w).2

lemma decorationObs_getLsbD_lt4 (x z w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs x z w).getLsbD j = w.getLsbD j := by
  rw [decorationObs_eq_decSum, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  simp [hj]

lemma decorationObs_getLsbD_ge4 (x z w : u64) (j : ℕ) (hj4 : 4 ≤ j) (hj : j < 64) :
    (decorationObs x z w).getLsbD j = ((decSum x z w).getLsbD (j - 4) ^^ w.getLsbD j) := by
  rw [decorationObs_eq_decSum, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  have hnot : ¬ (j < 4) := by omega
  simp only [hj, hnot, decide_true, decide_false, Bool.not_false, Bool.true_and]

lemma getLsbD_zero_eq_mod2 (u : u64) : u.getLsbD 0 = decide (u.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

lemma decSum_getLsbD_zero (x z w : u64) :
    (decSum x z w).getLsbD 0 = (x + z).getLsbD 0 := by
  have ha : (decAB w).1.toNat % 2 = 1 := by
    have h := decAB_fst_getLsbD_zero w
    rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at h
    exact h
  have hb : (decAB w).2.toNat % 2 = 1 := by
    have h := decAB_snd_getLsbD_zero w
    rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at h
    exact h
  rw [getLsbD_zero_eq_mod2, getLsbD_zero_eq_mod2, decSum, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_mul, BitVec.toNat_add]
  have hmod2 : ∀ n : ℕ, (n % 2 ^ 64) % 2 = n % 2 := fun n =>
    Nat.mod_mod_of_dvd n (by decide : 2 ∣ 2 ^ 64)
  rw [hmod2, hmod2, Nat.add_mod, hmod2, hmod2,
    Nat.mul_mod x.toNat, ha, Nat.mul_mod z.toNat, hb]
  simp [Nat.add_mod]

public theorem oddSum_iff (x z : u64) :
    (x + z).getLsbD 0 = true ↔ Odd (x.toNat + z.toNat) := by
  rw [getLsbD_zero_eq_mod2, decide_eq_true_eq, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.odd_iff]

public theorem decorationObs_tier1_oddSum (x z : u64) (hodd : (x + z).getLsbD 0 = true) :
    Tier1LowBitsProps (decorationObs x z) where
  low_lt4 := fun w j hj => decorationObs_getLsbD_lt4 x z w j hj
  low_eq4 := fun w => by
    rw [decorationObs_getLsbD_ge4 x z w 4 le_rfl (by decide), Nat.sub_self,
      decSum_getLsbD_zero, hodd, Bool.true_xor]

lemma getLsbD_flip_of_add_setWidth_zero {u v : u64} {m : ℕ} (hm : m < 64)
    (hu : u.getLsbD 0 = true) (hsum : (u + v).setWidth (m + 1) = 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    v.getLsbD j = !(u.getLsbD j) := by
  have hm1 : m + 1 ≤ 64 := by omega
  let u' : BitVec (m + 1) := u.setWidth (m + 1)
  let v' : BitVec (m + 1) := v.setWidth (m + 1)
  have hadd : u' + v' = 0 := by
    dsimp only [u', v']
    rw [← BitVec.setWidth_add u v hm1]
    exact hsum
  have hu0 : u'.toNat % 2 = 1 := by
    have h0 := hu
    rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at h0
    dsimp only [u']
    rw [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
    exact h0
  have hu_pos : 0 < u'.toNat := by omega
  have hu_lt : u'.toNat < 2 ^ (m + 1) := u'.isLt
  have hv_lt : v'.toNat < 2 ^ (m + 1) := v'.isLt
  have hadd_nat : (u'.toNat + v'.toNat) % 2 ^ (m + 1) = 0 := by
    have h := congrArg BitVec.toNat hadd
    simpa [BitVec.toNat_add] using h
  have hsum_eq : u'.toNat + v'.toNat = 2 ^ (m + 1) := by
    have hpos : 0 < u'.toNat + v'.toNat := by omega
    have hlt2 : u'.toNat + v'.toNat < 2 * 2 ^ (m + 1) := by omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd_nat
    have hq1 : q = 1 := by
      rcases q with _ | _ | q
      · simp at hq; omega
      · rfl
      · exfalso
        have hge : 2 * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (q + 1 + 1) := by
          have := Nat.two_pow_pos (m + 1); nlinarith
        omega
    rw [hq1, Nat.mul_one] at hq
    exact hq
  have hnot_nat : (~~~u').toNat = 2 ^ (m + 1) - 1 - u'.toNat := by
    rw [BitVec.toNat_not]
  have hv_eq : v'.toNat = (~~~u').toNat + 1 := by omega
  have he_even : (~~~u').toNat % 2 = 0 := by
    obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
    omega
  have hdiv : ((~~~u').toNat + 1) / 2 ^ j = (~~~u').toNat / 2 ^ j := by
    have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    rcases h2j with ⟨k, hk⟩
    rcases Nat.dvd_of_mod_eq_zero he_even with ⟨t, ht⟩
    have hkpos : 0 < k := by
      have := Nat.two_pow_pos j
      omega
    have hrem : (2 * t) % (2 * k) + 1 < 2 * k := by
      have h1 : (2 * t) % (2 * k) = 2 * (t % k) := by rw [Nat.mul_mod_mul_left]
      have h2 : t % k < k := Nat.mod_lt t hkpos
      omega
    have hstep : (2 * t + 1) / (2 * k) = (2 * t) / (2 * k) := by
      have hq := Nat.div_add_mod (2 * t) (2 * k)
      have h1 : 2 * t + 1 = (2 * k) * ((2 * t) / (2 * k)) + ((2 * t) % (2 * k) + 1) := by omega
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * k), Nat.div_eq_of_lt hrem, Nat.add_zero]
    rw [hk, ht]
    exact hstep
  have hbit : v'.getLsbD j = (~~~u').getLsbD j := by
    rw [BitVec.getLsbD, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, hv_eq, hdiv]
  have hjlt : j < m + 1 := by omega
  rw [BitVec.getLsbD_not, decide_eq_true hjlt, Bool.true_and] at hbit
  dsimp only [u', v'] at hbit
  simp only [BitVec.getLsbD_setWidth, hjlt, decide_true, Bool.true_and] at hbit
  exact hbit

lemma getLsbD_of_sub_setWidth_twoPow {u v : u64} {m : ℕ} (hm : m < 64)
    (hdiff : (v - u).setWidth (m + 1) = BitVec.twoPow (m + 1) m) :
    (∀ j < m, v.getLsbD j = u.getLsbD j) ∧ v.getLsbD m = !(u.getLsbD m) := by
  have hm1 : m + 1 ≤ 64 := by omega
  let u' : BitVec (m + 1) := u.setWidth (m + 1)
  let v' : BitVec (m + 1) := v.setWidth (m + 1)
  have hv_eq : v' = u' + BitVec.twoPow (m + 1) m := by
    have hsub : v' - u' = BitVec.twoPow (m + 1) m := by
      dsimp only [u', v']
      rw [← setWidth_sub v u hm1]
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

lemma getLsbD_eq_of_sub_setWidth_zero {u v : u64} {m : ℕ} (hm : m < 64)
    (heq : (v - u).setWidth (m + 1) = 0) {j : ℕ} (hjm : j ≤ m) :
    v.getLsbD j = u.getLsbD j := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hsub : v.setWidth (m + 1) - u.setWidth (m + 1) = 0 := by
    rw [← setWidth_sub v u hm1]
    exact heq
  have heq' : v.setWidth (m + 1) = u.setWidth (m + 1) := by
    rw [← BitVec.sub_add_cancel (v.setWidth (m + 1)) (u.setWidth (m + 1)), hsub]
    simp
  have hbit := congrArg (fun b => b.getLsbD j) heq'
  have hjlt : j < m + 1 := by omega
  simp only [BitVec.getLsbD_setWidth, hjlt, decide_true, Bool.true_and] at hbit
  exact hbit

lemma setWidth_mul_of_dvd {a b : u64} {m : ℕ} (hm : m < 64)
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

lemma setWidth1_add_odd {a b : u64} (ha : a.getLsbD 0 = true) (hb : b.getLsbD 0 = true) :
    (a + b).setWidth 1 = 0 := by
  rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at ha hb
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.pow_one,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  change (a.toNat + b.toNat) % 2 = 0
  omega

lemma setWidth1_sub_odd {a b : u64} (ha : a.getLsbD 0 = true) (hb : b.getLsbD 0 = true) :
    (b - a).setWidth 1 = 0 := by
  rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at ha hb
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, Nat.pow_one,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  change (2 ^ 64 - a.toNat + b.toNat) % 2 = 0
  omega

lemma decSum_neg_pair_allOdd {x z w₁ w₂ : u64} {m : ℕ} (hm : m ≤ 59)
    (hodd : (x + z).getLsbD 0 = true)
    (ha : ((decAB w₁).1 + (decAB w₂).1).setWidth (m + 1) = 0)
    (hb : ((decAB w₁).2 + (decAB w₂).2).setWidth (m + 1) = 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (decSum x z w₂).getLsbD j = !((decSum x z w₁).getLsbD j) := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hsum : (decSum x z w₁ + decSum x z w₂).setWidth (m + 1) = 0 := by
    have hrew : decSum x z w₁ + decSum x z w₂ =
        x * ((decAB w₁).1 + (decAB w₂).1) + z * ((decAB w₁).2 + (decAB w₂).2) := by
      dsimp only [decSum]
      rw [BitVec.mul_add, BitVec.mul_add]
      ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ hm1, BitVec.setWidth_mul _ _ hm1, BitVec.setWidth_mul _ _ hm1,
      ha, hb]
    simp
  exact getLsbD_flip_of_add_setWidth_zero (by omega)
    (by rw [decSum_getLsbD_zero]; exact hodd) hsum hj1 hjm

lemma decSum_diff_pair_allOdd {x z w₁ w₂ : u64} {m : ℕ} (hm : m ≤ 59)
    (hodd : (x + z).getLsbD 0 = true)
    (ha : ((decAB w₂).1 - (decAB w₁).1).setWidth (m + 1) = BitVec.twoPow (m + 1) m)
    (hb : ((decAB w₂).2 - (decAB w₁).2).setWidth (m + 1) = BitVec.twoPow (m + 1) m) :
    (∀ j < m, (decSum x z w₂).getLsbD j = (decSum x z w₁).getLsbD j) ∧
      (decSum x z w₂).getLsbD m = !((decSum x z w₁).getLsbD m) := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hdiff : (decSum x z w₂ - decSum x z w₁).setWidth (m + 1) = BitVec.twoPow (m + 1) m := by
    have hrew : decSum x z w₂ - decSum x z w₁ =
        x * ((decAB w₂).1 - (decAB w₁).1) + z * ((decAB w₂).2 - (decAB w₁).2) := by
      dsimp only [decSum]
      rw [BitVec.mul_sub, BitVec.mul_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ hm1, BitVec.setWidth_mul _ _ hm1, BitVec.setWidth_mul _ _ hm1,
      ha, hb]
    have hxz : (x.setWidth (m + 1) + z.setWidth (m + 1)).toNat % 2 = 1 := by
      rw [← BitVec.setWidth_add x z hm1, BitVec.toNat_setWidth,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
      rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at hodd
      exact hodd
    have hdist : x.setWidth (m + 1) * BitVec.twoPow (m + 1) m +
        z.setWidth (m + 1) * BitVec.twoPow (m + 1) m =
        (x.setWidth (m + 1) + z.setWidth (m + 1)) * BitVec.twoPow (m + 1) m := by
      rw [BitVec.add_mul]
    rw [hdist]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_twoPow,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
    rcases Nat.odd_iff.mpr hxz with ⟨q, hq⟩
    rw [hq]
    have hsplit : (2 * q + 1) * 2 ^ m = 2 ^ m + 2 ^ (m + 1) * q := by
      rw [Nat.pow_succ]; ring
    rw [hsplit, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  exact getLsbD_of_sub_setWidth_twoPow (by omega) hdiff

lemma decSum_neg_pair_of_z_dvd {x z w₁ w₂ : u64} {m : ℕ} (hm : m ≤ 59)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth m = 0)
    (ha : ((decAB w₁).1 + (decAB w₂).1).setWidth (m + 1) = 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (decSum x z w₂).getLsbD j = !((decSum x z w₁).getLsbD j) := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hodd : (x + z).getLsbD 0 = true := by
    by_cases hm0 : m = 0
    · omega
    · have hz0 : z.toNat % 2 = 0 := by
        have h := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth] at h
        have h0 : z.toNat % 2 ^ m = 0 := by simpa using h
        exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self 2 hm0) (Nat.dvd_of_mod_eq_zero h0))
      rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at hx ⊢
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
      omega
  have hzb : (z * ((decAB w₁).2 + (decAB w₂).2)).setWidth (m + 1) = 0 :=
    setWidth_mul_of_dvd (by omega) hz
      (setWidth1_add_odd (decAB_snd_getLsbD_zero w₁) (decAB_snd_getLsbD_zero w₂))
  have hsum : (decSum x z w₁ + decSum x z w₂).setWidth (m + 1) = 0 := by
    have hrew : decSum x z w₁ + decSum x z w₂ =
        x * ((decAB w₁).1 + (decAB w₂).1) + z * ((decAB w₁).2 + (decAB w₂).2) := by
      dsimp only [decSum]; rw [BitVec.mul_add, BitVec.mul_add]; ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ hm1, BitVec.setWidth_mul _ _ hm1, ha, hzb]
    simp
  exact getLsbD_flip_of_add_setWidth_zero (by omega)
    (by rw [decSum_getLsbD_zero]; exact hodd) hsum hj1 hjm

lemma decSum_eq_pair_of_z_dvd {x z w₁ w₂ : u64} {m : ℕ} (hm : m ≤ 59)
    (hz : z.setWidth m = 0)
    (ha : ((decAB w₂).1 - (decAB w₁).1).setWidth (m + 1) = 0)
    {j : ℕ} (hjm : j ≤ m) :
    (decSum x z w₂).getLsbD j = (decSum x z w₁).getLsbD j := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hzb : (z * ((decAB w₂).2 - (decAB w₁).2)).setWidth (m + 1) = 0 :=
    setWidth_mul_of_dvd (by omega) hz
      (setWidth1_sub_odd (decAB_snd_getLsbD_zero w₁) (decAB_snd_getLsbD_zero w₂))
  have hdiff : (decSum x z w₂ - decSum x z w₁).setWidth (m + 1) = 0 := by
    have hrew : decSum x z w₂ - decSum x z w₁ =
        x * ((decAB w₂).1 - (decAB w₁).1) + z * ((decAB w₂).2 - (decAB w₁).2) := by
      dsimp only [decSum]
      rw [BitVec.mul_sub, BitVec.mul_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ hm1, BitVec.setWidth_mul _ _ hm1, ha, hzb]
    simp
  exact getLsbD_eq_of_sub_setWidth_zero (by omega) hdiff hjm

lemma decSum_neg_pair_of_x_dvd {x z w₁ w₂ : u64} {m : ℕ} (hm : m ≤ 59)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth m = 0)
    (hb : ((decAB w₁).2 + (decAB w₂).2).setWidth (m + 1) = 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (decSum x z w₂).getLsbD j = !((decSum x z w₁).getLsbD j) := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hodd : (x + z).getLsbD 0 = true := by
    by_cases hm0 : m = 0
    · omega
    · have hx0 : x.toNat % 2 = 0 := by
        have h := congrArg BitVec.toNat hx
        rw [BitVec.toNat_setWidth] at h
        have h0 : x.toNat % 2 ^ m = 0 := by simpa using h
        exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self 2 hm0) (Nat.dvd_of_mod_eq_zero h0))
      rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at hz ⊢
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
      omega
  have hxa : (x * ((decAB w₁).1 + (decAB w₂).1)).setWidth (m + 1) = 0 :=
    setWidth_mul_of_dvd (by omega) hx
      (setWidth1_add_odd (decAB_fst_getLsbD_zero w₁) (decAB_fst_getLsbD_zero w₂))
  have hsum : (decSum x z w₁ + decSum x z w₂).setWidth (m + 1) = 0 := by
    have hrew : decSum x z w₁ + decSum x z w₂ =
        x * ((decAB w₁).1 + (decAB w₂).1) + z * ((decAB w₁).2 + (decAB w₂).2) := by
      dsimp only [decSum]; rw [BitVec.mul_add, BitVec.mul_add]; ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ hm1, hxa, BitVec.setWidth_mul _ _ hm1, hb]
    simp
  exact getLsbD_flip_of_add_setWidth_zero (by omega)
    (by rw [decSum_getLsbD_zero]; exact hodd) hsum hj1 hjm

lemma decSum_eq_pair_of_x_dvd {x z w₁ w₂ : u64} {m : ℕ} (hm : m ≤ 59)
    (hx : x.setWidth m = 0)
    (hb : ((decAB w₂).2 - (decAB w₁).2).setWidth (m + 1) = 0)
    {j : ℕ} (hjm : j ≤ m) :
    (decSum x z w₂).getLsbD j = (decSum x z w₁).getLsbD j := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hxa : (x * ((decAB w₂).1 - (decAB w₁).1)).setWidth (m + 1) = 0 :=
    setWidth_mul_of_dvd (by omega) hx
      (setWidth1_sub_odd (decAB_fst_getLsbD_zero w₁) (decAB_fst_getLsbD_zero w₂))
  have hdiff : (decSum x z w₂ - decSum x z w₁).setWidth (m + 1) = 0 := by
    have hrew : decSum x z w₂ - decSum x z w₁ =
        x * ((decAB w₂).1 - (decAB w₁).1) + z * ((decAB w₂).2 - (decAB w₁).2) := by
      dsimp only [decSum]
      rw [BitVec.mul_sub, BitVec.mul_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
      ac_rfl
    rw [hrew, BitVec.setWidth_add _ _ hm1, hxa, BitVec.setWidth_mul _ _ hm1, hb]
    simp
  exact getLsbD_eq_of_sub_setWidth_zero (by omega) hdiff hjm

lemma ne_highBit_of_decSum_flip {x z w₁ w₂ : u64} {i k : Fin 64} (hi : 5 ≤ i.val)
    (hflip : (decSum x z w₂).getLsbD (i.val - 4) = !((decSum x z w₁).getLsbD (i.val - 4)))
    (hw : ((w₁.getLsbD i.val ^^ w₂.getLsbD i.val) ^^ (w₁.getLsbD k.val ^^ w₂.getLsbD k.val)) = false) :
    ¬ ∀ w : u64, (decorationObs x z w).getLsbD i.val = w.getLsbD k.val := by
  intro h
  have h1 := h w₁
  have h2 := h w₂
  rw [decorationObs_getLsbD_ge4 x z w₁ i.val (by omega) i.isLt] at h1
  rw [decorationObs_getLsbD_ge4 x z w₂ i.val (by omega) i.isLt, hflip] at h2
  have hbool : ∀ s a₁ a₂ b₁ b₂ : Bool,
      (s ^^ a₁) = b₁ → (!s ^^ a₂) = b₂ → ((a₁ ^^ a₂) ^^ (b₁ ^^ b₂)) = false → False := by decide
  exact hbool _ _ _ _ _ h1 h2 hw

lemma ne_highBit_of_decSum_eq {x z w₁ w₂ : u64} {i k : Fin 64} (hi : 5 ≤ i.val)
    (heq : (decSum x z w₂).getLsbD (i.val - 4) = (decSum x z w₁).getLsbD (i.val - 4))
    (hw : ((w₁.getLsbD i.val ^^ w₂.getLsbD i.val) ^^ (w₁.getLsbD k.val ^^ w₂.getLsbD k.val)) = true) :
    ¬ ∀ w : u64, (decorationObs x z w).getLsbD i.val = w.getLsbD k.val := by
  intro h
  have h1 := h w₁
  have h2 := h w₂
  rw [decorationObs_getLsbD_ge4 x z w₁ i.val (by omega) i.isLt] at h1
  rw [decorationObs_getLsbD_ge4 x z w₂ i.val (by omega) i.isLt, heq] at h2
  have hbool : ∀ s a₁ a₂ b₁ b₂ : Bool,
      (s ^^ a₁) = b₁ → (s ^^ a₂) = b₂ → ((a₁ ^^ a₂) ^^ (b₁ ^^ b₂)) = true → False := by decide
  exact hbool _ _ _ _ _ h1 h2 hw

lemma not_ne_hiBit_of_decSum_flip {x z w₁ w₂ : u64} {i k : Fin 64} (hi : 5 ≤ i.val)
    (hflip : (decSum x z w₂).getLsbD (i.val - 4) = !((decSum x z w₁).getLsbD (i.val - 4)))
    (hw : ((w₁.getLsbD i.val ^^ w₂.getLsbD i.val) ^^ (w₁.getLsbD k.val ^^ w₂.getLsbD k.val)) = false) :
    ¬ ∀ w : u64, (!(decorationObs x z w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  have h1 := h w₁
  have h2 := h w₂
  rw [decorationObs_getLsbD_ge4 x z w₁ i.val (by omega) i.isLt] at h1
  rw [decorationObs_getLsbD_ge4 x z w₂ i.val (by omega) i.isLt, hflip] at h2
  have hbool : ∀ s a₁ a₂ b₁ b₂ : Bool,
      (!(s ^^ a₁)) = b₁ → (!(!s ^^ a₂)) = b₂ → ((a₁ ^^ a₂) ^^ (b₁ ^^ b₂)) = false → False := by decide
  exact hbool _ _ _ _ _ h1 h2 hw

lemma not_ne_hiBit_of_decSum_eq {x z w₁ w₂ : u64} {i k : Fin 64} (hi : 5 ≤ i.val)
    (heq : (decSum x z w₂).getLsbD (i.val - 4) = (decSum x z w₁).getLsbD (i.val - 4))
    (hw : ((w₁.getLsbD i.val ^^ w₂.getLsbD i.val) ^^ (w₁.getLsbD k.val ^^ w₂.getLsbD k.val)) = true) :
    ¬ ∀ w : u64, (!(decorationObs x z w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  have h1 := h w₁
  have h2 := h w₂
  rw [decorationObs_getLsbD_ge4 x z w₁ i.val (by omega) i.isLt] at h1
  rw [decorationObs_getLsbD_ge4 x z w₂ i.val (by omega) i.isLt, heq] at h2
  have hbool : ∀ s a₁ a₂ b₁ b₂ : Bool,
      (!(s ^^ a₁)) = b₁ → (!(s ^^ a₂)) = b₂ → ((a₁ ^^ a₂) ^^ (b₁ ^^ b₂)) = true → False := by decide
  exact hbool _ _ _ _ _ h1 h2 hw

lemma and_ne_highBit_of_decSum_flip {x z w₁ w₂ : u64} {i k : Fin 64} (hi : 5 ≤ i.val)
    (Y : u64 → Bool)
    (hflip : (decSum x z w₂).getLsbD (i.val - 4) = !((decSum x z w₁).getLsbD (i.val - 4)))
    (hk1 : w₁.getLsbD k.val = true) (hk2 : w₂.getLsbD k.val = true)
    (hwi : (w₁.getLsbD i.val ^^ w₂.getLsbD i.val) = false) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val && Y w) = w.getLsbD k.val := by
  intro h
  have h1 := h w₁
  have h2 := h w₂
  rw [decorationObs_getLsbD_ge4 x z w₁ i.val (by omega) i.isLt, hk1] at h1
  rw [decorationObs_getLsbD_ge4 x z w₂ i.val (by omega) i.isLt, hflip, hk2] at h2
  have hbool : ∀ s a₁ a₂ y₁ y₂ : Bool,
      ((s ^^ a₁) && y₁) = true → ((!s ^^ a₂) && y₂) = true → (a₁ ^^ a₂) = false → False := by decide
  exact hbool _ _ _ _ _ h1 h2 hwi

lemma and_ne_highBit_of_decSum_eq {x z w₁ w₂ : u64} {i k : Fin 64} (hi : 5 ≤ i.val)
    (Y : u64 → Bool)
    (heq : (decSum x z w₂).getLsbD (i.val - 4) = (decSum x z w₁).getLsbD (i.val - 4))
    (hk1 : w₁.getLsbD k.val = true) (hk2 : w₂.getLsbD k.val = true)
    (hwi : (w₁.getLsbD i.val ^^ w₂.getLsbD i.val) = true) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val && Y w) = w.getLsbD k.val := by
  intro h
  have h1 := h w₁
  have h2 := h w₂
  rw [decorationObs_getLsbD_ge4 x z w₁ i.val (by omega) i.isLt, hk1] at h1
  rw [decorationObs_getLsbD_ge4 x z w₂ i.val (by omega) i.isLt, heq, hk2] at h2
  have hbool : ∀ s a₁ a₂ y₁ y₂ : Bool,
      ((s ^^ a₁) && y₁) = true → ((s ^^ a₂) && y₂) = true → (a₁ ^^ a₂) = true → False := by decide
  exact hbool _ _ _ _ _ h1 h2 hwi

lemma obs_ne_highBit_of_lt5 {x z : u64} (hodd : (x + z).getLsbD 0 = true)
    {i k : Fin 64} (hi : i.val < 5) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (decorationObs x z w).getLsbD i.val = w.getLsbD k.val := by
  intro h
  by_cases hi4 : i.val < 4
  · have hw := h (BitVec.twoPow 64 k.val)
    rw [decorationObs_getLsbD_lt4 x z _ i.val hi4, twoPow_getLsbD_fin k i, twoPow_getLsbD_fin k k,
      decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl] at hw
    exact Bool.noConfusion hw
  · have hi_eq : i.val = 4 := by omega
    have hw := h 0#64
    rw [hi_eq, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_zero,
      BitVec.getLsbD_zero] at hw
    exact Bool.noConfusion hw

lemma obs_not_ne_hiBit_of_lt5 {x z : u64} (hodd : (x + z).getLsbD 0 = true)
    {i k : Fin 64} (hi : i.val < 5) (hk : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(decorationObs x z w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  by_cases hi4 : i.val < 4
  · have hw := h 0#64
    rw [decorationObs_getLsbD_lt4 x z _ i.val hi4, BitVec.getLsbD_zero, BitVec.getLsbD_zero] at hw
    exact Bool.noConfusion hw
  · have hi_eq : i.val = 4 := by omega
    have hw := h 16#64
    rw [hi_eq, (decorationObs_tier1_oddSum x z hodd).low_eq4] at hw
    have h16_4 : (16#64 : u64).getLsbD 4 = true := by decide
    have h16_k : (16#64 : u64).getLsbD k.val = false := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right Nat.zero_lt_two hk)),
        Bool.and_false]
    rw [h16_4, h16_k] at hw
    exact Bool.noConfusion hw

lemma obs_and_ne_highBit_of_lt5 {x z : u64} (hodd : (x + z).getLsbD 0 = true)
    {i k : Fin 64} (hi : i.val < 5) (hk : 4 ≤ k.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val && Y w) = w.getLsbD k.val := by
  intro h
  by_cases hi4 : i.val < 4
  · have hw := h (BitVec.twoPow 64 k.val)
    rw [decorationObs_getLsbD_lt4 x z _ i.val hi4, twoPow_getLsbD_fin k i, twoPow_getLsbD_fin k k,
      decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl, Bool.false_and] at hw
    exact Bool.noConfusion hw
  · have hi_eq : i.val = 4 := by omega
    have hw := h (16#64 ||| BitVec.twoPow 64 k.val)
    rw [hi_eq, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_or,
      BitVec.getLsbD_or, (by decide : (16#64 : u64).getLsbD 4 = true), Bool.true_or,
      twoPow_getLsbD_fin k k, decide_eq_true rfl, Bool.or_true, Bool.not_true, Bool.false_and] at hw
    exact Bool.noConfusion hw

lemma le6_ab_checks :
    ((decAB 1#64).1 + (decAB 3#64).1).setWidth 3 = 0#3 ∧
    ((decAB 1#64).2 + (decAB 3#64).2).setWidth 3 = 0#3 ∧
    ((decAB (BitVec.allOnes 64 ^^^ 2#64)).1 + (decAB (BitVec.allOnes 64 ^^^ 4#64)).1).setWidth 3 = 0#3 ∧
    ((decAB (BitVec.allOnes 64 ^^^ 2#64)).2 + (decAB (BitVec.allOnes 64 ^^^ 4#64)).2).setWidth 3 = 0#3 ∧
    ((decAB 17#64).1 + (decAB 29#64).1).setWidth 3 = 0#3 ∧
    ((decAB 17#64).2 + (decAB 29#64).2).setWidth 3 = 0#3 ∧
    ((decAB 0#64).1 + (decAB 8#64).1).setWidth 3 = 0#3 ∧
    ((decAB 0#64).2 + (decAB 8#64).2).setWidth 3 = 0#3 ∧
    ((decAB 11#64).1 - (decAB 6#64).1).setWidth 3 = BitVec.twoPow 3 2 ∧
    ((decAB 11#64).2 - (decAB 6#64).2).setWidth 3 = BitVec.twoPow 3 2 := by
  decide +kernel

lemma le6_grid_checks :
    ((decAB 3#64).1 + (decAB 15#64).1).setWidth 3 = 0#3 ∧
    ((decAB 3#64).2 + (decAB 15#64).2).setWidth 3 = 0#3 ∧
    ((decAB 4#64).1 + (decAB 15#64).1).setWidth 3 = 0#3 ∧
    ((decAB 4#64).2 + (decAB 15#64).2).setWidth 3 = 0#3 ∧
    ((decAB 14#64).1 + (decAB 15#64).1).setWidth 3 = 0#3 ∧
    ((decAB 14#64).2 + (decAB 15#64).2).setWidth 3 = 0#3 ∧
    ((decAB 3#64).1 - (decAB 26#64).1).setWidth 3 = BitVec.twoPow 3 2 ∧
    ((decAB 3#64).2 - (decAB 26#64).2).setWidth 3 = BitVec.twoPow 3 2 ∧
    ((decAB 0#64).1 - (decAB 27#64).1).setWidth 3 = BitVec.twoPow 3 2 ∧
    ((decAB 0#64).2 - (decAB 27#64).2).setWidth 3 = BitVec.twoPow 3 2 ∧
    ((decAB 27#64).1 - (decAB 26#64).1).setWidth 2 = BitVec.twoPow 2 1 ∧
    ((decAB 27#64).2 - (decAB 26#64).2).setWidth 2 = BitVec.twoPow 2 1 := by
  decide +kernel

lemma getLsbD_lt16_high (r : ℕ) (hr : r < 16) (p : Fin 64) (hp : 4 ≤ p.val) :
    (BitVec.ofNat 64 r).getLsbD p.val = false := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hr (Nat.pow_le_pow_right Nat.zero_lt_two hp)), Bool.and_false]

lemma getLsbD_lt32_hi5 (r : ℕ) (hr : r < 32) (p : Fin 64) (hp : 5 ≤ p.val) :
    (BitVec.ofNat 64 r).getLsbD p.val = false := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hr (Nat.pow_le_pow_right Nat.zero_lt_two hp)), Bool.and_false]

public theorem highConst_flip_false_le6 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i : Fin 64) (hi : i.val ≤ 6) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
      (decorationObs x z w).getLsbD i.val = true := by
  by_cases hi4 : i.val < 4
  · refine ⟨BitVec.twoPow 64 i.val, fun p hp => ?_, ?_⟩
    · rw [twoPow_getLsbD_fin i p, decide_eq_false (by intro heq; subst heq; omega)]
    · rw [decorationObs_getLsbD_lt4 x z _ i.val hi4, twoPow_getLsbD_fin i i, decide_eq_true rfl]
  · by_cases hi5 : i.val = 4
    · refine ⟨0#64, fun p _ => BitVec.getLsbD_zero, ?_⟩
      rw [hi5, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_zero]
      rfl
    · have hflip := decSum_neg_pair_allOdd (x := x) (z := z) (w₁ := 1#64) (w₂ := 3#64) (m := 2)
        (by omega) hodd le6_ab_checks.1 le6_ab_checks.2.1 (j := i.val - 4) (by omega) (by omega)
      have h1 : (decorationObs x z 1#64).getLsbD i.val = (decSum x z 1#64).getLsbD (i.val - 4) := by
        rw [decorationObs_getLsbD_ge4 x z 1#64 i.val (by omega) i.isLt,
          getLsbD_lt16_high 1 (by decide) i (by omega), Bool.xor_false]
      have h3 : (decorationObs x z 3#64).getLsbD i.val = !((decSum x z 1#64).getLsbD (i.val - 4)) := by
        rw [decorationObs_getLsbD_ge4 x z 3#64 i.val (by omega) i.isLt, hflip,
          getLsbD_lt16_high 3 (by decide) i (by omega), Bool.xor_false]
      cases hb : (decSum x z 1#64).getLsbD (i.val - 4)
      · exact ⟨3#64, fun p hp => getLsbD_lt16_high 3 (by decide) p hp, by rw [h3, hb]; rfl⟩
      · exact ⟨1#64, fun p hp => getLsbD_lt16_high 1 (by decide) p hp, by rw [h1, hb]⟩

public theorem highConst_flip_true_le6 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i : Fin 64) (hi : i.val ≤ 6) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = true) ∧
      (decorationObs x z w).getLsbD i.val = false := by
  have hall : ∀ (r : ℕ), r < 16 → ∀ p : Fin 64, 4 ≤ p.val →
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r).getLsbD p.val = true := fun r hr p hp => by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, decide_eq_true p.isLt,
      getLsbD_lt16_high r hr p hp, Bool.xor_false]
  by_cases hi4 : i.val < 4
  · refine ⟨BitVec.allOnes 64 ^^^ BitVec.twoPow 64 i.val, fun p hp => ?_, ?_⟩
    · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, decide_eq_true p.isLt,
        twoPow_getLsbD_fin i p, decide_eq_false (by intro heq; subst heq; omega), Bool.xor_false]
    · rw [decorationObs_getLsbD_lt4 x z _ i.val hi4, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes,
        decide_eq_true i.isLt, twoPow_getLsbD_fin i i, decide_eq_true rfl, Bool.xor_self]
  · by_cases hi5 : i.val = 4
    · refine ⟨BitVec.allOnes 64, fun p _ => by rw [BitVec.getLsbD_allOnes, decide_eq_true p.isLt], ?_⟩
      rw [hi5, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_allOnes]
      rfl
    · let w₁ := BitVec.allOnes 64 ^^^ 2#64
      let w₂ := BitVec.allOnes 64 ^^^ 4#64
      have hflip := decSum_neg_pair_allOdd (x := x) (z := z) (w₁ := w₁) (w₂ := w₂) (m := 2)
        (by omega) hodd le6_ab_checks.2.2.1 le6_ab_checks.2.2.2.1 (j := i.val - 4) (by omega) (by omega)
      have h1 : (decorationObs x z w₁).getLsbD i.val = !((decSum x z w₁).getLsbD (i.val - 4)) := by
        rw [decorationObs_getLsbD_ge4 x z w₁ i.val (by omega) i.isLt,
          hall 2 (by decide) i (by omega), Bool.xor_true]
      have h2 : (decorationObs x z w₂).getLsbD i.val = (decSum x z w₁).getLsbD (i.val - 4) := by
        rw [decorationObs_getLsbD_ge4 x z w₂ i.val (by omega) i.isLt, hflip,
          hall 4 (by decide) i (by omega), Bool.xor_true, Bool.not_not]
      cases hb : (decSum x z w₁).getLsbD (i.val - 4)
      · exact ⟨w₂, hall 4 (by decide), by rw [h2, hb]⟩
      · exact ⟨w₁, hall 2 (by decide), by rw [h1, hb]; rfl⟩

public theorem bit4Only_zero_le6 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i : Fin 64) (hi : i.val ≤ 6) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = decide (p.val = 4)) ∧
      (decorationObs x z w).getLsbD i.val = false := by
  have hb4 : ∀ (r : ℕ), 16 ≤ r → r < 32 → ∀ p : Fin 64, 4 ≤ p.val →
      (BitVec.ofNat 64 r).getLsbD p.val = decide (p.val = 4) := fun r hr1 hr2 p hp => by
    by_cases hp4 : p.val = 4
    · rw [hp4, decide_eq_true rfl, BitVec.getLsbD_ofNat, decide_eq_true (by decide : 4 < 64),
        Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true (by omega)]
    · rw [decide_eq_false hp4, getLsbD_lt32_hi5 r hr2 p (by omega)]
  by_cases hi4 : i.val < 4
  · refine ⟨16#64, hb4 16 (by decide) (by decide), ?_⟩
    rw [decorationObs_getLsbD_lt4 x z 16#64 i.val hi4]
    exact (by decide : ∀ j : Fin 4, (16#64 : u64).getLsbD j.val = false) ⟨i.val, hi4⟩
  · by_cases hi5 : i.val = 4
    · refine ⟨16#64, hb4 16 (by decide) (by decide), ?_⟩
      rw [hi5, (decorationObs_tier1_oddSum x z hodd).low_eq4,
        (by decide : (16#64 : u64).getLsbD 4 = true)]
      rfl
    · have hflip := decSum_neg_pair_allOdd (x := x) (z := z) (w₁ := 17#64) (w₂ := 29#64) (m := 2)
        (by omega) hodd le6_ab_checks.2.2.2.2.1 le6_ab_checks.2.2.2.2.2.1
        (j := i.val - 4) (by omega) (by omega)
      have h1 : (decorationObs x z 17#64).getLsbD i.val = (decSum x z 17#64).getLsbD (i.val - 4) := by
        rw [decorationObs_getLsbD_ge4 x z 17#64 i.val (by omega) i.isLt,
          getLsbD_lt32_hi5 17 (by decide) i (by omega), Bool.xor_false]
      have h2 : (decorationObs x z 29#64).getLsbD i.val = !((decSum x z 17#64).getLsbD (i.val - 4)) := by
        rw [decorationObs_getLsbD_ge4 x z 29#64 i.val (by omega) i.isLt, hflip,
          getLsbD_lt32_hi5 29 (by decide) i (by omega), Bool.xor_false]
      cases hb : (decSum x z 17#64).getLsbD (i.val - 4)
      · exact ⟨17#64, hb4 17 (by decide) (by decide), by rw [h1, hb]⟩
      · exact ⟨29#64, hb4 29 (by decide) (by decide), by rw [h2, hb]; rfl⟩

public theorem highZero_xor_le6 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i j : Fin 64) (hi : i.val ≤ 6) (hj : j.val ≤ 6) (hij : i ≠ j) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
      (decorationObs x z w).getLsbD i.val ≠ (decorationObs x z w).getLsbD j.val := by
  suffices hlt : ∀ a b : Fin 64, a.val < b.val → b.val ≤ 6 →
      ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
        (decorationObs x z w).getLsbD a.val ≠ (decorationObs x z w).getLsbD b.val by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt i j h hj
    · obtain ⟨w, hw, hne⟩ := hlt j i h hi
      exact ⟨w, hw, Ne.symm hne⟩
  intro a b hab hb6
  by_cases hb4 : b.val < 4
  · refine ⟨BitVec.twoPow 64 b.val, fun p hp => ?_, ?_⟩
    · rw [twoPow_getLsbD_fin b p, decide_eq_false (by intro heq; subst heq; omega)]
    · rw [decorationObs_getLsbD_lt4 x z _ a.val (by omega),
        decorationObs_getLsbD_lt4 x z _ b.val hb4, twoPow_getLsbD_fin b a, twoPow_getLsbD_fin b b,
        decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl]
      decide
  · by_cases hb5 : b.val = 4
    · refine ⟨0#64, fun p _ => BitVec.getLsbD_zero, ?_⟩
      rw [decorationObs_getLsbD_lt4 x z 0#64 a.val (by omega), BitVec.getLsbD_zero,
        hb5, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_zero]
      decide
    · by_cases ha5 : a.val = 5
      · have hb_eq : b.val = 6 := by omega
        obtain ⟨hpres, hflip⟩ := decSum_diff_pair_allOdd (x := x) (z := z) (w₁ := 6#64) (w₂ := 11#64)
          (m := 2) (by omega) hodd le6_ab_checks.2.2.2.2.2.2.2.2.1 le6_ab_checks.2.2.2.2.2.2.2.2.2
        have hpres1 := hpres 1 (by decide)
        have h6a : (decorationObs x z 6#64).getLsbD a.val = (decSum x z 6#64).getLsbD 1 := by
          rw [ha5, decorationObs_getLsbD_ge4 x z 6#64 5 (by decide) (by decide),
            getLsbD_lt16_high 6 (by decide) ⟨5, by decide⟩ (by decide), Bool.xor_false]
        have h11a : (decorationObs x z 11#64).getLsbD a.val = (decSum x z 6#64).getLsbD 1 := by
          rw [ha5, decorationObs_getLsbD_ge4 x z 11#64 5 (by decide) (by decide), hpres1,
            getLsbD_lt16_high 11 (by decide) ⟨5, by decide⟩ (by decide), Bool.xor_false]
        have h6b : (decorationObs x z 6#64).getLsbD b.val = (decSum x z 6#64).getLsbD 2 := by
          rw [hb_eq, decorationObs_getLsbD_ge4 x z 6#64 6 (by decide) (by decide),
            getLsbD_lt16_high 6 (by decide) ⟨6, by decide⟩ (by decide), Bool.xor_false]
        have h11b : (decorationObs x z 11#64).getLsbD b.val = !((decSum x z 6#64).getLsbD 2) := by
          rw [hb_eq, decorationObs_getLsbD_ge4 x z 11#64 6 (by decide) (by decide), hflip,
            getLsbD_lt16_high 11 (by decide) ⟨6, by decide⟩ (by decide), Bool.xor_false]
        by_cases heq : (decSum x z 6#64).getLsbD 1 = (decSum x z 6#64).getLsbD 2
        · refine ⟨11#64, fun p hp => getLsbD_lt16_high 11 (by decide) p hp, ?_⟩
          rw [h11a, h11b, heq]
          cases (decSum x z 6#64).getLsbD 2 <;> decide
        · exact ⟨6#64, fun p hp => getLsbD_lt16_high 6 (by decide) p hp, by rw [h6a, h6b]; exact heq⟩
      · have hpair : ∀ (w₁ w₂ : ℕ), w₁ < 16 → w₂ < 16 →
            ((decAB (BitVec.ofNat 64 w₁)).1 + (decAB (BitVec.ofNat 64 w₂)).1).setWidth 3 = 0#3 →
            ((decAB (BitVec.ofNat 64 w₁)).2 + (decAB (BitVec.ofNat 64 w₂)).2).setWidth 3 = 0#3 →
            (decorationObs x z (BitVec.ofNat 64 w₁)).getLsbD a.val =
              (decorationObs x z (BitVec.ofNat 64 w₂)).getLsbD a.val →
            ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
              (decorationObs x z w).getLsbD a.val ≠ (decorationObs x z w).getLsbD b.val := by
          intro w₁ w₂ hw₁ hw₂ ha3 hb3 haeq
          have hflip := decSum_neg_pair_allOdd (x := x) (z := z)
            (w₁ := BitVec.ofNat 64 w₁) (w₂ := BitVec.ofNat 64 w₂) (m := 2)
            (by omega) hodd ha3 hb3 (j := b.val - 4) (by omega) (by omega)
          have hb1 : (decorationObs x z (BitVec.ofNat 64 w₁)).getLsbD b.val =
              (decSum x z (BitVec.ofNat 64 w₁)).getLsbD (b.val - 4) := by
            rw [decorationObs_getLsbD_ge4 x z _ b.val (by omega) b.isLt,
              getLsbD_lt16_high w₁ hw₁ b (by omega), Bool.xor_false]
          have hb2 : (decorationObs x z (BitVec.ofNat 64 w₂)).getLsbD b.val =
              !((decSum x z (BitVec.ofNat 64 w₁)).getLsbD (b.val - 4)) := by
            rw [decorationObs_getLsbD_ge4 x z _ b.val (by omega) b.isLt, hflip,
              getLsbD_lt16_high w₂ hw₂ b (by omega), Bool.xor_false]
          by_cases heq : (decorationObs x z (BitVec.ofNat 64 w₁)).getLsbD a.val =
              (decorationObs x z (BitVec.ofNat 64 w₁)).getLsbD b.val
          · refine ⟨BitVec.ofNat 64 w₂, fun p hp => getLsbD_lt16_high w₂ hw₂ p hp, ?_⟩
            rw [← haeq, heq, hb1, hb2]
            cases (decSum x z (BitVec.ofNat 64 w₁)).getLsbD (b.val - 4) <;> decide
          · exact ⟨BitVec.ofNat 64 w₁, fun p hp => getLsbD_lt16_high w₁ hw₁ p hp, heq⟩
        by_cases ha3 : a.val < 3
        · exact hpair 0 8 (by decide) (by decide)
            le6_ab_checks.2.2.2.2.2.2.1 le6_ab_checks.2.2.2.2.2.2.2.1 (by
              rw [decorationObs_getLsbD_lt4 x z 0#64 a.val (by omega),
                decorationObs_getLsbD_lt4 x z 8#64 a.val (by omega)]
              exact (by decide : ∀ t : Fin 3, (0#64 : u64).getLsbD t.val = (8#64 : u64).getLsbD t.val) ⟨a.val, ha3⟩)
        · exact hpair 1 3 (by decide) (by decide) le6_ab_checks.1 le6_ab_checks.2.1 (by
            rcases (show a.val = 3 ∨ a.val = 4 by omega) with ha' | ha'
            · rw [ha', decorationObs_getLsbD_lt4 x z 1#64 3 (by decide),
                decorationObs_getLsbD_lt4 x z 3#64 3 (by decide)]
              decide
            · rw [ha', (decorationObs_tier1_oddSum x z hodd).low_eq4,
                (decorationObs_tier1_oddSum x z hodd).low_eq4]
              decide)

public theorem hiZero_and_le6 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i j : Fin 64) (hi : i.val ≤ 6) (hj : j.val ≤ 6) :
    ∃ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = false) ∧
      (decorationObs x z w).getLsbD i.val = true ∧ (decorationObs x z w).getLsbD j.val = true := by
  suffices hle : ∀ a b : Fin 64, a.val ≤ b.val → b.val ≤ 6 →
      ∃ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = false) ∧
        (decorationObs x z w).getLsbD a.val = true ∧ (decorationObs x z w).getLsbD b.val = true by
    rcases le_total i.val j.val with h | h
    · exact hle i j h hj
    · obtain ⟨w, hw, h1, h2⟩ := hle j i h hi
      exact ⟨w, hw, h2, h1⟩
  intro a b hab hb6
  by_cases hb4 : b.val < 4
  · refine ⟨BitVec.twoPow 64 a.val ||| BitVec.twoPow 64 b.val, fun p hp => ?_, ?_, ?_⟩
    · rw [BitVec.getLsbD_or, twoPow_getLsbD_fin a p, twoPow_getLsbD_fin b p,
        decide_eq_false (by intro heq; subst heq; omega),
        decide_eq_false (by intro heq; subst heq; omega), Bool.or_false]
    · rw [decorationObs_getLsbD_lt4 x z _ a.val (by omega), BitVec.getLsbD_or,
        twoPow_getLsbD_fin a a, decide_eq_true rfl, Bool.true_or]
    · rw [decorationObs_getLsbD_lt4 x z _ b.val hb4, BitVec.getLsbD_or,
        twoPow_getLsbD_fin b b, decide_eq_true rfl, Bool.or_true]
  · by_cases hb5 : b.val = 4
    · by_cases ha4 : a.val < 4
      · refine ⟨BitVec.twoPow 64 a.val, fun p hp => ?_, ?_, ?_⟩
        · rw [twoPow_getLsbD_fin a p, decide_eq_false (by intro heq; subst heq; omega)]
        · rw [decorationObs_getLsbD_lt4 x z _ a.val ha4, twoPow_getLsbD_fin a a, decide_eq_true rfl]
        · rw [hb5, (decorationObs_tier1_oddSum x z hodd).low_eq4,
            twoPow_getLsbD_fin a ⟨4, by decide⟩,
            decide_eq_false (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]
          rfl
      · have ha_eq : a.val = 4 := by omega
        refine ⟨0#64, fun p _ => BitVec.getLsbD_zero, ?_, ?_⟩
        · rw [ha_eq, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_zero]; rfl
        · rw [hb5, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_zero]; rfl
    · by_cases haeq : a.val = b.val
      · obtain ⟨w, hw, hbw⟩ := highConst_flip_false_le6 x z hodd b hb6
        exact ⟨w, fun p hp => hw p (by omega), by rw [haeq]; exact hbw, hbw⟩
      · by_cases ha5 : a.val = 5
        · have hb_eq : b.val = 6 := by omega
          have hflip5 := (decSum_diff_pair_allOdd (x := x) (z := z) (w₁ := 26#64) (w₂ := 27#64)
            (m := 1) (by omega) hodd le6_grid_checks.2.2.2.2.2.2.2.2.2.2.1
            le6_grid_checks.2.2.2.2.2.2.2.2.2.2.2).2
          obtain ⟨hp26, hf26⟩ := decSum_diff_pair_allOdd (x := x) (z := z) (w₁ := 26#64) (w₂ := 3#64)
            (m := 2) (by omega) hodd le6_grid_checks.2.2.2.2.2.2.1 le6_grid_checks.2.2.2.2.2.2.2.1
          obtain ⟨hp27, hf27⟩ := decSum_diff_pair_allOdd (x := x) (z := z) (w₁ := 27#64) (w₂ := 0#64)
            (m := 2) (by omega) hodd le6_grid_checks.2.2.2.2.2.2.2.2.1 le6_grid_checks.2.2.2.2.2.2.2.2.2.1
          have hobs_lt32 : ∀ (r : ℕ), r < 32 → ∀ (t : Fin 64), 5 ≤ t.val →
              (decorationObs x z (BitVec.ofNat 64 r)).getLsbD t.val =
                (decSum x z (BitVec.ofNat 64 r)).getLsbD (t.val - 4) := fun r hr t ht => by
            rw [decorationObs_getLsbD_ge4 x z _ t.val (by omega) t.isLt,
              getLsbD_lt32_hi5 r hr t ht, Bool.xor_false]
          cases h26_5 : (decSum x z 26#64).getLsbD 1
          · cases h27_6 : (decSum x z 27#64).getLsbD 2
            · refine ⟨0#64, fun p hp => getLsbD_lt32_hi5 0 (by decide) p hp, ?_, ?_⟩
              · rw [hobs_lt32 0 (by decide) a (by omega), ha5, hp27 1 (by decide), hflip5, h26_5]; rfl
              · rw [hobs_lt32 0 (by decide) b (by omega), hb_eq, hf27, h27_6]; rfl
            · refine ⟨27#64, fun p hp => getLsbD_lt32_hi5 27 (by decide) p hp, ?_, ?_⟩
              · rw [hobs_lt32 27 (by decide) a (by omega), ha5, hflip5, h26_5]; rfl
              · rw [hobs_lt32 27 (by decide) b (by omega), hb_eq, h27_6]
          · cases h26_6 : (decSum x z 26#64).getLsbD 2
            · refine ⟨3#64, fun p hp => getLsbD_lt32_hi5 3 (by decide) p hp, ?_, ?_⟩
              · rw [hobs_lt32 3 (by decide) a (by omega), ha5, hp26 1 (by decide), h26_5]
              · rw [hobs_lt32 3 (by decide) b (by omega), hb_eq, hf26, h26_6]; rfl
            · refine ⟨26#64, fun p hp => getLsbD_lt32_hi5 26 (by decide) p hp, ?_, ?_⟩
              · rw [hobs_lt32 26 (by decide) a (by omega), ha5, h26_5]
              · rw [hobs_lt32 26 (by decide) b (by omega), hb_eq, h26_6]
        · have hpair : ∀ (w₁ w₂ : ℕ), w₁ < 16 → w₂ < 16 →
              ((decAB (BitVec.ofNat 64 w₁)).1 + (decAB (BitVec.ofNat 64 w₂)).1).setWidth 3 = 0#3 →
              ((decAB (BitVec.ofNat 64 w₁)).2 + (decAB (BitVec.ofNat 64 w₂)).2).setWidth 3 = 0#3 →
              (decorationObs x z (BitVec.ofNat 64 w₁)).getLsbD a.val = true →
              (decorationObs x z (BitVec.ofNat 64 w₂)).getLsbD a.val = true →
              ∃ w : u64, (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = false) ∧
                (decorationObs x z w).getLsbD a.val = true ∧ (decorationObs x z w).getLsbD b.val = true := by
            intro w₁ w₂ hw₁ hw₂ ha3 hb3 h1a h2a
            have hflip := decSum_neg_pair_allOdd (x := x) (z := z)
              (w₁ := BitVec.ofNat 64 w₁) (w₂ := BitVec.ofNat 64 w₂) (m := 2)
              (by omega) hodd ha3 hb3 (j := b.val - 4) (by omega) (by omega)
            have hb1 : (decorationObs x z (BitVec.ofNat 64 w₁)).getLsbD b.val =
                (decSum x z (BitVec.ofNat 64 w₁)).getLsbD (b.val - 4) := by
              rw [decorationObs_getLsbD_ge4 x z _ b.val (by omega) b.isLt,
                getLsbD_lt16_high w₁ hw₁ b (by omega), Bool.xor_false]
            have hb2 : (decorationObs x z (BitVec.ofNat 64 w₂)).getLsbD b.val =
                !((decSum x z (BitVec.ofNat 64 w₁)).getLsbD (b.val - 4)) := by
              rw [decorationObs_getLsbD_ge4 x z _ b.val (by omega) b.isLt, hflip,
                getLsbD_lt16_high w₂ hw₂ b (by omega), Bool.xor_false]
            cases hbit : (decSum x z (BitVec.ofNat 64 w₁)).getLsbD (b.val - 4)
            · exact ⟨BitVec.ofNat 64 w₂, fun p hp => getLsbD_lt16_high w₂ hw₂ p (by omega), h2a,
                by rw [hb2, hbit]; rfl⟩
            · exact ⟨BitVec.ofNat 64 w₁, fun p hp => getLsbD_lt16_high w₁ hw₁ p (by omega), h1a,
                by rw [hb1, hbit]⟩
          rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 by omega) with
              ha' | ha' | ha' | ha' | ha'
          · exact hpair 1 3 (by decide) (by decide) le6_ab_checks.1 le6_ab_checks.2.1
              (by rw [ha', decorationObs_getLsbD_lt4 x z 1#64 0 (by decide)]; decide)
              (by rw [ha', decorationObs_getLsbD_lt4 x z 3#64 0 (by decide)]; decide)
          · exact hpair 3 15 (by decide) (by decide) le6_grid_checks.1 le6_grid_checks.2.1
              (by rw [ha', decorationObs_getLsbD_lt4 x z 3#64 1 (by decide)]; decide)
              (by rw [ha', decorationObs_getLsbD_lt4 x z 15#64 1 (by decide)]; decide)
          · exact hpair 4 15 (by decide) (by decide) le6_grid_checks.2.2.1 le6_grid_checks.2.2.2.1
              (by rw [ha', decorationObs_getLsbD_lt4 x z 4#64 2 (by decide)]; decide)
              (by rw [ha', decorationObs_getLsbD_lt4 x z 15#64 2 (by decide)]; decide)
          · exact hpair 14 15 (by decide) (by decide)
              le6_grid_checks.2.2.2.2.1 le6_grid_checks.2.2.2.2.2.1
              (by rw [ha', decorationObs_getLsbD_lt4 x z 14#64 3 (by decide)]; decide)
              (by rw [ha', decorationObs_getLsbD_lt4 x z 15#64 3 (by decide)]; decide)
          · exact hpair 1 3 (by decide) (by decide) le6_ab_checks.1 le6_ab_checks.2.1
              (by rw [ha', (decorationObs_tier1_oddSum x z hodd).low_eq4]; decide)
              (by rw [ha', (decorationObs_tier1_oddSum x z hodd).low_eq4]; decide)

def hb6Seeds : Vector (u64 × BitVec 3 × BitVec 3 × Bool) 6 := #v[
  (0xfffffffffffffff0#64, 1#3, 7#3, true),
  (0xfffffffffffffff6#64, 7#3, 1#3, true),
  (0x0000000000000000#64, 7#3, 1#3, false),
  (0x000000000000000e#64, 5#3, 7#3, false),
  (0xfffffffffffffff1#64, 5#3, 3#3, true),
  (0x0000000000000008#64, 1#3, 7#3, false)
]

lemma hb6Seeds_ab :
    ∀ idx : Fin 6,
      (decAB hb6Seeds[idx].1).1.setWidth 3 = hb6Seeds[idx].2.1 ∧
      (decAB hb6Seeds[idx].1).2.setWidth 3 = hb6Seeds[idx].2.2.1 := by
  decide +kernel

lemma hb6Seeds_high :
    ∀ (idx : Fin 6) (k : Fin 64), 4 ≤ k.val → hb6Seeds[idx].1.getLsbD k.val = hb6Seeds[idx].2.2.2 := by
  decide +kernel

def hb6ObsBit (x3 z3 : BitVec 3) (entry : u64 × BitVec 3 × BitVec 3 × Bool) (b : Fin 7) : Bool :=
  if b.val < 4 then entry.1.getLsbD b.val
  else ((x3 * entry.2.1 + z3 * entry.2.2.1).getLsbD (b.val - 4) ^^ entry.1.getLsbD b.val)

lemma hb6Seeds_covers :
    ∀ (x3 z3 : BitVec 3), (x3 + z3).getLsbD 0 = true →
      ∀ (l i : Fin 7),
        (List.finRange 6).any (fun idx =>
          (hb6ObsBit x3 z3 hb6Seeds[idx] l != hb6Seeds[idx].2.2.2) &&
          !(hb6ObsBit x3 z3 hb6Seeds[idx] i)) = true := by
  decide +kernel

public theorem highBit_ne_and_zero_le6 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (l i k : Fin 64) (hl : l.val ≤ 6) (hi : i.val ≤ 6) (hk : 4 ≤ k.val) :
    ∃ w : u64, (decorationObs x z w).getLsbD l.val ≠ w.getLsbD k.val ∧
      (decorationObs x z w).getLsbD i.val = false := by
  let x3 : BitVec 3 := x.setWidth 3
  let z3 : BitVec 3 := z.setWidth 3
  have hodd3 : (x3 + z3).getLsbD 0 = true := by
    dsimp only [x3, z3]
    rw [← BitVec.setWidth_add x z (by decide : 3 ≤ 64), BitVec.getLsbD_setWidth,
      decide_eq_true (by decide : 0 < 3), Bool.true_and]
    exact hodd
  have hcov := hb6Seeds_covers x3 z3 hodd3 ⟨l.val, by omega⟩ ⟨i.val, by omega⟩
  rw [List.any_eq_true] at hcov
  obtain ⟨idx, -, hcond⟩ := hcov
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hcond
  have hmatch : ∀ (b : Fin 64) (hb : b.val ≤ 6),
      (decorationObs x z hb6Seeds[idx].1).getLsbD b.val =
        hb6ObsBit x3 z3 hb6Seeds[idx] ⟨b.val, by omega⟩ := fun b hb => by
    unfold hb6ObsBit
    by_cases hb4 : b.val < 4
    · simp only [hb4, ↓reduceIte]
      exact decorationObs_getLsbD_lt4 x z _ b.val hb4
    · simp only [hb4, ↓reduceIte]
      rw [decorationObs_getLsbD_ge4 x z _ b.val (by omega) b.isLt]
      have hsum3 : (decSum x z hb6Seeds[idx].1).setWidth 3 =
          x3 * hb6Seeds[idx].2.1 + z3 * hb6Seeds[idx].2.2.1 := by
        dsimp only [decSum, x3, z3]
        rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_mul _ _ (by decide),
          BitVec.setWidth_mul _ _ (by decide), (hb6Seeds_ab idx).1, (hb6Seeds_ab idx).2]
      have hbit3 := congrArg (fun v : BitVec 3 => v.getLsbD (b.val - 4)) hsum3
      simp only [BitVec.getLsbD_setWidth, show b.val - 4 < 3 by omega, decide_true,
        Bool.true_and] at hbit3
      rw [hbit3]
  refine ⟨hb6Seeds[idx].1, ?_, ?_⟩
  · rw [hmatch l hl, hb6Seeds_high idx k hk]
    exact hcond.1
  · rw [hmatch i hi]
    exact hcond.2

lemma u64_of_highConst_false {w : u64} (h : ∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) :
    ∃ r : Fin 16, w = BitVec.ofNat 64 r.val := by
  have hlt : w.toNat < 16 := by
    have hset : w = BitVec.ofNat 64 (w.toNat % 16) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hj4 : j < 4
      · rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
          show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true hj4,
          Bool.true_and, BitVec.getLsbD]
      · rw [h ⟨j, hj⟩ (show 4 ≤ j by omega), BitVec.getLsbD_ofNat,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt w.toNat (by decide))
            (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 4 ≤ j))), Bool.and_false]
    have hnat := congrArg BitVec.toNat hset
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt w.toNat (by decide)) (by decide : 16 < 2 ^ 64))] at hnat
    rw [hnat]
    exact Nat.mod_lt w.toNat (by decide)
  exact ⟨⟨w.toNat, hlt⟩, by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (by decide : 16 < 2 ^ 64))]⟩

lemma u64_of_highConst_true {w : u64} (h : ∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = true) :
    ∃ r : Fin 16, w = BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val := by
  obtain ⟨r, hr⟩ := u64_of_highConst_false (w := BitVec.allOnes 64 ^^^ w) fun p hp => by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, decide_eq_true p.isLt, h p hp, Bool.xor_self]
  refine ⟨r, ?_⟩
  have h1 := congrArg (BitVec.allOnes 64 ^^^ ·) hr
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h1
  exact h1

lemma u64_of_bit4Only {w : u64}
    (h : ∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = decide (p.val = 4)) :
    ∃ r : Fin 16, w = BitVec.ofNat 64 (16 + r.val) := by
  obtain ⟨r, hr⟩ := u64_of_highConst_false (w := w ^^^ 16#64) fun p hp => by
    rw [BitVec.getLsbD_xor, h p hp]
    by_cases hp4 : p.val = 4
    · rw [hp4, decide_eq_true rfl, (by decide : (16#64 : u64).getLsbD 4 = true), Bool.xor_self]
    · rw [decide_eq_false hp4, getLsbD_lt32_hi5 16 (by decide) p (by omega), Bool.xor_false]
  refine ⟨r, ?_⟩
  have h1 : w = BitVec.ofNat 64 r.val ^^^ 16#64 := by
    have := congrArg (· ^^^ 16#64) hr
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
    exact this
  rw [h1]
  exact (by decide : ∀ t : Fin 16, BitVec.ofNat 64 t.val ^^^ 16#64 = BitVec.ofNat 64 (16 + t.val)) r

lemma u64_of_hi5_false {w : u64} (h : ∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = false) :
    ∃ r : Fin 32, w = BitVec.ofNat 64 r.val := by
  have hlt : w.toNat < 32 := by
    have hset : w = BitVec.ofNat 64 (w.toNat % 32) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hj5 : j < 5
      · rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
          show (32 : ℕ) = 2 ^ 5 by decide, Nat.testBit_mod_two_pow, decide_eq_true hj5,
          Bool.true_and, BitVec.getLsbD]
      · rw [h ⟨j, hj⟩ (show 5 ≤ j by omega), BitVec.getLsbD_ofNat,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt w.toNat (by decide))
            (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 5 ≤ j))), Bool.and_false]
    have hnat := congrArg BitVec.toNat hset
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt w.toNat (by decide)) (by decide : 32 < 2 ^ 64))] at hnat
    rw [hnat]
    exact Nat.mod_lt w.toNat (by decide)
  exact ⟨⟨w.toNat, hlt⟩, by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (by decide : 32 < 2 ^ 64))]⟩

public theorem not_tier2WitnessProps_100_27 : ¬ Tier2WitnessProps (decorationObs 100 27) := by
  intro h
  obtain ⟨w, hhigh, hbit⟩ := h.highConst_flip false ⟨12, by decide⟩
  obtain ⟨r, rfl⟩ := u64_of_highConst_false hhigh
  have hall : ∀ t : Fin 16, (decorationObs 100 27 (BitVec.ofNat 64 t.val)).getLsbD 12 = false := by
    decide +kernel
  rw [hall r] at hbit
  exact Bool.noConfusion hbit

public theorem not_tier2WitnessProps_37_4 : ¬ Tier2WitnessProps (decorationObs 37 4) := by
  intro h
  obtain ⟨w, hhigh, hbit⟩ := h.highConst_flip true ⟨13, by decide⟩
  obtain ⟨r, rfl⟩ := u64_of_highConst_true hhigh
  have hall : ∀ t : Fin 16,
      (decorationObs 37 4 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 t.val)).getLsbD 13 = true := by
    decide +kernel
  rw [hall r] at hbit
  exact Bool.noConfusion hbit

public theorem not_tier2WitnessProps_29_314 : ¬ Tier2WitnessProps (decorationObs 29 314) := by
  intro h
  obtain ⟨w, hhigh, hbit⟩ := h.bit4Only_zero ⟨12, by decide⟩
  obtain ⟨r, rfl⟩ := u64_of_bit4Only hhigh
  have hall : ∀ t : Fin 16,
      (decorationObs 29 314 (BitVec.ofNat 64 (16 + t.val))).getLsbD 12 = true := by
    decide +kernel
  rw [hall r] at hbit
  exact Bool.noConfusion hbit

public theorem not_tier2WitnessProps_18_17 : ¬ Tier2WitnessProps (decorationObs 18 17) := by
  intro h
  obtain ⟨w, hhigh, hb5, hb9⟩ := h.hiZero_and ⟨5, by decide⟩ ⟨9, by decide⟩
  obtain ⟨r, rfl⟩ := u64_of_hi5_false hhigh
  have hall1 : ∀ t : Fin 16,
      ((decorationObs 18 17 (BitVec.ofNat 64 t.val)).getLsbD 5 &&
        (decorationObs 18 17 (BitVec.ofNat 64 t.val)).getLsbD 9) = false := by
    decide +kernel
  have hall2 : ∀ t : Fin 16,
      ((decorationObs 18 17 (BitVec.ofNat 64 (16 + t.val))).getLsbD 5 &&
        (decorationObs 18 17 (BitVec.ofNat 64 (16 + t.val))).getLsbD 9) = false := by
    decide +kernel
  have hfalse : ((decorationObs 18 17 (BitVec.ofNat 64 r.val)).getLsbD 5 &&
      (decorationObs 18 17 (BitVec.ofNat 64 r.val)).getLsbD 9) = false := by
    by_cases hr : r.val < 16
    · exact hall1 ⟨r.val, hr⟩
    · have h := hall2 ⟨r.val - 16, by omega⟩
      rwa [show 16 + (r.val - 16) = r.val by omega] at h
  rw [hb5, hb9] at hfalse
  exact Bool.noConfusion hfalse

public theorem not_tier2WitnessProps_15_12 : ¬ Tier2WitnessProps (decorationObs 15 12) := by
  intro h
  obtain ⟨w, hhigh, hne⟩ := h.highZero_xor ⟨8, by decide⟩ ⟨10, by decide⟩ (by decide)
  obtain ⟨r, rfl⟩ := u64_of_highConst_false hhigh
  have hall : ∀ t : Fin 16,
      (decorationObs 15 12 (BitVec.ofNat 64 t.val)).getLsbD 8 =
        (decorationObs 15 12 (BitVec.ofNat 64 t.val)).getLsbD 10 := by
    decide +kernel
  exact hne (hall r)

public theorem not_tier2WitnessProps_26629_0 : ¬ Tier2WitnessProps (decorationObs 26629 0) := by
  intro h
  obtain ⟨w, hhigh, hbit⟩ := h.highConst_flip false ⟨21, by decide⟩
  obtain ⟨r, rfl⟩ := u64_of_highConst_false hhigh
  have hall : ∀ t : Fin 16, (decorationObs 26629 0 (BitVec.ofNat 64 t.val)).getLsbD 21 = false := by
    decide +kernel
  rw [hall r] at hbit
  exact Bool.noConfusion hbit

lemma decSum_eq_pair_allOdd {x z w₁ w₂ : u64} {m : ℕ} (hm : m ≤ 59)
    (ha : ((decAB w₂).1 - (decAB w₁).1).setWidth (m + 1) = 0)
    (hb : ((decAB w₂).2 - (decAB w₁).2).setWidth (m + 1) = 0)
    {j : ℕ} (hjm : j ≤ m) :
    (decSum x z w₂).getLsbD j = (decSum x z w₁).getLsbD j := by
  have hm1 : m + 1 ≤ 64 := by omega
  have hdiff : (decSum x z w₂ - decSum x z w₁).setWidth (m + 1) = 0 := by
    have hrew : decSum x z w₂ - decSum x z w₁ =
        x * ((decAB w₂).1 - (decAB w₁).1) + z * ((decAB w₂).2 - (decAB w₁).2) := by
      dsimp only [decSum]
      grind
    rw [hrew, BitVec.setWidth_add _ _ hm1, BitVec.setWidth_mul _ _ hm1,
      BitVec.setWidth_mul _ _ hm1, ha, hb]
    simp
  exact getLsbD_eq_of_sub_setWidth_zero (by omega) hdiff hjm

def pairsJoint33 : Vector (u64 × u64 × Bool) 21 := #v[
  (0x6c0b537798a5dd21#64, 0x3b1b3b7e1a37992d#64, true),
  (0xb8e06ac5b587ede1#64, 0xfc7f3ce99783fa63#64, true),
  (0x11b5362aff32b660#64, 0x4c9bbf4ffab6476e#64, true),
  (0xa642ded9551d9a60#64, 0xef6ac3e94dafba01#64, true),
  (0x6e1dc405daf8ad79#64, 0x36ade7b5f665e751#64, true),
  (0x50920d4f7ed65af0#64, 0x638049f6aca2b1d9#64, false),
  (0x23fbb906ce3c9d89#64, 0x0797aa55a9f8702b#64, false),
  (0xd460cb27046f86cb#64, 0xd8fdef4ed67e6254#64, true),
  (0x6c977c67c19eeb14#64, 0x5bf5a67d6b887d8d#64, false),
  (0x979fd95f381879c6#64, 0xbb58a56991fc18f9#64, true),
  (0x4c534f595ef9598b#64, 0x75747e93aa7af2e5#64, true),
  (0x5e2e211cb8b89a12#64, 0x3cdc09d96dc87844#64, true),
  (0xde3a008f5fc937b9#64, 0xbe63ef4a6df86c8e#64, true),
  (0xf2d75fb8da75a8f9#64, 0xb09a7da1a92f1a13#64, true),
  (0x8ffb01da57b7d712#64, 0x81bdc26b3cbe2773#64, false),
  (0x33a573da77d79bd1#64, 0x1e9fd5bffed4bd2a#64, false),
  (0x1413e75ee61be5ea#64, 0x79e362c625b24774#64, true),
  (0x28d3caf7d6a3b7b4#64, 0x55798070bb291922#64, false),
  (0xa3f7a47434f958a0#64, 0xf3c107f73337c1cf#64, true),
  (0x5637e9943756364b#64, 0x4114bbaee80dad43#64, false),
  (0x226700aa0562e0cc#64, 0x461566f6252dacc6#64, false)
]

def checkPairJoint33 (p : u64 × u64 × Bool) : Bool :=
  let a₁ := (decAB p.1).1
  let a₂ := (decAB p.2.1).1
  let b₁ := (decAB p.1).2
  let b₂ := (decAB p.2.1).2
  if p.2.2 then (a₁ + a₂).setWidth 33 == 0#33 && (b₁ + b₂).setWidth 33 == 0#33
  else (a₂ - a₁).setWidth 33 == 0#33 && (b₂ - b₁).setWidth 33 == 0#33

lemma pairsJoint33_ok : ∀ idx : Fin 21, checkPairJoint33 pairsJoint33[idx] = true := by
  decide +kernel

lemma pairsJoint33_covers_ne :
    ∀ i k : Fin 64, 5 ≤ i.val → i.val ≤ 36 → 4 ≤ k.val →
      (List.finRange 21).any (fun idx =>
        let p := pairsJoint33[idx]
        ((p.1.getLsbD i.val ^^ p.2.1.getLsbD i.val) ^^
          (p.1.getLsbD k.val ^^ p.2.1.getLsbD k.val)) == !p.2.2) = true := by
  decide +kernel

lemma pairsJoint33_covers_and :
    ∀ i k : Fin 64, 5 ≤ i.val → i.val ≤ 36 → 4 ≤ k.val →
      (List.finRange 21).any (fun idx =>
        let p := pairsJoint33[idx]
        p.1.getLsbD k.val && p.2.1.getLsbD k.val &&
          ((p.1.getLsbD i.val ^^ p.2.1.getLsbD i.val) == !p.2.2)) = true := by
  decide +kernel

public theorem obs_ne_highBit_allOdd_le36 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i k : Fin 64) (hi : i.val ≤ 36) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (decorationObs x z w).getLsbD i.val = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_ne_highBit_of_lt5 hodd hi5 hk
  · have hcov := pairsJoint33_covers_ne i k (by omega) hi hk
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsJoint33_ok idx
    unfold checkPairJoint33 at hok
    dsimp only at hcond hok
    cases hneg : pairsJoint33[idx].2.2
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte] at hok hcond
      exact ne_highBit_of_decSum_eq (by omega)
        (decSum_eq_pair_allOdd (m := 32) (by omega) hok.1 hok.2 (by omega)) hcond
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact ne_highBit_of_decSum_flip (by omega)
        (decSum_neg_pair_allOdd (m := 32) (by omega) hodd hok.1 hok.2 (by omega) (by omega)) hcond

public theorem obs_not_ne_hiBit_allOdd_le36 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i k : Fin 64) (hi : i.val ≤ 36) (hk : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(decorationObs x z w).getLsbD i.val) = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_not_ne_hiBit_of_lt5 hodd hi5 hk
  · have hcov := pairsJoint33_covers_ne i k (by omega) hi (by omega)
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsJoint33_ok idx
    unfold checkPairJoint33 at hok
    dsimp only at hcond hok
    cases hneg : pairsJoint33[idx].2.2
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte] at hok hcond
      exact not_ne_hiBit_of_decSum_eq (by omega)
        (decSum_eq_pair_allOdd (m := 32) (by omega) hok.1 hok.2 (by omega)) hcond
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact not_ne_hiBit_of_decSum_flip (by omega)
        (decSum_neg_pair_allOdd (m := 32) (by omega) hodd hok.1 hok.2 (by omega) (by omega)) hcond

public theorem obs_and_ne_highBit_allOdd_le36 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i k : Fin 64) (hi : i.val ≤ 36) (hk : 4 ≤ k.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val && Y w) = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_and_ne_highBit_of_lt5 hodd hi5 hk Y
  · have hcov := pairsJoint33_covers_and i k (by omega) hi hk
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsJoint33_ok idx
    unfold checkPairJoint33 at hok
    dsimp only at hcond hok
    cases hneg : pairsJoint33[idx].2.2
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte] at hok hcond
      exact and_ne_highBit_of_decSum_eq (by omega) Y
        (decSum_eq_pair_allOdd (m := 32) (by omega) hok.1 hok.2 (by omega))
        hcond.1.1 hcond.1.2 hcond.2
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact and_ne_highBit_of_decSum_flip (by omega) Y
        (decSum_neg_pair_allOdd (m := 32) (by omega) hodd hok.1 hok.2 (by omega) (by omega))
        hcond.1.1 hcond.1.2 hcond.2

def diffPairsAllOdd : Vector (u64 × u64) 36 := #v[
  (0x0000000000040000#64, 0x0000000000060000#64),
  (0x0000000200000000#64, 0x0000000400000000#64),
  (0x0000000000000000#64, 0x0002000000000000#64),
  (0x0000000000000000#64, 0x0000000000080000#64),
  (0x0000000600000000#64, 0x0000001400000000#64),
  (0x0000000000000000#64, 0x0004000000000000#64),
  (0x0000000000120000#64, 0x0000000000200000#64),
  (0x0000000600000000#64, 0x0000000a00000000#64),
  (0x000e000000000000#64, 0x000f000000000000#64),
  (0x00000000000a0000#64, 0x00000000003e0000#64),
  (0x0000001200000000#64, 0x0000001800000000#64),
  (0x0007000000000000#64, 0x001b000000000000#64),
  (0x00000000000a0000#64, 0x0000000000100000#64),
  (0x0000000800000000#64, 0x0000003a00000000#64),
  (0x0011000000000000#64, 0x0012000000000000#64),
  (0x00000000008e0000#64, 0x00000000009c0000#64),
  (0x0000003400000000#64, 0x0000015200000000#64),
  (0x0015000000000000#64, 0x0049000000000000#64),
  (0x0000000000900000#64, 0x0000000000a80000#64),
  (0x0000004400000000#64, 0x0000007a00000000#64),
  (0x0076000000000000#64, 0x0095000000000000#64),
  (0x00000000007c0000#64, 0x0000000000be0000#64),
  (0x0000003400000000#64, 0x000000f600000000#64),
  (0x004c000000000000#64, 0x00d9000000000000#64),
  (0x0000000002f40000#64, 0x0000000003ca0000#64),
  (0x0000010800000000#64, 0x000003da00000000#64),
  (0x02da000000000000#64, 0x032a000000000000#64),
  (0x0000000002220000#64, 0x00000000035a0000#64),
  (0x0000021600000000#64, 0x0000027e00000000#64),
  (0x018c000000000000#64, 0x044b000000000000#64),
  (0x0000000001080000#64, 0x00000000063a0000#64),
  (0x00000ef600000000#64, 0x00000f6a00000000#64),
  (0x01bf000000000000#64, 0x0695000000000000#64),
  (0x0000000043d80000#64, 0x0000000047060000#64),
  (0x0000134800000000#64, 0x000022ae00000000#64),
  (0x10cc000000000000#64, 0x2364000000000000#64)
]

def checkDiffPair (idx : Fin 36) : Bool :=
  let m := idx.val / 3 + 1
  let p := diffPairsAllOdd[idx]
  (((decAB p.2).1 - (decAB p.1).1).setWidth (m + 1) == BitVec.twoPow (m + 1) m) &&
  (((decAB p.2).2 - (decAB p.1).2).setWidth (m + 1) == BitVec.twoPow (m + 1) m)

lemma diffPairsAllOdd_ok_0 :
    ∀ r : Fin 12, checkDiffPair ⟨r.val, by omega⟩ = true := by decide +kernel

lemma diffPairsAllOdd_ok_1 :
    ∀ r : Fin 12, checkDiffPair ⟨12 + r.val, by omega⟩ = true := by decide +kernel

lemma diffPairsAllOdd_ok_2 :
    ∀ r : Fin 12, checkDiffPair ⟨24 + r.val, by omega⟩ = true := by decide +kernel

lemma diffPairsAllOdd_ok (idx : Fin 36) :
    let m := idx.val / 3 + 1
    ((decAB diffPairsAllOdd[idx].2).1 - (decAB diffPairsAllOdd[idx].1).1).setWidth (m + 1) =
      BitVec.twoPow (m + 1) m ∧
    ((decAB diffPairsAllOdd[idx].2).2 - (decAB diffPairsAllOdd[idx].1).2).setWidth (m + 1) =
      BitVec.twoPow (m + 1) m := by
  have h : checkDiffPair idx = true := by
    by_cases h1 : idx.val < 12
    · exact diffPairsAllOdd_ok_0 ⟨idx.val, h1⟩
    · by_cases h2 : idx.val < 24
      · have := diffPairsAllOdd_ok_1 ⟨idx.val - 12, by omega⟩
        rwa [show (⟨12 + (idx.val - 12), _⟩ : Fin 36) = idx from Fin.ext (by simp; omega)] at this
      · have := diffPairsAllOdd_ok_2 ⟨idx.val - 24, by omega⟩
        rwa [show (⟨24 + (idx.val - 24), _⟩ : Fin 36) = idx from Fin.ext (by simp; omega)] at this
  simp only [checkDiffPair, Bool.and_eq_true, beq_iff_eq] at h
  exact h

lemma diffPairsAllOdd_low17_zero :
    ∀ (idx : Fin 36) (b : Fin 17),
      diffPairsAllOdd[idx].1.getLsbD b.val = false ∧
      diffPairsAllOdd[idx].2.getLsbD b.val = false := by
  decide +kernel

lemma diffPairsAllOdd_miss2 :
    ∀ (m0 : Fin 12) (a b : Fin 64),
      (List.finRange 3).any (fun w =>
        let p := diffPairsAllOdd[3 * m0.val + w.val]'(by omega)
        !(p.1.getLsbD a.val) && !(p.2.getLsbD a.val) &&
        !(p.1.getLsbD b.val) && !(p.2.getLsbD b.val)) = true := by
  decide +kernel

lemma diff_obs_pres_and_flip {x z : u64} (hodd : (x + z).getLsbD 0 = true)
    (j : Fin 64) (hj5 : 5 ≤ j.val) (hj16 : j.val ≤ 16) (a b : Fin 64) :
    ∃ w₁ w₂ : u64,
      (∀ t : Fin 64, t.val < j.val →
        (decorationObs x z w₂).getLsbD t.val = (decorationObs x z w₁).getLsbD t.val) ∧
      (decorationObs x z w₂).getLsbD j.val = !((decorationObs x z w₁).getLsbD j.val) ∧
      w₁.getLsbD a.val = false ∧ w₂.getLsbD a.val = false ∧
      w₁.getLsbD b.val = false ∧ w₂.getLsbD b.val = false := by
  let m0 : Fin 12 := ⟨j.val - 5, by omega⟩
  have hcov := diffPairsAllOdd_miss2 m0 a b
  rw [List.any_eq_true] at hcov
  obtain ⟨win, -, hbits⟩ := hcov
  let idx : Fin 36 := ⟨3 * m0.val + win.val, by omega⟩
  have hdiv : idx.val / 3 + 1 = j.val - 4 := by
    change (3 * (j.val - 5) + win.val) / 3 + 1 = j.val - 4
    have hw : win.val < 3 := win.isLt
    omega
  obtain ⟨ha, hb⟩ := diffPairsAllOdd_ok idx
  rw [hdiv] at ha hb
  obtain ⟨hpres, hflip⟩ := decSum_diff_pair_allOdd (x := x) (z := z) (m := j.val - 4)
    (by omega) hodd ha hb
  dsimp only at hbits
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbits
  refine ⟨diffPairsAllOdd[idx].1, diffPairsAllOdd[idx].2, ?_, ?_,
    hbits.1.1.1, hbits.1.1.2, hbits.1.2, hbits.2⟩
  · intro t ht
    have hlow := diffPairsAllOdd_low17_zero idx ⟨t.val, by omega⟩
    by_cases ht4 : t.val < 4
    · rw [decorationObs_getLsbD_lt4 x z _ t.val ht4, decorationObs_getLsbD_lt4 x z _ t.val ht4,
        hlow.1, hlow.2]
    · rw [decorationObs_getLsbD_ge4 x z _ t.val (by omega) t.isLt,
        decorationObs_getLsbD_ge4 x z _ t.val (by omega) t.isLt,
        hpres (t.val - 4) (by omega), hlow.1, hlow.2]
  · have hlow := diffPairsAllOdd_low17_zero idx ⟨j.val, by omega⟩
    rw [decorationObs_getLsbD_ge4 x z _ j.val (by omega) j.isLt,
      decorationObs_getLsbD_ge4 x z _ j.val (by omega) j.isLt, hflip, hlow.1, hlow.2,
      Bool.xor_false, Bool.xor_false]

public theorem obs_xor_obs_ne_highBit_allOdd_le16 (x z : u64) (hodd : (x + z).getLsbD 0 = true)
    (i j k : Fin 64) (hi : i.val ≤ 16) (hj : j.val ≤ 16) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val ^^ (decorationObs x z w).getLsbD j.val) =
      w.getLsbD k.val := by
  intro h
  by_cases hij : i = j
  · subst hij
    have hw := h (BitVec.twoPow 64 k.val)
    rw [Bool.xor_self, twoPow_getLsbD_fin k k, decide_eq_true rfl] at hw
    exact Bool.noConfusion hw
  · suffices hlt : ∀ a b : Fin 64, a.val < b.val → b.val ≤ 16 →
        ¬ ∀ w : u64, ((decorationObs x z w).getLsbD a.val ^^ (decorationObs x z w).getLsbD b.val) =
          w.getLsbD k.val by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h' | h'
      · exact hlt i j h' hj h
      · exact hlt j i h' hi (fun w => by rw [Bool.xor_comm]; exact h w)
    intro a b hab hb16 h'
    by_cases hb4 : b.val < 4
    · have hw := h' (BitVec.twoPow 64 k.val)
      rw [decorationObs_getLsbD_lt4 x z _ a.val (by omega),
        decorationObs_getLsbD_lt4 x z _ b.val hb4, twoPow_getLsbD_fin k a, twoPow_getLsbD_fin k b,
        twoPow_getLsbD_fin k k, decide_eq_false (by intro heq; subst heq; omega),
        decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl, Bool.xor_false] at hw
      exact Bool.noConfusion hw
    · by_cases hb5 : b.val = 4
      · have hw := h' 0#64
        rw [decorationObs_getLsbD_lt4 x z 0#64 a.val (by omega), BitVec.getLsbD_zero,
          hb5, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_zero,
          BitVec.getLsbD_zero] at hw
        exact Bool.noConfusion hw
      · obtain ⟨w₁, w₂, hpres, hflip, hk1, hk2, -, -⟩ :=
          diff_obs_pres_and_flip hodd b (by omega) hb16 k k
        have h1 := h' w₁
        have h2 := h' w₂
        rw [hk1] at h1
        rw [hpres a hab, hflip, hk2] at h2
        have hbool : ∀ p q : Bool, (p ^^ q) = false → (p ^^ !q) = false → False := by decide
        exact hbool _ _ h1 h2

public theorem obs_xor_obs_ne_xor_highSeedBits_allOdd_le16 (x z : u64)
    (hodd : (x + z).getLsbD 0 = true)
    (i₀ i₁ a b : Fin 64) (hi₀ : i₀.val ≤ 16) (hi₁ : i₁.val ≤ 16)
    (ha : 4 ≤ a.val) (_hb : 4 ≤ b.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i₀.val ^^ (decorationObs x z w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := by
  intro h
  by_cases hi : i₀ = i₁
  · subst hi
    have hw := h (BitVec.twoPow 64 a.val)
    rw [Bool.xor_self, twoPow_getLsbD_fin a a, twoPow_getLsbD_fin a b, decide_eq_true rfl,
      decide_eq_false hab, Bool.xor_false] at hw
    exact Bool.noConfusion hw
  · suffices hlt : ∀ p q : Fin 64, p.val < q.val → q.val ≤ 16 →
        ¬ ∀ w : u64, ((decorationObs x z w).getLsbD p.val ^^ (decorationObs x z w).getLsbD q.val) =
          (w.getLsbD a.val ^^ w.getLsbD b.val) by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h' | h'
      · exact hlt i₀ i₁ h' hi₁ h
      · exact hlt i₁ i₀ h' hi₀ (fun w => by rw [Bool.xor_comm]; exact h w)
    intro p q hpq hq16 h'
    by_cases hq4 : q.val < 4
    · have hw := h' (BitVec.twoPow 64 a.val)
      rw [decorationObs_getLsbD_lt4 x z _ p.val (by omega),
        decorationObs_getLsbD_lt4 x z _ q.val hq4, twoPow_getLsbD_fin a p, twoPow_getLsbD_fin a q,
        twoPow_getLsbD_fin a a, twoPow_getLsbD_fin a b,
        decide_eq_false (by intro heq; subst heq; omega),
        decide_eq_false (by intro heq; subst heq; omega),
        decide_eq_true rfl, decide_eq_false hab, Bool.xor_false, Bool.xor_false] at hw
      exact Bool.noConfusion hw
    · by_cases hq5 : q.val = 4
      · have hw := h' 0#64
        rw [decorationObs_getLsbD_lt4 x z 0#64 p.val (by omega), BitVec.getLsbD_zero,
          hq5, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_zero,
          BitVec.getLsbD_zero, BitVec.getLsbD_zero] at hw
        exact Bool.noConfusion hw
      · obtain ⟨w₁, w₂, hpres, hflip, ha1, ha2, hb1, hb2⟩ :=
          diff_obs_pres_and_flip hodd q (by omega) hq16 a b
        have h1 := h' w₁
        have h2 := h' w₂
        rw [ha1, hb1, Bool.xor_false] at h1
        rw [hpres p hpq, hflip, ha2, hb2, Bool.xor_false] at h2
        have hbool : ∀ u v : Bool, (u ^^ v) = false → (u ^^ !v) = false → False := by decide
        exact hbool _ _ h1 h2

public theorem obs_tripleXor_ne_highSeedBit_allOdd_le16 (x z : u64)
    (hodd : (x + z).getLsbD 0 = true)
    (l i j k : Fin 64) (hl : l.val ≤ 16) (hi : i.val ≤ 16) (hj : j.val ≤ 16) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, w.getLsbD k.val =
      ((decorationObs x z w).getLsbD l.val ^^
        ((decorationObs x z w).getLsbD i.val ^^ (decorationObs x z w).getLsbD j.val)) := by
  intro h
  by_cases hli : l = i
  · subst hli
    exact obs_ne_highBit_allOdd_le36 x z hodd j k (by omega) hk fun w => by
      have hw := h w
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at hw
      exact hw.symm
  · by_cases hlj : l = j
    · subst hlj
      exact obs_ne_highBit_allOdd_le36 x z hodd i k (by omega) hk fun w => by
        have hw := h w
        rw [Bool.xor_comm ((decorationObs x z w).getLsbD i.val), ← Bool.xor_assoc, Bool.xor_self,
          Bool.false_xor] at hw
        exact hw.symm
    · by_cases hij : i = j
      · subst hij
        exact obs_ne_highBit_allOdd_le36 x z hodd l k (by omega) hk fun w => by
          have hw := h w
          rw [Bool.xor_self, Bool.xor_false] at hw
          exact hw.symm
      · suffices hmax : ∀ a b c : Fin 64, a.val < c.val → b.val < c.val → c.val ≤ 16 →
            ¬ ∀ w : u64, w.getLsbD k.val =
              ((decorationObs x z w).getLsbD a.val ^^
                ((decorationObs x z w).getLsbD b.val ^^ (decorationObs x z w).getLsbD c.val)) by
          have hne_li := Fin.val_ne_of_ne hli
          have hne_lj := Fin.val_ne_of_ne hlj
          have hne_ij := Fin.val_ne_of_ne hij
          by_cases h1 : l.val < j.val ∧ i.val < j.val
          · exact hmax l i j h1.1 h1.2 hj h
          · by_cases h2 : l.val < i.val ∧ j.val < i.val
            · exact hmax l j i h2.1 h2.2 hi fun w => by
                rw [h w, Bool.xor_comm ((decorationObs x z w).getLsbD j.val)]
            · exact hmax i j l (by omega) (by omega) hl fun w => by
                rw [h w]
                have hbool : ∀ p q r : Bool, (p ^^ (q ^^ r)) = (q ^^ (r ^^ p)) := by decide
                exact hbool _ _ _
        intro a b c hac hbc hc16 h'
        by_cases hc4 : c.val < 4
        · have hw := h' (BitVec.twoPow 64 k.val)
          rw [decorationObs_getLsbD_lt4 x z _ a.val (by omega),
            decorationObs_getLsbD_lt4 x z _ b.val (by omega),
            decorationObs_getLsbD_lt4 x z _ c.val hc4, twoPow_getLsbD_fin k a,
            twoPow_getLsbD_fin k b, twoPow_getLsbD_fin k c, twoPow_getLsbD_fin k k,
            decide_eq_true rfl,
            decide_eq_false (by intro heq; subst heq; omega : k ≠ a),
            decide_eq_false (by intro heq; subst heq; omega : k ≠ b),
            decide_eq_false (by intro heq; subst heq; omega : k ≠ c)] at hw
          exact Bool.noConfusion hw
        · by_cases hc5 : c.val = 4
          · have hw := h' 0#64
            rw [decorationObs_getLsbD_lt4 x z 0#64 a.val (by omega),
              decorationObs_getLsbD_lt4 x z 0#64 b.val (by omega),
              hc5, (decorationObs_tier1_oddSum x z hodd).low_eq4, BitVec.getLsbD_zero,
              BitVec.getLsbD_zero, BitVec.getLsbD_zero, BitVec.getLsbD_zero] at hw
            exact Bool.noConfusion hw
          · obtain ⟨w₁, w₂, hpres, hflip, hk1, hk2, -, -⟩ :=
              diff_obs_pres_and_flip hodd c (by omega) hc16 k k
            have h1 := h' w₁
            have h2 := h' w₂
            rw [hk1] at h1
            rw [hk2, hpres a hac, hpres b hbc, hflip] at h2
            have hbool : ∀ p q r : Bool,
                false = (p ^^ (q ^^ r)) → false = (p ^^ (q ^^ !r)) → False := by decide
            exact hbool _ _ _ h1 h2

def pairsA60 : Vector (u64 × u64 × Bool) 27 := #v[
  (0x35c4ed2c3605e0b4#64, 0xa5c474a51e04e278#64, true),
  (0x5467af7ff87e2d15#64, 0xe2792f5f43622ebf#64, true),
  (0x0fe519189b3782a5#64, 0xc895935ab917b1ef#64, true),
  (0x75387b5481df1b3e#64, 0xce9c8f8ccabffb02#64, true),
  (0xa8da9abcf3ee6ed5#64, 0xc0c07c9803e573e1#64, true),
  (0xd8dfe59136cc4f42#64, 0xf912df68b506906d#64, false),
  (0xabec2dc8b56c874a#64, 0xe2597858b708684c#64, true),
  (0x57266e9ef878577f#64, 0x71b7d52648be84e2#64, false),
  (0x56def6cd4d7b6b6f#64, 0xec77c4e112ca2330#64, false),
  (0x1e53666f199affd6#64, 0x36a13b79d27bd817#64, false),
  (0x0fc2f083e98cd9b1#64, 0xf5dd918b45f3089a#64, false),
  (0x1fe4b8197727d369#64, 0xbea15469899d977d#64, false),
  (0x2cdf954364676610#64, 0xd4afdeb8e96e6cb1#64, true),
  (0xa1399579a9f2e921#64, 0xc5568cbf398d1c10#64, true),
  (0x49ca5f08eb1adf5f#64, 0x5aa53e0da6eb0741#64, true),
  (0x7078539b19effb8b#64, 0x912e35c0fdf18599#64, true),
  (0x2766063df466b098#64, 0x3273ce2b5dc45c72#64, true),
  (0x0205b0c2af427e7d#64, 0x17686ffc5844b44a#64, false),
  (0x4c7a3817413f2656#64, 0xefd85ba4681ae17f#64, false),
  (0x5c3bfa29f123e61e#64, 0x97c37377ab0be670#64, false),
  (0x4a71424adfb732ad#64, 0xa490cfa7c3997e5b#64, true),
  (0x61c0b01fed481063#64, 0x73a85d915b8c565d#64, true),
  (0x414ab1f6caa4c055#64, 0xfd082eb4b4ef2f10#64, false),
  (0xa39ab157097e0129#64, 0xe1c781f99cc09e2e#64, false),
  (0x36b77d2388d82cd2#64, 0x4496e373573e7249#64, true),
  (0xa018d528769150db#64, 0xa8cc5f230fff6ff2#64, false),
  (0x273eb58dfad6c871#64, 0xc4319a64f61fbd77#64, false)
]

def checkPairA60 (p : u64 × u64 × Bool) : Bool :=
  let a₁ := (decAB p.1).1
  let a₂ := (decAB p.2.1).1
  if p.2.2 then (a₁ + a₂).setWidth 60 == 0#60
  else (a₂ - a₁).setWidth 60 == 0#60

lemma pairsA60_ok_0 : ∀ r : Fin 14, checkPairA60 (pairsA60[r.val]'(by omega)) = true := by
  decide +kernel

lemma pairsA60_ok_1 : ∀ r : Fin 13, checkPairA60 (pairsA60[14 + r.val]'(by omega)) = true := by
  decide +kernel

lemma pairsA60_ok (idx : Fin 27) : checkPairA60 pairsA60[idx] = true := by
  by_cases h : idx.val < 14
  · exact pairsA60_ok_0 ⟨idx.val, h⟩
  · have := pairsA60_ok_1 ⟨idx.val - 14, by omega⟩
    simpa [show 14 + (idx.val - 14) = idx.val by omega] using this

lemma pairsA60_covers_ne :
    ∀ i k : Fin 64, 5 ≤ i.val → 4 ≤ k.val →
      (List.finRange 27).any (fun idx =>
        let p := pairsA60[idx]
        ((p.1.getLsbD i.val ^^ p.2.1.getLsbD i.val) ^^
          (p.1.getLsbD k.val ^^ p.2.1.getLsbD k.val)) == !p.2.2) = true := by
  decide +kernel

lemma pairsA60_covers_and :
    ∀ i k : Fin 64, 5 ≤ i.val → 4 ≤ k.val →
      (List.finRange 27).any (fun idx =>
        let p := pairsA60[idx]
        p.1.getLsbD k.val && p.2.1.getLsbD k.val &&
          ((p.1.getLsbD i.val ^^ p.2.1.getLsbD i.val) == !p.2.2)) = true := by
  decide +kernel

lemma oddSum_of_x_odd_z_dvd {x z : u64} (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0) :
    (x + z).getLsbD 0 = true := by
  have hz0 : z.toNat % 2 = 0 := by
    have h := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth] at h
    have h0 : z.toNat % 2 ^ 59 = 0 := by simpa using h
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self 2 (by decide)) (Nat.dvd_of_mod_eq_zero h0))
  rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at hx ⊢
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

public theorem obs_ne_highBit_allBits_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (i k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (decorationObs x z w).getLsbD i.val = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_ne_highBit_of_lt5 (oddSum_of_x_odd_z_dvd hx hz) hi5 hk
  · have hcov := pairsA60_covers_ne i k (by omega) hk
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsA60_ok idx
    unfold checkPairA60 at hok
    dsimp only at hcond hok
    cases hneg : pairsA60[idx].2.2
    · rw [hneg] at hok hcond
      simp only [beq_iff_eq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hok hcond
      exact ne_highBit_of_decSum_eq (by omega)
        (decSum_eq_pair_of_z_dvd (m := 59) le_rfl hz hok (by omega)) hcond
    · rw [hneg] at hok hcond
      simp only [beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact ne_highBit_of_decSum_flip (by omega)
        (decSum_neg_pair_of_z_dvd (m := 59) le_rfl hx hz hok (by omega) (by omega)) hcond

public theorem obs_not_ne_hiBit_allBits_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (i k : Fin 64) (hk : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(decorationObs x z w).getLsbD i.val) = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_not_ne_hiBit_of_lt5 (oddSum_of_x_odd_z_dvd hx hz) hi5 hk
  · have hcov := pairsA60_covers_ne i k (by omega) (by omega)
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsA60_ok idx
    unfold checkPairA60 at hok
    dsimp only at hcond hok
    cases hneg : pairsA60[idx].2.2
    · rw [hneg] at hok hcond
      simp only [beq_iff_eq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hok hcond
      exact not_ne_hiBit_of_decSum_eq (by omega)
        (decSum_eq_pair_of_z_dvd (m := 59) le_rfl hz hok (by omega)) hcond
    · rw [hneg] at hok hcond
      simp only [beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact not_ne_hiBit_of_decSum_flip (by omega)
        (decSum_neg_pair_of_z_dvd (m := 59) le_rfl hx hz hok (by omega) (by omega)) hcond

public theorem obs_and_ne_highBit_allBits_of_z_dvd (x z : u64)
    (hx : x.getLsbD 0 = true) (hz : z.setWidth 59 = 0)
    (i k : Fin 64) (hk : 4 ≤ k.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val && Y w) = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_and_ne_highBit_of_lt5 (oddSum_of_x_odd_z_dvd hx hz) hi5 hk Y
  · have hcov := pairsA60_covers_and i k (by omega) hk
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsA60_ok idx
    unfold checkPairA60 at hok
    dsimp only at hcond hok
    cases hneg : pairsA60[idx].2.2
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hok hcond
      exact and_ne_highBit_of_decSum_eq (by omega) Y
        (decSum_eq_pair_of_z_dvd (m := 59) le_rfl hz hok (by omega)) hcond.1.1 hcond.1.2 hcond.2
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact and_ne_highBit_of_decSum_flip (by omega) Y
        (decSum_neg_pair_of_z_dvd (m := 59) le_rfl hx hz hok (by omega) (by omega))
        hcond.1.1 hcond.1.2 hcond.2

public theorem obs_ne_highBit_oddX_zeroZ (x : u64) (hx : x.getLsbD 0 = true)
    (i k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (decorationObs x 0 w).getLsbD i.val = w.getLsbD k.val :=
  obs_ne_highBit_allBits_of_z_dvd x 0 hx (by decide) i k hk

public theorem obs_not_ne_hiBit_oddX_zeroZ (x : u64) (hx : x.getLsbD 0 = true)
    (i k : Fin 64) (hk : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(decorationObs x 0 w).getLsbD i.val) = w.getLsbD k.val :=
  obs_not_ne_hiBit_allBits_of_z_dvd x 0 hx (by decide) i k hk

public theorem obs_and_ne_highBit_oddX_zeroZ (x : u64) (hx : x.getLsbD 0 = true)
    (i k : Fin 64) (hk : 4 ≤ k.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((decorationObs x 0 w).getLsbD i.val && Y w) = w.getLsbD k.val :=
  obs_and_ne_highBit_allBits_of_z_dvd x 0 hx (by decide) i k hk Y

def pairsB60 : Vector (u64 × u64 × Bool) 28 := #v[
  (0x6ad7a337a9512568#64, 0xecc78b75a4166bc6#64, true),
  (0x5c76d07cb4df8cde#64, 0x9eaa75d7ae57de40#64, true),
  (0x1743a74b19a9ee50#64, 0x4fcb2e8f97646d6f#64, true),
  (0x249281a84287c32f#64, 0xd8b9c23a43bdd2fe#64, true),
  (0x4e35579befde771e#64, 0x985ca5d4c8e5527b#64, false),
  (0xbb686273e546ba93#64, 0xf051f128b44db6bc#64, true),
  (0x11558db51b5e2751#64, 0xb506e9afbd7e586e#64, true),
  (0x5b8bec4fe5638bf7#64, 0xd30e62c104b75927#64, true),
  (0xefe5005658c34901#64, 0xff07595a7b1fba1e#64, true),
  (0x57cdd3e00ba77330#64, 0xa26a5218376839d5#64, false),
  (0x3e917ffc41b2a2cd#64, 0xb0404f7cb5a7bcda#64, true),
  (0x15abacc16a34d8e7#64, 0xeff39d34fa728615#64, false),
  (0x6988813e1758f65b#64, 0x7619971e4c095cf6#64, true),
  (0xaf61b0db979cfd69#64, 0xdb8a99c7be153b2d#64, false),
  (0x17ba5f0ea42242b0#64, 0xbc38b9690cab7f0d#64, false),
  (0x65876f3fa0cfe771#64, 0xb9d3fa948c7de0b3#64, false),
  (0x11482ac120f5d311#64, 0x770c61a837bed7ec#64, true),
  (0x591ccd6f9bc91303#64, 0xd20c7559d79f048a#64, true),
  (0x2c8de3878d5cf0fc#64, 0xf7f5c70f20671abd#64, true),
  (0xb2dd63e0c443dce2#64, 0xb361c5be690ab6c6#64, false),
  (0x52575404f8c6cdc1#64, 0x5490e26bf2748d6a#64, true),
  (0x1bb33ade6af9d4cd#64, 0xee820d36f89ea989#64, true),
  (0xc6e08864c6f27e32#64, 0xc717d5ce026e7ead#64, false),
  (0x3331dea035e4c023#64, 0xd7a3bcdf9aea013f#64, false),
  (0x477a03f267d9c64c#64, 0xb25ac679bbe0cc54#64, true),
  (0x7e7c49d4b3e33baf#64, 0xb6209e2b1ef375bf#64, true),
  (0x7dc6377fe1f339fd#64, 0xdcaeb9b4ceb4cd1d#64, true),
  (0x64eb96971fc07d1d#64, 0xc9e0280d740c7e83#64, true)
]

def checkPairB60 (p : u64 × u64 × Bool) : Bool :=
  let b₁ := (decAB p.1).2
  let b₂ := (decAB p.2.1).2
  if p.2.2 then (b₁ + b₂).setWidth 60 == 0#60
  else (b₂ - b₁).setWidth 60 == 0#60

lemma pairsB60_ok_0 : ∀ r : Fin 14, checkPairB60 (pairsB60[r.val]'(by omega)) = true := by
  decide +kernel

lemma pairsB60_ok_1 : ∀ r : Fin 14, checkPairB60 (pairsB60[14 + r.val]'(by omega)) = true := by
  decide +kernel

lemma pairsB60_ok (idx : Fin 28) : checkPairB60 pairsB60[idx] = true := by
  by_cases h : idx.val < 14
  · exact pairsB60_ok_0 ⟨idx.val, h⟩
  · have := pairsB60_ok_1 ⟨idx.val - 14, by omega⟩
    simpa [show 14 + (idx.val - 14) = idx.val by omega] using this

lemma pairsB60_covers_ne :
    ∀ i k : Fin 64, 5 ≤ i.val → 4 ≤ k.val →
      (List.finRange 28).any (fun idx =>
        let p := pairsB60[idx]
        ((p.1.getLsbD i.val ^^ p.2.1.getLsbD i.val) ^^
          (p.1.getLsbD k.val ^^ p.2.1.getLsbD k.val)) == !p.2.2) = true := by
  decide +kernel

lemma pairsB60_covers_and :
    ∀ i k : Fin 64, 5 ≤ i.val → 4 ≤ k.val →
      (List.finRange 28).any (fun idx =>
        let p := pairsB60[idx]
        p.1.getLsbD k.val && p.2.1.getLsbD k.val &&
          ((p.1.getLsbD i.val ^^ p.2.1.getLsbD i.val) == !p.2.2)) = true := by
  decide +kernel

lemma oddSum_of_z_odd_x_dvd {x z : u64} (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0) :
    (x + z).getLsbD 0 = true := by
  have hx0 : x.toNat % 2 = 0 := by
    have h := congrArg BitVec.toNat hx
    rw [BitVec.toNat_setWidth] at h
    have h0 : x.toNat % 2 ^ 59 = 0 := by simpa using h
    exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self 2 (by decide)) (Nat.dvd_of_mod_eq_zero h0))
  rw [getLsbD_zero_eq_mod2, decide_eq_true_eq] at hz ⊢
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

public theorem obs_ne_highBit_allBits_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (i k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (decorationObs x z w).getLsbD i.val = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_ne_highBit_of_lt5 (oddSum_of_z_odd_x_dvd hz hx) hi5 hk
  · have hcov := pairsB60_covers_ne i k (by omega) hk
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsB60_ok idx
    unfold checkPairB60 at hok
    dsimp only at hcond hok
    cases hneg : pairsB60[idx].2.2
    · rw [hneg] at hok hcond
      simp only [beq_iff_eq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hok hcond
      exact ne_highBit_of_decSum_eq (by omega)
        (decSum_eq_pair_of_x_dvd (m := 59) le_rfl hx hok (by omega)) hcond
    · rw [hneg] at hok hcond
      simp only [beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact ne_highBit_of_decSum_flip (by omega)
        (decSum_neg_pair_of_x_dvd (m := 59) le_rfl hz hx hok (by omega) (by omega)) hcond

public theorem obs_not_ne_hiBit_allBits_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (i k : Fin 64) (hk : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(decorationObs x z w).getLsbD i.val) = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_not_ne_hiBit_of_lt5 (oddSum_of_z_odd_x_dvd hz hx) hi5 hk
  · have hcov := pairsB60_covers_ne i k (by omega) (by omega)
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsB60_ok idx
    unfold checkPairB60 at hok
    dsimp only at hcond hok
    cases hneg : pairsB60[idx].2.2
    · rw [hneg] at hok hcond
      simp only [beq_iff_eq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hok hcond
      exact not_ne_hiBit_of_decSum_eq (by omega)
        (decSum_eq_pair_of_x_dvd (m := 59) le_rfl hx hok (by omega)) hcond
    · rw [hneg] at hok hcond
      simp only [beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact not_ne_hiBit_of_decSum_flip (by omega)
        (decSum_neg_pair_of_x_dvd (m := 59) le_rfl hz hx hok (by omega) (by omega)) hcond

public theorem obs_and_ne_highBit_allBits_of_x_dvd (x z : u64)
    (hz : z.getLsbD 0 = true) (hx : x.setWidth 59 = 0)
    (i k : Fin 64) (hk : 4 ≤ k.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((decorationObs x z w).getLsbD i.val && Y w) = w.getLsbD k.val := by
  by_cases hi5 : i.val < 5
  · exact obs_and_ne_highBit_of_lt5 (oddSum_of_z_odd_x_dvd hz hx) hi5 hk Y
  · have hcov := pairsB60_covers_and i k (by omega) hk
    rw [List.any_eq_true] at hcov
    obtain ⟨idx, -, hcond⟩ := hcov
    have hok := pairsB60_ok idx
    unfold checkPairB60 at hok
    dsimp only at hcond hok
    cases hneg : pairsB60[idx].2.2
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hok hcond
      exact and_ne_highBit_of_decSum_eq (by omega) Y
        (decSum_eq_pair_of_x_dvd (m := 59) le_rfl hx hok (by omega)) hcond.1.1 hcond.1.2 hcond.2
    · rw [hneg] at hok hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, ↓reduceIte] at hok hcond
      exact and_ne_highBit_of_decSum_flip (by omega) Y
        (decSum_neg_pair_of_x_dvd (m := 59) le_rfl hz hx hok (by omega) (by omega))
        hcond.1.1 hcond.1.2 hcond.2

public theorem obs_ne_highBit_zeroX_oddZ (z : u64) (hz : z.getLsbD 0 = true)
    (i k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (decorationObs 0 z w).getLsbD i.val = w.getLsbD k.val :=
  obs_ne_highBit_allBits_of_x_dvd 0 z hz (by decide) i k hk

public theorem obs_not_ne_hiBit_zeroX_oddZ (z : u64) (hz : z.getLsbD 0 = true)
    (i k : Fin 64) (hk : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(decorationObs 0 z w).getLsbD i.val) = w.getLsbD k.val :=
  obs_not_ne_hiBit_allBits_of_x_dvd 0 z hz (by decide) i k hk

public theorem obs_and_ne_highBit_zeroX_oddZ (z : u64) (hz : z.getLsbD 0 = true)
    (i k : Fin 64) (hk : 4 ≤ k.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((decorationObs 0 z w).getLsbD i.val && Y w) = w.getLsbD k.val :=
  obs_and_ne_highBit_allBits_of_x_dvd 0 z hz (by decide) i k hk Y
