module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import all Minecraft.Computability.Unranker
import all Minecraft.Reference

public theorem exists_eps_of_lt_rpow {x t : ℝ} (hx : 0 < x) (hxt : x < 2 ^ t) :
    ∃ ε : ℝ, 0 < ε ∧ x = 2 ^ (t - ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨t - Real.log x / Real.log 2, ?_, ?_⟩
  · have h := Real.log_lt_log hx hxt
    rw [Real.log_rpow two_pos] at h
    rwa [sub_pos, div_lt_iff₀ hlog2]
  · rw [sub_sub_cancel, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hlog2.ne',
      Real.exp_log hx]

theorem exists_lutTable {w : ℕ} (F : (Fin w → Bool) → Bool) :
    ∃ T : BitVec (2 ^ w), ∀ y : Fin w → Bool, T.getLsbD (bitsToNat y) = F y := by
  refine ⟨bvOfFn fun r : Fin (2 ^ w) => F fun a => r.val.testBit a, fun y => ?_⟩
  have hlt : bitsToNat y < 2 ^ w := Nat.lt_pow_two_of_testBit _ fun i hi => by
    simp [testBit_bitsToNat, show ¬i < w by omega]
  rw [getLsbD_bvOfFn]
  simp only [hlt, ↓reduceDIte]
  congr 1
  funext a
  simp [testBit_bitsToNat]

theorem lutCost_add_three_le {w : ℕ} (t : BitVec (2 ^ w)) : lutCost t + 3 ≤ 2 ^ (w + 2) := by
  induction w with
  | zero => simp [lutCost.eq_1]
  | succ w ih =>
    have hpow : 2 ^ (w + 1 + 2) = 2 * 2 ^ (w + 2) := by ring
    rw [lutCost.eq_2, hpow]
    split_ifs <;> grind

theorem cost_lutLayer_one {n w : ℕ} (sel : Fin w → Fin n) (T : BitVec (2 ^ w)) :
    (lutLayer sel 1 fun _ => T).program.cost affineLUTCost = lutCost T := by
  rw [lutLayer, Cslib.Circuits.Circuit.cost_append, lutLayer,
    Cslib.Circuits.Circuit.cost_wiring, Nat.zero_add]
  exact Nat.zero_add (lutCost T)

theorem exists_lutCircuit {n w : ℕ} (k : ℕ) (sel : Fin k → Fin w → Fin n)
    (F : Fin k → (Fin w → Bool) → Bool) :
    ∃ c : LUTCircuit n k,
      (∀ (x : Fin n → Bool) (j : Fin k), c.eval affineLUTInterp x j = F j (x ∘ sel j)) ∧
      c.program.cost affineLUTCost ≤ k * 2 ^ (w + 2) := by
  induction k with
  | zero =>
    exact ⟨Cslib.Circuits.Circuit.wiring _ Fin.elim0, fun _ j => j.elim0,
      by rw [Cslib.Circuits.Circuit.cost_wiring]; omega⟩
  | succ k ih =>
    obtain ⟨c, hc, hcost⟩ := ih (fun j => sel j.castSucc) (fun j => F j.castSucc)
    obtain ⟨T, hT⟩ := exists_lutTable (F (Fin.last k))
    refine ⟨c.append (lutLayer (sel (Fin.last k)) 1 fun _ => T), fun x j => ?_, ?_⟩
    · rw [Cslib.Circuits.Circuit.eval_append]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [show Fin.last k = Fin.natAdd k (0 : Fin 1) from rfl, Fin.append_right, eval_lutLayer]
        exact hT _
      · rw [show i.castSucc = Fin.castAdd 1 i from rfl, Fin.append_left]
        exact hc x i
    · rw [Cslib.Circuits.Circuit.cost_append, cost_lutLayer_one, Nat.add_mul, one_mul]
      have := lutCost_add_three_le T
      omega

def hTab (i : ℕ) : ℕ :=
  [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4, 14, 2, 12, 8, 4, 18, 16, 10, 2, 2,
   28, 0, 2, 0, 0, 2].getD i 0

def rngPair (world : u64) : u64 × u64 :=
  (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)).run' (xSetSeed world)

theorem decorationSeed_eq_rngPair (world chunkX chunkZ : u64) :
    decorationSeed world chunkX chunkZ =
      (16 * chunkX * (rngPair world).1 + 16 * chunkZ * (rngPair world).2) ^^^ world :=
  rfl

theorem hTab_even_le (i : ℕ) (hi : i < 32) : hTab i % 2 = 0 ∧ hTab i ≤ 28 := by
  interval_cases i <;> decide

theorem rngPair_mod_four (i : ℕ) (hi : i < 32) :
    (rngPair (BitVec.ofNat 64 (i + 32 * hTab i))).1.toNat % 4 =
        (rngPair (BitVec.ofNat 64 (i + 32 * (hTab i + 1)))).1.toNat % 4 ∧
      (rngPair (BitVec.ofNat 64 (i + 32 * hTab i))).2.toNat % 4 =
        (rngPair (BitVec.ofNat 64 (i + 32 * (hTab i + 1)))).2.toNat % 4 := by
  interval_cases i <;> decide

theorem testBit_add_32_mul {L : ℕ} (G : ℕ) (hL : L < 32) (k : ℕ) :
    (L + 32 * G).testBit k = if k < 5 then L.testBit k else G.testBit (k - 5) := by
  rw [Nat.add_comm, show (32 : ℕ) = 2 ^ 5 by norm_num]
  exact Nat.testBit_two_pow_mul_add G (lt_of_lt_of_eq hL (by norm_num)) k

theorem getLsbD_five_ofNat_add_mul (i h : ℕ) (hi : i < 32) :
    (BitVec.ofNat 64 (i + 32 * h)).getLsbD 5 = decide (h % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, testBit_add_32_mul h hi, ← Nat.testBit_zero]
  simp

theorem getLsbD_five_eq_of_mod_64 {x y : u64} (h : x.toNat % 64 = y.toNat % 64) :
    x.getLsbD 5 = y.getLsbD 5 := by
  have e (n : ℕ) : (n % 2 ^ 6).testBit 5 = n.testBit 5 := by
    rw [Nat.testBit_mod_two_pow]
    simp
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, ← e x.toNat, ← e y.toNat]
  exact congrArg (Nat.testBit · 5) h

theorem sixteen_mul_mul_mod_64 (c : u64) {a a' : u64} (h : a.toNat % 4 = a'.toNat % 4) :
    (16 * c * a).toNat % 64 = (16 * c * a').toNat % 64 := by
  obtain ⟨q, hq⟩ : 16 ∣ (16 * c).toNat := by
    rw [BitVec.toNat_mul]
    exact (Nat.dvd_mod_iff (by norm_num)).2 (Dvd.dvd.mul_right (by simp) _)
  rw [BitVec.toNat_mul (16 * c) a, BitVec.toNat_mul (16 * c) a', hq,
    Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 64), Nat.mul_assoc, Nat.mul_assoc]
  exact (Nat.ModEq.mul_left q h).mul_left' 16

theorem multiplierSum_getLsbD_five (chunkX chunkZ : u64) {a b a' b' : u64}
    (ha : a.toNat % 4 = a'.toNat % 4) (hb : b.toNat % 4 = b'.toNat % 4) :
    (16 * chunkX * a + 16 * chunkZ * b).getLsbD 5 =
      (16 * chunkX * a' + 16 * chunkZ * b').getLsbD 5 := by
  apply getLsbD_five_eq_of_mod_64
  rw [BitVec.toNat_add, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 64),
    Nat.add_mod, sixteen_mul_mul_mod_64 chunkX ha, sixteen_mul_mul_mod_64 chunkZ hb,
    ← Nat.add_mod]

theorem pair_getLsbD_five_ne (chunkX chunkZ : u64) (i : ℕ) (hi : i < 32) :
    (decorationSeed (BitVec.ofNat 64 (i + 32 * hTab i)) chunkX chunkZ).getLsbD 5 ≠
      (decorationSeed (BitVec.ofNat 64 (i + 32 * (hTab i + 1))) chunkX chunkZ).getLsbD 5 := by
  obtain ⟨ha, hb⟩ := rngPair_mod_four i hi
  have heven := (hTab_even_le i hi).1
  rw [decorationSeed_eq_rngPair, decorationSeed_eq_rngPair, BitVec.getLsbD_xor,
    BitVec.getLsbD_xor, multiplierSum_getLsbD_five chunkX chunkZ ha hb,
    getLsbD_five_ofNat_add_mul _ _ hi, getLsbD_five_ofNat_add_mul _ _ hi]
  simp only [ne_eq, Bool.xor_right_inj, decide_eq_decide]
  omega

def missOf (chunkX chunkZ : u64) (L : ℕ) (b5 : Bool) : ℕ :=
  hTab L +
    if (decorationSeed (BitVec.ofNat 64 (L + 32 * hTab L)) chunkX chunkZ).getLsbD 5 = b5
    then 1 else 0

def missing (chunkX chunkZ o : u64) : ℕ :=
  missOf chunkX chunkZ ((o ^^^ (16 * chunkX + 16 * chunkZ)).toNat % 32) (o.getLsbD 5)

theorem decorationSeed_xor_mask_mod_32 (chunkX chunkZ w : u64) :
    (decorationSeed w chunkX chunkZ ^^^ (16 * chunkX + 16 * chunkZ)).toNat % 32 =
      w.toNat % 32 :=
  decorationSeed_xor_mask_toNat_mod (k := 0) w chunkX chunkZ (Nat.one_dvd _) (Nat.one_dvd _)

theorem ofNat_mod_add_div (w : u64) :
    BitVec.ofNat 64 (w.toNat % 32 + 32 * (w.toNat / 32)) = w := by
  rw [Nat.mod_add_div, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem high_ne_missing (chunkX chunkZ w : u64) :
    w.toNat / 32 ≠ missing chunkX chunkZ (decorationSeed w chunkX chunkZ) := by
  intro hw
  have hpair := pair_getLsbD_five_ne chunkX chunkZ (w.toNat % 32) (Nat.mod_lt _ (by norm_num))
  rw [missing, decorationSeed_xor_mask_mod_32, missOf] at hw
  split_ifs at hw with hb
  · apply hpair
    rw [hb, ← hw, ofNat_mod_add_div]
  · apply hb
    rw [Nat.add_zero] at hw
    rw [← hw, ofNat_mod_add_div]

theorem xor_xor_lt_of_ne {n x m : ℕ} (hx : x < 2 ^ n) (hm : m < 2 ^ n) (hne : x ≠ m) :
    x ^^^ (m ^^^ (2 ^ n - 1)) < 2 ^ n - 1 := by
  have hlt : x ^^^ (m ^^^ (2 ^ n - 1)) < 2 ^ n :=
    Nat.xor_lt_two_pow hx (Nat.xor_lt_two_pow hm (Nat.sub_lt (Nat.two_pow_pos n) one_pos))
  refine lt_of_le_of_ne (by omega) fun heq => hne ?_
  calc x = x ^^^ (m ^^^ (2 ^ n - 1)) ^^^ (m ^^^ (2 ^ n - 1)) := by
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = (2 ^ n - 1) ^^^ (m ^^^ (2 ^ n - 1)) := by rw [heq]
    _ = m := by
        rw [← Nat.xor_assoc, Nat.xor_comm (2 ^ n - 1) m, Nat.xor_assoc, Nat.xor_self,
          Nat.xor_zero]

theorem missing_lt (chunkX chunkZ o : u64) : missing chunkX chunkZ o < 2 ^ 59 := by
  have h28 := (hTab_even_le _ (Nat.mod_lt (o ^^^ (16 * chunkX + 16 * chunkZ)).toNat
    (by norm_num : 32 > 0))).2
  rw [missing, missOf]
  split_ifs <;> omega

theorem witness_lt (chunkX chunkZ w : u64) :
    w.toNat / 32 ^^^ (missing chunkX chunkZ (decorationSeed w chunkX chunkZ) ^^^ (2 ^ 59 - 1)) <
      2 ^ 59 - 1 :=
  xor_xor_lt_of_ne (by have := w.isLt; omega) (missing_lt ..) (high_ne_missing chunkX chunkZ w)

def lowOf (chunkX chunkZ : u64) (y : Fin 7 → Bool) : ℕ :=
  bitsToNat fun a : Fin 5 => y (Fin.castLE (by omega) a) ^^ (16 * chunkX + 16 * chunkZ).getLsbD a

def outBit (chunkX chunkZ : u64) (k : ℕ) (y : Fin 7 → Bool) : Bool :=
  if h : k < 5 then y ⟨k, by omega⟩ ^^ (16 * chunkX + 16 * chunkZ).getLsbD k
  else y 6 ^^ !(missOf chunkX chunkZ (lowOf chunkX chunkZ y) (y 5)).testBit (k - 5)

def inBits (o : u64) (g k : ℕ) : Fin 7 → Bool :=
  fun a => if a.val < 6 then o.getLsbD a.val else g.testBit (k - 5)

def decode (chunkX chunkZ o : u64) (g : Fin (2 ^ 59 - 1)) : u64 :=
  bvOfFn fun k : Fin 64 => outBit chunkX chunkZ k.val (inBits o g.val k.val)

theorem decode_eq (chunkX chunkZ o : u64) (g : Fin (2 ^ 59 - 1)) :
    decode chunkX chunkZ o g =
      BitVec.ofNat 64 ((o ^^^ (16 * chunkX + 16 * chunkZ)).toNat % 32 +
        32 * (g.val ^^^ (missing chunkX chunkZ o ^^^ (2 ^ 59 - 1)))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [decode, getLsbD_bvOfFn, BitVec.getLsbD_ofNat,
    testBit_add_32_mul _ (Nat.mod_lt _ (by norm_num))]
  simp only [hk, ↓reduceDIte, decide_true, Bool.true_and, outBit]
  by_cases h5 : k < 5
  · simp only [h5, ↓reduceDIte, ↓reduceIte, inBits, show k < 6 by omega]
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, BitVec.testBit_toNat,
      BitVec.getLsbD_xor]
    simp [h5]
  · simp only [h5, ↓reduceDIte, ↓reduceIte]
    have h59 : k - 5 < 59 := by omega
    have hlow : lowOf chunkX chunkZ (inBits o g k) =
        (o ^^^ (16 * chunkX + 16 * chunkZ)).toNat % 32 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [lowOf, testBit_bitsToNat, show (32 : ℕ) = 2 ^ 5 by norm_num,
        Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_xor]
      by_cases hi : i < 5
      · simp [hi, inBits, show i < 6 by omega]
      · simp [hi]
    rw [hlow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp [inBits, missing, h59]



theorem decode_witness (chunkX chunkZ w : u64) (g : Fin (2 ^ 59 - 1))
    (hg : g.val = w.toNat / 32 ^^^
      (missing chunkX chunkZ (decorationSeed w chunkX chunkZ) ^^^ (2 ^ 59 - 1))) :
    decode chunkX chunkZ (decorationSeed w chunkX chunkZ) g = w := by
  rw [decode_eq, hg, decorationSeed_xor_mask_mod_32, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
    ofNat_mod_add_div]

theorem digitWidth_two_pow_59_sub_one : digitWidth [2 ^ 59 - 1] = 59 := by
  have h1 : Nat.clog 2 (2 ^ 59 - 1) ≤ 59 := (Nat.clog_le_iff_le_pow one_lt_two).2 (by norm_num)
  have h2 : 58 < Nat.clog 2 (2 ^ 59 - 1) := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by norm_num)
  simp only [digitWidth]
  omega

def lutInputs (k : Fin 64) (a : Fin 7) : Fin (64 + digitWidth [2 ^ 59 - 1]) :=
  if a.val < 6 then Fin.castAdd _ ⟨a.val, by omega⟩
  else Fin.natAdd 64 ⟨k.val - 5, by rw [digitWidth_two_pow_59_sub_one]; omega⟩

theorem inputWires_comp_lutInputs (o : u64) (g : Fin [2 ^ 59 - 1].prod) (k : Fin 64) :
    inputWires [2 ^ 59 - 1] o g ∘ lutInputs k = inBits o g.val k.val := by
  funext a
  by_cases ha : a.val < 6
  · simp only [Function.comp_apply, lutInputs, ha, ↓reduceIte, inBits]
    exact Fin.append_left _ _ _
  · simp only [Function.comp_apply, lutInputs, ha, ↓reduceIte, inBits]
    rw [inputWires_natAdd, digitBits_singleton]

theorem decode_concreteUFast (chunkX chunkZ : u64) :
    ConcreteUFast u64 65536 (2 ^ 59 - 1) 64 (decode chunkX chunkZ) := by
  obtain ⟨c, hc, hcost⟩ := exists_lutCircuit 64 lutInputs fun k => outBit chunkX chunkZ k.val
  refine ⟨[2 ^ 59 - 1], by simp, ⟨c⟩, ?_, fun o g => ?_⟩
  · show c.program.cost affineLUTCost ≤ 65536
    omega
  · show bvOfFn (c.eval affineLUTInterp (inputWires [2 ^ 59 - 1] o g)) = _
    rw [decode]
    congr 1
    funext k
    rw [hc, inputWires_comp_lutInputs]
    rfl

public def decorationAlmostInversion (chunkX chunkZ : u64) :
    GuessInversion (decorationObs chunkX chunkZ) (Fin (2 ^ 59 - 1)) where
  reconstruct := decode chunkX chunkZ
  witness w := ⟨_, witness_lt chunkX chunkZ w⟩
  complete w := decode_witness chunkX chunkZ w _ rfl

public theorem decorationAlmostInversion_concreteUFast (chunkX chunkZ : u64) :
    ConcreteUFast u64 65536 (2 ^ 59 - 1) 64 (decorationAlmostInversion chunkX chunkZ).reconstruct :=
  decode_concreteUFast chunkX chunkZ
