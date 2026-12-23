module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Unranker
import Minecraft.Reference
import Mathlib.Analysis.SpecialFunctions.Log.Base

/--
Reconstruct a candidate 64-bit world seed from the observed `decorationSeed` `o`
and a 59-bit guess `g`:
- bits `0..4` come directly from `o ^^^ (16 * chunkX + 16 * chunkZ)`
- bits `5..63` come from the guess `g`
-/
@[expose] public def decorationCandidate (chunkX chunkZ : u64) (o : u64) (g : Nat) : u64 :=
  let mask := (16 : u64) * chunkX + (16 : u64) * chunkZ
  bvOfFn fun j : Fin 64 =>
    if j.val < 5 then (o ^^^ mask).getLsbD j.val else g.testBit (j.val - 5)

theorem decorationCandidate_getLsbD (chunkX chunkZ o : u64) (g j : Nat) (hj : j < 64) :
    (decorationCandidate chunkX chunkZ o g).getLsbD j =
      if j < 5 then (o ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).getLsbD j
      else g.testBit (j - 5) := by
  rw [decorationCandidate, getLsbD_bvOfFn]
  simp [hj]

public theorem decorationCandidate_world (world chunkX chunkZ : u64) :
    decorationCandidate chunkX chunkZ (decorationSeed world chunkX chunkZ) (world.toNat / 32) =
      world := by
  have hlow := decorationSeed_xor_mask_setWidth world chunkX chunkZ (k := 0) (one_dvd _) (one_dvd _)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [decorationCandidate_getLsbD _ _ _ _ j hj]
  by_cases hlow5 : j < 5
  · simp only [hlow5, ↓reduceIte]
    have hbit := congrArg (fun v => v.getLsbD j) hlow
    simpa [BitVec.getLsbD_setWidth, hlow5] using hbit
  · simp only [hlow5, ↓reduceIte]
    rw [← BitVec.testBit_toNat, show (32 : Nat) = 2 ^ 5 by norm_num,
      ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    congr 1
    omega

@[expose] public def decorationInversion (chunkX chunkZ : u64) :
    GuessInversion (decorationObs chunkX chunkZ) (Fin (2 ^ 59)) where
  reconstruct o g := decorationCandidate chunkX chunkZ o g.val
  witness x := ⟨x.toNat / 32, by have := x.isLt; omega⟩
  complete x := decorationCandidate_world x chunkX chunkZ

/-- Bits `0..3` of `16 * chunkX + 16 * chunkZ` are zero because both terms are multiples of 16. -/
lemma mask_getLsbD_lt_four (chunkX chunkZ : u64) (j : Nat) (hj : j < 4) :
    ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j = false := by
  have hmod : ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 2 ^ 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul]
    norm_num
  have hbit := congrArg (Nat.testBit · j) hmod
  rw [Nat.testBit_mod_two_pow] at hbit
  rw [← BitVec.testBit_toNat]
  simpa [hj] using hbit

theorem digitWidth_two_pow_59 : digitWidth [2 ^ 59] = 59 := by
  simp [digitWidth, Nat.clog_pow, -Nat.reducePow]

def decorationBitWire (j : Fin 64) : Fin (64 + digitWidth [2 ^ 59]) :=
  if j.val < 5 then Fin.castAdd _ j
  else Fin.natAdd 64 ⟨j.val - 5, by rw [digitWidth_two_pow_59]; omega⟩

def decorationWiring : LUTCircuit (64 + digitWidth [2 ^ 59]) 64 :=
  Cslib.Circuits.Circuit.wiring _ decorationBitWire

theorem decorationWiring_eval (o : u64) (g : Fin [2 ^ 59].prod) (i : Fin 64) :
    decorationWiring.eval affineLUTInterp (inputWires [2 ^ 59] o g) i =
      if i.val < 5 then o.getLsbD i.val else g.val.testBit (i.val - 5) := by
  rw [decorationWiring, Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply]
  by_cases hlow : i.val < 5
  · simp only [decorationBitWire, hlow, ↓reduceIte, inputWires_castAdd]
    rfl
  · simp only [decorationBitWire, hlow, ↓reduceIte]
    rw [inputWires_natAdd, digitBits_singleton]

public theorem decorationCandidate_concreteUFast (chunkX chunkZ : u64) :
    ConcreteUFast u64 65536 (2 ^ 59) 64
      (fun o (g : Fin (2 ^ 59)) => decorationCandidate chunkX chunkZ o g.val) := by
  let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
  refine ⟨[2 ^ 59], by simp, ⟨(xorConstInto (mask.getLsbD 4) (4 : Fin 64)).comp decorationWiring⟩,
    ?_, fun o g => ?_⟩
  · show ((xorConstInto (mask.getLsbD 4) (4 : Fin 64)).comp decorationWiring).program.cost
      affineLUTCost ≤ 65536
    rw [Cslib.Circuits.Circuit.cost_comp, decorationWiring, Cslib.Circuits.Circuit.cost_wiring,
      cost_xorConstInto]
    omega
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hj, ↓reduceDIte, Fin.val_cast,
      Cslib.Circuits.Circuit.eval_comp, eval_xorConstInto, Function.update_apply]
    rw [decorationCandidate_getLsbD _ _ _ _ j hj]
    by_cases hj4 : j = 4
    · subst hj4
      rw [decorationWiring_eval]
      simp [mask, Bool.xor_comm]
    · have hi4 : (⟨j, hj⟩ : Fin 64) ≠ 4 := fun h => hj4 (congrArg Fin.val h)
      simp only [hi4, ↓reduceIte, decorationWiring_eval]
      by_cases hlow : j < 5
      · simp only [hlow, ↓reduceIte, BitVec.getLsbD_xor,
          mask_getLsbD_lt_four chunkX chunkZ j (by omega), Bool.xor_false]
      · simp only [hlow, ↓reduceIte]

public theorem exists_eps_of_lt_rpow {x t : ℝ} (hx : 0 < x) (hxt : x < 2 ^ t) :
    ∃ ε : ℝ, 0 < ε ∧ x = 2 ^ (t - ε) := by
  refine ⟨t - Real.logb 2 x, sub_pos.mpr ?_, ?_⟩
  · exact (Real.logb_lt_iff_lt_rpow (b := 2) one_lt_two hx).2 hxt
  · rw [sub_sub_cancel, Real.rpow_logb (b := 2) two_pos (by norm_num) hx]

/-- The lookup table whose entry for input bits `y` is `F y`. -/
def lutTableOf {w : ℕ} (F : (Fin w → Bool) → Bool) : BitVec (2 ^ w) :=
  bvOfFn fun r : Fin (2 ^ w) => F fun a => r.val.testBit a.val

theorem getLsbD_lutTableOf {w : ℕ} (F : (Fin w → Bool) → Bool) (y : Fin w → Bool) :
    (lutTableOf F).getLsbD (bitsToNat y) = F y := by
  rw [lutTableOf, getLsbD_bvOfFn]
  simp only [bitsToNat_lt y, ↓reduceDIte]
  congr 1
  funext a
  simp [testBit_bitsToNat]

/-- Odd multipliers `(a, b)` computed from `worldSeed` before the chunk mix. -/
def decorationMultipliers (worldSeed : u64) : u64 × u64 :=
  (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)).run' (xSetSeed worldSeed)

theorem decorationSeed_eq_multipliers (world chunkX chunkZ : u64) :
    decorationSeed world chunkX chunkZ =
      (16 * chunkX * (decorationMultipliers world).1 +
        16 * chunkZ * (decorationMultipliers world).2) ^^^ world :=
  rfl

def hTab (i : ℕ) : ℕ :=
  [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4, 14, 2, 12, 8, 4, 18, 16, 10, 2, 2,
   28, 0, 2, 0, 0, 2].getD i 0

theorem hTab_even_le (i : ℕ) (hi : i < 32) : hTab i % 2 = 0 ∧ hTab i ≤ 28 := by
  interval_cases i <;> decide

/--
The tabulated world seeds that share a low-5-bit residue produce odd multipliers
that agree modulo 4. The decoder uses that agreement to name one impossible high guess.
-/
theorem decorationMultipliers_mod_four (i : Nat) (hi : i < 32) :
    (decorationMultipliers (BitVec.ofNat 64 (i + 32 * hTab i))).1.toNat % 4 =
        (decorationMultipliers (BitVec.ofNat 64 (i + 32 * (hTab i + 1)))).1.toNat % 4 ∧
      (decorationMultipliers (BitVec.ofNat 64 (i + 32 * hTab i))).2.toNat % 4 =
        (decorationMultipliers (BitVec.ofNat 64 (i + 32 * (hTab i + 1)))).2.toNat % 4 := by
  interval_cases i <;> decide

theorem multipliers_mod_four (i : ℕ) (hi : i < 32) :
    (decorationMultipliers (BitVec.ofNat 64 (i + 32 * hTab i))).1.toNat % 4 =
        (decorationMultipliers (BitVec.ofNat 64 (i + 32 * (hTab i + 1)))).1.toNat % 4 ∧
      (decorationMultipliers (BitVec.ofNat 64 (i + 32 * hTab i))).2.toNat % 4 =
        (decorationMultipliers (BitVec.ofNat 64 (i + 32 * (hTab i + 1)))).2.toNat % 4 :=
  decorationMultipliers_mod_four i hi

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

/-- Multiplying by 16 shifts two bits of agreement in `a` up into the low 6 bits. -/
theorem sixteen_mul_mul_mod_64 (c : u64) {a a' : u64} (h : a.toNat % 4 = a'.toNat % 4) :
    (16 * c * a).toNat % 64 = (16 * c * a').toNat % 64 := by
  obtain ⟨q, hq⟩ : 16 ∣ (16 * c).toNat := by
    rw [BitVec.toNat_mul]
    exact (Nat.dvd_mod_iff (by norm_num)).2 (Dvd.dvd.mul_right (by simp) _)
  rw [BitVec.toNat_mul (16 * c) a, BitVec.toNat_mul (16 * c) a', hq,
    Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 64), Nat.mul_assoc, Nat.mul_assoc]
  exact (Nat.ModEq.mul_left q h).mul_left' 16

/-- Bit 5 of `16 * chunkX * a + 16 * chunkZ * b` depends only on `a` and `b` modulo 4. -/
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
  obtain ⟨ha, hb⟩ := multipliers_mod_four i hi
  have heven := (hTab_even_le i hi).1
  rw [decorationSeed_eq_multipliers, decorationSeed_eq_multipliers, BitVec.getLsbD_xor,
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

def lowOf (chunkX chunkZ : u64) (y : Fin 7 → Bool) : ℕ :=
  bitsToNat fun a : Fin 5 => y (Fin.castLE (by omega) a) ^^ (16 * chunkX + 16 * chunkZ).getLsbD a

def outBit (chunkX chunkZ : u64) (k : ℕ) (y : Fin 7 → Bool) : Bool :=
  if h : k < 5 then y ⟨k, by omega⟩ ^^ (16 * chunkX + 16 * chunkZ).getLsbD k
  else y 6 ^^ !(missOf chunkX chunkZ (lowOf chunkX chunkZ y) (y 5)).testBit (k - 5)

def inBits (o : u64) (g k : ℕ) : Fin 7 → Bool :=
  fun a => if a.val < 6 then o.getLsbD a.val else g.testBit (k - 5)

def unmaskGuess (chunkX chunkZ o : u64) (g : Nat) : Nat :=
  g ^^^ (missing chunkX chunkZ o ^^^ (2 ^ 59 - 1))

def decode (chunkX chunkZ o : u64) (g : Fin (2 ^ 59 - 1)) : u64 :=
  decorationCandidate chunkX chunkZ o (unmaskGuess chunkX chunkZ o g.val)

theorem lowOf_inBits (chunkX chunkZ o : u64) (g k : ℕ) :
    lowOf chunkX chunkZ (inBits o g k) =
      (o ^^^ (16 * chunkX + 16 * chunkZ)).toNat % 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lowOf, testBit_bitsToNat, show (32 : ℕ) = 2 ^ 5 by norm_num,
    Nat.testBit_mod_two_pow, BitVec.testBit_toNat, BitVec.getLsbD_xor]
  by_cases hi : i < 5
  · simp [hi, inBits, show i < 6 by omega]
  · simp [hi]

theorem outBit_inBits (chunkX chunkZ o : u64) (g k : Nat) (hk : k < 64) :
    outBit chunkX chunkZ k (inBits o g k) =
      (decorationCandidate chunkX chunkZ o (unmaskGuess chunkX chunkZ o g)).getLsbD k := by
  rw [decorationCandidate_getLsbD _ _ _ _ k hk, outBit]
  by_cases hlow : k < 5
  · simp [hlow, inBits, show k < 6 by omega, BitVec.getLsbD_xor]
  · have hmiss : missing chunkX chunkZ o =
        missOf chunkX chunkZ (lowOf chunkX chunkZ (inBits o g k)) ((inBits o g k) 5) := by
      rw [missing, ← lowOf_inBits chunkX chunkZ o g k]
      simp [inBits]
    simp only [hlow, ↓reduceDIte, ↓reduceIte, unmaskGuess, Nat.testBit_xor, hmiss]
    rw [Nat.testBit_two_pow_sub_one]
    simp [inBits, show k - 5 < 59 by omega]

theorem digitWidth_two_pow_59_sub_one : digitWidth [2 ^ 59 - 1] = 59 := by
  decide

def lutInputs (k : Fin 64) (a : Fin 7) : Fin (64 + digitWidth [2 ^ 59 - 1]) :=
  if a.val < 6 then Fin.castAdd _ ⟨a.val, by omega⟩
  else Fin.natAdd 64 ⟨k.val - 5, by rw [digitWidth_two_pow_59_sub_one]; omega⟩

theorem inputWires_comp_lutInputs (o : u64) (g : Fin [2 ^ 59 - 1].prod) (k : Fin 64) :
    inputWires [2 ^ 59 - 1] o g ∘ lutInputs k = inBits o g.val k.val := by
  funext a
  by_cases ha : a.val < 6
  · simp only [Function.comp_apply, lutInputs, ha, ↓reduceIte, inBits, inputWires_castAdd]
    rfl
  · simp only [Function.comp_apply, lutInputs, ha, ↓reduceIte, inBits]
    rw [inputWires_natAdd, digitBits_singleton]

public def decorationAlmostInversion (chunkX chunkZ : u64) :
    GuessInversion (decorationObs chunkX chunkZ) (Fin (2 ^ 59 - 1)) where
  reconstruct := decode chunkX chunkZ
  witness w :=
    let high := w.toNat / 32
    let miss := missing chunkX chunkZ (decorationSeed w chunkX chunkZ)
    ⟨high ^^^ (miss ^^^ (2 ^ 59 - 1)),
      xor_xor_lt_of_ne (by have := w.isLt; omega) (missing_lt ..)
        (high_ne_missing chunkX chunkZ w)⟩
  complete w := by
    change decode chunkX chunkZ (decorationSeed w chunkX chunkZ) _ = w
    simp only [decode, unmaskGuess]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact decorationCandidate_world w chunkX chunkZ

public theorem decorationAlmostInversion_concreteUFast (chunkX chunkZ : u64) :
    ConcreteUFast u64 65536 (2 ^ 59 - 1) 64 (decorationAlmostInversion chunkX chunkZ).reconstruct := by
  let tables : Fin 64 → BitVec (2 ^ 7) := fun k =>
    lutTableOf fun y => outBit chunkX chunkZ k.val y
  have htables : ∀ k y, (tables k).getLsbD (bitsToNat y) = outBit chunkX chunkZ k.val y :=
    fun k => getLsbD_lutTableOf _
  refine ⟨[2 ^ 59 - 1], by simp, ⟨lutLayer 64 lutInputs tables⟩, ?_, fun o g => ?_⟩
  · show (lutLayer 64 lutInputs tables).program.cost affineLUTCost ≤ 65536
    have := cost_lutLayer_le 64 lutInputs tables
    omega
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hk, ↓reduceDIte]
    change (lutLayer 64 lutInputs tables).eval affineLUTInterp
        (inputWires [2 ^ 59 - 1] o g) ⟨k, hk⟩ =
      (decorationCandidate chunkX chunkZ o (unmaskGuess chunkX chunkZ o g.val)).getLsbD k
    rw [eval_lutLayer, htables, ← outBit_inBits chunkX chunkZ o g.val k hk]
    exact congrArg _ (inputWires_comp_lutInputs o g ⟨k, hk⟩)
