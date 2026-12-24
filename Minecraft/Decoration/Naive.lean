module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases

@[expose] public def decorationCandidate (chunkX chunkZ : u64) (o : u64) (g : Nat) : u64 :=
  let mask := (16 : u64) * chunkX + (16 : u64) * chunkZ
  BitVec.ofFnLE fun j : Fin 64 =>
    if j.val < 5 then (o ^^^ mask).getLsbD j.val else g.testBit (j.val - 5)

theorem decorationCandidate_getLsbD (chunkX chunkZ o : u64) (g j : Nat) (hj : j < 64) :
    (decorationCandidate chunkX chunkZ o g).getLsbD j =
      if j < 5 then (o ^^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ)).getLsbD j
      else g.testBit (j - 5) := by
  rw [decorationCandidate, BitVec.getLsbD_ofFnLE]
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
    ConcreteUFast u64 2 (2 ^ 59) 64
      (fun o (g : Fin (2 ^ 59)) => decorationCandidate chunkX chunkZ o g.val) := by
  let mask : u64 := (16 : u64) * chunkX + (16 : u64) * chunkZ
  refine ⟨[2 ^ 59], by simp, ⟨(xorConstInto (mask.getLsbD 4) (4 : Fin 64)).comp decorationWiring⟩,
    ?_, fun o g => ?_⟩
  · show ((xorConstInto (mask.getLsbD 4) (4 : Fin 64)).comp decorationWiring).program.cost
      affineLUTCost ≤ 2
    rw [Cslib.Circuits.Circuit.cost_comp, decorationWiring, Cslib.Circuits.Circuit.cost_wiring,
      cost_xorConstInto]
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [AffineLUTSpec.eval, BitVec.getLsbD_ofFnLE, hj, ↓reduceDIte, Fin.val_cast,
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

def lutTableOf {w : ℕ} (F : (Fin w → Bool) → Bool) : BitVec (2 ^ w) :=
  BitVec.ofFnLE fun r : Fin (2 ^ w) => F fun a => r.val.testBit a.val

theorem getLsbD_lutTableOf {w : ℕ} (F : (Fin w → Bool) → Bool) (y : Fin w → Bool) :
    (lutTableOf F).getLsbD (Nat.ofBits y) = F y := by
  rw [lutTableOf, BitVec.getLsbD_ofFnLE]
  simp only [Nat.ofBits_lt_two_pow y, ↓reduceDIte]
  congr 1
  funext a
  simp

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

theorem testBit_add_32_mul {L : ℕ} (G : ℕ) (hL : L < 32) (k : ℕ) :
    (L + 32 * G).testBit k = if k < 5 then L.testBit k else G.testBit (k - 5) := by
  rw [Nat.add_comm, show (32 : ℕ) = 2 ^ 5 by norm_num]
  exact Nat.testBit_two_pow_mul_add G (lt_of_lt_of_eq hL (by norm_num)) k

theorem getLsbD_five_ofNat_add_mul (i h : ℕ) (hi : i < 32) :
    (BitVec.ofNat 64 (i + 32 * h)).getLsbD 5 = decide (h % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, testBit_add_32_mul h hi, ← Nat.testBit_zero]
  simp

lemma getLsbD_eq_of_mod_two_pow {x y : u64} {n j : Nat}
    (h : x.toNat % 2 ^ n = y.toNat % 2 ^ n) (hj : j < n) :
    x.getLsbD j = y.getLsbD j := by
  have hx := congrArg (Nat.testBit · j) h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at hx
  simpa [BitVec.testBit_toNat, hj] using hx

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
  apply getLsbD_eq_of_mod_two_pow (n := 6) (hj := by decide)
  rw [show (2 : ℕ) ^ 6 = 64 by norm_num, BitVec.toNat_add, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 64),
    Nat.add_mod, sixteen_mul_mul_mod_64 chunkX ha, sixteen_mul_mul_mod_64 chunkZ hb,
    ← Nat.add_mod]

theorem pair_getLsbD_five_ne (chunkX chunkZ : u64) (i : ℕ) (hi : i < 32) :
    (decorationSeed (BitVec.ofNat 64 (i + 32 * hTab i)) chunkX chunkZ).getLsbD 5 ≠
      (decorationSeed (BitVec.ofNat 64 (i + 32 * (hTab i + 1))) chunkX chunkZ).getLsbD 5 := by
  obtain ⟨ha, hb⟩ := decorationMultipliers_mod_four i hi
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
  -- XOR both sides with `m ^^^ (2 ^ n - 1)` to cancel it on the left.
  have h := congrArg (· ^^^ (m ^^^ (2 ^ n - 1))) heq
  simpa [Nat.xor_assoc, ← Nat.xor_assoc (2 ^ n - 1) m, Nat.xor_comm (2 ^ n - 1) m] using h

theorem missing_lt (chunkX chunkZ o : u64) : missing chunkX chunkZ o < 2 ^ 59 := by
  have h28 := (hTab_even_le _ (Nat.mod_lt (o ^^^ (16 * chunkX + 16 * chunkZ)).toNat
    (by norm_num : 32 > 0))).2
  rw [missing, missOf]
  split_ifs <;> omega

def lowOf (chunkX chunkZ : u64) (y : Fin 7 → Bool) : ℕ :=
  Nat.ofBits fun a : Fin 5 => y (Fin.castLE (by omega) a) ^^ (16 * chunkX + 16 * chunkZ).getLsbD a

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
  rw [lowOf, Nat.testBit_ofBits, show (32 : ℕ) = 2 ^ 5 by norm_num,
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

lemma lowOf_lt (chunkX chunkZ : u64) (y : Fin 7 → Bool) : lowOf chunkX chunkZ y < 32 := by
  simpa [lowOf] using Nat.ofBits_lt_two_pow (fun a : Fin 5 =>
    y (Fin.castLE (by omega) a) ^^ (16 * chunkX + 16 * chunkZ).getLsbD a)

lemma missOf_le_29 (chunkX chunkZ : u64) {L : Nat} (hL : L < 32) (b5 : Bool) :
    missOf chunkX chunkZ L b5 ≤ 29 := by
  have := (hTab_even_le L hL).2
  rw [missOf]
  split_ifs <;> omega

lemma missOf_testBit_eq_false_of_five_le (chunkX chunkZ : u64) {L : Nat} (hL : L < 32)
    (b5 : Bool) {j : Nat} (hj : 5 ≤ j) :
    (missOf chunkX chunkZ L b5).testBit j = false := by
  have hle := missOf_le_29 chunkX chunkZ hL b5
  have hpow : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj
  exact Nat.testBit_lt_two_pow (by omega)

/-- Bits `0..3` of the mask vanish, so those decoder outputs copy observation bits. -/
lemma outBit_lt_four (chunkX chunkZ : u64) {k : Nat} (hk : k < 4) (y : Fin 7 → Bool) :
    outBit chunkX chunkZ k y = y ⟨k, by omega⟩ := by
  have hk5 : k < 5 := by omega
  rw [outBit, dite_eq_left hk5, mask_getLsbD_lt_four chunkX chunkZ k hk]
  simp

lemma outBit_four (chunkX chunkZ : u64) (y : Fin 7 → Bool) :
    outBit chunkX chunkZ 4 y =
      (y 4 ^^ ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4) := by
  simp [outBit]

/--
The missing high guess is at most 29, so bits `5..58` of that guess are zero.
Decoder bits `10..63` therefore only complement the corresponding guess bit.
-/
lemma outBit_ge_ten (chunkX chunkZ : u64) {k : Nat} (hk : 10 ≤ k) (y : Fin 7 → Bool) :
    outBit chunkX chunkZ k y = !y 6 := by
  have hk5 : ¬ k < 5 := by omega
  have hL := lowOf_lt chunkX chunkZ y
  have hbit := missOf_testBit_eq_false_of_five_le chunkX chunkZ hL (y 5) (j := k - 5) (by omega)
  simp [outBit, hk5, hbit]

def chunkMod4 (c : u64) : u64 := BitVec.ofNat 64 (c.toNat % 4)

lemma chunkMod4_toNat (c : u64) : (chunkMod4 c).toNat = c.toNat % 4 := by
  simp only [chunkMod4, BitVec.toNat_ofNat]
  omega

lemma mul16_mod_64 (c : u64) : ((16 : u64) * c).toNat % 64 = 16 * (c.toNat % 4) := by
  have h16 : (16 : u64).toNat = 16 := rfl
  simp only [BitVec.toNat_mul, h16]
  rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64)]
  exact Nat.mul_mod_mul_left 16 _ 4

lemma mul16_mul_mod_64 (c a : u64) :
    ((16 : u64) * c * a).toNat % 64 = 16 * ((c.toNat % 4) * (a.toNat % 4) % 4) := by
  have hprod : ((16 : u64) * c * a).toNat % 64 =
      (((16 : u64) * c).toNat * a.toNat) % 64 := by
    simp only [BitVec.toNat_mul]
    exact Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64)
  rw [hprod, Nat.mul_mod, mul16_mod_64]
  rw [Nat.mul_assoc, Nat.mul_mod_mul_left 16 _ 4, Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 64)]
  simp [Nat.mul_mod]

lemma add_mul16_mod_64 (chunkX chunkZ a b : u64) :
    ((16 : u64) * chunkX * a + (16 : u64) * chunkZ * b).toNat % 64 =
      ((16 : u64) * chunkMod4 chunkX * a + (16 : u64) * chunkMod4 chunkZ * b).toNat % 64 := by
  have hmod (x z : u64) :
      (x + z).toNat % 64 = (x.toNat % 64 + z.toNat % 64) % 64 := by
    simp [BitVec.toNat_add, Nat.add_mod]
  rw [hmod, hmod, mul16_mul_mod_64, mul16_mul_mod_64, mul16_mul_mod_64, mul16_mul_mod_64,
    chunkMod4_toNat, chunkMod4_toNat]
  simp

lemma decorationSeed_getLsbD_five_mod4 (world chunkX chunkZ : u64) :
    (decorationSeed world chunkX chunkZ).getLsbD 5 =
      (decorationSeed world (chunkMod4 chunkX) (chunkMod4 chunkZ)).getLsbD 5 := by
  rw [decorationSeed_eq_multipliers, decorationSeed_eq_multipliers, BitVec.getLsbD_xor,
    BitVec.getLsbD_xor]
  congr 1
  apply getLsbD_eq_of_mod_two_pow (n := 6) (hj := by decide)
  rw [show (2 : ℕ) ^ 6 = 64 by norm_num]
  exact add_mul16_mod_64 chunkX chunkZ (decorationMultipliers world).1
    (decorationMultipliers world).2

lemma mask_toNat_mod_32 (chunkX chunkZ : u64) :
    ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32 =
      (16 * (chunkX.toNat % 2 + chunkZ.toNat % 2)) % 32 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  have h16 : (16 : u64).toNat = 16 := rfl
  rw [h16]
  have h1 : ((16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 2 ^ 64) % 32 =
      (16 * chunkX.toNat % 2 ^ 64 + 16 * chunkZ.toNat % 2 ^ 64) % 32 :=
    Nat.mod_mod_of_dvd _ (by decide)
  rw [h1, Nat.add_mod, Nat.mod_mod_of_dvd (16 * chunkX.toNat) (by decide : 32 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd (16 * chunkZ.toNat) (by decide : 32 ∣ 2 ^ 64), ← Nat.add_mod]
  omega

lemma mask_getLsbD_mod4 (chunkX chunkZ : u64) {j : Nat} (hj : j < 5) :
    ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD j =
      ((16 : u64) * chunkMod4 chunkX + (16 : u64) * chunkMod4 chunkZ).getLsbD j := by
  apply getLsbD_eq_of_mod_two_pow (n := 5) (hj := hj)
  have hpar (c : u64) : c.toNat % 2 = (chunkMod4 c).toNat % 2 := by
    rw [chunkMod4_toNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  change ((16 : u64) * chunkX + (16 : u64) * chunkZ).toNat % 32 =
      ((16 : u64) * chunkMod4 chunkX + (16 : u64) * chunkMod4 chunkZ).toNat % 32
  rw [mask_toNat_mod_32, mask_toNat_mod_32, hpar chunkX, hpar chunkZ]

lemma lowOf_mod4 (chunkX chunkZ : u64) (y : Fin 7 → Bool) :
    lowOf chunkX chunkZ y = lowOf (chunkMod4 chunkX) (chunkMod4 chunkZ) y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lowOf, lowOf, Nat.testBit_ofBits, Nat.testBit_ofBits]
  by_cases hi : i < 5
  · simp [hi]
    exact mask_getLsbD_mod4 chunkX chunkZ hi
  · simp [hi]

lemma missOf_mod4 (chunkX chunkZ : u64) (L : Nat) (b5 : Bool) :
    missOf chunkX chunkZ L b5 = missOf (chunkMod4 chunkX) (chunkMod4 chunkZ) L b5 := by
  rw [missOf, missOf, decorationSeed_getLsbD_five_mod4]

lemma outBit_mod4 (chunkX chunkZ : u64) (k : Nat) (y : Fin 7 → Bool) :
    outBit chunkX chunkZ k y =
      outBit (chunkMod4 chunkX) (chunkMod4 chunkZ) k y := by
  rw [outBit, outBit]
  by_cases hk : k < 5
  · rw [dite_eq_left hk, dite_eq_left hk, mask_getLsbD_mod4 chunkX chunkZ hk]
  · rw [dite_eq_right hk, dite_eq_right hk, lowOf_mod4, missOf_mod4]

/-- Cost of decoder bit 5 after reducing the chunks modulo 4. -/
def bit5CostVal (rx rz : Fin 4) : Nat :=
  match rx.val, rz.val with
  | 0, 0 => 1 | 0, 1 => 41 | 0, 2 => 3 | 0, 3 => 33
  | 1, 0 => 31 | 1, 1 => 46 | 1, 2 => 37 | 1, 3 => 35
  | 2, 0 => 3 | 2, 1 => 33 | 2, 2 => 1 | 2, 3 => 41
  | 3, 0 => 37 | 3, 1 => 35 | 3, 2 => 31 | 3, 3 => 46
  | _, _ => 0

/--
Bits `6..9` ignore the miss choice, because `hTab` is even and adding one only
flips bit 0 of the missing guess. Their lookup-table costs are therefore constant.
-/
def expensiveBitCost (rx rz : Fin 4) (k : Nat) : Nat :=
  match k with
  | 5 => bit5CostVal rx rz
  | 6 => 33
  | 7 => 42
  | 8 => 45
  | 9 => 43
  | _ => 0

def missMaskVal (rx rz : Fin 4) : Nat :=
  match rx.val, rz.val with
  | 0, 0 => 0x00000000 | 0, 1 => 0xf4a96d9f | 0, 2 => 0xffffffff | 0, 3 => 0x0b569260
  | 1, 0 => 0x3e00ec83 | 1, 1 => 0x35567ee3 | 1, 2 => 0xc1ff137c | 1, 3 => 0xcaa9811c
  | 2, 0 => 0xffffffff | 2, 1 => 0x0b569260 | 2, 2 => 0x00000000 | 2, 3 => 0xf4a96d9f
  | 3, 0 => 0xc1ff137c | 3, 1 => 0xcaa9811c | 3, 2 => 0x3e00ec83 | 3, 3 => 0x35567ee3
  | _, _ => 0

/--
Bit `L` records whether the tabulated world for low-5 residue `L` has
`decorationSeed` bit 5 set. Together with `hTab`, this reconstructs `missOf`
without recomputing the RNG at every lookup-table entry.
-/
def missMask (chunkX chunkZ : u64) : Nat :=
  Nat.ofBits fun L : Fin 32 =>
    (decorationSeed (BitVec.ofNat 64 (L.val + 32 * hTab L.val)) chunkX chunkZ).getLsbD 5

set_option maxRecDepth 100000 in
lemma missMask_eq (rx rz : Fin 4) :
    missMask (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) = missMaskVal rx rz := by
  fin_cases rx <;> fin_cases rz <;> decide

lemma missMask_testBit (chunkX chunkZ : u64) {L : Nat} (hL : L < 32) :
    (missMask chunkX chunkZ).testBit L =
      (decorationSeed (BitVec.ofNat 64 (L + 32 * hTab L)) chunkX chunkZ).getLsbD 5 := by
  rw [missMask, Nat.testBit_ofBits]
  simp [hL]

lemma missOf_eq_missMask (chunkX chunkZ : u64) {L : Nat} (hL : L < 32) (b5 : Bool) :
    missOf chunkX chunkZ L b5 =
      hTab L + if (missMask chunkX chunkZ).testBit L = b5 then 1 else 0 := by
  rw [missOf, missMask_testBit chunkX chunkZ hL]

def reducedOutBit (rx rz : Fin 4) (k : Nat) (y : Fin 7 → Bool) : Bool :=
  if h : k < 5 then
    y ⟨k, Nat.lt_trans h (by decide)⟩ ^^
      ((16 : u64) * BitVec.ofNat 64 rx.val + (16 : u64) * BitVec.ofNat 64 rz.val).getLsbD k
  else
    let L := lowOf (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) y
    let miss := hTab L + if (missMaskVal rx rz).testBit L = y 5 then 1 else 0
    y 6 ^^ !(miss.testBit (k - 5))

lemma outBit_eq_reducedOutBit (rx rz : Fin 4) (k : Nat) (y : Fin 7 → Bool) :
    outBit (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) k y = reducedOutBit rx rz k y := by
  unfold outBit reducedOutBit
  by_cases hk : k < 5
  · simp [hk]
  · have hL := lowOf_lt (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) y
    have hmask :
        missMask (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) = missMaskVal rx rz :=
      missMask_eq rx rz
    simp [hk, missOf_eq_missMask _ _ hL, hmask]

/-- The per-table bounds for one residue pair sum to at most 317. -/
lemma residue_bound_sum_le (rx rz : Fin 4) :
    ((List.finRange 64).map fun k =>
      if k.val < 4 then 0
      else if k.val = 4 then
        if ((16 : u64) * BitVec.ofNat 64 rx.val +
            (16 : u64) * BitVec.ofNat 64 rz.val).getLsbD 4 then 2 else 0
      else if k.val < 10 then expensiveBitCost rx rz k.val
      else 2).sum ≤ 317 := by
  fin_cases rx <;> fin_cases rz <;> decide

set_option maxRecDepth 100000 in
lemma expensive_lutCost_eq (rx rz : Fin 4) {k : Nat} (hk : 5 ≤ k) (hk' : k ≤ 9) :
    lutCost (lutTableOf fun y =>
      outBit (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) k y) =
      expensiveBitCost rx rz k := by
  have hfun : (fun y => outBit (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) k y) =
      fun y => reducedOutBit rx rz k y :=
    funext (outBit_eq_reducedOutBit rx rz k)
  rw [hfun]
  fin_cases rx <;> fin_cases rz <;> interval_cases k <;> decide

public theorem decorationAlmostInversion_concreteUFast (chunkX chunkZ : u64) :
    ConcreteUFast u64 317 (2 ^ 59 - 1) 64 (decorationAlmostInversion chunkX chunkZ).reconstruct := by
  let tables : Fin 64 → BitVec (2 ^ 7) := fun k =>
    lutTableOf fun y => outBit chunkX chunkZ k.val y
  have htables : ∀ k y, (tables k).getLsbD (Nat.ofBits y) = outBit chunkX chunkZ k.val y :=
    fun k => getLsbD_lutTableOf _
  refine ⟨[2 ^ 59 - 1], by simp, ⟨lutLayer 64 lutInputs tables⟩, ?_, fun o g => ?_⟩
  · show (lutLayer 64 lutInputs tables).program.cost affineLUTCost ≤ 317
    -- Bits 0..3 copy observation bits. Bit 4 is a projection or a negation.
    -- Bits 10..63 only complement the guess bit, because the missing guess is ≤ 29.
    -- Bits 5..9 depend only on the chunk residues modulo 4. The worst residue costs 317.
    rw [cost_lutLayer_eq]
    have hrx : chunkX.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    have hrz : chunkZ.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    let rx : Fin 4 := ⟨chunkX.toNat % 4, hrx⟩
    let rz : Fin 4 := ⟨chunkZ.toNat % 4, hrz⟩
    have hmask4 :
        ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 =
          ((16 : u64) * BitVec.ofNat 64 rx.val +
            (16 : u64) * BitVec.ofNat 64 rz.val).getLsbD 4 := by
      simpa [chunkMod4] using mask_getLsbD_mod4 chunkX chunkZ (j := 4) (by omega)
    let bound : Fin 64 → Nat := fun k =>
      if k.val < 4 then 0
      else if k.val = 4 then
        if ((16 : u64) * BitVec.ofNat 64 rx.val +
            (16 : u64) * BitVec.ofNat 64 rz.val).getLsbD 4 then 2 else 0
      else if k.val < 10 then expensiveBitCost rx rz k.val
      else 2
    have hbound : ∀ k : Fin 64, lutCost (tables k) ≤ bound k := by
      intro k
      have htab : ∀ y, (tables k).getLsbD (Nat.ofBits y) = outBit chunkX chunkZ k.val y :=
        htables k
      by_cases h0 : k.val < 4
      · have : lutCost (tables k) = 0 :=
          lutCost_eq_zero_of_proj (tables k) ⟨k.val, by omega⟩ fun y => by
            rw [htab, outBit_lt_four chunkX chunkZ h0]
        simp [bound, h0, this]
      · by_cases h4 : k.val = 4
        · have hk4 : k = 4 := Fin.eq_of_val_eq h4
          subst hk4
          by_cases hm : ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4
          · have : lutCost (tables 4) = 2 :=
              lutCost_eq_two_of_not_proj (tables 4) 4 fun y => by
                have hout := outBit_four chunkX chunkZ y
                rw [htab, h4, hout, hm]
                simp
            have hres :
                ((16 : u64) * BitVec.ofNat 64 rx.val +
                  (16 : u64) * BitVec.ofNat 64 rz.val).getLsbD 4 = true := by
              rw [← hmask4, hm]
            have hbound4 : bound 4 = 2 := by
              change (if (4 : Fin 64).val < 4 then 0
                else if (4 : Fin 64).val = 4 then
                  if ((16 : u64) * BitVec.ofNat 64 rx.val +
                      (16 : u64) * BitVec.ofNat 64 rz.val).getLsbD 4 then 2 else 0
                else if (4 : Fin 64).val < 10 then expensiveBitCost rx rz 4
                else 2) = 2
              simpa [BitVec.getLsbD_eq_getElem] using hres
            simp [this, hbound4]
          · have hm' : ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 = false := by
              simpa using hm
            have : lutCost (tables 4) = 0 :=
              lutCost_eq_zero_of_proj (tables 4) 4 fun y => by
                have hout := outBit_four chunkX chunkZ y
                rw [htab, h4, hout, hm']
                simp
            have hres :
                ((16 : u64) * BitVec.ofNat 64 rx.val +
                  (16 : u64) * BitVec.ofNat 64 rz.val).getLsbD 4 = false := by
              rw [← hmask4, hm']
            have hbound4 : bound 4 = 0 := by
              change (if (4 : Fin 64).val < 4 then 0
                else if (4 : Fin 64).val = 4 then
                  if ((16 : u64) * BitVec.ofNat 64 rx.val +
                      (16 : u64) * BitVec.ofNat 64 rz.val).getLsbD 4 then 2 else 0
                else if (4 : Fin 64).val < 10 then expensiveBitCost rx rz 4
                else 2) = 0
              simpa [BitVec.getLsbD_eq_getElem] using hres
            simp [this, hbound4]
        · by_cases h10 : k.val < 10
          · have hk5 : 5 ≤ k.val := by omega
            have hk9 : k.val ≤ 9 := by omega
            have hfun : (fun y => outBit chunkX chunkZ k.val y) =
                fun y => outBit (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) k.val y := by
              funext y
              rw [outBit_mod4]
              rfl
            have htabEq : tables k =
                lutTableOf fun y =>
                  outBit (BitVec.ofNat 64 rx.val) (BitVec.ofNat 64 rz.val) k.val y := by
              simp [tables, hfun]
            have hcost := expensive_lutCost_eq rx rz hk5 hk9
            simp [bound, h0, h4, h10, htabEq, hcost]
          · have hk10 : 10 ≤ k.val := by omega
            have : lutCost (tables k) = 2 :=
              lutCost_eq_two_of_not_proj (tables k) 6 fun y => by
                rw [htab, outBit_ge_ten chunkX chunkZ hk10]
            simp [bound, h0, h4, h10, this]
    exact (List.sum_le_sum (l := List.finRange 64) fun k _ => hbound k).trans (residue_bound_sum_le rx rz)
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [AffineLUTSpec.eval, BitVec.getLsbD_ofFnLE, hk, ↓reduceDIte]
    change (lutLayer 64 lutInputs tables).eval affineLUTInterp
        (inputWires [2 ^ 59 - 1] o g) ⟨k, hk⟩ =
      (decorationCandidate chunkX chunkZ o (unmaskGuess chunkX chunkZ o g.val)).getLsbD k
    rw [eval_lutLayer, htables, ← outBit_inBits chunkX chunkZ o g.val k hk]
    exact congrArg _ (inputWires_comp_lutInputs o g ⟨k, hk⟩)
