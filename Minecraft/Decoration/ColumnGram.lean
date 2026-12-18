module

public import Minecraft.Decoration.SplitStateApproxRankBarrier

set_option maxHeartbeats 4000000

/-!
# Proved pieces of the decoration-seed rectangle bound

Lemmas already checked toward `decorationSeedBitMatrix_columnGram_bound`.
The bound itself stays open in `Minecraft.Decoration.Conjectures`.
Parents whose children are all proved are included by their glue proofs:
`reducedChunk_one_odd`, `splitWorldSeed_bit_splits`, `linearForm_highBit_shift`,
and `rowGram_xor_decomposition`.
-/

public def decorationOddPair (w : u64) : u64 × u64 :=
  let ab := (do
    let a ← nextLongJ
    let b ← nextLongJ
    return (a, b)).run' (xSetSeed w)
  (ab.1 ||| (1 : u64), ab.2 ||| (1 : u64))


public def secondNext64 (w : u64) : u64 :=
  (next64 *> next64).run' (xSetSeed w)


public def fourthNext64 (w : u64) : u64 :=
  (next64 *> next64 *> next64 *> next64).run' (xSetSeed w)


public def finXor {p : Nat} (h Δ : Fin (2 ^ p)) : Fin (2 ^ p) :=
  (BitVec.ofFin h ^^^ BitVec.ofFin Δ).toFin


public noncomputable def bitSign (b : Bool) : ℝ :=
  2 * (if b then (1 : ℝ) else 0) - 1


public noncomputable def rowDiffEnergy {p q : Nat} (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
    (Δ : Fin (2 ^ p)) : ℝ :=
  ∑ h : Fin (2 ^ p), (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2


public noncomputable def rectangleForm {p q : Nat} (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ) : ℝ :=
  ∑ l : Fin (2 ^ q), ∑ l' : Fin (2 ^ q), (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2


public noncomputable def decorationSign (k hBits lBits j : Nat) (lowBits chunkX chunkZ : u64)
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) : ℝ :=
  2 * decorationSeedBitMatrix k hBits lBits j lowBits chunkX chunkZ h l - 1


public def reducedLinearBit (k hBits lBits j : Nat) (lowBits chunkX chunkZ : u64)
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) : Bool :=
  let w := splitWorldSeed k hBits lBits lowBits h l
  let ab := decorationOddPair w
  ((chunkX >>> k) * ab.1 + (chunkZ >>> k) * ab.2).getLsbD (j - k - 4)

public noncomputable def reducedLinearSign (k hBits lBits j : Nat) (lowBits chunkX chunkZ : u64)
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) : ℝ :=
  bitSign (reducedLinearBit k hBits lBits j lowBits chunkX chunkZ h l)


public def paritySelectBit (cX' cZ' a b : u64) : Bool :=
  if cZ'.toNat % 2 = 0 then a.getLsbD 1
  else if cX'.toNat % 2 = 0 then b.getLsbD 1
  else (a.getLsbD 1) ^^ (b.getLsbD 1)


public def scramblerSelectBit (cX' cZ' w : u64) : Bool :=
  if cZ'.toNat % 2 = 0 then (secondNext64 w).getLsbD 33
  else if cX'.toNat % 2 = 0 then (fourthNext64 w).getLsbD 33
  else (secondNext64 w).getLsbD 33 ^^ (fourthNext64 w).getLsbD 33

public noncomputable def scramblerSign (k hBits lBits : Nat) (lowBits chunkX chunkZ : u64)
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) : ℝ :=
  bitSign (scramblerSelectBit (chunkX >>> k) (chunkZ >>> k)
    (splitWorldSeed k hBits lBits lowBits h l))

public theorem u64_odd_of_shift_ctz (x : u64) (t : Nat)
    (ht : t = x.ctz.toNat) (ht_lt : t < 64) :
    (x >>> t).toNat % 2 = 1 :=
by
  have hctz : t = if x = 0 then 64 else x.toNat.trailingZeros := by
    rw [ht]
    exact BitVec.toNat_ctz x
  have hne : x ≠ 0 := by
    intro hx
    have ht64 : t = 64 := by
      simpa [hx] using hctz
    omega
  have hbit : x.getLsbD t = true := by
    rw [ht]
    exact BitVec.getLsbD_true_ctz_of_ne_zero (show x ≠ 0#64 from hne)
  have h0 : (x >>> t).getLsbD 0 = true := by
    rw [BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact hbit
  have htest : (x >>> t).toNat.testBit 0 = true := by
    rw [BitVec.testBit_toNat]
    exact h0
  exact Nat.mod_two_eq_one_iff_testBit_zero.mpr htest

public theorem reducedChunk_one_odd (chunkX chunkZ : u64) (k : Nat)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat) (hk_le : k ≤ 43) :
    k < 64 ∧ ((chunkX >>> k).toNat % 2 = 1 ∨ (chunkZ >>> k).toNat % 2 = 1) :=
by
  have h43 : 43 < 64 := by omega
  have hk64 : k < 64 := Nat.lt_of_le_of_lt hk_le h43
  have hparity :
      (chunkX >>> k).toNat % 2 = 1 ∨ (chunkZ >>> k).toNat % 2 = 1 := by
    rcases Nat.le_total chunkX.ctz.toNat chunkZ.ctz.toNat with hx | hz
    · have hkX : k = chunkX.ctz.toNat := hk.trans (Nat.min_eq_left hx)
      exact Or.inl (u64_odd_of_shift_ctz chunkX k hkX hk64)
    · have hkZ : k = chunkZ.ctz.toNat := hk.trans (Nat.min_eq_right hz)
      exact Or.inr (u64_odd_of_shift_ctz chunkZ k hkZ hk64)
  exact And.intro hk64 hparity

public theorem signMatrix_rowColumn_invariant {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
    (hS : ∀ h l, S h l ^ 2 = 1)
    (σ : Fin (2 ^ p) → ℝ) (τ : Fin (2 ^ q) → ℝ)
    (hσ : ∀ h, σ h ^ 2 = 1) (hτ : ∀ l, τ l ^ 2 = 1) :
    (∀ Δ, rowDiffEnergy (fun h l => σ h * τ l * S h l) Δ = rowDiffEnergy S Δ) ∧
      rectangleForm (fun h l => σ h * τ l * S h l) = rectangleForm S :=
by
  
  have _ := hS
  
  
  
  have row_inner_scale (h₁ h₂ : Fin (2 ^ p)) :
      (∑ l : Fin (2 ^ q), (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l)) =
        (σ h₁ * σ h₂) * ∑ l : Fin (2 ^ q), S h₁ l * S h₂ l := by
    have hpoint : ∀ l : Fin (2 ^ q),
        (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l) =
          (σ h₁ * σ h₂) * (S h₁ l * S h₂ l) := by
      intro l
      have hτl : τ l * τ l = 1 := by
        rw [← pow_two]
        exact hτ l
      calc
        (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l)
            = (σ h₁ * σ h₂) * ((τ l * τ l) * (S h₁ l * S h₂ l)) := by ring
        _ = (σ h₁ * σ h₂) * (1 * (S h₁ l * S h₂ l)) := by rw [hτl]
        _ = (σ h₁ * σ h₂) * (S h₁ l * S h₂ l) := by rw [one_mul]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => hpoint l) ?_
    rw [← Finset.mul_sum]
  
  
  have column_inner_scale (l₁ l₂ : Fin (2 ^ q)) :
      (∑ h : Fin (2 ^ p), (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂)) =
        (τ l₁ * τ l₂) * ∑ h : Fin (2 ^ p), S h l₁ * S h l₂ := by
    have hpoint : ∀ h : Fin (2 ^ p),
        (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂) =
          (τ l₁ * τ l₂) * (S h l₁ * S h l₂) := by
      intro h
      have hσh : σ h * σ h = 1 := by
        rw [← pow_two]
        exact hσ h
      calc
        (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂)
            = (σ h * σ h) * ((τ l₁ * τ l₂) * (S h l₁ * S h l₂)) := by ring
        _ = 1 * ((τ l₁ * τ l₂) * (S h l₁ * S h l₂)) := by rw [hσh]
        _ = (τ l₁ * τ l₂) * (S h l₁ * S h l₂) := by rw [one_mul]
    refine Eq.trans (Finset.sum_congr rfl fun h _ => hpoint h) ?_
    rw [← Finset.mul_sum]
  refine And.intro ?_ ?_
  · intro Δ
    unfold rowDiffEnergy
    apply Finset.sum_congr rfl
    intro h _
    
    rw [row_inner_scale h (finXor h Δ)]
    calc
      ((σ h * σ (finXor h Δ)) *
          ∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2
          = (σ h * σ (finXor h Δ)) ^ 2 *
              (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
            rw [mul_pow]
      _ = (σ h ^ 2 * σ (finXor h Δ) ^ 2) *
              (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
            rw [mul_pow]
      _ = (1 * 1) *
              (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
            rw [hσ h, hσ (finXor h Δ)]
      _ = 1 * (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
            rw [one_mul]
      _ = (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
            rw [one_mul]
  · unfold rectangleForm
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro l' _
    rw [column_inner_scale l l']
    calc
      ((τ l * τ l') * ∑ h : Fin (2 ^ p), S h l * S h l') ^ 2
          = (τ l * τ l') ^ 2 * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
            rw [mul_pow]
      _ = (τ l ^ 2 * τ l' ^ 2) * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
            rw [mul_pow]
      _ = (1 * 1) * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
            rw [hτ l, hτ l']
      _ = 1 * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
            rw [one_mul]
      _ = (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
            rw [one_mul]

public theorem u64_lowMask_getLsbD_ge (n i : Nat) (x : BitVec 64) (hn : n < 64) (hi : n ≤ i) :
    (x &&& ((1#64 <<< n) - 1#64)).getLsbD i = false :=
by
  
  rw [BitVec.getLsbD_and]
  have hwidth : (0 : Nat) < 64 := by decide
  have hbase : (1 : Nat) < 2 := by decide
  have h1 : (1#64).toNat = 1 := BitVec.toNat_one hwidth
  have hpow : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right hbase hn
  have ha : (1#64 <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.one_shiftLeft, Nat.mod_eq_of_lt hpow]
  have hle : (1#64) ≤ (1#64 <<< n) := by
    rw [BitVec.le_def, h1, ha]
    exact Nat.one_le_two_pow
  have hm : ((1#64 <<< n) - 1#64).toNat = 2 ^ n - 1 := by
    rw [BitVec.toNat_sub_of_le hle, ha, h1]
  have hbit : ((1#64 <<< n) - 1#64).getLsbD i = false := by
    rw [← BitVec.testBit_toNat, hm, Nat.testBit_two_pow_sub_one]
    exact decide_eq_false (Nat.not_lt.mpr hi)
  rw [hbit, Bool.and_false]

public theorem u64_shiftedField_getLsbD (shift width j v : Nat) (hv : v < 2 ^ width) (hj : j < 64) :
    (BitVec.ofNat 64 v <<< shift).getLsbD j =
      (decide (shift ≤ j) && decide (j < shift + width) && v.testBit (j - shift)) :=
by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  have hjsub : j - shift < 64 := Nat.lt_of_le_of_lt (Nat.sub_le j shift) hj
  
  rw [decide_eq_true hj, Bool.true_and, decide_eq_true hjsub, Bool.true_and]
  
  by_cases hbelow : j < shift
  · 
    have hnge : ¬ shift ≤ j := Nat.not_le.mpr hbelow
    rw [decide_eq_true hbelow, Bool.not_true, Bool.false_and,
      decide_eq_false hnge, Bool.false_and, Bool.false_and]
  · have hge : shift ≤ j := Nat.not_lt.mp hbelow
    rw [decide_eq_false hbelow, Bool.not_false, Bool.true_and,
      decide_eq_true hge, Bool.true_and]
    by_cases hinside : j < shift + width
    · rw [decide_eq_true hinside, Bool.true_and]
    · 
      have hpast : shift + width ≤ j := Nat.not_lt.mp hinside
      rw [decide_eq_false hinside, Bool.false_and]
      have hwidth : width ≤ j - shift := by
        rw [Nat.le_sub_iff_add_le hge, Nat.add_comm]
        exact hpast
      have hvBit : v < 2 ^ (j - shift) :=
        Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right Nat.two_pos hwidth)
      exact Nat.testBit_lt_two_pow hvBit

public theorem splitWorldSeed_bit_splits (k hBits lBits j : Nat) (lowBits : u64)
    (hsplit : hBits + lBits = 59 - k) (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (hj_lo : 5 + k ≤ j) (hj_hi : j < 64)
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) :
    (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
      if j < 5 + k + lBits then l.val.testBit (j - 5 - k)
      else h.val.testBit (j - 5 - k - lBits) :=
by
  
  have hk43 : k ≤ 43 := by
    have h16 : 16 ≤ hBits + lBits := Nat.add_le_add hh hl
    omega
  have hn_lt : 5 + k < 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hk43 5) (by decide : 5 + 43 < 64)
  have hpart : (5 + k + lBits) + hBits = 64 := by omega
  unfold splitWorldSeed
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or]
  
  have hA : (lowBits &&& ((1#64 <<< (5 + k)) - 1#64)).getLsbD j = false :=
    u64_lowMask_getLsbD_ge (5 + k) j lowBits hn_lt hj_lo
  have hB : (BitVec.ofNat 64 l.val <<< (5 + k)).getLsbD j =
      (decide (j < 5 + k + lBits) && l.val.testBit (j - 5 - k)) := by
    rw [u64_shiftedField_getLsbD (5 + k) lBits j l.val l.isLt hj_hi]
    rw [decide_eq_true hj_lo, Bool.true_and, ← Nat.sub_sub]
  have hC : (BitVec.ofNat 64 h.val <<< (5 + k + lBits)).getLsbD j =
      (decide ((5 + k + lBits) ≤ j) && h.val.testBit (j - 5 - k - lBits)) := by
    rw [u64_shiftedField_getLsbD (5 + k + lBits) hBits j h.val h.isLt hj_hi]
    have hlt : j < (5 + k + lBits) + hBits := by
      rw [hpart]
      exact hj_hi
    rw [decide_eq_true hlt, Bool.and_true, ← Nat.sub_sub, ← Nat.sub_sub]
  rw [hA, Bool.false_or, hB, hC]
  
  split_ifs with hjs
  · have hnge : ¬ (5 + k + lBits ≤ j) := Nat.not_le.mpr hjs
    rw [decide_eq_true hjs, decide_eq_false hnge, Bool.true_and, Bool.false_and, Bool.or_false]
  · have hge : 5 + k + lBits ≤ j := Nat.not_lt.mp hjs
    rw [decide_eq_false hjs, decide_eq_true hge, Bool.false_and, Bool.true_and, Bool.false_or]

public theorem ushiftRight_shiftLeft_of_le_ctz {w : Nat} (x : BitVec w) (k : Nat)
    (hk : k ≤ x.ctz.toNat) : (x >>> k) <<< k = x :=
by
  
  have hdiv : 2 ^ k ∣ x.toNat := by
    have htrunc : x.setWidth k = 0#k := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, decide_eq_true hi,
        Bool.true_and]
      exact BitVec.getLsbD_false_of_lt_ctz (Nat.lt_of_lt_of_le hi hk)
    rw [Nat.dvd_iff_mod_eq_zero, ← BitVec.toNat_setWidth, htrunc, BitVec.toNat_zero]
  
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel hdiv, Nat.mod_eq_of_lt x.isLt]

public theorem shiftLeft_mul {w : Nat} (x y : BitVec w) (n : Nat) :
    (x <<< n) * y = (x * y) <<< n :=
by
  
  
  
  
  calc (x <<< n) * y
      = (x * BitVec.twoPow w n) * y := by
        rw [BitVec.shiftLeft_eq_mul_twoPow]
    _ = (BitVec.twoPow w n * x) * y := by
        rw [BitVec.mul_comm x (BitVec.twoPow w n)]
    _ = BitVec.twoPow w n * (x * y) := by
        rw [BitVec.mul_assoc (BitVec.twoPow w n) x y]
    _ = (x * y) <<< n := by
        rw [BitVec.twoPow_mul_eq_shiftLeft (x * y) n]

public theorem linearForm_highBit_shift (chunkX chunkZ a b : u64) (k j : Nat)
    (hx : k ≤ chunkX.ctz.toNat) (hz : k ≤ chunkZ.ctz.toNat)
    (hk : k ≤ 43) (hj : k + 4 < j) (hj64 : j < 64) :
    (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
      ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4) :=
by
  
  have hwidth : k + 4 < 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hk 4) (by decide : 43 + 4 < 64)
  have h4 : 4 < 64 := by
    have hle : 4 ≤ 4 + k := Nat.le_add_right 4 k
    have hwidth' : 4 + k < 64 := by
      rw [Nat.add_comm] at hwidth
      exact hwidth
    exact Nat.lt_of_le_of_lt hle hwidth'
  have hpow : 2 ^ 4 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) h4
  have h16 : (16 : u64) = BitVec.twoPow 64 4 := by
    apply BitVec.eq_of_toNat_eq
    calc (16 : u64).toNat
        = 16 % 2 ^ 64 := BitVec.toNat_ofNat 16 64
      _ = 16 := Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)
      _ = 2 ^ 4 := rfl
      _ = 2 ^ 4 % 2 ^ 64 := (Nat.mod_eq_of_lt hpow).symm
      _ = (BitVec.twoPow 64 4).toNat := (BitVec.toNat_twoPow 64 4).symm
  
  set x' := chunkX >>> k
  set z' := chunkZ >>> k
  have hx' : x' <<< k = chunkX := ushiftRight_shiftLeft_of_le_ctz chunkX k hx
  have hz' : z' <<< k = chunkZ := ushiftRight_shiftLeft_of_le_ctz chunkZ k hz
  have h16x : (16 : u64) * chunkX = chunkX <<< 4 := by
    rw [h16]
    exact BitVec.twoPow_mul_eq_shiftLeft chunkX 4
  have h16z : (16 : u64) * chunkZ = chunkZ <<< 4 := by
    rw [h16]
    exact BitVec.twoPow_mul_eq_shiftLeft chunkZ 4
  have hxShift : chunkX <<< 4 = x' <<< (k + 4) := by
    conv_lhs => rw [← hx']
    exact (BitVec.shiftLeft_add x' k 4).symm
  have hzShift : chunkZ <<< 4 = z' <<< (k + 4) := by
    conv_lhs => rw [← hz']
    exact (BitVec.shiftLeft_add z' k 4).symm
  have hxmul : (16 * chunkX) * a = (x' * a) <<< (k + 4) := by
    rw [h16x, hxShift]
    exact shiftLeft_mul x' a (k + 4)
  have hzmul : (16 * chunkZ) * b = (z' * b) <<< (k + 4) := by
    rw [h16z, hzShift]
    exact shiftLeft_mul z' b (k + 4)
  have hL : 16 * chunkX * a + 16 * chunkZ * b = (x' * a + z' * b) <<< (k + 4) := by
    rw [hxmul, hzmul]
    exact (BitVec.shiftLeft_add_distrib (x := x' * a) (y := z' * b) (n := k + 4)).symm
  
  rw [hL, BitVec.getLsbD_shiftLeft]
  rw [decide_eq_true hj64, decide_eq_false (Nat.lt_asymm hj),
    Bool.not_false, Bool.true_and, Bool.true_and, ← Nat.sub_sub]

public theorem rowDiffEnergy_zero {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
    (hS : ∀ h l, S h l ^ 2 = 1) :
    rowDiffEnergy S 0 = ↑(2 ^ p) * ↑(2 ^ q) ^ 2 :=
by
  
  have hz : BitVec.ofFin (0 : Fin (2 ^ p)) = 0#p := by
    apply BitVec.eq_of_toNat_eq
    calc
      (BitVec.ofFin (0 : Fin (2 ^ p))).toNat = (0 : Fin (2 ^ p)).val :=
        BitVec.toNat_ofFin _
      _ = 0 := Fin.val_zero _
      _ = (0#p).toNat := (BitVec.toNat_zero).symm
  have hxor (h : Fin (2 ^ p)) : finXor h 0 = h := by
    unfold finXor
    rw [hz, BitVec.xor_zero, BitVec.toFin_ofFin]
  have hprod (h : Fin (2 ^ p)) (l : Fin (2 ^ q)) : S h l * S h l = 1 := by
    rw [← pow_two, hS h l]
  
  have hinner (h : Fin (2 ^ p)) :
      (∑ l : Fin (2 ^ q), S h l * S h l) = ↑(2 ^ q) := by
    rw [Finset.sum_eq_card_nsmul (fun l _ => hprod h l), Finset.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_two]
  unfold rowDiffEnergy
  simp_rw [hxor, hinner]
  
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_two]

public theorem rectangleForm_eq_rowInner {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ) :
    rectangleForm S =
      ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
        (∑ l : Fin (2 ^ q), S h l * S h' l) ^ 2 :=
by
  unfold rectangleForm
  
  
  let ψ : (Fin (2 ^ q) × Fin (2 ^ q)) → (Fin (2 ^ p) × Fin (2 ^ p)) → ℝ :=
    fun lp rp => (S rp.1 lp.1 * S rp.2 lp.1) * (S rp.1 lp.2 * S rp.2 lp.2)
  have hψ (l l' : Fin (2 ^ q)) (h h' : Fin (2 ^ p)) :
      ψ (l, l') (h, h') = (S h l * S h' l) * (S h l' * S h' l') := rfl
  calc
    ∑ l : Fin (2 ^ q), ∑ l' : Fin (2 ^ q),
        (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2
      = ∑ l : Fin (2 ^ q), ∑ l' : Fin (2 ^ q), ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          (S h l * S h l') * (S h' l * S h' l') := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ l : Fin (2 ^ q), ∑ l' : Fin (2 ^ q), ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          (S h l * S h' l) * (S h l' * S h' l') := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        exact mul_mul_mul_comm (S h l) (S h l') (S h' l) (S h' l')
    _ = ∑ l : Fin (2 ^ q), ∑ l' : Fin (2 ^ q), ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          ψ (l, l') (h, h') := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        exact (hψ l l' h h').symm
    _ = ∑ l : Fin (2 ^ q), ∑ l' : Fin (2 ^ q),
          ∑ rp : Fin (2 ^ p) × Fin (2 ^ p), ψ (l, l') rp := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        exact (Fintype.sum_prod_type (fun rp => ψ (l, l') rp)).symm
    _ = ∑ lp : Fin (2 ^ q) × Fin (2 ^ q),
          ∑ rp : Fin (2 ^ p) × Fin (2 ^ p), ψ lp rp :=
      (Fintype.sum_prod_type (fun lp => ∑ rp, ψ lp rp)).symm
    _ = ∑ rp : Fin (2 ^ p) × Fin (2 ^ p),
          ∑ lp : Fin (2 ^ q) × Fin (2 ^ q), ψ lp rp :=
      Finset.sum_comm
    _ = ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          ∑ lp : Fin (2 ^ q) × Fin (2 ^ q), ψ lp (h, h') :=
      Fintype.sum_prod_type (fun rp => ∑ lp, ψ lp rp)
    _ = ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          ∑ l : Fin (2 ^ q), ∑ l' : Fin (2 ^ q), ψ (l, l') (h, h') := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        exact Fintype.sum_prod_type (fun lp => ψ lp (h, h'))
    _ = ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          ∑ l : Fin (2 ^ q), ∑ l' : Fin (2 ^ q),
            (S h l * S h' l) * (S h l' * S h' l') := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        exact hψ l l' h h'
    _ = ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          (∑ l : Fin (2 ^ q), S h l * S h' l) ^ 2 := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        rw [pow_two, Finset.sum_mul_sum]

public theorem rowDiffEnergy_sum_eq_rowInner {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ) :
    (∑ Δ : Fin (2 ^ p), rowDiffEnergy S Δ) =
      ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
        (∑ l : Fin (2 ^ q), S h l * S h' l) ^ 2 :=
by
  unfold rowDiffEnergy
  
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro h _
  
  have hInv : Function.Involutive (fun Δ : Fin (2 ^ p) => finXor h Δ) := by
    intro Δ
    
    dsimp only [finXor]
    rw [BitVec.ofFin_toFin]
    rw [(BitVec.xor_assoc (BitVec.ofFin h) (BitVec.ofFin h) (BitVec.ofFin Δ)).symm]
    rw [BitVec.xor_self]
    
    
    rw [BitVec.zero_xor]
  exact Fintype.sum_bijective (fun Δ => finXor h Δ) (Function.Involutive.bijective hInv)
    (fun Δ => (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2)
    (fun h' => (∑ l : Fin (2 ^ q), S h l * S h' l) ^ 2) (fun _ => rfl)

public theorem rowGram_xor_decomposition {p q : Nat}
    (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
    (hS : ∀ h l, S h l ^ 2 = 1) :
    rowDiffEnergy S 0 = ↑(2 ^ p) * ↑(2 ^ q) ^ 2 ∧
      (∑ Δ : Fin (2 ^ p), rowDiffEnergy S Δ) = rectangleForm S ∧
      rectangleForm S = rowDiffEnergy S 0 +
        ∑ Δ ∈ (Finset.univ : Finset (Fin (2 ^ p))).erase 0, rowDiffEnergy S Δ :=
by
  have hZero : rowDiffEnergy S 0 = ↑(2 ^ p) * ↑(2 ^ q) ^ 2 :=
    rowDiffEnergy_zero S hS
  have hRow :
      (∑ Δ : Fin (2 ^ p), rowDiffEnergy S Δ) =
        ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          (∑ l : Fin (2 ^ q), S h l * S h' l) ^ 2 :=
    rowDiffEnergy_sum_eq_rowInner S
  have hRect :
      rectangleForm S =
        ∑ h : Fin (2 ^ p), ∑ h' : Fin (2 ^ p),
          (∑ l : Fin (2 ^ q), S h l * S h' l) ^ 2 :=
    rectangleForm_eq_rowInner S
  
  have hSum : (∑ Δ : Fin (2 ^ p), rowDiffEnergy S Δ) = rectangleForm S :=
    hRow.trans hRect.symm
  
  have hmem : (0 : Fin (2 ^ p)) ∈ (Finset.univ : Finset (Fin (2 ^ p))) :=
    Finset.mem_univ 0
  have hErase :
      (∑ Δ ∈ (Finset.univ : Finset (Fin (2 ^ p))).erase 0, rowDiffEnergy S Δ) +
          rowDiffEnergy S 0 =
        ∑ Δ : Fin (2 ^ p), rowDiffEnergy S Δ :=
    Finset.sum_erase_add (Finset.univ : Finset (Fin (2 ^ p))) (rowDiffEnergy S) hmem
  
  have hTail :
      rectangleForm S =
        rowDiffEnergy S 0 +
          ∑ Δ ∈ (Finset.univ : Finset (Fin (2 ^ p))).erase 0, rowDiffEnergy S Δ := by
    rw [← hSum, ← hErase]
    exact add_comm _ _
  exact ⟨hZero, hSum, hTail⟩

public theorem reducedSum_bit1_mod4 (cX' cZ' : u64)
    (hodd : cX'.toNat % 2 = 1 ∨ cZ'.toNat % 2 = 1) :
    ∃ σ : Bool, ∀ a b : u64, a.toNat % 2 = 1 → b.toNat % 2 = 1 →
      (cX' * a + cZ' * b).getLsbD 1 = (paritySelectBit cX' cZ' a b ^^ σ) :=
by
  
  have residueTable :
      ∀ (μ ν A B : Fin 4),
        (μ.val % 2 = 1 ∨ ν.val % 2 = 1) →
        A.val % 2 = 1 →
        B.val % 2 = 1 →
        decide (((μ.val * A.val + ν.val * B.val) % 4) / 2 % 2 = 1) =
          ((if ν.val % 2 = 0 then decide (A.val / 2 % 2 = 1)
            else if μ.val % 2 = 0 then decide (B.val / 2 % 2 = 1)
            else decide (A.val / 2 % 2 = 1) ^^ decide (B.val / 2 % 2 = 1)) ^^
           (if ν.val % 2 = 0 ∨ μ.val % 2 = 0 then
              decide (μ.val / 2 % 2 = 1) ^^ decide (ν.val / 2 % 2 = 1)
            else
              !(decide (μ.val / 2 % 2 = 1) ^^ decide (ν.val / 2 % 2 = 1)))) := by
    decide
  
  let σ : Bool :=
    if cZ'.toNat % 2 = 0 ∨ cX'.toNat % 2 = 0 then
      cX'.getLsbD 1 ^^ cZ'.getLsbD 1
    else
      !(cX'.getLsbD 1 ^^ cZ'.getLsbD 1)
  refine ⟨σ, ?_⟩
  intro a b ha hb
  have hdiv4 : 4 ∣ 2 ^ 64 := by decide
  
  have hbit (x : u64) : x.getLsbD 1 = decide ((x.toNat % 4) / 2 % 2 = 1) := by
    calc
      x.getLsbD 1 = x.toNat.testBit 1 := (BitVec.testBit_toNat x).symm
      _ = (x.toNat / 2).testBit 0 := Nat.testBit_succ x.toNat 0
      _ = decide ((x.toNat / 2) % 2 = 1) := Nat.testBit_zero (x.toNat / 2)
      _ = decide ((x.toNat % 4) / 2 % 2 = 1) :=
        decide_eq_decide.mpr (by omega)
  
  have hmul (x y : u64) :
      (x * y).toNat % 4 = ((x.toNat % 4) * (y.toNat % 4)) % 4 := by
    rw [BitVec.toNat_mul, Nat.mod_mod_of_dvd _ hdiv4, Nat.mul_mod]
  have hadd (x y : u64) :
      (x + y).toNat % 4 = (x.toNat % 4 + y.toNat % 4) % 4 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdiv4, Nat.add_mod]
  have hsum4 :
      (cX' * a + cZ' * b).toNat % 4 =
        ((cX'.toNat % 4) * (a.toNat % 4) + (cZ'.toNat % 4) * (b.toNat % 4)) % 4 := by
    rw [hadd (cX' * a) (cZ' * b), hmul cX' a, hmul cZ' b]
    exact (Nat.add_mod _ _ 4).symm
  let μ : Fin 4 := ⟨cX'.toNat % 4, Nat.mod_lt _ (by decide : 0 < 4)⟩
  let ν : Fin 4 := ⟨cZ'.toNat % 4, Nat.mod_lt _ (by decide : 0 < 4)⟩
  let A : Fin 4 := ⟨a.toNat % 4, Nat.mod_lt _ (by decide : 0 < 4)⟩
  let B : Fin 4 := ⟨b.toNat % 4, Nat.mod_lt _ (by decide : 0 < 4)⟩
  have hodd4 : μ.val % 2 = 1 ∨ ν.val % 2 = 1 := by
    rcases hodd with hX | hZ
    · left
      dsimp only [μ]
      omega
    · right
      dsimp only [ν]
      omega
  have hA2 : A.val % 2 = 1 := by
    dsimp only [A]
    omega
  have hB2 : B.val % 2 = 1 := by
    dsimp only [B]
    omega
  have hφ : paritySelectBit cX' cZ' a b =
      (if ν.val % 2 = 0 then decide (A.val / 2 % 2 = 1)
       else if μ.val % 2 = 0 then decide (B.val / 2 % 2 = 1)
       else decide (A.val / 2 % 2 = 1) ^^ decide (B.val / 2 % 2 = 1)) := by
    unfold paritySelectBit
    dsimp only [μ, ν, A, B]
    have hcz0 : (cZ'.toNat % 2 = 0) ↔ ((cZ'.toNat % 4) % 2 = 0) := by omega
    have hcx0 : (cX'.toNat % 2 = 0) ↔ ((cX'.toNat % 4) % 2 = 0) := by omega
    have ha1 : a.getLsbD 1 = decide ((a.toNat % 4) / 2 % 2 = 1) := hbit a
    have hb1 : b.getLsbD 1 = decide ((b.toNat % 4) / 2 % 2 = 1) := hbit b
    simp only [hcz0, hcx0, ha1, hb1]
  have hσeq : σ =
      (if ν.val % 2 = 0 ∨ μ.val % 2 = 0 then
          decide (μ.val / 2 % 2 = 1) ^^ decide (ν.val / 2 % 2 = 1)
       else
          !(decide (μ.val / 2 % 2 = 1) ^^ decide (ν.val / 2 % 2 = 1))) := by
    dsimp only [σ, μ, ν]
    have hcz0 : (cZ'.toNat % 2 = 0) ↔ ((cZ'.toNat % 4) % 2 = 0) := by omega
    have hcx0 : (cX'.toNat % 2 = 0) ↔ ((cX'.toNat % 4) % 2 = 0) := by omega
    have hx1 : cX'.getLsbD 1 = decide ((cX'.toNat % 4) / 2 % 2 = 1) := hbit cX'
    have hz1 : cZ'.getLsbD 1 = decide ((cZ'.toNat % 4) / 2 % 2 = 1) := hbit cZ'
    simp only [hcz0, hcx0, hx1, hz1]
  have hclose := residueTable μ ν A B hodd4 hA2 hB2
  rw [hbit, hsum4, hφ, hσeq]
  exact hclose

public theorem decorationSign_eq_neg_world_mul_linear (k hBits lBits j : Nat) (lowBits chunkX chunkZ : u64)
    (hshift : ∀ a b : u64,
      (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
        ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4))
    (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)) :
    decorationSign k hBits lBits j lowBits chunkX chunkZ h l =
      - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) *
        reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l :=
by
  set w := splitWorldSeed k hBits lBits lowBits h l with hw
  
  have hsign :
      decorationSign k hBits lBits j lowBits chunkX chunkZ h l =
        bitSign ((decorationSeed w chunkX chunkZ).getLsbD j) := by
    simp only [decorationSign, decorationSeedBitMatrix, bitSign, hw]
  
  
  
  let s0 := xSetSeed w
  let a0 := (nextLongJ s0).1
  let s1 := (nextLongJ s0).2
  let b0 := (nextLongJ s1).1
  have hpair : decorationOddPair w = (a0 ||| 1, b0 ||| 1) := rfl
  have hseed :
      decorationSeed w chunkX chunkZ =
        (16 * chunkX * (a0 ||| 1) + 16 * chunkZ * (b0 ||| 1)) ^^^ w := rfl
  
  have hxor (b1 b2 : Bool) : bitSign (b1 ^^ b2) = -(bitSign b1 * bitSign b2) := by
    cases b1 <;> cases b2 <;> simp only [bitSign, Bool.xor] <;> norm_num
  
  have hlin :
      bitSign ((16 * chunkX * (decorationOddPair w).1 +
          16 * chunkZ * (decorationOddPair w).2).getLsbD j) =
        reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
    unfold reducedLinearSign
    apply congrArg bitSign
    rw [hshift (decorationOddPair w).1 (decorationOddPair w).2]
    unfold reducedLinearBit
    rw [hw]
  calc
    decorationSign k hBits lBits j lowBits chunkX chunkZ h l
        = bitSign ((decorationSeed w chunkX chunkZ).getLsbD j) := hsign
    _ = bitSign (((16 * chunkX * (decorationOddPair w).1 +
          16 * chunkZ * (decorationOddPair w).2).getLsbD j) ^^ w.getLsbD j) := by
          rw [hseed, BitVec.getLsbD_xor, hpair]
    _ = - (bitSign ((16 * chunkX * (decorationOddPair w).1 +
          16 * chunkZ * (decorationOddPair w).2).getLsbD j) *
          bitSign (w.getLsbD j)) := hxor _ _
    _ = - (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l *
          bitSign (w.getLsbD j)) := by rw [hlin]
    _ = reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l *
          (- bitSign (w.getLsbD j)) := by rw [← mul_neg]
    _ = (- bitSign (w.getLsbD j)) *
          reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
          rw [mul_comm]

public theorem decoration_energy_eq_linearForm (k : Nat) (lowBits chunkX chunkZ : u64)
    (hk : k = min chunkX.ctz.toNat chunkZ.ctz.toNat)
    (hBits lBits : Nat) (hsplit : hBits + lBits = 59 - k)
    (hh : 8 ≤ hBits) (hl : 8 ≤ lBits)
    (j : Nat) (hj_lo : 5 + k ≤ j) (hj_hi : j < 64)
    (hworld : ∀ (h : Fin (2 ^ hBits)) (l : Fin (2 ^ lBits)),
      (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
        if j < 5 + k + lBits then l.val.testBit (j - 5 - k)
        else h.val.testBit (j - 5 - k - lBits))
    (hshift : ∀ a b : u64,
      (16 * chunkX * a + 16 * chunkZ * b).getLsbD j =
        ((chunkX >>> k) * a + (chunkZ >>> k) * b).getLsbD (j - k - 4))
    (Δ : Fin (2 ^ hBits)) :
    rowDiffEnergy (decorationSign k hBits lBits j lowBits chunkX chunkZ) Δ =
      rowDiffEnergy (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ) Δ :=
by
  have _ := hk
  have _ := hsplit
  have _ := hh
  have _ := hl
  have _ := hj_lo
  have _ := hj_hi
  
  have hbitSq (b : Bool) : bitSign b ^ 2 = 1 := by
    cases b <;> simp only [bitSign] <;> norm_num
  have hnegSq (b : Bool) : (-bitSign b) ^ 2 = 1 := by
    rw [neg_sq]
    exact hbitSq b
  have hSlin :
      ∀ h l, reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l ^ 2 = 1 := by
    intro h l
    simpa only [reducedLinearSign] using hbitSq _
  
  
  
  
  have signMatrix_rowColumn_invariant {p q : Nat}
      (S : Fin (2 ^ p) → Fin (2 ^ q) → ℝ)
      (hS : ∀ h l, S h l ^ 2 = 1)
      (σ : Fin (2 ^ p) → ℝ) (τ : Fin (2 ^ q) → ℝ)
      (hσ : ∀ h, σ h ^ 2 = 1) (hτ : ∀ l, τ l ^ 2 = 1) :
      (∀ Δ, rowDiffEnergy (fun h l => σ h * τ l * S h l) Δ = rowDiffEnergy S Δ) ∧
        rectangleForm (fun h l => σ h * τ l * S h l) = rectangleForm S := by
    have _ := hS
    have row_inner_scale (h₁ h₂ : Fin (2 ^ p)) :
        (∑ l : Fin (2 ^ q), (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l)) =
          (σ h₁ * σ h₂) * ∑ l : Fin (2 ^ q), S h₁ l * S h₂ l := by
      have hpoint : ∀ l : Fin (2 ^ q),
          (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l) =
            (σ h₁ * σ h₂) * (S h₁ l * S h₂ l) := by
        intro l
        have hτl : τ l * τ l = 1 := by
          rw [← pow_two]
          exact hτ l
        calc
          (σ h₁ * τ l * S h₁ l) * (σ h₂ * τ l * S h₂ l)
              = (σ h₁ * σ h₂) * ((τ l * τ l) * (S h₁ l * S h₂ l)) := by ring
          _ = (σ h₁ * σ h₂) * (1 * (S h₁ l * S h₂ l)) := by rw [hτl]
          _ = (σ h₁ * σ h₂) * (S h₁ l * S h₂ l) := by rw [one_mul]
      refine Eq.trans (Finset.sum_congr rfl fun l _ => hpoint l) ?_
      rw [← Finset.mul_sum]
    have column_inner_scale (l₁ l₂ : Fin (2 ^ q)) :
        (∑ h : Fin (2 ^ p), (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂)) =
          (τ l₁ * τ l₂) * ∑ h : Fin (2 ^ p), S h l₁ * S h l₂ := by
      have hpoint : ∀ h : Fin (2 ^ p),
          (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂) =
            (τ l₁ * τ l₂) * (S h l₁ * S h l₂) := by
        intro h
        have hσh : σ h * σ h = 1 := by
          rw [← pow_two]
          exact hσ h
        calc
          (σ h * τ l₁ * S h l₁) * (σ h * τ l₂ * S h l₂)
              = (σ h * σ h) * ((τ l₁ * τ l₂) * (S h l₁ * S h l₂)) := by ring
          _ = 1 * ((τ l₁ * τ l₂) * (S h l₁ * S h l₂)) := by rw [hσh]
          _ = (τ l₁ * τ l₂) * (S h l₁ * S h l₂) := by rw [one_mul]
      refine Eq.trans (Finset.sum_congr rfl fun h _ => hpoint h) ?_
      rw [← Finset.mul_sum]
    refine And.intro ?_ ?_
    · intro Δ
      unfold rowDiffEnergy
      apply Finset.sum_congr rfl
      intro h _
      rw [row_inner_scale h (finXor h Δ)]
      calc
        ((σ h * σ (finXor h Δ)) *
            ∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2
            = (σ h * σ (finXor h Δ)) ^ 2 *
                (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [mul_pow]
        _ = (σ h ^ 2 * σ (finXor h Δ) ^ 2) *
                (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [mul_pow]
        _ = (1 * 1) *
                (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [hσ h, hσ (finXor h Δ)]
        _ = 1 * (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [one_mul]
        _ = (∑ l : Fin (2 ^ q), S h l * S (finXor h Δ) l) ^ 2 := by
              rw [one_mul]
    · unfold rectangleForm
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro l' _
      rw [column_inner_scale l l']
      calc
        ((τ l * τ l') * ∑ h : Fin (2 ^ p), S h l * S h l') ^ 2
            = (τ l * τ l') ^ 2 * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [mul_pow]
        _ = (τ l ^ 2 * τ l' ^ 2) * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [mul_pow]
        _ = (1 * 1) * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [hτ l, hτ l']
        _ = 1 * (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [one_mul]
        _ = (∑ h : Fin (2 ^ p), S h l * S h l') ^ 2 := by
              rw [one_mul]
  
  suffices
      ∃ (σ : Fin (2 ^ hBits) → ℝ) (τ : Fin (2 ^ lBits) → ℝ),
        (∀ h, σ h ^ 2 = 1) ∧
        (∀ l, τ l ^ 2 = 1) ∧
          decorationSign k hBits lBits j lowBits chunkX chunkZ =
            fun h l =>
              σ h * τ l *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l by
    obtain ⟨σ, τ, hσ, hτ, hfun⟩ := this
    have hinv :=
      (signMatrix_rowColumn_invariant
        (reducedLinearSign k hBits lBits j lowBits chunkX chunkZ)
        hSlin σ τ hσ hτ).1 Δ
    rw [hfun]
    exact hinv
  by_cases hj : j < 5 + k + lBits
  · 
    refine ⟨fun _ => 1, fun l => - bitSign (l.val.testBit (j - 5 - k)), ?_, ?_, ?_⟩
    · intro _
      show (1 : ℝ) ^ 2 = 1
      norm_num
    · intro l
      exact hnegSq (l.val.testBit (j - 5 - k))
    · funext h l
      have hpoint :=
        decorationSign_eq_neg_world_mul_linear k hBits lBits j lowBits chunkX chunkZ
          hshift h l
      have hw : (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
          l.val.testBit (j - 5 - k) := by
        simpa [hj] using hworld h l
      have hfactor :
          - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) =
            (fun _ => (1 : ℝ)) h *
              (fun l => - bitSign (l.val.testBit (j - 5 - k))) l := by
        rw [hw]
        show - bitSign (l.val.testBit (j - 5 - k)) =
          1 * (- bitSign (l.val.testBit (j - 5 - k)))
        rw [one_mul]
      calc
        decorationSign k hBits lBits j lowBits chunkX chunkZ h l
            = - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              exact hpoint
          _ = ((fun _ => (1 : ℝ)) h *
                (fun l => - bitSign (l.val.testBit (j - 5 - k))) l) *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              rw [hfactor]
          _ = (fun _ => (1 : ℝ)) h *
                (fun l => - bitSign (l.val.testBit (j - 5 - k))) l *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              rfl
  · 
    refine ⟨fun h => - bitSign (h.val.testBit (j - 5 - k - lBits)), fun _ => 1, ?_, ?_, ?_⟩
    · intro h
      exact hnegSq (h.val.testBit (j - 5 - k - lBits))
    · intro _
      show (1 : ℝ) ^ 2 = 1
      norm_num
    · funext h l
      have hpoint :=
        decorationSign_eq_neg_world_mul_linear k hBits lBits j lowBits chunkX chunkZ
          hshift h l
      have hw : (splitWorldSeed k hBits lBits lowBits h l).getLsbD j =
          h.val.testBit (j - 5 - k - lBits) := by
        simpa [hj] using hworld h l
      have hfactor :
          - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) =
            (fun h => - bitSign (h.val.testBit (j - 5 - k - lBits))) h *
              (fun _ => (1 : ℝ)) l := by
        rw [hw]
        show - bitSign (h.val.testBit (j - 5 - k - lBits)) =
          - bitSign (h.val.testBit (j - 5 - k - lBits)) * 1
        rw [mul_one]
      calc
        decorationSign k hBits lBits j lowBits chunkX chunkZ h l
            = - bitSign ((splitWorldSeed k hBits lBits lowBits h l).getLsbD j) *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              exact hpoint
          _ = ((fun h => - bitSign (h.val.testBit (j - 5 - k - lBits))) h *
                (fun _ => (1 : ℝ)) l) *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              rw [hfactor]
          _ = (fun h => - bitSign (h.val.testBit (j - 5 - k - lBits))) h *
                (fun _ => (1 : ℝ)) l *
                reducedLinearSign k hBits lBits j lowBits chunkX chunkZ h l := by
              rfl

public theorem signExtend32_toNat_mod (x : BitVec 32) :
    (x.signExtend 64).toNat % 2 ^ 32 = x.toNat :=
by
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  cases x.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact Nat.mod_eq_of_lt hlt
  · simp only [↓reduceIte]
    have hdiff : 2 ^ 64 - 2 ^ 32 = 2 ^ 32 * (2 ^ 32 - 1) := by
      have hpow : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by
        rw [← Nat.pow_add]
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow]
    rw [hdiff, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hlt

public theorem shiftLeft32_add_toNat_mod (u v : u64) :
    ((u <<< 32) + v).toNat % 2 ^ 32 = v.toNat % 2 ^ 32 :=
by
  have hdiv : 2 ^ 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by decide)
  have hshift : (u <<< 32).toNat % 2 ^ 32 = 0 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod_left]
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, hshift, Nat.zero_add, Nat.mod_mod]

public theorem oddPair_bit1_eq_bit33 (w : u64) :
    (decorationOddPair w).1.getLsbD 1 = (secondNext64 w).getLsbD 33 ∧
      (decorationOddPair w).2.getLsbD 1 = (fourthNext64 w).getLsbD 33 :=
by
  
  have hhigh (o : u64) :
      ((o >>> 32).truncate 32).getLsbD 1 = o.getLsbD 33 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    rw [decide_eq_true (by decide : (1 : Nat) < 32), Bool.true_and]
  
  have hor (x : u64) : (x ||| (1 : u64)).getLsbD 1 = x.getLsbD 1 := by
    rw [BitVec.getLsbD_or]
    have hone : (1 : u64).getLsbD 1 = false := by
      rw [show (1 : u64) = 1#64 from rfl, BitVec.getLsbD_one]
      rw [decide_eq_true (by decide : (0 : Nat) < 64)]
      rw [decide_eq_false (by decide : ¬ (1 : Nat) = 0), Bool.and_false]
    rw [hone, Bool.or_false]
  
  have hpack (a b : u64) :
      ((((a >>> 32).truncate 32).signExtend 64 <<< 32) +
          ((b >>> 32).truncate 32).signExtend 64).getLsbD 1 =
        b.getLsbD 33 := by
    have hmod :
        ((((a >>> 32).truncate 32).signExtend 64 <<< 32) +
            ((b >>> 32).truncate 32).signExtend 64).toNat % 2 ^ 32 =
          ((b >>> 32).truncate 32).toNat := by
      rw [shiftLeft32_add_toNat_mod, signExtend32_toNat_mod]
    conv_lhs => rw [← BitVec.testBit_toNat]
    have hbit :
        ((((a >>> 32).truncate 32).signExtend 64 <<< 32) +
            ((b >>> 32).truncate 32).signExtend 64).toNat.testBit 1 =
          ((b >>> 32).truncate 32).getLsbD 1 := by
      have hcong := congrArg (fun n => n.testBit 1) hmod
      rw [Nat.testBit_mod_two_pow] at hcong
      rw [decide_eq_true (by decide : (1 : Nat) < 32), Bool.true_and,
        BitVec.testBit_toNat] at hcong
      exact hcong
    rw [hbit, hhigh b]
  
  
  
  
  
  let s0 : u64 × u64 := xSetSeed w
  let o1 : u64 := (next64.run s0).1
  let s1 : u64 × u64 := (next64.run s0).2
  let o2 : u64 := (next64.run s1).1
  let s2 : u64 × u64 := (next64.run s1).2
  let o3 : u64 := (next64.run s2).1
  let s3 : u64 × u64 := (next64.run s2).2
  let o4 : u64 := (next64.run s3).1
  let pack (a b : u64) : u64 :=
    (((a >>> 32).truncate 32).signExtend 64 <<< 32) +
      ((b >>> 32).truncate 32).signExtend 64
  have hsecond : secondNext64 w = o2 := by
    unfold secondNext64
    rfl
  have hfourth : fourthNext64 w = o4 := by
    unfold fourthNext64
    rfl
  have hdec1 : (decorationOddPair w).1 = pack o1 o2 ||| (1 : u64) := by
    unfold decorationOddPair nextLongJ
    rfl
  have hdec2 : (decorationOddPair w).2 = pack o3 o4 ||| (1 : u64) := by
    unfold decorationOddPair nextLongJ
    rfl
  refine ⟨?_, ?_⟩
  · calc (decorationOddPair w).1.getLsbD 1
        = (pack o1 o2 ||| (1 : u64)).getLsbD 1 := by rw [hdec1]
      _ = (pack o1 o2).getLsbD 1 := hor _
      _ = o2.getLsbD 33 := hpack o1 o2
      _ = (secondNext64 w).getLsbD 33 := by rw [← hsecond]
  · calc (decorationOddPair w).2.getLsbD 1
        = (pack o3 o4 ||| (1 : u64)).getLsbD 1 := by rw [hdec2]
      _ = (pack o3 o4).getLsbD 1 := hor _
      _ = o4.getLsbD 33 := hpack o3 o4
      _ = (fourthNext64 w).getLsbD 33 := by rw [← hfourth]

