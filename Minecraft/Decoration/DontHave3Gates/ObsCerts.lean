module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.DontHave3Gates.CircuitModel
public import Mathlib.Data.Finset.Card
import Minecraft.Decoration.SeedSpace
import Minecraft.Reference
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

/-!
# Observation Obstruction Properties and Empirical Certificates

This module defines the abstract pseudorandomness properties (`HighBitObsProps`,
`OddParityObsProps`, `EvenParityObsProps`) needed by the 3-gate impossibility proofs, proves the
exact low-bit copying shells (`decorationObs_low4`, `decorationObs_low5`) for arbitrary chunk
coordinates, and verifies the concrete empirical tables (`oddObsTable`, `evenObsTable`, `neTable`,
`dualRows`) certifying `(1, 0)` and `(1, 1)`.
-/

/-! ### Universal Low-Bit Shells -/

lemma decorationObs_getLsbD_low (chunkX chunkZ w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs chunkX chunkZ w).getLsbD j =
      (w.getLsbD j ^^ (16 * chunkX + 16 * chunkZ).getLsbD j) := by
  have h := decorationSeed_xor_mask_setWidth w chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hb := congrArg (fun v => v.getLsbD j) h
  have hj5 : j < 0 + 5 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true, Bool.true_and] at hb
  rw [decorationObs, ← hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- For any chunk coordinates, `16 * chunkX + 16 * chunkZ` is a multiple of 16, so
`decorationObs chunkX chunkZ w` copies the low 4 bits of `w` verbatim. -/
public lemma decorationObs_low4 (chunkX chunkZ w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs chunkX chunkZ w).getLsbD j = w.getLsbD j := by
  have hmod : ((16 : u64) * chunkX + 16 * chunkZ).toNat % 2 ^ 4 = 0 := by
    have h16 : (16 : u64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_mul, h16]
    omega
  have hbit := congrArg (Nat.testBit · j) hmod
  rw [Nat.testBit_mod_two_pow] at hbit
  have h16 : ((16 : u64) * chunkX + 16 * chunkZ).getLsbD j = false := by
    rw [← BitVec.testBit_toNat]
    simpa [hj] using hbit
  rw [decorationObs_getLsbD_low chunkX chunkZ w j (by omega), h16, Bool.xor_false]

/-- When `chunkX` and `chunkZ` have the same parity, `16 * chunkX + 16 * chunkZ` is a
multiple of 32, so `decorationObs chunkX chunkZ w` copies the low 5 bits of `w` verbatim. -/
public lemma decorationObs_low5 (chunkX chunkZ : u64) (hpar : chunkX.getLsbD 0 = chunkZ.getLsbD 0)
    (w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs chunkX chunkZ w).getLsbD j = w.getLsbD j := by
  have hpar' : chunkX.toNat % 2 = chunkZ.toNat % 2 := by
    simp only [← BitVec.testBit_toNat, Nat.testBit_zero, decide_eq_decide] at hpar
    omega
  have hmod : ((16 : u64) * chunkX + 16 * chunkZ).toNat % 2 ^ 5 = 0 := by
    have h16 : (16 : u64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_mul, h16]
    omega
  have hbit := congrArg (Nat.testBit · j) hmod
  rw [Nat.testBit_mod_two_pow] at hbit
  have h32 : ((16 : u64) * chunkX + 16 * chunkZ).getLsbD j = false := by
    rw [← BitVec.testBit_toNat]
    simpa [hj] using hbit
  rw [decorationObs_getLsbD_low chunkX chunkZ w j hj, h32, Bool.xor_false]

/-! ### Abstract High-Bit Obstruction Interfaces -/

public structure HighBitObsProps (obs : u64 → u64) (t nZero nOne nXor : ℕ) : Prop where
  highBits_zero_obs_true : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ nZero + 2 →
    (∀ p ∈ S, t ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = true
  highBits_one_obs_false : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ nOne + 2 →
    (∀ p ∈ S, t ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = false
  highBits_zero_obs_xor : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ nXor + 2 →
    (∀ p ∈ S, t ≤ p.val) → i ≠ j → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val ≠ (obs w).getLsbD j.val

section HighBitCorollaries

variable {obs : u64 → u64} {t nZero nOne nXor : ℕ}

public lemma HighBitObsProps.highBit_zero_obs_true (hobs : HighBitObsProps obs t nZero nOne nXor)
    {x : Fin 64} (hx : t ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {x} i
    (by rw [Finset.card_singleton]; omega) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

public lemma HighBitObsProps.highPair_flip (hobs : HighBitObsProps obs t nZero nOne nXor)
    (b : Bool) {a m : Fin 64} (ha : t ≤ a.val) (hm : t ≤ m.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD a.val = b ∧ w.getLsbD m.val = b ∧ (obs w).getLsbD i.val = !b := by
  have hmem : ∀ p ∈ ({a, m} : Finset (Fin 64)), t ≤ p.val := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ha
    · rw [Finset.mem_singleton.mp hp]; exact hm
  cases b
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {a, m} i
      (Finset.card_le_two.trans (by omega)) hmem
    exact ⟨w, hw a (Finset.mem_insert_self a {m}),
      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), hi⟩
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false {a, m} i
      (Finset.card_le_two.trans (by omega)) hmem
    exact ⟨w, hw a (Finset.mem_insert_self a {m}),
      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), hi⟩

public lemma HighBitObsProps.obs_and_ne_highBit (hobs : HighBitObsProps obs t nZero nOne nXor)
    (i x : Fin 64) (hx : t ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := hobs.highBits_one_obs_false {x} i (by simp) (by simpa using hx)
  have hspec := h w
  rw [hi, hhigh x (Finset.mem_singleton_self x), Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

public lemma HighBitObsProps.obs_bin_zeroOnLow_ne_highBit
    (hobs : HighBitObsProps obs t nZero nOne nXor)
    {a i : Fin 64} (ha : t ≤ a.val) (isXor : Bool) (Y : u64 → Bool)
    (S : Finset (Fin 64)) (hScard : S.card ≤ nZero + 1) (hShigh : ∀ p ∈ S, t ≤ p.val)
    (hY : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := by
  cases isXor
  · exact hobs.obs_and_ne_highBit i a ha Y fun w => by rw [hval w, boolBin_false]
  · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true (insert a S) i
      ((Finset.card_insert_le a S).trans (by omega))
      (fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ha
        · exact hShigh p hp)
    have h := hval w
    rw [hY w (fun p hp => hlow p (Finset.mem_insert_of_mem hp)),
      hlow a (Finset.mem_insert_self a S), hi, boolBin_true] at h
    exact Bool.noConfusion h

public lemma HighBitObsProps.obs_bin_seedBit_impossible
    (hobs : HighBitObsProps obs t nZero nOne nXor)
    {a m i : Fin 64} (ha : t ≤ a.val) (hm : t ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False :=
  hobs.obs_bin_zeroOnLow_ne_highBit ha isXor (fun w => w.getLsbD m.val) {m}
    (by rw [Finset.card_singleton]; omega) (by simpa using hm)
    (fun w hw => hw m (Finset.mem_singleton_self m)) hval

public lemma HighBitObsProps.obs_xor_obs_ne_highBit (hobs : HighBitObsProps obs t nZero nOne nXor)
    (i j k : Fin 64) (hk : t ≤ k.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) = w.getLsbD k.val := by
  intro h
  by_cases hij : i = j
  · subst hij
    have htp := h (BitVec.twoPow 64 k.val)
    simp only [Bool.xor_self, twoPow_getLsbD, decide_true] at htp
    exact Bool.noConfusion htp
  · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {k} i j
      (by rw [Finset.card_singleton]; omega) (by simpa using hk) hij
    have hw := h w
    rw [hhigh k (Finset.mem_singleton_self k)] at hw
    exact hne ((by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ hw)

public lemma HighBitObsProps.obs_ne_xor_lowHighBits (hobs : HighBitObsProps obs t nZero nOne nXor)
    (hlow : ∀ (w : u64) (j : ℕ), j < t → (obs w).getLsbD j = w.getLsbD j)
    (i lo hi : Fin 64) (hlo : lo.val < t) (hhi : t ≤ hi.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD lo.val ^^ w.getLsbD hi.val) := by
  intro h
  by_cases hio : i = lo
  · subst hio
    have hw := h (BitVec.twoPow 64 hi.val)
    rw [hlow _ _ hlo, twoPow_getLsbD hi i, twoPow_getLsbD hi hi,
      decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl] at hw
    exact Bool.noConfusion hw
  · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {hi} i lo (by simp)
      (by simpa using hhi) hio
    have hw := h w
    rw [hhigh hi (Finset.mem_singleton_self hi), Bool.xor_false, ← hlow _ _ hlo] at hw
    exact hne hw

public lemma HighBitObsProps.obs_xor_obs_ne_xor_highSeedBits
    (hobs : HighBitObsProps obs t nZero nOne nXor)
    (i₀ i₁ a b : Fin 64) (ha : t ≤ a.val) (hb : t ≤ b.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := by
  intro h
  by_cases hi : i₀ = i₁
  · subst hi
    have htp := h (BitVec.twoPow 64 a.val)
    simp only [Bool.xor_self, twoPow_getLsbD, decide_true, decide_eq_false hab.symm,
      Bool.xor_false] at htp
    exact Bool.noConfusion htp
  · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {a, b} i₀ i₁
      (Finset.card_le_two.trans (by omega))
      (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                      · exact ha
                      · rw [Finset.mem_singleton.mp hp]; exact hb) hi
    have hw := h w
    rw [hhigh a (Finset.mem_insert_self a {b}),
      hhigh b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Bool.xor_false] at hw
    exact hne ((by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ hw)

end HighBitCorollaries

public structure OddParityObsProps (obs : u64 → u64) : Prop
    extends HighBitObsProps obs 4 1 0 0 where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  bit4_one_hiBit_zero_obs_false : ∀ (h i : Fin 64), 5 ≤ h.val → ∃ w : u64,
    w.getLsbD 4 = true ∧ w.getLsbD h.val = false ∧ (obs w).getLsbD i.val = false
  hiBits_zero_obs_and : ∀ (a m i j : Fin 64), 5 ≤ a.val → 5 ≤ m.val → ∃ w : u64,
    w.getLsbD a.val = false ∧ w.getLsbD m.val = false ∧
      (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  highBit_ne_and_zero : ∀ l i x : Fin 64, 4 ≤ x.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD x.val ∧ (obs w).getLsbD i.val = false

public lemma OddParityObsProps.hiBit_zero_obs_false {obs : u64 → u64}
    (hobs : OddParityObsProps obs) (k i : Fin 64) (hk : 5 ≤ k.val) :
    ∃ w : u64, w.getLsbD k.val = false ∧ (obs w).getLsbD i.val = false :=
  let ⟨w, _, hk0, hi0⟩ := hobs.bit4_one_hiBit_zero_obs_false k i hk; ⟨w, hk0, hi0⟩

public structure EvenParityObsProps (obs : u64 → u64) : Prop
    extends HighBitObsProps obs 5 3 7 1 where
  low_lt5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j
  highBits_zero_obs_false : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = false
  highBits_one_obs_true : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 9 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = true
  lowBit_zero_highBits_zero_obs_true : ∀ (b₀ i : Fin 64) (S : Finset (Fin 64)),
    b₀.val < 5 → 5 ≤ i.val → S.card ≤ 4 → (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      w.getLsbD b₀.val = false ∧ (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = true
  lowBit_one_hiObs_false : ∀ (b₀ m i : Fin 64), b₀.val < 5 → 5 ≤ m.val → 5 ≤ i.val → ∃ w : u64,
    w.getLsbD b₀.val = true ∧ w.getLsbD m.val = false ∧ (obs w).getLsbD i.val = false
  lowBit_one_highBits_one_hiObs_false : ∀ (b₀ i : Fin 64) (S : Finset (Fin 64)), b₀.val < 5 →
    5 ≤ i.val → S.card ≤ 1 → (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      w.getLsbD b₀.val = true ∧ (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = false
  highBits_zero_obs_and : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧
        (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  hiBit_obs_eq : ∀ (b : Bool) (k i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val = b ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val
  hiBit_ne_obs_and_zero : ∀ (c : Bool) (k l i : Fin 64), 5 ≤ k.val → ∃ w : u64,
    ((obs w).getLsbD l.val ^^ c) ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = false
  hiBit_ne_obs_and_obs_eq : ∀ (k l i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val
  hiBit_ne_obs_xor_and_zero : ∀ (k l p i : Fin 64), 5 ≤ k.val → l ≠ p → ∃ w : u64,
    ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
      (obs w).getLsbD i.val = false
  highBits_zero_obs_true_false : ∀ (S : Finset (Fin 64)) (l i : Fin 64), S.card ≤ 2 →
    (∀ p ∈ S, 5 ≤ p.val) → l ≠ i → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧
        (obs w).getLsbD l.val = true ∧ (obs w).getLsbD i.val = false
  highBits_ne_obs_false : ∀ (a m l : Fin 64), 5 ≤ a.val → 5 ≤ m.val → a ≠ m → ∃ w : u64,
    w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false
  highBits_one_obs_pattern : ∀ (S : Finset (Fin 64)) (i j : Fin 64) (x y : Bool), S.card ≤ 9 →
    (∀ p ∈ S, 5 ≤ p.val) → i ≠ j → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = x ∧ (obs w).getLsbD j.val = y
  highBits_one_obs_zero_zero : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ 9 →
    (∀ p ∈ S, 5 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧
        (obs w).getLsbD i.val = false ∧ (obs w).getLsbD j.val = false
  tripleAffine_ne_highBit : ∀ (k i₀ i₁ i₂ : Fin 64) (c : Bool), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠
      ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^ (obs w).getLsbD i₂.val ^^ c)
  quadAffine_ne_highBit : ∀ (k i₀ i₁ i₂ i₃ : Fin 64) (c : Bool), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠
      ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^
        (obs w).getLsbD i₂.val ^^ (obs w).getLsbD i₃.val ^^ c)
  tripleXor_ne_xor_highBits : ∀ (a m i₀ i₁ i₂ : Fin 64), 5 ≤ a.val → 5 ≤ m.val →
    i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ → ∃ w : u64,
      (w.getLsbD a.val ^^ w.getLsbD m.val) ≠
        ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val ^^ (obs w).getLsbD i₂.val)

/--
Parity-dispatched obstruction properties for `decorationObs chunkX chunkZ`.
When `chunkX` and `chunkZ` have opposite parity (`chunkX + chunkZ` odd), bit 4 of
`16 * chunkX + 16 * chunkZ` is `1` and `OddParityObsProps` applies; when both are odd
(`chunkX + chunkZ` even), the low 5 bits are copied verbatim and `EvenParityObsProps` applies.
-/
@[expose] public def DecorationObsProps (chunkX chunkZ : u64) : Prop :=
  if chunkX.getLsbD 0 = chunkZ.getLsbD 0 then
    EvenParityObsProps (decorationObs chunkX chunkZ)
  else
    OddParityObsProps (decorationObs chunkX chunkZ)

/-! ### Empirical Seed Tables and Bitmask Checkers -/

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
  have hofNat : ∀ n < 2 ^ 5, (BitVec.ofNat 64 n).getLsbD k = false := fun n hn => by
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two hk5)),
      Bool.and_false]
  unfold seed64
  split_ifs with h
  · rw [hofNat _ (by omega), decide_eq_false (by omega)]
  · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hofNat _ (by omega),
      decide_eq_true hk, Bool.xor_false, decide_eq_true (by omega)]

lemma seed64_getLsbD_four :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := by
  decide

lemma seed64_getLsbD_highConst {r p : Fin 64} {b : Bool} (hp : 4 ≤ p.val)
    (h4 : decide (16 ≤ r.val ∧ r.val < 48) = b) (hhi : decide (32 ≤ r.val) = b) :
    (seed64 r).getLsbD p.val = b := by
  rcases (show p.val = 4 ∨ 5 ≤ p.val by omega) with hp4 | hp5
  · rw [hp4, seed64_getLsbD_four, h4]
  · rw [seed64_getLsbD_hi r p.val hp5 p.isLt, hhi]

lemma seed64_getLsbD_lo (r : Fin 64) (hr : r.val < 32) (k : ℕ) (hk : k < 5) :
    (seed64 r).getLsbD k = r.val.testBit k := by
  simp only [seed64, hr, ↓reduceIte, BitVec.getLsbD_ofNat, show k < 64 by omega,
    decide_true, Bool.true_and]

lemma seed64_getLsbD_lo_hi (r : Fin 64) (hr : 32 ≤ r.val) (k : ℕ) (hk : k < 5) :
    (seed64 r).getLsbD k = !(r.val - 32).testBit k := by
  simp only [seed64, show ¬ r.val < 32 by omega, ↓reduceIte, BitVec.getLsbD_xor,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, show k < 64 by omega, decide_true,
    Bool.true_and, Bool.true_xor]

def obsBatchIdx (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma seed64_table_eq (f : u64 → u64) (tbl : Vector u64 64)
    (h₀ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 0 (by decide) r)) = tbl[obsBatchIdx 0 (by decide) r])
    (h₁ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 16 (by decide) r)) = tbl[obsBatchIdx 16 (by decide) r])
    (h₂ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 32 (by decide) r)) = tbl[obsBatchIdx 32 (by decide) r])
    (h₃ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 48 (by decide) r)) = tbl[obsBatchIdx 48 (by decide) r]) :
    ∀ r : Fin 64, f (seed64 r) = tbl[r] := by
  intro r
  by_cases h16 : r.val < 16
  · have hr : r = obsBatchIdx 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [obsBatchIdx])
    rw [hr]; exact h₀ ⟨r.val, h16⟩
  · by_cases h32 : r.val < 32
    · have hr : r = obsBatchIdx 16 (by decide) ⟨r.val - 16, by omega⟩ :=
        Fin.ext (by simp [obsBatchIdx]; omega)
      rw [hr]; exact h₁ ⟨r.val - 16, by omega⟩
    · by_cases h48 : r.val < 48
      · have hr : r = obsBatchIdx 32 (by decide) ⟨r.val - 32, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]; exact h₂ ⟨r.val - 32, by omega⟩
      · have hr : r = obsBatchIdx 48 (by decide) ⟨r.val - 48, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]; exact h₃ ⟨r.val - 48, by omega⟩

def orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => orMaskAux tbl p f k |||
      if h : k < 64 then (if p ⟨k, h⟩ tbl[k] then f tbl[k] else 0#64) else 0#64

lemma exists_of_orMask_getLsbD (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (i : Fin 64) {k : ℕ} (hk : (orMaskAux tbl p f k).getLsbD i.val = true) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := by
  induction k with
  | zero => simp [orMaskAux] at hk
  | succ k ih =>
    simp only [orMaskAux, BitVec.getLsbD_or, Bool.or_eq_true] at hk
    rcases hk with hprev | hcur
    · exact ih hprev
    · split_ifs at hcur with hlt hp
      · exact ⟨⟨k, hlt⟩, hp, hcur⟩
      · simp at hcur
      · simp at hcur

lemma getLsbD_false_of_not {w : ℕ} {v : BitVec w} {i : Fin w} (h : (~~~v).getLsbD i.val = true) :
    v.getLsbD i.val = false := by
  simpa [BitVec.getLsbD_not, i.isLt] using h

lemma exists_of_orMask_eq_allOnes (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (h : orMaskAux tbl p f 64 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true :=
  exists_of_orMask_getLsbD tbl p f i (by rw [h, BitVec.getLsbD_allOnes]; simp [i.isLt])

def obsCovers (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : Bool :=
  orMaskAux tbl p f 64 == BitVec.allOnes 64

def orMaskRows {α : Type} (f : α → u64) (rows : List α) (acc : u64) : Bool :=
  if acc == BitVec.allOnes 64 then true
  else match rows with
  | [] => false
  | x :: rest => orMaskRows f rest (acc ||| f x)

lemma orMaskRows_sound {α : Type} (f : α → u64) (rows : List α) (acc : u64)
    (h : orMaskRows f rows acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨ ∃ x ∈ rows, (f x).getLsbD j.val = true := by
  induction rows generalizing acc with
  | nil =>
    unfold orMaskRows at h
    split_ifs at h with hall
    left
    rw [beq_iff_eq.mp hall, BitVec.getLsbD_allOnes, decide_eq_true j.isLt]
  | cons x rest ih =>
    unfold orMaskRows at h
    split_ifs at h with hall
    · left
      rw [beq_iff_eq.mp hall, BitVec.getLsbD_allOnes, decide_eq_true j.isLt]
    · rcases ih _ h with hacc | ⟨y, hy, hyj⟩
      · rw [BitVec.getLsbD_or, Bool.or_eq_true] at hacc
        rcases hacc with hprev | hcur
        · exact Or.inl hprev
        · exact Or.inr ⟨x, List.mem_cons_self .., hcur⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyj⟩

/-! ### Odd-Parity Certificate for `(1, 0)` -/

def oddObsTable : Vector u64 64 := #v[
  0xa2ca487ccbc22d70#64, 0x1a7acb25988f2031#64, 0xb9029ab86e03caf2#64, 0x3244ef938e0877d3#64,
  0xc5cab0f7b09e01d4#64, 0x052afa155a9af4f5#64, 0x79d66ac581442e36#64, 0xa110cf8a48606d57#64,
  0xbf748c1d9d462418#64, 0xca0a42aec704fc59#64, 0x8994ffb9af7b0eba#64, 0x00bcd488fa6b57fb#64,
  0x25fc2626027a909c#64, 0xa36390267e3beb9d#64, 0x975a92b0e69352de#64, 0x0bea66823d9c3b3f#64,
  0x96e84b78196c64c0#64, 0xb5bec11394ff9481#64, 0x289ceb2a341c32e2#64, 0xd076f252aa2f85c3#64,
  0xae2311d03951de44#64, 0x3b49a917c14c5ba5#64, 0xe90c493ea4a9fd66#64, 0x70878e87e04318e7#64,
  0x4d3fd27ec46dce28#64, 0x74b024dabf7eabc9#64, 0xb73500673334a50a#64, 0xb95b8146f0cc65ab#64,
  0x00eab765dd80382c#64, 0x301cebeedf8227ed#64, 0xf508a539c55f294e#64, 0x6ea258fc642f320f#64,
  0x86924210c0dd642f#64, 0x8c9284be7f0acd2e#64, 0x49a55a7fb6eba0cd#64, 0x2ba9aa3029145aac#64,
  0xe323dfc57a9ea0ab#64, 0x5f818c9dee3751aa#64, 0x3f713cb54cdcf6e9#64, 0xa010fd05b1a56d68#64,
  0xf38cd2dff28514a7#64, 0x6ed932c772c2fb06#64, 0xfcadfce9182ca485#64, 0xba0e2323dcc303c4#64,
  0xd72eb50f1fa38863#64, 0xff6086f6d2e905a2#64, 0x898bdf8de690c421#64, 0x305835ca6d2c28e0#64,
  0x01dbff45dcd1f9bf#64, 0x5b44a05d31e2b7de#64, 0xf5123e072805fc9d#64, 0x2c655e2e3c28349c#64,
  0xa6e1461095b0d45b#64, 0xbe4484f5c0fc6e1a#64, 0xf6b6dd4c13fd1a39#64, 0xcde1cefdae4a8578#64,
  0x1e1a8dafb8977ef7#64, 0x2eb000002d374416#64, 0x35e9d0ad6b5bdab5#64, 0x23103565f5a92714#64,
  0x42446519561e32b3#64, 0x6ca8df1657505cd2#64, 0xd13e3270def7b5f1#64, 0xff8ff0aedf20a330#64
]

lemma oddObsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 0 (by decide) r)) =
      oddObsTable[obsBatchIdx 0 (by decide) r] := by decide +kernel

lemma oddObsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 16 (by decide) r)) =
      oddObsTable[obsBatchIdx 16 (by decide) r] := by decide +kernel

lemma oddObsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 32 (by decide) r)) =
      oddObsTable[obsBatchIdx 32 (by decide) r] := by decide +kernel

lemma oddObsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 48 (by decide) r)) =
      oddObsTable[obsBatchIdx 48 (by decide) r] := by decide +kernel

lemma oddObsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = oddObsTable[r] :=
  seed64_table_eq _ _ oddObsTable_eq_00_16 oddObsTable_eq_16_32 oddObsTable_eq_32_48 oddObsTable_eq_48_64

def oddObsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r.val < 16)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val ∧ r.val < 48)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (16 ≤ r.val ∧ r.val < 32)) (fun x => ~~~x) &&
  (List.finRange 64).all (fun l =>
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r.val)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (16 ≤ r.val ∧ r.val < 48)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val) (fun x => x) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 16))
      (fun x => if x.getLsbD l.val then ~~~x else x) 64 ||| BitVec.twoPow 64 l.val) ==
      BitVec.allOnes 64))

lemma oddObsTableCheck_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (hlow : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j)
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hcov : oddObsTableCheck tbl = true) :
    OddParityObsProps obs := by
  simp only [oddObsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hcov
  have hxor_ne : ∀ x y : Bool, (x ^^ y) = true → x ≠ y := by decide
  obtain ⟨⟨⟨hB0, hB1⟩, hB0hi⟩, hpair⟩ := hcov
  have hConstFlip : ∀ (b : Bool) (i : Fin 64), ∃ w : u64,
      (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = b) ∧ (obs w).getLsbD i.val = !b := by
    intro b i
    cases b
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0 i
      have hr : r.val < 16 := of_decide_eq_true hp
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_false (by omega)) (decide_eq_false (by omega))
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB1 i
      have hr : 32 ≤ r.val ∧ r.val < 48 := of_decide_eq_true hp
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_true (by omega)) (decide_eq_true (by omega))
  refine ⟨⟨
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip false i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip true i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i j _ hS hij => ?_⟩, hlow,
    fun h i hh => ?_, fun a m i j ha hm => ?_, fun l i x hx => ?_⟩
  · have hbit := congrArg (fun v : u64 => v.getLsbD j.val) (hpair i).2
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ j hbit
    have hr : r.val < 16 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hp => ?_, ?_⟩
    · exact seed64_getLsbD_highConst (hS p hp)
        (decide_eq_false (by omega)) (decide_eq_false (by omega))
    rw [heq r]
    cases hi : tbl[r].getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; rw [hb]; decide
    · simp only [hi, ↓reduceIte] at hb; rw [getLsbD_false_of_not hb]; decide
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0hi i
    have hr : 16 ≤ r.val ∧ r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
    · rw [seed64_getLsbD_four, decide_eq_true (by omega)]
    · rw [seed64_getLsbD_hi r h.val hh h.isLt, decide_eq_false (by omega)]
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair i).1.2 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
    · rw [seed64_getLsbD_hi r a.val ha a.isLt, decide_eq_false (by omega)]
    · rw [seed64_getLsbD_hi r m.val hm m.isLt, decide_eq_false (by omega)]
  · rcases (show x.val = 4 ∨ 5 ≤ x.val by omega) with hx4 | hx5
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.2 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      rw [hx4, seed64_getLsbD_four, heq r]
      exact hxor_ne _ _ hp
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.1 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      rw [seed64_getLsbD_hi r x.val hx5 x.isLt, heq r]
      exact hxor_ne _ _ hp

public lemma decorationSeed_empirical_props : OddParityObsProps (decorationObs 1 0) :=
  oddObsTableCheck_sound (decorationObs_low4 1 0) oddObsTable_eq
    (show oddObsTableCheck oddObsTable = true by decide +kernel)

/-! ### Even-Parity Certificate and GF(2) Dual Certificate for `(1, 1)` -/

def evenObsTable : Vector u64 64 := #v[
  0xa7b093feab808800#64, 0x85f052765e32b1c1#64, 0xff4313730d9dcc62#64, 0x736ccb7d7e8c6843#64,
  0x2e6a36b6793d3444#64, 0x091f2922fdff7f85#64, 0xdc7e808089bf2326#64, 0x4374c503d90300e7#64,
  0x36b962794f64c488#64, 0xbe946b917436a709#64, 0xa0437bb400f8106a#64, 0x01e793f8011880ab#64,
  0xc911bc4a6b27370c#64, 0xc56dd6371458f08d#64, 0x5e8c79d871d5c9ce#64, 0x0e407956f71fad4f#64,
  0x59de1881162451f0#64, 0xc8f0f26a1f03fe71#64, 0xfa640f7194df72f2#64, 0xca11a811d11d6f53#64,
  0x424e9d2193efe074#64, 0x3f8008200984dcd5#64, 0xf2964b94f96d1096#64, 0x6a848e6b4a16eb97#64,
  0x75865ae21d468258#64, 0x5a866b6fe41f3099#64, 0x86d80a8b1ca8de5a#64, 0x06b295b2357f131b#64,
  0xd789af144512dfbc#64, 0x9899503d364de9bd#64, 0x8a379409942efade#64, 0xfe791cea328539bf#64,
  0x047c8f328c29847f#64, 0x7c9a31040fd6ef9e#64, 0xc2d175876a55ff3d#64, 0x9b481da7e8f78e1c#64,
  0x465cff9cecc7b0bb#64, 0x05abec49f791e7da#64, 0x4f805b8075a0e3d9#64, 0xb991f682c5371918#64,
  0x6f5e0941f1ba3337#64, 0x8a7a0566e34fb376#64, 0xaa49a43528f8e055#64, 0x483efee328fcce74#64,
  0x27bd9e28200d5993#64, 0x4d64ec363ca0df32#64, 0x5c8c3796a6f2c871#64, 0xc02643747a280a70#64,
  0x748a3353a0d8be8f#64, 0x1d14c2dd2a858b2e#64, 0x4329c50e47b906cd#64, 0x5d3120b7d592cacc#64,
  0x41e9c91fa9007fab#64, 0x2c5e65e3a8a51cca#64, 0xef242f8fe5b3db49#64, 0xda0f97327e675988#64,
  0x9e80149f0cc32287#64, 0xc938f0824f0c84a6#64, 0xe959d6ac40814c05#64, 0x2eb31e808e0f8404#64,
  0x06ab6ce64afa1c23#64, 0xa62bc97d417672e2#64, 0xa97ffd06835b10e1#64, 0xaeb59e2ee1f8a540#64
]

lemma evenObsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 0 (by decide) r)) =
      evenObsTable[obsBatchIdx 0 (by decide) r] := by decide +kernel

lemma evenObsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 16 (by decide) r)) =
      evenObsTable[obsBatchIdx 16 (by decide) r] := by decide +kernel

lemma evenObsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 32 (by decide) r)) =
      evenObsTable[obsBatchIdx 32 (by decide) r] := by decide +kernel

lemma evenObsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx 48 (by decide) r)) =
      evenObsTable[obsBatchIdx 48 (by decide) r] := by decide +kernel

lemma evenObsTable_eq : ∀ r : Fin 64, decorationObs 1 1 (seed64 r) = evenObsTable[r] :=
  seed64_table_eq _ _ evenObsTable_eq_00_16 evenObsTable_eq_16_32 evenObsTable_eq_32_48 evenObsTable_eq_48_64

def neSeeds : Vector u64 48 := #v[
  0x0000000000000000#64, 0x5692161d100b05e5#64, 0xdbd238973a2b148a#64, 0x1e535eede31428f0#64,
  0xb7a4712c74562914#64, 0xb6bf613dbebb45dc#64, 0xd17707977078336c#64, 0x12ae30237b17df14#64,
  0xd56b1fbb9ceba9e8#64, 0x826c6abf7fdd5ad7#64, 0x075c8519a9320579#64, 0x3462d848f53abb6d#64,
  0x37be58e8d7213bbc#64, 0xdcfa9555b5f881d1#64, 0x255c6046f62fbe29#64, 0x0392754934ea1539#64,
  0xd9844bcecca4a8bd#64, 0x302b8631721c51be#64, 0xffcb5c99f6aa8871#64, 0xe34a1ed09841f857#64,
  0x0eb90a3352640af2#64, 0xd633b1846faf2b49#64, 0xfd95fa4db404dd7b#64, 0x378a5760be593ca5#64,
  0xd59eef30db86cab8#64, 0xd7a982c106d3fe38#64, 0xe8a33702fa0a06db#64, 0x32469675332a0efc#64,
  0xdf890a4933721ba2#64, 0x4f7abb7627b74f52#64, 0x0724ea9269d42a72#64, 0x540f172e046ef165#64,
  0xadfb1ebb497fad45#64, 0xb4941eef820868c7#64, 0xc67949c3a864283c#64, 0x43e7cefc06c022be#64,
  0xff96b931ed5510e2#64, 0x499ef488ef760e18#64, 0x5b64875d6615936e#64, 0x271c93c147c4cd83#64,
  0xb74fd707f0b39325#64, 0x66d1ecf1bbb89d25#64, 0xa759ea27d4727622#64, 0x4f0a61d9c798d8ca#64,
  0xfb2bf4996809baf7#64, 0xbdbfb556329aee83#64, 0x6f14aec17cb2794b#64, 0x5a9ff51ba33adc1c#64
]

def neTable : Vector u64 48 := #v[
  0xa7b093feab808800#64, 0x5f4c8dbafa07d0a5#64, 0xa3cb43223497b90a#64, 0x203b92eca06dbcd0#64,
  0x847b51b2a20d0254#64, 0xef3b438fda4192bc#64, 0xdee8b27cec47604c#64, 0x00b603ac9f095d54#64,
  0xc92d022223f5f8e8#64, 0x7bb1092dd5945557#64, 0x1cf66875a0000579#64, 0xd200214a544f168d#64,
  0xb1fafc8a82a982fc#64, 0xcc7879c2ef5e1391#64, 0x02a5ee99534f1e29#64, 0xccd2860b10fa0c19#64,
  0x43b29112531e555d#64, 0x4c2abdc953571c3e#64, 0xb683fe3b0b499af1#64, 0x919dc67d830e4d17#64,
  0x427b63056237ad12#64, 0x7d9261b26686a949#64, 0xb4efaa378cc7e77b#64, 0x1d56e550c5e4c8e5#64,
  0x51612c164f961378#64, 0xa9e83c7d3b3f66b8#64, 0x41cc72ceb58a347b#64, 0xe4ff2a13726d47fc#64,
  0x22122469c8525d22#64, 0x559f3cdb7613a972#64, 0x6c256ae5bc427852#64, 0x903f0cba86334d05#64,
  0xe9bb0ff6a7ae2385#64, 0x04cff07bbeb8a587#64, 0x787b7e6e7c22093c#64, 0x7e29a9bdb92c635e#64,
  0x146e41733316e402#64, 0x35e0398331cebfb8#64, 0x6919074c62f3aa0e#64, 0x8ba7df4fb63c8763#64,
  0x6bca866dacf94565#64, 0x9d4532adf9dea065#64, 0x12c910e8a4730222#64, 0xe770849af762430a#64,
  0xde68a582192713d7#64, 0xa48da6a6dd501603#64, 0x53f0d264f31f768b#64, 0x7ae97739304f417c#64
]

def neBatchIdx (base : ℕ) (hbase : base + 16 ≤ 48) (r : Fin 16) : Fin 48 :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma neTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 0 (by decide) r] =
      neTable[neBatchIdx 0 (by decide) r] := by decide +kernel

lemma neTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 16 (by decide) r] =
      neTable[neBatchIdx 16 (by decide) r] := by decide +kernel

lemma neTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 1 neSeeds[neBatchIdx 32 (by decide) r] =
      neTable[neBatchIdx 32 (by decide) r] := by decide +kernel

lemma neTable_eq : ∀ r : Fin 48, decorationObs 1 1 neSeeds[r] = neTable[r] := by
  intro r
  by_cases h16 : r.val < 16
  · have hr : r = neBatchIdx 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [neBatchIdx])
    rw [hr]; exact neTable_eq_00_16 ⟨r.val, h16⟩
  · by_cases h32 : r.val < 32
    · have hr : r = neBatchIdx 16 (by decide) ⟨r.val - 16, by omega⟩ :=
        Fin.ext (by simp [neBatchIdx]; omega)
      rw [hr]; exact neTable_eq_16_32 ⟨r.val - 16, by omega⟩
    · have hr : r = neBatchIdx 32 (by decide) ⟨r.val - 32, by omega⟩ :=
        Fin.ext (by simp [neBatchIdx]; omega)
      rw [hr]; exact neTable_eq_32_48 ⟨r.val - 32, by omega⟩

def obsHiMask : u64 := 0xffffffffffffffe0#64

lemma obsHiMask_getLsbD : ∀ i : Fin 64, obsHiMask.getLsbD i.val = decide (5 ≤ i.val) := by
  decide +kernel

def evenObsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => x) &&
  (List.finRange 5).all (fun b₀ =>
    ((orMaskAux tbl (fun r _ => decide (r.val < 32) && !r.val.testBit b₀.val) (fun x => x) 64 &&&
      obsHiMask) == obsHiMask) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 32) && r.val.testBit b₀.val) (fun x => ~~~x) 64 &&&
      obsHiMask) == obsHiMask) &&
    ((orMaskAux tbl (fun r _ => decide (32 ≤ r.val) && !(r.val - 32).testBit b₀.val) (fun x => ~~~x) 64 &&&
      obsHiMask) == obsHiMask)) &&
  (List.finRange 64).all (fun l =>
    obsCovers tbl (fun r x => decide (32 ≤ r.val) && !x.getLsbD l.val) (fun x => ~~~x) &&
    obsCovers tbl (fun r _ => decide (r.val < 32)) (fun x => if x.getLsbD l.val then x else ~~~x) &&
    obsCovers tbl (fun r _ => decide (32 ≤ r.val)) (fun x => if x.getLsbD l.val then x else ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r.val)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => !(x.getLsbD l.val ^^ decide (32 ≤ r.val))) (fun x => ~~~x) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 32))
      (fun x => if x.getLsbD l.val then ~~~x else x) 64 ||| BitVec.twoPow 64 l.val) ==
      BitVec.allOnes 64) &&
    ((orMaskAux tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val)
      (fun x => ~~~x) 64 ||| BitVec.twoPow 64 l.val) == BitVec.allOnes 64) &&
    obsCovers tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val) (fun x => x)) &&
  (List.finRange 64).all (fun l => [false, true].all fun x => [false, true].all fun y =>
    (orMaskAux tbl (fun r v => decide (32 ≤ r.val) && (v.getLsbD l.val == x))
      (fun v => if y then v else ~~~v) 64 ||| BitVec.twoPow 64 l.val) == BitVec.allOnes 64)

def orMaskPairRows (rows : List u64) (i : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun x => if x.getLsbD i.val then x else ~~~x) rows acc

lemma orMaskPairRows_sound (rows : List u64) (i : Fin 64) (acc : u64)
    (h : orMaskPairRows rows i acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨ ∃ x ∈ rows, x.getLsbD i.val = x.getLsbD j.val := by
  rcases orMaskRows_sound _ rows acc h j with hacc | ⟨x, hx, hcur⟩
  · exact Or.inl hacc
  · refine Or.inr ⟨x, hx, ?_⟩
    cases hi : x.getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_not, j.isLt,
        decide_true, Bool.true_and, Bool.not_eq_true'] at hcur
      exact hcur.symm
    · simp only [hi, ↓reduceIte] at hcur
      exact hcur.symm

def checkNeObsEq (tbl : Vector u64 64) : Bool :=
  (List.finRange 64).all fun l =>
    let rows := ((List.finRange 64).filter fun r =>
      tbl[r].getLsbD l.val ^^ decide (32 ≤ r.val)).map fun r => tbl[r]
    (List.finRange 64).all fun i => orMaskPairRows rows i 0#64

lemma checkNeObsEq_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkNeObsEq tbl = true) :
    ∀ (k l i j : Fin 64), 5 ≤ k.val → ∃ w : u64,
      (obs w).getLsbD l.val ≠ w.getLsbD k.val ∧ (obs w).getLsbD i.val = (obs w).getLsbD j.val := by
  intro k l i j hk
  simp only [checkNeObsEq, List.all_eq_true, List.mem_finRange, forall_const] at hchk
  rcases orMaskPairRows_sound _ i 0#64 (hchk l i) j with h0 | ⟨x, hx, hij⟩
  · simp at h0
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hne := (List.mem_filter.mp hr).2
    refine ⟨seed64 r, ?_, by rw [heq r]; exact hij⟩
    rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
    exact (by decide : ∀ a b : Bool, (a ^^ b) = true → a ≠ b) _ _ hne

def orMaskXorZero (rows : List (Bool × u64)) (l p : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun q => if (q.2.getLsbD l.val ^^ q.2.getLsbD p.val) ^^ q.1 then ~~~q.2 else 0#64)
    rows acc

lemma orMaskXorZero_sound (rows : List (Bool × u64)) (l p : Fin 64) (acc : u64)
    (h : orMaskXorZero rows l p acc = true) (i : Fin 64) :
    acc.getLsbD i.val = true ∨
      ∃ q ∈ rows, (q.2.getLsbD l.val ^^ q.2.getLsbD p.val) ≠ q.1 ∧ q.2.getLsbD i.val = false := by
  rcases orMaskRows_sound _ rows acc h i with hacc | ⟨⟨b, x⟩, hq, hcur⟩
  · exact Or.inl hacc
  · dsimp only at hcur
    split_ifs at hcur with hcond
    · exact Or.inr ⟨(b, x), hq, (by decide : ∀ a b : Bool, (a ^^ b) = true → a ≠ b) _ _ hcond,
        by simpa [BitVec.getLsbD_not, i.isLt] using hcur⟩
    · simp at hcur

def checkXorZero (tbl : Vector u64 64) : Bool :=
  let rows := (List.finRange 64).map fun r => (decide (32 ≤ r.val), tbl[r])
  (List.finRange 64).all fun l =>
    (List.finRange 64).all fun p =>
      if p.val ≤ l.val then true
      else orMaskXorZero rows l p 0#64

lemma checkXorZero_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkXorZero tbl = true) :
    ∀ (k l p i : Fin 64), 5 ≤ k.val → l ≠ p → ∃ w : u64,
      ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
        (obs w).getLsbD i.val = false := by
  have hlt : ∀ (k l p i : Fin 64), 5 ≤ k.val → l.val < p.val → ∃ w : u64,
      ((obs w).getLsbD l.val ^^ (obs w).getLsbD p.val) ≠ w.getLsbD k.val ∧
        (obs w).getLsbD i.val = false := by
    intro k l p i hk hlp
    simp only [checkXorZero, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have hlp' := hchk l p
    simp only [show ¬ p.val ≤ l.val by omega, ↓reduceIte] at hlp'
    rcases orMaskXorZero_sound _ l p 0#64 hlp' i with h0 | ⟨q, hq, hne, hi0⟩
    · simp at h0
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hi0⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
      exact hne
  intro k l p i hk hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hlt k l p i hk h
  · obtain ⟨w, hw, hi0⟩ := hlt k p l i hk h
    exact ⟨w, by rwa [Bool.xor_comm], hi0⟩

def orMaskNeRows (rows : List (u64 × u64)) (a m : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun q => if q.1.getLsbD a.val ^^ q.1.getLsbD m.val then ~~~q.2 else 0#64) rows acc

lemma orMaskNeRows_sound (rows : List (u64 × u64)) (a m : Fin 64) (acc : u64)
    (h : orMaskNeRows rows a m acc = true) (l : Fin 64) :
    acc.getLsbD l.val = true ∨
      ∃ p ∈ rows, p.1.getLsbD a.val ≠ p.1.getLsbD m.val ∧ p.2.getLsbD l.val = false := by
  rcases orMaskRows_sound _ rows acc h l with hacc | ⟨⟨s, o⟩, hp, hcur⟩
  · exact Or.inl hacc
  · dsimp only at hcur
    split_ifs at hcur with hcond
    · exact Or.inr ⟨(s, o), hp, (by decide : ∀ x y : Bool, (x ^^ y) = true → x ≠ y) _ _ hcond,
        by simpa [BitVec.getLsbD_not, l.isLt] using hcur⟩
    · simp at hcur

def checkNeTable (seeds tbl : Vector u64 48) : Bool :=
  let rows := (List.finRange 48).map fun r => (seeds[r], tbl[r])
  (List.finRange 64).all fun a =>
    if a.val < 5 then true
    else (List.finRange 64).all fun m =>
      if m.val ≤ a.val then true
      else orMaskNeRows rows a m 0#64

lemma checkNeTable_sound {obs : u64 → u64} {seeds tbl : Vector u64 48}
    (heq : ∀ r : Fin 48, obs seeds[r] = tbl[r])
    (hchk : checkNeTable seeds tbl = true) :
    ∀ (a m l : Fin 64), 5 ≤ a.val → 5 ≤ m.val → a ≠ m → ∃ w : u64,
      w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false := by
  have hlt : ∀ (a m l : Fin 64), 5 ≤ a.val → a.val < m.val → ∃ w : u64,
      w.getLsbD a.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD l.val = false := by
    intro a m l ha ham
    simp only [checkNeTable, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have ha' := hchk a
    simp only [show ¬ a.val < 5 by omega, ↓reduceIte, List.all_eq_true, List.mem_finRange,
      forall_const] at ha'
    have ham' := ha' m
    simp only [show ¬ m.val ≤ a.val by omega, ↓reduceIte] at ham'
    rcases orMaskNeRows_sound _ a m 0#64 ham' l with h0 | ⟨p, hp, hne, hl0⟩
    · simp at h0
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨seeds[r], hne, by rw [heq r]; exact hl0⟩
  intro a m l ha hm hne
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hlt a m l ha h
  · obtain ⟨w, hw, hl0⟩ := hlt m a l hm h
    exact ⟨w, hw.symm, hl0⟩

@[ext]
structure ObsAffine where
  mask : u64
  c1 : Bool
  chi : Bool

def ObsAffine.obsBit (i : Fin 64) : ObsAffine := ⟨BitVec.twoPow 64 i.val, false, false⟩

instance : XorOp ObsAffine := ⟨fun a b => ⟨a.mask ^^^ b.mask, a.c1 ^^ b.c1, a.chi ^^ b.chi⟩⟩
instance : Zero ObsAffine := ⟨⟨0#64, false, false⟩⟩

def ObsAffine.evalRow (f : ObsAffine) (row : Fin 64 → u64) (r : Fin 64) : Bool :=
  gf2InnerProduct f.mask (row r) ^^ f.c1 ^^ (f.chi && decide (32 ≤ r.val))

def ObsAffine.maskWeight (f : ObsAffine) : ℕ :=
  (Finset.univ.filter (fun i : Fin 64 => f.mask.getLsbD i.val = true)).card

lemma bitWeight_xor_twoPow_le (v : u64) (i : Fin 64) :
    (Finset.univ.filter (fun t : Fin 64 => (v ^^^ BitVec.twoPow 64 i.val).getLsbD t.val = true)).card ≤
      (Finset.univ.filter (fun t : Fin 64 => v.getLsbD t.val = true)).card + 1 := by
  have hsub : Finset.univ.filter (fun t : Fin 64 => (v ^^^ BitVec.twoPow 64 i.val).getLsbD t.val = true) ⊆
      insert i (Finset.univ.filter (fun t : Fin 64 => v.getLsbD t.val = true)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      BitVec.getLsbD_xor, twoPow_getLsbD] at ht ⊢
    by_cases hti : t = i
    · exact Or.inl hti
    · simp only [decide_eq_false hti, Bool.xor_false] at ht
      exact Or.inr ht
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

lemma bitWeight_three_le (i₀ i₁ i₂ : Fin 64) :
    (Finset.univ.filter (fun t : Fin 64 =>
      (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val).getLsbD
        t.val = true)).card ≤ 3 := by
  have h0 : (Finset.univ.filter (fun t : Fin 64 => (0#64).getLsbD t.val = true)).card = 0 := by
    simp
  have h1 := bitWeight_xor_twoPow_le 0#64 i₀
  rw [BitVec.zero_xor, h0] at h1
  have h2 := bitWeight_xor_twoPow_le (BitVec.twoPow 64 i₀.val) i₁
  have h3 := bitWeight_xor_twoPow_le (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val) i₂
  omega

lemma maskWeight_three (i₀ i₁ i₂ : Fin 64) (c1 chi : Bool) :
    (⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val,
      c1, chi⟩ : ObsAffine).maskWeight ≤ 4 := by
  dsimp only [ObsAffine.maskWeight]
  exact (bitWeight_three_le i₀ i₁ i₂).trans (by decide)

lemma maskWeight_four (i₀ i₁ i₂ i₃ : Fin 64) (c1 chi : Bool) :
    (⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^
      BitVec.twoPow 64 i₂.val ^^^ BitVec.twoPow 64 i₃.val, c1, chi⟩ : ObsAffine).maskWeight ≤ 4 := by
  dsimp only [ObsAffine.maskWeight]
  have h3 := bitWeight_three_le i₀ i₁ i₂
  have h4 := bitWeight_xor_twoPow_le
    (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val) i₃
  omega

def dualRows : Vector u64 64 := #v[
  0xba52f6a28a82a2a8#64, 0xef602b6b412691f0#64, 0xd3df82cb98ca8530#64, 0x7b7a1590293ff150#64,
  0x174c4f98e955fb79#64, 0x4049e743876b188c#64, 0xce82eb7e62947ae6#64, 0xe03cdd22ba9808d3#64,
  0x9c39c030a3479a71#64, 0xba2f16a631180685#64, 0x57d29982df8f2363#64, 0x8e66277318101a21#64,
  0x1619bc32511c61cb#64, 0x469729814df8d6c1#64, 0x1900e525507db034#64, 0x772b61fff9ecc55f#64,
  0xc4c10c14fab8ecda#64, 0x4b6c678f06a3837f#64, 0xd7624c22531386b8#64, 0x2c8b72b8317a8c8e#64,
  0x75bee269aaff69ce#64, 0x56a83c9aac909e1c#64, 0x695c44fde5ee6609#64, 0x65f890fcf84f8d76#64,
  0x1d7edc95ef6f7551#64, 0x4860f5b21d78c3fa#64, 0xb5934bca19bc2a94#64, 0xb97c140f10b3afdc#64,
  0xd2a75fc1ca151be2#64, 0x7822c9b0e40bc4e0#64, 0x323bae3c0a9810f0#64, 0x6a6c21dd4f1cc436#64,
  0xaea71b72d9e039f9#64, 0x2ce3215333c5d367#64, 0x47ab549142facfd0#64, 0xe7dbb3c93f61d11c#64,
  0xe2c268b9d44d658c#64, 0x9d6d5341c9f9f1e0#64, 0xd52ba30bd7d60299#64, 0x5d1bb42cc37c4517#64,
  0xe92161a37208a570#64, 0x336eaf092893f805#64, 0xc664da5086e1beff#64, 0xb33d07a4560cd89d#64,
  0x40323f7914d01d50#64, 0x077ca57f72fdc6c2#64, 0x870476b3662d592a#64, 0x95ac5803458b5b4a#64,
  0x6fe3780bd4867b27#64, 0x11a063f389c7c2c5#64, 0xb4d59f43561c35c2#64, 0x8b39719bf4053f8f#64,
  0xefab0f4b94d6e464#64, 0x768f87ba0373f06f#64, 0x5594bc7d1f500342#64, 0x65418b74e41edeff#64,
  0x2e04dd4d9cb1377a#64, 0x2a0677fb6dc95a0a#64, 0x062246c7bab9bd73#64, 0xebc6e2c5e235f619#64,
  0xfacdd8e4d561a3a0#64, 0xbf5b96314fdd204d#64, 0x8a8b532792a41ad7#64, 0x575a39f46b277434#64
]

def u64Cert : u64 := 0x3f5b2c08dc204ae4#64
def u65Cert : u64 := 0x7128f21c65f8eef5#64
def obsVHi : u64 := 0xffffffff00000000#64

def obsRowCombAux (tbl : Vector u64 64) (d : u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 =>
    obsRowCombAux tbl d k ^^^
      if h : k < 64 then (if d.getLsbD k then tbl[k] else 0#64) else 0#64

lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := by
  decide +kernel

lemma obsLin_swap (tbl : Vector u64 64) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (d : u64) :
    (gf2InnerProduct f.mask (obsRowCombAux tbl d 64) ^^
      (f.c1 && gf2InnerProduct d (BitVec.allOnes 64)) ^^
      (f.chi && gf2InnerProduct d obsVHi)) = false := by
  suffices h : ∀ k ≤ 64, (gf2InnerProduct f.mask (obsRowCombAux tbl d k) ^^
      (f.c1 && gf2DotAux k d (BitVec.allOnes 64)) ^^
      (f.chi && gf2DotAux k d obsVHi)) = false by
    simpa only [gf2InnerProduct] using h 64 le_rfl
  intro k hk
  induction k with
  | zero => simp only [obsRowCombAux, gf2DotAux, gf2Dot_zero_right, Bool.and_false, Bool.xor_false]
  | succ k ih =>
    have hk' : k < 64 := by omega
    simp only [obsRowCombAux, hk', ↓reduceDIte]
    rw [gf2DotAux, gf2DotAux, BitVec.getLsbD_allOnes,
      decide_eq_true hk', obsVHi_getLsbD ⟨k, hk'⟩, gf2Dot_xor_right, gf2Dot_ite_zero_right]
    have hstep : ∀ A B C D E c1 chi h : Bool,
        (A ^^ (c1 && B) ^^ (chi && C)) = false →
        (E ^^ c1 ^^ (chi && h)) = false →
        ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
      decide
    exact hstep _ _ _ _ _ _ _ _ (ih (by omega)) (hrow ⟨k, hk'⟩)

def bitWeight (v : u64) : ℕ :=
  (Finset.univ.filter (fun t : Fin 64 => v.getLsbD t.val = true)).card

/-- A 64×64 GF(2) inverse matrix `rows` for `tbl` whose dual vectors against `allOnes` and
`obsVHi` (and their XOR) all have Hamming weight `≥ 5`. This certifies that no weight-`≤ 4`
affine combination of observation bits vanishes on `tbl`, ruling out 3- and 4-bit affine barriers
in one shot. -/
structure DualCert (tbl rows : Vector u64 64) (u64c u65c : u64) : Prop where
  rowComb : ∀ j : Fin 64, obsRowCombAux tbl rows[j] 64 = BitVec.twoPow 64 j.val
  dot_allOnes : ∀ j : Fin 64, gf2InnerProduct rows[j] (BitVec.allOnes 64) = u64c.getLsbD j.val
  dot_vHi : ∀ j : Fin 64, gf2InnerProduct rows[j] obsVHi = u65c.getLsbD j.val
  weight_u64 : 5 ≤ bitWeight u64c
  weight_u65 : 5 ≤ bitWeight u65c
  weight_xor : 5 ≤ bitWeight (u64c ^^^ u65c)

def checkDualCert (tbl rows : Vector u64 64) (u64c u65c : u64) : Bool :=
  (List.finRange 64).all (fun j =>
    obsRowCombAux tbl rows[j] 64 == BitVec.twoPow 64 j.val &&
      gf2InnerProduct rows[j] (BitVec.allOnes 64) == u64c.getLsbD j.val &&
      gf2InnerProduct rows[j] obsVHi == u65c.getLsbD j.val) &&
  decide (5 ≤ bitWeight u64c) &&
  decide (5 ≤ bitWeight u65c) &&
  decide (5 ≤ bitWeight (u64c ^^^ u65c))

lemma checkDualCert_sound {tbl rows : Vector u64 64} {u64c u65c : u64}
    (h : checkDualCert tbl rows u64c u65c = true) : DualCert tbl rows u64c u65c := by
  simp only [checkDualCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj, h64⟩, h65⟩, hx⟩ := h
  exact ⟨fun j => (hj j).1.1, fun j => (hj j).1.2, fun j => (hj j).2, h64, h65, hx⟩

lemma DualCert.lin_indep {tbl rows : Vector u64 64} {u64c u65c : u64}
    (hc : DualCert tbl rows u64c u65c) (f : ObsAffine) (hcard : f.maskWeight ≤ 4)
    (h : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) : f = 0 := by
  have hbit : ∀ j : Fin 64,
      f.mask.getLsbD j.val = ((f.c1 && u64c.getLsbD j.val) ^^ (f.chi && u65c.getLsbD j.val)) := by
    intro j
    have hs := obsLin_swap tbl f h rows[j]
    rw [hc.rowComb j, hc.dot_allOnes j, hc.dot_vHi j, gf2Dot_unit_right f.mask j] at hs
    exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ c) = false → a = (b ^^ c)) _ _ _ hs
  have hweight : ∀ V : u64, 5 ≤ bitWeight V →
      (∀ t : Fin 64, f.mask.getLsbD t.val = V.getLsbD t.val) → False := by
    intro V hV hm
    have h5 : 5 ≤ f.maskWeight := by
      unfold ObsAffine.maskWeight
      refine hV.trans (Finset.card_le_card fun t ht => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rwa [hm t]
    omega
  cases hc1 : f.c1 <;> cases hchi : f.chi
  · apply ObsAffine.ext
    · change f.mask = 0#64
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_zero, hbit ⟨i, hi⟩, hc1, hchi]
      rfl
    · exact hc1
    · exact hchi
  · exact (hweight u65c hc.weight_u65 fun t => by
      rw [hbit t, hc1, hchi, Bool.false_and, Bool.true_and, Bool.false_xor]).elim
  · exact (hweight u64c hc.weight_u64 fun t => by
      rw [hbit t, hc1, hchi, Bool.true_and, Bool.false_and, Bool.xor_false]).elim
  · exact (hweight (u64c ^^^ u65c) hc.weight_xor fun t => by
      rw [hbit t, hc1, hchi, BitVec.getLsbD_xor, Bool.true_and, Bool.true_and]).elim

lemma evenObsTableCheck_sound {obs : u64 → u64} {tbl rows : Vector u64 64} {u64c u65c : u64}
    {seeds neTbl : Vector u64 48}
    (hlow : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j)
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hneEq : ∀ r : Fin 48, obs seeds[r] = neTbl[r])
    (hcov : evenObsTableCheck tbl = true)
    (hneObsEq : checkNeObsEq tbl = true)
    (hxorZero : checkXorZero tbl = true)
    (hneTbl : checkNeTable seeds neTbl = true)
    (hdual : checkDualCert tbl rows u64c u65c = true) :
    EvenParityObsProps obs := by
  have hxor_ne : ∀ x y : Bool, (x ^^ y) = true → x ≠ y := by decide
  have hdual' := checkDualCert_sound hdual
  simp only [evenObsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hcov
  obtain ⟨⟨⟨⟨⟨⟨hLo1, hLo0⟩, hHi0⟩, hHi1⟩, hLow5⟩, hPair⟩, hNe⟩ := hcov
  refine ⟨⟨fun S i _ hS => ?_, fun S i _ hS => ?_, fun S i j _ hS hij => ?_⟩, hlow,
    fun S i _ hS => ?_, fun S i _ hS => ?_,
    fun b₀ i S hb₀ hi _ hS => ?_, fun b₀ m i hb₀ hm hi => ?_,
    fun b₀ i S hb₀ hi _ hS => ?_,
    fun S i j _ hS => ?_, fun b k i j hk => ?_, fun c k l i hk => ?_,
    checkNeObsEq_sound heq hneObsEq,
    checkXorZero_sound heq hxorZero,
    fun S l i _ hS hli => ?_,
    checkNeTable_sound hneEq hneTbl,
    fun S i j x y _ hS hij => ?_, fun S i j _ hS => ?_, fun k i₀ i₁ i₂ c hk => ?_,
    fun k i₀ i₁ i₂ i₃ c hk => ?_,
    fun a m i₀ i₁ i₂ ha hm h01 h02 h12 => ?_⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hLo1 i
    have hr : r.val < 32 := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi0 i
    have hr : 32 ≤ r.val := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hr], by rw [heq r]; exact getLsbD_false_of_not hb⟩
  · obtain ⟨⟨⟨_, hP6⟩, _⟩, _⟩ := hPair i
    have hbit := congrArg (fun v : u64 => v.getLsbD j.val) hP6
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ j hbit
    have hr : r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], ?_⟩
    rw [heq r]
    cases hi : tbl[r].getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; rw [hb]; decide
    · simp only [hi, ↓reduceIte] at hb; rw [getLsbD_false_of_not hb]; decide
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hLo0 i
    have hr : r.val < 32 := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact getLsbD_false_of_not hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hHi1 i
    have hr : 32 ≤ r.val := of_decide_eq_true hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hr], by rw [heq r]; exact hb⟩
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).1.1
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    refine ⟨seed64 r, ?_, fun p hpS => ?_, by rw [heq r]; exact hb⟩
    · rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt, decide_eq_false (by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).1.2
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
    · rw [seed64_getLsbD_lo r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r m.val hm m.isLt, decide_eq_false (by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD i.val) (hLow5 ⟨b₀.val, hb₀⟩).2
    simp only [BitVec.getLsbD_and, obsHiMask_getLsbD, decide_eq_true hi, Bool.and_true] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, fun p hpS => ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
    · rw [seed64_getLsbD_lo_hi r hp.1 b₀.val hb₀]; exact hp.2
    · rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt, decide_eq_true hp.1]
  · obtain ⟨_, hP8⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP8 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
  · cases b
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, hP2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP2 j
      have hr : r.val < 32 := of_decide_eq_true hp
      refine ⟨seed64 r, by rw [seed64_getLsbD_hi r k.val hk k.isLt, decide_eq_false (by omega)], ?_⟩
      rw [heq r]
      cases hi : tbl[r].getLsbD i.val
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; exact (getLsbD_false_of_not hb).symm
      · simp only [hi, ↓reduceIte] at hb; exact hb.symm
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hP3⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP3 j
      have hr : 32 ≤ r.val := of_decide_eq_true hp
      refine ⟨seed64 r, by rw [seed64_getLsbD_hi r k.val hk k.isLt, decide_eq_true hr], ?_⟩
      rw [heq r]
      cases hi : tbl[r].getLsbD i.val
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb; exact (getLsbD_false_of_not hb).symm
      · simp only [hi, ↓reduceIte] at hb; exact hb.symm
  · cases c
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hP4⟩, _⟩, _⟩, _⟩, _⟩ := hPair l
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP4 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt, Bool.xor_false]
      exact hxor_ne _ _ hp
    · obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hP5⟩, _⟩, _⟩, _⟩ := hPair l
      obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP5 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact getLsbD_false_of_not hb⟩
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt]
      exact (by decide : ∀ x y : Bool, (!(x ^^ y)) = true → (x ^^ true) ≠ y) _ _ hp
  · obtain ⟨⟨_, hP7⟩, _⟩ := hPair l
    have hbit := congrArg (fun v : u64 => v.getLsbD i.val) hP7
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, i.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hli.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ i hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_false (by omega)], by rw [heq r]; exact hp.2, by rw [heq r]; exact getLsbD_false_of_not hb⟩
  · have hbit := congrArg (fun v : u64 => v.getLsbD j.val)
      (hNe i x (by cases x <;> simp) y (by cases y <;> simp))
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ j hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    refine ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hp.1], by rw [heq r]; exact hp.2, ?_⟩
    rw [heq r]
    cases y
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; exact getLsbD_false_of_not hb
    · simpa only [↓reduceIte] using hb
  · obtain ⟨⟨⟨⟨⟨⟨⟨hP1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hPair i
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hP1 j
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    exact ⟨seed64 r, fun p hpS => by rw [seed64_getLsbD_hi r p.val (hS p hpS) p.isLt,
      decide_eq_true hp.1], by rw [heq r]; exact hp.2, by rw [heq r]; exact getLsbD_false_of_not hb⟩
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val, c, true⟩
    have h0 := hdual'.lin_indep f (maskWeight_three i₀ i₁ i₂ c true) fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.true_and]
      rw [← hr, Bool.xor_self]
    exact Bool.noConfusion (congrArg ObsAffine.chi h0)
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^
        BitVec.twoPow 64 i₂.val ^^^ BitVec.twoPow 64 i₃.val, c, true⟩
    have h0 := hdual'.lin_indep f (maskWeight_four i₀ i₁ i₂ i₃ c true) fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r k.val hk k.isLt] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.true_and]
      rw [← hr, Bool.xor_self]
    exact Bool.noConfusion (congrArg ObsAffine.chi h0)
  · by_contra hno
    push Not at hno
    let f : ObsAffine :=
      ⟨BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val, false, false⟩
    have h0 := hdual'.lin_indep f (maskWeight_three i₀ i₁ i₂ false false) fun r => by
      have hr := hno (seed64 r)
      rw [heq r, seed64_getLsbD_hi r a.val ha a.isLt, seed64_getLsbD_hi r m.val hm m.isLt,
        Bool.xor_self] at hr
      simp only [ObsAffine.evalRow, f, gf2Dot_xor, gf2Dot_unit, Bool.false_and, Bool.xor_false]
      exact hr.symm
    have hm0 := congrArg (fun x : ObsAffine => x.mask.getLsbD i₀.val) h0
    simp only [f, BitVec.getLsbD_xor, twoPow_getLsbD, decide_true,
      decide_eq_false h01, decide_eq_false h02, Bool.xor_false] at hm0
    rw [show (0 : ObsAffine).mask.getLsbD i₀.val = false from BitVec.getLsbD_zero] at hm0
    exact Bool.noConfusion hm0

public lemma decorationSeed11_empirical_props : EvenParityObsProps (decorationObs 1 1) :=
  evenObsTableCheck_sound (decorationObs_low5 1 1 rfl) evenObsTable_eq neTable_eq
    (show evenObsTableCheck evenObsTable = true by decide +kernel)
    (show checkNeObsEq evenObsTable = true by decide +kernel)
    (show checkXorZero evenObsTable = true by decide +kernel)
    (show checkNeTable neSeeds neTable = true by decide +kernel)
    (show checkDualCert evenObsTable dualRows u64Cert u65Cert = true by decide +kernel)

public theorem decorationObsProps_1_0 : DecorationObsProps 1 0 := by
  simpa [DecorationObsProps] using decorationSeed_empirical_props

public theorem decorationObsProps_1_1 : DecorationObsProps 1 1 := by
  simpa [DecorationObsProps] using decorationSeed11_empirical_props
