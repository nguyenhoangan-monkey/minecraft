module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
public import Minecraft.Decoration.CircuitSynth
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
open Cslib.Circuits

@[expose] public def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

public lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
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

structure Covered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6
  obs_high : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
    k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card
  const_le_one : (gatesOf I.c .const).card ≤ 1

structure OneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_eq : outputsOf I.c .obs = lowBits 4
  mix_card : (outputsOf I.c .mix).card = 3
  const_empty : gatesOf I.c .const = ∅

structure XorXorAny (I : InvCircuit) : Prop where
  obs_triple_xor : ∃ (k l i j : Fin 64), 4 ≤ k.val ∧
    ∀ w : u64, w.getLsbD k.val =
      ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val))

/-- At `k = 0` the 2-adic mask lemma says the low 5 bits of the decoration seed are the
world bits flipped by the low bits of `16 * chunkX + 16 * chunkZ`. -/
public lemma decorationObs_getLsbD_low (chunkX chunkZ w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs chunkX chunkZ w).getLsbD j =
      (w.getLsbD j ^^ (16 * chunkX + 16 * chunkZ).getLsbD j) := by
  have h := decorationSeed_xor_mask_setWidth w chunkX chunkZ (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hb := congrArg (fun v => v.getLsbD j) h
  have hj5 : j < 0 + 5 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true, Bool.true_and] at hb
  rw [decorationObs, ← hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma decorationObs_low4 (w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs 1 0 w).getLsbD j = w.getLsbD j := by
  have h16 : (16 * 1 + 16 * 0 : u64).getLsbD j = false :=
    (by decide : ∀ k : Fin 4, (16 * 1 + 16 * 0 : u64).getLsbD k.val = false) ⟨j, hj⟩
  rw [decorationObs_getLsbD_low 1 0 w j (by omega), h16, Bool.xor_false]

/-- Observation facts that both parity examples read off their certificate tables. Seed bits at
positions `≥ t` lie above the low bits that `obs` copies, and fixing a few of them still leaves the
observation bits free: bit `i` can be `1` while up to `nZero + 2` high bits are `0`, it can be `0`
while up to 29 high bits are `1`, and two distinct observation bits can differ while up to
`nXor + 2` high bits are `0`. Writing the bounds as `_ + 2` lets the lemmas below, which never fix
more than two high bits, apply to both tables without side conditions. -/
public structure HighBitObsProps (obs : u64 → u64) (t nZero nXor : ℕ) : Prop where
  highBits_zero_obs_true : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ nZero + 2 →
    (∀ p ∈ S, t ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = true
  highBits_one_obs_false : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 29 →
    (∀ p ∈ S, t ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = false
  highBits_zero_obs_xor : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ nXor + 2 →
    (∀ p ∈ S, t ≤ p.val) → i ≠ j → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val ≠ (obs w).getLsbD j.val

namespace HighBitObsProps

variable {obs : u64 → u64} {t nZero nXor : ℕ}

public lemma highBit_zero_obs_true (hobs : HighBitObsProps obs t nZero nXor)
    {x : Fin 64} (hx : t ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {x} i
    (by rw [Finset.card_singleton]; omega) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

/-- Two high seed bits can both be set to `b` while observation bit `i` is `!b`. -/
public lemma highPair_flip (hobs : HighBitObsProps obs t nZero nXor)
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

/-- `obs_i ∧ Y` cannot copy a high seed bit: set that bit to `1` while `obs_i = 0`. -/
public lemma obs_and_ne_highBit (hobs : HighBitObsProps obs t nZero nXor)
    (i x : Fin 64) (hx : t ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := hobs.highBits_one_obs_false {x} i (by simp) (by simpa using hx)
  have hspec := h w
  rw [hi, hhigh x (Finset.mem_singleton_self x), Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

/-- A gate `obs_i ∘ Y` cannot copy the high seed bit `a` when `Y` vanishes once a few other high
bits `S` are cleared. For AND this is `obs_and_ne_highBit`; for XOR, clear `a` and `S` together
while `obs_i = 1`, so the gate outputs `1` but bit `a` is `0`. -/
public lemma obs_bin_zeroOnLow_ne_highBit (hobs : HighBitObsProps obs t nZero nXor)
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

public lemma obs_bin_seedBit_impossible (hobs : HighBitObsProps obs t nZero nXor)
    {a m i : Fin 64} (ha : t ≤ a.val) (hm : t ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False :=
  hobs.obs_bin_zeroOnLow_ne_highBit ha isXor (fun w => w.getLsbD m.val) {m}
    (by rw [Finset.card_singleton]; omega) (by simpa using hm)
    (fun w hw => hw m (Finset.mem_singleton_self m)) hval

/-- `obs_i ⊕ obs_j` cannot copy a high seed bit `k`: if `i = j` the XOR is constantly `0`;
otherwise clear `k` while the two observation bits differ. -/
public lemma obs_xor_obs_ne_highBit (hobs : HighBitObsProps obs t nZero nXor)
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

/-- `obs_{i₀} ⊕ obs_{i₁}` cannot equal `w_a ⊕ w_b` for distinct high bits: if `i₀ = i₁` the left
side is `0` while the seed `2^a` makes the right side `1`; otherwise clear `a` and `b` while the
two observation bits differ. -/
public lemma obs_xor_obs_ne_xor_highSeedBits (hobs : HighBitObsProps obs t nZero nXor)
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

end HighBitObsProps

structure OddParityObsProps (obs : u64 → u64) : Prop extends HighBitObsProps obs 4 1 0 where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  bit4_one_hiBit_zero_obs_false : ∀ (h i : Fin 64), 5 ≤ h.val → ∃ w : u64,
    w.getLsbD 4 = true ∧ w.getLsbD h.val = false ∧ (obs w).getLsbD i.val = false
  hiBits_zero_obs_and : ∀ (a m i j : Fin 64), 5 ≤ a.val → 5 ≤ m.val → ∃ w : u64,
    w.getLsbD a.val = false ∧ w.getLsbD m.val = false ∧
      (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  highBit_ne_and_zero : ∀ l i x : Fin 64, 4 ≤ x.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD x.val ∧ (obs w).getLsbD i.val = false
  tripleXor_ne_highBit : ∀ (k l i j : Fin 64), 4 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val))

lemma OddParityObsProps.hiBit_zero_obs_false {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (k i : Fin 64) (hk : 5 ≤ k.val) :
    ∃ w : u64, w.getLsbD k.val = false ∧ (obs w).getLsbD i.val = false :=
  let ⟨w, _, hk0, hi0⟩ := hobs.bit4_one_hiBit_zero_obs_false k i hk; ⟨w, hk0, hi0⟩

structure OddParityInv extends InvCircuit where
  hobs : OddParityObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

def obsTable : Vector u64 64 := #v[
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

@[expose] public def obsBatchIdx (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma obsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 0 (by decide) r)) =
      obsTable[obsBatchIdx 0 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 16 (by decide) r)) =
      obsTable[obsBatchIdx 16 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 32 (by decide) r)) =
      obsTable[obsBatchIdx 32 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 48 (by decide) r)) =
      obsTable[obsBatchIdx 48 (by decide) r] := by
  decide +kernel

/-- A 64-entry table of `f ∘ seed64` is checked by `decide` in four batches of 16 seeds;
this glues the four batch facts back into one statement about every seed. -/
public lemma seed64_table_eq (f : u64 → u64) (tbl : Vector u64 64)
    (h₀ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 0 (by decide) r)) = tbl[obsBatchIdx 0 (by decide) r])
    (h₁ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 16 (by decide) r)) = tbl[obsBatchIdx 16 (by decide) r])
    (h₂ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 32 (by decide) r)) = tbl[obsBatchIdx 32 (by decide) r])
    (h₃ : ∀ r : Fin 16, f (seed64 (obsBatchIdx 48 (by decide) r)) = tbl[obsBatchIdx 48 (by decide) r]) :
    ∀ r : Fin 64, f (seed64 r) = tbl[r] := by
  intro r
  by_cases h16 : r.val < 16
  · have hr : r = obsBatchIdx 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [obsBatchIdx])
    rw [hr]
    exact h₀ ⟨r.val, h16⟩
  · by_cases h32 : r.val < 32
    · have hr : r = obsBatchIdx 16 (by decide) ⟨r.val - 16, by omega⟩ :=
        Fin.ext (by simp [obsBatchIdx]; omega)
      rw [hr]
      exact h₁ ⟨r.val - 16, by omega⟩
    · by_cases h48 : r.val < 48
      · have hr : r = obsBatchIdx 32 (by decide) ⟨r.val - 32, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]
        exact h₂ ⟨r.val - 32, by omega⟩
      · have hr : r = obsBatchIdx 48 (by decide) ⟨r.val - 48, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]
        exact h₃ ⟨r.val - 48, by omega⟩

lemma obsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = obsTable[r] :=
  seed64_table_eq _ _ obsTable_eq_00_16 obsTable_eq_16_32 obsTable_eq_32_48 obsTable_eq_48_64

@[expose] public def orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => orMaskAux tbl p f k |||
      if h : k < 64 then (if p ⟨k, h⟩ tbl[k] then f tbl[k] else 0#64) else 0#64

public lemma exists_of_orMask_getLsbD (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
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

public lemma exists_of_orMask_eq_allOnes (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (h : orMaskAux tbl p f 64 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true :=
  exists_of_orMask_getLsbD tbl p f i (by rw [h, BitVec.getLsbD_allOnes]; simp [i.isLt])

@[expose] public def obsCovers (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : Bool :=
  orMaskAux tbl p f 64 == BitVec.allOnes 64

def obsTableCheck (tbl : Vector u64 64) : Bool :=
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

/-- Early-exit OR of per-row bit masks: it succeeds as soon as the accumulated mask is all ones.
Every certificate check below is an instance, with a row mask whose set bits mark output bits
for which that row's seed is a counterexample. -/
@[expose] public def orMaskRows {α : Type} (f : α → u64) (rows : List α) (acc : u64) : Bool :=
  if acc == BitVec.allOnes 64 then true
  else match rows with
  | [] => false
  | x :: rest => orMaskRows f rest (acc ||| f x)

/-- If the early-exit OR succeeds, each bit `j` is set in the starting mask or in some row's mask,
so some row witnesses the property that the row mask encodes at bit `j`. -/
public lemma orMaskRows_sound {α : Type} (f : α → u64) (rows : List α) (acc : u64)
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

/-- Row `(b, x)` flips `x` exactly when `b ≠ x_l ⊕ x_i`, so a set bit `j` marks
`b ≠ x_l ⊕ x_i ⊕ x_j`. -/
def orMaskTripleAux (rows : List (Bool × u64)) (l i : Fin 64) (acc : u64) : Bool :=
  orMaskRows (fun p => if p.1 ^^ p.2.getLsbD l.val ^^ p.2.getLsbD i.val then ~~~p.2 else p.2)
    rows acc

lemma orMaskTripleAux_sound (rows : List (Bool × u64)) (l i : Fin 64) (acc : u64)
    (h : orMaskTripleAux rows l i acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨
      ∃ p ∈ rows, p.1 ≠ (p.2.getLsbD l.val ^^ (p.2.getLsbD i.val ^^ p.2.getLsbD j.val)) := by
  rcases orMaskRows_sound _ rows acc h j with hacc | ⟨⟨b, x⟩, hp, hcur⟩
  · exact Or.inl hacc
  · refine Or.inr ⟨(b, x), hp, ?_⟩
    have hbit : ∀ (fb xl xi xj : Bool),
        (if (fb ^^ xl ^^ xi) then !xj else xj) = true →
        fb ≠ (xl ^^ (xi ^^ xj)) := by decide
    have hcur' : (if (b ^^ x.getLsbD l.val ^^ x.getLsbD i.val) then
        !(x.getLsbD j.val) else x.getLsbD j.val) = true := by
      dsimp only at hcur
      split_ifs at hcur ⊢
      · simpa [BitVec.getLsbD_not, j.isLt] using hcur
      · exact hcur
    exact hbit _ _ _ _ hcur'

def checkTripleXor (tbl : Vector u64 64) : Bool :=
  let rows4 := (List.finRange 64).map fun r => (decide (16 ≤ r.val ∧ r.val < 48), tbl[r])
  let rowsHi := (List.finRange 64).map fun r => (decide (32 ≤ r.val), tbl[r])
  (List.finRange 64).all fun l =>
    (List.finRange 64).all fun i =>
      if i.val < l.val then true
      else orMaskTripleAux rows4 l i 0#64 && orMaskTripleAux rowsHi l i 0#64

lemma checkTripleXor_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkTripleXor tbl = true) :
    ∀ (k l i j : Fin 64), 4 ≤ k.val → ∃ w : u64,
      w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val)) := by
  have hsymm : ∀ (k l i j : Fin 64), 4 ≤ k.val → l.val ≤ i.val → ∃ w : u64,
      w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val)) := by
    intro k l i j hk hli
    simp only [checkTripleXor, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have hli' := hchk l i
    simp only [show ¬ i.val < l.val by omega, ↓reduceIte, Bool.and_eq_true] at hli'
    rcases (show k.val = 4 ∨ 5 ≤ k.val by omega) with hk4 | hk5
    · rcases orMaskTripleAux_sound _ l i 0#64 hli'.1 j with h0 | ⟨p, hp, hne⟩
      · simp at h0
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨seed64 r, ?_⟩
        rw [hk4, seed64_getLsbD_four, heq r]
        exact hne
    · rcases orMaskTripleAux_sound _ l i 0#64 hli'.2 j with h0 | ⟨p, hp, hne⟩
      · simp at h0
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨seed64 r, ?_⟩
        rw [seed64_getLsbD_hi r k.val hk5 k.isLt, heq r]
        exact hne
  intro k l i j hk
  rcases le_total l.val i.val with hli | hil
  · exact hsymm k l i j hk hli
  · obtain ⟨w, hw⟩ := hsymm k i l j hk hil
    refine ⟨w, fun h => hw ?_⟩
    rw [h]
    exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c))) _ _ _

lemma obsTableCheck_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (hlow : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j)
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hcov : obsTableCheck tbl = true) (htriple : checkTripleXor tbl = true) :
    OddParityObsProps obs := by
  have hnot : ∀ {v : u64} {i : Fin 64}, (~~~v).getLsbD i.val = true → v.getLsbD i.val = false := by
    intro v i hf
    simpa [BitVec.getLsbD_not, i.isLt] using hf
  simp only [obsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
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
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hnot hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_true (by omega)) (decide_eq_true (by omega))
  refine ⟨⟨
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip false i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip true i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i j _ hS hij => ?_⟩, hlow,
    fun h i hh => ?_, fun a m i j ha hm => ?_, fun l i x hx => ?_,
    checkTripleXor_sound heq htriple⟩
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
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb
      rw [hb]; decide
    · simp only [hi, ↓reduceIte] at hb
      rw [hnot hb]; decide
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0hi i
    have hr : 16 ≤ r.val ∧ r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_four, decide_eq_true (by omega)]
    · rw [seed64_getLsbD_hi r h.val hh h.isLt, decide_eq_false (by omega)]
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair i).1.2 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
    · rw [seed64_getLsbD_hi r a.val ha a.isLt, decide_eq_false (by omega)]
    · rw [seed64_getLsbD_hi r m.val hm m.isLt, decide_eq_false (by omega)]
  · rcases (show x.val = 4 ∨ 5 ≤ x.val by omega) with hx4 | hx5
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.2 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [hx4, seed64_getLsbD_four, heq r]
      exact hxor_ne _ _ hp
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.1 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [seed64_getLsbD_hi r x.val hx5 x.isLt, heq r]
      exact hxor_ne _ _ hp

lemma decorationSeed_empirical_props : OddParityObsProps (decorationObs 1 0) :=
  obsTableCheck_sound decorationObs_low4 obsTable_eq
    (show obsTableCheck obsTable = true by decide +kernel)
    (show checkTripleXor obsTable = true by decide +kernel)

lemma obs_not_ne_hiBit {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i k : Fin 64) (hk5 : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(obs w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  obtain ⟨w, hk, hi⟩ := hobs.hiBit_zero_obs_false k i hk5
  have hw := h w
  rw [hi, Bool.not_false, hk] at hw
  exact Bool.noConfusion hw

lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  have h4hi : ∀ (h : Fin 64), 5 ≤ h.val →
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
        (w.getLsbD 4 ^^ w.getLsbD h.val) := by
    intro h hh H
    obtain ⟨w, hw4, hwh, hb⟩ := hobs.bit4_one_hiBit_zero_obs_false h i hh
    have hbit := H w
    rw [hb, hw4, hwh] at hbit
    exact Bool.noConfusion hbit
  intro H
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨w, hwa, hwm, hw1, hw2⟩ := hobs.hiBits_zero_obs_and a m i j ha5 hm5
      have hbit := H w
      rw [hw1, hw2, hwa, hwm] at hbit
      exact Bool.noConfusion hbit
    · exact h4hi a ha5 (fun w => by rw [H w, Bool.xor_comm, show m.val = 4 by omega])
  · have hm5 : 5 ≤ m.val := by
      have : a.val ≠ m.val := fun h => ham (Fin.ext h)
      omega
    exact h4hi m hm5 (fun w => by rw [H w, show a.val = 4 by omega])

lemma obs_ne_xor_seedBits {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hLoHi : ∀ (lo hi : Fin 64), lo.val < 4 → 4 ≤ hi.val →
      (∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False := by
    intro lo hi hlo hhi h'
    by_cases hio : i = lo
    · subst hio
      have hw := h' (BitVec.twoPow 64 hi.val)
      rw [hobs.low_lt4 _ _ hlo, twoPow_getLsbD hi i, twoPow_getLsbD hi hi,
        decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl] at hw
      exact Bool.noConfusion hw
    · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {hi} i lo (by simp)
        (by simpa using hhi) hio
      have hw := h' w
      rw [hhigh hi (Finset.mem_singleton_self hi), Bool.xor_false, ← hobs.low_lt4 _ _ hlo] at hw
      exact hne hw
  by_cases ha4 : 4 ≤ a.val
  · by_cases hm4 : 4 ≤ m.val
    · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true {a, m} i
        ((Finset.card_le_two).trans (by decide))
        (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact ha4
                        · rw [Finset.mem_singleton.mp hp]; exact hm4)
      have hw := h w
      rw [hi, hlow a (Finset.mem_insert_self a {m}),
        hlow m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at hw
      exact Bool.noConfusion hw
    · exact hLoHi m a (by omega) ha4 fun w => by rw [h w, Bool.xor_comm]
  · exact hLoHi a m (by omega) (by omega) h

lemma obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (l i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hi⟩ := hobs.highBit_ne_and_zero l i x hx
  have hw := h w
  rw [hi, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma high_obs_output_is_gate (I : OddParityInv) :
    ∀ k ∈ (outputsOf I.c .obs).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ gatesOf I.c .obs, I.c.outputs k = Wire.gate r := by
  intro k hk
  obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
  have hmem := mem_outputsOf.mp hkS
  rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · obtain ⟨w, hlow, hi'⟩ := I.hobs.highBit_zero_obs_true hk4 i
    have hbit := I.tr_output w k
    rw [hi, I.tr_obs, hi', hlow] at hbit
    simp at hbit
  · rw [hj, wireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

lemma obsGate_high_output_eq_four_or_tripleXor (I : OddParityInv) {k : Fin 64} {r : Fin I.c.size}
    (hk : 4 ≤ k.val) (hout : I.c.outputs k = .gate r) (hr : r ∈ gatesOf I.c .obs)
    (hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < r)).card ≤ 1) :
    (k.val = 4 ∧ ∃ s ∈ gatesOf I.c .const, s < r) ∨
    (∃ s ∈ gatesOf I.c .obs, s < r ∧
      ∃ l i j : Fin 64,
        (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
        (∀ w : u64, w.getLsbD k.val =
          ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)))) := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, w.getLsbD k.val = b := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 k.val)
    rw [BitVec.getLsbD_zero] at h0
    rw [twoPow_getLsbD k k, decide_eq_true rfl] at h1
    rw [← h0] at h1
    exact Bool.noConfusion h1
  have hLeaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
        ∃ s, u = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r)) →
      (∃ i : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD i.val) ∨
      (∃ s ∈ gatesOf I.c .const, s < r ∧ ∃ b : Bool, ∀ w : u64, I.tr w u = b) ∨
      (∃ i j : Fin 64, ∀ w : u64,
        I.tr w u = ((I.obs w).getLsbD i.val && (I.obs w).getLsbD j.val)) ∨
      (∃ s ∈ gatesOf I.c .obs, s < r ∧
        ∃ i j : Fin 64,
          (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
          (∀ w : u64, I.tr w u = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val))) := by
    rintro u (⟨i, rfl⟩ | ⟨s, rfl, hs⟩)
    · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
    obtain ⟨hsG, hsr⟩ := Finset.mem_filter.mp hs
    by_cases hconst : wireClass I.c (.gate s) = .const
    · exact Or.inr (Or.inl ⟨s, mem_gatesOf.mpr hconst, hsr, I.tr 0#64 (.gate s), fun w =>
        trace_const_of_empty_support I.c _ hconst (I.env w) (I.env 0#64)⟩)
    obtain ⟨G⟩ := binGate_of_nonconst I.c s hconst
    have hng : (wireClass I.c (.gate s)).hasGuess = false := by
      rcases Finset.mem_union.mp hsG with h | h <;> rw [mem_gatesOf.mp h]
    have hsO : s ∈ gatesOf I.c .obs := by
      rcases Finset.mem_union.mp hsG with h | h
      · exact absurd (mem_gatesOf.mp h) hconst
      · exact h
    have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng)
    have hinput : ∀ {w : Wire (64 + digitWidth I.rs) I.c.size},
        (∀ j : Fin I.c.size, w = .gate j → j < s) → (wireClass I.c w).hasGuess = false →
        ∃ i : Fin 64, w = .input (Fin.castAdd _ i) :=
      fun hwlt hw => (wire_cases_guessFree hw).resolve_right fun ⟨j, hj, hjG⟩ => by
        have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r) :=
          Finset.mem_filter.mpr ⟨hjG, lt_trans (hwlt j hj) hsr⟩
        exact lt_irrefl _ ((Finset.card_le_one.mp hsmall j hjF s hs) ▸ hwlt j hj)
    obtain ⟨i, hi⟩ := hinput G.lhs_lt hl
    obtain ⟨j, hj⟩ := hinput G.rhs_lt hr'
    have hval : ∀ w : u64, I.tr w (.gate s) =
        boolBin G.isXor ((I.obs w).getLsbD i.val) ((I.obs w).getLsbD j.val) := fun w => by
      rw [InvCircuit.tr, G.trace_eq, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
    cases hisXor : G.isXor
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, fun w => by rw [hval w, hisXor, boolBin_false]⟩))
    · have hval' : ∀ w : u64, I.tr w (.gate s) =
          ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val) := fun w => by
        rw [hval w, hisXor, boolBin_true]
      exact Or.inr (Or.inr (Or.inr ⟨s, hsO, hsr, i, j, hval', hval'⟩))
  have hrO := mem_gatesOf.mp hr
  obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [hrO])
  have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [hrO]))
  have toCone : ∀ {w : Wire (64 + digitWidth I.rs) I.c.size},
      (∀ j : Fin I.c.size, w = .gate j → j < r) → (wireClass I.c w).hasGuess = false →
      (∃ i : Fin 64, w = .input (Fin.castAdd _ i)) ∨
        ∃ s, w = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r) :=
    fun hwlt hw => (wire_cases_guessFree hw).imp id
      fun ⟨j, hj, hjG⟩ => ⟨j, hj, Finset.mem_filter.mpr ⟨hjG, hwlt j hj⟩⟩
  have hv := toCone G.lhs_lt hl
  have hv' := toCone G.rhs_lt hr'
  have hval : ∀ w : u64, w.getLsbD k.val = boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) :=
    fun w => (I.tr_gate_of_output hout w).symm.trans (G.trace_eq (I.env w))
  have hObsIn : ∀ (l : Fin 64) (u : Wire (64 + digitWidth I.rs) I.c.size),
      ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
        ∃ s, u = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r)) →
      (∀ w : u64, w.getLsbD k.val = boolBin G.isXor ((I.obs w).getLsbD l.val) (I.tr w u)) →
      (k.val = 4 ∧ ∃ s ∈ gatesOf I.c .const, s < r) ∨
      (∃ s ∈ gatesOf I.c .obs, s < r ∧
        ∃ l i j : Fin 64,
          (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
          (∀ w : u64, w.getLsbD k.val =
            ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)))) := by
    intro l u hu hlu
    cases hisXor : G.isXor
    · exact (I.hobs.obs_and_ne_highBit l k hk _ fun w => by
        rw [hlu w, hisXor, boolBin_false]).elim
    rcases hLeaf u hu with ⟨i, hf⟩ | ⟨s, hsC, hsr, b, hf⟩ | ⟨i, j, hf⟩ |
        ⟨s, hsO, hsr, i, j, hsVal, hf⟩
    · exact (I.hobs.obs_xor_obs_ne_highBit l i k hk fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]).elim
    · cases b
      · obtain ⟨w, hlow, hl'⟩ := I.hobs.highBit_zero_obs_true hk l
        have hw := hlu w
        rw [hisXor, boolBin_true, hf w, Bool.xor_false, hl', hlow] at hw
        exact Bool.noConfusion hw
      · rcases (show k.val = 4 ∨ 5 ≤ k.val by omega) with hk4 | hk5
        · exact Or.inl ⟨hk4, s, hsC, hsr⟩
        · exact (obs_not_ne_hiBit I.hobs l k hk5 fun w => by
            rw [hlu w, hisXor, boolBin_true, hf w, Bool.xor_true]).elim
    · exact (obs_xor_and_ne_highBit I.hobs l i k hk _ fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]).elim
    · exact Or.inr ⟨s, hsO, hsr, l, i, j, hsVal, fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]⟩
  rcases hv with ⟨l, hl'⟩ | ⟨s, hsEq, hs⟩
  · exact hObsIn l G.rhs hv' fun w => by rw [hval w, hl', I.tr_obs]
  rcases hv' with ⟨l, hl'⟩ | ⟨s', hs'Eq, hs'⟩
  · exact hObsIn l (.gate s) (.inr ⟨s, rfl, hs⟩) fun w => by
      rw [hval w, hsEq, hl', boolBin_comm, I.tr_obs]
  obtain rfl : s = s' := Finset.card_le_one.mp hsmall s hs s' hs'
  cases hisXor : G.isXor
  · rcases hLeaf (.gate s) (.inr ⟨s, rfl, hs⟩) with ⟨i, hf⟩ | ⟨_, _, _, b, hf⟩ | ⟨i, j, hf⟩ |
        ⟨_, _, _, i, j, _, hf⟩
    · obtain ⟨w, hlow, hi⟩ := I.hobs.highBit_zero_obs_true hk i
      have hw := hval w
      rw [hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w, hi, hlow] at hw
      exact Bool.noConfusion hw
    · exact (hnotConst b fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (I.hobs.obs_and_ne_highBit i k hk (fun w => (I.obs w).getLsbD j.val) fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (I.hobs.obs_xor_obs_ne_highBit i j k hk fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
  · exact (hnotConst false fun w => by
      rw [hval w, hisXor, hsEq, hs'Eq, boolBin_true, Bool.xor_self]).elim

lemma obs_high_output_pair_implies_xorXorAny (I : OddParityInv) {ka kb : Fin 64} {ra rb : Fin I.c.size}
    (hka : 4 ≤ ka.val) (hkb : 4 ≤ kb.val) (hkab : ka ≠ kb)
    (houta : I.c.outputs ka = .gate ra) (houtb : I.c.outputs kb = .gate rb)
    (hra : ra ∈ gatesOf I.c .obs) (hrb : rb ∈ gatesOf I.c .obs) (hlt : ra < rb) :
    XorXorAny I.toInvCircuit := by
  have hlt' : ra.val < rb.val := hlt
  have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt I.hsize
  have hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < ra)).card ≤ 1 :=
    Finset.card_le_one.mpr fun s hs s' hs' => by
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)
  rcases obsGate_high_output_eq_four_or_tripleXor I hka houta hra hsmall with
      ⟨hka4, κ, hκ, hκlt⟩ | ⟨_, _, _, l, i, j, _, hraVal⟩
  · exfalso
    have hκlt' : κ.val < ra.val := hκlt
    have hkb5 : 5 ≤ kb.val := by
      have : ka.val ≠ kb.val := fun h => hkab (Fin.ext h)
      omega
    let b₀ : Bool := I.tr 0#64 (.gate κ)
    have hκval : ∀ w : u64, I.tr w (.gate κ) = b₀ := fun w =>
      trace_const_of_empty_support I.c (.gate κ) (mem_gatesOf.mp hκ) (I.env w) (I.env 0#64)
    have hraval : ∀ w : u64, I.tr w (.gate ra) = w.getLsbD 4 := fun w => by
      rw [I.tr_gate_of_output houta, hka4]
    obtain ⟨G⟩ := binGate_of_nonconst I.c rb (by simp [mem_gatesOf.mp hrb])
    have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hrb]))
    obtain ⟨isXor, v, v', hvlt, hv'lt, _, htr⟩ := G
    dsimp only at hl hr'
    have htrB : ∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w v) (I.tr w v') :=
      fun w => (I.tr_gate_of_output houtb w).symm.trans (htr (I.env w))
    have hinput : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ j : Fin I.c.size, u = .gate j → j < rb) →
        (wireClass I.c u).hasGuess = false →
        (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨ u = .gate κ ∨ u = .gate ra := by
      intro u hult hu
      rcases wire_cases_guessFree hu with h | ⟨j, rfl, _⟩
      · exact Or.inl h
      · have hjlt : j.val < rb.val := hult j rfl
        by_cases hj0 : j.val = 0
        · exact Or.inr (Or.inl (congrArg Wire.gate (Fin.ext (by omega))))
        · exact Or.inr (Or.inr (congrArg Wire.gate (Fin.ext (by omega))))
    have hvW := hinput v hvlt hl
    have hv'W := hinput v' hv'lt hr'
    have hsame : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, u = .gate κ ∨ u = .gate ra →
        I.tr 0#64 u = I.tr (BitVec.twoPow 64 kb.val) u := by
      rintro u (rfl | rfl)
      · rw [hκval, hκval]
      · rw [hraval, hraval, BitVec.getLsbD_zero, BitVec.getLsbD_twoPow,
          decide_eq_false (show kb.val ≠ 4 by omega), Bool.and_false]
    cases isXor with
    | true =>
      have hObsOther : ∀ (p : Fin 64) (u : Wire (64 + digitWidth I.rs) I.c.size),
          ((∃ q : Fin 64, u = .input (Fin.castAdd _ q)) ∨ u = .gate κ ∨ u = .gate ra) →
          (∀ w : u64, w.getLsbD kb.val = ((I.obs w).getLsbD p.val ^^ I.tr w u)) → False := by
        rintro p u (⟨q, rfl⟩ | rfl | rfl) heq
        · exact I.hobs.obs_xor_obs_ne_highBit p q kb hkb fun w => by rw [heq w, I.tr_obs]
        · cases hb0 : b₀
          · obtain ⟨w, hlow, hp⟩ := I.hobs.highBit_zero_obs_true hkb p
            have hw := heq w
            rw [hκval w, hb0, Bool.xor_false, hp, hlow] at hw
            exact Bool.noConfusion hw
          · exact obs_not_ne_hiBit I.hobs p kb hkb5 fun w => by
              rw [heq w, hκval w, hb0, Bool.xor_true]
        · exact I.hobs.obs_bin_seedBit_impossible hkb (by decide : 4 ≤ (4 : Fin 64).val) true
            fun w => by rw [heq w, hraval w]; rfl
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact hObsOther p v' hv'W fun w => by rw [htrB w, boolBin_true, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact hObsOther p v (.inr hv) fun w => by rw [htrB w, boolBin_true, I.tr_obs, Bool.xor_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD kb kb,
        decide_eq_true rfl] at h0
      exact Bool.noConfusion h0
    | false =>
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w v') fun w => by
          rw [htrB, boolBin_false, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w v) fun w => by
          rw [htrB, boolBin_false, I.tr_obs, Bool.and_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD kb kb,
        decide_eq_true rfl] at h0
      exact Bool.noConfusion h0
  · exact ⟨ka, l, i, j, hka, hraVal⟩

lemma obsGate_size1_ne_xor_highSeedBits (I : OddParityInv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hGo : (gatesOf I.c .obs).card = 1) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, b = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 a.val)
    simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_true, decide_eq_false ham.symm,
      Bool.xor_false] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hobsConst : ∀ (isXor : Bool) (p : Fin 64) (b : Bool),
      ¬ ∀ w : u64, boolBin isXor ((I.obs w).getLsbD p.val) b =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro isXor p b h
    cases isXor
    · cases b
      · exact hnotConst false fun w => by simpa [boolBin_false] using h w
      · obtain ⟨w, hwa, hwm, hp⟩ := I.hobs.highPair_flip false ha hm p
        have hw := h w
        rw [hwa, hwm, Bool.xor_self, boolBin_false, hp] at hw
        simp at hw
    · obtain ⟨w, hwa, hwm, hp⟩ := I.hobs.highPair_flip b ha hm p
      have hw := h w
      rw [hwa, hwm, Bool.xor_self, boolBin_true, hp] at hw
      cases b <;> simp at hw
  have hrO := mem_gatesOf.mp hr'O
  obtain ⟨G⟩ := binGate_of_nonconst I.c r' (by simp [hrO])
  have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [hrO]))
  obtain ⟨isXor, v, v', hlt, hlt', _, htr⟩ := G
  dsimp only at hl hr'
  have harg : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k : Fin I.c.size, u = .gate k → k < r') →
      (wireClass I.c u).hasGuess = false →
      (∃ i : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD i.val) ∨
      (∃ b : Bool, ∀ w : u64, I.tr w u = b) := by
    intro u hult hu
    rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨j, rfl, hjG⟩
    · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
    · rcases Finset.mem_union.mp hjG with hjC | hjO
      · exact Or.inr ⟨I.tr 0#64 (.gate j), fun w =>
          trace_const_of_empty_support I.c (.gate j) (mem_gatesOf.mp hjC)
            (I.env w) (I.env 0#64)⟩
      · have heq := Finset.card_le_one.mp (le_of_eq hGo) j hjO r' hr'O
        exact absurd (heq ▸ hult j rfl) (lt_irrefl _)
  have hbin : ∀ w : u64, boolBin isXor (I.tr w v) (I.tr w v') =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w =>
    (htr (I.env w)).symm.trans (hval w)
  rcases harg v hlt hl with ⟨p, hp⟩ | ⟨b₁, hb₁⟩ <;> rcases harg v' hlt' hr' with ⟨q, hq⟩ | ⟨b₂, hb₂⟩
  · cases isXor
    · exact obs_and_ne_xor_highBits I.hobs p q a m ham ha hm fun w => by
        simpa [hp w, hq w, boolBin_false] using hbin w
    · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => by
        simpa [hp w, hq w, boolBin_true] using hbin w
  · exact hobsConst isXor p b₂ fun w => by simpa [hp w, hb₂ w] using hbin w
  · exact hobsConst isXor q b₁ fun w => by
      rw [boolBin_comm]; simpa [hb₁ w, hq w] using hbin w
  · exact hnotConst (boolBin isXor b₁ b₂) fun w => by simpa [hb₁ w, hb₂ w] using hbin w

lemma classify_circuit (I : OddParityInv) :
    Covered I.toInvCircuit ∨ OneSlack I.toInvCircuit ∨ XorXorAny I.toInvCircuit := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum : (outputsOf I.c .obs).card + (outputsOf I.c .guess).card +
      (outputsOf I.c .mix).card = 64 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0 : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0 ⊢; omega
  have hmix := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hT := card_le_of_outputs_are_gates I.c hinj _ _ (high_obs_output_is_gate I)
  have hobsT := S_obs_card_le_four_add_high I.c
  have hG := gate_classes_card I.c
  have hS58 : (outputsOf I.c .guess).card ≤ 58 := I.toInvCircuit.outputsOf_guess_card_le hle
  set T := (outputsOf I.c .obs).filter (fun k => 4 ≤ k.val)
  have h_need_six : 6 ≤ (outputsOf I.c .obs).card + (outputsOf I.c .mix).card := by omega
  have h_obs_add_mix_ge_two : 2 ≤ (gatesOf I.c .obs).card + (gatesOf I.c .mix).card := by omega
  have h_const_add_guess_le_one :
      (gatesOf I.c .const).card + (gatesOf I.c .guess).card ≤ 1 := by omega
  have h_const_le_one : (gatesOf I.c .const).card ≤ 1 := by omega
  by_cases hT2 : 2 ≤ T.card
  · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨r₁, hr₁, ho₁⟩ := high_obs_output_is_gate I k₁ hk₁
    obtain ⟨r₂, hr₂, ho₂⟩ := high_obs_output_is_gate I k₂ hk₂
    have h4₁ := (Finset.mem_filter.mp hk₁).2
    have h4₂ := (Finset.mem_filter.mp hk₂).2
    rcases lt_trichotomy r₁ r₂ with h | rfl | h
    · exact Or.inr (Or.inr (obs_high_output_pair_implies_xorXorAny I h4₁ h4₂ hne ho₁ ho₂ hr₁ hr₂ h))
    · exact (hne (I.outputs_injective (ho₁.trans ho₂.symm))).elim
    · exact Or.inr (Or.inr (obs_high_output_pair_implies_xorXorAny I h4₂ h4₁ (Ne.symm hne) ho₂ ho₁ hr₂ hr₁ h))
  · have hT1 : T.card ≤ 1 := by omega
    have h_obs_le_five : (outputsOf I.c .obs).card ≤ 5 := by omega
    have h_mix_pos : 1 ≤ (gatesOf I.c .mix).card := by omega
    have h_not_all_obsConst : (gatesOf I.c .const).card + (gatesOf I.c .obs).card < 3 := by omega
    have hC1 : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
        k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card := by
      intro k hk hk4
      obtain ⟨r, hr, hout⟩ := high_obs_output_is_gate I k (Finset.mem_filter.mpr ⟨hk, hk4⟩)
      have hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < r)).card ≤ 1 := by
        have hrU : r ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := Finset.mem_union_right _ hr
        have hssub := Finset.card_lt_card
          ((Finset.filter_ssubset (p := fun s => s < r)).mpr ⟨r, hrU, lt_irrefl r⟩)
        have hunion := Finset.card_union_le (gatesOf I.c .const) (gatesOf I.c .obs)
        omega
      rcases obsGate_high_output_eq_four_or_tripleXor I hk4 hout hr hsmall with
          ⟨hk4', s, hs, _⟩ | ⟨s, hsO, hsr, _, i, j, hsVal, _⟩
      · exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
      · exfalso
        have hGo2 : 2 ≤ (gatesOf I.c .obs).card := by
          have hsub : ({s, r} : Finset (Fin I.c.size)) ⊆ gatesOf I.c .obs :=
            Finset.insert_subset hsO (Finset.singleton_subset_iff.mpr hr)
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hsr.ne] at this
        have hGo_eq2 : (gatesOf I.c .obs).card = 2 := by omega
        have hGm_eq1 : (gatesOf I.c .mix).card = 1 := by omega
        have hGg_eq0 : (gatesOf I.c .guess).card = 0 := by omega
        have hT_eq1 : T.card = 1 := by
          have : 1 ≤ T.card := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hk4⟩⟩
          omega
        have hSobs5 : (outputsOf I.c .obs).card = 5 := by omega
        have hSmix1 : (outputsOf I.c .mix).card = 1 := by omega
        have hSguess58 : (outputsOf I.c .guess).card = 58 := by omega
        have hprod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card := by
          rw [hSguess58] at hcap ⊢; omega
        have hlow4 : ∀ x : Fin 64, x ∉ outputsOf I.c .obs → 4 ≤ x.val := by
          intro x hx
          have hsplit := Finset.card_filter_add_card_filter_not (s := outputsOf I.c .obs)
            (fun y : Fin 64 => 4 ≤ y.val)
          have hsub : (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) ⊆ lowBits 4 :=
            fun y hy => mem_lowBits.mpr (by have := (Finset.mem_filter.mp hy).2; omega)
          have hcard4 := card_lowBits (n := 4) (by decide)
          have heq4 : (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) = lowBits 4 :=
            Finset.eq_of_subset_of_card_le hsub (by change T.card + _ = _ at hsplit; omega)
          by_contra hlt4
          have hmem : x ∈ (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) := by
            rw [heq4, mem_lowBits]; omega
          exact hx (Finset.mem_filter.mp hmem).1
        obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
        obtain ⟨r_mix, hr_mix, ha⟩ := S_mix_output_is_gate I.c a haS
        have hmin : IsLeast ↑(gatesOf I.c .mix) r_mix :=
          ⟨hr_mix, fun q hq => by
            rw [Finset.card_le_one.mp (le_of_eq hGm_eq1) q hq r_mix hr_mix]⟩
        obtain ⟨G, huObs, huGuess⟩ := earliestMixGate_inputs I.c hmin
        have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg_eq0
        obtain ⟨j_g, hj_g⟩ : ∃ j_g : Fin (digitWidth I.rs), G.rhs = .input (Fin.natAdd 64 j_g) := by
          rcases wire_cases G.rhs with ⟨p, hp⟩ | ⟨j_g, hj_g⟩ | ⟨q, hq⟩
          · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
          · exact ⟨j_g, hj_g⟩
          · exact absurd (hGg0 ▸ mem_gatesOf.mpr (hq ▸ huGuess)) (Finset.notMem_empty q)
        have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
          (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card hprod_eq).symm
        have hunivG : guessInIndices I.c = Finset.univ :=
          Finset.eq_univ_of_card _
            (by rw [card_guessInIndices I.c hinj hGg_eq0, hguessD, Fintype.card_fin])
        obtain ⟨m, hmS, hm⟩ := (Finset.mem_filter.mp (hunivG ▸ Finset.mem_univ j_g)).2
        have haO : a ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h); simp at this
        have hmO : m ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
        have ha4 : 4 ≤ a.val := hlow4 a haO
        have hm4 : 4 ≤ m.val := hlow4 m hmO
        have ham : a ≠ m := fun h => by rw [h, hm] at ha; cases ha
        have hka : k ≠ a := fun h => haO (h ▸ hk)
        have hvalM : ∀ w : u64,
            w.getLsbD a.val = boolBin G.isXor (I.tr w G.lhs) (w.getLsbD m.val) := fun w => by
          rw [← I.tr_gate_of_output ha w, InvCircuit.tr, G.trace_eq, hj_g,
            ← InvCircuit.tr, ← InvCircuit.tr, I.tr_guess, I.digit_of_output hm w]
        rcases wire_cases G.lhs with ⟨p, hp⟩ | ⟨j', hj'⟩ | ⟨q, hq⟩
        · exact I.hobs.obs_bin_seedBit_impossible ha4 hm4 G.isXor fun w => by
            rw [hvalM w, hp, I.tr_obs]
        · rw [hj', wireClass_natAdd] at huObs; simp at huObs
        · have hGo_pair : gatesOf I.c .obs = {s, r} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hsO (Finset.singleton_subset_iff.mpr hr))
              (by rw [Finset.card_pair hsr.ne, hGo_eq2])).symm
          have hqO : q ∈ ({s, r} : Finset (Fin I.c.size)) :=
            hGo_pair ▸ mem_gatesOf.mpr (hq ▸ huObs)
          rcases Finset.mem_insert.mp hqO with rfl | hqr
          · cases hisXor : G.isXor
            · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate q)) fun w => by
                simpa [hisXor, hq, boolBin_false, Bool.and_comm] using hvalM w
            · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i j a m ha4 hm4 ham fun w => by
                have hw := hvalM w
                rw [hisXor, hq, boolBin_true, hsVal w] at hw
                rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · rw [Finset.mem_singleton.mp hqr] at hq
            exact highBit_ne_boolBin_bits hka ham.symm G.isXor fun w => by
              rw [hvalM w, hq, I.tr_gate_of_output hout w]
    by_cases h58 : (outputsOf I.c .guess).card = 58
    · exact Or.inl ⟨by rw [h58] at hcap ⊢; omega, by omega, hC1, h_const_le_one⟩
    · have hT0 : T = ∅ := by
        by_contra hTne
        obtain ⟨k₀, hk₀⟩ := Finset.ne_empty_iff_nonempty.mp hTne
        have hnc : 1 ≤ (gatesOf I.c .const).card :=
          (hC1 k₀ (Finset.mem_filter.mp hk₀).1 (Finset.mem_filter.mp hk₀).2).2
        have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
        have h_need_seven : 7 ≤ (outputsOf I.c .obs).card + (outputsOf I.c .mix).card := by omega
        have h_mix_le_one : (gatesOf I.c .mix).card ≤ 1 := by omega
        omega
      have hsub : outputsOf I.c .obs ⊆ lowBits 4 := fun k hk =>
        mem_lowBits.mpr (by
          by_contra h
          exact Finset.notMem_empty k (hT0 ▸ Finset.mem_filter.mpr ⟨hk, by omega⟩))
      have hTcard : T.card = 0 := by rw [hT0]; rfl
      have hcard4 := card_lowBits (n := 4) (by decide)
      have hSobs4 : (outputsOf I.c .obs).card = 4 := by have := Finset.card_le_card hsub; omega
      have hSmix3 : (outputsOf I.c .mix).card = 3 := by omega
      have h57 : (outputsOf I.c .guess).card = 57 := by omega
      have h_const_zero : (gatesOf I.c .const).card = 0 := by omega
      exact Or.inr (Or.inl ⟨by rw [h57]; exact hle,
        Finset.eq_of_subset_of_card_le hsub (by omega), hSmix3,
        Finset.card_eq_zero.mp h_const_zero⟩)

lemma covered_impossible (I : OddParityInv) (h : Covered I.toInvCircuit) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hobsHigh := h.obs_high
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h4card := card_lowBits (n := 4) (by decide)
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsSub5 : outputsOf I.c .obs ⊆ lowBits 5 := fun k hk => by
    by_cases hk4 : 4 ≤ k.val
    · have := (hobsHigh k hk hk4).1
      exact mem_lowBits.mpr (by omega)
    · exact mem_lowBits.mpr (by omega)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hobsSub4 : (4 : Fin 64) ∉ outputsOf I.c .obs → outputsOf I.c .obs ⊆ lowBits 4 :=
    fun h4 k hk => mem_lowBits.mpr (by
      by_contra hlt
      have hk4 : k = 4 := Fin.ext (hobsHigh k hk (by omega)).1
      exact h4 (hk4 ▸ hk))
  have hfourGates : (4 : Fin 64) ∈ outputsOf I.c .obs →
      1 ≤ (gatesOf I.c .const).card ∧ 1 ≤ (gatesOf I.c .obs).card := fun h4 => by
    obtain ⟨r, hr, _⟩ := high_obs_output_is_gate I 4 (Finset.mem_filter.mpr ⟨h4, by decide⟩)
    exact ⟨(hobsHigh 4 h4 (by decide)).2, Finset.card_pos.mpr ⟨r, hr⟩⟩
  have hobsEq5 : (4 : Fin 64) ∈ outputsOf I.c .obs → outputsOf I.c .obs = lowBits 5 :=
    fun h4 => by
      have h_const_obs := hfourGates h4
      have h_mix_le_one : (gatesOf I.c .mix).card ≤ 1 := by omega
      exact Finset.eq_of_subset_of_card_le hobsSub5 (by omega)
  have h_obs_regime : (outputsOf I.c .obs).card ≤ 4 ∨
      (1 ≤ (gatesOf I.c .const).card ∧ 1 ≤ (gatesOf I.c .obs).card) := by
    by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
    · exact Or.inr (hfourGates h4)
    · exact Or.inl (h4card ▸ Finset.card_le_card (hobsSub4 h4))
  have h_mix_output_pos : 1 ≤ (outputsOf I.c .mix).card := by omega
  have hne : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (h_mix_output_pos.trans hmixle)
  have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
    (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card h.prod_eq).symm
  have hcov : (gatesOf I.c .guess).card = 0 →
      ∀ j : Fin (digitWidth I.rs),
        ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun hGg j => by
    have huniv : guessInIndices I.c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [card_guessInIndices I.c hinj hGg, hguessD, Fintype.card_fin])
    have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  let r₀ := (gatesOf I.c .mix).min' hne
  have hmin := (gatesOf I.c .mix).isLeast_min' hne
  by_cases h_earliestMix_isOutput : ∃ a, I.c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := h_earliestMix_isOutput
    have hNotObsHigh : 1 ≤ (gatesOf I.c .obs).card + (gatesOf I.c .guess).card →
        ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 4 ≤ k.val := fun h_obs_or_guess k hk => by
      by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
      · rw [hobsEq5 h4, mem_lowBits] at hk
        omega
      · have h_obs_ge_four : 4 ≤ (outputsOf I.c .obs).card := by omega
        rw [Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega), mem_lowBits] at hk
        omega
    obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
      earliestMixGate_inputs I.c hmin
    have haO : a ∉ outputsOf I.c .obs := fun h => by
      have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hmin.1] at this; simp at this
    have hGuessSeed : (gatesOf I.c .guess).card = 0 →
        ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val :=
      fun hGg => by
        have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg
        obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth I.rs), uGuess = .input (Fin.natAdd 64 j) := by
          rcases wire_cases uGuess with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huGuess; simp at huGuess
          · exact ⟨j, rfl⟩
          · exact absurd (hGg0 ▸ mem_gatesOf.mpr huGuess) (Finset.notMem_empty k)
        obtain ⟨m, hmS, hm⟩ := hcov hGg j
        exact ⟨m, hmS, (fun h => by rw [h, hm] at ha; cases ha),
          fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩
    rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · by_cases hGg : (gatesOf I.c .guess).card = 0
      · obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
        have hmO : m ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
        have hPairHigh : 4 ≤ a.val ∨ 4 ≤ m.val := by
          by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
          · have ha_notLow5 : ¬ a.val < 5 := by rw [← mem_lowBits, ← hobsEq5 h4]; exact haO
            exact Or.inl (by omega)
          · by_contra hcon
            push Not at hcon
            have hsub : insert a (insert m (outputsOf I.c .obs)) ⊆ lowBits 4 := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.1
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.2
              exact hobsSub4 h4 hk
            have haM : a ∉ insert m (outputsOf I.c .obs) := by
              rw [Finset.mem_insert, not_or]; exact ⟨ham, haO⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem haM, Finset.card_insert_of_notMem hmO, h4card] at hcard
            have h_need_four_mix : 4 ≤ (gatesOf I.c .mix).card := by omega
            omega
        have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (w.getLsbD m.val) :=
          fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr,
              I.tr_obs, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hval w)
        · exact obs_ne_xor_seedBits I.hobs i a m hPairHigh fun w => by
            rw [hval w, boolBin_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · have h4 := hNotObsHigh (by omega)
        have h_no_const : (gatesOf I.c .const).card = 0 := by omega
        have hGg_le1 : (gatesOf I.c .guess).card ≤ 1 := by omega
        obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit h.prod_eq
          (Finset.card_eq_zero.mp h_no_const) 1 hGg_le1 le_rfl uGuess huGuess
        have hGuessHigh : ∀ k ∈ S, 4 ≤ k.val := fun k hk =>
          h4 k (fun h => by
            have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)
        exact I.hobs.obs_bin_zeroOnLow_ne_highBit (h4 a haO) isXor (fun w => I.tr w uGuess)
          S hScard hGuessHigh hZ
          (fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, I.tr_obs])
    · rw [wireClass_natAdd] at huObs; simp at huObs
    · have hr'O : r' ∈ gatesOf I.c .obs := mem_gatesOf.mpr huObs
      have hobsLe1 : (gatesOf I.c .obs).card ≤ 1 := by omega
      have hGo1 : (gatesOf I.c .obs).card = 1 :=
        le_antisymm hobsLe1 (Finset.card_pos.mpr ⟨r', hr'O⟩)
      have hGg : (gatesOf I.c .guess).card = 0 := by omega
      have h4 := hNotObsHigh (by omega)
      obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
      have hmO : m ∉ outputsOf I.c .obs := fun h => by
        have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
      have hmain : ∀ w : u64,
          w.getLsbD a.val = boolBin isXor (I.tr w (.gate r')) (w.getLsbD m.val) := fun w => by
        rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr, hmw w]
      cases isXor
      · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate r')) (fun w => by
          simpa [boolBin_false, Bool.and_comm] using hmain w)
      · exact obsGate_size1_ne_xor_highSeedBits I hr'O hGo1 (h4 a haO) (h4 m hmO) ham fun w => by
          have hw := hmain w
          rw [boolBin_true] at hw
          rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · push Not at h_earliestMix_isOutput
    have h1 := S_mix_card_add_unused_le I.c hinj {r₀}
      (Finset.singleton_subset_iff.mpr hmin.1)
      (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact h_earliestMix_isOutput k)
    rw [Finset.card_singleton] at h1
    have h4 : (4 : Fin 64) ∉ outputsOf I.c .obs := fun h4 => by
      have h_const_obs := hfourGates h4
      have h_need_four_gates : 4 ≤ I.c.size := by omega
      omega
    have hobsSet : outputsOf I.c .obs = lowBits 4 := by
      have h_mix_le_two : (outputsOf I.c .mix).card ≤ 2 := by omega
      exact Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega)
    have hSobs4 : (outputsOf I.c .obs).card = 4 := by rw [hobsSet]; exact h4card
    have hGmix3 : (gatesOf I.c .mix).card = 3 := by omega
    have hsize3 : I.c.size = 3 := by omega
    have huniv : gatesOf I.c .mix = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hGmix3, Fintype.card_fin, hsize3])
    have hGguess : (gatesOf I.c .guess).card = 0 := by omega
    have hr₀0 : r₀.val = 0 := by
      have hle : r₀.val ≤ 0 :=
        hmin.2 (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin I.c.size))
      omega
    let r₁ : Fin I.c.size := ⟨1, by omega⟩
    have hne01 : r₀ ≠ r₁ := fun h => by
      have := congrArg Fin.val h; simp only [r₁] at this; omega
    have hr₁out : ∃ a, I.c.outputs a = .gate r₁ := by
      by_contra hno
      push Not at hno
      have h2 := S_mix_card_add_unused_le I.c hinj {r₀, r₁}
        (by rw [huniv]; exact Finset.subset_univ _)
        (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact h_earliestMix_isOutput
                        · rw [Finset.mem_singleton.mp hr]; exact hno)
      rw [Finset.card_pair hne01] at h2
      omega
    obtain ⟨a, ha⟩ := hr₁out
    have hhigh : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 4 ≤ k.val :=
      fun k hk => not_lt.mp (by
        rw [← mem_lowBits, ← hobsSet]
        intro h; rw [mem_outputsOf.mp h] at hk; cases hk)
    have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
    have ha4 : 4 ≤ a.val := hhigh a (by rw [ha, mem_gatesOf.mp hr₁mix])
    have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
        ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
      obtain ⟨m, hm, hmo⟩ := hcov hGguess j
      exact ⟨m, hhigh m (by rw [mem_outputsOf.mp hm]),
        (fun h => by rw [h, ha] at hmo; cases hmo),
        I.digit_of_output hmo⟩
    obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
    have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
      rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
    obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
      gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
    have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
      (I.tr_gate_of_output ha w).symm.trans (htr (I.env w))
    obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀
    cases isXor with
    | false =>
      cases hshape with
      | gateGate =>
        exact I.hobs.obs_bin_seedBit_impossible ha4 hm₀4 isXor₀ fun w => by
          rw [hval w, boolBin_false, Bool.and_self, hg0, hm₀]
      | gateObs i =>
        exact I.hobs.obs_and_ne_highBit i a ha4 (fun w => I.tr w (.gate r₀)) (fun w => by
          simpa [boolBin_false, I.tr_obs, Bool.and_comm] using (hval w).symm)
      | gateGuess j =>
        obtain ⟨m, _, hma, hmw⟩ := hU j
        exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) (fun w => by
          simpa [boolBin_false, I.tr_guess, hmw, Bool.and_comm] using hval w)
      | obsGuess i j =>
        exact I.hobs.obs_and_ne_highBit i a ha4 (fun w => I.digit w j) (fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hval w).symm)
    | true =>
      cases hshape with
      | gateGate =>
        have hw := hval (BitVec.twoPow 64 a.val)
        simp only [boolBin_true, Bool.xor_self, twoPow_getLsbD, decide_true] at hw
        exact Bool.noConfusion hw
      | gateObs i =>
        cases isXor₀
        · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha4 hm₀4 i
          have hw := hval w
          simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hwa, hwm, hi,
            Bool.not_false, Bool.and_false, Bool.false_xor] at hw
          exact Bool.noConfusion hw
        · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a m₀ ha4 hm₀4
            (Ne.symm hm₀a) fun w => by
              have hw := hval w
              simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
              rw [hw]
              cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                cases w.getLsbD m₀.val <;> rfl
      | gateGuess j =>
        obtain ⟨m', hm'4, hm'a, hm'⟩ := hU j
        cases isXor₀
        · have hw := hval (BitVec.twoPow 64 a.val)
          simp only [hg0, I.tr_guess, boolBin_true, boolBin_false, hm₀, hm', twoPow_getLsbD,
            decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
            Bool.xor_false] at hw
          exact Bool.noConfusion hw
        · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {a, m₀, m'} i₀
            (by have := Finset.card_insert_le a {m₀, m'}; have := Finset.card_le_two (a := m₀) (b := m'); omega)
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact ha4
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hm₀4
              · rw [Finset.mem_singleton.mp hp]; exact hm'4)
          have hw := hval w
          simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm',
            hlow a (Finset.mem_insert_self a _),
            hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
            hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))),
            hi₀, Bool.xor_false] at hw
          exact Bool.noConfusion hw
      | obsGuess i j =>
        obtain ⟨m', hm'4, _, hm'⟩ := hU j
        exact I.hobs.obs_bin_seedBit_impossible ha4 hm'4 true fun w => by
          rw [hval w, I.tr_obs, I.tr_guess, hm']

lemma oneSlack_impossible (I : OddParityInv) (h : OneSlack I.toInvCircuit) : False := by
  have hprod := h.prod_le
  have hobsSet := h.obs_eq
  have hmixCard := h.mix_card
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hsize3 : I.c.size = 3 := by omega
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hge4 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 4 ≤ k.val :=
    fun k hk => not_lt.mp (by
      rw [← mem_lowBits, ← hobsSet]
      intro h; rw [mem_outputsOf.mp h] at hk; cases hk)
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r => by
    by_contra hno
    push Not at hno
    have h1 := S_mix_card_add_unused_le I.c hinj {r}
      (by rw [hGmix]; exact Finset.subset_univ _)
      (fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hno)
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  have ha : 4 ≤ a.val := hge4 a (by rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)])
  have hb : 4 ≤ b.val := hge4 b (by rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)])
  have hab : a ≠ b := fun h => by
    subst h; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  have h_gate0_isXor : isXor₀ = true := by
    cases isXor₀
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha (fun w => I.digit w α₀) (fun w => (hg0 w).symm)).elim
    · rfl
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hge4 m (by rw [mem_outputsOf.mp hmS]),
      (fun h => by rw [h, hob] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hObsXorGuess : ∀ {x : Fin 64}, 4 ≤ x.val → ∀ {i : Fin 64} {j : Fin (digitWidth I.rs)},
      (∀ w : u64, w.getLsbD x.val = ((I.obs w).getLsbD i.val ^^ I.digit w j)) →
      j ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) := by
    intro x hx i j hval
    have hxor : ∀ o d : Bool, d = ((o ^^ d) ^^ o) := by decide
    refine ⟨fun hj => ?_, fun w => by rw [hval w]; exact hxor _ _⟩
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact I.hobs.obs_bin_seedBit_impossible hx (hge4 m (by rw [mem_outputsOf.mp hmS])) true
      fun w => by rw [hval w, I.digit_of_output hmo]; rfl
  subst h_gate0_isXor
  obtain ⟨hα₀, h0⟩ := hObsXorGuess ha hg0
  have hJcard : (guessInIndices I.c).card = (outputsOf I.c .guess).card :=
    card_guessInIndices I.c hinj hGguess
  have hM57 : (outputsOf I.c .guess).card = 57 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0c : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    have hobs4 : (outputsOf I.c .obs).card = 4 := by
      rw [hobsSet]; exact card_lowBits (n := 4) (by decide)
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0c hobs4 hmixCard ⊢; omega
  have hAll : ∃ g : Fin I.rs.prod, ∀ j ∈ guessInIndices I.c, digitBits I.rs g j = true := by
    obtain ⟨g, hg⟩ := I.guess_eval_surjective (fun _ => true)
    refine ⟨g, fun j hj => ?_⟩
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    have hm := congrFun hg ⟨m, hmS⟩
    simpa [hmo, Program.trace_input, inputWires_natAdd] using hm
  rcases digitBits_local_forcing I.rs (outputsOf I.c .guess).card (guessInIndices I.c)
      hprod hJcard hAll α₀ hα₀ with hD | ⟨K, hKsub, hKcard, hF⟩
  · have huniq : ∀ j ∉ guessInIndices I.c, j = α₀ := fun j hj =>
      Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
        j (Finset.mem_compl.mpr hj) α₀ (Finset.mem_compl.mpr hα₀)
    obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
      gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
    have hval : ∀ w : u64, w.getLsbD b.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
      (I.tr_gate_of_output hob w).symm.trans (htr (I.env w))
    cases hshape with
    | gateGate =>
      exact highBit_ne_boolBin_bits hab hab isXor fun w => by
        rw [hval w, I.tr_gate_of_output hoa]
    | gateObs i =>
      exact I.hobs.obs_bin_seedBit_impossible hb ha isXor fun w => by
        rw [hval w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]
    | gateGuess j =>
      have hv : ∀ w, w.getLsbD b.val = boolBin isXor (w.getLsbD a.val) (I.digit w j) :=
        fun w => by rw [hval w, I.tr_gate_of_output hoa, I.tr_guess]
      by_cases hj : j ∈ guessInIndices I.c
      · obtain ⟨m, _, hmb, hmw⟩ := hJw j hj
        exact highBit_ne_boolBin_bits hab hmb isXor fun w => by rw [hv w, hmw]
      obtain rfl : j = α₀ := huniq j hj
      cases isXor
      · exact highBit_ne_bit_and hab (fun w => I.digit w j) hv
      · obtain ⟨w, hlow, hi'⟩ := I.hobs.highBit_zero_obs_true hb i₀
        have hw := hv w
        rw [boolBin_true, h0, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hi', hlow] at hw
        simp at hw
    | obsGuess i j =>
      cases isXor
      · exact I.hobs.obs_and_ne_highBit i b hb (fun w => I.digit w j) fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hval w).symm
      · obtain ⟨hj, h1⟩ := hObsXorGuess hb fun w => by
          simpa [boolBin_true, I.tr_obs, I.tr_guess] using hval w
        obtain rfl : j = α₀ := huniq j hj
        have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
        exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha hb hab fun w =>
          hxor _ _ _ _ ((h0 w).symm.trans (h1 w))
  · let S_K : Finset (Fin 64) :=
      (outputsOf I.c .guess).filter (fun m => ∃ j ∈ K, I.c.outputs m = .input (Fin.natAdd 64 j))
    have hS_K_card : S_K.card ≤ 28 := by
      let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
        fun j => .input (Fin.natAdd 64 j)
      have hφ : Function.Injective φ := fun _ _ h =>
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
      have himg : S_K.image I.c.outputs ⊆ K.image φ := by
        intro u hu
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨_, j, hjK, hmj⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_image.mpr ⟨j, hjK, hmj.symm⟩
      have hle := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hφ] at hle
      omega
    obtain ⟨w, hhigh, hi₀⟩ := I.hobs.highBits_one_obs_false (insert a S_K) i₀
      ((Finset.card_insert_le a S_K).trans (by omega))
      (fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ha
        · exact hge4 p (by rw [mem_outputsOf.mp (Finset.mem_filter.mp hp).1]))
    have hKtrue : ∀ j ∈ K, I.digit w j = true := fun j hj => by
      obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp (hKsub hj)).2
      rw [I.digit_of_output hmo w]
      exact hhigh m (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmS, j, hj, hmo⟩))
    have hU0 : I.digit w α₀ = false := hF (I.guess w) hKtrue
    rw [h0 w, hhigh a (Finset.mem_insert_self a S_K), hi₀] at hU0
    simp at hU0

lemma xorXorAny_impossible (I : OddParityInv) (h : XorXorAny I.toInvCircuit) : False := by
  obtain ⟨k, l, i, j, hk, hval⟩ := h.obs_triple_xor
  obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_highBit k l i j hk
  exact hw (hval w)

theorem oddParity_3_2pow58_impossible
    (obs : u64 → u64) (hobs : OddParityObsProps obs) :
    ¬ DecorationSeedTheoremFor obs 3 (2 ^ 58) := by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  let I : OddParityInv := {
    obs := obs
    rs := rs
    c := c
    guess := fun w => (R.witness w).cast hrs.symm
    eval_eq := fun w => by
      rw [heval]
      have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [hcast]
      exact R.complete w
    hobs := hobs
    hsize := hsize
    hle := hrs ▸ hNle
  }
  rcases classify_circuit I with h | h | h
  · exact covered_impossible I h
  · exact oneSlack_impossible I h
  · exact xorXorAny_impossible I h

public theorem example_1_0 :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  oddParity_3_2pow58_impossible (decorationObs 1 0) decorationSeed_empirical_props
