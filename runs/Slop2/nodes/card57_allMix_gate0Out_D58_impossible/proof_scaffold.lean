-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
set_option maxHeartbeats 4000000
-- import Batteries.Data.BitVec.Lemmas
-- import Init.Data.Vector.Lemmas

/-!
# Proof Plan: `decoration_seed_1_1_3_2pow58_impossible` (`(1, 1)`, `G = 3`)

Two-layer kernel-checked strategy: coordinate-independent discharging (Layer 1)
+ reflected `Bool` witness certification (Layer 2).
Hard constraints: NO unverified scripts, NO `native_decide`, NO extra axioms,
NO brute-force 3-gate circuit enumeration in `decide`, and NO unfolding `mix64`
/ `xoroshiro128++` into `bv_decide`. Confirm axiom-free with `#print axioms`.

Reuse `(1, 0)` infrastructure: `ConcreteUFast → Gf2Circuit` (size `≤ 3`),
`Program.wireSupport`, mixed-radix `digitBits` bijectivity (`rs.prod = 2 ^ M`),
and all-ones capacity forcing (`rs.prod ≤ 2 ^ (M + 1)`).
Key difference from `(1, 0)`: `(1, 0)` spent 2 gates on `o_4 = !w_4`, whereas
`(1, 1)` gives `o_0..o_4 = w_0..w_4` for free (0 gates), leaving all 3 gates
available for general 3-gate obs-only/mixed formulas and opening `|S_guess| = 56`.

## Layer 1: Symbolic Discharging & Minimal `DecObsProps` (Coordinate-Independent)
Parameterize by abstract `obs : u64 → u64` satisfying minimal `DecObsProps obs`
(zero mention of `decorationSeed`, `1`, or concrete seeds):

1. **Exploit wire/gate symmetry:** Use `xor`/`and` commutativity and dead or
   constant-gate elimination (via `wlog` / small helpers, not heavy quotients)
   to avoid redundant case splits.
2. **Discharge via cardinality & fiber bounds:** Use wire-support partitions
   (`G_const`, `G_obs`, `G_guess`, `G_mix`; `S_obs`, `S_guess`, `S_mix`) and
   mixed-radix `rs.prod = 2 ^ M` / `rs.prod ≤ 2 ^ (M + 1)` bounds across
   `|S_guess| ∈ {56, 57, 58}` without per-topology enumeration.
3. **Freeze guess wires:** When a surviving allocation forces a guess bijection
   or freezes mixed gates, collapse onto a pure `obs`-only target bit `k ≥ 5`
   (handling general 3-gate obs-only formulas or a single `AND`/`XOR`
   implication invariant).
4. **Minimize `DecObsProps`:** Keep only strictly necessary, primitive
   non-degeneracy properties of `obs` (for future uniform reuse over
   `WorldBorder`). Prefer stronger Layer 1 lemmas over extra predicates, and
   factor shared helpers (gate ordering, GF(2) inner-product linearity).

## Layer 2: Reflected Reducibility (`decorationSeed · 1 1` Only)
Isolate all `decorationSeed · 1 1` reasoning at the end of the file to discharge
`DecObsProps (decorationSeed · 1 1)`:
- **Proof by reflection:** Small concrete `u64` witness tables + computable
  `Bool` checkers + soundness lemmas (`check = true → Prop`), verified in-kernel
  via `rfl` / `decide` / `decide +kernel`.
- **Algebraic `lin_indep` certificate:** Certify GF(2) linear independence via
  an explicit dual/inverse matrix (`V_inv` on concrete seeds), not low-weight
  mask enumeration.

hint: Minecraft/Decoration/Example_1_0.lean
-/

/-- Both-odd `G = 3` lower bound: Layer 1 discharges 3-gate circuits
(`o_0..o_4 = w_0..w_4` free, `|S_guess| ≥ 56`) to a minimal `DecObsProps obs`;
Layer 2 verifies `DecObsProps (decorationSeed · 1 1)` in-kernel by reflection. -/
def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)


def obsMask (L : List (Fin 64)) : u64 :=
  L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64


def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)


structure DecObsProps11 (obs : u64 → u64) : Prop where
  low_lt5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j
  lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
      c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64,
      (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false
  pair_11_B0 : ∀ i j : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
    (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = true
  pair_00_B0 : ∀ i j : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = false ∧
    (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = false
  pair_01_B0 : ∀ i j : Fin 64, i ≠ j → ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = false ∧
    (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = true
  pair_11_B1 : ∀ i j : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = true
  pair_00_B1 : ∀ i j : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false ∧
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = false
  pair_01_B1 : ∀ i j : Fin 64, i ≠ j → ∃ r : Fin 32,
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false ∧
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = true
  half0_xor2_ne_vhi : ∀ i l m : Fin 64, ∃ r : Fin 64,
    (obs (seed64 r)).getLsbD i.val = false ∧
    ((obs (seed64 r)).getLsbD l.val ^^ (obs (seed64 r)).getLsbD m.val) ≠ decide (32 ≤ r.val)
  seed64_and_xor_pair : ∀ l i j : Fin 64, i ≠ j → ∃ r : Fin 64,
    (obs (seed64 r)).getLsbD l.val = true ∧
    (obs (seed64 r)).getLsbD i.val ≠ (obs (seed64 r)).getLsbD j.val

abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

def G_const {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧ ¬wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧ ¬wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def S_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k))

def S_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    ¬wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def S_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k : Fin 64, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))

def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop :=
  ∀ w : u64, ∃ g : Fin rs.prod,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w


structure InvWitness (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) where
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

abbrev InvWitness.env {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (w : u64) :
    Fin (64 + digitWidth rs) → Bool :=
  inputWires rs (obs w) (W.guess w)

abbrev InvWitness.tr {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size) : Bool :=
  c.program.trace gf2Interp (W.env w) v

abbrev InvWitness.digit {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (j : Fin (digitWidth rs)) : Bool :=
  digitBits rs (W.guess w) j
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
/-- The three value shapes available before gate 1 when gate 0 outputs `w_a`: an observation bit,
a high seed bit `w_m` (`5 ≤ m`, `m ≠ b`), or the extra digit `w_a ⊕ o_{i₀}`. -/
def g0D58_IsC0 (obs : u64 → u64) (a b i₀ : Fin 64) (f : u64 → Bool) : Prop :=
  (∃ i : Fin 64, ∀ w, f w = (obs w).getLsbD i.val) ∨
  (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w, f w = w.getLsbD m.val) ∨
  (∀ w, f w = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))

/-- `f` is a GF(2)-linear form of weight `≤ n` in the observation bits plus a "high part" `h`
that equals `p ∧ [32 ≤ r]` on every `seed64 r` and vanishes at `2^b`. XORs of such functions stay
in this class, and `lin_indep` shows none of weight `≤ 5` equals the seed bit `w_b`. -/
def g0D58_GoodLin (obs : u64 → u64) (b : Fin 64) (n : ℕ) (f : u64 → Bool) : Prop :=
  ∃ (M : u64) (h : u64 → Bool) (p : Bool),
    (Finset.univ.filter (fun i : Fin 64 => M.getLsbD i.val = true)).card ≤ n ∧
    (∀ w, f w = (gf2InnerProduct M (obs w) ^^ h w)) ∧
    (∀ r : Fin 64, h (seed64 r) = (p && decide (32 ≤ r.val))) ∧
    h (BitVec.twoPow 64 b.val) = false

/-- On the test words `B0 r = ofNat r` (`r < 32`) and `2^b`, `f` is either identically `0` or
agrees with a single observation bit `o_p`. -/
def g0D58_SbVal (obs : u64 → u64) (b : Fin 64) (f : u64 → Bool) : Prop :=
  ((∀ r : Fin 32, f (BitVec.ofNat 64 r.val) = false) ∧ f (BitVec.twoPow 64 b.val) = false) ∨
  ∃ p : Fin 64,
    (∀ r : Fin 32, f (BitVec.ofNat 64 r.val) = (obs (BitVec.ofNat 64 r.val)).getLsbD p.val) ∧
    f (BitVec.twoPow 64 b.val) = (obs (BitVec.twoPow 64 b.val)).getLsbD p.val
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card57_allMix_gate0Out_D58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {r_b : Fin c.size} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) (hr0 : 0 < c.size)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨0, hr0⟩)
    (hrb : 1 ≤ r_b.val) (hb_out : c.outputs b = Cslib.Circuits.Wire.gate r_b)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hα₀_val : ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)) :
    False :=
by
  classical
  /- ## Part A: bit facts about the test words. -/
  have hofNat_false : ∀ (r : Fin 32) (k : Fin 64), 5 ≤ k.val →
      (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
    intro r k hk
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right Nat.zero_lt_two hk)),
      Bool.and_false]
  have hallOnes_xor_true : ∀ (r : Fin 32) (k : Fin 64), 5 ≤ k.val →
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true := by
    intro r k hk
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hofNat_false r k hk,
      decide_eq_true k.isLt, Bool.xor_false]
  have hseed : ∀ (r k : Fin 64), 5 ≤ k.val →
      (seed64 r).getLsbD k.val = decide (32 ≤ r.val) := by
    intro r k hk
    unfold seed64
    by_cases hr : r.val < 32
    · simp only [hr, ↓reduceIte]
      rw [hofNat_false ⟨r.val, hr⟩ k hk]
      exact (decide_eq_false (by omega)).symm
    · simp only [hr, ↓reduceIte]
      rw [hallOnes_xor_true ⟨r.val - 32, by omega⟩ k hk]
      exact (decide_eq_true (by omega)).symm
  have htwo : ∀ k t : Fin 64, (BitVec.twoPow 64 k.val).getLsbD t.val = decide (k = t) := by
    intro k t
    rw [BitVec.getLsbD_twoPow, decide_eq_true k.isLt, Bool.true_and]
    by_cases h : k = t
    · subst h
      simp
    · have hne : k.val ≠ t.val := fun e => h (Fin.ext e)
      simp [h, hne]
  have hbf : ∀ x y : Bool, boolBin false x y = (x && y) := fun _ _ => rfl
  have hbt : ∀ x y : Bool, boolBin true x y = (x ^^ y) := fun _ _ => rfl
  /- ## Part B1: no shape is an AND-factor of `w_b`. -/
  have hAND : ∀ f Y : u64 → Bool, g0D58_IsC0 obs a b i₀ f →
      ¬ ∀ w, w.getLsbD b.val = (f w && Y w) := by
    intro f Y hf H
    rcases hf with ⟨i, hi⟩ | ⟨m, hm5, hmb, hm⟩ | hf
    · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
      have h := H (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
      rw [hallOnes_xor_true r b hb, hi, hr, Bool.false_and] at h
      exact absurd h (by decide)
    · have h := H (BitVec.twoPow 64 b.val)
      rw [hm, htwo b b, htwo b m, decide_eq_false (show ¬ (b = m) from fun h => hmb h.symm),
        Bool.false_and, decide_eq_true rfl] at h
      exact absurd h (by decide)
    · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i₀ i₀
      have h := H (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
      rw [hallOnes_xor_true r b hb, hf, hallOnes_xor_true r a ha, hr] at h
      simp at h
  /- ## Part B2: the linear class `GoodLin` and its closure properties. -/
  have hwt_xor : ∀ M₁ M₂ : u64,
      (Finset.univ.filter (fun i : Fin 64 => (M₁ ^^^ M₂).getLsbD i.val = true)).card ≤
        (Finset.univ.filter (fun i : Fin 64 => M₁.getLsbD i.val = true)).card +
        (Finset.univ.filter (fun i : Fin 64 => M₂.getLsbD i.val = true)).card := by
    intro M₁ M₂
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      BitVec.getLsbD_xor] at hi ⊢
    revert hi
    cases M₁.getLsbD i.val <;> cases M₂.getLsbD i.val <;> simp
  have hwt_two : ∀ i : Fin 64,
      (Finset.univ.filter (fun t : Fin 64 => (BitVec.twoPow 64 i.val).getLsbD t.val = true)).card
        ≤ 1 := by
    intro i
    refine le_trans (Finset.card_le_card (t := {i}) ?_) (Finset.card_singleton i).le
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htwo] at ht
    exact Finset.mem_singleton.mpr (of_decide_eq_true ht).symm
  have hwt_zero :
      (Finset.univ.filter (fun t : Fin 64 => (0#64).getLsbD t.val = true)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    simp
  have hGL_obs : ∀ i : Fin 64, g0D58_GoodLin obs b 1 (fun w => (obs w).getLsbD i.val) := by
    intro i
    refine ⟨BitVec.twoPow 64 i.val, fun _ => false, false, hwt_two i, fun w => ?_,
      fun _ => rfl, rfl⟩
    rw [gf2Dot_unit, Bool.xor_false]
  have hGL_high : ∀ m : Fin 64, 5 ≤ m.val → m ≠ b →
      g0D58_GoodLin obs b 0 (fun w => w.getLsbD m.val) := by
    intro m hm5 hmb
    refine ⟨0#64, fun w => w.getLsbD m.val, true, le_of_eq hwt_zero, fun w => ?_,
      fun r => ?_, ?_⟩
    · rw [gf2Dot_zero, Bool.false_xor]
    · show (seed64 r).getLsbD m.val = _
      rw [hseed r m hm5, Bool.true_and]
    · show (BitVec.twoPow 64 b.val).getLsbD m.val = false
      rw [htwo b m]
      exact decide_eq_false (fun h => hmb h.symm)
  have hGL_xor : ∀ (n n' : ℕ) (f g : u64 → Bool), g0D58_GoodLin obs b n f →
      g0D58_GoodLin obs b n' g → g0D58_GoodLin obs b (n + n') (fun w => f w ^^ g w) := by
    rintro n n' f g ⟨M₁, h₁, p₁, hw₁, hv₁, hs₁, ht₁⟩ ⟨M₂, h₂, p₂, hw₂, hv₂, hs₂, ht₂⟩
    refine ⟨M₁ ^^^ M₂, fun w => h₁ w ^^ h₂ w, p₁ ^^ p₂,
      le_trans (hwt_xor M₁ M₂) (Nat.add_le_add hw₁ hw₂), fun w => ?_, fun r => ?_, ?_⟩
    · show (f w ^^ g w) = (gf2InnerProduct (M₁ ^^^ M₂) (obs w) ^^ (h₁ w ^^ h₂ w))
      rw [hv₁ w, hv₂ w, gf2Dot_xor]
      cases gf2InnerProduct M₁ (obs w) <;> cases gf2InnerProduct M₂ (obs w) <;>
        cases h₁ w <;> cases h₂ w <;> rfl
    · show (h₁ (seed64 r) ^^ h₂ (seed64 r)) = _
      rw [hs₁ r, hs₂ r]
      cases p₁ <;> cases p₂ <;> cases decide (32 ≤ r.val) <;> rfl
    · show (h₁ _ ^^ h₂ _) = false
      rw [ht₁, ht₂]
      rfl
  have hGL_mono : ∀ (n n' : ℕ) (f g : u64 → Bool), n ≤ n' → (∀ w, f w = g w) →
      g0D58_GoodLin obs b n f → g0D58_GoodLin obs b n' g := by
    rintro n n' f g hnn hfg ⟨M, h, p, hw, hv, hs, ht⟩
    exact ⟨M, h, p, le_trans hw hnn, fun w => (hfg w).symm.trans (hv w), hs, ht⟩
  have hC0_GL : ∀ f : u64 → Bool, g0D58_IsC0 obs a b i₀ f → g0D58_GoodLin obs b 1 f := by
    intro f hf
    rcases hf with ⟨i, hi⟩ | ⟨m, hm5, hmb, hm⟩ | hf
    · exact hGL_mono 1 1 (fun w => (obs w).getLsbD i.val) f le_rfl (fun w => (hi w).symm)
        (hGL_obs i)
    · exact hGL_mono 0 1 (fun w => w.getLsbD m.val) f (by omega) (fun w => (hm w).symm)
        (hGL_high m hm5 hmb)
    · exact hGL_mono (0 + 1) 1 _ f le_rfl (fun w => (hf w).symm)
        (hGL_xor 0 1 _ _ (hGL_high a ha hab) (hGL_obs i₀))
  /- ## Part B3: the linear barrier, via `lin_indep` on the 64 seeds. -/
  have hLIN : ∀ (n : ℕ) (f : u64 → Bool), n ≤ 5 → g0D58_GoodLin obs b n f →
      ¬ ∀ w, w.getLsbD b.val = f w := by
    rintro n f hn ⟨M, h, p, hw, hv, hs, ht⟩ H
    have hprem : ∀ r : Fin 64, (gf2InnerProduct M (obs (seed64 r)) ^^ false ^^
        ((!p) && decide (32 ≤ r.val))) = false := by
      intro r
      have e := H (seed64 r)
      rw [hseed r b hb, hv, hs r] at e
      revert e
      cases gf2InnerProduct M (obs (seed64 r)) <;> cases p <;> cases decide (32 ≤ r.val) <;>
        simp
    have hwt : (Finset.univ.filter (fun i : Fin 64 => M.getLsbD i.val = true)).card +
        false.toNat + (!p).toNat ≤ 6 := by
      cases p
      · show _ + 0 + 1 ≤ 6
        omega
      · show _ + 0 + 0 ≤ 6
        omega
    obtain ⟨hM, -, -⟩ := hobs.lin_indep M false (!p) hwt hprem
    have e := H (BitVec.twoPow 64 b.val)
    rw [htwo b b, hv, hM, show (0 : u64) = 0#64 from rfl, gf2Dot_zero, ht,
      decide_eq_true rfl] at e
    exact absurd e (by decide)
  /- ## Part B4: the `B0 ∪ {2^b}` barrier for `(f₁ ∧ g₁) ⊕ e`. -/
  have hC0_Sb : ∀ f : u64 → Bool, g0D58_IsC0 obs a b i₀ f → g0D58_SbVal obs b f := by
    intro f hf
    rcases hf with ⟨i, hi⟩ | ⟨m, hm5, hmb, hm⟩ | hf
    · exact Or.inr ⟨i, fun r => hi _, hi _⟩
    · refine Or.inl ⟨fun r => by rw [hm, hofNat_false r m hm5], ?_⟩
      rw [hm, htwo b m]
      exact decide_eq_false (fun h => hmb h.symm)
    · refine Or.inr ⟨i₀, fun r => by rw [hf, hofNat_false r a ha, Bool.false_xor], ?_⟩
      rw [hf, htwo b a, decide_eq_false (show ¬ (b = a) from fun h => hab h.symm), Bool.false_xor]
  have hSb : ∀ f₁ g₁ e : u64 → Bool, g0D58_SbVal obs b f₁ → g0D58_SbVal obs b g₁ →
      g0D58_SbVal obs b e → ¬ ∀ w, w.getLsbD b.val = ((f₁ w && g₁ w) ^^ e w) := by
    intro f₁ g₁ e hf hg he H
    have HB0 : ∀ r : Fin 32, false = ((f₁ (BitVec.ofNat 64 r.val) && g₁ (BitVec.ofNat 64 r.val))
        ^^ e (BitVec.ofNat 64 r.val)) :=
      fun r => (hofNat_false r b hb).symm.trans (H _)
    have HT := H (BitVec.twoPow 64 b.val)
    rw [htwo b b, decide_eq_true rfl] at HT
    have hzero : (∀ r : Fin 32,
        (f₁ (BitVec.ofNat 64 r.val) && g₁ (BitVec.ofNat 64 r.val)) = false) →
        (f₁ (BitVec.twoPow 64 b.val) && g₁ (BitVec.twoPow 64 b.val)) = false → False := by
      intro h0 hT
      rcases he with ⟨_, heT⟩ | ⟨l, he0, _⟩
      · rw [hT, heT] at HT
        exact absurd HT (by decide)
      · obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 l l
        have h := HB0 r
        rw [h0 r, he0 r, hr] at h
        exact absurd h (by decide)
    rcases hf with ⟨hf0, hfT⟩ | ⟨p, hf0, hfT⟩
    · exact hzero (fun r => by rw [hf0 r, Bool.false_and]) (by rw [hfT, Bool.false_and])
    rcases hg with ⟨hg0, hgT⟩ | ⟨q, hg0, hgT⟩
    · exact hzero (fun r => by rw [hg0 r, Bool.and_false]) (by rw [hgT, Bool.and_false])
    rcases he with ⟨he0, heT⟩ | ⟨l, he0, heT⟩
    · obtain ⟨r, hr1, hr2⟩ := hobs.pair_11_B0 p q
      -- `o_p = o_q = 1` and `e = 0` on `B0 r`: the right side is `1`.
      have h := HB0 r
      simp only [hf0 r, hg0 r, he0 r, hr1, hr2] at h
      simp at h
    · by_cases hpl : p = l
      · subst hpl
        by_cases hqp : q = p
        · -- `(o_p ∧ o_p) ⊕ o_p = 0`, but `w_b = 1` at `2^b`.
          subst hqp
          simp only [hfT, hgT, heT, Bool.and_self, Bool.xor_self] at HT
          simp at HT
        · -- `o_q = 0`, `o_p = 1` on `B0 r`: the right side is `1`.
          obtain ⟨r, hr1, hr2⟩ := hobs.pair_01_B0 q p hqp
          have h := HB0 r
          simp only [hf0 r, hg0 r, he0 r, hr1, hr2] at h
          simp at h
      · -- `o_p = 0`, `o_l = 1` on `B0 r`: the right side is `1`.
        obtain ⟨r, hr1, hr2⟩ := hobs.pair_01_B0 p l hpl
        have h := HB0 r
        simp only [hf0 r, hg0 r, he0 r, hr1, hr2] at h
        simp at h
  /- ## Key lemma K: one gate over two shapes never computes `w_b`. -/
  have hK : ∀ (X : Bool) (f g : u64 → Bool), g0D58_IsC0 obs a b i₀ f → g0D58_IsC0 obs a b i₀ g →
      ¬ ∀ w, w.getLsbD b.val = boolBin X (f w) (g w) := by
    intro X f g hf hg H
    cases X
    · exact hAND f g hf (fun w => (H w).trans (hbf _ _))
    · exact hLIN 2 _ (by omega) (hGL_xor 1 1 f g (hC0_GL f hf) (hC0_GL g hg))
        (fun w => (H w).trans (hbt _ _))
  /- ## Part C: circuit infrastructure. -/
  have htr_out : ∀ (w : u64) (k : Fin 64), W.tr w (c.outputs k) = w.getLsbD k.val := by
    intro w k
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (W.eval_eq w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  have htr_obs : ∀ (w : u64) (i : Fin 64),
      W.tr w (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) =
        (obs w).getLsbD i.val := by
    intro w i
    rw [InvWitness.tr, Cslib.Circuits.Program.trace_input, InvWitness.env, inputWires_castAdd]
    rfl
  have htr_guess : ∀ (w : u64) (j : Fin (digitWidth rs)),
      W.tr w (Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) = W.digit w j := by
    intro w j
    rw [InvWitness.tr, Cslib.Circuits.Program.trace_input, InvWitness.env, inputWires_natAdd]
  have hinput_class : ∀ idx : Fin (64 + digitWidth rs),
      (∃ i : Fin 64, idx = Fin.castAdd (digitWidth rs) i) ∨
        (∃ j : Fin (digitWidth rs), idx = Fin.natAdd 64 j) := by
    intro idx
    by_cases hlt : idx.val < 64
    · exact Or.inl ⟨⟨idx.val, hlt⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨idx.val - 64, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
  have hwire_gate_lt : ∀ {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g)
      (r : Fin g) a (j : Fin g),
      (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r := by
    intro n g p
    induction p with
    | empty => intro r; exact r.elim0
    | @gate g q line ih =>
      intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (g + 1),
            l = line.mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < Fin.last g := by
          rintro _ rfl a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply (line.wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : line.wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_last j'
        exact key _ (Cslib.Circuits.Program.lines_gate_last q line)
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (g + 1),
            l = (q.lines r').mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < r'.castSucc := by
          rintro _ rfl a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : (q.lines r').wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
        exact key _ (Cslib.Circuits.Program.lines_gate_castSucc q line r')
  have hgf2_nonempty : ∀ (r : Fin c.size),
      (wireUsesObs c (Cslib.Circuits.Wire.gate r) ∨
        wireUsesGuess c (Cslib.Circuits.Wire.gate r)) →
      ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
        (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
        (∀ k : Fin c.size, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
        c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
          c.program.wireSupport v ∪ c.program.wireSupport v' ∧
        ∀ x : Fin (64 + digitWidth rs) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v') := by
    intro r hne
    have hs : c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
        Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
      show c.program.eval _ _ r = _; rw [← Cslib.Circuits.Program.lines_eval]; rfl
    have hv : ∀ x, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        gf2Interp (c.program.lines r).op
          (fun a => c.program.trace gf2Interp x ((c.program.lines r).wires a)) := by
      intro x; show c.program.eval gf2Interp x r = _; rw [← Cslib.Circuits.Program.lines_eval]; rfl
    have ho : ∀ a (k : Fin c.size),
        (c.program.lines r).wires a = Cslib.Circuits.Wire.gate k → k.val < r.val :=
      fun a k h => hwire_gate_lt c.program r a k h
    have hbi2 : ∀ (ws : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size)
        (t : Fin (64 + digitWidth rs)),
        t ∈ Finset.univ.biUnion (fun a : Fin 2 => c.program.wireSupport (ws a)) ↔
          t ∈ c.program.wireSupport (ws 0) ∪ c.program.wireSupport (ws 1) := by
      intro ws t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun ⟨a, ha⟩ => match a, ha with | ⟨0, _⟩, ha => Or.inl ha | ⟨1, _⟩, ha => Or.inr ha,
        fun h => h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)⟩
    generalize c.program.lines r = L at hs hv ho
    obtain ⟨op, ws⟩ := L
    cases op with
    | const b =>
      exfalso
      have hemp : c.program.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ := by
        rw [hs]; ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨a, _⟩; exact Fin.elim0 a
      rcases hne with ⟨t, ht, _⟩ | ⟨t, ht, _⟩ <;> (rw [hemp] at ht; exact Finset.notMem_empty t ht)
    | xor =>
      exact ⟨true, ws 0, ws 1, ho 0, ho 1, by rw [hs]; ext t; exact hbi2 ws t,
        fun x => (hv x).trans rfl⟩
    | and =>
      exact ⟨false, ws 0, ws 1, ho 0, ho 1, by rw [hs]; ext t; exact hbi2 ws t,
        fun x => (hv x).trans rfl⟩
  /- ## Classification of the wires before gate 1 (and before gate 2). -/
  -- `α₀` is the only digit index outside `J`, because `|J| = 57` and `D ≤ 58`.
  have huniq : ∀ j : Fin (digitWidth rs), j ∉ guessInIndices c → j = α₀ := by
    intro j hj
    by_contra hne
    have h1 : j ∉ insert α₀ (guessInIndices c) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hne h
      · exact hj h
    have hc := Finset.card_le_univ (insert j (insert α₀ (guessInIndices c)))
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hα₀, hJcard,
      Fintype.card_fin] at hc
    omega
  have hcls0 : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 1) →
      g0D58_IsC0 obs a b i₀ (fun w => W.tr w v) := by
    intro v hv
    cases v with
    | input idx =>
      rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, fun w => htr_obs w i⟩
      · by_cases hj : j ∈ guessInIndices c
        · obtain ⟨m, hm5, hmb, hmd⟩ := hJ j hj
          exact Or.inr (Or.inl ⟨m, hm5, hmb, fun w => (htr_guess w j).trans (hmd w)⟩)
        · have hjα := huniq j hj
          exact Or.inr (Or.inr fun w => by
            show W.tr w _ = _
            rw [htr_guess w j, hjα]
            exact hα₀_val w)
    | gate k =>
      have hk : k = ⟨0, hr0⟩ := Fin.ext (by show k.val = 0; have := hv k rfl; omega)
      subst hk
      refine Or.inr (Or.inl ⟨a, ha, hab, fun w => ?_⟩)
      show W.tr w _ = _
      rw [← ha_out]
      exact htr_out w a
  have hcls1 : ∀ (h1 : 1 < c.size) (v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 2) →
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 1) ∨
        v = Cslib.Circuits.Wire.gate ⟨1, h1⟩ := by
    intro h1 v hv
    cases v with
    | input idx => exact Or.inl (fun k h => by cases h)
    | gate k =>
      by_cases hk : k.val = 0
      · left
        intro k' h
        have := Cslib.Circuits.Wire.gate.inj h
        subst this
        omega
      · right
        have := hv k rfl
        congr 1
        exact Fin.ext (by show k.val = 1; omega)
  /- ## Part D: the gate computing `w_b`. -/
  have hb_tr : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate r_b) = w.getLsbD b.val := by
    intro w
    rw [← hb_out]
    exact htr_out w b
  obtain ⟨X, u, v, hu_lt, hv_lt, -, hev⟩ :=
    hgf2_nonempty r_b (Or.inl (Finset.mem_filter.mp (hGmix r_b)).2.1)
  have HB : ∀ w : u64, w.getLsbD b.val = boolBin X (W.tr w u) (W.tr w v) :=
    fun w => (hb_tr w).symm.trans (hev (W.env w))
  have hrb_lt := r_b.isLt
  rcases (show r_b.val = 1 ∨ r_b.val = 2 by omega) with hrb1 | hrb2
  · -- Gate `r_b = 1`: both arguments are shapes, so lemma K applies.
    exact hK X _ _ (hcls0 u (fun k hk => by have := hu_lt k hk; omega))
      (hcls0 v (fun k hk => by have := hv_lt k hk; omega)) HB
  · -- Gate `r_b = 2`: arguments are shapes or gate 1.
    have h1 : 1 < c.size := by omega
    obtain ⟨X₁, u₁, v₁, hu₁_lt, hv₁_lt, -, hev₁⟩ :=
      hgf2_nonempty ⟨1, h1⟩ (Or.inl (Finset.mem_filter.mp (hGmix ⟨1, h1⟩)).2.1)
    have hf₁ := hcls0 u₁ hu₁_lt
    have hg₁ := hcls0 v₁ hv₁_lt
    have HG1 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨1, h1⟩) =
        boolBin X₁ (W.tr w u₁) (W.tr w v₁) := fun w => hev₁ (W.env w)
    have hu2 : ∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k.val < 2 :=
      fun k hk => by have := hu_lt k hk; omega
    have hv2 : ∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 2 :=
      fun k hk => by have := hv_lt k hk; omega
    -- gate 1 XORed with a shape never gives `w_b`
    have hXorG1 : ∀ e : u64 → Bool, g0D58_IsC0 obs a b i₀ e →
        ¬ ∀ w, w.getLsbD b.val = (W.tr w (Cslib.Circuits.Wire.gate ⟨1, h1⟩) ^^ e w) := by
      intro e he H
      cases X₁
      · exact hSb _ _ e (hC0_Sb _ hf₁) (hC0_Sb _ hg₁) (hC0_Sb e he)
          (fun w => (H w).trans (by rw [HG1 w, hbf]))
      · exact hLIN 3 _ (by omega)
          (hGL_xor 2 1 _ e (hGL_xor 1 1 _ _ (hC0_GL _ hf₁) (hC0_GL _ hg₁)) (hC0_GL e he))
          (fun w => (H w).trans (by rw [HG1 w, hbt]))
    cases X
    · -- AND at gate 2
      rcases hcls1 h1 u hu2 with hu0 | rfl
      · exact hAND _ (fun w => W.tr w v) (hcls0 u hu0) (fun w => (HB w).trans (hbf _ _))
      rcases hcls1 h1 v hv2 with hv0 | rfl
      · exact hAND _ (fun w => W.tr w (Cslib.Circuits.Wire.gate ⟨1, h1⟩)) (hcls0 v hv0)
          (fun w => (HB w).trans (by rw [hbf, Bool.and_comm]))
      · exact hK X₁ _ _ hf₁ hg₁
          (fun w => (HB w).trans (by rw [hbf, Bool.and_self, HG1 w]))
    · -- XOR at gate 2
      rcases hcls1 h1 u hu2 with hu0 | rfl <;> rcases hcls1 h1 v hv2 with hv0 | rfl
      · exact hK true _ _ (hcls0 u hu0) (hcls0 v hv0) HB
      · exact hXorG1 (fun w => W.tr w u) (hcls0 u hu0)
          (fun w => (HB w).trans (by rw [hbt, Bool.xor_comm]))
      · exact hXorG1 (fun w => W.tr w v) (hcls0 v hv0) (fun w => (HB w).trans (hbt _ _))
      · have e := HB (BitVec.twoPow 64 b.val)
        rw [hbt, Bool.xor_self, htwo b b, decide_eq_true rfl] at e
        exact absurd e (by decide)
-- [END_PROOF]