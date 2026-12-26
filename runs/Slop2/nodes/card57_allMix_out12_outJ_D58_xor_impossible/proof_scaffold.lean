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
def g0D58_IsC0 (obs : u64 → u64) (a b i₀ : Fin 64) (f : u64 → Bool) : Prop :=
  (∃ i : Fin 64, ∀ w, f w = (obs w).getLsbD i.val) ∨
  (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w, f w = w.getLsbD m.val) ∨
  (∀ w, f w = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))


def g0D58_GoodLin (obs : u64 → u64) (b : Fin 64) (n : ℕ) (f : u64 → Bool) : Prop :=
  ∃ (M : u64) (h : u64 → Bool) (p : Bool),
    (Finset.univ.filter (fun i : Fin 64 => M.getLsbD i.val = true)).card ≤ n ∧
    (∀ w, f w = (gf2InnerProduct M (obs w) ^^ h w)) ∧
    (∀ r : Fin 64, h (seed64 r) = (p && decide (32 ≤ r.val))) ∧
    h (BitVec.twoPow 64 b.val) = false


def g0D58_SbVal (obs : u64 → u64) (b : Fin 64) (f : u64 → Bool) : Prop :=
  ((∀ r : Fin 32, f (BitVec.ofNat 64 r.val) = false) ∧ f (BitVec.twoPow 64 b.val) = false) ∨
  ∃ p : Fin 64,
    (∀ r : Fin 32, f (BitVec.ofNat 64 r.val) = (obs (BitVec.ofNat 64 r.val)).getLsbD p.val) ∧
    f (BitVec.twoPow 64 b.val) = (obs (BitVec.twoPow 64 b.val)).getLsbD p.val
def trueBits (rs : List ℕ) (g : Fin rs.prod) : Finset (Fin (digitWidth rs)) :=
  Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card57_allMix_out12_outJ_D58_xor_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) :
    False :=
by
  classical
  have hc0 : 0 < c.size := by omega
  /- ## Bit facts about the test words `B0 r = ofNat r`, `B1 r = allOnes ^^^ ofNat r`, `2^t`,
  and the seeds `seed64 r`. -/
  have hboolBin_comm : ∀ (isXor x y : Bool), boolBin isXor x y = boolBin isXor y x := by
    intro isXor x y; cases isXor <;> cases x <;> cases y <;> rfl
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
  have htwoPow_self : ∀ t : Fin 64, (BitVec.twoPow 64 t.val).getLsbD t.val = true := by
    intro t; simp [t.isLt]
  have htwoPow_ne : ∀ t s : Fin 64, s ≠ t → (BitVec.twoPow 64 t.val).getLsbD s.val = false := by
    intro t s hst
    have h1 : s.val ≠ t.val := fun h => hst (Fin.ext h)
    simp [h1]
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
  have hbt : ∀ x y : Bool, boolBin true x y = (x ^^ y) := fun _ _ => rfl
  /- ## The linear class `GoodLin`: `f = ⟨M, obs w⟩ ⊕ τ w` with few mask bits and `τ` a parity
  of high seed bits other than `b`. It is closed under `⊕`, and `w_b` is never in it. -/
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
  /- The linear barrier, via `lin_indep` on the 64 seeds: on `seed64 r` every high bit equals
  `[32 ≤ r]`, so `w_b = ⟨M, obs⟩ ⊕ τ` forces `M = 0`, and then `2^b` gives `1 = 0`. -/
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
  /- ## Circuit facts: traces of outputs, inputs, and the shape of a gate. -/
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
  have hwa : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨1, by omega⟩) = w.getLsbD a.val := by
    intro w; rw [← htr_out w a, ha_out]
  have hwb : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨2, by omega⟩) = w.getLsbD b.val := by
    intro w; rw [← htr_out w b, hb_out]
  /- Pigeonhole: `J` has 57 of the at most 58 digits and misses `α₀`, so `α₀` is the only
  digit outside `J`. -/
  have huniq : ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → e = α₀ := by
    intro e he
    by_contra hne
    have he' : e ∉ insert α₀ (guessInIndices c) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hne h
      · exact he h
    have hc1 := Finset.card_insert_of_notMem hα₀
    have hc2 := Finset.card_insert_of_notMem he'
    have hle := Finset.card_le_univ (insert e (insert α₀ (guessInIndices c)))
    rw [Fintype.card_fin] at hle
    omega
  /- ## Function classes of wires. Write `U w = W.digit w α₀` for the free digit. An input wire
  is an obs bit `o_i`, a `J` digit (a seed bit `w_m`, `m ≥ 5`, `m ≠ a, b`), or `U`. -/
  have hinp : ∀ idx : Fin (64 + digitWidth rs),
      (∃ i : Fin 64, ∀ w : u64,
        W.tr w (Cslib.Circuits.Wire.input idx) = (obs w).getLsbD i.val) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.tr w (Cslib.Circuits.Wire.input idx) = w.getLsbD m.val) ∨
      (∀ w : u64, W.tr w (Cslib.Circuits.Wire.input idx) = W.digit w α₀) := by
    intro idx
    rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨i, fun w => htr_obs w i⟩
    · by_cases hj : j ∈ guessInIndices c
      · obtain ⟨m, hm5, hma, hmb, hmd⟩ := hJ j hj
        exact Or.inr (Or.inl ⟨m, hm5, hma, hmb, fun w => (htr_guess w j).trans (hmd w)⟩)
      · have hjα : j = α₀ := huniq j hj
        subst hjα
        exact Or.inr (Or.inr (fun w => htr_guess w j))
  /- A wire before gate 1 is an input or gate 0 (`o_{i₀} ^^ U`). -/
  have hcls1 : ∀ V : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, V = Cslib.Circuits.Wire.gate k → k.val < 1) →
      (∃ i : Fin 64, ∀ w : u64, W.tr w V = (obs w).getLsbD i.val) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, W.tr w V = w.getLsbD m.val) ∨
      (∀ w : u64, W.tr w V = W.digit w α₀) ∨
      (∀ w : u64, W.tr w V = ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) := by
    intro V hV
    cases V with
    | input idx =>
      rcases hinp idx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    | gate k =>
      have hk : k = ⟨0, hc0⟩ := Fin.ext (by show k.val = 0; have := hV k rfl; omega)
      subst hk
      exact Or.inr (Or.inr (Or.inr hg0))
  /- An obs-using wire before gate 1 is `o_i` or gate 0. -/
  have hclsP : ∀ P : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, P = Cslib.Circuits.Wire.gate k → k.val < 1) →
      (∃ t ∈ c.program.wireSupport P, t.val < 64) →
      (∃ i : Fin 64, ∀ w : u64, W.tr w P = (obs w).getLsbD i.val) ∨
      (∀ w : u64, W.tr w P = ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) := by
    intro P hP hobsP
    cases P with
    | input idx =>
      rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, fun w => htr_obs w i⟩
      · exfalso
        obtain ⟨t, ht, htlt⟩ := hobsP
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
        subst ht; simp only [Fin.val_natAdd] at htlt; omega
    | gate k =>
      have hk : k = ⟨0, hc0⟩ := Fin.ext (by show k.val = 0; have := hP k rfl; omega)
      subst hk
      exact Or.inr hg0
  /- A wire before gate 2 is a gate-1 input class or gate 1 itself (`w_a`). -/
  have hcls2 : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 2) →
      (∃ i : Fin 64, ∀ w : u64, W.tr w v = (obs w).getLsbD i.val) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, W.tr w v = w.getLsbD m.val) ∨
      (∀ w : u64, W.tr w v = W.digit w α₀) ∨
      (∀ w : u64, W.tr w v = ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) ∨
      (∀ w : u64, W.tr w v = w.getLsbD a.val) := by
    intro v hv
    cases v with
    | input idx =>
      rcases hinp idx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    | gate k =>
      obtain ⟨kv, hkv⟩ := k
      have hk2 : kv = 0 ∨ kv = 1 := by
        have hlt : kv < 2 := hv ⟨kv, hkv⟩ rfl
        omega
      rcases hk2 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl hg0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hwa)))
  /- ## Gate 1 (= `w_a`) solved for the free digit. One of `U`, `G = o_{i₀} ^^ U` is
  `w_a`, `w_a ^^ o_i`, or `w_a ^^ w_m` (`m ≥ 5`, `m ≠ b`); every other configuration fails on
  one test word. -/
  have hsolve : ∃ H : u64 → Bool,
      ((∀ w : u64, W.digit w α₀ = H w) ∨
        (∀ w : u64, ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = H w)) ∧
      ((∀ w : u64, H w = w.getLsbD a.val) ∨
        (∃ i : Fin 64, ∀ w : u64, H w = (w.getLsbD a.val ^^ (obs w).getLsbD i.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64,
          H w = (w.getLsbD a.val ^^ w.getLsbD m.val))) := by
    obtain ⟨P, V, X, hPb, hVb, hobsP, hgate⟩ :
        ∃ (P V : Cslib.Circuits.Wire (64 + digitWidth rs) c.size) (X : Bool),
          (∀ k : Fin c.size, P = Cslib.Circuits.Wire.gate k → k.val < 1) ∧
          (∀ k : Fin c.size, V = Cslib.Circuits.Wire.gate k → k.val < 1) ∧
          (∃ t ∈ c.program.wireSupport P, t.val < 64) ∧
          ∀ w : u64, w.getLsbD a.val = boolBin X (W.tr w P) (W.tr w V) := by
      have hg1 := (Finset.mem_filter.mp (hGmix ⟨1, by omega⟩)).2
      obtain ⟨X₁, u, v, hu, hv, hsupp, heval⟩ := hgf2_nonempty ⟨1, by omega⟩ (Or.inl hg1.1)
      have hgate : ∀ w : u64, w.getLsbD a.val = boolBin X₁ (W.tr w u) (W.tr w v) := by
        intro w; rw [← hwa w]; exact heval (W.env w)
      obtain ⟨t, ht, htlt⟩ := hg1.1
      rw [hsupp, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exact ⟨u, v, X₁, hu, hv, ⟨t, ht, htlt⟩, hgate⟩
      · exact ⟨v, u, X₁, hv, hu, ⟨t, ht, htlt⟩, fun w => by rw [hgate w, hboolBin_comm]⟩
    rcases hclsP P hPb hobsP with ⟨i, hP⟩ | hP
    · cases X
      · -- AND with `o_i`: `o_i` vanishes on some `B1 r`, where `w_a = 1`.
        exfalso
        obtain ⟨r, h1, -⟩ := hobs.pair_00_B1 i i
        have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [hP, hallOnes_xor_true r a ha, h1] at h
        simp [boolBin] at h
      · rcases hcls1 V hVb with ⟨j, hV⟩ | ⟨m, hm5, -, -, hV⟩ | hV | hV
        · exfalso
          by_cases hij : i = j
          · -- `o_i ^^ o_i = 0`, but `w_a = 1` at `2^a`.
            subst hij
            have h := hgate (BitVec.twoPow 64 a.val)
            rw [hP, hV, htwoPow_self a] at h
            simp [boolBin] at h
          · -- `w_a = 0` but `o_i ^^ o_j = 1` on some `B0 r`.
            obtain ⟨r, h1, h2⟩ := hobs.pair_01_B0 i j hij
            have h := hgate (BitVec.ofNat 64 r.val)
            rw [hP, hV, hofNat_false r a ha, h1, h2] at h
            simp [boolBin] at h
        · -- `w_a = w_m = 0` but `o_i = 1` on some `B0 r`.
          exfalso
          obtain ⟨r, h1, -⟩ := hobs.pair_11_B0 i i
          have h := hgate (BitVec.ofNat 64 r.val)
          rw [hP, hV, hofNat_false r a ha, hofNat_false r m hm5, h1] at h
          simp [boolBin] at h
        · -- `w_a = o_i ^^ U`, so `U = w_a ^^ o_i`.
          refine ⟨fun w => W.digit w α₀, Or.inl (fun w => rfl), Or.inr (Or.inl ⟨i, fun w => ?_⟩)⟩
          have h := hgate w
          rw [hP, hV] at h
          show W.digit w α₀ = _
          rw [h]
          generalize (obs w).getLsbD i.val = x
          generalize W.digit w α₀ = y
          cases x <;> cases y <;> rfl
        · -- `w_a = o_i ^^ G`, so `G = w_a ^^ o_i`.
          refine ⟨fun w => ((obs w).getLsbD i₀.val ^^ W.digit w α₀), Or.inr (fun w => rfl),
            Or.inr (Or.inl ⟨i, fun w => ?_⟩)⟩
          have h := hgate w
          rw [hP, hV] at h
          show ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = _
          rw [h]
          generalize (obs w).getLsbD i.val = x
          generalize ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = y
          cases x <;> cases y <;> rfl
    · cases X
      · rcases hcls1 V hVb with ⟨j, hV⟩ | ⟨m, hm5, hma, -, hV⟩ | hV | hV
        · -- `o_j` vanishes on some `B1 r`, where `w_a = 1`.
          exfalso
          obtain ⟨r, h1, -⟩ := hobs.pair_00_B1 j j
          have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [hP, hV, hallOnes_xor_true r a ha, h1] at h
          simp [boolBin] at h
        · -- `w_m = 0`, `w_a = 1` at `2^a`.
          exfalso
          have h := hgate (BitVec.twoPow 64 a.val)
          rw [hP, hV, htwoPow_self a, htwoPow_ne a m hma] at h
          simp [boolBin] at h
        · -- `(o_{i₀} ^^ U) && U = 0` where `o_{i₀} = 1`, on some `B1 r` where `w_a = 1`.
          exfalso
          obtain ⟨r, h1, -⟩ := hobs.pair_11_B1 i₀ i₀
          have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [hP, hV, hallOnes_xor_true r a ha, h1] at h
          revert h
          cases W.digit (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) α₀ <;> simp [boolBin]
        · -- `G && G = G`, so `G = w_a`.
          refine ⟨fun w => ((obs w).getLsbD i₀.val ^^ W.digit w α₀), Or.inr (fun w => rfl),
            Or.inl (fun w => ?_)⟩
          have h := hgate w
          rw [hP, hV] at h
          show ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = _
          rw [h]
          generalize ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = y
          cases y <;> rfl
      · rcases hcls1 V hVb with ⟨j, hV⟩ | ⟨m, hm5, -, hmb, hV⟩ | hV | hV
        · -- `w_a = G ^^ o_j`, so `G = w_a ^^ o_j`.
          refine ⟨fun w => ((obs w).getLsbD i₀.val ^^ W.digit w α₀), Or.inr (fun w => rfl),
            Or.inr (Or.inl ⟨j, fun w => ?_⟩)⟩
          have h := hgate w
          rw [hP, hV] at h
          show ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = _
          rw [h]
          generalize (obs w).getLsbD j.val = x
          generalize ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = y
          cases x <;> cases y <;> rfl
        · -- `w_a = G ^^ w_m`, so `G = w_a ^^ w_m`.
          refine ⟨fun w => ((obs w).getLsbD i₀.val ^^ W.digit w α₀), Or.inr (fun w => rfl),
            Or.inr (Or.inr ⟨m, hm5, hmb, fun w => ?_⟩)⟩
          have h := hgate w
          rw [hP, hV] at h
          show ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = _
          rw [h]
          generalize w.getLsbD m.val = x
          generalize ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = y
          cases x <;> cases y <;> rfl
        · -- `G ^^ U = o_{i₀}`, which is `1` on some `B0 r`, where `w_a = 0`.
          exfalso
          obtain ⟨r, h1, -⟩ := hobs.pair_11_B0 i₀ i₀
          have h := hgate (BitVec.ofNat 64 r.val)
          rw [hP, hV, hofNat_false r a ha, h1] at h
          revert h
          cases W.digit (BitVec.ofNat 64 r.val) α₀ <;> simp [boolBin]
        · -- `G ^^ G = 0`, but `w_a = 1` at `2^a`.
          exfalso
          have h := hgate (BitVec.twoPow 64 a.val)
          rw [hP, hV, htwoPow_self a] at h
          simp [boolBin] at h
  /- ## Goodness: `GoodLin` with at most two mask bits, plus a word where `w_b = 1` and the
  function is `0`. Every gate-2 argument is good. -/
  have hGood_congr : ∀ f g : u64 → Bool, (∀ w, f w = g w) →
      (g0D58_GoodLin obs b 2 f ∧ ∃ w : u64, w.getLsbD b.val = true ∧ f w = false) →
      (g0D58_GoodLin obs b 2 g ∧ ∃ w : u64, w.getLsbD b.val = true ∧ g w = false) := by
    rintro f g hfg ⟨hL, w, hw1, hw2⟩
    exact ⟨hGL_mono 2 2 f g le_rfl hfg hL, w, hw1, (hfg w).symm.trans hw2⟩
  have hGood_obs : ∀ i : Fin 64,
      g0D58_GoodLin obs b 2 (fun w => (obs w).getLsbD i.val) ∧
        ∃ w : u64, w.getLsbD b.val = true ∧ (obs w).getLsbD i.val = false := by
    intro i
    obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
    exact ⟨hGL_mono 1 2 _ _ (by omega) (fun _ => rfl) (hGL_obs i),
      BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb, hr⟩
  have hGood_high : ∀ m : Fin 64, 5 ≤ m.val → m ≠ b →
      g0D58_GoodLin obs b 2 (fun w => w.getLsbD m.val) ∧
        ∃ w : u64, w.getLsbD b.val = true ∧ w.getLsbD m.val = false := by
    intro m hm5 hmb
    exact ⟨hGL_mono 0 2 _ _ (by omega) (fun _ => rfl) (hGL_high m hm5 hmb),
      BitVec.twoPow 64 b.val, htwoPow_self b, htwoPow_ne b m hmb⟩
  obtain ⟨H, hUH, hHform⟩ := hsolve
  have hHL : g0D58_GoodLin obs b 1 H := by
    rcases hHform with hH | ⟨i, hH⟩ | ⟨m, hm5, hmb, hH⟩
    · exact hGL_mono 0 1 _ H (by omega) (fun w => (hH w).symm) (hGL_high a ha hab)
    · exact hGL_mono (0 + 1) 1 _ H (by omega) (fun w => (hH w).symm)
        (hGL_xor 0 1 _ _ (hGL_high a ha hab) (hGL_obs i))
    · exact hGL_mono (0 + 0) 1 _ H (by omega) (fun w => (hH w).symm)
        (hGL_xor 0 0 _ _ (hGL_high a ha hab) (hGL_high m hm5 hmb))
  have hGood_H : g0D58_GoodLin obs b 2 H ∧
      ∃ w : u64, w.getLsbD b.val = true ∧ H w = false := by
    refine ⟨hGL_mono 1 2 H H (by omega) (fun _ => rfl) hHL, ?_⟩
    rcases hHform with hH | ⟨i, hH⟩ | ⟨m, hm5, hmb, hH⟩
    · exact ⟨BitVec.twoPow 64 b.val, htwoPow_self b, by rw [hH, htwoPow_ne b a hab]⟩
    · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i i
      exact ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb,
        by rw [hH, hallOnes_xor_true r a ha, hr]; rfl⟩
    · exact ⟨BitVec.twoPow 64 b.val, htwoPow_self b,
        by rw [hH, htwoPow_ne b a hab, htwoPow_ne b m hmb]; rfl⟩
  have hGood_oH : g0D58_GoodLin obs b 2 (fun w => ((obs w).getLsbD i₀.val ^^ H w)) ∧
      ∃ w : u64, w.getLsbD b.val = true ∧ ((obs w).getLsbD i₀.val ^^ H w) = false := by
    refine ⟨hGL_xor 1 1 _ H (hGL_obs i₀) hHL, ?_⟩
    rcases hHform with hH | ⟨i, hH⟩ | ⟨m, hm5, hmb, hH⟩
    · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i₀ i₀
      exact ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb,
        by rw [hH, hallOnes_xor_true r a ha, hr]; rfl⟩
    · by_cases hii : i = i₀
      · subst hii
        refine ⟨BitVec.twoPow 64 b.val, htwoPow_self b, ?_⟩
        rw [hH, htwoPow_ne b a hab]
        generalize (obs (BitVec.twoPow 64 b.val)).getLsbD i.val = x
        cases x <;> rfl
      · obtain ⟨r, h1, h2⟩ := hobs.pair_01_B1 i i₀ hii
        exact ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb,
          by rw [hH, hallOnes_xor_true r a ha, h1, h2]; rfl⟩
    · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
      exact ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb,
        by rw [hH, hallOnes_xor_true r a ha, hallOnes_xor_true r m hm5, hr]; rfl⟩
  /- `U` and `G = o_{i₀} ^^ U` are good: one of them is `H`, the other is `o_{i₀} ^^ H`. -/
  have hGood_UG :
      (g0D58_GoodLin obs b 2 (fun w => W.digit w α₀) ∧
        ∃ w : u64, w.getLsbD b.val = true ∧ W.digit w α₀ = false) ∧
      (g0D58_GoodLin obs b 2 (fun w => ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) ∧
        ∃ w : u64, w.getLsbD b.val = true ∧
          ((obs w).getLsbD i₀.val ^^ W.digit w α₀) = false) := by
    rcases hUH with hU | hG
    · refine ⟨hGood_congr H _ (fun w => (hU w).symm) hGood_H,
        hGood_congr _ _ (fun w => ?_) hGood_oH⟩
      show ((obs w).getLsbD i₀.val ^^ H w) = ((obs w).getLsbD i₀.val ^^ W.digit w α₀)
      rw [hU w]
    · refine ⟨hGood_congr _ _ (fun w => ?_) hGood_oH,
        hGood_congr H _ (fun w => (hG w).symm) hGood_H⟩
      show ((obs w).getLsbD i₀.val ^^ H w) = W.digit w α₀
      rw [← hG w]
      generalize (obs w).getLsbD i₀.val = x
      generalize W.digit w α₀ = y
      cases x <;> cases y <;> rfl
  have hGoodWire : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 2) →
      g0D58_GoodLin obs b 2 (fun w => W.tr w v) ∧
        ∃ w : u64, w.getLsbD b.val = true ∧ W.tr w v = false := by
    intro v hv
    rcases hcls2 v hv with ⟨i, hf⟩ | ⟨m, hm5, -, hmb, hf⟩ | hf | hf | hf
    · exact hGood_congr _ _ (fun w => (hf w).symm) (hGood_obs i)
    · exact hGood_congr _ _ (fun w => (hf w).symm) (hGood_high m hm5 hmb)
    · exact hGood_congr _ _ (fun w => (hf w).symm) hGood_UG.1
    · exact hGood_congr _ _ (fun w => (hf w).symm) hGood_UG.2
    · exact hGood_congr _ _ (fun w => (hf w).symm) (hGood_high a ha hab)
  /- ## Gate 2 (= `w_b`). AND dies on the kill word of its first argument; XOR is `GoodLin 4`,
  which the linear barrier refutes. -/
  have hg2 := (Finset.mem_filter.mp (hGmix ⟨2, by omega⟩)).2
  obtain ⟨X₂, u₂, v₂, hu₂, hv₂, -, heval₂⟩ := hgf2_nonempty ⟨2, by omega⟩ (Or.inl hg2.1)
  have hgate2 : ∀ w : u64, w.getLsbD b.val = boolBin X₂ (W.tr w u₂) (W.tr w v₂) := by
    intro w; rw [← hwb w]; exact heval₂ (W.env w)
  obtain ⟨hLu, w₁, hw₁b, hw₁u⟩ := hGoodWire u₂ hu₂
  obtain ⟨hLv, -⟩ := hGoodWire v₂ hv₂
  cases X₂
  · have h := hgate2 w₁
    rw [hw₁b, hw₁u] at h
    simp [boolBin] at h
  · exact hLIN 4 _ (by omega) (hGL_xor 2 2 _ _ hLu hLv) (fun w => (hgate2 w).trans (hbt _ _))
-- [END_PROOF]