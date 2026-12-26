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
theorem oneObs_r1_xor_linear_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, g w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
      (∀ w : u64, g w = (w.getLsbD a.val ^^ Y₀ w)))
    (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)) : False :=
by
  -- `wt M` below is the Hamming weight `(univ.filter (M.getLsbD · = true)).card` used by `lin_indep`.
  -- [s1] A single power of two has weight at most one.
  have wt_twoPow : ∀ i : Fin 64,
      (Finset.univ.filter (fun t : Fin 64 =>
        (BitVec.twoPow 64 i.val).getLsbD t.val = true)).card ≤ 1 := by
    intro i
    calc _ ≤ ({i} : Finset (Fin 64)).card := Finset.card_le_card (by
            intro t ht
            simp at ht ⊢
            exact Fin.ext ht)
      _ = 1 := Finset.card_singleton i
  -- [s2] The mask of `o_p ⊕ o_q` is supported on `{p, q}`.
  have wt_pair : ∀ p q : Fin 64,
      (Finset.univ.filter (fun t : Fin 64 =>
        (BitVec.twoPow 64 p.val ^^^ BitVec.twoPow 64 q.val).getLsbD t.val = true)).card ≤ 2 := by
    intro p q
    calc _ ≤ ({p, q} : Finset (Fin 64)).card := Finset.card_le_card (by
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor,
              BitVec.getLsbD_twoPow] at ht
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne
            have h1 : p.val ≠ t.val := fun h => hne (Or.inl (Fin.ext h).symm)
            have h2 : q.val ≠ t.val := fun h => hne (Or.inr (Fin.ext h).symm)
            simp [h1, h2] at ht)
      _ ≤ 2 := Finset.card_le_two
  -- [s3] The support of `M₁ ⊕ M₂` lies in the union of the supports, so weights are subadditive.
  have wt_xor : ∀ M₁ M₂ : u64,
      (Finset.univ.filter (fun t : Fin 64 => (M₁ ^^^ M₂).getLsbD t.val = true)).card ≤
        (Finset.univ.filter (fun t : Fin 64 => M₁.getLsbD t.val = true)).card +
          (Finset.univ.filter (fun t : Fin 64 => M₂.getLsbD t.val = true)).card := by
    intro M₁ M₂
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor] at ht
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : M₁.getLsbD t.val <;> cases h2 : M₂.getLsbD t.val <;> simp_all
  -- [s4] On every test seed, all high bits (index `≥ 5`) equal `[32 ≤ r]`.
  have seed_hi : ∀ (r : Fin 64) (k : ℕ), 5 ≤ k → k < 64 →
      (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
    intro r k hk5 hk64
    have hlow : ∀ n : ℕ, n < 32 → (BitVec.ofNat 64 n).getLsbD k = false := by
      intro n hn
      rw [BitVec.getLsbD_ofNat]
      have h2 : n < 2 ^ k := lt_of_lt_of_le hn
        (by calc (32 : ℕ) = 2 ^ 5 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk5)
      simp [Nat.testBit_lt_two_pow h2]
    unfold seed64
    split_ifs with h
    · rw [hlow r.val h]; simp; omega
    · rw [BitVec.getLsbD_xor, hlow (r.val - 32) (by omega), BitVec.getLsbD_allOnes]
      simp [hk64]; omega
  -- [s5] Linear normal form: every admissible wire is `⟨M, obs w⟩ ⊕ (e ∧ w_m)` with `wt M ≤ 2`
  -- and a high seed bit `m ≠ b`. When `e = false` the bit `m := a` is a harmless placeholder.
  have normal : ∀ h : u64 → Bool,
      ((∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, h w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
        (∀ w : u64, h w = (w.getLsbD a.val ^^ Y₀ w))) →
      ∃ (M : u64) (e : Bool) (m : Fin 64),
        (Finset.univ.filter (fun t : Fin 64 => M.getLsbD t.val = true)).card ≤ 2 ∧
        5 ≤ m.val ∧ m ≠ b ∧
        ∀ w : u64, h w = (gf2InnerProduct M (obs w) ^^ (e && w.getLsbD m.val)) := by
    intro h hh
    rcases hh with ⟨i, hi⟩ | hpq | ⟨m, hm5, hmb, hm⟩ | haY
    · exact ⟨BitVec.twoPow 64 i.val, false, a, (wt_twoPow i).trans (by norm_num), ha, hab,
        fun w => by rw [hi w, gf2Dot_unit]; simp⟩
    · exact ⟨BitVec.twoPow 64 p.val ^^^ BitVec.twoPow 64 q.val, false, a, wt_pair p q, ha, hab,
        fun w => by rw [hpq w, gf2Dot_xor, gf2Dot_unit, gf2Dot_unit]; simp⟩
    · exact ⟨0#64, true, m, by simp, hm5, hmb, fun w => by rw [hm w, gf2Dot_zero]; simp⟩
    · rcases hY₀ with ⟨i₀, hi₀⟩ | hY
      · exact ⟨BitVec.twoPow 64 i₀.val, true, a, (wt_twoPow i₀).trans (by norm_num), ha, hab,
          fun w => by rw [haY w, hi₀ w, gf2Dot_unit]; cases w.getLsbD a.val <;> simp⟩
      · exact ⟨BitVec.twoPow 64 p.val ^^^ BitVec.twoPow 64 q.val, true, a, wt_pair p q, ha, hab,
          fun w => by
            rw [haY w, hY w, gf2Dot_xor, gf2Dot_unit, gf2Dot_unit]
            cases w.getLsbD a.val <;> simp⟩
  -- [s7] Combine the two normal forms.
  obtain ⟨M₁, e₁, m₁, hw₁, hm₁5, hm₁b, hf'⟩ := normal f hf
  obtain ⟨M₂, e₂, m₂, hw₂, hm₂5, hm₂b, hg'⟩ := normal g hg
  have H : ∀ w : u64, w.getLsbD b.val = (gf2InnerProduct (M₁ ^^^ M₂) (obs w) ^^
      ((e₁ && w.getLsbD m₁.val) ^^ (e₂ && w.getLsbD m₂.val))) := by
    intro w
    rw [hval w, hf' w, hg' w, gf2Dot_xor]
    have key : ∀ A₁ A₂ y₁ y₂ : Bool,
        ((A₁ ^^ y₁) ^^ (A₂ ^^ y₂)) = ((A₁ ^^ A₂) ^^ (y₁ ^^ y₂)) := by decide
    exact key _ _ _ _
  -- [s6, CRUX] On the test seeds the identity becomes a relation of weight `≤ 4 + 0 + 1`,
  -- so `lin_indep` forces the combined mask to vanish.
  have hweight : (Finset.univ.filter (fun t : Fin 64 => (M₁ ^^^ M₂).getLsbD t.val = true)).card +
      false.toNat + (!(e₁ ^^ e₂)).toNat ≤ 6 := by
    have h1 := wt_xor M₁ M₂
    have h2 : (!(e₁ ^^ e₂)).toNat ≤ 1 := Bool.toNat_le _
    simp only [Bool.toNat_false]
    omega
  have hrel : ∀ r : Fin 64, (gf2InnerProduct (M₁ ^^^ M₂) (obs (seed64 r)) ^^ false ^^
      ((!(e₁ ^^ e₂)) && decide (32 ≤ r.val))) = false := by
    intro r
    have h := H (seed64 r)
    rw [seed_hi r b.val hb b.isLt, seed_hi r m₁.val hm₁5 m₁.isLt,
      seed_hi r m₂.val hm₂5 m₂.isLt] at h
    have key : ∀ X v e₁ e₂ : Bool, v = (X ^^ ((e₁ && v) ^^ (e₂ && v))) →
        ((X ^^ false) ^^ ((!(e₁ ^^ e₂)) && v)) = false := by decide
    exact key _ _ _ _ h
  have hM0 : M₁ ^^^ M₂ = 0 := (hobs.lin_indep _ false _ hweight hrel).1
  -- Evaluate at `w = 2^b`: the left side is `true`, the right side is `false` since `m₁, m₂ ≠ b`.
  have h2b := H (BitVec.twoPow 64 b.val)
  rw [hM0] at h2b
  have h1 : m₁.val ≠ b.val := fun h => hm₁b (Fin.ext h)
  have h2 : m₂.val ≠ b.val := fun h => hm₂b (Fin.ext h)
  simp [b.isLt, h1, h2] at h2b
-- [END_PROOF]