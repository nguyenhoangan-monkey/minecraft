-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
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
-/

/-- Both-odd `G = 3` lower bound: Layer 1 discharges 3-gate circuits
(`o_0..o_4 = w_0..w_4` free, `|S_guess| ≥ 56`) to a minimal `DecObsProps obs`;
Layer 2 verifies `DecObsProps (decorationSeed · 1 1)` in-kernel by reflection. -/
def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

def sep6 (t : Fin 6) : u64 :=
  match t with
  | ⟨0, _⟩ => 0xaaaaaaaaaaaaaaa1#64
  | ⟨1, _⟩ => 0xccccccccccccccc0#64
  | ⟨2, _⟩ => 0xf0f0f0f0f0f0f0e0#64
  | ⟨3, _⟩ => 0xff00ff00ff00ff01#64
  | ⟨4, _⟩ => 0xffff0000ffff0000#64
  | ⟨5, _⟩ => 0xffffffff00000003#64

structure DecObsProps11 (obs : u64 → u64) : Prop where
  low5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j
  lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
      c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64,
      (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false
  pair_pattern_lo : ∀ (i j : Fin 64) (bi bj : Bool), i ≠ j →
    ∃ r : Fin 32,
      (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
      (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = bj
  pair_pattern_hi : ∀ (i j : Fin 64) (bi bj : Bool), i ≠ j →
    ∃ r : Fin 32,
      (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
      (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = bj
  pair_not_imp_hi_b : ∀ (b : Bool) (l i : Fin 64),
    ∃ r : Fin 64,
      ((obs (seed64 r)).getLsbD l.val ^^ b ^^ decide (32 ≤ r.val)) = true ∧
      (obs (seed64 r)).getLsbD i.val = false
  triple_not_imp_hi : ∀ (c d i : Fin 64),
    ∃ r : Fin 64,
      ((obs (seed64 r)).getLsbD c.val ^^ (obs (seed64 r)).getLsbD d.val ^^
        decide (32 ≤ r.val)) = true ∧
      (obs (seed64 r)).getLsbD i.val = false
  triple_and_xor_not_zero : ∀ (i p q : Fin 64), p ≠ q →
    ∃ r : Fin 64,
      (obs (seed64 r)).getLsbD i.val = true ∧
      (obs (seed64 r)).getLsbD p.val ≠ (obs (seed64 r)).getLsbD q.val
  triple_and_sep6 : ∀ (i p q : Fin 64),
    (∃ r : Fin 64,
      (obs (seed64 r)).getLsbD i.val = true ∧
      (obs (seed64 r)).getLsbD p.val = true ∧
      (obs (seed64 r)).getLsbD q.val = true) ∨
    (∀ t : Fin 6,
      ¬ ((obs (sep6 t)).getLsbD i.val = true ∧
         (obs (sep6 t)).getLsbD p.val = true ∧
         (obs (sep6 t)).getLsbD q.val = true))

def trueBits (rs : List ℕ) (g : Fin rs.prod) : Finset (Fin (digitWidth rs)) :=
  Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)

abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

def G_const {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬ wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬ wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def S_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ ¬ wireUsesGuess c (c.outputs k))

def S_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    ¬ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def S_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop :=
  ∀ w : u64, ∃ g : Fin rs.prod,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w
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
theorem mixed_radix_bounds (rs : List ℕ) :
    (∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧
    (∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod)) :=
by
  -- Part 1: a product of radices equal to `2 ^ M` has only power-of-two radices,
  -- whose bit widths add up to `M`.
  have hpart1 : ∀ (rs : List ℕ) (M : ℕ), rs.prod = 2 ^ M → digitWidth rs = M := by
    intro rs
    induction rs with
    | nil =>
      intro M h
      have h' : 2 ^ M = 2 ^ 0 := by rw [← h]; rfl
      have hM : M = 0 := Nat.pow_right_injective (le_refl 2) h'
      rw [hM]
      rfl
    | cons r rs ih =>
      intro M h
      rw [List.prod_cons] at h
      obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ h)
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ h)
      rw [ha, hb, ← pow_add] at h
      have hab : a + b = M := Nat.pow_right_injective (le_refl 2) h
      show Nat.clog 2 r + digitWidth rs = M
      rw [ih b hb, ha, Nat.clog_pow 2 a (by norm_num)]
      exact hab
  -- Binary counting: a number whose low `c` bits contain `k` ones is at least `2 ^ k - 1`.
  have hcount : ∀ (c d : ℕ),
      2 ^ ((Finset.range c).filter (fun i => d.testBit i = true)).card ≤ d + 1 := by
    intro c
    induction c with
    | zero => intro d; simp
    | succ c ih =>
      intro d
      have hsplit : ((Finset.range (c + 1)).filter (fun i => d.testBit i = true)).card =
          ((Finset.range c).filter (fun i => (d / 2).testBit i = true)).card +
            (if d.testBit 0 = true then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
        simp only [Nat.testBit_succ]
      have hih := ih (d / 2)
      have hmod := Nat.div_add_mod d 2
      rw [hsplit]
      by_cases h0 : d.testBit 0 = true
      · have h1 : d % 2 = 1 := by simpa [Nat.testBit_zero] using h0
        simp only [h0, ite_true, pow_succ]
        omega
      · simp only [h0]
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        omega
  -- Part 2: induction on the radix list, splitting the one-bit count at the head digit.
  have hpart2 : ∀ (rs : List ℕ) (g : Fin rs.prod),
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod) := by
    intro rs
    induction rs with
    | nil =>
      intro g
      have hcard : (trueBits [] g).card = 0 := by
        have := Finset.card_le_univ (trueBits [] g)
        simp only [Fintype.card_fin] at this
        exact Nat.le_zero.mp this
      rw [hcard]
      exact ⟨le_refl _, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | cons r rs ih =>
      intro g
      have hg : g.val < r * rs.prod := g.isLt
      have hP : 0 < rs.prod := by
        by_contra h
        have h0 : r * rs.prod = 0 := by rw [show rs.prod = 0 by omega, Nat.mul_zero]
        omega
      have hr : 0 < r := by
        by_contra h
        have h0 : r * rs.prod = 0 := by rw [show r = 0 by omega, Nat.zero_mul]
        omega
      have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg
      -- The one-bit count of `g` is the count in its head digit plus the count in its tail.
      have hsplit : (trueBits (r :: rs) g).card =
          ((Finset.range (Nat.clog 2 r)).filter
            (fun i => (g.val / rs.prod).testBit i = true)).card +
          (trueBits rs (Fin.modNat (m := r) g)).card := by
        unfold trueBits
        rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
        change (∑ e : Fin (Nat.clog 2 r + digitWidth rs),
          if digitBits (r :: rs) g e = true then 1 else 0) = _
        rw [Fin.sum_univ_add]
        simp only [digitBits_cons_castAdd, digitBits_cons_natAdd]
        congr 1
        exact Fin.sum_univ_eq_sum_range
          (fun i => if (g.val / rs.prod).testBit i = true then 1 else 0) _
      obtain ⟨ht1, ht2⟩ := ih (Fin.modNat (m := r) g)
      -- One-digit bound: the head digit is `< r` and uses `Nat.clog 2 r` bits.
      have hh1 := (hcount (Nat.clog 2 r) (g.val / rs.prod)).trans hd
      have hh2 : ((Finset.range (Nat.clog 2 r)).filter
            (fun i => (g.val / rs.prod).testBit i = true)).card < Nat.clog 2 r →
          2 ^ ((Finset.range (Nat.clog 2 r)).filter
            (fun i => (g.val / rs.prod).testBit i = true)).card < r := by
        intro hk
        have hr1 : 1 < r := by
          by_contra hcon
          have := Nat.clog_of_right_le_one (by omega : r ≤ 1) 2
          omega
        calc _ ≤ 2 ^ (Nat.clog 2 r).pred := Nat.pow_le_pow_right (by norm_num) (by rw [Nat.pred_eq_sub_one]; omega)
          _ < r := Nat.pow_pred_clog_lt_self 2 hr1
      rw [hsplit, pow_add]
      show _ ≤ r * rs.prod ∧ (_ < Nat.clog 2 r + digitWidth rs → _ < r * rs.prod)
      refine ⟨Nat.mul_le_mul hh1 ht1, fun hlt => ?_⟩
      rcases (by omega :
          ((Finset.range (Nat.clog 2 r)).filter
            (fun i => (g.val / rs.prod).testBit i = true)).card < Nat.clog 2 r ∨
          (trueBits rs (Fin.modNat (m := r) g)).card < digitWidth rs) with h | h
      · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
      · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 h) hr
  exact ⟨hpart1 rs, hpart2 rs⟩
-- [END_PROOF]