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
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card57_oneGuess_output_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGg1 : (G_guess c).card = 1)
    (hout : ∃ r ∈ G_guess c, ∃ k : Fin 64, c.outputs k = Cslib.Circuits.Wire.gate r)
    (hforce2 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 56 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ →
          ¬ (digitBits rs g e₁ = true ∧ digitBits rs g e₂ = true)) : False :=
by
  classical
  /- ### Bit-level facts about `2^k`, small numbers, and the test seeds. -/
  have tp_self : ∀ k : Fin 64, (BitVec.twoPow 64 k.val).getLsbD k.val = true := by
    intro k
    rw [BitVec.getLsbD_twoPow]
    simp [k.isLt]
  have tp_ne : ∀ k m : Fin 64, m ≠ k → (BitVec.twoPow 64 k.val).getLsbD m.val = false := by
    intro k m h
    rw [BitVec.getLsbD_twoPow]
    simp [Fin.val_ne_of_ne h.symm]
  have ofNat_hi : ∀ n k : ℕ, n < 32 → 5 ≤ k → (BitVec.ofNat 64 n).getLsbD k = false := by
    intro n k hn hk
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn
        (by simpa using Nat.pow_le_pow_right (n := 2) Nat.zero_lt_two hk)),
      Bool.and_false]
  have allOnes_hi : ∀ n k : ℕ, n < 32 → 5 ≤ k → k < 64 →
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 n).getLsbD k = true := by
    intro n k hn hk hk64
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, ofNat_hi n k hn hk, decide_eq_true hk64,
      Bool.xor_false]
  have seed_hi : ∀ (r : Fin 64) (k : ℕ), 5 ≤ k → k < 64 →
      (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
    intro r k hk5 hk
    unfold seed64
    split_ifs with h
    · rw [ofNat_hi _ _ (by omega) hk5, decide_eq_false (by omega)]
    · rw [allOnes_hi _ _ (by omega) hk5 hk, decide_eq_true (by omega)]
  have ones_bit : ∀ m : Fin 64, (BitVec.allOnes 64).getLsbD m.val = true := by
    intro m
    rw [BitVec.getLsbD_allOnes, decide_eq_true m.isLt]
  -- Flipping bit `k` of a seed leaves every other bit alone.
  have flip_ne : ∀ (v : u64) (k m : Fin 64), m ≠ k →
      (v ^^^ BitVec.twoPow 64 k.val).getLsbD m.val = v.getLsbD m.val := by
    intro v k m h
    rw [BitVec.getLsbD_xor, tp_ne k m h, Bool.xor_false]
  have flip_eq : ∀ (v : u64) (k : Fin 64),
      (v ^^^ BitVec.twoPow 64 k.val).getLsbD k.val = !v.getLsbD k.val := by
    intro v k
    rw [BitVec.getLsbD_xor, tp_self k, Bool.xor_true]
  /- ### XOR-folds of seed bits and observation bits. -/
  -- A fold of bits that all equal `c` is the parity of the list, masked by `c`.
  have fold_const : ∀ (H : List (Fin 64)) (f : Fin 64 → Bool) (c : Bool), (∀ x ∈ H, f x = c) →
      H.foldr (fun x acc => f x ^^ acc) false =
        (H.foldr (fun _ acc => true ^^ acc) false && c) := by
    intro H f c hH
    induction H with
    | nil => simp
    | cons x H ih =>
      simp only [List.foldr_cons]
      rw [hH x (by simp), ih (fun y hy => hH y (by simp [hy]))]
      generalize H.foldr (fun _ acc => true ^^ acc) false = P
      cases c <;> cases P <;> rfl
  have fold_app : ∀ (f : Fin 64 → Bool) (l₁ l₂ : List (Fin 64)),
      (l₁ ++ l₂).foldr (fun x acc => f x ^^ acc) false =
        (l₁.foldr (fun x acc => f x ^^ acc) false ^^ l₂.foldr (fun x acc => f x ^^ acc) false) := by
    intro f l₁ l₂
    induction l₁ with
    | nil => simp
    | cons x l ih => simp only [List.cons_append, List.foldr_cons, ih, Bool.xor_assoc]
  -- The GF(2) inner product with `obsMask L` is the XOR of the bits listed in `L`.
  have dotMask : ∀ (L : List (Fin 64)) (v : u64),
      gf2InnerProduct (obsMask L) v = L.foldr (fun i acc => v.getLsbD i.val ^^ acc) false := by
    intro L v
    induction L with
    | nil => exact gf2Dot_zero v
    | cons i L ih =>
      show gf2InnerProduct (BitVec.twoPow 64 i.val ^^^ obsMask L) v = _
      rw [gf2Dot_xor, gf2Dot_unit, ih]
      rfl
  -- `obsMask L` has Hamming weight at most `|L|`.
  have wtMask : ∀ L : List (Fin 64),
      (Finset.univ.filter (fun t : Fin 64 => (obsMask L).getLsbD t.val = true)).card ≤
        L.length := by
    intro L
    induction L with
    | nil => simp [obsMask]
    | cons i L ih =>
      calc _ ≤ (insert i (Finset.univ.filter
              (fun t : Fin 64 => (obsMask L).getLsbD t.val = true))).card := by
            apply Finset.card_le_card
            intro t ht
            rw [Finset.mem_filter] at ht
            rw [Finset.mem_insert, Finset.mem_filter]
            by_cases hti : t = i
            · exact Or.inl hti
            · right
              refine ⟨Finset.mem_univ t, ?_⟩
              have h2 := ht.2
              change (BitVec.twoPow 64 i.val ^^^ obsMask L).getLsbD t.val = true at h2
              rw [BitVec.getLsbD_xor, tp_ne i t hti, Bool.false_xor] at h2
              exact h2
        _ ≤ _ := by
            rw [List.length_cons]
            exact (Finset.card_insert_le _ _).trans (by omega)
  /- ### Observation barriers for a high seed bit `b ≥ 5`.
  A *high-linear form* is `os L w ^^ xs H w`: the XOR of the observation bits listed in `L` and
  of the seed bits listed in `H`, where every seed bit is high (`≥ 5`) and different from `b`. -/
  -- (XOR) `w_b` is not a high-linear form with at most two observation bits: on the 64 test seeds
  -- the form gives a weight-≤3 relation, so `lin_indep` kills the observation part, and then
  -- the seed `2^b` separates `w_b` from the remaining seed bits.
  have lin_bar : ∀ (b : Fin 64) (L H : List (Fin 64)), 5 ≤ b.val → L.length ≤ 2 →
      (∀ x ∈ H, 5 ≤ x.val ∧ x ≠ b) →
      ¬ ∀ w : u64, w.getLsbD b.val =
        (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^
          H.foldr (fun x acc => w.getLsbD x.val ^^ acc) false) := by
    intro b L H hb hL hH heq
    have hrel : ∀ r : Fin 64,
        (gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ false ^^
          ((!H.foldr (fun _ acc => true ^^ acc) false) && decide (32 ≤ r.val))) = false := by
      intro r
      have h := heq (seed64 r)
      rw [seed_hi r b.val hb b.isLt, fold_const H _ (decide (32 ≤ r.val))
        (fun x hx => seed_hi r x.val (hH x hx).1 x.isLt), ← dotMask L (obs (seed64 r))] at h
      revert h
      generalize H.foldr (fun _ acc => true ^^ acc) false = P
      generalize gf2InnerProduct (obsMask L) (obs (seed64 r)) = G
      generalize decide (32 ≤ r.val) = d
      cases P <;> cases G <;> cases d <;> decide
    have hw := wtMask L
    have hc := Bool.toNat_le (!H.foldr (fun _ acc => true ^^ acc) false)
    have hmask := (hobs.lin_indep (obsMask L) false _
      (by simp only [Bool.toNat_false]; omega) hrel).1
    have h := heq (BitVec.twoPow 64 b.val)
    rw [← dotMask L, hmask, show ∀ v : u64, gf2InnerProduct (0 : u64) v = false from
      fun v => gf2Dot_zero v, tp_self,
      fold_const H _ false (fun x hx => tp_ne b x (hH x hx).2)] at h
    simp at h
  -- (AND) `w_b` is not `F ∧ Y` for a high-linear form `F` with at most one observation bit:
  -- with no observation bit `2^b` separates them; with one observation bit `o_i`, on the
  -- all-high-ones seeds `F` is `o_i` up to a constant, and `o_i` takes both values there.
  have and_bar : ∀ (b : Fin 64) (L H : List (Fin 64)) (Y : u64 → Bool), 5 ≤ b.val →
      L.length ≤ 1 → (∀ x ∈ H, 5 ≤ x.val ∧ x ≠ b) →
      ¬ ∀ w : u64, w.getLsbD b.val =
        ((L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^
          H.foldr (fun x acc => w.getLsbD x.val ^^ acc) false) && Y w) := by
    intro b L H Y hb hL hH heq
    rcases L with _ | ⟨i, _ | ⟨j, L⟩⟩
    · have h := heq (BitVec.twoPow 64 b.val)
      rw [tp_self, fold_const H _ false (fun x hx => tp_ne b x (hH x hx).2)] at h
      simp at h
    · have hB : ∀ r : Fin 32,
          ((obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val ^^
            H.foldr (fun _ acc => true ^^ acc) false) = true := by
        intro r
        have h := heq (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [allOnes_hi _ _ r.isLt hb b.isLt, fold_const H _ true
          (fun x hx => allOnes_hi r.val x.val r.isLt (hH x hx).1 x.isLt)] at h
        simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false, Bool.and_true] at h
        exact (Bool.and_eq_true _ _).mp h.symm |>.1
      cases hP : H.foldr (fun _ acc => true ^^ acc) false
      · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
        have := hB r
        rw [hP, hr] at this
        simp at this
      · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i i
        have := hB r
        rw [hP, hr] at this
        simp at this
    · simp at hL
  /- ### Evaluating the inverting circuit. -/
  obtain ⟨W⟩ : Nonempty (InvWitness obs rs c) :=
    ⟨⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩⟩
  -- Output `k` of the circuit reproduces seed bit `k`.
  have tr_out : ∀ (w : u64) (k : Fin 64), W.tr w (c.outputs k) = w.getLsbD k.val := by
    intro w k
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (W.eval_eq w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  have tr_obs : ∀ (w : u64) (i : Fin 64),
      W.tr w (.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val := by
    intro w i
    rw [InvWitness.tr, Cslib.Circuits.Program.trace_input, InvWitness.env, inputWires_castAdd]
    rfl
  have tr_guess : ∀ (w : u64) (j : Fin (digitWidth rs)),
      W.tr w (.input (Fin.natAdd 64 j)) = W.digit w j := by
    intro w j
    rw [InvWitness.tr, Cslib.Circuits.Program.trace_input, InvWitness.env, inputWires_natAdd]
  -- A gate may only read earlier gates.
  have gate_lt : ∀ {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) a (j : Fin g),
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
  /- A gate with nonempty support is an `xor`/`and` of two earlier wires; its support is the
  union of theirs and it evaluates as `boolBin` of their values. -/
  have gate_cases : ∀ r : Fin c.size, (∃ t, t ∈ c.program.wireSupport (.gate r)) →
      ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
        (∀ k : Fin c.size, v = .gate k → k < r) ∧
        (∀ k : Fin c.size, v' = .gate k → k < r) ∧
        c.program.wireSupport (.gate r) = c.program.wireSupport v ∪ c.program.wireSupport v' ∧
        ∀ w : u64, W.tr w (.gate r) = boolBin isXor (W.tr w v) (W.tr w v') := by
    intro r hr
    have hs : c.program.wireSupport (.gate r) =
        Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
      show c.program.eval _ _ r = _
      rw [← Cslib.Circuits.Program.lines_eval]
      rfl
    have hv : ∀ w : u64, W.tr w (.gate r) = gf2Interp (c.program.lines r).op
        (fun a => W.tr w ((c.program.lines r).wires a)) := by
      intro w
      show c.program.eval gf2Interp (W.env w) r = _
      rw [← Cslib.Circuits.Program.lines_eval]
      rfl
    have ho : ∀ a (k : Fin c.size), (c.program.lines r).wires a = .gate k → k < r :=
      fun a k h => gate_lt c.program r a k h
    have hbi2 : ∀ (ws : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size)
        (t : Fin (64 + digitWidth rs)),
        t ∈ Finset.univ.biUnion (fun a : Fin 2 => c.program.wireSupport (ws a)) ↔
          t ∈ c.program.wireSupport (ws 0) ∪ c.program.wireSupport (ws 1) := by
      intro ws t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun ⟨a, ha⟩ => match a, ha with
        | ⟨0, _⟩, ha => Or.inl ha | ⟨1, _⟩, ha => Or.inr ha,
        fun h => h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)⟩
    obtain ⟨t, ht⟩ := hr
    revert ht
    rw [hs]
    generalize c.program.lines r = L at hv ho
    obtain ⟨op, ws⟩ := L
    intro ht
    cases op with
    | const b =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
      obtain ⟨a, _⟩ := ht
      exact Fin.elim0 a
    | xor =>
      refine ⟨true, ws 0, ws 1, ho 0, ho 1, ?_, fun w => (hv w).trans rfl⟩
      ext t; exact hbi2 ws t
    | and =>
      refine ⟨false, ws 0, ws 1, ho 0, ho 1, ?_, fun w => (hv w).trans rfl⟩
      ext t; exact hbi2 ws t
  have boolBin_comm : ∀ isXor x y : Bool, boolBin isXor x y = boolBin isXor y x := by
    intro isXor x y
    cases isXor <;> simp [boolBin, Bool.xor_comm, Bool.and_comm]
  have bx1 : ∀ x y z : Bool, x = (y ^^ z) → y = (x ^^ z) := by decide
  have bx2 : ∀ x y z : Bool, x = (y ^^ z) → z = (x ^^ y) := by decide
  have os_app : ∀ (w : u64) (l₁ l₂ : List (Fin 64)),
      (l₁ ++ l₂).foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false =
        (l₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^
          l₂.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false) :=
    fun w => fold_app (fun i => (obs w).getLsbD i.val)
  have xs_app : ∀ (w : u64) (l₁ l₂ : List (Fin 64)),
      (l₁ ++ l₂).foldr (fun x acc => w.getLsbD x.val ^^ acc) false =
        (l₁.foldr (fun x acc => w.getLsbD x.val ^^ acc) false ^^
          l₂.foldr (fun x acc => w.getLsbD x.val ^^ acc) false) :=
    fun w => fold_app (fun x => w.getLsbD x.val)
  /- ### Rigid topology: three gates, `γ` guess-only, two mixed gates. -/
  have wuo_input : ∀ idx : Fin (64 + digitWidth rs),
      wireUsesObs c (.input idx) ↔ idx.val < 64 := by
    intro idx
    simp [wireUsesObs, Cslib.Circuits.Program.wireSupport_input]
  have wug_input : ∀ idx : Fin (64 + digitWidth rs),
      wireUsesGuess c (.input idx) ↔ 64 ≤ idx.val := by
    intro idx
    simp [wireUsesGuess, Cslib.Circuits.Program.wireSupport_input]
  -- A mixed output reads both kinds of input, so it cannot be an input wire.
  have mix_gate : ∀ k ∈ S_mix c, ∃ r : Fin c.size, c.outputs k = .gate r := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, wuo_input, wug_input] at hmem
      omega
    | gate r => exact ⟨r, rfl⟩
  have hsub_mix : (S_mix c).image c.outputs ⊆
      (G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr⟩ := mix_gate k hk
    have hmem := (Finset.mem_filter.mp hk).2
    rw [hr] at hmem
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, hr.symm⟩
  have hcardS : ((S_mix c).image c.outputs).card = (S_mix c).card :=
    Finset.card_image_of_injective _ hinj
  have hcardG : ((G_mix c).image
      (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs))).card = (G_mix c).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)
  have hmixLe : (S_mix c).card ≤ (G_mix c).card := by
    have := Finset.card_le_card hsub_mix
    omega
  have hgateCard :
      (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
    have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c.size)))
      (fun r => wireUsesObs c (Cslib.Circuits.Wire.gate r))
    have e2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin c.size)).filter
        (fun r => wireUsesObs c (Cslib.Circuits.Wire.gate r)))
      (fun r => wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    have e3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin c.size)).filter
        (fun r => ¬wireUsesObs c (Cslib.Circuits.Wire.gate r)))
      (fun r => wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    simp only [Finset.filter_filter] at e2 e3
    rw [Finset.card_univ, Fintype.card_fin] at e1
    unfold G_const G_obs G_guess G_mix
    omega
  have hGc0 : G_const c = ∅ := Finset.card_eq_zero.mp (by omega)
  have hGo0 : G_obs c = ∅ := Finset.card_eq_zero.mp (by omega)
  have hGm2 : (G_mix c).card = 2 := by omega
  -- Every mixed gate is the output of a mixed output bit.
  have hmix_out : ∀ r ∈ G_mix c, ∃ x ∈ S_mix c, c.outputs x = .gate r := by
    have heq := Finset.eq_of_subset_of_card_le hsub_mix (by omega)
    intro r hr
    have hmem : Cslib.Circuits.Wire.gate r ∈ (S_mix c).image c.outputs := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    exact Finset.mem_image.mp hmem
  obtain ⟨γ, hγG, k₀, hk₀⟩ := hout
  have hγuniq : ∀ r ∈ G_guess c, r = γ := by
    obtain ⟨γ', hγ'⟩ := Finset.card_eq_one.mp hGg1
    intro r hr
    rw [hγ', Finset.mem_singleton] at hr hγG
    rw [hr, hγG]
  have hγno : ¬ wireUsesObs c (.gate γ) := (Finset.mem_filter.mp hγG).2.1
  have hγg : wireUsesGuess c (.gate γ) := (Finset.mem_filter.mp hγG).2.2
  have hγnm : γ ∉ G_mix c := fun h => hγno (Finset.mem_filter.mp h).2.1
  -- Every gate is `γ` or mixed.
  have hcls_gate : ∀ r : Fin c.size, r = γ ∨ r ∈ G_mix c := by
    intro r
    by_cases ho : wireUsesObs c (.gate r) <;> by_cases hg : wireUsesGuess c (.gate r)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hg⟩)
    · have : r ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hg⟩
      rw [hGo0] at this
      exact absurd this (Finset.notMem_empty r)
    · exact Or.inl (hγuniq r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hg⟩))
    · have : r ∈ G_const c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hg⟩
      rw [hGc0] at this
      exact absurd this (Finset.notMem_empty r)
  /- ### Shape of a gate's arguments. -/
  -- An obs-using argument of gate `r` is an observation bit or an earlier mixed gate.
  have argP : ∀ (r : Fin c.size) (u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      (∀ k : Fin c.size, u = .gate k → k < r) →
      (∃ t ∈ c.program.wireSupport u, t.val < 64) →
      (∃ i : Fin 64, ∀ w : u64, W.tr w u = (obs w).getLsbD i.val) ∨
        (∃ k : Fin c.size, k < r ∧ k ∈ G_mix c ∧ ∀ w : u64, W.tr w u = W.tr w (.gate k)) := by
    intro r u hu ht
    cases u with
    | input ι =>
      obtain ⟨t, ht, hlt⟩ := ht
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
      subst ht
      exact Or.inl ⟨⟨t.val, hlt⟩, fun w => tr_obs w ⟨t.val, hlt⟩⟩
    | gate k =>
      refine Or.inr ⟨k, hu k rfl, ?_, fun w => rfl⟩
      rcases hcls_gate k with rfl | hk
      · exact absurd ht hγno
      · exact hk
  -- Any argument of gate `r` is an observation bit, an earlier gate, or a guess digit.
  have argQ : ∀ (r : Fin c.size) (u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      (∀ k : Fin c.size, u = .gate k → k < r) →
      (∃ i : Fin 64, ∀ w : u64, W.tr w u = (obs w).getLsbD i.val) ∨
        (∃ k : Fin c.size, k < r ∧ ∀ w : u64, W.tr w u = W.tr w (.gate k)) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, W.tr w u = W.digit w j) := by
    intro r u hu
    cases u with
    | input ι =>
      by_cases hι : ι.val < 64
      · exact Or.inl ⟨⟨ι.val, hι⟩, fun w => tr_obs w ⟨ι.val, hι⟩⟩
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j :=
          ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
        exact Or.inr (Or.inr ⟨j, fun w => tr_guess w j⟩)
    | gate k => exact Or.inr (Or.inl ⟨k, hu k rfl, fun w => rfl⟩)
  -- A mixed gate is `boolBin` of an obs-using argument `P` and an arbitrary argument `Q`.
  have mix_shape : ∀ r ∈ G_mix c, ∃ (isXor : Bool) (P Q : u64 → Bool),
      (∀ w : u64, W.tr w (.gate r) = boolBin isXor (P w) (Q w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, P w = (obs w).getLsbD i.val) ∨
        (∃ k : Fin c.size, k < r ∧ k ∈ G_mix c ∧ ∀ w : u64, P w = W.tr w (.gate k))) ∧
      ((∃ i : Fin 64, ∀ w : u64, Q w = (obs w).getLsbD i.val) ∨
        (∃ k : Fin c.size, k < r ∧ ∀ w : u64, Q w = W.tr w (.gate k)) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, Q w = W.digit w j)) := by
    intro r hr
    have hm := (Finset.mem_filter.mp hr).2
    obtain ⟨t, ht, hlt⟩ := hm.1
    obtain ⟨X, v, v', hv, hv', hsupp, heval⟩ := gate_cases r ⟨t, ht⟩
    rw [hsupp, Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact ⟨X, fun w => W.tr w v, fun w => W.tr w v', heval, argP r v hv ⟨t, ht, hlt⟩,
        argQ r v' hv'⟩
    · exact ⟨X, fun w => W.tr w v', fun w => W.tr w v, fun w => by rw [heval w, boolBin_comm],
        argP r v' hv' ⟨t, ht, hlt⟩, argQ r v hv⟩
  -- `γ` reads two guess digits: any other argument would make it obs-using.
  have γ_shape : ∃ (isXor : Bool) (p q : Fin (digitWidth rs)),
      ∀ w : u64, W.tr w (.gate γ) = boolBin isXor (W.digit w p) (W.digit w q) := by
    obtain ⟨tg, htg, -⟩ := hγg
    obtain ⟨X, v, v', hv, hv', hsupp, heval⟩ := gate_cases γ ⟨tg, htg⟩
    have argG : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, u = .gate k → k < γ) →
        c.program.wireSupport u ⊆ c.program.wireSupport (.gate γ) →
        ∃ j : Fin (digitWidth rs), ∀ w : u64, W.tr w u = W.digit w j := by
      intro u hu hsub
      cases u with
      | input ι =>
        by_cases hι : ι.val < 64
        · exact (hγno ⟨ι, hsub (by simp [Cslib.Circuits.Program.wireSupport_input]), hι⟩).elim
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j :=
            ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
          exact ⟨j, fun w => tr_guess w j⟩
      | gate k =>
        exfalso
        rcases hcls_gate k with rfl | hk
        · exact lt_irrefl _ (hu _ rfl)
        · obtain ⟨t, ht, hlt⟩ := (Finset.mem_filter.mp hk).2.1
          exact hγno ⟨t, hsub ht, hlt⟩
    obtain ⟨p, hp⟩ := argG v hv (by rw [hsupp]; exact Finset.subset_union_left)
    obtain ⟨q, hq⟩ := argG v' hv' (by rw [hsupp]; exact Finset.subset_union_right)
    exact ⟨X, p, q, fun w => by rw [heval w, hp w, hq w]⟩
  /- ### Output-bit bookkeeping. -/
  have hL5 : ∀ k : Fin 64, k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hhigh : ∀ k : Fin 64, k ∉ S_obs c → 5 ≤ k.val := by
    intro k hk
    rw [hobsEq, hL5] at hk
    omega
  have hk₀S : k₀ ∈ S_guess c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk₀]; exact hγno, by rw [hk₀]; exact hγg⟩
  have hk₀5 : 5 ≤ k₀.val :=
    hhigh k₀ (fun h => (Finset.mem_filter.mp hk₀S).2.1 (Finset.mem_filter.mp h).2.1)
  have trγ : ∀ w : u64, W.tr w (.gate γ) = w.getLsbD k₀.val := fun w => by
    rw [← hk₀]
    exact tr_out w k₀
  /- ### `J = guessInIndices c`: the 56 guess digits copied straight to outputs. -/
  have hSin : ∀ m ∈ (S_guess c).erase k₀, ∃ j : Fin (digitWidth rs),
      c.outputs m = .input (Fin.natAdd 64 j) := by
    intro m hm
    obtain ⟨hmk, hmS⟩ := Finset.mem_erase.mp hm
    have hmem := (Finset.mem_filter.mp hmS).2
    cases hok : c.outputs m with
    | input idx =>
      rw [hok, wuo_input, wug_input] at hmem
      refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
      congr 1
      exact Fin.ext (by simp [Fin.natAdd]; omega)
    | gate r =>
      exfalso
      rw [hok] at hmem
      have hr : r = γ := hγuniq r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩)
      exact hmk (hinj (by rw [hok, hk₀, hr]))
  have hJin : ∀ j ∈ guessInIndices c, ∃ m ∈ (S_guess c).erase k₀,
      c.outputs m = .input (Fin.natAdd 64 j) := by
    intro j hj
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hj
    refine ⟨k, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, ?_, ?_⟩⟩, hk⟩
    · rw [h, hk₀] at hk
      cases hk
    · rw [hk, wuo_input, Fin.val_natAdd]; omega
    · rw [hk, wug_input, Fin.val_natAdd]; omega
  have hJcard : (guessInIndices c).card = 56 := by
    have herase : ((S_guess c).erase k₀).card = 56 := by
      rw [Finset.card_erase_of_mem hk₀S, h57]
    rw [← herase]
    symm
    refine Finset.card_bij (fun k hk => (hSin k hk).choose) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (hSin k hk).choose_spec⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      exact hinj (by rw [(hSin k₁ hk₁).choose_spec, (hSin k₂ hk₂).choose_spec, heq])
    · intro j hj
      obtain ⟨k, hkS, hk⟩ := hJin j hj
      refine ⟨k, hkS, ?_⟩
      have hval := congrArg Fin.val
        (Cslib.Circuits.Wire.input.inj (hk.symm.trans (hSin k hkS).choose_spec))
      simp only [Fin.val_natAdd] at hval
      exact Fin.ext (by omega)
  /- ### Closing argument, given the two mixed gates in order `r₀ < r₁`. -/
  have finish : ∀ r₀ r₁ : Fin c.size, r₀ ∈ G_mix c → r₁ ∈ G_mix c → r₀ < r₁ →
      (∀ k ∈ G_mix c, k = r₀ ∨ k = r₁) → False := by
    intro r₀ r₁ hr₀ hr₁ hr01 hmix_only
    set J := guessInIndices c with hJdef
    obtain ⟨a, haS, hao⟩ := hmix_out r₀ hr₀
    obtain ⟨b, hbS, hbo⟩ := hmix_out r₁ hr₁
    have ha5 : 5 ≤ a.val :=
      hhigh a (fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp haS).2.2)
    have hb5 : 5 ≤ b.val :=
      hhigh b (fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hbS).2.2)
    have hab : a ≠ b := fun h => by
      rw [h, hbo] at hao
      exact absurd (Cslib.Circuits.Wire.gate.inj hao) (ne_of_gt hr01)
    have hk₀a : k₀ ≠ a := fun h => by
      rw [h, hao] at hk₀
      exact hγnm (Cslib.Circuits.Wire.gate.inj hk₀ ▸ hr₀)
    have hk₀b : k₀ ≠ b := fun h => by
      rw [h, hbo] at hk₀
      exact hγnm (Cslib.Circuits.Wire.gate.inj hk₀ ▸ hr₁)
    have tra : ∀ w : u64, W.tr w (.gate r₀) = w.getLsbD a.val := fun w => by
      rw [← hao]
      exact tr_out w a
    have trb : ∀ w : u64, W.tr w (.gate r₁) = w.getLsbD b.val := fun w => by
      rw [← hbo]
      exact tr_out w b
    -- Each digit in `J` copies a high seed bit other than `k₀`, `a`, `b`.
    have hJ : ∀ j ∈ J, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ k₀ ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val := by
      intro j hj
      obtain ⟨-, m, hm⟩ := Finset.mem_filter.mp hj
      refine ⟨m, hhigh m (fun h => ?_), fun h => ?_, fun h => ?_, fun h => ?_,
        fun w => by rw [← tr_guess, ← hm, tr_out]⟩
      · have := (Finset.mem_filter.mp h).2.1
        rw [hm, wuo_input, Fin.val_natAdd] at this
        omega
      · rw [h, hk₀] at hm; cases hm
      · rw [h, hao] at hm; cases hm
      · rw [h, hbo] at hm; cases hm
    /- All-ones forcing: three distinct extra wires rule out `digitWidth rs ≤ 58`, so on any
    seed whose high bits other than `a`, `k₀` are set, no two extra digits are both one. -/
    have kill3 : ∀ x y z : Fin (digitWidth rs), x ∉ J → y ∉ J → z ∉ J → x ≠ y → x ≠ z →
        y ≠ z → ∀ w : u64, (∀ m : Fin 64, 5 ≤ m.val → m ≠ a → m ≠ k₀ → w.getLsbD m.val = true) →
        ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ →
          ¬ (W.digit w e₁ = true ∧ W.digit w e₂ = true) := by
      intro x y z hx hy hz hxy hxz hyz w hw e₁ e₂ he₁ he₂ hne
      rcases hforce2 J hJcard with hD | hF
      · exfalso
        have hz' : z ∉ J := hz
        have hy' : y ∉ insert z J := by
          rw [Finset.mem_insert, not_or]; exact ⟨hyz, hy⟩
        have hx' : x ∉ insert y (insert z J) := by
          rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]; exact ⟨hxy, hxz, hx⟩
        have hle : (insert x (insert y (insert z J))).card ≤ digitWidth rs := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (insert x (insert y (insert z J)))
        rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy',
          Finset.card_insert_of_notMem hz'] at hle
        omega
      · refine hF (W.guess w) (fun j hj => ?_) e₁ e₂ he₁ he₂ hne
        obtain ⟨m, hm5, hmk, hma, -, hm⟩ := hJ j hj
        have : W.digit w j = true := by rw [hm w]; exact hw m hm5 hma hmk
        exact this
    -- The all-high-ones seeds satisfy the hypothesis of `kill3`.
    have B1_hi : ∀ r : Fin 32, ∀ m : Fin 64, 5 ≤ m.val → m ≠ a → m ≠ k₀ →
        (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD m.val = true :=
      fun r m hm _ _ => allOnes_hi _ _ r.isLt hm m.isLt
    /- #### First mixed gate: an extra wire `α₀ ∉ J` with `digit α₀ = w_a ⊕ o_{i₀}`. -/
    obtain ⟨i₀, α₀, hα₀J, h0⟩ : ∃ (i₀ : Fin 64) (α₀ : Fin (digitWidth rs)), α₀ ∉ J ∧
        ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) := by
      obtain ⟨X, P, Q, heq, hP, hQ⟩ := mix_shape r₀ hr₀
      have hwa : ∀ w : u64, w.getLsbD a.val = boolBin X (P w) (Q w) := fun w => by
        rw [← tra w]; exact heq w
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 64, ∀ w : u64, P w = (obs w).getLsbD i₀.val := by
        rcases hP with h | ⟨k, hk, hkG, -⟩
        · exact h
        · exfalso
          rcases hmix_only k hkG with rfl | rfl
          · exact lt_irrefl _ hk
          · exact lt_irrefl _ (hk.trans hr01)
      cases X
      · -- AND: on an all-high-ones seed `o_{i₀}` vanishes but `w_a = 1`.
        exfalso
        obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
        have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [hi₀, hr, allOnes_hi _ _ r.isLt ha5 a.isLt] at h
        simp [boolBin] at h
      · have hwa' : ∀ w : u64, w.getLsbD a.val = ((obs w).getLsbD i₀.val ^^ Q w) := fun w => by
          rw [hwa w, hi₀ w]; rfl
        -- On a seed with all high bits clear, `o_{i₀} = 1` forces `Q = 1`.
        obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i₀ i₀
        have hQ1 : Q (BitVec.ofNat 64 r.val) = true := by
          have h := hwa' (BitVec.ofNat 64 r.val)
          rw [hr, ofNat_hi _ _ r.isLt ha5] at h
          revert h
          generalize Q (BitVec.ofNat 64 r.val) = z
          cases z <;> decide
        rcases hQ with ⟨i', hi'⟩ | ⟨k, hk, hkQ⟩ | ⟨j, hj⟩
        · exfalso
          refine lin_bar a [i₀, i'] [] ha5 (by simp) (by simp) (fun w => ?_)
          rw [hwa' w, hi' w]
          simp
        · exfalso
          rcases hcls_gate k with rfl | hkG
          · rw [hkQ, trγ, ofNat_hi _ _ r.isLt hk₀5] at hQ1
            exact Bool.noConfusion hQ1
          · rcases hmix_only k hkG with rfl | rfl
            · exact lt_irrefl _ hk
            · exact lt_irrefl _ (hk.trans hr01)
        · refine ⟨i₀, j, fun hjJ => ?_, fun w => ?_⟩
          · obtain ⟨m, hm5, -, -, -, hm⟩ := hJ j hjJ
            rw [hj, hm, ofNat_hi _ _ r.isLt hm5] at hQ1
            exact Bool.noConfusion hQ1
          · have h := hwa' w
            rw [hj w] at h
            exact bx2 _ _ _ h
    /- #### Second mixed gate: given two extra wires with high-linear digits, a third extra
    wire `α₁` appears with `digit α₁ = w_b ⊕ o_{i₁}` or `digit α₁ = w_b ⊕ w_a`. -/
    have third : ∀ e₁ e₂ : Fin (digitWidth rs),
        (∃ L H : List (Fin 64), L.length ≤ 1 ∧ (∀ x ∈ H, 5 ≤ x.val ∧ x ≠ b) ∧
          ∀ w : u64, W.digit w e₁ = (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^
            H.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) →
        (∃ L H : List (Fin 64), L.length ≤ 1 ∧ (∀ x ∈ H, 5 ≤ x.val ∧ x ≠ b) ∧
          ∀ w : u64, W.digit w e₂ = (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^
            H.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) →
        ∃ α₁ : Fin (digitWidth rs), α₁ ∉ J ∧ α₁ ≠ e₁ ∧ α₁ ≠ e₂ ∧
          ((∃ i₁ : Fin 64, ∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
            (∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
      intro e₁ e₂ hl₁ hl₂
      obtain ⟨X, P, Q, heq, hP, hQ⟩ := mix_shape r₁ hr₁
      have hwb : ∀ w : u64, w.getLsbD b.val = boolBin X (P w) (Q w) := fun w => by
        rw [← trb w]; exact heq w
      -- `P` is an observation bit or `w_a`.
      have hP' : (∃ i : Fin 64, ∀ w : u64, P w = (obs w).getLsbD i.val) ∨
          (∀ w : u64, P w = w.getLsbD a.val) := by
        rcases hP with h | ⟨k, hk, hkG, hkP⟩
        · exact Or.inl h
        · rcases hmix_only k hkG with rfl | rfl
          · exact Or.inr (fun w => by rw [hkP w, tra])
          · exact absurd hk (lt_irrefl _)
      -- High-linear forms.
      have linP : ∃ L H : List (Fin 64), L.length ≤ 1 ∧ (∀ x ∈ H, 5 ≤ x.val ∧ x ≠ b) ∧
          ∀ w : u64, P w = (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^
            H.foldr (fun x acc => w.getLsbD x.val ^^ acc) false) := by
        rcases hP' with ⟨i, hi⟩ | ha
        · exact ⟨[i], [], by simp, by simp, fun w => by rw [hi w]; simp⟩
        · exact ⟨[], [a], by simp, by simp [ha5, hab], fun w => by rw [ha w]; simp⟩
      have hQ' : (∃ L H : List (Fin 64), L.length ≤ 1 ∧ (∀ x ∈ H, 5 ≤ x.val ∧ x ≠ b) ∧
          ∀ w : u64, Q w = (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^
            H.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) ∨
          (∃ j : Fin (digitWidth rs), j ∉ J ∧ j ≠ e₁ ∧ j ≠ e₂ ∧ ∀ w : u64, Q w = W.digit w j) := by
        rcases hQ with ⟨i, hi⟩ | ⟨k, hk, hkQ⟩ | ⟨j, hj⟩
        · exact Or.inl ⟨[i], [], by simp, by simp, fun w => by rw [hi w]; simp⟩
        · rcases hcls_gate k with rfl | hkG
          · exact Or.inl ⟨[], [k₀], by simp, by simp [hk₀5, hk₀b],
              fun w => by rw [hkQ w, trγ]; simp⟩
          · rcases hmix_only k hkG with rfl | rfl
            · exact Or.inl ⟨[], [a], by simp, by simp [ha5, hab],
                fun w => by rw [hkQ w, tra]; simp⟩
            · exact absurd hk (lt_irrefl _)
        · by_cases hjJ : j ∈ J
          · obtain ⟨m, hm5, -, -, hmb, hm⟩ := hJ j hjJ
            exact Or.inl ⟨[], [m], by simp, by simp [hm5, hmb],
              fun w => by rw [hj w, hm w]; simp⟩
          · by_cases h₁ : j = e₁
            · subst h₁
              obtain ⟨L, H, hL, hH, hLH⟩ := hl₁
              exact Or.inl ⟨L, H, hL, hH, fun w => by rw [hj w, hLH w]⟩
            · by_cases h₂ : j = e₂
              · subst h₂
                obtain ⟨L, H, hL, hH, hLH⟩ := hl₂
                exact Or.inl ⟨L, H, hL, hH, fun w => by rw [hj w, hLH w]⟩
              · exact Or.inr ⟨j, hjJ, h₁, h₂, hj⟩
      obtain ⟨L₁, H₁, hL₁, hH₁, hP₁⟩ := linP
      rcases hQ' with ⟨L₂, H₂, hL₂, hH₂, hQ₂⟩ | ⟨j, hjJ, hj₁, hj₂, hj⟩
      · -- Both arguments high-linear: refuted by the barriers.
        exfalso
        cases X
        · exact and_bar b L₁ H₁ Q hb5 hL₁ hH₁ (fun w => by rw [hwb w, hP₁ w]; rfl)
        · refine lin_bar b (L₁ ++ L₂) (H₁ ++ H₂) hb5 (by simp; omega)
            (fun x hx => (List.mem_append.mp hx).elim (hH₁ x) (hH₂ x)) (fun w => ?_)
          rw [hwb w, hP₁ w, hQ₂ w, os_app, xs_app]
          generalize L₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false = A
          generalize L₂.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false = B
          generalize H₁.foldr (fun x acc => w.getLsbD x.val ^^ acc) false = C
          generalize H₂.foldr (fun x acc => w.getLsbD x.val ^^ acc) false = D
          cases A <;> cases B <;> cases C <;> cases D <;> rfl
      · cases X
        · exfalso
          exact and_bar b L₁ H₁ Q hb5 hL₁ hH₁ (fun w => by rw [hwb w, hP₁ w]; rfl)
        · refine ⟨j, hjJ, hj₁, hj₂, ?_⟩
          have hx : ∀ w : u64, W.digit w j = (w.getLsbD b.val ^^ P w) := fun w => by
            have h := hwb w
            rw [hj w] at h
            exact bx2 _ _ _ h
          rcases hP' with ⟨i, hi⟩ | ha
          · exact Or.inl ⟨i, fun w => by rw [hx w, hi w]⟩
          · exact Or.inr (fun w => by rw [hx w, ha w])
    -- `α₀` is high-linear.
    have linα₀ : ∃ L H : List (Fin 64), L.length ≤ 1 ∧ (∀ x ∈ H, 5 ≤ x.val ∧ x ≠ b) ∧
        ∀ w : u64, W.digit w α₀ = (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^
          H.foldr (fun x acc => w.getLsbD x.val ^^ acc) false) :=
      ⟨[i₀], [a], by simp, by simp [ha5, hab], fun w => by
        rw [h0 w]
        simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
        exact Bool.xor_comm _ _⟩
    -- A third wire of the form `w_b ⊕ o_{i₁}` clashes with `α₀` on an all-high-ones seed.
    have killO : ∀ (α₁ : Fin (digitWidth rs)) (i₁ : Fin 64), α₁ ∉ J → α₁ ≠ α₀ →
        (∀ w : u64, (∀ m : Fin 64, 5 ≤ m.val → m ≠ a → m ≠ k₀ → w.getLsbD m.val = true) →
          ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ →
            ¬ (W.digit w e₁ = true ∧ W.digit w e₂ = true)) →
        (∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) → False := by
      intro α₁ i₁ hα₁J hne hK h1
      obtain ⟨r, hr0, hr1⟩ := hobs.pair_00_B1 i₀ i₁
      refine hK _ (B1_hi r) α₀ α₁ hα₀J hα₁J (Ne.symm hne) ⟨?_, ?_⟩
      · rw [h0, allOnes_hi _ _ r.isLt ha5 a.isLt, hr0]; rfl
      · rw [h1, allOnes_hi _ _ r.isLt hb5 b.isLt, hr1]; rfl
    -- The seed `allOnes ⊕ 2^a` satisfies the hypothesis of `kill3`.
    have Sa_hi : ∀ m : Fin 64, 5 ≤ m.val → m ≠ a → m ≠ k₀ →
        (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD m.val = true :=
      fun m _ hma _ => by rw [flip_ne _ a m hma, ones_bit]
    have Sa_a : (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD a.val = false := by
      rw [flip_eq, ones_bit]; rfl
    have Sa_b : (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD b.val = true := by
      rw [flip_ne _ a b hab.symm, ones_bit]
    have Sa_k : (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD k₀.val = true := by
      rw [flip_ne _ a k₀ hk₀a, ones_bit]
    -- If `digit β = w_{k₀}`, then `β ≠ α₀`, and a third wire gives a contradiction.
    have form1 : ∀ β : Fin (digitWidth rs), β ∉ J →
        (∀ w : u64, W.digit w β = w.getLsbD k₀.val) → False := by
      intro β hβJ hβ
      have hne : α₀ ≠ β := by
        rintro rfl
        obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i₀ i₀
        have h := (h0 (BitVec.ofNat 64 r.val)).symm.trans (hβ (BitVec.ofNat 64 r.val))
        rw [ofNat_hi _ _ r.isLt ha5, ofNat_hi _ _ r.isLt hk₀5, hr] at h
        simp at h
      obtain ⟨α₁, hα₁J, hα₁₀, hα₁β, h1⟩ := third α₀ β linα₀
        ⟨[], [k₀], by simp, by simp [hk₀5, hk₀b], fun w => by rw [hβ w]; simp⟩
      have hK := kill3 α₀ β α₁ hα₀J hβJ hα₁J hne (Ne.symm hα₁₀) (Ne.symm hα₁β)
      rcases h1 with ⟨i₁, h1⟩ | h1
      · exact killO α₁ i₁ hα₁J hα₁₀ hK h1
      · refine hK _ Sa_hi α₁ β hα₁J hβJ hα₁β ⟨?_, ?_⟩
        · rw [h1, Sa_a, Sa_b]; rfl
        · rw [hβ, Sa_k]
    -- If `digit β = w_{k₀} ⊕ w_{m₀}` with `m₀` a copied bit, the same argument applies.
    have form2 : ∀ (β : Fin (digitWidth rs)) (m₀ : Fin 64), β ∉ J → 5 ≤ m₀.val → m₀ ≠ k₀ →
        m₀ ≠ a → m₀ ≠ b →
        (∀ w : u64, W.digit w β = (w.getLsbD k₀.val ^^ w.getLsbD m₀.val)) → False := by
      intro β m₀ hβJ hm5 hmk hma hmb hβ
      have hne : α₀ ≠ β := by
        rintro rfl
        obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i₀ i₀
        have h := (h0 (BitVec.ofNat 64 r.val)).symm.trans (hβ (BitVec.ofNat 64 r.val))
        rw [ofNat_hi _ _ r.isLt ha5, ofNat_hi _ _ r.isLt hk₀5, ofNat_hi _ _ r.isLt hm5, hr] at h
        simp at h
      obtain ⟨α₁, hα₁J, hα₁₀, hα₁β, h1⟩ := third α₀ β linα₀
        ⟨[], [k₀, m₀], by simp, by simp [hk₀5, hk₀b, hm5, hmb], fun w => by rw [hβ w]; simp⟩
      have hK := kill3 α₀ β α₁ hα₀J hβJ hα₁J hne (Ne.symm hα₁₀) (Ne.symm hα₁β)
      rcases h1 with ⟨i₁, h1⟩ | h1
      · exact killO α₁ i₁ hα₁J hα₁₀ hK h1
      · -- The seed `allOnes ⊕ 2^a ⊕ 2^{k₀}`.
        have hS : ∀ m : Fin 64, 5 ≤ m.val → m ≠ a → m ≠ k₀ →
            (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 k₀.val).getLsbD
              m.val = true :=
          fun m h5 hma' hmk' => by rw [flip_ne _ k₀ m hmk', Sa_hi m h5 hma' hmk']
        refine hK _ hS α₁ β hα₁J hβJ hα₁β ⟨?_, ?_⟩
        · rw [h1, flip_ne _ k₀ a hk₀a.symm, flip_ne _ k₀ b hk₀b.symm, Sa_a, Sa_b]; rfl
        · rw [hβ, flip_eq, Sa_k, hS m₀ hm5 hma hmk]; rfl
    -- If `w_{k₀} = digit α₀ ⊕ digit β₂`, then `β₂` is high-linear and a third wire appears.
    have form4c : ∀ β₂ : Fin (digitWidth rs), β₂ ∉ J → α₀ ≠ β₂ →
        (∀ w : u64, w.getLsbD k₀.val = (W.digit w α₀ ^^ W.digit w β₂)) → False := by
      intro β₂ hβJ hne hγ
      have hβ : ∀ w : u64, W.digit w β₂ =
          (w.getLsbD k₀.val ^^ (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)) := fun w => by
        have h := hγ w
        rw [h0 w] at h
        exact bx2 _ _ _ h
      obtain ⟨α₁, hα₁J, hα₁₀, hα₁β, h1⟩ := third α₀ β₂ linα₀
        ⟨[i₀], [k₀, a], by simp, by simp [hk₀5, hk₀b, ha5, hab], fun w => by
          rw [hβ w]
          simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
          generalize w.getLsbD k₀.val = x
          generalize w.getLsbD a.val = y
          generalize (obs w).getLsbD i₀.val = z
          cases x <;> cases y <;> cases z <;> rfl⟩
      have hK := kill3 α₀ β₂ α₁ hα₀J hβJ hα₁J hne (Ne.symm hα₁₀) (Ne.symm hα₁β)
      rcases h1 with ⟨i₁, h1⟩ | h1
      · exact killO α₁ i₁ hα₁J hα₁₀ hK h1
      · have hd1 : W.digit (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val) α₁ = true := by
          rw [h1, Sa_a, Sa_b]; rfl
        have hx := hγ (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val)
        rw [Sa_k] at hx
        cases hd : W.digit (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val) α₀
        · rw [hd] at hx
          exact hK _ Sa_hi α₁ β₂ hα₁J hβJ hα₁β ⟨hd1, by simpa using hx.symm⟩
        · exact hK _ Sa_hi α₁ α₀ hα₁J hα₀J hα₁₀ ⟨hd1, hd⟩
    /- #### The guess gate `γ`: `w_{k₀} = boolBin X (digit p) (digit q)`. -/
    obtain ⟨X, p, q, hγ⟩ := γ_shape
    have hk : ∀ w : u64, w.getLsbD k₀.val = boolBin X (W.digit w p) (W.digit w q) :=
      fun w => by rw [← trγ w]; exact hγ w
    -- One argument in `J`: an `and` dies at `2^{k₀}`; a `xor` is Form 2.
    have oneJ : ∀ β q' : Fin (digitWidth rs), β ∉ J → q' ∈ J →
        (∀ w : u64, w.getLsbD k₀.val = boolBin X (W.digit w β) (W.digit w q')) → False := by
      intro β q' hβJ hq' hk'
      obtain ⟨m₀, hm5, hmk, hma, hmb, hm⟩ := hJ q' hq'
      cases X
      · have h := hk' (BitVec.twoPow 64 k₀.val)
        rw [hm, tp_self, tp_ne k₀ m₀ hmk] at h
        simp [boolBin] at h
      · refine form2 β m₀ hβJ hm5 hmk hma hmb (fun w => ?_)
        have h := hk' w
        rw [hm w] at h
        exact bx1 _ _ _ h
    by_cases hpJ : p ∈ J
    · by_cases hqJ : q ∈ J
      · -- Both arguments copied bits: `2^{k₀}` sees `w_{k₀} = 1` but both digits zero.
        obtain ⟨mp, -, hmpk, -, -, hmp⟩ := hJ p hpJ
        obtain ⟨mq, -, hmqk, -, -, hmq⟩ := hJ q hqJ
        have h := hk (BitVec.twoPow 64 k₀.val)
        rw [hmp, hmq, tp_self, tp_ne k₀ mp hmpk, tp_ne k₀ mq hmqk] at h
        cases X <;> simp [boolBin] at h
      · exact oneJ q p hqJ hpJ (fun w => by rw [hk w, boolBin_comm])
    · by_cases hqJ : q ∈ J
      · exact oneJ p q hpJ hqJ hk
      · by_cases hpq : p = q
        · subst hpq
          cases X
          · -- Form 1: `digit p = w_{k₀}`.
            exact form1 p hpJ (fun w => by rw [hk w]; simp [boolBin])
          · have h := hk (BitVec.twoPow 64 k₀.val)
            rw [tp_self] at h
            simp [boolBin] at h
        · cases X
          · -- Form 3: `w_{k₀} = digit p ∧ digit q`; `α₀` is neither argument (on an
            -- all-high-ones seed with `o_{i₀} = 1` it vanishes while `w_{k₀} = 1`), so the
            -- all-ones seed makes the two arguments both one.
            have hpne : α₀ ≠ p := by
              rintro rfl
              obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i₀ i₀
              have h := hk (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
              rw [h0, allOnes_hi _ _ r.isLt ha5 a.isLt, allOnes_hi _ _ r.isLt hk₀5 k₀.isLt,
                hr] at h
              simp [boolBin] at h
            have hqne : α₀ ≠ q := by
              rintro rfl
              obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i₀ i₀
              have h := hk (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
              rw [h0, allOnes_hi _ _ r.isLt ha5 a.isLt, allOnes_hi _ _ r.isLt hk₀5 k₀.isLt,
                hr] at h
              simp [boolBin] at h
            have hK := kill3 α₀ p q hα₀J hpJ hqJ hpne hqne hpq
            have h := hk (BitVec.allOnes 64)
            rw [ones_bit] at h
            have h' : W.digit (BitVec.allOnes 64) p = true ∧
                W.digit (BitVec.allOnes 64) q = true := by
              simpa [boolBin] using h.symm
            exact hK _ (fun m _ _ _ => ones_bit m) p q hpJ hqJ hpq h'
          · -- Form 4: `w_{k₀} = digit p ⊕ digit q`.
            have hk' : ∀ w : u64, w.getLsbD k₀.val = (W.digit w p ^^ W.digit w q) := hk
            by_cases hpne : α₀ = p
            · subst hpne
              exact form4c q hqJ hpq hk'
            · by_cases hqne : α₀ = q
              · subst hqne
                exact form4c p hpJ (Ne.symm hpq) (fun w => by rw [hk' w, Bool.xor_comm])
              · -- Three extra wires; an all-high-ones seed with `o_{i₀} = 0` makes `α₀` one
                -- and one of the two arguments one.
                have hK := kill3 α₀ p q hα₀J hpJ hqJ hpne hqne hpq
                obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
                have hd0 : W.digit (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) α₀ = true := by
                  rw [h0, allOnes_hi _ _ r.isLt ha5 a.isLt, hr]; rfl
                have h := hk' (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
                rw [allOnes_hi _ _ r.isLt hk₀5 k₀.isLt] at h
                cases hdp : W.digit (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) p
                · rw [hdp] at h
                  exact hK _ (B1_hi r) α₀ q hα₀J hqJ hqne ⟨hd0, by simpa using h.symm⟩
                · exact hK _ (B1_hi r) α₀ p hα₀J hpJ hpne ⟨hd0, hdp⟩
  obtain ⟨x, y, hxy, hG⟩ := Finset.card_eq_two.mp hGm2
  have hxG : x ∈ G_mix c := by rw [hG]; simp
  have hyG : y ∈ G_mix c := by rw [hG]; simp
  have honly : ∀ k ∈ G_mix c, k = x ∨ k = y := by
    intro k hk
    rw [hG] at hk
    simpa using hk
  rcases lt_or_gt_of_ne hxy with h | h
  · exact finish x y hxG hyG h honly
  · exact finish y x hyG hxG h (fun k hk => (honly k hk).symm)
-- [END_PROOF]