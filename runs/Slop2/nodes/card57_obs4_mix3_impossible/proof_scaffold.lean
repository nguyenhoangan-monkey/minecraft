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
theorem card57_obs4_mix3_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobs4 : (S_obs c).card = 4) (h57 : (S_guess c).card = 57) (hmix3 : (S_mix c).card = 3)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False :=
by
  classical
  /- ### Bit-level facts about `2^k`, small numbers, and the 64 test seeds. -/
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
  /- The GF(2) inner product with a two-bit mask picks out the XOR of those two bits. -/
  have dot2 : ∀ (i₁ i₂ : Fin 64) (v : u64),
      gf2InnerProduct (BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val) v =
        (v.getLsbD i₁.val ^^ v.getLsbD i₂.val) := by
    intro i₁ i₂ v
    rw [gf2Dot_xor, gf2Dot_unit, gf2Dot_unit]
  /- A two-bit mask has Hamming weight at most two. -/
  have wt2 : ∀ i₁ i₂ : Fin 64,
      (Finset.univ.filter (fun t : Fin 64 =>
        (BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val).getLsbD t.val = true)).card ≤ 2 := by
    intro i₁ i₂
    calc _ ≤ ({i₁, i₂} : Finset (Fin 64)).card := by
          apply Finset.card_le_card
          intro t ht
          rw [Finset.mem_filter, BitVec.getLsbD_xor] at ht
          rw [Finset.mem_insert, Finset.mem_singleton]
          by_contra hne
          rw [not_or] at hne
          rw [tp_ne i₁ t hne.1, tp_ne i₂ t hne.2] at ht
          exact Bool.noConfusion ht.2
      _ ≤ 2 := Finset.card_le_two
  /- ### Observation barriers for a high seed bit `b ≥ 5`. -/
  -- (AND) `w_b` is not `o_i ∧ Y`: on some all-high-ones seed, `o_i` is clear.
  have and_bar : ∀ (i b : Fin 64) (Y : u64 → Bool), 5 ≤ b.val →
      ¬ ∀ w : u64, w.getLsbD b.val = ((obs w).getLsbD i.val && Y w) := by
    intro i b Y hb h
    obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
    have h1 := h (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
    rw [hr, Bool.false_and, allOnes_hi _ _ r.isLt hb b.isLt] at h1
    exact Bool.noConfusion h1
  -- (XOR2) `w_b` is not `o_{i₁} ⊕ o_{i₂}`: this is a weight-≤3 relation refuted by `lin_indep`.
  have xor2_bar : ∀ i₁ i₂ b : Fin 64, 5 ≤ b.val →
      ¬ ∀ w : u64, w.getLsbD b.val = ((obs w).getLsbD i₁.val ^^ (obs w).getLsbD i₂.val) := by
    intro i₁ i₂ b hb h
    have hrel : ∀ r : Fin 64,
        (gf2InnerProduct (BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 i₂.val) (obs (seed64 r)) ^^
          false ^^ (true && decide (32 ≤ r.val))) = false := by
      intro r
      rw [dot2, ← h (seed64 r), seed_hi r b.val hb b.isLt]
      simp
    have hw := wt2 i₁ i₂
    have := (hobs.lin_indep _ false true (by simp only [Bool.toNat_false, Bool.toNat_true]; omega)
      hrel).2.2
    exact Bool.noConfusion this
  -- (XB) `o_i` is not `w_b ⊕ w_m` for `m ≠ b`.
  have xb_bar : ∀ i b m : Fin 64, 5 ≤ b.val → m ≠ b →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD b.val ^^ w.getLsbD m.val) := by
    intro i b m hb hmb h
    by_cases hm : 5 ≤ m.val
    · obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i i
      have h1 := h (BitVec.ofNat 64 r.val)
      rw [hr, ofNat_hi _ _ r.isLt hb, ofNat_hi _ _ r.isLt hm] at h1
      exact Bool.noConfusion h1
    · apply xor2_bar i m b hb
      intro w
      rw [h w, hobs.low_lt5 w m.val (by omega)]
      cases w.getLsbD b.val <;> cases w.getLsbD m.val <;> rfl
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
  /- A gate using some input is an `xor`/`and` of two earlier wires; its support is the
  union of theirs and it evaluates as `boolBin` of their values. -/
  have gate_cases : ∀ r : Fin c.size, wireUsesObs c (.gate r) →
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
    obtain ⟨t, ht, -⟩ := hr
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
  /- ### One mixed gate forces an extra guess wire outside `J`. -/
  have bx1 : ∀ x y z : Bool, x = (y ^^ z) → y = (x ^^ z) := by decide
  have bx2 : ∀ x y z : Bool, x = (y ^^ z) → z = (x ^^ y) := by decide
  have boolBin_comm : ∀ isXor x y : Bool, boolBin isXor x y = boolBin isXor y x := by
    intro isXor x y
    cases isXor <;> simp [boolBin, Bool.xor_comm, Bool.and_comm]
  /- Core Boolean case analysis. Seed bit `w_b` (`b ≥ 5`) is `boolBin isXor (f w) (g w)`,
  where `f` is an observation bit or (only when `A` holds) the seed bit `w_a`, and `g` is
  of the same kind or a guess digit. Every combination is refuted except
  `w_b = o_i ⊕ digit` and (when `A`) `w_b = w_a ⊕ digit`, and then the digit cannot be one
  of the digits in `J` that copy a single seed bit `w_m` with `m ≠ b`. -/
  have core : ∀ (b a : Fin 64) (A : Prop) (isXor : Bool) (f g : u64 → Bool)
      (J : Finset (Fin (digitWidth rs))), 5 ≤ b.val → a ≠ b →
      (∀ j ∈ J, ∃ m : Fin 64, m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) →
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (A ∧ ∀ w : u64, f w = w.getLsbD a.val)) →
      (((∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
        (A ∧ ∀ w : u64, g w = w.getLsbD a.val)) ∨
        ∃ j : Fin (digitWidth rs), ∀ w : u64, g w = W.digit w j) →
      (∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) →
      ∃ α : Fin (digitWidth rs), α ∉ J ∧
        ((∃ i : Fin 64, ∀ w : u64, W.digit w α = (w.getLsbD b.val ^^ (obs w).getLsbD i.val)) ∨
          (A ∧ ∀ w : u64, W.digit w α = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    intro b a A isXor f g J hb hab hJ hf hg heval
    -- Evaluating at `2^b` sees `w_b = 1` and `w_a = 0`.
    have hb1 := tp_self b
    have ha0 := tp_ne b a hab
    rcases hf with ⟨i, hi⟩ | ⟨hA, hfa⟩
    · cases isXor
      · exact (and_bar i b g hb (fun w => by rw [heval w, hi w]; rfl)).elim
      · rcases hg with (⟨i', hi'⟩ | ⟨-, hga⟩) | ⟨j, hj⟩
        · exact (xor2_bar i i' b hb (fun w => by rw [heval w, hi w, hi' w]; rfl)).elim
        · refine (xb_bar i b a hb hab (fun w => ?_)).elim
          have h := heval w
          rw [hi w, hga w] at h
          exact bx1 _ _ _ h
        · refine ⟨j, fun hjJ => ?_, Or.inl ⟨i, fun w => ?_⟩⟩
          · obtain ⟨m, hmb, hm⟩ := hJ j hjJ
            refine xb_bar i b m hb hmb (fun w => ?_)
            have h := heval w
            rw [hi w, hj w, hm w] at h
            exact bx1 _ _ _ h
          · have h := heval w
            rw [hi w, hj w] at h
            exact bx2 _ _ _ h
    · rcases hg with (⟨i', hi'⟩ | ⟨-, hga⟩) | ⟨j, hj⟩
      · cases isXor
        · have h := heval (BitVec.twoPow 64 b.val)
          rw [hfa, hb1, ha0] at h
          exact Bool.noConfusion h
        · refine (xb_bar i' b a hb hab (fun w => ?_)).elim
          have h := heval w
          rw [hfa w, hi' w] at h
          rw [bx2 _ _ _ h]
      · have h := heval (BitVec.twoPow 64 b.val)
        rw [hfa, hga, hb1, ha0] at h
        cases isXor <;> exact Bool.noConfusion h
      · cases isXor
        · have h := heval (BitVec.twoPow 64 b.val)
          rw [hfa, hb1, ha0] at h
          exact Bool.noConfusion h
        · refine ⟨j, fun hjJ => ?_, Or.inr ⟨hA, fun w => ?_⟩⟩
          · obtain ⟨m, hmb, hm⟩ := hJ j hjJ
            have h := heval (BitVec.twoPow 64 b.val)
            rw [hfa, hj, hm, hb1, ha0, tp_ne b m hmb] at h
            exact Bool.noConfusion h
          · have h := heval w
            rw [hfa w, hj w] at h
            exact bx2 _ _ _ h
  /- The extraction for a mixed gate `r` with high output bit `b`, given that every earlier
  gate evaluates to an observation bit or (when `A`) to the seed bit `w_a`. -/
  have extract : ∀ (r : Fin c.size) (b a : Fin 64) (A : Prop), r ∈ G_mix c → 5 ≤ b.val →
      a ≠ b → c.outputs b = .gate r →
      (∀ k : Fin c.size, k < r →
        (∃ i : Fin 64, ∀ w : u64, W.tr w (.gate k) = (obs w).getLsbD i.val) ∨
          (A ∧ ∀ w : u64, W.tr w (.gate k) = w.getLsbD a.val)) →
      ∀ J : Finset (Fin (digitWidth rs)),
      (∀ j ∈ J, ∃ m : Fin 64, m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) →
      ∃ α : Fin (digitWidth rs), α ∉ J ∧
        ((∃ i : Fin 64, ∀ w : u64, W.digit w α = (w.getLsbD b.val ^^ (obs w).getLsbD i.val)) ∨
          (A ∧ ∀ w : u64, W.digit w α = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    intro r b a A hr hb hab hob hprev J hJ
    have hmix := (Finset.mem_filter.mp hr).2
    obtain ⟨isXor, v, v', hv, hv', hsupp, heval⟩ := gate_cases r hmix.1
    have heval' : ∀ w : u64, w.getLsbD b.val = boolBin isXor (W.tr w v) (W.tr w v') := by
      intro w
      rw [← tr_out w b, hob]
      exact heval w
    -- Each argument is an observation bit, `w_a` (when `A`), or a guess input.
    have classify : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, u = .gate k → k < r) →
        ((∃ i : Fin 64, ∀ w : u64, W.tr w u = (obs w).getLsbD i.val) ∨
          (A ∧ ∀ w : u64, W.tr w u = w.getLsbD a.val)) ∨
        ∃ j : Fin (digitWidth rs), u = .input (Fin.natAdd 64 j) := by
      intro u hu
      cases u with
      | input ι =>
        by_cases hι : ι.val < 64
        · exact Or.inl (Or.inl ⟨⟨ι.val, hι⟩, fun w => tr_obs w ⟨ι.val, hι⟩⟩)
        · refine Or.inr ⟨⟨ι.val - 64, by omega⟩, ?_⟩
          congr 1
          exact Fin.ext (by simp [Fin.natAdd]; omega)
      | gate k => exact Or.inl (hprev k (hu k rfl))
    rcases classify v hv with hNv | ⟨j, rfl⟩
    · rcases classify v' hv' with hNv' | ⟨j', rfl⟩
      · exact core b a A isXor (fun w => W.tr w v) (fun w => W.tr w v') J hb hab hJ hNv
          (Or.inl hNv') heval'
      · exact core b a A isXor (fun w => W.tr w v)
          (fun w => W.tr w (.input (Fin.natAdd 64 j'))) J hb hab hJ hNv
          (Or.inr ⟨j', fun w => tr_guess w j'⟩) heval'
    · rcases classify v' hv' with hNv' | ⟨j', rfl⟩
      · exact core b a A isXor (fun w => W.tr w v')
          (fun w => W.tr w (.input (Fin.natAdd 64 j))) J hb hab hJ hNv'
          (Or.inr ⟨j, fun w => tr_guess w j⟩) (fun w => by rw [heval' w, boolBin_comm])
      · exfalso
        obtain ⟨t, ht, hlt⟩ := hmix.1
        rw [hsupp, Finset.mem_union, Cslib.Circuits.Program.wireSupport_input,
          Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton,
          Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hlt
  /- ### Rigid topology: three gates, all mixed, every gate a mixed output. -/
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
  have hmixLe : (S_mix c).card ≤ (G_mix c).card := by
    have hsub : (S_mix c).image c.outputs ⊆
        (G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r, hr⟩ := mix_gate k hk
      have hmem := (Finset.mem_filter.mp hk).2
      rw [hr] at hmem
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, hr.symm⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)] at hcard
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
  have hsize3 : c.size = 3 := by omega
  have hGguess0 : (G_guess c).card = 0 := by omega
  have hGmix_all : ∀ r : Fin c.size, r ∈ G_mix c := by
    have huniv : G_mix c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    intro r
    rw [huniv]
    exact Finset.mem_univ r
  have honto : ∀ r : Fin c.size, ∃ x ∈ S_mix c, c.outputs x = .gate r := by
    let T := (S_mix c).image c.outputs
    let Gs : Finset (Cslib.Circuits.Wire (64 + digitWidth rs) c.size) :=
      (Finset.univ : Finset (Fin c.size)).image
        (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs))
    have hsub : T ⊆ Gs := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r, hr⟩ := mix_gate k hk
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
    have hT : T.card = (S_mix c).card := Finset.card_image_of_injective _ hinj
    have hG : Gs.card = c.size := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h),
        Finset.card_univ, Fintype.card_fin]
    have heq : T = Gs := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro r
    have hr : Cslib.Circuits.Wire.gate r ∈ T := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    exact Finset.mem_image.mp hr
  /- The output classes are disjoint. -/
  have mix_not_obs : ∀ k ∈ S_mix c, k ∉ S_obs c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk').2.2 (Finset.mem_filter.mp hk).2.2
  have guess_not_obs : ∀ k ∈ S_guess c, k ∉ S_obs c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  have guess_not_mix : ∀ k ∈ S_guess c, k ∉ S_mix c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  /- ### The unique low bit `l₀` that is not an obs-only output. -/
  have hL5 : ∀ k : Fin 64, k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hcard5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by decide
  have hsd : (({0, 1, 2, 3, 4} : Finset (Fin 64)) \ S_obs c).card = 1 := by
    rw [Finset.card_sdiff_of_subset hobsSub, hcard5, hobs4]
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hsd
  have hl₀mem : l₀ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) \ S_obs c := by
    rw [hl₀]
    exact Finset.mem_singleton_self _
  have hl₀5 : l₀.val < 5 := (hL5 l₀).mp (Finset.mem_sdiff.mp hl₀mem).1
  have hcls : ∀ k : Fin 64, k ∉ S_obs c → k = l₀ ∨ 5 ≤ k.val := by
    intro k hk
    by_cases h5 : k.val < 5
    · left
      have hk' : k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) \ S_obs c :=
        Finset.mem_sdiff.mpr ⟨(hL5 k).mpr h5, hk⟩
      rw [hl₀] at hk'
      exact Finset.mem_singleton.mp hk'
    · right
      omega
  /- ### The guess inputs copied to outputs: `J = guessInIndices c`, `|J| = 57`. -/
  have hSin : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
      c.outputs k = .input (Fin.natAdd 64 j) := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, wuo_input, wug_input] at hmem
      refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
      congr 1
      exact Fin.ext (by simp [Fin.natAdd]; omega)
    | gate r =>
      rw [hok] at hmem
      have hr : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩
      rw [Finset.card_eq_zero.mp hGguess0] at hr
      exact absurd hr (Finset.notMem_empty r)
  have hJin : ∀ j ∈ guessInIndices c, ∃ m ∈ S_guess c,
      c.outputs m = .input (Fin.natAdd 64 j) := by
    intro j hj
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hj
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, ?_⟩, hk⟩
    · rw [hk, wuo_input, Fin.val_natAdd]; omega
    · rw [hk, wug_input, Fin.val_natAdd]; omega
  have hJcard : (guessInIndices c).card = 57 := by
    rw [← h57]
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
  -- Each digit in `J` copies a guess-only seed bit.
  have hJ : ∀ j ∈ guessInIndices c, ∃ m ∈ S_guess c,
      ∀ w : u64, W.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hm⟩ := hJin j hj
    exact ⟨m, hmS, fun w => by rw [← tr_guess, ← hm, tr_out]⟩
  /- ### Closing argument, given the two high mixed gates `ra`, `rb`. -/
  have bx3 : ∀ d x y : Bool, (d ^^ x) = (d ^^ y) → (((x ^^ y) ^^ false) ^^ (false && d)) = false := by
    decide
  have finish : ∀ (ra rb : Fin c.size) (a b : Fin 64), 5 ≤ a.val → 5 ≤ b.val → a ≠ b →
      a ∈ S_mix c → b ∈ S_mix c → c.outputs a = .gate ra → c.outputs b = .gate rb →
      (∀ k : Fin c.size, k < ra →
        ∃ i : Fin 64, ∀ w : u64, W.tr w (.gate k) = (obs w).getLsbD i.val) →
      (∀ k : Fin c.size, k < rb →
        (∃ i : Fin 64, ∀ w : u64, W.tr w (.gate k) = (obs w).getLsbD i.val) ∨
          (True ∧ ∀ w : u64, W.tr w (.gate k) = w.getLsbD a.val)) → False := by
    intro ra rb a b ha hb hab haS hbS hoa hob hpa hpb
    have hJm : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, m ∈ S_guess c ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val := by
      intro j hj
      obtain ⟨m, hmS, hm⟩ := hJ j hj
      refine ⟨m, hmS, fun h => ?_, fun h => ?_, hm⟩
      · exact guess_not_mix m hmS (h ▸ haS)
      · exact guess_not_mix m hmS (h ▸ hbS)
    -- First gate: an extra wire `α₀ ∉ J` with `digit α₀ = w_a ⊕ o_{i₀}`.
    obtain ⟨α₀, hα₀, h0⟩ := extract ra a b False (hGmix_all ra) ha hab.symm hoa
      (fun k hk => Or.inl (hpa k hk)) (guessInIndices c)
      (fun j hj => by
        obtain ⟨m, -, hma, -, hm⟩ := hJm j hj
        exact ⟨m, hma, hm⟩)
    obtain ⟨i₀, h0⟩ := h0.resolve_right (fun h => h.1)
    -- Second gate: an extra wire `α₁ ∉ J`.
    obtain ⟨α₁, hα₁, h1⟩ := extract rb b a True (hGmix_all rb) hb hab hob hpb (guessInIndices c)
      (fun j hj => by
        obtain ⟨m, -, -, hmb, hm⟩ := hJm j hj
        exact ⟨m, hmb, hm⟩)
    rcases hforce1 (guessInIndices c) hJcard with hD | hF
    · -- Only one wire fits outside `J`, so `α₀ = α₁`.
      have hαeq : α₀ = α₁ := by
        by_contra hne
        have hα₀ins : α₀ ∉ insert α₁ (guessInIndices c) := by
          rw [Finset.mem_insert, not_or]
          exact ⟨hne, hα₀⟩
        have hle : (insert α₀ (insert α₁ (guessInIndices c))).card ≤ digitWidth rs := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (insert α₀ (insert α₁ (guessInIndices c)))
        rw [Finset.card_insert_of_notMem hα₀ins, Finset.card_insert_of_notMem hα₁] at hle
        omega
      subst hαeq
      rcases h1 with ⟨i₁, h1⟩ | ⟨-, h1⟩
      · by_cases hi : i₀ = i₁
        · subst hi
          have e := (h0 (BitVec.twoPow 64 a.val)).symm.trans (h1 (BitVec.twoPow 64 a.val))
          rw [tp_self a, tp_ne a b hab.symm] at e
          revert e
          cases (obs (BitVec.twoPow 64 a.val)).getLsbD i₀.val <;> decide
        · -- `o_{i₀} ⊕ o_{i₁}` vanishes on the 64 test seeds: a weight-2 relation.
          have hrel : ∀ r : Fin 64,
              (gf2InnerProduct (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val)
                (obs (seed64 r)) ^^ false ^^ (false && decide (32 ≤ r.val))) = false := by
            intro r
            have e := (h0 (seed64 r)).symm.trans (h1 (seed64 r))
            rw [seed_hi r a.val ha a.isLt, seed_hi r b.val hb b.isLt] at e
            rw [dot2]
            exact bx3 _ _ _ e
          have hw := wt2 i₀ i₁
          have hmask := (hobs.lin_indep _ false false
            (by simp only [Bool.toNat_false]; omega) hrel).1
          have hbit := congrArg (fun v : u64 => v.getLsbD i₀.val) hmask
          have h0bit : BitVec.getLsbD (0 : u64) i₀.val = false := BitVec.getLsbD_zero
          simp only [BitVec.getLsbD_xor, tp_self i₀, tp_ne i₁ i₀ hi, h0bit] at hbit
          exact Bool.noConfusion hbit
      · -- `o_{i₀} = w_b`, impossible on a seed with all high bits clear.
        obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i₀ i₀
        have e := (h0 (BitVec.ofNat 64 r.val)).symm.trans (h1 (BitVec.ofNat 64 r.val))
        rw [hr, ofNat_hi _ _ r.isLt ha, ofNat_hi _ _ r.isLt hb] at e
        exact Bool.noConfusion e
    · -- All-ones forcing: a seed making every digit of `J` one but `digit α₀` also one.
      obtain ⟨w, hwl, hwhi, hxor⟩ : ∃ w : u64, w.getLsbD l₀.val = true ∧
          (∀ m : Fin 64, 5 ≤ m.val → m ≠ a → w.getLsbD m.val = true) ∧
          (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) = true := by
        by_cases hi : i₀ = l₀
        · rw [hi]
          have hla : l₀ ≠ a := fun h => by rw [h] at hl₀5; omega
          have hl : (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD l₀.val = true := by
            rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, tp_ne a l₀ hla,
              decide_eq_true l₀.isLt]
            rfl
          refine ⟨BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val, hl, fun m _ hma => ?_, ?_⟩
          · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, tp_ne a m hma,
              decide_eq_true m.isLt]
            rfl
          · rw [hobs.low_lt5 _ _ hl₀5, hl, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes,
              tp_self a, decide_eq_true a.isLt]
            rfl
        · obtain ⟨r, hr0, hr1⟩ := hobs.pair_01_B1 i₀ l₀ hi
          refine ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, ?_,
            fun m hm _ => allOnes_hi _ _ r.isLt hm m.isLt, ?_⟩
          · rw [← hobs.low_lt5 _ _ hl₀5]
            exact hr1
          · rw [allOnes_hi _ _ r.isLt ha a.isLt, hr0]
            rfl
      have hall : ∀ j ∈ guessInIndices c, digitBits rs (W.guess w) j = true := by
        intro j hj
        obtain ⟨m, hmS, hma, -, hm⟩ := hJm j hj
        have hd : W.digit w j = true := by
          rw [hm w]
          rcases hcls m (guess_not_obs m hmS) with rfl | h5
          · exact hwl
          · exact hwhi m h5 hma
        exact hd
      have hfalse := hF (W.guess w) hall α₀ hα₀
      have h0w := h0 w
      rw [hxor] at h0w
      have hd : W.digit w α₀ = digitBits rs (W.guess w) α₀ := rfl
      rw [hd, hfalse] at h0w
      exact Bool.noConfusion h0w
  /- ### Choosing the two high mixed gates. -/
  choose x hxS hxo using honto
  have hx_tr : ∀ (r : Fin c.size) (w : u64), W.tr w (.gate r) = w.getLsbD (x r).val := by
    intro r w
    rw [← hxo r, tr_out]
  have hx_inj : ∀ r r' : Fin c.size, x r = x r' → r = r' := by
    intro r r' h
    apply Cslib.Circuits.Wire.gate.inj
    rw [← hxo r, ← hxo r', h]
  have hhigh : ∀ r : Fin c.size, x r ≠ l₀ → 5 ≤ (x r).val :=
    fun r h => (hcls _ (mix_not_obs _ (hxS r))).resolve_left h
  -- The gate whose output is `l₀` evaluates to `w_{l₀} = o_{l₀}`.
  have hlow_tr : ∀ r : Fin c.size, x r = l₀ →
      ∃ i : Fin 64, ∀ w : u64, W.tr w (.gate r) = (obs w).getLsbD i.val :=
    fun r h => ⟨l₀, fun w => by rw [hx_tr, h, hobs.low_lt5 w _ hl₀5]⟩
  have hBitA : ∀ r : Fin c.size, ∀ w : u64, W.tr w (.gate r) = w.getLsbD (x r).val := hx_tr
  obtain ⟨g0, hg0⟩ : ∃ g : Fin c.size, g.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : Fin c.size, g.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : Fin c.size, g.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hne : ∀ r r' : Fin c.size, r.val ≠ r'.val → x r ≠ x r' :=
    fun r r' h hx => h (congrArg Fin.val (hx_inj r r' hx))
  have hlt : ∀ k r : Fin c.size, k < r → k.val < r.val := fun k r h => h
  by_cases h0 : x g0 = l₀
  · have h1 : x g1 ≠ l₀ := fun h => hne g1 g0 (by omega) (h.trans h0.symm)
    have h2 : x g2 ≠ l₀ := fun h => hne g2 g0 (by omega) (h.trans h0.symm)
    refine finish g1 g2 (x g1) (x g2) (hhigh _ h1) (hhigh _ h2) (hne g1 g2 (by omega))
      (hxS g1) (hxS g2) (hxo g1) (hxo g2) ?_ ?_
    · intro k hk
      have hk0 : k = g0 := Fin.ext (by have := hlt k g1 hk; omega)
      rw [hk0]
      exact hlow_tr g0 h0
    · intro k hk
      have hk01 : k = g0 ∨ k = g1 := by
        have := hlt k g2 hk
        rcases Nat.lt_or_ge k.val 1 with h | h
        · exact Or.inl (Fin.ext (by omega))
        · exact Or.inr (Fin.ext (by omega))
      rcases hk01 with rfl | rfl
      · exact Or.inl (hlow_tr k h0)
      · exact Or.inr ⟨trivial, hBitA k⟩
  · by_cases h1 : x g1 = l₀
    · have h2 : x g2 ≠ l₀ := fun h => hne g2 g1 (by omega) (h.trans h1.symm)
      refine finish g0 g2 (x g0) (x g2) (hhigh _ h0) (hhigh _ h2) (hne g0 g2 (by omega))
        (hxS g0) (hxS g2) (hxo g0) (hxo g2) ?_ ?_
      · intro k hk
        have := hlt k g0 hk
        omega
      · intro k hk
        have hk01 : k = g0 ∨ k = g1 := by
          have := hlt k g2 hk
          rcases Nat.lt_or_ge k.val 1 with h | h
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Fin.ext (by omega))
        rcases hk01 with rfl | rfl
        · exact Or.inr ⟨trivial, hBitA k⟩
        · exact Or.inl (hlow_tr k h1)
    · refine finish g0 g1 (x g0) (x g1) (hhigh _ h0) (hhigh _ h1) (hne g0 g1 (by omega))
        (hxS g0) (hxS g1) (hxo g0) (hxo g1) ?_ ?_
      · intro k hk
        have := hlt k g0 hk
        omega
      · intro k hk
        have hk0 : k = g0 := Fin.ext (by have := hlt k g1 hk; omega)
        rw [hk0]
        exact Or.inr ⟨trivial, hBitA g0⟩
-- [END_PROOF]