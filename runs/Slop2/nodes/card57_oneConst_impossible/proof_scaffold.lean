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
theorem card57_oneConst_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGc1 : (G_const c).card = 1)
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
  have h0bit : ∀ k : ℕ, BitVec.getLsbD (0 : u64) k = false := fun _ => BitVec.getLsbD_zero
  have dz : ∀ x : u64, gf2InnerProduct (0 : u64) x = false := fun x => gf2Dot_zero x
  /- ### Hamming weights of observation masks. -/
  have wt0 : (Finset.univ.filter (fun t : Fin 64 => (0 : u64).getLsbD t.val = true)).card ≤ 1 := by
    calc _ = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ht
          rw [h0bit] at ht
          exact Bool.noConfusion ht
      _ ≤ 1 := by omega
  have wt1 : ∀ i : Fin 64,
      (Finset.univ.filter (fun t : Fin 64 => (BitVec.twoPow 64 i.val).getLsbD t.val = true)).card
        ≤ 1 := by
    intro i
    calc _ ≤ ({i} : Finset (Fin 64)).card := by
          apply Finset.card_le_card
          intro t ht
          rw [Finset.mem_filter] at ht
          rw [Finset.mem_singleton]
          by_contra hne
          rw [tp_ne i t hne] at ht
          exact Bool.noConfusion ht.2
      _ = 1 := Finset.card_singleton i
  -- The weight of a sum of masks is at most the sum of the weights.
  have wt_xor : ∀ M M' : u64,
      (Finset.univ.filter (fun t : Fin 64 => (M ^^^ M').getLsbD t.val = true)).card ≤
        (Finset.univ.filter (fun t : Fin 64 => M.getLsbD t.val = true)).card +
        (Finset.univ.filter (fun t : Fin 64 => M'.getLsbD t.val = true)).card := by
    intro M M'
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro t ht
    rw [Finset.mem_filter, BitVec.getLsbD_xor] at ht
    by_contra hn
    rw [Finset.mem_union, not_or] at hn
    have h1 : M.getLsbD t.val = false := by simpa using hn.1
    have h2 : M'.getLsbD t.val = false := by simpa using hn.2
    rw [h1, h2] at ht
    exact Bool.noConfusion ht.2
  /- ### Boolean bookkeeping. -/
  have toNat_le1 : ∀ x : Bool, x.toNat ≤ 1 := by decide
  have bx2 : ∀ x y z : Bool, x = (y ^^ z) → z = (x ^^ y) := by decide
  have bx_comm : ∀ x y : Bool, (x ^^ y) = (y ^^ x ^^ false) := by decide
  have boolBin_true : ∀ x y : Bool, boolBin true x y = (x ^^ y) := fun _ _ => rfl
  have boolBin_false : ∀ x y : Bool, boolBin false x y = (x && y) := fun _ _ => rfl
  have boolBin_comm : ∀ isXor x y : Bool, boolBin isXor x y = boolBin isXor y x := by
    intro isXor x y
    cases isXor <;> simp [boolBin, Bool.xor_comm, Bool.and_comm]
  have brel : ∀ p p' d d' e e' t : Bool,
      t = ((p ^^ (e && t) ^^ d) ^^ (p' ^^ (e' && t) ^^ d')) →
        ((p ^^ p') ^^ (d ^^ d') ^^ (!(e ^^ e') && t)) = false := by decide
  have bfin : ∀ p p' d d' : Bool, false = (p ^^ p') → (d ^^ d') = false →
      true = ((p ^^ false ^^ d) ^^ (p' ^^ false ^^ d')) → False := by decide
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
  /- ### Topology: three gates, two mixed, the rest constant. -/
  have wuo_input : ∀ idx : Fin (64 + digitWidth rs),
      wireUsesObs c (.input idx) ↔ idx.val < 64 := by
    intro idx
    simp [wireUsesObs, Cslib.Circuits.Program.wireSupport_input]
  have wug_input : ∀ idx : Fin (64 + digitWidth rs),
      wireUsesGuess c (.input idx) ↔ 64 ≤ idx.val := by
    intro idx
    simp [wireUsesGuess, Cslib.Circuits.Program.wireSupport_input]
  -- A mixed output reads both kinds of input, so it is a mixed gate.
  have hmixsub : (S_mix c).image c.outputs ⊆
      (G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, wuo_input, wug_input] at hmem
      omega
    | gate r =>
      rw [hok] at hmem
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩
  have hSimg : ((S_mix c).image c.outputs).card = (S_mix c).card :=
    Finset.card_image_of_injective _ hinj
  have hGimg : ((G_mix c).image
      (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs))).card = (G_mix c).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)
  have hmixLe : (S_mix c).card ≤ (G_mix c).card := by
    have hcard := Finset.card_le_card hmixsub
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
  have hGmix2 : (G_mix c).card = 2 := by omega
  have hGobs0 : (G_obs c).card = 0 := by omega
  have hGguess0 : (G_guess c).card = 0 := by omega
  -- Every mixed gate is the output of some mixed output bit.
  have honto : ∀ r ∈ G_mix c, ∃ x ∈ S_mix c, c.outputs x = .gate r := by
    have heq := Finset.eq_of_subset_of_card_le hmixsub (by omega)
    intro r hr
    have hr' : Cslib.Circuits.Wire.gate r ∈ (S_mix c).image c.outputs := by
      rw [heq]
      exact Finset.mem_image_of_mem _ hr
    exact Finset.mem_image.mp hr'
  -- A gate that is not mixed has empty support (there are no obs-only or guess-only gates).
  have nonmix_empty : ∀ k : Fin c.size, k ∉ G_mix c →
      c.program.wireSupport (.gate k) = ∅ := by
    intro k hk
    by_contra hne
    obtain ⟨t, ht⟩ := Finset.ne_empty_iff_nonempty.mp hne
    by_cases hlt : t.val < 64
    · by_cases hg : wireUsesGuess c (.gate k)
      · exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨t, ht, hlt⟩, hg⟩)
      · have hk' : k ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨t, ht, hlt⟩, hg⟩
        rw [Finset.card_eq_zero.mp hGobs0] at hk'
        exact Finset.notMem_empty k hk'
    · by_cases ho : wireUsesObs c (.gate k)
      · exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ho, ⟨t, ht, by omega⟩⟩)
      · have hk' : k ∈ G_guess c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, ho, ⟨t, ht, by omega⟩⟩
        rw [Finset.card_eq_zero.mp hGguess0] at hk'
        exact Finset.notMem_empty k hk'
  -- ... and therefore evaluates to a constant.
  have nonmix_const : ∀ k : Fin c.size, k ∉ G_mix c →
      ∃ d : Bool, ∀ w : u64, W.tr w (.gate k) = d := by
    intro k hk
    refine ⟨W.tr 0 (.gate k), fun w => ?_⟩
    exact Cslib.Circuits.Program.trace_congr _ _ _ _ _ (fun t ht => by
      rw [nonmix_empty k hk] at ht
      exact absurd ht (Finset.notMem_empty t))
  /- ### Output classes. -/
  have mix_not_obs : ∀ k ∈ S_mix c, k ∉ S_obs c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk').2.2 (Finset.mem_filter.mp hk).2.2
  have guess_not_obs : ∀ k ∈ S_guess c, k ∉ S_obs c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  have guess_not_mix : ∀ k ∈ S_guess c, k ∉ S_mix c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  have hL5 : ∀ k : Fin 64, k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have high_of_not_obs : ∀ k : Fin 64, k ∉ S_obs c → 5 ≤ k.val := by
    intro k hk
    rw [hobsEq, hL5] at hk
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
  /- ### Main argument for the two mixed gates `r₀ < r₁`. -/
  have main : ∀ r₀ r₁ : Fin c.size, r₀ < r₁ → G_mix c = {r₀, r₁} → False := by
    intro r₀ r₁ hlt hG
    have hr₀ : r₀ ∈ G_mix c := by rw [hG]; exact Finset.mem_insert_self _ _
    have hr₁ : r₁ ∈ G_mix c := by
      rw [hG]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨a, haS, hoa⟩ := honto r₀ hr₀
    obtain ⟨b, hbS, hob⟩ := honto r₁ hr₁
    have hab : a ≠ b := by
      intro h
      rw [h] at hoa
      exact (ne_of_lt hlt) (Cslib.Circuits.Wire.gate.inj (hoa.symm.trans hob))
    have ha5 := high_of_not_obs a (mix_not_obs a haS)
    have hb5 := high_of_not_obs b (mix_not_obs b hbS)
    have tr_a : ∀ w : u64, W.tr w (.gate r₀) = w.getLsbD a.val := fun w => by
      rw [← hoa, tr_out]
    have tr_b : ∀ w : u64, W.tr w (.gate r₁) = w.getLsbD b.val := fun w => by
      rw [← hob, tr_out]
    have hJm : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val := by
      intro j hj
      obtain ⟨m, hmS, hm⟩ := hJ j hj
      refine ⟨m, high_of_not_obs m (guess_not_obs m hmS), fun h => ?_, fun h => ?_, hm⟩
      · exact guess_not_mix m hmS (h ▸ haS)
      · exact guess_not_mix m hmS (h ▸ hbS)
    /- #### The first mixed gate `r₀` reads one obs input and one guess input. -/
    have before0 : ∀ k : Fin c.size, k < r₀ → k ∉ G_mix c := by
      intro k hk hkG
      rw [hG, Finset.mem_insert, Finset.mem_singleton] at hkG
      rcases hkG with h | h
      · rw [h] at hk; exact lt_irrefl _ hk
      · rw [h] at hk; exact lt_asymm hk hlt
    have hm0 := (Finset.mem_filter.mp hr₀).2
    obtain ⟨isXor₀, x, y, hx, hy, hsupp₀, hev₀⟩ := gate_cases r₀ hm0.1
    have cls0 : ∀ z : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k, z = .gate k → k < r₀) →
        (∃ i : Fin 64, z = .input (Fin.castAdd (digitWidth rs) i) ∧
            ∀ t ∈ c.program.wireSupport z, t.val < 64) ∨
        (∃ j : Fin (digitWidth rs), z = .input (Fin.natAdd 64 j) ∧
            ∀ t ∈ c.program.wireSupport z, 64 ≤ t.val) ∨
        (∀ t ∈ c.program.wireSupport z, False) := by
      intro z hz
      cases z with
      | input ι =>
        by_cases hι : ι.val < 64
        · refine Or.inl ⟨⟨ι.val, hι⟩, congrArg Cslib.Circuits.Wire.input (Fin.ext rfl),
            fun t ht => ?_⟩
          rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
          rw [ht]; exact hι
        · refine Or.inr (Or.inl ⟨⟨ι.val - 64, by omega⟩,
            congrArg Cslib.Circuits.Wire.input (Fin.ext (by simp [Fin.natAdd]; omega)),
            fun t ht => ?_⟩)
          rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
          rw [ht]; omega
      | gate k =>
        refine Or.inr (Or.inr fun t ht => ?_)
        rw [nonmix_empty k (before0 k (hz k rfl))] at ht
        exact Finset.notMem_empty t ht
    have hxy : ∃ (i₀ : Fin 64) (α₀ : Fin (digitWidth rs)), ∀ w : u64,
        w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀) := by
      have hev : ∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.tr w x) (W.tr w y) :=
        fun w => by rw [← tr_a w]; exact hev₀ w
      obtain ⟨⟨t, ht, htlt⟩, ⟨t', ht', htge⟩⟩ := hm0
      rw [hsupp₀, Finset.mem_union] at ht ht'
      rcases cls0 x hx with ⟨i, hxi, hxs⟩ | ⟨j, hxj, hxs⟩ | hxs <;>
        rcases cls0 y hy with ⟨i', hyi, hys⟩ | ⟨j', hyj, hys⟩ | hys
      · exfalso
        rcases ht' with h | h
        · have := hxs t' h; omega
        · have := hys t' h; omega
      · exact ⟨i, j', fun w => by rw [hev w, hxi, hyj, tr_obs, tr_guess]⟩
      · exfalso
        rcases ht' with h | h
        · have := hxs t' h; omega
        · exact hys t' h
      · exact ⟨i', j, fun w => by rw [hev w, hxj, hyi, tr_obs, tr_guess, boolBin_comm]⟩
      · exfalso
        rcases ht with h | h
        · have := hxs t h; omega
        · have := hys t h; omega
      · exfalso
        rcases ht with h | h
        · have := hxs t h; omega
        · exact hys t h
      · exfalso
        rcases ht' with h | h
        · exact hxs t' h
        · have := hys t' h; omega
      · exfalso
        rcases ht with h | h
        · exact hxs t h
        · have := hys t h; omega
      · exfalso
        rcases ht with h | h
        · exact hxs t h
        · exact hys t h
    obtain ⟨i₀, α₀, h0⟩ := hxy
    -- `w_a = o_{i₀} ∧ digit` fails on an all-high-ones seed with `o_{i₀} = 0`.
    have hX0 : isXor₀ = true := by
      cases isXor₀
      · exfalso
        obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
        have h1 := h0 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [allOnes_hi _ _ r.isLt ha5 a.isLt, boolBin_false, hr] at h1
        exact Bool.noConfusion h1
      · rfl
    have hα : ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) := by
      intro w
      have h := h0 w
      rw [hX0, boolBin_true] at h
      exact bx2 _ _ _ h
    -- `α₀ ∉ J`: otherwise `o_{i₀} = w_a ⊕ w_m`, false on a seed with all high bits clear.
    have hαJ : α₀ ∉ guessInIndices c := by
      intro hmem
      obtain ⟨m, hm5, -, -, hm⟩ := hJm α₀ hmem
      obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i₀ i₀
      have h := hα (BitVec.ofNat 64 r.val)
      rw [hm, ofNat_hi _ _ r.isLt hm5, ofNat_hi _ _ r.isLt ha5, hr] at h
      exact Bool.noConfusion h
    /- #### `hforce1`: every digit index lies in `J` or equals `α₀`. -/
    have hcover : ∀ j : Fin (digitWidth rs), j ∈ guessInIndices c ∨ j = α₀ := by
      rcases hforce1 (guessInIndices c) hJcard with hD | hF
      · have hle := Finset.card_le_univ (insert α₀ (guessInIndices c))
        rw [Finset.card_insert_of_notMem hαJ, hJcard, Fintype.card_fin] at hle
        have hins : insert α₀ (guessInIndices c) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem hαJ, hJcard, Fintype.card_fin]
          omega
        intro j
        have hj : j ∈ insert α₀ (guessInIndices c) := by rw [hins]; exact Finset.mem_univ j
        rcases Finset.mem_insert.mp hj with h | h
        · exact Or.inr h
        · exact Or.inl h
      · exfalso
        obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
        have hall : ∀ j ∈ guessInIndices c,
            digitBits rs (W.guess (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)) j = true := by
          intro j hj
          obtain ⟨m, hm5, -, -, hm⟩ := hJm j hj
          have h := hm (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [allOnes_hi _ _ r.isLt hm5 m.isLt] at h
          exact h
        have hf := hF _ hall α₀ hαJ
        have h := hα (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [allOnes_hi _ _ r.isLt ha5 a.isLt, hr] at h
        have hd : W.digit (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) α₀ =
            digitBits rs (W.guess (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)) α₀ := rfl
        rw [hd, hf] at h
        exact Bool.noConfusion h
    /- #### The second mixed gate `r₁`. Each argument is affine in (obs bits, high seed bits
    other than `b`, a constant) with at most one obs bit, and is either refutable as an
    `AND` factor of `w_b` or identically `true`. -/
    have hm1 := (Finset.mem_filter.mp hr₁).2
    obtain ⟨isXor₁, u, v, hu, hv, -, hev₁⟩ := gate_cases r₁ hm1.1
    have hevb : ∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (W.tr w u) (W.tr w v) :=
      fun w => by rw [← tr_b w]; exact hev₁ w
    have argcls : ∀ z : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k, z = .gate k → k < r₁) →
        (∃ (M : u64) (s : u64 → Bool) (d e : Bool),
          (Finset.univ.filter (fun t : Fin 64 => M.getLsbD t.val = true)).card ≤ 1 ∧
          (∀ r : Fin 64, s (seed64 r) = (e && decide (32 ≤ r.val))) ∧
          s (BitVec.twoPow 64 b.val) = false ∧
          ∀ w : u64, W.tr w z = (gf2InnerProduct M (obs w) ^^ s w ^^ d)) ∧
        ((∃ w : u64, w.getLsbD b.val = true ∧ W.tr w z = false) ∨
          ∀ w : u64, W.tr w z = true) := by
      intro z hz
      cases z with
      | input ι =>
        by_cases hι : ι.val < 64
        · obtain ⟨i, rfl⟩ : ∃ i : Fin 64, ι = Fin.castAdd (digitWidth rs) i :=
            ⟨⟨ι.val, hι⟩, Fin.ext rfl⟩
          refine ⟨⟨BitVec.twoPow 64 i.val, fun _ => false, false, false, wt1 i,
            fun r => rfl, rfl, fun w => ?_⟩, Or.inl ?_⟩
          · rw [tr_obs, gf2Dot_unit]; simp
          · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
            exact ⟨_, allOnes_hi _ _ r.isLt hb5 b.isLt, (tr_obs _ i).trans hr⟩
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j :=
            ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
          rcases hcover j with hj | rfl
          · obtain ⟨m, hm5, -, hmb, hm⟩ := hJm j hj
            refine ⟨⟨0, fun w => w.getLsbD m.val, false, true, wt0, fun r => ?_,
              tp_ne b m hmb, fun w => ?_⟩, Or.inl ⟨BitVec.twoPow 64 b.val, tp_self b, ?_⟩⟩
            · show (seed64 r).getLsbD m.val = _
              rw [seed_hi r m.val hm5 m.isLt]; simp
            · rw [tr_guess, hm, dz]; simp
            · rw [tr_guess, hm, tp_ne b m hmb]
          · refine ⟨⟨BitVec.twoPow 64 i₀.val, fun w => w.getLsbD a.val, false, true, wt1 i₀,
              fun r => ?_, tp_ne b a hab, fun w => ?_⟩, Or.inl ?_⟩
            · show (seed64 r).getLsbD a.val = _
              rw [seed_hi r a.val ha5 a.isLt]; simp
            · rw [tr_guess, hα, gf2Dot_unit]; exact bx_comm _ _
            · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i₀ i₀
              refine ⟨_, allOnes_hi _ _ r.isLt hb5 b.isLt, ?_⟩
              rw [tr_guess, hα, allOnes_hi _ _ r.isLt ha5 a.isLt, hr]; rfl
      | gate k =>
        have hkl := hz k rfl
        by_cases hkG : k ∈ G_mix c
        · have hk0 : k = r₀ := by
            rw [hG, Finset.mem_insert, Finset.mem_singleton] at hkG
            rcases hkG with h | h
            · exact h
            · rw [h] at hkl; exact absurd hkl (lt_irrefl r₁)
          rw [hk0]
          refine ⟨⟨0, fun w => w.getLsbD a.val, false, true, wt0, fun r => ?_,
            tp_ne b a hab, fun w => ?_⟩, Or.inl ⟨BitVec.twoPow 64 b.val, tp_self b, ?_⟩⟩
          · show (seed64 r).getLsbD a.val = _
            rw [seed_hi r a.val ha5 a.isLt]; simp
          · rw [tr_a, dz]; simp
          · rw [tr_a, tp_ne b a hab]
        · obtain ⟨d, hd⟩ := nonmix_const k hkG
          refine ⟨⟨0, fun _ => false, d, false, wt0, fun r => rfl, rfl, fun w => ?_⟩, ?_⟩
          · rw [hd w, dz]; cases d <;> rfl
          · cases d
            · exact Or.inl ⟨BitVec.twoPow 64 b.val, tp_self b, hd _⟩
            · exact Or.inr hd
    obtain ⟨⟨M, s, d, e, hwM, hsu, hs2u, hfu⟩, hku⟩ := argcls u hu
    obtain ⟨⟨M', s', d', e', hwM', hsv, hs2v, hfv⟩, hkv⟩ := argcls v hv
    cases isXor₁
    · -- `AND`: a refutable factor gives `1 = 0`; two always-true factors make `w_b` constant.
      rcases hku with ⟨w, hwb, hwu⟩ | hut
      · have h := hevb w
        rw [hwb, boolBin_false, hwu] at h
        exact Bool.noConfusion h
      · rcases hkv with ⟨w, hwb, hwv⟩ | hvt
        · have h := hevb w
          rw [hwb, boolBin_false, hwv, Bool.and_false] at h
          exact Bool.noConfusion h
        · have h := hevb 0
          rw [h0bit, boolBin_false, hut, hvt] at h
          exact Bool.noConfusion h
    · -- `XOR`: `w_b` is affine with at most two obs bits; `lin_indep` and `w = 2^b` refute it.
      have hrel : ∀ r : Fin 64,
          (gf2InnerProduct (M ^^^ M') (obs (seed64 r)) ^^ (d ^^ d') ^^
            (!(e ^^ e') && decide (32 ≤ r.val))) = false := by
        intro r
        have h := hevb (seed64 r)
        rw [seed_hi r b.val hb5 b.isLt, boolBin_true, hfu, hfv, hsu r, hsv r] at h
        rw [gf2Dot_xor]
        exact brel _ _ _ _ _ _ _ h
      have hwt : (Finset.univ.filter (fun t : Fin 64 => (M ^^^ M').getLsbD t.val = true)).card +
          (d ^^ d').toNat + (!(e ^^ e')).toNat ≤ 6 := by
        have := wt_xor M M'
        have := toNat_le1 (d ^^ d')
        have := toNat_le1 (!(e ^^ e'))
        omega
      obtain ⟨hM, hd, -⟩ := hobs.lin_indep (M ^^^ M') (d ^^ d') (!(e ^^ e')) hwt hrel
      have hdot := gf2Dot_xor M M' (obs (BitVec.twoPow 64 b.val))
      rw [hM, dz] at hdot
      have h := hevb (BitVec.twoPow 64 b.val)
      rw [tp_self b, boolBin_true, hfu, hfv, hs2u, hs2v] at h
      exact bfin _ _ _ _ hdot hd h
  obtain ⟨p, q, hpq, hGpq⟩ := Finset.card_eq_two.mp hGmix2
  rcases lt_or_gt_of_ne hpq with h | h
  · exact main p q h hGpq
  · exact main q p h (by rw [hGpq, Finset.pair_comm])
-- [END_PROOF]