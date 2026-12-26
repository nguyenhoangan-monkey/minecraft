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
theorem card57_oneGuess_nonOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGg1 : (G_guess c).card = 1)
    (hnoOut : ∀ r ∈ G_guess c, ∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate r)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False :=
by
  classical
  /- ### Bit-level facts about `2^k`, small numbers, and all-high-ones seeds. -/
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
  have boolBin_comm : ∀ isXor x y : Bool, boolBin isXor x y = boolBin isXor y x := by
    intro isXor x y
    cases isXor <;> simp [boolBin, Bool.xor_comm, Bool.and_comm]
  have bb_true : ∀ x y : Bool, boolBin true x y = (x ^^ y) := by
    intro x y
    simp [boolBin]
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
  -- Every input index is an observation bit or a guess digit.
  have input_split : ∀ ι : Fin (64 + digitWidth rs),
      (∃ i : Fin 64, ι = Fin.castAdd (digitWidth rs) i) ∨
        (∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j) := by
    intro ι
    by_cases h : ι.val < 64
    · exact Or.inl ⟨⟨ι.val, h⟩, Fin.ext (by simp)⟩
    · exact Or.inr ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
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
  /- A gate reading some input is an `xor`/`and` of two earlier wires; its support is the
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
  /- ### Rigid topology: `G_const = G_obs = ∅`, `G_guess = {γ}`, `G_mix = {r₀, r₁}`. -/
  have wuo_input : ∀ idx : Fin (64 + digitWidth rs),
      wireUsesObs c (.input idx) ↔ idx.val < 64 := by
    intro idx
    simp [wireUsesObs, Cslib.Circuits.Program.wireSupport_input]
  have wug_input : ∀ idx : Fin (64 + digitWidth rs),
      wireUsesGuess c (.input idx) ↔ 64 ≤ idx.val := by
    intro idx
    simp [wireUsesGuess, Cslib.Circuits.Program.wireSupport_input]
  -- A mixed output reads both kinds of input, so it is a mixed gate.
  have hmixSub : (S_mix c).image c.outputs ⊆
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
  have hcardS : ((S_mix c).image c.outputs).card = (S_mix c).card :=
    Finset.card_image_of_injective _ hinj
  have hcardG : ((G_mix c).image
      (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs))).card = (G_mix c).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)
  have hmixLe : (S_mix c).card ≤ (G_mix c).card := by
    have := Finset.card_le_card hmixSub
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
  obtain ⟨γ, hγ⟩ := Finset.card_eq_one.mp hGg1
  -- Every gate is `γ` or mixed.
  have gate_cls : ∀ k : Fin c.size, k = γ ∨ k ∈ G_mix c := by
    intro k
    by_cases ho : wireUsesObs c (.gate k) <;> by_cases hg : wireUsesGuess c (.gate k)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hg⟩)
    · have hk : k ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hg⟩
      rw [hGo0] at hk
      exact absurd hk (Finset.notMem_empty _)
    · have hk : k ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hg⟩
      rw [hγ] at hk
      exact Or.inl (Finset.mem_singleton.mp hk)
    · have hk : k ∈ G_const c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hg⟩
      rw [hGc0] at hk
      exact absurd hk (Finset.notMem_empty _)
  -- Every mixed gate is the output of a mixed output bit.
  have honto : ∀ r ∈ G_mix c, ∃ x ∈ S_mix c, c.outputs x = .gate r := by
    have heq := Finset.eq_of_subset_of_card_le hmixSub (by omega)
    intro r hr
    have hr' : Cslib.Circuits.Wire.gate r ∈ (S_mix c).image c.outputs := by
      rw [heq]
      exact Finset.mem_image_of_mem _ hr
    exact Finset.mem_image.mp hr'
  /- ### Output classes. -/
  have hL5 : ∀ k : Fin 64, k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hhigh : ∀ k : Fin 64, k ∉ S_obs c → 5 ≤ k.val := by
    intro k hk
    by_contra h5
    apply hk
    rw [hobsEq, hL5]
    omega
  have mix_not_obs : ∀ k ∈ S_mix c, k ∉ S_obs c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk').2.2 (Finset.mem_filter.mp hk).2.2
  have guess_not_obs : ∀ k ∈ S_guess c, k ∉ S_obs c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  have guess_not_mix : ∀ k ∈ S_guess c, k ∉ S_mix c := by
    intro k hk hk'
    exact (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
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
      exact absurd hok (hnoOut r hr k)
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
  /- ### The guess-only gate `γ` is `boolBin` of two guess digits. -/
  have hγG : γ ∈ G_guess c := by rw [hγ]; exact Finset.mem_singleton_self γ
  have hγno : ¬ wireUsesObs c (.gate γ) := (Finset.mem_filter.mp hγG).2.1
  obtain ⟨xγ, vγ, vγ', hvγ, hvγ', hsuppγ, hevγ⟩ := gate_cases γ
    (by obtain ⟨t, ht, -⟩ := (Finset.mem_filter.mp hγG).2.2; exact ⟨t, ht⟩)
  have guess_arg : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, u = .gate k → k < γ) →
      c.program.wireSupport u ⊆ c.program.wireSupport (.gate γ) →
      ∃ j : Fin (digitWidth rs), ∀ w : u64, W.tr w u = W.digit w j := by
    intro u hu hsub
    cases u with
    | input ι =>
      rcases input_split ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exfalso
        apply hγno
        refine ⟨Fin.castAdd (digitWidth rs) i, hsub ?_, by simp⟩
        rw [Cslib.Circuits.Program.wireSupport_input]
        exact Finset.mem_singleton_self _
      · exact ⟨j, fun w => tr_guess w j⟩
    | gate k =>
      exfalso
      rcases gate_cls k with hk | hk
      · exact lt_irrefl _ (hk ▸ hu k rfl)
      · obtain ⟨t, ht, hlt⟩ := (Finset.mem_filter.mp hk).2.1
        exact hγno ⟨t, hsub ht, hlt⟩
  obtain ⟨p, hp⟩ := guess_arg vγ hvγ (by rw [hsuppγ]; exact Finset.subset_union_left)
  obtain ⟨q, hq⟩ := guess_arg vγ' hvγ' (by rw [hsuppγ]; exact Finset.subset_union_right)
  have hΓ : ∀ w : u64, W.tr w (.gate γ) = boolBin xγ (W.digit w p) (W.digit w q) := by
    intro w
    rw [hevγ w, hp w, hq w]
  /- Guess-side wires (guess inputs and `γ`) read no observation bit. -/
  have noObs : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      ((∃ j : Fin (digitWidth rs), u = .input (Fin.natAdd 64 j)) ∨ u = .gate γ) →
      ∀ t ∈ c.program.wireSupport u, ¬ t.val < 64 := by
    rintro u (⟨j, rfl⟩ | rfl) t ht hlt
    · rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
      subst ht
      simp at hlt
    · exact hγno ⟨t, ht, hlt⟩
  have gs_of : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      ((∃ j : Fin (digitWidth rs), u = .input (Fin.natAdd 64 j)) ∨ u = .gate γ) →
      ((∃ j : Fin (digitWidth rs), ∀ w : u64, W.tr w u = W.digit w j) ∨
        (∀ w : u64, W.tr w u = boolBin xγ (W.digit w p) (W.digit w q))) := by
    rintro u (⟨j, rfl⟩ | rfl)
    · exact Or.inl ⟨j, fun w => tr_guess w j⟩
    · exact Or.inr hΓ
  /- ### Main argument, given the two mixed gates in order `r₀ < r₁`. -/
  have main : ∀ r₀ r₁ : Fin c.size, r₀ < r₁ → G_mix c = {r₀, r₁} → False := by
    intro r₀ r₁ hlt hGm
    have hr₀ : r₀ ∈ G_mix c := by rw [hGm]; simp
    have hr₁ : r₁ ∈ G_mix c := by rw [hGm]; simp
    obtain ⟨a, haS, hoa⟩ := honto r₀ hr₀
    obtain ⟨b, hbS, hob⟩ := honto r₁ hr₁
    have hab : a ≠ b := by
      intro h
      subst h
      rw [hoa] at hob
      exact (ne_of_lt hlt) (Cslib.Circuits.Wire.gate.inj hob)
    have ha5 : 5 ≤ a.val := hhigh a (mix_not_obs a haS)
    have hb5 : 5 ≤ b.val := hhigh b (mix_not_obs b hbS)
    have hJm : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val := by
      intro j hj
      obtain ⟨m, hmS, hm⟩ := hJ j hj
      refine ⟨m, hhigh m (guess_not_obs m hmS), fun h => ?_, fun h => ?_, hm⟩
      · exact guess_not_mix m hmS (h ▸ haS)
      · exact guess_not_mix m hmS (h ▸ hbS)
    -- Arguments of a gate `r ≤ r₁`: inputs, `γ`, or `r₀` (only when `r₀ < r`).
    have arg_cls : ∀ (r : Fin c.size) (u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
        r ≤ r₁ → (∀ k : Fin c.size, u = .gate k → k < r) →
        (∃ i : Fin 64, u = .input (Fin.castAdd (digitWidth rs) i)) ∨
          (∃ j : Fin (digitWidth rs), u = .input (Fin.natAdd 64 j)) ∨ u = .gate γ ∨
          (u = .gate r₀ ∧ r₀ < r) := by
      intro r u hr hu
      cases u with
      | input ι =>
        rcases input_split ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr (Or.inl ⟨j, rfl⟩)
      | gate k =>
        have hk := hu k rfl
        rcases gate_cls k with hkγ | hkm
        · exact Or.inr (Or.inr (Or.inl (hkγ ▸ rfl)))
        · rw [hGm, Finset.mem_insert, Finset.mem_singleton] at hkm
          rcases hkm with hk0 | hk1
          · exact Or.inr (Or.inr (Or.inr ⟨hk0 ▸ rfl, hk0 ▸ hk⟩))
          · exact absurd (lt_of_lt_of_le (hk1 ▸ hk) hr) (lt_irrefl _)
    /- First mixed gate: `w_a = boolBin x₀ o_{i₀} G` with `G` an obs bit or guess-side. -/
    have hmix0 := (Finset.mem_filter.mp hr₀).2
    obtain ⟨x0, v0, v0', hv0, hv0', hsupp0, hev0⟩ := gate_cases r₀
      (by obtain ⟨t, ht, -⟩ := hmix0.1; exact ⟨t, ht⟩)
    have hA0 : ∀ w : u64, w.getLsbD a.val = boolBin x0 (W.tr w v0) (W.tr w v0') := by
      intro w
      rw [← tr_out w a, hoa]
      exact hev0 w
    have kind0 : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, u = .gate k → k < r₀) →
        (∃ i : Fin 64, u = .input (Fin.castAdd (digitWidth rs) i)) ∨
          ((∃ j : Fin (digitWidth rs), u = .input (Fin.natAdd 64 j)) ∨ u = .gate γ) := by
      intro u hu
      rcases arg_cls r₀ u (le_of_lt hlt) hu with h | h | h | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd h (lt_irrefl _)
    obtain ⟨i0, x0', G, h0, hG⟩ : ∃ (i0 : Fin 64) (x0' : Bool) (G : u64 → Bool),
        (∀ w : u64, w.getLsbD a.val = boolBin x0' ((obs w).getLsbD i0.val) (G w)) ∧
        ((∃ i' : Fin 64, ∀ w : u64, G w = (obs w).getLsbD i'.val) ∨
          ((∃ j : Fin (digitWidth rs), ∀ w : u64, G w = W.digit w j) ∨
            (∀ w : u64, G w = boolBin xγ (W.digit w p) (W.digit w q)))) := by
      rcases kind0 v0 hv0 with ⟨i, rfl⟩ | hv0g
      · refine ⟨i, x0, fun w => W.tr w v0', fun w => by rw [hA0 w, tr_obs], ?_⟩
        rcases kind0 v0' hv0' with ⟨i', rfl⟩ | hv0g'
        · exact Or.inl ⟨i', fun w => tr_obs w i'⟩
        · exact Or.inr (gs_of v0' hv0g')
      · rcases kind0 v0' hv0' with ⟨i, rfl⟩ | hv0g'
        · exact ⟨i, x0, fun w => W.tr w v0, fun w => by rw [hA0 w, tr_obs, boolBin_comm],
            Or.inr (gs_of v0 hv0g)⟩
        · exfalso
          obtain ⟨t, ht, hlt⟩ := hmix0.1
          rw [hsupp0, Finset.mem_union] at ht
          rcases ht with ht | ht
          · exact noObs v0 hv0g t ht hlt
          · exact noObs v0' hv0g' t ht hlt
    /- On all-high-ones seeds `w_a = 1`; this forces `r₀` to be an `xor` with a
    guess-side partner. -/
    have hx0 : x0' = true := by
      cases x0'
      · exfalso
        obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i0 i0
        have h := h0 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [allOnes_hi _ _ r.isLt ha5 a.isLt, hr] at h
        simp [boolBin] at h
      · rfl
    subst hx0
    have hGS : (∃ j : Fin (digitWidth rs), ∀ w : u64, G w = W.digit w j) ∨
        (∀ w : u64, G w = boolBin xγ (W.digit w p) (W.digit w q)) := by
      rcases hG with ⟨i', hi'⟩ | h
      · exfalso
        obtain ⟨r, hr, hr'⟩ := hobs.pair_00_B1 i0 i'
        have h := h0 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [allOnes_hi _ _ r.isLt ha5 a.isLt, hr, hi', hr'] at h
        simp [boolBin] at h
      · exact h
    have h0' : ∀ w : u64, w.getLsbD a.val = ((obs w).getLsbD i0.val ^^ G w) := by
      intro w
      rw [h0 w, bb_true]
    rcases hforce1 (guessInIndices c) hJcard with hD | hF
    · /- ### Small width: at most one digit outside `J`; test on `T = B₀ ∪ {2^b}`. -/
      have uniq : ∀ e e' : Fin (digitWidth rs), e ∉ guessInIndices c →
          e' ∉ guessInIndices c → e = e' := by
        intro e e' he he'
        by_contra hne
        have hins : e ∉ insert e' (guessInIndices c) := by
          rw [Finset.mem_insert, not_or]
          exact ⟨hne, he⟩
        have hle : (insert e (insert e' (guessInIndices c))).card ≤ digitWidth rs := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (insert e (insert e' (guessInIndices c)))
        rw [Finset.card_insert_of_notMem hins, Finset.card_insert_of_notMem he', hJcard] at hle
        omega
      obtain ⟨T, hT0, hTb, hTlow⟩ : ∃ T : u64 → Prop,
          (∀ r : Fin 32, T (BitVec.ofNat 64 r.val)) ∧ T (BitVec.twoPow 64 b.val) ∧
          ∀ w : u64, T w → ∀ k : Fin 64, 5 ≤ k.val → k ≠ b → w.getLsbD k.val = false := by
        refine ⟨fun w => (∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨
          w = BitVec.twoPow 64 b.val, fun r => Or.inl ⟨r, rfl⟩, Or.inr rfl, ?_⟩
        rintro w (⟨r, rfl⟩ | rfl) k hk hkb
        · exact ofNat_hi _ _ r.isLt hk
        · exact tp_ne b k hkb
      have hJT : ∀ j ∈ guessInIndices c, ∀ w : u64, T w → W.digit w j = false := by
        intro j hj w hw
        obtain ⟨m, hm5, -, hmb, hm⟩ := hJm j hj
        rw [hm]
        exact hTlow w hw m hm5 hmb
      have haT : ∀ w : u64, T w → w.getLsbD a.val = false :=
        fun w hw => hTlow w hw a ha5 hab
      -- Every digit is `0` or a common `V` on `T`.
      obtain ⟨V, hV⟩ : ∃ V : u64 → Bool, ∀ e : Fin (digitWidth rs),
          (∀ w : u64, T w → W.digit w e = false) ∨ (∀ w : u64, T w → W.digit w e = V w) := by
        by_cases hex : ∃ α, α ∉ guessInIndices c
        · obtain ⟨α, hα⟩ := hex
          refine ⟨fun w => W.digit w α, fun e => ?_⟩
          by_cases he : e ∈ guessInIndices c
          · exact Or.inl (hJT e he)
          · right
            intro w _
            rw [uniq e α he hα]
        · refine ⟨fun _ => false, fun e => Or.inl (hJT e ?_)⟩
          by_contra he
          exact hex ⟨e, he⟩
      -- The class "`0` or `V` on `T`" is closed under `boolBin`.
      have CV_bin : ∀ (x : Bool) (F F' H : u64 → Bool),
          ((∀ w : u64, T w → F w = false) ∨ (∀ w : u64, T w → F w = V w)) →
          ((∀ w : u64, T w → F' w = false) ∨ (∀ w : u64, T w → F' w = V w)) →
          (∀ w : u64, H w = boolBin x (F w) (F' w)) →
          ((∀ w : u64, T w → H w = false) ∨ (∀ w : u64, T w → H w = V w)) := by
        intro x F F' H hF hF' hH
        cases x <;> rcases hF with hF | hF <;> rcases hF' with hF' | hF' <;>
          first
          | (left; intro w hw; simp [hH w, boolBin, hF w hw, hF' w hw]; done)
          | (right; intro w hw; simp [hH w, boolBin, hF w hw, hF' w hw]; done)
      have GS_CV : ∀ F : u64 → Bool,
          ((∃ j : Fin (digitWidth rs), ∀ w : u64, F w = W.digit w j) ∨
            (∀ w : u64, F w = boolBin xγ (W.digit w p) (W.digit w q))) →
          ((∀ w : u64, T w → F w = false) ∨ (∀ w : u64, T w → F w = V w)) := by
        rintro F (⟨j, hj⟩ | hg)
        · rcases hV j with h | h
          · exact Or.inl (fun w hw => (hj w).trans (h w hw))
          · exact Or.inr (fun w hw => (hj w).trans (h w hw))
        · exact CV_bin xγ (fun w => W.digit w p) (fun w => W.digit w q) F (hV p) (hV q) hg
      have bx : ∀ x y : Bool, false = (x ^^ y) → y = x := by decide
      have hGT : ∀ w : u64, T w → G w = (obs w).getLsbD i0.val := by
        intro w hw
        have h := h0' w
        rw [haT w hw] at h
        exact bx _ _ h
      have hVo : ∀ w : u64, T w → V w = (obs w).getLsbD i0.val := by
        rcases GS_CV G hGS with hz | hv
        · exfalso
          obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i0 i0
          have h := (hGT _ (hT0 r)).symm.trans (hz _ (hT0 r))
          rw [hr] at h
          exact Bool.noConfusion h
        · intro w hw
          rw [← hv w hw, hGT w hw]
      -- Every argument of `r₁` is `0` or an observation bit on `T`.
      have atom_of : ∀ F : u64 → Bool,
          ((∃ i : Fin 64, ∀ w : u64, F w = (obs w).getLsbD i.val) ∨
            ((∃ j : Fin (digitWidth rs), ∀ w : u64, F w = W.digit w j) ∨
              (∀ w : u64, F w = boolBin xγ (W.digit w p) (W.digit w q))) ∨
            (∀ w : u64, F w = w.getLsbD a.val)) →
          ((∀ w : u64, T w → F w = false) ∨
            ∃ i : Fin 64, ∀ w : u64, T w → F w = (obs w).getLsbD i.val) := by
        rintro F (⟨i, hi⟩ | hgs | ha)
        · exact Or.inr ⟨i, fun w _ => hi w⟩
        · rcases GS_CV F hgs with hz | hv
          · exact Or.inl hz
          · exact Or.inr ⟨i0, fun w hw => (hv w hw).trans (hVo w hw)⟩
        · exact Or.inl (fun w hw => (ha w).trans (haT w hw))
      have kind1 : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          (∀ k : Fin c.size, u = .gate k → k < r₁) →
          ((∃ i : Fin 64, ∀ w : u64, W.tr w u = (obs w).getLsbD i.val) ∨
            ((∃ j : Fin (digitWidth rs), ∀ w : u64, W.tr w u = W.digit w j) ∨
              (∀ w : u64, W.tr w u = boolBin xγ (W.digit w p) (W.digit w q))) ∨
            (∀ w : u64, W.tr w u = w.getLsbD a.val)) := by
        intro u hu
        rcases arg_cls r₁ u le_rfl hu with ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl | ⟨rfl, -⟩
        · exact Or.inl ⟨i, fun w => tr_obs w i⟩
        · exact Or.inr (Or.inl (Or.inl ⟨j, fun w => tr_guess w j⟩))
        · exact Or.inr (Or.inl (Or.inr hΓ))
        · exact Or.inr (Or.inr (fun w => by rw [← hoa, tr_out]))
      -- `w_b` (`= 0` on `B₀`, `= 1` at `2^b`) is not `boolBin` of two such atoms.
      have finalA : ∀ (x1 : Bool) (A B : u64 → Bool),
          ((∀ w : u64, T w → A w = false) ∨
            ∃ i : Fin 64, ∀ w : u64, T w → A w = (obs w).getLsbD i.val) →
          ((∀ w : u64, T w → B w = false) ∨
            ∃ i : Fin 64, ∀ w : u64, T w → B w = (obs w).getLsbD i.val) →
          (∀ w : u64, w.getLsbD b.val = boolBin x1 (A w) (B w)) → False := by
        intro x1 A B hA hB h1
        have hb1 := h1 (BitVec.twoPow 64 b.val)
        rw [tp_self b] at hb1
        have hb0 : ∀ r : Fin 32, false =
            boolBin x1 (A (BitVec.ofNat 64 r.val)) (B (BitVec.ofNat 64 r.val)) := by
          intro r
          rw [← h1, ofNat_hi _ _ r.isLt hb5]
        rcases hA with hA | ⟨i, hA⟩ <;> rcases hB with hB | ⟨j, hB⟩
        · rw [hA _ hTb, hB _ hTb] at hb1
          cases x1 <;> simp [boolBin] at hb1
        · cases x1
          · rw [hA _ hTb] at hb1
            simp [boolBin] at hb1
          · obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 j j
            have h := hb0 r
            rw [hA _ (hT0 r), hB _ (hT0 r), hr] at h
            simp [boolBin] at h
        · cases x1
          · rw [hB _ hTb] at hb1
            simp [boolBin] at hb1
          · obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i i
            have h := hb0 r
            rw [hA _ (hT0 r), hB _ (hT0 r), hr] at h
            simp [boolBin] at h
        · cases x1
          · obtain ⟨r, hr, hr'⟩ := hobs.pair_11_B0 i j
            have h := hb0 r
            rw [hA _ (hT0 r), hB _ (hT0 r), hr, hr'] at h
            simp [boolBin] at h
          · by_cases hij : i = j
            · subst hij
              rw [hA _ hTb, hB _ hTb] at hb1
              simp [boolBin] at hb1
            · obtain ⟨r, hr, hr'⟩ := hobs.pair_01_B0 i j hij
              have h := hb0 r
              rw [hA _ (hT0 r), hB _ (hT0 r), hr, hr'] at h
              simp [boolBin] at h
      have hmix1 := (Finset.mem_filter.mp hr₁).2
      obtain ⟨x1, v1, v1', hv1, hv1', -, hev1⟩ := gate_cases r₁
        (by obtain ⟨t, ht, -⟩ := hmix1.1; exact ⟨t, ht⟩)
      have hB1 : ∀ w : u64, w.getLsbD b.val = boolBin x1 (W.tr w v1) (W.tr w v1') := by
        intro w
        rw [← tr_out w b, hob]
        exact hev1 w
      exact finalA x1 (fun w => W.tr w v1) (fun w => W.tr w v1')
        (atom_of _ (kind1 v1 hv1)) (atom_of _ (kind1 v1' hv1')) hB1
    · /- ### All-ones forcing: on `B₁` every digit is pinned to `[e ∈ J]`. -/
      have hd1 : ∀ (r : Fin 32) (e : Fin (digitWidth rs)),
          W.digit (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) e =
            decide (e ∈ guessInIndices c) := by
        intro r e
        have hall : ∀ j ∈ guessInIndices c,
            W.digit (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) j = true := by
          intro j hj
          obtain ⟨m, hm5, -, -, hm⟩ := hJm j hj
          rw [hm]
          exact allOnes_hi _ _ r.isLt hm5 m.isLt
        by_cases he : e ∈ guessInIndices c
        · rw [hall e he, decide_eq_true he]
        · rw [decide_eq_false he]
          exact hF _ hall e he
      obtain ⟨cY, hcY⟩ : ∃ cY : Bool, ∀ r : Fin 32,
          G (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = cY := by
        rcases hGS with ⟨j, hj⟩ | hg
        · exact ⟨decide (j ∈ guessInIndices c), fun r => by rw [hj, hd1]⟩
        · exact ⟨boolBin xγ (decide (p ∈ guessInIndices c)) (decide (q ∈ guessInIndices c)),
            fun r => by rw [hg, hd1, hd1]⟩
      cases cY
      · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i0 i0
        have h := h0' (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [allOnes_hi _ _ r.isLt ha5 a.isLt, hr, hcY r] at h
        exact Bool.noConfusion h
      · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i0 i0
        have h := h0' (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [allOnes_hi _ _ r.isLt ha5 a.isLt, hr, hcY r] at h
        exact Bool.noConfusion h
  obtain ⟨g₁, g₂, hne12, hG12⟩ := Finset.card_eq_two.mp hGm2
  rcases lt_or_gt_of_ne hne12 with h | h
  · exact main g₁ g₂ h hG12
  · exact main g₂ g₁ h (by rw [hG12, Finset.pair_comm])
-- [END_PROOF]