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
theorem card57_oneObs_circuit_extract {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGo1 : (G_obs c).card = 1) :
    (guessInIndices c).card = 57 ∧
    ∃ (a b : Fin 64) (isXor_o : Bool) (p q : Fin 64) (isXor₀ : Bool)
      (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool) (isXor₁ : Bool) (f g : u64 → Bool),
      5 ≤ a.val ∧ 5 ≤ b.val ∧ a ≠ b ∧
      (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val) ∧
      ((∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
        (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧
      (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.digit w α₀) (Y₀ w)) ∧
      (∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (f w) (g w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, f w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, f w = W.digit w j)) ∧
      ((∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, g w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, g w = W.digit w j)) :=
by
  classical
  have boolBin_comm : ∀ isXor x y : Bool, boolBin isXor x y = boolBin isXor y x := by
    intro isXor x y
    cases isXor <;> simp [boolBin, Bool.xor_comm, Bool.and_comm]
  /- ### Evaluating the inverting circuit. -/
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
  /- A gate using some obs input is an `xor`/`and` of two earlier wires; its support is the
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
  /- ### Topology: three gates; one obs-only gate `r_o`, two mixed gates, nothing else. -/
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
  have hGconst0 : (G_const c).card = 0 := by omega
  have hGguess0 : (G_guess c).card = 0 := by omega
  -- Every mixed gate is the output of some mixed output bit.
  have honto : ∀ r ∈ G_mix c, ∃ x ∈ S_mix c, c.outputs x = .gate r := by
    have heq := Finset.eq_of_subset_of_card_le hmixsub (by omega)
    intro r hr
    have hr' : Cslib.Circuits.Wire.gate r ∈ (S_mix c).image c.outputs := by
      rw [heq]
      exact Finset.mem_image_of_mem _ hr
    exact Finset.mem_image.mp hr'
  obtain ⟨r_o, hro⟩ := Finset.card_eq_one.mp hGo1
  -- Every gate is mixed, or it is the obs-only gate `r_o`.
  have gate_class : ∀ k : Fin c.size, k ∈ G_mix c ∨
      (k = r_o ∧ wireUsesObs c (.gate k) ∧ ¬wireUsesGuess c (.gate k)) := by
    intro k
    by_cases ho : wireUsesObs c (.gate k)
    · by_cases hg : wireUsesGuess c (.gate k)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ho, hg⟩)
      · have hk : k ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ho, hg⟩
        rw [hro, Finset.mem_singleton] at hk
        exact Or.inr ⟨hk, ho, hg⟩
    · by_cases hg : wireUsesGuess c (.gate k)
      · have hk : k ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ho, hg⟩
        rw [Finset.card_eq_zero.mp hGguess0] at hk
        exact absurd hk (Finset.notMem_empty k)
      · have hk : k ∈ G_const c := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ho, hg⟩
        rw [Finset.card_eq_zero.mp hGconst0] at hk
        exact absurd hk (Finset.notMem_empty k)
  /- ### The obs-only gate `r_o` combines two obs inputs. -/
  have hro_mem : r_o ∈ G_obs c := by rw [hro]; exact Finset.mem_singleton_self _
  have hro_c := (Finset.mem_filter.mp hro_mem).2
  have hro_ng : ∀ t ∈ c.program.wireSupport (.gate r_o), t.val < 64 := by
    intro t ht
    by_contra h
    exact hro_c.2 ⟨t, ht, by omega⟩
  obtain ⟨isXor_o, vo, vo', hvo, hvo', hsupp_o, hev_o⟩ := gate_cases r_o hro_c.1
  have cls_o : ∀ z : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k, z = .gate k → k < r_o) →
      (∀ t ∈ c.program.wireSupport z, t ∈ c.program.wireSupport (.gate r_o)) →
      ∃ i : Fin 64, z = .input (Fin.castAdd (digitWidth rs) i) := by
    intro z hz hsub
    cases z with
    | input ι =>
      by_cases hι : ι.val < 64
      · exact ⟨⟨ι.val, hι⟩, congrArg Cslib.Circuits.Wire.input (Fin.ext rfl)⟩
      · exfalso
        have hmem : ι ∈ c.program.wireSupport (Cslib.Circuits.Wire.input ι) := by
          rw [Cslib.Circuits.Program.wireSupport_input]; exact Finset.mem_singleton_self _
        have := hro_ng ι (hsub ι hmem)
        omega
    | gate k =>
      exfalso
      have hkl := hz k rfl
      rcases gate_class k with hkG | ⟨hk, -, -⟩
      · obtain ⟨t, ht, htge⟩ := (Finset.mem_filter.mp hkG).2.2
        have := hro_ng t (hsub t ht)
        omega
      · rw [hk] at hkl; exact lt_irrefl _ hkl
  obtain ⟨p, hp⟩ := cls_o vo hvo (fun t ht => by rw [hsupp_o]; exact Finset.mem_union_left _ ht)
  obtain ⟨q, hq⟩ := cls_o vo' hvo' (fun t ht => by rw [hsupp_o]; exact Finset.mem_union_right _ ht)
  have hro_ev : ∀ w : u64, W.tr w (.gate r_o) =
      boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val) := by
    intro w
    rw [hev_o w, hp, hq, tr_obs, tr_obs]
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
  refine ⟨hJcard, ?_⟩
  /- ### The two mixed gates `r₀ < r₁` and their output bits `a`, `b`. -/
  obtain ⟨r₀, r₁, hlt, hG⟩ : ∃ r₀ r₁ : Fin c.size, r₀ < r₁ ∧ G_mix c = {r₀, r₁} := by
    obtain ⟨u, v, huv, hGuv⟩ := Finset.card_eq_two.mp hGmix2
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, hGuv⟩
    · exact ⟨v, u, h, by rw [hGuv, Finset.pair_comm]⟩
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
  /- ### The first mixed gate `r₀` reads one guess input and one obs input or `r_o`. -/
  have before0 : ∀ k : Fin c.size, k < r₀ → k = r_o := by
    intro k hk
    rcases gate_class k with hkG | ⟨h, -, -⟩
    · exfalso
      rw [hG, Finset.mem_insert, Finset.mem_singleton] at hkG
      rcases hkG with h | h
      · rw [h] at hk; exact lt_irrefl _ hk
      · rw [h] at hk; exact lt_asymm hk hlt
    · exact h
  have hm0 := (Finset.mem_filter.mp hr₀).2
  obtain ⟨isXor₀, x, y, hx, hy, hsupp₀, hev₀⟩ := gate_cases r₀ hm0.1
  have cls0 : ∀ z : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k, z = .gate k → k < r₀) →
      (∃ i : Fin 64, z = .input (Fin.castAdd (digitWidth rs) i) ∧
          ∀ t ∈ c.program.wireSupport z, t.val < 64) ∨
      (∃ j : Fin (digitWidth rs), z = .input (Fin.natAdd 64 j) ∧
          ∀ t ∈ c.program.wireSupport z, 64 ≤ t.val) ∨
      (z = .gate r_o ∧ ∀ t ∈ c.program.wireSupport z, t.val < 64) := by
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
      have hk := before0 k (hz k rfl)
      refine Or.inr (Or.inr ⟨by rw [hk], fun t ht => ?_⟩)
      rw [hk] at ht
      exact hro_ng t ht
  have hr0shape : ∃ (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool),
      ((∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
        (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧
      (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.digit w α₀) (Y₀ w)) := by
    have hev : ∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.tr w x) (W.tr w y) :=
      fun w => by rw [← tr_a w]; exact hev₀ w
    obtain ⟨⟨t, ht, htlt⟩, ⟨t', ht', htge⟩⟩ := hm0
    rw [hsupp₀, Finset.mem_union] at ht ht'
    rcases cls0 x hx with ⟨i, hxi, hxs⟩ | ⟨j, hxj, hxs⟩ | ⟨hxr, hxs⟩ <;>
      rcases cls0 y hy with ⟨i', hyi, hys⟩ | ⟨j', hyj, hys⟩ | ⟨hyr, hys⟩
    · exfalso
      rcases ht' with h | h
      · have := hxs t' h; omega
      · have := hys t' h; omega
    · refine ⟨j', fun w => (obs w).getLsbD i.val, Or.inl ⟨i, fun _ => rfl⟩, fun w => ?_⟩
      rw [hev w, hxi, hyj, tr_obs, tr_guess]
      exact boolBin_comm _ _ _
    · exfalso
      rcases ht' with h | h
      · have := hxs t' h; omega
      · have := hys t' h; omega
    · refine ⟨j, fun w => (obs w).getLsbD i'.val, Or.inl ⟨i', fun _ => rfl⟩, fun w => ?_⟩
      rw [hev w, hxj, hyi, tr_obs, tr_guess]
    · exfalso
      rcases ht with h | h
      · have := hxs t h; omega
      · have := hys t h; omega
    · refine ⟨j, fun w => boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val),
        Or.inr (fun _ => rfl), fun w => ?_⟩
      rw [hev w, hxj, hyr, tr_guess, hro_ev]
    · exfalso
      rcases ht' with h | h
      · have := hxs t' h; omega
      · have := hys t' h; omega
    · refine ⟨j', fun w => boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val),
        Or.inr (fun _ => rfl), fun w => ?_⟩
      rw [hev w, hxr, hyj, tr_guess, hro_ev]
      exact boolBin_comm _ _ _
    · exfalso
      rcases ht' with h | h
      · have := hxs t' h; omega
      · have := hys t' h; omega
  obtain ⟨α₀, Y₀, hY₀, hval₀⟩ := hr0shape
  /- ### The second mixed gate `r₁`: each argument is an obs bit, `r_o`, a seed bit other
  than `b`, or a digit outside `J`. -/
  have cls1 : ∀ z : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k, z = .gate k → k < r₁) →
      ((∃ i : Fin 64, ∀ w : u64, W.tr w z = (obs w).getLsbD i.val) ∨
        (∀ w : u64, W.tr w z = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, W.tr w z = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, W.tr w z = W.digit w j)) := by
    intro z hz
    cases z with
    | input ι =>
      by_cases hι : ι.val < 64
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 64, ι = Fin.castAdd (digitWidth rs) i :=
          ⟨⟨ι.val, hι⟩, Fin.ext rfl⟩
        exact Or.inl ⟨i, fun w => tr_obs w i⟩
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j :=
          ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
        by_cases hj : j ∈ guessInIndices c
        · obtain ⟨m, hm5, -, hmb, hm⟩ := hJm j hj
          exact Or.inr (Or.inr (Or.inl ⟨m, hm5, hmb, fun w => by rw [tr_guess, hm]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨j, hj, fun w => tr_guess w j⟩))
    | gate k =>
      have hkl := hz k rfl
      rcases gate_class k with hkG | ⟨hk, -, -⟩
      · have hk0 : k = r₀ := by
          rw [hG, Finset.mem_insert, Finset.mem_singleton] at hkG
          rcases hkG with h | h
          · exact h
          · rw [h] at hkl; exact absurd hkl (lt_irrefl r₁)
        rw [hk0]
        exact Or.inr (Or.inr (Or.inl ⟨a, ha5, hab, tr_a⟩))
      · rw [hk]
        exact Or.inr (Or.inl hro_ev)
  have hm1 := (Finset.mem_filter.mp hr₁).2
  obtain ⟨isXor₁, u, v, hu, hv, -, hev₁⟩ := gate_cases r₁ hm1.1
  exact ⟨a, b, isXor_o, p, q, isXor₀, α₀, Y₀, isXor₁, fun w => W.tr w u, fun w => W.tr w v,
    ha5, hb5, hab, hJm, hY₀, hval₀, fun w => by rw [← tr_b w]; exact hev₁ w,
    cls1 u hu, cls1 v hv⟩
-- [END_PROOF]