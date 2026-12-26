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
theorem card57_allMix_out12_outJ_D58_and_impossible {obs : u64 → u64} {rs : List ℕ}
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
      ((obs w).getLsbD i₀.val && W.digit w α₀)) :
    False :=
by
  classical
  have hc0 : 0 < c.size := by omega
  /- Bit facts about the test words `B0 r = ofNat r`, `B1 r = allOnes ^^^ ofNat r`, `2^t`. -/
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
  /- Circuit facts: traces of outputs, inputs, and the shape of a gate. -/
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
  /- Function classes of wires. Write `U w = W.digit w α₀` for the free digit. An input wire is
  an obs bit `o_i`, a `J` digit (a seed bit `w_m`, `m ≥ 5`, `m ≠ a, b`), or `U`. -/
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
  /- A wire before gate 1 is an input or gate 0 (`o_{i₀} && U`). -/
  have hcls1 : ∀ V : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, V = Cslib.Circuits.Wire.gate k → k.val < 1) →
      (∃ i : Fin 64, ∀ w : u64, W.tr w V = (obs w).getLsbD i.val) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, W.tr w V = w.getLsbD m.val) ∨
      (∀ w : u64, W.tr w V = W.digit w α₀) ∨
      (∀ w : u64, W.tr w V = ((obs w).getLsbD i₀.val && W.digit w α₀)) := by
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
      (∀ w : u64, W.tr w P = ((obs w).getLsbD i₀.val && W.digit w α₀)) := by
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
      (∀ w : u64, W.tr w v = ((obs w).getLsbD i₀.val && W.digit w α₀)) ∨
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
  /- Step 1 (gate 1 = `w_a`). Either (α) gate 1 is `o_{i₁} ^^ U`, so `U = w_a ^^ o_{i₁}`, or
  (β) gate 1 is gate 0 `^^ w_m`, so `o_{i₀} && U = w_a ^^ w_m`. Every other configuration fails
  on a `B1` word, where `w_a = 1` and every `w_m = 1`. -/
  have hA : (∃ i₁ : Fin 64, ∀ w : u64,
        W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₁.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64,
        ((obs w).getLsbD i₀.val && W.digit w α₀) = (w.getLsbD a.val ^^ w.getLsbD m.val)) := by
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
      · -- AND: `o_i` vanishes on some `B1 r`.
        exfalso
        obtain ⟨r, h1, -⟩ := hobs.pair_00_B1 i i
        have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [hP, hallOnes_xor_true r a ha, h1] at h
        simp [boolBin] at h
      · rcases hcls1 V hVb with ⟨j, hV⟩ | ⟨m, hm5, -, -, hV⟩ | hV | hV
        · exfalso
          obtain ⟨r, h1, h2⟩ := hobs.pair_00_B1 i j
          have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [hP, hV, hallOnes_xor_true r a ha, h1, h2] at h
          simp [boolBin] at h
        · exfalso
          obtain ⟨r, h1, -⟩ := hobs.pair_11_B1 i i
          have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [hP, hV, hallOnes_xor_true r a ha, hallOnes_xor_true r m hm5, h1] at h
          simp [boolBin] at h
        · -- Case α.
          left
          refine ⟨i, fun w => ?_⟩
          have h := hgate w
          rw [hP, hV] at h
          rw [h]
          generalize (obs w).getLsbD i.val = x
          generalize W.digit w α₀ = y
          cases x <;> cases y <;> rfl
        · exfalso
          obtain ⟨r, h1, h2⟩ := hobs.pair_00_B1 i₀ i
          have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [hP, hV, hallOnes_xor_true r a ha, h1, h2] at h
          simp [boolBin] at h
    · cases X
      · -- AND: gate 0 vanishes on some `B1 r`.
        exfalso
        obtain ⟨r, h1, -⟩ := hobs.pair_00_B1 i₀ i₀
        have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [hP, hallOnes_xor_true r a ha, h1] at h
        simp [boolBin] at h
      · rcases hcls1 V hVb with ⟨j, hV⟩ | ⟨m, hm5, hma, hmb, hV⟩ | hV | hV
        · exfalso
          obtain ⟨r, h1, h2⟩ := hobs.pair_00_B1 i₀ j
          have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [hP, hV, hallOnes_xor_true r a ha, h1, h2] at h
          simp [boolBin] at h
        · -- Case β.
          right
          refine ⟨m, hm5, hma, hmb, fun w => ?_⟩
          have h := hgate w
          rw [hP, hV] at h
          rw [h]
          generalize ((obs w).getLsbD i₀.val && W.digit w α₀) = x
          generalize w.getLsbD m.val = y
          cases x <;> cases y <;> rfl
        · exfalso
          obtain ⟨r, h1, -⟩ := hobs.pair_11_B1 i₀ i₀
          have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [hP, hV, hallOnes_xor_true r a ha, h1] at h
          simp [boolBin] at h
        · exfalso
          obtain ⟨r, h1, -⟩ := hobs.pair_00_B1 i₀ i₀
          have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
          rw [hP, hV, hallOnes_xor_true r a ha, h1] at h
          simp [boolBin] at h
  /- Step 2 (shape lemma). Call `w` *`b`-low* when every seed bit `s ≥ 5`, `s ≠ b`, is `0`;
  `B0 r` (where `w_b = 0`) and `2^b` (where `w_b = 1`) are `b`-low. If on `b`-low words each of
  `F`, `G` is `0`, some `o_p`, or `o_{i₀} && o_{i₁}`, then `F ^^ G` is not `w_b`. -/
  have hZ0 : ∀ r : Fin 32, ∀ s : Fin 64, 5 ≤ s.val → s ≠ b →
      (BitVec.ofNat 64 r.val).getLsbD s.val = false := fun r s hs _ => hofNat_false r s hs
  have hZt : ∀ s : Fin 64, 5 ≤ s.val → s ≠ b →
      (BitVec.twoPow 64 b.val).getLsbD s.val = false := fun s _ hsb => htwoPow_ne b s hsb
  have hshape : ∀ (i₁ : Fin 64) (F G : u64 → Bool),
      ((∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
          F w = false) ∨
        (∃ p : Fin 64, ∀ w : u64,
          (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
            F w = (obs w).getLsbD p.val) ∨
        (∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
          F w = ((obs w).getLsbD i₀.val && (obs w).getLsbD i₁.val))) →
      ((∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
          G w = false) ∨
        (∃ q : Fin 64, ∀ w : u64,
          (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
            G w = (obs w).getLsbD q.val) ∨
        (∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
          G w = ((obs w).getLsbD i₀.val && (obs w).getLsbD i₁.val))) →
      (∀ w : u64, w.getLsbD b.val = (F w ^^ G w)) → False := by
    intro i₁ F G hF hG heq
    have hB0 : ∀ r : Fin 32,
        (F (BitVec.ofNat 64 r.val) ^^ G (BitVec.ofNat 64 r.val)) = false :=
      fun r => by rw [← heq, hofNat_false r b hb]
    have hP : (F (BitVec.twoPow 64 b.val) ^^ G (BitVec.twoPow 64 b.val)) = true := by
      rw [← heq, htwoPow_self b]
    rcases hF with hF | ⟨p, hF⟩ | hF <;> rcases hG with hG | ⟨q, hG⟩ | hG
    · -- `0 ^^ 0`
      rw [hF _ hZt, hG _ hZt] at hP
      simp at hP
    · -- `0 ^^ o_q`
      obtain ⟨r, h1, -⟩ := hobs.pair_11_B0 q q
      have h := hB0 r
      rw [hF _ (hZ0 r), hG _ (hZ0 r), h1] at h
      simp at h
    · -- `0 ^^ (o_{i₀} && o_{i₁})`
      obtain ⟨r, h1, h2⟩ := hobs.pair_11_B0 i₀ i₁
      have h := hB0 r
      rw [hF _ (hZ0 r), hG _ (hZ0 r), h1, h2] at h
      simp at h
    · -- `o_p ^^ 0`
      obtain ⟨r, h1, -⟩ := hobs.pair_11_B0 p p
      have h := hB0 r
      rw [hF _ (hZ0 r), hG _ (hZ0 r), h1] at h
      simp at h
    · -- `o_p ^^ o_q`
      by_cases hpq : p = q
      · subst hpq
        rw [hF _ hZt, hG _ hZt] at hP
        simp at hP
      · obtain ⟨r, h1, h2⟩ := hobs.pair_01_B0 p q hpq
        have h := hB0 r
        rw [hF _ (hZ0 r), hG _ (hZ0 r), h1, h2] at h
        simp at h
    · -- `o_p ^^ (o_{i₀} && o_{i₁})`
      by_cases h0 : i₀ = p
      · subst h0
        by_cases h01 : i₁ = i₀
        · subst h01
          rw [hF _ hZt, hG _ hZt] at hP
          simp at hP
        · obtain ⟨r, h1, h2⟩ := hobs.pair_01_B0 i₁ i₀ h01
          have h := hB0 r
          rw [hF _ (hZ0 r), hG _ (hZ0 r), h1, h2] at h
          simp at h
      · obtain ⟨r, h1, h2⟩ := hobs.pair_01_B0 i₀ p h0
        have h := hB0 r
        rw [hF _ (hZ0 r), hG _ (hZ0 r), h1, h2] at h
        simp at h
    · -- `(o_{i₀} && o_{i₁}) ^^ 0`
      obtain ⟨r, h1, h2⟩ := hobs.pair_11_B0 i₀ i₁
      have h := hB0 r
      rw [hF _ (hZ0 r), hG _ (hZ0 r), h1, h2] at h
      simp at h
    · -- `(o_{i₀} && o_{i₁}) ^^ o_q`
      by_cases h0 : i₀ = q
      · subst h0
        by_cases h01 : i₁ = i₀
        · subst h01
          rw [hF _ hZt, hG _ hZt] at hP
          simp at hP
        · obtain ⟨r, h1, h2⟩ := hobs.pair_01_B0 i₁ i₀ h01
          have h := hB0 r
          rw [hF _ (hZ0 r), hG _ (hZ0 r), h1, h2] at h
          simp at h
      · obtain ⟨r, h1, h2⟩ := hobs.pair_01_B0 i₀ q h0
        have h := hB0 r
        rw [hF _ (hZ0 r), hG _ (hZ0 r), h1, h2] at h
        simp at h
    · -- `(o_{i₀} && o_{i₁}) ^^ (o_{i₀} && o_{i₁})`
      rw [hF _ hZt, hG _ hZt] at hP
      simp at hP
  /- Step 3 (gate 2 = `w_b`). -/
  have hg2 := (Finset.mem_filter.mp (hGmix ⟨2, by omega⟩)).2
  obtain ⟨X₂, u₂, v₂, hu₂, hv₂, -, heval₂⟩ := hgf2_nonempty ⟨2, by omega⟩ (Or.inl hg2.1)
  have hgate2 : ∀ w : u64, w.getLsbD b.val = boolBin X₂ (W.tr w u₂) (W.tr w v₂) := by
    intro w; rw [← hwb w]; exact heval₂ (W.env w)
  rcases hA with ⟨i₁, hU⟩ | ⟨m, hm5, hma, hmb, hβ⟩
  · /- Case α: `U = w_a ^^ o_{i₁}`. Every gate-2 input has a shape on `b`-low words, and
    vanishes at some word where `w_b = 1`. -/
    have hclsα : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 2) →
        ((∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
            W.tr w v = false) ∨
          (∃ p : Fin 64, ∀ w : u64,
            (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
              W.tr w v = (obs w).getLsbD p.val) ∨
          (∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
            W.tr w v = ((obs w).getLsbD i₀.val && (obs w).getLsbD i₁.val))) ∧
        ∃ w : u64, w.getLsbD b.val = true ∧ W.tr w v = false := by
      intro v hv
      rcases hcls2 v hv with ⟨i, hf⟩ | ⟨m', hm'5, -, hm'b, hf⟩ | hf | hf | hf
      · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
        exact ⟨Or.inr (Or.inl ⟨i, fun w _ => hf w⟩),
          BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb,
          by rw [hf, hr]⟩
      · exact ⟨Or.inl (fun w hz => by rw [hf, hz m' hm'5 hm'b]),
          BitVec.twoPow 64 b.val, htwoPow_self b, by rw [hf, htwoPow_ne b m' hm'b]⟩
      · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i₁ i₁
        exact ⟨Or.inr (Or.inl ⟨i₁, fun w hz => by rw [hf, hU, hz a ha hab, Bool.false_xor]⟩),
          BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb,
          by rw [hf, hU, hallOnes_xor_true r a ha, hr, Bool.xor_self]⟩
      · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
        exact ⟨Or.inr (Or.inr (fun w hz => by rw [hf, hU, hz a ha hab, Bool.false_xor])),
          BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb,
          by rw [hf, hr, Bool.false_and]⟩
      · exact ⟨Or.inl (fun w hz => by rw [hf, hz a ha hab]),
          BitVec.twoPow 64 b.val, htwoPow_self b, by rw [hf, htwoPow_ne b a hab]⟩
    obtain ⟨hsF, w₁, hw₁b, hw₁F⟩ := hclsα u₂ hu₂
    obtain ⟨hsG, -⟩ := hclsα v₂ hv₂
    cases X₂
    · have h := hgate2 w₁
      rw [hw₁b, hw₁F] at h
      simp [boolBin] at h
    · exact hshape i₁ (fun w => W.tr w u₂) (fun w => W.tr w v₂) hsF hsG (fun w => hgate2 w)
  · /- Case β: gate 0 equals `w_a ^^ w_m`. A gate-2 input is `U`, or has a shape `0`/`o_p` on
    `b`-low words, vanishes where `w_b = 1`, and has a word refuting `U = w_b ^^ (input)`. -/
    have hab_a : (BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val).getLsbD a.val = true := by
      rw [BitVec.getLsbD_xor, htwoPow_self a, htwoPow_ne b a hab, Bool.xor_false]
    have hab_b : (BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val).getLsbD b.val = true := by
      rw [BitVec.getLsbD_xor, htwoPow_ne a b hab.symm, htwoPow_self b, Bool.false_xor]
    have hab_m : (BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val).getLsbD m.val = false := by
      rw [BitVec.getLsbD_xor, htwoPow_ne a m hma, htwoPow_ne b m hmb, Bool.xor_false]
    have hclsβ : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 2) →
        (∀ w : u64, W.tr w v = W.digit w α₀) ∨
        (((∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
              W.tr w v = false) ∨
            (∃ p : Fin 64, ∀ w : u64,
              (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
                W.tr w v = (obs w).getLsbD p.val) ∨
            (∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
              W.tr w v = ((obs w).getLsbD i₀.val && (obs w).getLsbD i₀.val))) ∧
          (∃ w : u64, w.getLsbD b.val = true ∧ W.tr w v = false) ∧
          ∃ w : u64, ((obs w).getLsbD i₀.val && (w.getLsbD b.val ^^ W.tr w v)) ≠
            (w.getLsbD a.val ^^ w.getLsbD m.val)) := by
      intro v hv
      rcases hcls2 v hv with ⟨i, hf⟩ | ⟨m', hm'5, hm'a, hm'b, hf⟩ | hf | hf | hf
      · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
        obtain ⟨r', hr'0, hr'i⟩ := hobs.pair_11_B0 i₀ i
        refine Or.inr ⟨Or.inr (Or.inl ⟨i, fun w _ => hf w⟩),
          ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, hallOnes_xor_true r b hb,
            by rw [hf, hr]⟩,
          BitVec.ofNat 64 r'.val, ?_⟩
        rw [hf, hr'0, hr'i, hofNat_false r' b hb, hofNat_false r' a ha, hofNat_false r' m hm5]
        decide
      · refine Or.inr ⟨Or.inl (fun w hz => by rw [hf, hz m' hm'5 hm'b]),
          ⟨BitVec.twoPow 64 b.val, htwoPow_self b, by rw [hf, htwoPow_ne b m' hm'b]⟩,
          BitVec.twoPow 64 a.val, ?_⟩
        rw [hf, htwoPow_ne a b hab.symm, htwoPow_ne a m' hm'a, htwoPow_self a,
          htwoPow_ne a m hma]
        simp
      · exact Or.inl hf
      · refine Or.inr ⟨Or.inl (fun w hz => by
            rw [hf, hβ, hz a ha hab, hz m hm5 hmb, Bool.xor_false]),
          ⟨BitVec.twoPow 64 b.val, htwoPow_self b,
            by rw [hf, hβ, htwoPow_ne b a hab, htwoPow_ne b m hmb, Bool.xor_false]⟩,
          BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val, ?_⟩
        rw [hf, hβ, hab_a, hab_b, hab_m]
        simp
      · refine Or.inr ⟨Or.inl (fun w hz => by rw [hf, hz a ha hab]),
          ⟨BitVec.twoPow 64 b.val, htwoPow_self b, by rw [hf, htwoPow_ne b a hab]⟩,
          BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val, ?_⟩
        rw [hf, hab_a, hab_b, hab_m]
        simp
    rcases hclsβ u₂ hu₂ with hFU | ⟨hsF, ⟨w₁, hw₁b, hw₁F⟩, ⟨w₂, hw₂⟩⟩ <;>
      rcases hclsβ v₂ hv₂ with hGU | ⟨hsG, ⟨w₃, hw₃b, hw₃G⟩, ⟨w₄, hw₄⟩⟩ <;>
      cases X₂
    · -- `U && U = U`, so `U(2^a) = (2^a)_b = 0`, against `hβ` at `2^a`.
      have h1 := hgate2 (BitVec.twoPow 64 a.val)
      rw [hFU, hGU, htwoPow_ne a b hab.symm] at h1
      have hU0 : W.digit (BitVec.twoPow 64 a.val) α₀ = false := by
        generalize W.digit (BitVec.twoPow 64 a.val) α₀ = x at h1
        cases x
        · rfl
        · simp [boolBin] at h1
      have h2 := hβ (BitVec.twoPow 64 a.val)
      rw [hU0, htwoPow_self a, htwoPow_ne a m hma] at h2
      simp at h2
    · -- `U ^^ U = 0`, but `w_b = 1` at `2^b`.
      have h := hgate2 (BitVec.twoPow 64 b.val)
      rw [hFU, hGU, htwoPow_self b] at h
      simp [boolBin] at h
    · have h := hgate2 w₃
      rw [hw₃b, hw₃G] at h
      simp [boolBin] at h
    · -- `w_b = U ^^ G`, so `U = w_b ^^ G`, refuted by the kill word of `G`.
      apply hw₄
      have h := hgate2 w₄
      rw [hFU] at h
      have hU' : (w₄.getLsbD b.val ^^ W.tr w₄ v₂) = W.digit w₄ α₀ := by
        rw [h]
        generalize W.tr w₄ v₂ = x
        generalize W.digit w₄ α₀ = y
        cases x <;> cases y <;> rfl
      rw [hU']
      exact hβ w₄
    · have h := hgate2 w₁
      rw [hw₁b, hw₁F] at h
      simp [boolBin] at h
    · apply hw₂
      have h := hgate2 w₂
      rw [hGU] at h
      have hU' : (w₂.getLsbD b.val ^^ W.tr w₂ u₂) = W.digit w₂ α₀ := by
        rw [h]
        generalize W.tr w₂ u₂ = x
        generalize W.digit w₂ α₀ = y
        cases x <;> cases y <;> rfl
      rw [hU']
      exact hβ w₂
    · have h := hgate2 w₁
      rw [hw₁b, hw₁F] at h
      simp [boolBin] at h
    · exact hshape i₀ (fun w => W.tr w u₂) (fun w => W.tr w v₂) hsF hsG (fun w => hgate2 w)
-- [END_PROOF]