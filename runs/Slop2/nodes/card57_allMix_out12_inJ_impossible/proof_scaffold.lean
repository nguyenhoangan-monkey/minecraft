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
theorem card57_allMix_out12_inJ_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ m₀ : Fin 64} {isXor₀ : Bool}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (hm₀ : 5 ≤ m₀.val) (hm₀a : m₀ ≠ a) (hm₀b : m₀ ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD m₀.val))
    (hforceJ : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False :=
by
  classical
  have hc0 : 0 < c.size := by omega
  /- Bit facts about the test words `B0 r = ofNat r`, `B1 r = allOnes ^^^ ofNat r`, `2^t`. -/
  have hboolBin_comm : ∀ (isXor x y : Bool), boolBin isXor x y = boolBin isXor y x := by
    intro isXor x y; cases isXor <;> cases x <;> cases y <;> rfl
  have hbb_false : ∀ (isXor x : Bool), boolBin isXor x false = (isXor && x) := by
    intro isXor x; cases isXor <;> cases x <;> rfl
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
  /- Key fact. Call a word `w` *`t`-low* when every seed bit `s ≥ 5` other than `t` is `0`;
  both `B0 r` (where `w_t = 0`) and `2^t` (where `w_t = 1`) are `t`-low. If on `t`-low words
  `f = κ && o_q` and `g = κ' && o_q'`, then no AND/XOR of `f` and `g` reproduces `w_t`:
  a function of `o_q, o_q'` alone is either constant on `{B0 r} ∪ {2^t}` in the wrong way at
  `2^t`, or takes the value `1` on some `B0 r` by `pair_11_B0` / `pair_01_B0`. -/
  have hkey : ∀ t : Fin 64, 5 ≤ t.val → ∀ (X κ κ' : Bool) (q q' : Fin 64) (f g : u64 → Bool),
      (∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ t → w.getLsbD s.val = false) →
        f w = (κ && (obs w).getLsbD q.val)) →
      (∀ w : u64, (∀ s : Fin 64, 5 ≤ s.val → s ≠ t → w.getLsbD s.val = false) →
        g w = (κ' && (obs w).getLsbD q'.val)) →
      (∀ w : u64, w.getLsbD t.val = boolBin X (f w) (g w)) → False := by
    intro t ht X κ κ' q q' f g hf hg heq
    have hZ0 : ∀ r : Fin 32, ∀ s : Fin 64, 5 ≤ s.val → s ≠ t →
        (BitVec.ofNat 64 r.val).getLsbD s.val = false := fun r s hs _ => hofNat_false r s hs
    have hZt : ∀ s : Fin 64, 5 ≤ s.val → s ≠ t →
        (BitVec.twoPow 64 t.val).getLsbD s.val = false := fun s _ hst => htwoPow_ne t s hst
    have hB0 : ∀ r : Fin 32, boolBin X (κ && (obs (BitVec.ofNat 64 r.val)).getLsbD q.val)
        (κ' && (obs (BitVec.ofNat 64 r.val)).getLsbD q'.val) = false := by
      intro r
      rw [← hf _ (hZ0 r), ← hg _ (hZ0 r), ← heq, hofNat_false r t ht]
    have hP : boolBin X (κ && (obs (BitVec.twoPow 64 t.val)).getLsbD q.val)
        (κ' && (obs (BitVec.twoPow 64 t.val)).getLsbD q'.val) = true := by
      rw [← hf _ hZt, ← hg _ hZt, ← heq, htwoPow_self t]
    clear heq hf hg
    cases X <;> cases κ <;> cases κ' <;>
      first
      | (simp [boolBin] at hP; done)
      | (obtain ⟨r, h1, h2⟩ := hobs.pair_11_B0 q q'
         have h := hB0 r
         rw [h1, h2] at h
         simp [boolBin] at h; done)
      | (obtain ⟨r, h1, -⟩ := hobs.pair_11_B0 q q
         have h := hB0 r
         rw [h1] at h
         simp [boolBin] at h; done)
      | (obtain ⟨r, h1, -⟩ := hobs.pair_11_B0 q' q'
         have h := hB0 r
         rw [h1] at h
         simp [boolBin] at h; done)
      | (by_cases hqq : q = q'
         · subst hqq; simp [boolBin] at hP
         · obtain ⟨r, h1, h2⟩ := hobs.pair_01_B0 q q' hqq
           have h := hB0 r
           rw [h1, h2] at h
           simp [boolBin] at h)
  /- Gate 0 is `(isXor₀ && o_{i₀})` whenever `w_{m₀} = 0`, and vanishes on some `B1 r`. -/
  have hg0_low : ∀ w : u64, w.getLsbD m₀.val = false →
      W.tr w (Cslib.Circuits.Wire.gate ⟨0, hc0⟩) = (isXor₀ && (obs w).getLsbD i₀.val) := by
    intro w hw; rw [hg0 w, hw, hbb_false]
  have hg0_B1 : ∃ r : Fin 32,
      W.tr (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        (Cslib.Circuits.Wire.gate ⟨0, hc0⟩) = false := by
    cases isXor₀
    · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
      exact ⟨r, by rw [hg0, hr]; rfl⟩
    · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i₀ i₀
      exact ⟨r, by rw [hg0, hr, hallOnes_xor_true r m₀ hm₀]; rfl⟩
  /- An obs-using wire before gate 1 is `o_i` or gate 0. -/
  have hclsP : ∀ P : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, P = Cslib.Circuits.Wire.gate k → k.val < 1) →
      (∃ t ∈ c.program.wireSupport P, t.val < 64) →
      (∃ r : Fin 32, W.tr (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) P = false) ∧
      ∃ (κ : Bool) (q : Fin 64), ∀ w : u64, w.getLsbD m₀.val = false →
        W.tr w P = (κ && (obs w).getLsbD q.val) := by
    intro P hP hobsP
    cases P with
    | input idx =>
      rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
        exact ⟨⟨r, by rw [htr_obs, hr]⟩, true, i, fun w _ => by rw [htr_obs, Bool.true_and]⟩
      · exfalso
        obtain ⟨t, ht, htlt⟩ := hobsP
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
        subst ht; simp only [Fin.val_natAdd] at htlt; omega
    | gate k =>
      have hk : k = ⟨0, hc0⟩ := Fin.ext (by show k.val = 0; have := hP k rfl; omega)
      subst hk
      exact ⟨hg0_B1, isXor₀, i₀, hg0_low⟩
  /- Any wire before gate 1 is an unknown digit outside `J`, or has the low form for `a`. -/
  have hcls1 : ∀ V : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, V = Cslib.Circuits.Wire.gate k → k.val < 1) →
      (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, W.tr w V = W.digit w j) ∨
      ∃ (κ : Bool) (q : Fin 64), ∀ w : u64,
        (∀ s : Fin 64, 5 ≤ s.val → s ≠ a → w.getLsbD s.val = false) →
        W.tr w V = (κ && (obs w).getLsbD q.val) := by
    intro V hV
    cases V with
    | input idx =>
      rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inr ⟨true, i, fun w _ => by rw [htr_obs, Bool.true_and]⟩
      · by_cases hj : j ∈ guessInIndices c
        · obtain ⟨m, hm5, hma, -, hmd⟩ := hJ j hj
          exact Or.inr ⟨false, i₀, fun w hz => by
            rw [htr_guess, hmd, hz m hm5 hma, Bool.false_and]⟩
        · exact Or.inl ⟨j, hj, fun w => htr_guess w j⟩
    | gate k =>
      have hk : k = ⟨0, hc0⟩ := Fin.ext (by show k.val = 0; have := hV k rfl; omega)
      subst hk
      exact Or.inr ⟨isXor₀, i₀, fun w hz => hg0_low w (hz m₀ hm₀ hm₀a)⟩
  /- Step A: gate 1 (= `w_a`) is `pv ^^ d_{α₁}` with `α₁ ∉ J` and `pv` an obs-type wire. -/
  have hA : ∃ α₁ : Fin (digitWidth rs), α₁ ∉ guessInIndices c ∧ ∃ pv : u64 → Bool,
      (∃ r : Fin 32, pv (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = false) ∧
      (∃ (κ : Bool) (q : Fin 64), ∀ w : u64, w.getLsbD m₀.val = false →
        pv w = (κ && (obs w).getLsbD q.val)) ∧
      ∀ w : u64, W.digit w α₁ = (w.getLsbD a.val ^^ pv w) := by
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
    obtain ⟨⟨r, hr⟩, κ, q, hK⟩ := hclsP P hPb hobsP
    cases X
    · -- AND: on some `B1 r` the obs-type argument is `0` while `w_a = 1`.
      exfalso
      have h := hgate (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
      rw [hallOnes_xor_true r a ha, hr] at h
      simp [boolBin] at h
    · rcases hcls1 V hVb with ⟨j, hj, hjd⟩ | ⟨κ', q', hK'⟩
      · refine ⟨j, hj, fun w => W.tr w P, ⟨r, hr⟩, ⟨κ, q, hK⟩, fun w => ?_⟩
        show W.digit w j = (w.getLsbD a.val ^^ W.tr w P)
        have h := hgate w
        rw [hjd w] at h
        rw [h]
        generalize W.tr w P = x
        generalize W.digit w j = y
        cases x <;> cases y <;> rfl
      · exact (hkey a ha true κ κ' q q' _ _ (fun w hz => hK w (hz m₀ hm₀ hm₀a)) hK' hgate).elim
  obtain ⟨α₁, hα₁J, pv, ⟨r₁, hr₁⟩, ⟨κ, q, hK⟩, hd⟩ := hA
  rcases hforceJ with hD | hzero
  · -- `D ≤ 58`: `α₁` is the only digit outside `J`, and gate 2 cannot compute `w_b`.
    have huniq : ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → e = α₁ := by
      intro e he
      by_contra hne
      have he' : e ∉ insert α₁ (guessInIndices c) := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hne h
        · exact he h
      have hc1 := Finset.card_insert_of_notMem hα₁J
      have hc2 := Finset.card_insert_of_notMem he'
      have hle := Finset.card_le_univ (insert e (insert α₁ (guessInIndices c)))
      rw [Fintype.card_fin] at hle
      omega
    have hcls2 : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 2) →
        ∃ (κ : Bool) (q : Fin 64), ∀ w : u64,
          (∀ s : Fin 64, 5 ≤ s.val → s ≠ b → w.getLsbD s.val = false) →
          W.tr w v = (κ && (obs w).getLsbD q.val) := by
      intro v hv
      cases v with
      | input idx =>
        rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨true, i, fun w _ => by rw [htr_obs, Bool.true_and]⟩
        · by_cases hj : j ∈ guessInIndices c
          · obtain ⟨m, hm5, -, hmb, hmd⟩ := hJ j hj
            exact ⟨false, i₀, fun w hz => by rw [htr_guess, hmd, hz m hm5 hmb, Bool.false_and]⟩
          · obtain rfl := huniq j hj
            exact ⟨κ, q, fun w hz => by
              rw [htr_guess, hd w, hz a ha hab, hK w (hz m₀ hm₀ hm₀b), Bool.false_xor]⟩
      | gate k =>
        obtain ⟨kv, hkv⟩ := k
        have hk2 : kv = 0 ∨ kv = 1 := by
          have hlt : kv < 2 := hv ⟨kv, hkv⟩ rfl
          omega
        rcases hk2 with rfl | rfl
        · exact ⟨isXor₀, i₀, fun w hz => hg0_low w (hz m₀ hm₀ hm₀b)⟩
        · exact ⟨false, i₀, fun w hz => by rw [hwa w, hz a ha hab, Bool.false_and]⟩
    have hg2 := (Finset.mem_filter.mp (hGmix ⟨2, by omega⟩)).2
    obtain ⟨X₂, u₂, v₂, hu₂, hv₂, -, heval₂⟩ := hgf2_nonempty ⟨2, by omega⟩ (Or.inl hg2.1)
    obtain ⟨κ₁, q₁, hK₁⟩ := hcls2 u₂ hu₂
    obtain ⟨κ₂, q₂, hK₂⟩ := hcls2 v₂ hv₂
    exact hkey b hb X₂ κ₁ κ₂ q₁ q₂ _ _ hK₁ hK₂
      (fun w => by rw [← hwb w]; exact heval₂ (W.env w))
  · -- Forcing: on `B1 r₁` every `J`-digit is `1`, so `d_{α₁} = 0`, yet `d_{α₁} = 1 ^^ 0`.
    have hJtrue : ∀ j ∈ guessInIndices c,
        digitBits rs (W.guess (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r₁.val)) j = true := by
      intro j hj
      obtain ⟨m, hm5, -, -, hmd⟩ := hJ j hj
      exact (hmd _).trans (hallOnes_xor_true r₁ m hm5)
    have h1 := hzero _ hJtrue α₁ hα₁J
    have h2 : digitBits rs (W.guess (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r₁.val)) α₁ = _ :=
      hd _
    rw [h1, hallOnes_xor_true r₁ a ha, hr₁] at h2
    simp at h2
-- [END_PROOF]