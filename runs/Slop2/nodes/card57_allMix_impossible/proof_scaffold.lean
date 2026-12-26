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
/-- `(r_a, r_b) = (0, r_b)` with `D ≤ 58`: Gate 0 outputs `w_a`, the unique extra guess wire is
`α₀ = w_a ⊕ o_{i₀}`, and no 1- or 2-gate circuit over these wires computes `w_b`. -/
lemma card57_allMix_gate0Out_D58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {r_b : Fin c.size} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) (hr0 : 0 < c.size)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨0, hr0⟩)
    (hrb : 1 ≤ r_b.val) (hb_out : c.outputs b = Cslib.Circuits.Wire.gate r_b)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hα₀_val : ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)) :
    False := sorry

/-- `(r_a, r_b) = (1, 2)` with Gate 0's guess input inside `J` (so Gate 0 is
`boolBin isXor₀ o_{i₀} w_{m₀}`). -/
lemma card57_allMix_out12_inJ_impossible {obs : u64 → u64} {rs : List ℕ}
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
    False := sorry

/-- `(r_a, r_b) = (1, 2)`, `α₀ ∉ J`, `D ≤ 58`, Gate 0 is `o_{i₀} ∧ α₀`. -/
lemma card57_allMix_out12_outJ_D58_and_impossible {obs : u64 → u64} {rs : List ℕ}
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
    False := sorry

/-- `(r_a, r_b) = (1, 2)`, `α₀ ∉ J`, `D ≤ 58`, Gate 0 is `o_{i₀} ⊕ α₀`. -/
lemma card57_allMix_out12_outJ_D58_xor_impossible {obs : u64 → u64} {rs : List ℕ}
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
    False := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card57_allMix_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGc : (G_const c).card = 0) (hGo : (G_obs c).card = 0) (hGg : (G_guess c).card = 0)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False :=
by
  classical
  -- =========================================================================
  -- Elementary bit facts on the test words `B0 r`, `B1 r`
  -- =========================================================================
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
  have hge5_of_notMem : ∀ {k : Fin 64},
      k ∉ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → 5 ≤ k.val := by
    intro k hk
    have hiff : k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    exact Nat.le_of_not_lt (mt hiff.mpr hk)
  -- =========================================================================
  -- The inversion witness and how it traces inputs and outputs
  -- =========================================================================
  let W : InvWitness obs rs c := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩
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
  -- Every input index is either an observation bit or a guess digit.
  have hinput_class : ∀ idx : Fin (64 + digitWidth rs),
      (∃ i : Fin 64, idx = Fin.castAdd (digitWidth rs) i) ∨
        (∃ j : Fin (digitWidth rs), idx = Fin.natAdd 64 j) := by
    intro idx
    by_cases hlt : idx.val < 64
    · exact Or.inl ⟨⟨idx.val, hlt⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨idx.val - 64, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
  -- =========================================================================
  -- Gate structure: wires read by gate `r` precede it, and nonconstant gates are binary
  -- =========================================================================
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
  -- =========================================================================
  -- Step s1: every gate is mixed, `2 ≤ c.size`, and `|J| = 57`
  -- =========================================================================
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
  have hGmix : ∀ r : Fin c.size, r ∈ G_mix c := by
    have huniv : G_mix c = Finset.univ :=
      Finset.eq_univ_of_card (G_mix c) (by rw [Fintype.card_fin]; omega)
    intro r; rw [huniv]; exact Finset.mem_univ r
  -- A mixed output is a gate output.
  have hmix_gate : ∀ k ∈ S_mix c, ∃ r : Fin c.size, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    have hmem : wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k) :=
      (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok] at hmem
      obtain ⟨i, hi, hilt⟩ := hmem.1
      obtain ⟨j, hj, hjge⟩ := hmem.2
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi hj
      subst hi; subst hj; omega
    | gate r => exact ⟨r, rfl⟩
  have hmixLe : (S_mix c).card ≤ c.size := by
    have hsub : (S_mix c).image c.outputs ⊆
        (Finset.univ : Finset (Fin c.size)).image
          (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨r, hr⟩ := hmix_gate k hk
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h),
      Finset.card_univ, Fintype.card_fin] at hcard
  have hc0 : 0 < c.size := by omega
  have hGg0 : G_guess c = ∅ := Finset.card_eq_zero.mp hGg
  have hSin : ∀ k ∈ S_guess c,
      ∃ j : Fin (digitWidth rs), c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok] at hmem
      obtain ⟨t, ht, htge⟩ := hmem.2
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
      rw [ht] at htge
      refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
      congr 1; exact Fin.ext (by simp [Fin.natAdd]; omega)
    | gate r =>
      rw [hok] at hmem
      have hr : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩
      rw [hGg0] at hr; exact (Finset.notMem_empty r hr).elim
  have hJcard : (guessInIndices c).card = 57 := by
    rw [← h57]
    symm
    refine Finset.card_bij (fun k hk => (hSin k hk).choose) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (hSin k hk).choose_spec⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      exact hinj (by rw [(hSin k₁ hk₁).choose_spec, (hSin k₂ hk₂).choose_spec, heq])
    · intro j hj
      obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hj
      have hkS : k ∈ S_guess c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, ?_⟩
        · rw [hk]; rintro ⟨t, ht, htlt⟩
          rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
          subst ht; simp only [Fin.val_natAdd] at htlt; omega
        · rw [hk]
          exact ⟨Fin.natAdd 64 j,
            by rw [Cslib.Circuits.Program.wireSupport_input]; exact Finset.mem_singleton_self _,
            by simp [Fin.val_natAdd]⟩
      refine ⟨k, hkS, ?_⟩
      have hval := congrArg Fin.val
        (Cslib.Circuits.Wire.input.inj (hk.symm.trans (hSin k hkS).choose_spec))
      simp only [Fin.val_natAdd] at hval
      exact Fin.ext (by omega)
  -- =========================================================================
  -- Step s1: the two mixed outputs `a, b`, ordered by gate index
  -- =========================================================================
  have hmix_ge5 : ∀ k ∈ S_mix c, 5 ≤ k.val := by
    intro k hk
    apply hge5_of_notMem
    rw [← hobsEq]
    intro hmem
    exact (Finset.mem_filter.mp hmem).2.2 (Finset.mem_filter.mp hk).2.2
  obtain ⟨a, b, ra, rb, ha5, hb5, hab, hrab, ha_out, hb_out⟩ :
      ∃ (a b : Fin 64) (ra rb : Fin c.size), 5 ≤ a.val ∧ 5 ≤ b.val ∧ a ≠ b ∧
        ra.val < rb.val ∧ c.outputs a = Cslib.Circuits.Wire.gate ra ∧
        c.outputs b = Cslib.Circuits.Wire.gate rb := by
    obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp hmix2
    have hx : x ∈ S_mix c := by rw [hS]; simp
    have hy : y ∈ S_mix c := by rw [hS]; simp
    obtain ⟨rx, hrx⟩ := hmix_gate x hx
    obtain ⟨ry, hry⟩ := hmix_gate y hy
    have hne : rx.val ≠ ry.val := by
      intro h
      have : rx = ry := Fin.ext h
      subst this
      exact hxy (hinj (hrx.trans hry.symm))
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, y, rx, ry, hmix_ge5 x hx, hmix_ge5 y hy, hxy, hlt, hrx, hry⟩
    · exact ⟨y, x, ry, rx, hmix_ge5 y hy, hmix_ge5 x hx, Ne.symm hxy, hgt, hry, hrx⟩
  -- Every direct guess output is a high seed bit distinct from `a` and `b`.
  have hJ_spec : ∀ j ∈ guessInIndices c,
      ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨_, m, hm_out⟩ := Finset.mem_filter.mp hj
    have hm_guess : wireUsesGuess c (c.outputs m) := by
      rw [hm_out]
      exact ⟨Fin.natAdd 64 j,
        by rw [Cslib.Circuits.Program.wireSupport_input]; exact Finset.mem_singleton_self _,
        by simp [Fin.val_natAdd]⟩
    have hm5 : 5 ≤ m.val := by
      apply hge5_of_notMem
      rw [← hobsEq]
      intro hmem; exact (Finset.mem_filter.mp hmem).2.2 hm_guess
    have hma : m ≠ a := by
      intro h; subst h; rw [ha_out] at hm_out; cases hm_out
    have hmb : m ≠ b := by
      intro h; subst h; rw [hb_out] at hm_out; cases hm_out
    refine ⟨m, hm5, hma, hmb, fun w => ?_⟩
    rw [← htr_guess w j, ← hm_out, htr_out w m]
  -- =========================================================================
  -- Step s1: Gate 0 reads one observation bit `i₀` and one guess digit `α₀`
  -- =========================================================================
  obtain ⟨isXor₀, i₀, α₀, hg0⟩ : ∃ (isXor₀ : Bool) (i₀ : Fin 64) (α₀ : Fin (digitWidth rs)),
      ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, hc0⟩) =
        boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀) := by
    have hmix0 := (Finset.mem_filter.mp (hGmix ⟨0, hc0⟩)).2
    obtain ⟨isXor, v, v', hv_lt, hv'_lt, hsupp, heval⟩ := hgf2_nonempty ⟨0, hc0⟩ (Or.inl hmix0.1)
    have hinput : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k.val < 0) →
        ∃ idx, u = Cslib.Circuits.Wire.input idx := by
      intro u hu
      cases u with
      | input idx => exact ⟨idx, rfl⟩
      | gate k => exact absurd (hu k rfl) (Nat.not_lt_zero _)
    obtain ⟨idx, rfl⟩ := hinput v hv_lt
    obtain ⟨idx', rfl⟩ := hinput v' hv'_lt
    have hev : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, hc0⟩) =
        boolBin isXor (W.tr w (Cslib.Circuits.Wire.input idx))
          (W.tr w (Cslib.Circuits.Wire.input idx')) := fun w => heval (W.env w)
    obtain ⟨tO, htO, htOlt⟩ := hmix0.1
    obtain ⟨tG, htG, htGge⟩ := hmix0.2
    rw [hsupp, Finset.mem_union, Cslib.Circuits.Program.wireSupport_input,
      Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton, Finset.mem_singleton]
      at htO htG
    rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases hinput_class idx' with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · exfalso
      rcases htG with rfl | rfl <;> simp at htGge <;> omega
    · exact ⟨isXor, i, j', fun w => by rw [hev w, htr_obs w i, htr_guess w j']⟩
    · exact ⟨isXor, i', j, fun w => by
        rw [hev w, htr_obs w i', htr_guess w j, hboolBin_comm]⟩
    · exfalso
      rcases htO with rfl | rfl <;> simp at htOlt
  have hforceJ := hforce1 _ hJcard
  rcases (show ra.val = 0 ∨ (ra.val = 1 ∧ rb.val = 2 ∧ c.size = 3) by omega) with
    hra0 | ⟨hra1, hrb2, hc3⟩
  · -- =======================================================================
    -- Step s2: Gate 0 outputs `w_a`
    -- =======================================================================
    have hra : ra = ⟨0, hc0⟩ := Fin.ext hra0
    have hval_a : ∀ w : u64,
        w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀) := by
      intro w; rw [← htr_out w a, ha_out, hra]; exact hg0 w
    -- An AND gate cannot produce the high bit `w_a`: kill it on `B1`.
    have hX : isXor₀ = true := by
      cases hX : isXor₀
      · exfalso
        obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
        have h := hval_a (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
        rw [hX, hallOnes_xor_true r a ha5, hr] at h
        simp [boolBin] at h
      · rfl
    have hα_val : ∀ w : u64,
        W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) := by
      intro w
      rw [hval_a w, hX]
      simp only [boolBin, ↓reduceIte]
      cases (obs w).getLsbD i₀.val <;> cases W.digit w α₀ <;> rfl
    -- The guess digit of Gate 0 is not a direct output: `o_{i₀}` is not `w_a ⊕ w_m` on `B0`.
    have hαJ : α₀ ∉ guessInIndices c := by
      intro hmem
      obtain ⟨m, hm5, -, -, hmd⟩ := hJ_spec α₀ hmem
      obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i₀ i₀
      have h := hα_val (BitVec.ofNat 64 r.val)
      rw [hmd, hofNat_false r m hm5, hofNat_false r a ha5, hr] at h
      simp at h
    rcases hforceJ with hD | hzero
    · exact card57_allMix_gate0Out_D58_impossible W hobs hsize hGmix hD hJcard
        (fun j hj => by
          obtain ⟨m, hm5, -, hmb, hmd⟩ := hJ_spec j hj
          exact ⟨m, hm5, hmb, hmd⟩)
        ha5 hb5 hab hc0 (by rw [ha_out, hra]) (by omega) hb_out hαJ hα_val
    · -- All-ones forcing fails on `B1 r` with `o_{i₀} = 0`: the extra digit would be `1`.
      obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i₀ i₀
      have hJtrue : ∀ j ∈ guessInIndices c,
          digitBits rs (W.guess (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)) j = true := by
        intro j hj
        obtain ⟨m, hm5, -, -, hmd⟩ := hJ_spec j hj
        exact (hmd _).trans (hallOnes_xor_true r m hm5)
      have h1 := hzero _ hJtrue α₀ hαJ
      have h2 := hα_val (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
      change digitBits rs (W.guess (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)) α₀ = _ at h2
      rw [h1, hallOnes_xor_true r a ha5, hr] at h2
      simp at h2
  · -- =======================================================================
    -- Step s8: outputs at gates 1 and 2; dispatch on `α₀ ∈ J` and the forcing disjunct
    -- =======================================================================
    have hra : ra = ⟨1, by omega⟩ := Fin.ext hra1
    have hrb : rb = ⟨2, by omega⟩ := Fin.ext hrb2
    by_cases hαJ : α₀ ∈ guessInIndices c
    · obtain ⟨m₀, hm₀5, hm₀a, hm₀b, hm₀d⟩ := hJ_spec α₀ hαJ
      exact card57_allMix_out12_inJ_impossible W hobs hc3 hGmix hJcard hJ_spec ha5 hb5 hab
        hm₀5 hm₀a hm₀b (by rw [ha_out, hra]) (by rw [hb_out, hrb])
        (fun w => by rw [hg0 w, hm₀d w]) hforceJ
    · rcases hforceJ with hD | hzero
      · cases hX : isXor₀
        · exact card57_allMix_out12_outJ_D58_and_impossible W hobs hc3 hGmix hD hJcard hJ_spec
            ha5 hb5 hab (by rw [ha_out, hra]) (by rw [hb_out, hrb]) hαJ
            (fun w => by rw [hg0 w, hX]; rfl)
        · exact card57_allMix_out12_outJ_D58_xor_impossible W hobs hc3 hGmix hD hJcard hJ_spec
            ha5 hb5 hab (by rw [ha_out, hra]) (by rw [hb_out, hrb]) hαJ
            (fun w => by rw [hg0 w, hX]; rfl)
      · -- Step s5 (inline): on the slice `H` where every `J`-digit is one, all-ones forcing
        -- makes every other digit zero, so every wire before Gate 1 is `0`, `1`, or some `o_i`,
        -- and no single gate over those computes `w_a`.
        let H : u64 → Prop := fun w => ∀ j ∈ guessInIndices c, W.digit w j = true
        have hH_B1 : ∀ r : Fin 32, H (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) := by
          intro r j hj
          obtain ⟨m, hm5, -, -, hmd⟩ := hJ_spec j hj
          exact (hmd _).trans (hallOnes_xor_true r m hm5)
        have hH_star : H (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val) := by
          intro j hj
          obtain ⟨m, -, hma, -, hmd⟩ := hJ_spec j hj
          have hne : a.val ≠ m.val := fun h => hma (Fin.ext h.symm)
          rw [hmd, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_twoPow]
          simp [m.isLt, hne]
        have hstar_a : (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val).getLsbD a.val = false := by
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_twoPow]
          simp [a.isLt]
        have hH_out : ∀ w, H w → ∀ e ∉ guessInIndices c, W.digit w e = false :=
          fun w hw e he => hzero (W.guess w) hw e he
        have hcls : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
            (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 1) →
            ∃ i : Fin 64, (∀ w, H w → W.tr w v = false) ∨ (∀ w, H w → W.tr w v = true) ∨
              ∀ w, H w → W.tr w v = (obs w).getLsbD i.val := by
          intro v hv
          cases v with
          | input idx =>
            rcases hinput_class idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨i, Or.inr (Or.inr fun w _ => htr_obs w i)⟩
            · by_cases hj : j ∈ guessInIndices c
              · exact ⟨i₀, Or.inr (Or.inl fun w hw => (htr_guess w j).trans (hw j hj))⟩
              · exact ⟨i₀, Or.inl fun w hw => (htr_guess w j).trans (hH_out w hw j hj)⟩
          | gate k =>
            have hk : k = ⟨0, hc0⟩ := Fin.ext (by show k.val = 0; have := hv k rfl; omega)
            subst hk
            refine ⟨i₀, ?_⟩
            cases hX : isXor₀
            · left; intro w hw; rw [hg0 w, hX, hH_out w hw α₀ hαJ]; simp [boolBin]
            · right; right
              intro w hw; rw [hg0 w, hX, hH_out w hw α₀ hαJ]; simp [boolBin]
        have hg1 := (Finset.mem_filter.mp (hGmix ⟨1, by omega⟩)).2
        obtain ⟨isXor₁, u, u', hu_lt, hu'_lt, -, heval⟩ :=
          hgf2_nonempty ⟨1, by omega⟩ (Or.inl hg1.1)
        have hwa : ∀ w : u64, w.getLsbD a.val = boolBin isXor₁ (W.tr w u) (W.tr w u') := by
          intro w; rw [← htr_out w a, ha_out, hra]; exact heval (W.env w)
        -- Test words: `B1 r` (in `H`, `w_a = 1`) with suitable obs bits, and
        -- `allOnes ⊕ 2^a` (in `H`, `w_a = 0`).
        obtain ⟨i, hf | hf | hf⟩ := hcls u hu_lt <;>
          obtain ⟨j, hg | hg | hg⟩ := hcls u' hu'_lt <;>
          cases isXor₁ <;>
          first
          | (obtain ⟨r, hr1, hr2⟩ := hobs.pair_00_B1 i j
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1, hr2] at h
             simp [boolBin] at h; done)
          | (obtain ⟨r, hr1, -⟩ := hobs.pair_00_B1 i i
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1] at h
             simp [boolBin] at h; done)
          | (obtain ⟨r, hr1, -⟩ := hobs.pair_00_B1 j j
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1] at h
             simp [boolBin] at h; done)
          | (have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (0 : Fin 32).val)
             rw [hf _ (hH_B1 0), hg _ (hH_B1 0), hallOnes_xor_true 0 a ha5] at h
             simp [boolBin] at h; done)
          | (have h := hwa (BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val)
             rw [hf _ hH_star, hg _ hH_star, hstar_a] at h
             simp [boolBin] at h; done)
          | (obtain ⟨r, hr1, -⟩ := hobs.pair_11_B1 i i
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1] at h
             simp [boolBin] at h; done)
          | (obtain ⟨r, hr1, -⟩ := hobs.pair_11_B1 j j
             have h := hwa (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
             rw [hf _ (hH_B1 r), hg _ (hH_B1 r), hallOnes_xor_true r a ha5, hr1] at h
             simp [boolBin] at h; done)
-- [END_PROOF]