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
theorem card57_oneObs_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGo1 : (G_obs c).card = 1)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False :=
by
  -- =========================================================================
  -- Shared elementary BitVec / Bool / obsMask helpers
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
  have htwoPow_self : ∀ k : Fin 64, (BitVec.twoPow 64 k.val).getLsbD k.val = true := by
    intro k; rw [BitVec.getLsbD_twoPow]; simp [k.isLt]
  have htwoPow_ne : ∀ (k m : Fin 64), m ≠ k →
      (BitVec.twoPow 64 k.val).getLsbD m.val = false := by
    intro k m hne; rw [BitVec.getLsbD_twoPow]; simp [Fin.val_ne_of_ne hne.symm]
  have hge5_of_notMem : ∀ {k : Fin 64},
      k ∉ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → 5 ≤ k.val := by
    intro k hk
    have hiff : k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    exact Nat.le_of_not_lt (mt hiff.mpr hk)

  -- =========================================================================
  -- Step 1 (`s1`): Pure GF(2) circuit structural extraction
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

  -- Program wire-ordering, trace, support, and binary gate decomposition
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

  -- Step 1.1: Gate-class cardinalities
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
  have hmixSub : (S_mix c).image c.outputs ⊆
      (G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    have hmem : wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k) :=
      (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok] at hmem
      obtain ⟨i, hi, hilt⟩ := hmem.1
      obtain ⟨j, hj, hjge⟩ := hmem.2
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi hj
      subst hi; subst hj; omega
    | gate r =>
      rw [hok] at hmem
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩
  have hmixLe : (S_mix c).card ≤ (G_mix c).card := by
    have hcard := Finset.card_le_card hmixSub
    rwa [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)] at hcard
  have hGmix2 : (G_mix c).card = 2 := by omega
  have hGc0 : G_const c = ∅ := Finset.card_eq_zero.mp (by omega)
  have hGg0 : G_guess c = ∅ := Finset.card_eq_zero.mp (by omega)

  -- Step 1.2: |guessInIndices c| = 57
  have hSin : ∀ k ∈ S_guess c,
      ∃ j : Fin (digitWidth rs), c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok] at hmem
      obtain ⟨t, ht, htge⟩ := hmem.2
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
      subst ht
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

  -- Step 1.3: Name r_o, r_0 < r_1, and mixed outputs a, b
  obtain ⟨r_o, hr_o_eq⟩ := Finset.card_eq_one.mp hGo1
  obtain ⟨r₀, r₁, hr₀₁_lt, hGmix_eq⟩ :
      ∃ r₀ r₁ : Fin c.size, r₀ < r₁ ∧ G_mix c = {r₀, r₁} := by
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hGmix2
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u, v, hlt, heq⟩
    · exact ⟨v, u, hgt, by rw [heq, Finset.pair_comm]⟩
  have hmixImgEq : (S_mix c).image c.outputs =
      (G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs)) :=
    Finset.eq_of_subset_of_card_le hmixSub (by
      rw [Finset.card_image_of_injective _ hinj,
        Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)]
      omega)
  have hr₀_mem : r₀ ∈ G_mix c := by rw [hGmix_eq]; simp
  have hr₁_mem : r₁ ∈ G_mix c := by rw [hGmix_eq]; simp
  have hr_o_mem : r_o ∈ G_obs c := by rw [hr_o_eq]; simp
  obtain ⟨a, haS, ha_out⟩ : ∃ a ∈ S_mix c, c.outputs a = Cslib.Circuits.Wire.gate r₀ := by
    have : Cslib.Circuits.Wire.gate r₀ ∈ (S_mix c).image c.outputs := by
      rw [hmixImgEq]; exact Finset.mem_image.mpr ⟨r₀, hr₀_mem, rfl⟩
    exact Finset.mem_image.mp this
  obtain ⟨b, hbS, hb_out⟩ : ∃ b ∈ S_mix c, c.outputs b = Cslib.Circuits.Wire.gate r₁ := by
    have : Cslib.Circuits.Wire.gate r₁ ∈ (S_mix c).image c.outputs := by
      rw [hmixImgEq]; exact Finset.mem_image.mpr ⟨r₁, hr₁_mem, rfl⟩
    exact Finset.mem_image.mp this
  have hab : a ≠ b := by
    intro h; subst h
    have := Cslib.Circuits.Wire.gate.inj (ha_out.symm.trans hb_out)
    exact ne_of_lt hr₀₁_lt this
  have ha : 5 ≤ a.val := by
    apply hge5_of_notMem
    rw [← hobsEq]
    intro hmem
    exact (Finset.mem_filter.mp hmem).2.2 (Finset.mem_filter.mp haS).2.2
  have hb : 5 ≤ b.val := by
    apply hge5_of_notMem
    rw [← hobsEq]
    intro hmem
    exact (Finset.mem_filter.mp hmem).2.2 (Finset.mem_filter.mp hbS).2.2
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
      intro h; subst h; rw [ha_out] at hm_out; exact Cslib.Circuits.Wire.noConfusion hm_out
    have hmb : m ≠ b := by
      intro h; subst h; rw [hb_out] at hm_out; exact Cslib.Circuits.Wire.noConfusion hm_out
    refine ⟨m, hm5, hma, hmb, fun w => ?_⟩
    rw [← htr_guess w j, ← hm_out, htr_out w m]

  -- Helper: classify any gate k by its support
  have hgate_class : ∀ k : Fin c.size, k = r_o ∨ k = r₀ ∨ k = r₁ := by
    intro k
    by_cases hO : wireUsesObs c (Cslib.Circuits.Wire.gate k)
    · by_cases hG : wireUsesGuess c (Cslib.Circuits.Wire.gate k)
      · have hk : k ∈ G_mix c := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hO, hG⟩
        rw [hGmix_eq, Finset.mem_insert, Finset.mem_singleton] at hk
        exact Or.inr hk
      · have hk : k ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hO, hG⟩
        rw [hr_o_eq, Finset.mem_singleton] at hk
        exact Or.inl hk
    · by_cases hG : wireUsesGuess c (Cslib.Circuits.Wire.gate k)
      · have hk : k ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hO, hG⟩
        rw [hGg0] at hk; exact (Finset.notMem_empty k hk).elim
      · have hk : k ∈ G_const c := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hO, hG⟩
        rw [hGc0] at hk; exact (Finset.notMem_empty k hk).elim

  -- Step 1.5: Shape of r_o (works for any position r_o ∈ Fin 3)
  have hr_o_props := (Finset.mem_filter.mp hr_o_mem).2
  obtain ⟨isXor_o, vo1, vo2, hvo1_lt, hvo2_lt, hvo_supp, hvo_eval⟩ :=
    hgf2_nonempty r_o (Or.inl hr_o_props.1)
  have hro_arg_obs : ∀ (v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < r_o.val) →
      c.program.wireSupport v ⊆ c.program.wireSupport (Cslib.Circuits.Wire.gate r_o) →
      ∃ i : Fin 64, v = Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i) := by
    intro v hv_lt hv_sub
    have hv_ng : ¬ wireUsesGuess c v := by
      rintro ⟨t, ht, htge⟩
      exact hr_o_props.2 ⟨t, hv_sub ht, htge⟩
    cases v with
    | input idx =>
      by_cases hlt : idx.val < 64
      · exact ⟨⟨idx.val, hlt⟩, by congr 1; exact Fin.ext rfl⟩
      · exfalso
        exact hv_ng ⟨idx, by rw [Cslib.Circuits.Program.wireSupport_input]; exact Finset.mem_singleton_self _,
          by omega⟩
    | gate k =>
      exfalso
      have hklt : k.val < r_o.val := hv_lt k rfl
      rcases hgate_class k with rfl | rfl | rfl
      · omega
      · exact hv_ng (Finset.mem_filter.mp hr₀_mem).2.2
      · exact hv_ng (Finset.mem_filter.mp hr₁_mem).2.2
  obtain ⟨p, hp⟩ := hro_arg_obs vo1 hvo1_lt (by rw [hvo_supp]; exact Finset.subset_union_left)
  obtain ⟨q, hq⟩ := hro_arg_obs vo2 hvo2_lt (by rw [hvo_supp]; exact Finset.subset_union_right)
  have hro_val : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate r_o) =
      boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val) := by
    intro w
    change c.program.trace gf2Interp (W.env w) (Cslib.Circuits.Wire.gate r_o) = _
    rw [hvo_eval (W.env w), hp, hq]
    exact congrArg₂ (boolBin isXor_o) (htr_obs w p) (htr_obs w q)

  -- Step 1.6: Shape of earliest mixed gate r₀
  have hr₀_props := (Finset.mem_filter.mp hr₀_mem).2
  obtain ⟨isXor₀, u0, v0, hu0_lt, hv0_lt, h0_supp, h0_eval⟩ :=
    hgf2_nonempty r₀ (Or.inl hr₀_props.1)
  have hr₀_earlier_gate : ∀ k : Fin c.size, k.val < r₀.val → k = r_o := by
    intro k hklt
    rcases hgate_class k with h | rfl | rfl
    · exact h
    · omega
    · have : r₀.val < r₁.val := hr₀₁_lt; omega
  have h0_guess_or : wireUsesGuess c u0 ∨ wireUsesGuess c v0 := by
    obtain ⟨t, ht, htge⟩ := hr₀_props.2
    rw [h0_supp, Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact Or.inl ⟨t, ht, htge⟩
    · exact Or.inr ⟨t, ht, htge⟩
  have h0_extract : ∀ (ug vo : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      (∀ k : Fin c.size, ug = Cslib.Circuits.Wire.gate k → k.val < r₀.val) →
      (∀ k : Fin c.size, vo = Cslib.Circuits.Wire.gate k → k.val < r₀.val) →
      c.program.wireSupport (Cslib.Circuits.Wire.gate r₀) =
        c.program.wireSupport ug ∪ c.program.wireSupport vo →
      wireUsesGuess c ug →
      (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.tr w ug) (W.tr w vo)) →
      ∃ (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool),
        ((∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
          (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧
        (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.digit w α₀) (Y₀ w)) := by
    intro ug vo hug_lt hvo_lt hsupp hug_g heval_a
    obtain ⟨α₀, hα₀_eq⟩ : ∃ α₀ : Fin (digitWidth rs),
        ug = Cslib.Circuits.Wire.input (Fin.natAdd 64 α₀) := by
      cases ug with
      | input idx =>
        obtain ⟨t, ht, htge⟩ := hug_g
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
        subst ht
        refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
        congr 1; exact Fin.ext (by simp [Fin.natAdd]; omega)
      | gate k =>
        exfalso
        have hk : k = r_o := hr₀_earlier_gate k (hug_lt k rfl)
        subst hk
        exact hr_o_props.2 hug_g
    have hvo_obs : wireUsesObs c vo := by
      obtain ⟨t, ht, htlt⟩ := hr₀_props.1
      rw [hsupp, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exfalso
        rw [hα₀_eq, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
        subst ht; simp only [Fin.val_natAdd] at htlt; omega
      · exact ⟨t, ht, htlt⟩
    refine ⟨α₀, fun w => W.tr w vo, ?_, fun w => ?_⟩
    · cases vo with
      | input idx =>
        obtain ⟨t, ht, htlt⟩ := hvo_obs
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
        subst ht
        left
        refine ⟨⟨idx.val, htlt⟩, fun w => ?_⟩
        have hidx : idx = Fin.castAdd (digitWidth rs) ⟨idx.val, htlt⟩ := Fin.ext rfl
        rw [hidx]; exact htr_obs w ⟨idx.val, htlt⟩
      | gate k =>
        have hk : k = r_o := hr₀_earlier_gate k (hvo_lt k rfl)
        subst hk
        exact Or.inr hro_val
    · rw [heval_a w, hα₀_eq, htr_guess w α₀]
  obtain ⟨α₀, Y₀, hY₀, hval₀⟩ : ∃ (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool),
      ((∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
        (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧
      (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.digit w α₀) (Y₀ w)) := by
    have hev_a : ∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.tr w u0) (W.tr w v0) := by
      intro w
      rw [← htr_out w a, ha_out]
      exact h0_eval (W.env w)
    rcases h0_guess_or with hu_g | hv_g
    · exact h0_extract u0 v0 hu0_lt hv0_lt h0_supp hu_g hev_a
    · exact h0_extract v0 u0 hv0_lt hu0_lt (by rw [h0_supp, Finset.union_comm]) hv_g
        (fun w => (hev_a w).trans (hboolBin_comm isXor₀ _ _))

  -- Step 1.7: Shape of second mixed gate r₁
  have hr₁_props := (Finset.mem_filter.mp hr₁_mem).2
  obtain ⟨isXor₁, u1, v1, hu1_lt, hv1_lt, _, h1_eval⟩ :=
    hgf2_nonempty r₁ (Or.inl hr₁_props.1)
  let f : u64 → Bool := fun w => W.tr w u1
  let g : u64 → Bool := fun w => W.tr w v1
  have hval₁ : ∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (f w) (g w) := by
    intro w
    rw [← htr_out w b, hb_out]
    exact h1_eval (W.env w)
  have hr₁_wire_shape : ∀ (z : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      (∀ k : Fin c.size, z = Cslib.Circuits.Wire.gate k → k.val < r₁.val) →
      (∃ i : Fin 64, ∀ w : u64, W.tr w z = (obs w).getLsbD i.val) ∨
      (∀ w : u64, W.tr w z = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, W.tr w z = w.getLsbD m.val) ∨
      (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, W.tr w z = W.digit w j) := by
    intro z hz_lt
    cases z with
    | input idx =>
      by_cases hlt : idx.val < 64
      · left
        refine ⟨⟨idx.val, hlt⟩, fun w => ?_⟩
        have hidx : idx = Fin.castAdd (digitWidth rs) ⟨idx.val, hlt⟩ := Fin.ext rfl
        rw [hidx]; exact htr_obs w ⟨idx.val, hlt⟩
      · let j : Fin (digitWidth rs) := ⟨idx.val - 64, by omega⟩
        have hidx : idx = Fin.natAdd 64 j := Fin.ext (by simp [j, Fin.natAdd]; omega)
        by_cases hj : j ∈ guessInIndices c
        · obtain ⟨m, hm5, _, hmb, hmd⟩ := hJ_spec j hj
          right; right; left
          refine ⟨m, hm5, hmb, fun w => ?_⟩
          rw [hidx, htr_guess w j, hmd w]
        · right; right; right
          refine ⟨j, hj, fun w => ?_⟩
          rw [hidx, htr_guess w j]
    | gate k =>
      have hklt : k.val < r₁.val := hz_lt k rfl
      rcases hgate_class k with rfl | rfl | rfl
      · exact Or.inr (Or.inl hro_val)
      · right; right; left
        refine ⟨a, ha, hab, fun w => ?_⟩
        rw [← ha_out, htr_out w a]
      · omega
  have hf_raw := hr₁_wire_shape u1 hu1_lt
  have hg_raw := hr₁_wire_shape v1 hv1_lt

  -- =========================================================================
  -- Step 2 (`s2`): Earliest mixed gate elimination & all-ones forcing
  -- =========================================================================
  have hY₀_false_B1 : ∃ r : Fin 32,
      Y₀ (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = false := by
    rcases hY₀ with ⟨i₀, hi₀⟩ | hY₀_bin
    · obtain ⟨r, hr, _⟩ := hobs.pair_00_B1 i₀ i₀
      exact ⟨r, by rw [hi₀, hr]⟩
    · obtain ⟨r, hrp, hrq⟩ := hobs.pair_00_B1 p q
      refine ⟨r, ?_⟩
      rw [hY₀_bin, hrp, hrq]
      cases isXor_o <;> rfl
  have hisXor₀_true : isXor₀ = true := by
    cases h0 : isXor₀
    · exfalso
      obtain ⟨r, hrY⟩ := hY₀_false_B1
      let w : u64 := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val
      have hwa : w.getLsbD a.val = true := hallOnes_xor_true r a ha
      have hv := hval₀ w
      rw [h0, hwa, hrY] at hv
      simp [boolBin] at hv
    · rfl
  have hα₀_val : ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ Y₀ w) := by
    intro w
    have hv := hval₀ w
    rw [hisXor₀_true] at hv
    simp only [boolBin, ↓reduceIte] at hv
    cases hd : W.digit w α₀ <;> cases hy : Y₀ w <;> simp_all
  have hα₀_notMem : α₀ ∉ guessInIndices c := by
    intro hmem
    obtain ⟨m, hm5, hma, _, hmd⟩ := hJ_spec α₀ hmem
    have hY₀_eq : ∀ w : u64, Y₀ w = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
      intro w
      have h1 := hα₀_val w
      rw [hmd w] at h1
      cases hwa : w.getLsbD a.val <;> cases hwm : w.getLsbD m.val <;> cases hy : Y₀ w <;> simp_all
    have hY₀_B0 : ∀ r : Fin 32, Y₀ (BitVec.ofNat 64 r.val) = false := by
      intro r
      rw [hY₀_eq, hofNat_false r a ha, hofNat_false r m hm5]; rfl
    have hY₀_2a : Y₀ (BitVec.twoPow 64 a.val) = true := by
      rw [hY₀_eq, htwoPow_self a, htwoPow_ne a m hma]; rfl
    rcases hY₀ with ⟨i₀, hi₀⟩ | hY₀_bin
    · obtain ⟨r, hr, _⟩ := hobs.pair_11_B0 i₀ i₀
      have h0 := hY₀_B0 r; rw [hi₀, hr] at h0; exact Bool.noConfusion h0
    · cases hiso : isXor_o
      · obtain ⟨r, hrp, hrq⟩ := hobs.pair_11_B0 p q
        have h0 := hY₀_B0 r
        rw [hY₀_bin, hiso, hrp, hrq] at h0
        simp [boolBin] at h0
      · by_cases hpq : p = q
        · subst hpq
          rw [hY₀_bin, hiso] at hY₀_2a
          simp [boolBin] at hY₀_2a
        · obtain ⟨r, hrp, hrq⟩ := hobs.pair_01_B0 p q hpq
          have h0 := hY₀_B0 r
          rw [hY₀_bin, hiso, hrp, hrq] at h0
          simp [boolBin] at h0
  have hD_le58 : digitWidth rs ≤ 58 := by
    rcases hforce1 (guessInIndices c) hJcard with hD | hF
    · exact hD
    · exfalso
      obtain ⟨r, hrY⟩ := hY₀_false_B1
      let w : u64 := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val
      have hall1 : ∀ j ∈ guessInIndices c, digitBits rs (W.guess w) j = true := by
        intro j hj
        obtain ⟨m, hm5, _, _, hmd⟩ := hJ_spec j hj
        exact (hmd w).trans (hallOnes_xor_true r m hm5)
      have hfalse := hF (W.guess w) hall1 α₀ hα₀_notMem
      have htrue : digitBits rs (W.guess w) α₀ = true := by
        change W.digit w α₀ = true
        rw [hα₀_val w, hallOnes_xor_true r a ha, hrY]; rfl
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse

  -- =========================================================================
  -- Step 3 (`s3`): Unique extra wire collapse
  -- =========================================================================
  have huniq_extra : ∀ j : Fin (digitWidth rs), j ∉ guessInIndices c → j = α₀ := by
    intro j hj
    by_contra hne
    have hjins : j ∉ insert α₀ (guessInIndices c) := by
      rw [Finset.mem_insert, not_or]; exact ⟨hne, hj⟩
    have hle : (insert j (insert α₀ (guessInIndices c))).card ≤ digitWidth rs := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (insert j (insert α₀ (guessInIndices c)))
    rw [Finset.card_insert_of_notMem hjins, Finset.card_insert_of_notMem hα₀_notMem, hJcard] at hle
    omega
  have hcollapse_wire : ∀ {h : u64 → Bool},
      ((∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, h w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
        (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, h w = W.digit w j)) →
      (∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, h w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
      (∀ w : u64, h w = (w.getLsbD a.val ^^ Y₀ w)) := by
    intro h hh
    rcases hh with h1 | h2 | h3 | ⟨j, hj, hjd⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · right; right; right
      have hjeq := huniq_extra j hj
      subst hjeq
      intro w; rw [hjd w, hα₀_val w]
  have hf := hcollapse_wire hf_raw
  have hg := hcollapse_wire hg_raw

  -- =========================================================================
  -- Steps 4–6 (`s4`, `s5`, `s6`, `s7`): Dispatch on `isXor₁` and `isXor_o`
  -- =========================================================================
  cases hisXor₁ : isXor₁
  · -- Step 4 (`s4`): `r₁ = AND` refuted from factor `f` on `B₁ ∪ {2^b}`
    have hf_true : ∀ w : u64, w.getLsbD b.val = true → f w = true := by
      intro w hwb
      have hv := hval₁ w
      rw [hisXor₁, hwb] at hv
      simp only [boolBin, Bool.false_eq_true, ↓reduceIte] at hv
      cases hfw : f w
      · rw [hfw, Bool.false_and] at hv; exact Bool.noConfusion hv
      · rfl
    have hf_B1 : ∀ r : Fin 32, f (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = true :=
      fun r => hf_true _ (hallOnes_xor_true r b hb)
    have hf_2b : f (BitVec.twoPow 64 b.val) = true :=
      hf_true _ (htwoPow_self b)
    rcases hf with ⟨i, hi⟩ | hfo | ⟨m, _, hmb, hm⟩ | hfa
    · obtain ⟨r, hr, _⟩ := hobs.pair_00_B1 i i
      have h1 := hf_B1 r; rw [hi, hr] at h1; exact Bool.noConfusion h1
    · obtain ⟨r, hrp, hrq⟩ := hobs.pair_00_B1 p q
      have h1 := hf_B1 r; rw [hfo, hrp, hrq] at h1
      cases isXor_o <;> simp [boolBin] at h1
    · rw [hm, htwoPow_ne b m hmb] at hf_2b
      exact Bool.noConfusion hf_2b
    · have hY₀_B1_false : ∀ r : Fin 32,
          Y₀ (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = false := by
        intro r
        have h1 := hf_B1 r
        rw [hfa, hallOnes_xor_true r a ha] at h1
        cases hy : Y₀ (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) <;> simp_all
      rcases hY₀ with ⟨i₀, hi₀⟩ | hY₀_bin
      · obtain ⟨r, hr, _⟩ := hobs.pair_11_B1 i₀ i₀
        have h0 := hY₀_B1_false r; rw [hi₀, hr] at h0; exact Bool.noConfusion h0
      · cases hiso : isXor_o
        · obtain ⟨r, hrp, hrq⟩ := hobs.pair_11_B1 p q
          have h0 := hY₀_B1_false r
          rw [hY₀_bin, hiso, hrp, hrq] at h0
          simp [boolBin] at h0
        · by_cases hpq : p = q
          · subst hpq
            rw [hfa, hY₀_bin, hiso, htwoPow_ne b a hab] at hf_2b
            simp [boolBin] at hf_2b
          · obtain ⟨r, hrp, hrq⟩ := hobs.pair_01_B1 p q hpq
            have h0 := hY₀_B1_false r
            rw [hY₀_bin, hiso, hrp, hrq] at h0
            simp [boolBin] at h0
  · -- `r₁ = XOR`: split on `isXor_o`
    cases hisXor_o : isXor_o
    · -- Step 6 (`s6`): `r₁ = XOR`, `r_o = AND` refuted on `B₀ ∪ {2^b}`
      let InTest : u64 → Prop :=
        fun w => (∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = BitVec.twoPow 64 b.val
      have htest_high_false : ∀ {m : Fin 64}, 5 ≤ m.val → m ≠ b →
          ∀ {w : u64}, InTest w → w.getLsbD m.val = false := by
        intro m hm5 hmb w hw
        rcases hw with ⟨r, rfl⟩ | rfl
        · exact hofNat_false r m hm5
        · exact htwoPow_ne b m hmb
      have hwire_test_form : ∀ {h : u64 → Bool},
          ((∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
            (∀ w : u64, h w = boolBin false ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
            (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
            (∀ w : u64, h w = (w.getLsbD a.val ^^ Y₀ w))) →
          (∀ w : u64, InTest w → h w = false) ∨
          (∃ i : Fin 64, ∀ w : u64, InTest w → h w = (obs w).getLsbD i.val) ∨
          (∀ w : u64, InTest w → h w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) := by
        intro h hh
        rcases hh with ⟨i, hi⟩ | hbin | ⟨m, hm5, hmb, hm⟩ | hfa
        · exact Or.inr (Or.inl ⟨i, fun w _ => hi w⟩)
        · exact Or.inr (Or.inr fun w _ => hbin w)
        · exact Or.inl fun w hw => by rw [hm w, htest_high_false hm5 hmb hw]
        · rcases hY₀ with ⟨i₀, hi₀⟩ | hY₀_bin
          · right; left
            refine ⟨i₀, fun w hw => ?_⟩
            rw [hfa w, htest_high_false ha hab hw, Bool.false_xor, hi₀ w]
          · right; right
            intro w hw
            rw [hfa w, htest_high_false ha hab hw, Bool.false_xor, hY₀_bin w, hisXor_o]
            rfl
      rw [hisXor_o] at hf hg
      have hfT := hwire_test_form hf
      have hgT := hwire_test_form hg
      have hxor_B0 : ∀ r : Fin 32,
          (f (BitVec.ofNat 64 r.val) ^^ g (BitVec.ofNat 64 r.val)) = false := by
        intro r
        have hv := hval₁ (BitVec.ofNat 64 r.val)
        rw [hisXor₁, hofNat_false r b hb] at hv
        exact hv.symm
      have hxor_2b : (f (BitVec.twoPow 64 b.val) ^^ g (BitVec.twoPow 64 b.val)) = true := by
        have hv := hval₁ (BitVec.twoPow 64 b.val)
        rw [hisXor₁, htwoPow_self b] at hv
        exact hv.symm
      have hrefute_O_A : ∀ (l : Fin 64),
          (∀ r : Fin 32,
            (((obs (BitVec.ofNat 64 r.val)).getLsbD p.val &&
              (obs (BitVec.ofNat 64 r.val)).getLsbD q.val) ^^
              (obs (BitVec.ofNat 64 r.val)).getLsbD l.val) = false) →
          ((((obs (BitVec.twoPow 64 b.val)).getLsbD p.val &&
            (obs (BitVec.twoPow 64 b.val)).getLsbD q.val) ^^
            (obs (BitVec.twoPow 64 b.val)).getLsbD l.val) = true) → False := by
        intro l hB0 h2b
        by_cases hpl : p ≠ l
        · obtain ⟨r, hrp, hrl⟩ := hobs.pair_01_B0 p l hpl
          have h0 := hB0 r; rw [hrp, hrl] at h0; simp at h0
        · push_neg at hpl; subst hpl
          by_cases hql : q ≠ p
          · obtain ⟨r, hrq, hrp⟩ := hobs.pair_01_B0 q p hql
            have h0 := hB0 r; rw [hrq, hrp] at h0; simp at h0
          · push_neg at hql; subst hql
            simp at h2b
      rcases hfT with hfZ | ⟨i, hfO⟩ | hfA
      · rcases hgT with hgZ | ⟨j, hgO⟩ | hgA
        · rw [hfZ _ (Or.inr rfl), hgZ _ (Or.inr rfl)] at hxor_2b; exact Bool.noConfusion hxor_2b
        · obtain ⟨r, hr, _⟩ := hobs.pair_11_B0 j j
          have h0 := hxor_B0 r
          rw [hfZ _ (Or.inl ⟨r, rfl⟩), hgO _ (Or.inl ⟨r, rfl⟩), hr] at h0
          exact Bool.noConfusion h0
        · obtain ⟨r, hrp, hrq⟩ := hobs.pair_11_B0 p q
          have h0 := hxor_B0 r
          rw [hfZ _ (Or.inl ⟨r, rfl⟩), hgA _ (Or.inl ⟨r, rfl⟩), hrp, hrq] at h0
          exact Bool.noConfusion h0
      · rcases hgT with hgZ | ⟨j, hgO⟩ | hgA
        · obtain ⟨r, hr, _⟩ := hobs.pair_11_B0 i i
          have h0 := hxor_B0 r
          rw [hfO _ (Or.inl ⟨r, rfl⟩), hgZ _ (Or.inl ⟨r, rfl⟩), hr] at h0
          exact Bool.noConfusion h0
        · by_cases hij : i = j
          · subst hij
            rw [hfO _ (Or.inr rfl), hgO _ (Or.inr rfl), Bool.xor_self] at hxor_2b
            exact Bool.noConfusion hxor_2b
          · obtain ⟨r, hri, hrj⟩ := hobs.pair_01_B0 i j hij
            have h0 := hxor_B0 r
            rw [hfO _ (Or.inl ⟨r, rfl⟩), hgO _ (Or.inl ⟨r, rfl⟩), hri, hrj] at h0
            exact Bool.noConfusion h0
        · exact hrefute_O_A i
            (fun r => by
              have h0 := hxor_B0 r
              rw [hfO _ (Or.inl ⟨r, rfl⟩), hgA _ (Or.inl ⟨r, rfl⟩), Bool.xor_comm] at h0
              exact h0)
            (by
              rw [hfO _ (Or.inr rfl), hgA _ (Or.inr rfl), Bool.xor_comm] at hxor_2b
              exact hxor_2b)
      · rcases hgT with hgZ | ⟨j, hgO⟩ | hgA
        · obtain ⟨r, hrp, hrq⟩ := hobs.pair_11_B0 p q
          have h0 := hxor_B0 r
          rw [hfA _ (Or.inl ⟨r, rfl⟩), hgZ _ (Or.inl ⟨r, rfl⟩), hrp, hrq] at h0
          exact Bool.noConfusion h0
        · exact hrefute_O_A j
            (fun r => by
              have h0 := hxor_B0 r
              rw [hfA _ (Or.inl ⟨r, rfl⟩), hgO _ (Or.inl ⟨r, rfl⟩)] at h0
              exact h0)
            (by
              rw [hfA _ (Or.inr rfl), hgO _ (Or.inr rfl)] at hxor_2b
              exact hxor_2b)
        · rw [hfA _ (Or.inr rfl), hgA _ (Or.inr rfl), Bool.xor_self] at hxor_2b
          exact Bool.noConfusion hxor_2b
    · -- Step 5 (`s5`): `r₁ = XOR`, `r_o = XOR` refuted via `hobs.lin_indep` on `seed64` + `2^b`
      have hgf2Dot_obsMask : ∀ (L : List (Fin 64)) (v : u64),
          gf2InnerProduct (obsMask L) v =
            L.foldr (fun i acc => v.getLsbD i.val ^^ acc) false := by
        intro L v
        induction L with
        | nil => exact gf2Dot_zero v
        | cons i L ih =>
          show gf2InnerProduct (BitVec.twoPow 64 i.val ^^^ obsMask L) v = _
          rw [gf2Dot_xor, gf2Dot_unit, ih, List.foldr_cons]
      have hobsMask_append : ∀ (L₁ L₂ : List (Fin 64)),
          obsMask (L₁ ++ L₂) = obsMask L₁ ^^^ obsMask L₂ := by
        intro L₁ L₂
        induction L₁ with
        | nil =>
          change obsMask L₂ = 0#64 ^^^ obsMask L₂
          rw [BitVec.zero_xor]
        | cons i L₁ ih =>
          change BitVec.twoPow 64 i.val ^^^ obsMask (L₁ ++ L₂) =
            (BitVec.twoPow 64 i.val ^^^ obsMask L₁) ^^^ obsMask L₂
          rw [ih, BitVec.xor_assoc]
      have hobsMask_weight_le : ∀ (L : List (Fin 64)),
          (Finset.univ.filter (fun t : Fin 64 => (obsMask L).getLsbD t.val = true)).card ≤
            L.length := by
        intro L
        induction L with
        | nil => simp [obsMask]
        | cons i L ih =>
          calc _ ≤ (insert i (Finset.univ.filter (fun t : Fin 64 =>
                  (obsMask L).getLsbD t.val = true))).card := by
                apply Finset.card_le_card
                intro t ht
                rw [Finset.mem_filter] at ht
                change ((BitVec.twoPow 64 i.val ^^^ obsMask L).getLsbD t.val = true) at ht
                rw [BitVec.getLsbD_xor] at ht
                rw [Finset.mem_insert, Finset.mem_filter]
                by_cases hti : i = t
                · exact Or.inl hti.symm
                · right
                  refine ⟨Finset.mem_univ t, ?_⟩
                  rw [htwoPow_ne i t (Ne.symm hti), Bool.false_xor] at ht
                  exact ht
            _ ≤ _ := (Finset.card_insert_le _ _).trans (by simp only [List.length_cons]; omega)
      have hlin_wire : ∀ {h : u64 → Bool},
          ((∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
            (∀ w : u64, h w = boolBin true ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
            (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
            (∀ w : u64, h w = (w.getLsbD a.val ^^ Y₀ w))) →
          ∃ (L T : List (Fin 64)),
            L.length ≤ 2 ∧
            (∀ m ∈ T, 5 ≤ m.val ∧ m ≠ b) ∧
            ∀ w : u64, h w =
              (gf2InnerProduct (obsMask L) (obs w) ^^
                T.foldr (fun m acc => w.getLsbD m.val ^^ acc) false) := by
        intro h hh
        rcases hh with ⟨i, hi⟩ | hbin | ⟨m, hm5, hmb, hm⟩ | hfa
        · refine ⟨[i], [], by simp, by simp, fun w => ?_⟩
          rw [hi w, hgf2Dot_obsMask]; simp
        · refine ⟨[p, q], [], by simp, by simp, fun w => ?_⟩
          rw [hbin w, hgf2Dot_obsMask]; simp [boolBin]
        · refine ⟨[], [m], by simp, by simp [hm5, hmb], fun w => ?_⟩
          rw [hm w, hgf2Dot_obsMask]; simp
        · rcases hY₀ with ⟨i₀, hi₀⟩ | hY₀_bin
          · refine ⟨[i₀], [a], by simp, by simp [ha, hab], fun w => ?_⟩
            rw [hfa w, hi₀ w, hgf2Dot_obsMask]; simp [Bool.xor_comm]
          · refine ⟨[p, q], [a], by simp, by simp [ha, hab], fun w => ?_⟩
            rw [hfa w, hY₀_bin w, hisXor_o, hgf2Dot_obsMask]
            simp [boolBin, Bool.xor_comm]
      rw [hisXor_o] at hf hg
      obtain ⟨L₁, T₁, hL₁, hT₁, hf_lin⟩ := hlin_wire hf
      obtain ⟨L₂, T₂, hL₂, hT₂, hg_lin⟩ := hlin_wire hg
      let L : List (Fin 64) := L₁ ++ L₂
      let T : List (Fin 64) := T₁ ++ T₂
      have hL_len : L.length ≤ 4 := by simp [L]; omega
      have hT_prop : ∀ m ∈ T, 5 ≤ m.val ∧ m ≠ b := by
        intro m hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact hT₁ m hm1
        · exact hT₂ m hm2
      have hfoldT_append : ∀ (w : u64) (A B : List (Fin 64)),
          (A ++ B).foldr (fun m acc => w.getLsbD m.val ^^ acc) false =
            (A.foldr (fun m acc => w.getLsbD m.val ^^ acc) false ^^
              B.foldr (fun m acc => w.getLsbD m.val ^^ acc) false) := by
        intro w A B
        induction A with
        | nil => simp
        | cons x xs ih => simp [ih, Bool.xor_assoc]
      have hwb_lin : ∀ w : u64,
          w.getLsbD b.val =
            (gf2InnerProduct (obsMask L) (obs w) ^^
              T.foldr (fun m acc => w.getLsbD m.val ^^ acc) false) := by
        intro w
        have hv := hval₁ w
        rw [hisXor₁, hf_lin w, hg_lin w] at hv
        simp only [boolBin, ↓reduceIte] at hv
        rw [hv, show obsMask L = obsMask L₁ ^^^ obsMask L₂ from hobsMask_append L₁ L₂,
          gf2Dot_xor, hfoldT_append]
        generalize gf2InnerProduct (obsMask L₁) (obs w) = x₁
        generalize gf2InnerProduct (obsMask L₂) (obs w) = x₂
        generalize T₁.foldr (fun m acc => w.getLsbD m.val ^^ acc) false = y₁
        generalize T₂.foldr (fun m acc => w.getLsbD m.val ^^ acc) false = y₂
        cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl
      have hseed64_high : ∀ (r : Fin 64) (k : Fin 64), 5 ≤ k.val →
          (seed64 r).getLsbD k.val = decide (32 ≤ r.val) := by
        intro r k hk
        unfold seed64
        by_cases hlt : r.val < 32
        · rw [if_pos hlt, decide_eq_false (by omega)]
          exact hofNat_false ⟨r.val, hlt⟩ k hk
        · rw [if_neg hlt, decide_eq_true (by omega)]
          exact hallOnes_xor_true ⟨r.val - 32, by omega⟩ k hk
      have hfoldT_seed64 : ∀ (r : Fin 64) (U : List (Fin 64)),
          (∀ m ∈ U, 5 ≤ m.val) →
          U.foldr (fun m acc => (seed64 r).getLsbD m.val ^^ acc) false =
            (decide (U.length % 2 = 1) && decide (32 ≤ r.val)) := by
        intro r U hU
        induction U with
        | nil => simp
        | cons m U ih =>
          simp only [List.foldr_cons, List.length_cons]
          rw [hseed64_high r m (hU m (List.mem_cons_self ..)),
            ih (fun x hx => hU x (List.mem_cons_of_mem m hx))]
          have hmod : (U.length + 1) % 2 = 1 ↔ U.length % 2 ≠ 1 := by omega
          cases hd : decide (32 ≤ r.val) <;> by_cases hp : U.length % 2 = 1 <;>
            simp [hp, show (U.length + 1) % 2 = 1 ↔ U.length % 2 ≠ 1 from hmod]
      let chi : Bool := decide (T.length % 2 = 0)
      have hlin_eq : ∀ r : Fin 64,
          (gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ false ^^
            (chi && decide (32 ≤ r.val))) = false := by
        intro r
        have hv := hwb_lin (seed64 r)
        rw [hseed64_high r b hb, hfoldT_seed64 r T (fun m hm => (hT_prop m hm).1)] at hv
        change (gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ false ^^
          (decide (T.length % 2 = 0) && decide (32 ≤ r.val))) = false
        have hpar : T.length % 2 = 0 ∨ T.length % 2 = 1 := by omega
        rcases hpar with h0 | h1
        · simp [h0] at hv ⊢
          cases hdot : gf2InnerProduct (obsMask L) (obs (seed64 r)) <;>
            cases hd : decide (32 ≤ r.val) <;> simp_all
        · simp [h1] at hv ⊢
          cases hdot : gf2InnerProduct (obsMask L) (obs (seed64 r)) <;>
            cases hd : decide (32 ≤ r.val) <;> simp_all
      have hwt : (Finset.univ.filter (fun i : Fin 64 => (obsMask L).getLsbD i.val = true)).card +
          false.toNat + chi.toNat ≤ 6 := by
        have h1 := hobsMask_weight_le L
        have h2 : chi.toNat ≤ 1 := by cases chi <;> decide
        simp only [Bool.toNat_false]
        omega
      have hmask0 : obsMask L = 0#64 := (hobs.lin_indep (obsMask L) false chi hwt hlin_eq).1
      -- Refute globally at 2^b
      have hv2b := hwb_lin (BitVec.twoPow 64 b.val)
      rw [hmask0, gf2Dot_zero, Bool.false_xor, htwoPow_self b] at hv2b
      have hfoldT_2b : ∀ (U : List (Fin 64)), (∀ m ∈ U, m ≠ b) →
          U.foldr (fun m acc => (BitVec.twoPow 64 b.val).getLsbD m.val ^^ acc) false = false := by
        intro U hU
        induction U with
        | nil => rfl
        | cons m U ih =>
          simp only [List.foldr_cons]
          rw [htwoPow_ne b m (hU m (List.mem_cons_self ..)), Bool.false_xor,
            ih (fun x hx => hU x (List.mem_cons_of_mem m hx))]
      rw [hfoldT_2b T (fun m hm => (hT_prop m hm).2)] at hv2b
      exact Bool.noConfusion hv2b
-- [END_PROOF]