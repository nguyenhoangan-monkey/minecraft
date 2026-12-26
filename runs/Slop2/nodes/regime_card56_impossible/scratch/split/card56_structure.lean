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
-- none
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card56_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) :
    c.size = 3 ∧ G_mix c = Finset.univ ∧ S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
    (∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    ∃ J : Finset (Fin D), J.card = 56 ∧
      (∀ j ∈ J, ∃ k ∈ S_guess c, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
      (∀ k ∈ S_guess c, ∃ j ∈ J, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) :=
by
  classical
  -- Input wires have singleton support.
  have H1 : ∀ idx : Fin (64 + D),
      wireUsesObs c (Cslib.Circuits.Wire.input idx) ↔ idx.val < 64 := by
    intro idx
    simp [wireUsesObs, Cslib.Circuits.Program.wireSupport_input]
  have H2 : ∀ idx : Fin (64 + D),
      wireUsesGuess c (Cslib.Circuits.Wire.input idx) ↔ 64 ≤ idx.val := by
    intro idx
    simp [wireUsesGuess, Cslib.Circuits.Program.wireSupport_input]
  -- s1: counting.
  have hO : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hG : (G_mix c).card ≤ c.size := by
    have := Finset.card_le_univ (G_mix c)
    rwa [Fintype.card_fin] at this
  have hO5 : (S_obs c).card = 5 := by omega
  have hM3 : (S_mix c).card = 3 := by omega
  have hG3 : (G_mix c).card = 3 := by omega
  have hsz : c.size = 3 := by omega
  -- s3, s4.
  have hGuniv : G_mix c = Finset.univ :=
    Finset.eq_univ_of_card (G_mix c) (by rw [Fintype.card_fin]; omega)
  have hSobs : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) :=
    Finset.eq_of_subset_of_card_le hobsSub (by rw [hO5]; decide)
  -- s5: mixed outputs are gates.
  have hmixGate : ∀ k ∈ S_mix c, ∃ r, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, H1, H2] at hmem
      omega
    | gate r => exact ⟨r, rfl⟩
  -- s6: every gate is a mixed output.
  have hgates : ∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = Cslib.Circuits.Wire.gate r := by
    let T := (S_mix c).image c.outputs
    let Gs : Finset (Cslib.Circuits.Wire (64 + D) c.size) :=
      (Finset.univ : Finset (Fin c.size)).image Cslib.Circuits.Wire.gate
    have hsub : T ⊆ Gs := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨r, hr⟩ := hmixGate k hk
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
    have hT : T.card = (S_mix c).card := Finset.card_image_of_injective _ hinj
    have hGs : Gs.card = c.size := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h),
        Finset.card_univ, Fintype.card_fin]
    have heq : T = Gs := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro r
    have : Cslib.Circuits.Wire.gate r ∈ T := by
      rw [heq]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    exact Finset.mem_image.mp this
  -- s7: guess-only outputs are digit inputs.
  have hdig : ∀ k ∈ S_guess c, ∃ j : Fin D,
      c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, H1, H2] at hmem
      refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
      congr 1
      exact Fin.ext (by simp; omega)
    | gate r =>
      rw [hok] at hmem
      have hr : r ∈ G_mix c := by rw [hGuniv]; exact Finset.mem_univ r
      exact absurd (Finset.mem_filter.mp hr).2.1 hmem.1
  -- s8, s9.
  let J : Finset (Fin D) := Finset.univ.filter (fun j : Fin D =>
    ∃ k ∈ S_guess c, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))
  have hJcard : J.card = (S_guess c).card := by
    symm
    refine Finset.card_bij (fun k hk => (hdig k hk).choose) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, (hdig k hk).choose_spec⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      exact hinj (by rw [(hdig k₁ hk₁).choose_spec, (hdig k₂ hk₂).choose_spec, heq])
    · intro j hj
      obtain ⟨_, k, hk, hkj⟩ := Finset.mem_filter.mp hj
      refine ⟨k, hk, ?_⟩
      have hval := congrArg Fin.val
        (Cslib.Circuits.Wire.input.inj ((hdig k hk).choose_spec.symm.trans hkj))
      simp only [Fin.val_natAdd] at hval
      exact Fin.ext (by omega)
  refine ⟨hsz, hGuniv, hSobs, hgates, J, by rw [hJcard, hcard56], ?_, ?_⟩
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro k hk
    obtain ⟨j, hj⟩ := hdig k hk
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, k, hk, hj⟩, hj⟩
-- [END_PROOF]
