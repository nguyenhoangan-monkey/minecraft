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

def trueBits (rs : List ℕ) (g : Fin rs.prod) : Finset (Fin (digitWidth rs)) :=
  Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)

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

theorem mixed_gate_semantics {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (G : u64 → Fin rs.prod)
    (hG : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (G w))) = w)
    (out : Fin c.size → Fin 64)
    (hout : ∀ r : Fin c.size, c.outputs (out r) = Cslib.Circuits.Wire.gate r)
    (r : Fin c.size) (hr : r ∈ G_mix c) :
    ∃ (isXor : Bool) (f f' : u64 → Bool),
      (∀ w : u64, w.getLsbD (out r).val = boolBin isXor (f w) (f' w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f w = digitBits rs (G w) j)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f' w = digitBits rs (G w) j)) ∧
      (((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val)) ∨
       ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val))) :=
by
  classical
  -- Topological order: a program line only reads strictly earlier gates.
  have wire_lt : ∀ {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) a (j : Fin g),
      (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r := by
    intro n g p
    induction p with
    | empty => intro r; exact r.elim0
    | @gate g q line ih =>
      intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (g + 1),
            l = line.mapWires (Cslib.Circuits.Wire.Renaming.castSucc).apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < Fin.last g := by
          rintro _ rfl a j h
          change (Cslib.Circuits.Wire.Renaming.castSucc).apply (line.wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : line.wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_last j'
        exact key _ (Cslib.Circuits.Program.lines_gate_last q line)
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (g + 1),
            l = (q.lines r').mapWires (Cslib.Circuits.Wire.Renaming.castSucc).apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < r'.castSucc := by
          rintro _ rfl a j h
          change (Cslib.Circuits.Wire.Renaming.castSucc).apply ((q.lines r').wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : (q.lines r').wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
        exact key _ (Cslib.Circuits.Program.lines_gate_castSucc q line r')
  -- Gate `r` uses an observation input.
  have hO : wireUsesObs c (Cslib.Circuits.Wire.gate r) := (Finset.mem_filter.mp hr).2.1
  -- Every output wire evaluates to the corresponding bit of `w` (the circuit inverts `obs`).
  have T1 : ∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (c.outputs k) =
        w.getLsbD k.val := by
    intro w k
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hG w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  -- Support and value of gate `r` through its program line.
  have hs : c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
    show c.program.eval _ _ r = _
    rw [← Cslib.Circuits.Program.lines_eval]
    rfl
  have hv : ∀ x : Fin (64 + digitWidth rs) → Bool,
      c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        gf2Interp (c.program.lines r).op
          (fun a => c.program.trace gf2Interp x ((c.program.lines r).wires a)) := by
    intro x
    show c.program.eval gf2Interp x r = _
    rw [← Cslib.Circuits.Program.lines_eval]
    rfl
  have ho : ∀ a (k : Fin c.size), (c.program.lines r).wires a = Cslib.Circuits.Wire.gate k →
      k.val < r.val :=
    fun a k h => wire_lt c.program r a k h
  -- Each earlier wire is an observation bit, a guess digit, or an earlier gate output bit.
  have classify : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k.val < r.val) →
      ((∃ i : Fin 64, ∀ w : u64,
          c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64,
          c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64,
          c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u = digitBits rs (G w) j)) ∧
      (wireUsesObs c u →
        ((∃ i : Fin 64, ∀ w : u64,
            c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64,
            c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u =
              w.getLsbD (out q).val))) := by
    intro u hu
    cases u with
    | input ι =>
      by_cases h : ι.val < 64
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 64, ι = Fin.castAdd (digitWidth rs) i :=
          ⟨⟨ι.val, h⟩, Fin.ext (by simp)⟩
        have hval : ∀ w : u64,
            c.program.trace gf2Interp (inputWires rs (obs w) (G w))
              (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) =
              (obs w).getLsbD i.val := by
          intro w
          rw [Cslib.Circuits.Program.trace_input, inputWires_castAdd]
          rfl
        exact ⟨Or.inl ⟨i, hval⟩, fun _ => Or.inl ⟨i, hval⟩⟩
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j :=
          ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp; omega)⟩
        have hval : ∀ w : u64,
            c.program.trace gf2Interp (inputWires rs (obs w) (G w))
              (Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) = digitBits rs (G w) j := by
          intro w
          rw [Cslib.Circuits.Program.trace_input, inputWires_natAdd]
        refine ⟨Or.inr (Or.inr ⟨j, hval⟩), fun hU => ?_⟩
        exfalso
        obtain ⟨t, ht, hlt⟩ := hU
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
        subst ht
        rw [Fin.val_natAdd] at hlt
        omega
    | gate q =>
      have hq : q.val < r.val := hu q rfl
      have hval : ∀ w : u64,
          c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (Cslib.Circuits.Wire.gate q) =
            w.getLsbD (out q).val := by
        intro w
        rw [← hout q]
        exact T1 w (out q)
      exact ⟨Or.inr (Or.inl ⟨q, hq, hval⟩), fun _ => Or.inr ⟨q, hq, hval⟩⟩
  -- Case on the operation of gate `r`.
  generalize c.program.lines r = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  have hbi2 : ∀ (ws : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size)
      (t : Fin (64 + digitWidth rs)),
      t ∈ Finset.univ.biUnion (fun a : Fin 2 => c.program.wireSupport (ws a)) →
        t ∈ c.program.wireSupport (ws 0) ∨ t ∈ c.program.wireSupport (ws 1) := by
    intro ws t ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    obtain ⟨a, ha⟩ := ht
    match a, ha with
    | ⟨0, _⟩, ha => exact Or.inl ha
    | ⟨1, _⟩, ha => exact Or.inr ha
  have hobs2 : ∀ (ws' : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
        Finset.univ.biUnion (fun a : Fin 2 => c.program.wireSupport (ws' a)) →
      wireUsesObs c (ws' 0) ∨ wireUsesObs c (ws' 1) := by
    intro ws' hs'
    obtain ⟨t, ht, hlt⟩ := hO
    rw [hs'] at ht
    rcases hbi2 ws' t ht with h0 | h1
    · exact Or.inl ⟨t, h0, hlt⟩
    · exact Or.inr ⟨t, h1, hlt⟩
  cases op with
  | const b =>
    exfalso
    obtain ⟨t, ht, -⟩ := hO
    rw [hs] at ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    obtain ⟨a, -⟩ := ht
    exact Fin.elim0 a
  | xor =>
    obtain ⟨A0, O0⟩ := classify (ws 0) (ho 0)
    obtain ⟨A1, O1⟩ := classify (ws 1) (ho 1)
    refine ⟨true,
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 0),
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 1),
      fun w => ?_, A0, A1, (hobs2 ws hs).imp O0 O1⟩
    rw [← T1 w (out r), hout r, hv]
    rfl
  | and =>
    obtain ⟨A0, O0⟩ := classify (ws 0) (ho 0)
    obtain ⟨A1, O1⟩ := classify (ws 1) (ho 1)
    refine ⟨false,
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 0),
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 1),
      fun w => ?_, A0, A1, (hobs2 ws hs).imp O0 O1⟩
    rw [← T1 w (out r), hout r, hv]
    rfl

theorem gate_step_extra_wire {obs : u64 → u64} (hobs : DecObsProps11 obs) {D : ℕ}
    (U : u64 → Fin D → Bool) (K : Finset (Fin D)) (Gs : Finset (Fin 64)) (t : Fin 64)
    (ht : 5 ≤ t.val) (hGs : ∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ t)
    (hK : ∀ j ∈ K, ∃ s : u64 → Bool,
      (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
      s (BitVec.twoPow 64 t.val) = false ∧
      (∃ ε : Bool, ∀ r : Fin 32,
        s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
      ((∀ w : u64, U w j = s w) ∨
        ∃ i : Fin 64, ∀ w : u64, U w j = (s w ^^ (obs w).getLsbD i.val)))
    (isXor : Bool) (f f' : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f w = U w j))
    (hf' : (∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f' w = U w j))
    (hobsUse : ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val)) ∨
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val)))
    (hval : ∀ w : u64, w.getLsbD t.val = boolBin isXor (f w) (f' w)) :
    ∃ α : Fin D, α ∉ K ∧
      ((∃ i : Fin 64, ∀ w : u64, U w α = (w.getLsbD t.val ^^ (obs w).getLsbD i.val)) ∨
       (∃ g ∈ Gs, ∀ w : u64, U w α = (w.getLsbD t.val ^^ w.getLsbD g.val))) :=
by
  have pair_pattern_lo {obs : u64 → u64} (hobs : DecObsProps11 obs)
      (i j : Fin 64) (bi bj : Bool) (hij : i ≠ j) :
      ∃ r : Fin 32,
        (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
        (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = bj := by
    cases bi <;> cases bj
    · exact hobs.pair_00_B0 i j
    · exact hobs.pair_01_B0 i j hij
    · obtain ⟨r, hrj, hri⟩ := hobs.pair_01_B0 j i hij.symm
      exact ⟨r, hri, hrj⟩
    · exact hobs.pair_11_B0 i j

  have pair_pattern_hi {obs : u64 → u64} (hobs : DecObsProps11 obs)
      (i j : Fin 64) (bi bj : Bool) (hij : i ≠ j) :
      ∃ r : Fin 32,
        (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
        (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = bj := by
    cases bi <;> cases bj
    · exact hobs.pair_00_B1 i j
    · exact hobs.pair_01_B1 i j hij
    · obtain ⟨r, hrj, hri⟩ := hobs.pair_01_B1 j i hij.symm
      exact ⟨r, hri, hrj⟩
    · exact hobs.pair_11_B1 i j

  classical
  -- Seed facts: bit values of the test points at high positions.
  have SF1 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
    intro k hk r
    have hr : r.val < 2 ^ k.val :=
      lt_of_lt_of_le r.isLt (le_trans (by norm_num : 32 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by norm_num) hk))
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hr, Bool.and_false]
  have SF2 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true := by
    intro k hk r
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, SF1 k hk r]
    simp [k.isLt]
  have SF3 : ∀ k : Fin 64, k ≠ t → (BitVec.twoPow 64 t.val).getLsbD k.val = false := by
    intro k hkt
    have hv : t.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hkt)
    rw [BitVec.getLsbD_twoPow]
    simp [hv]
  have SF4 : (BitVec.twoPow 64 t.val).getLsbD t.val = true := by
    rw [BitVec.getLsbD_twoPow]
    simp [t.isLt]
  have partner : ∀ i : Fin 64, ∃ i' : Fin 64, i ≠ i' := by
    intro i
    by_cases hi : i = 0
    · exact ⟨1, by rw [hi]; decide⟩
    · exact ⟨0, hi⟩
  -- (s3) An AND gate with a `t`-known argument never computes `w_t`: test at `2^t`, or at the
  -- upper seed where the obs part agrees with the constant value of `s`.
  have andF : ∀ h h' : u64 → Bool,
      (∃ s : u64 → Bool,
        (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
        s (BitVec.twoPow 64 t.val) = false ∧
        (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
        ((∀ w : u64, h w = s w) ∨
          ∃ i : Fin 64, ∀ w : u64, h w = (s w ^^ (obs w).getLsbD i.val))) →
      (∀ w : u64, w.getLsbD t.val = (h w && h' w)) → False := by
    rintro h h' ⟨s, -, hT, ⟨ε, hU⟩, hF⟩ hv
    rcases hF with e | ⟨i, e⟩
    · have := hv (BitVec.twoPow 64 t.val)
      rw [SF4, e, hT, Bool.false_and] at this
      exact absurd this (by decide)
    · obtain ⟨i', hi'⟩ := partner i
      obtain ⟨r, hri, -⟩ := pair_pattern_hi hobs i i' ε ε hi'
      have := hv (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
      rw [SF2 t ht r, e, hU r, hri, Bool.xor_self, Bool.false_and] at this
      exact absurd this (by decide)
  -- (s4) An XOR of two `t`-known wires never computes `w_t`: test at `2^t` when the obs parts
  -- cancel, otherwise at a lower seed from `pair_pattern_lo` where they do not.
  have xorF : ∀ h h' : u64 → Bool,
      (∃ s : u64 → Bool,
        (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
        s (BitVec.twoPow 64 t.val) = false ∧
        (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
        ((∀ w : u64, h w = s w) ∨
          ∃ i : Fin 64, ∀ w : u64, h w = (s w ^^ (obs w).getLsbD i.val))) →
      (∃ s : u64 → Bool,
        (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
        s (BitVec.twoPow 64 t.val) = false ∧
        (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
        ((∀ w : u64, h' w = s w) ∨
          ∃ i : Fin 64, ∀ w : u64, h' w = (s w ^^ (obs w).getLsbD i.val))) →
      (∀ w : u64, w.getLsbD t.val = (h w ^^ h' w)) → False := by
    rintro h h' ⟨s, hL, hT, -, hF⟩ ⟨s', hL', hT', -, hF'⟩ hv
    rcases hF with e | ⟨i, e⟩ <;> rcases hF' with e' | ⟨k, e'⟩
    · have := hv (BitVec.twoPow 64 t.val)
      rw [SF4, e, e', hT, hT'] at this
      exact absurd this (by decide)
    · obtain ⟨k', hk'⟩ := partner k
      obtain ⟨r, hrk, -⟩ := pair_pattern_lo hobs k k' true true hk'
      have := hv (BitVec.ofNat 64 r.val)
      rw [SF1 t ht r, e, e', hL r, hL' r, hrk] at this
      exact absurd this (by decide)
    · obtain ⟨i', hi'⟩ := partner i
      obtain ⟨r, hri, -⟩ := pair_pattern_lo hobs i i' true true hi'
      have := hv (BitVec.ofNat 64 r.val)
      rw [SF1 t ht r, e, e', hL r, hL' r, hri] at this
      exact absurd this (by decide)
    · by_cases hik : i = k
      · subst hik
        have := hv (BitVec.twoPow 64 t.val)
        rw [SF4, e, e', hT, hT'] at this
        simp at this
      · obtain ⟨r, hri, hrk⟩ := pair_pattern_lo hobs i k true false hik
        have := hv (BitVec.ofNat 64 r.val)
        rw [SF1 t ht r, e, e', hL r, hL' r, hri, hrk] at this
        exact absurd this (by decide)
  -- (s2) Certificates: obs bits, earlier outputs and digits in `K` are `t`-known.
  have K1 : ∀ a : u64 → Bool, (∃ i : Fin 64, ∀ w : u64, a w = (obs w).getLsbD i.val) →
      ∃ s : u64 → Bool,
        (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
        s (BitVec.twoPow 64 t.val) = false ∧
        (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
        ((∀ w : u64, a w = s w) ∨
          ∃ i : Fin 64, ∀ w : u64, a w = (s w ^^ (obs w).getLsbD i.val)) := by
    rintro a ⟨i, hi⟩
    exact ⟨fun _ => false, fun _ => rfl, rfl, ⟨false, fun _ => rfl⟩,
      Or.inr ⟨i, fun w => by rw [hi w, Bool.false_xor]⟩⟩
  have K2 : ∀ a : u64 → Bool, (∃ g ∈ Gs, ∀ w : u64, a w = w.getLsbD g.val) →
      ∃ s : u64 → Bool,
        (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
        s (BitVec.twoPow 64 t.val) = false ∧
        (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
        ((∀ w : u64, a w = s w) ∨
          ∃ i : Fin 64, ∀ w : u64, a w = (s w ^^ (obs w).getLsbD i.val)) := by
    rintro a ⟨g, hg, hag⟩
    obtain ⟨hg5, hgt⟩ := hGs g hg
    exact ⟨fun w => w.getLsbD g.val, SF1 g hg5, SF3 g hgt, ⟨true, SF2 g hg5⟩, Or.inl hag⟩
  have K3 : ∀ (a : u64 → Bool) (j : Fin D), j ∈ K → (∀ w : u64, a w = U w j) →
      ∃ s : u64 → Bool,
        (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
        s (BitVec.twoPow 64 t.val) = false ∧
        (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
        ((∀ w : u64, a w = s w) ∨
          ∃ i : Fin 64, ∀ w : u64, a w = (s w ^^ (obs w).getLsbD i.val)) := by
    intro a j hj haj
    obtain ⟨s, hL, hT, hU, hF⟩ := hK j hj
    refine ⟨s, hL, hT, hU, ?_⟩
    rcases hF with e | ⟨i, e⟩
    · exact Or.inl (fun w => (haj w).trans (e w))
    · exact Or.inr ⟨i, fun w => (haj w).trans (e w)⟩
  -- (s5) Core claim when the second argument `b` is an obs bit or an earlier output.
  have core : ∀ a b : u64 → Bool,
      ((∃ i : Fin 64, ∀ w : u64, a w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, a w = w.getLsbD g.val) ∨
        (∃ j : Fin D, ∀ w : u64, a w = U w j)) →
      ((∃ i : Fin 64, ∀ w : u64, b w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, b w = w.getLsbD g.val)) →
      (∀ w : u64, w.getLsbD t.val = boolBin isXor (a w) (b w)) →
      ∃ α : Fin D, α ∉ K ∧
        ((∃ i : Fin 64, ∀ w : u64, U w α = (w.getLsbD t.val ^^ (obs w).getLsbD i.val)) ∨
         (∃ g ∈ Gs, ∀ w : u64, U w α = (w.getLsbD t.val ^^ w.getLsbD g.val))) := by
    intro a b ha hb hab
    have hbK := hb.elim (K1 b) (K2 b)
    cases isXor
    · exact (andF b a hbK (fun w => by rw [hab w]; simp [boolBin, Bool.and_comm])).elim
    · have hx : ∀ w : u64, w.getLsbD t.val = (a w ^^ b w) := fun w => by
        rw [hab w]; simp [boolBin]
      rcases ha with ha | ha | ⟨j, hj⟩
      · exact (xorF a b (K1 a ha) hbK hx).elim
      · exact (xorF a b (K2 a ha) hbK hx).elim
      · by_cases hjK : j ∈ K
        · exact (xorF a b (K3 a j hjK hj) hbK hx).elim
        · refine ⟨j, hjK, ?_⟩
          have hU : ∀ w : u64, U w j = (w.getLsbD t.val ^^ b w) := fun w => by
            rw [hx w, ← hj w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          rcases hb with ⟨i, hi⟩ | ⟨g, hg, hbg⟩
          · exact Or.inl ⟨i, fun w => by rw [hU w, hi w]⟩
          · exact Or.inr ⟨g, hg, fun w => by rw [hU w, hbg w]⟩
  -- (s6) By `hobsUse` one argument is an obs bit or earlier output; swap if needed.
  rcases hobsUse with hfo | hf'o
  · exact core f' f hf' hfo (fun w => by
      rw [hval w]; cases isXor <;> simp [boolBin, Bool.and_comm, Bool.xor_comm])
  · exact core f f' hf hf'o hval

theorem card56_final_count {obs : u64 → u64} (hobs : DecObsProps11 obs) {rs : List ℕ}
    (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (G : u64 → Fin rs.prod) (Sg : Finset (Fin 64)) (hSgcard : Sg.card = 56)
    (hSg5 : ∀ k ∈ Sg, 5 ≤ k.val)
    (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 56)
    (hJ : ∀ j ∈ J, ∃ k ∈ Sg, ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val)
    (hcov : ∀ k ∈ Sg, ∃ j : Fin (digitWidth rs), ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val)
    (a b e : Fin 64) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (he : 5 ≤ e.val)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (haS : a ∉ Sg) (hbS : b ∉ Sg) (heS : e ∉ Sg)
    (α0 α1 α2 : Fin (digitWidth rs)) (hα0 : α0 ∉ J) (hα1 : α1 ∉ insert α0 J)
    (hα2 : α2 ∉ insert α1 (insert α0 J)) (i0 : Fin 64)
    (h0 : ∀ w : u64, digitBits rs (G w) α0 = (w.getLsbD a.val ^^ (obs w).getLsbD i0.val))
    (h1 : (∃ i1 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α1 = (w.getLsbD b.val ^^ (obs w).getLsbD i1.val)) ∨
      (∀ w : u64, digitBits rs (G w) α1 = (w.getLsbD b.val ^^ w.getLsbD a.val)))
    (h2 : (∃ i2 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α2 = (w.getLsbD e.val ^^ (obs w).getLsbD i2.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD a.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD b.val))) :
    False :=
by
  have pair_pattern_lo {obs : u64 → u64} (hobs : DecObsProps11 obs)
      (i j : Fin 64) (bi bj : Bool) (hij : i ≠ j) :
      ∃ r : Fin 32,
        (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
        (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = bj := by
    cases bi <;> cases bj
    · exact hobs.pair_00_B0 i j
    · exact hobs.pair_01_B0 i j hij
    · obtain ⟨r, hrj, hri⟩ := hobs.pair_01_B0 j i hij.symm
      exact ⟨r, hri, hrj⟩
    · exact hobs.pair_11_B0 i j

  have pair_pattern_hi {obs : u64 → u64} (hobs : DecObsProps11 obs)
      (i j : Fin 64) (bi bj : Bool) (hij : i ≠ j) :
      ∃ r : Fin 32,
        (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
        (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = bj := by
    cases bi <;> cases bj
    · exact hobs.pair_00_B1 i j
    · exact hobs.pair_01_B1 i j hij
    · obtain ⟨r, hrj, hri⟩ := hobs.pair_01_B1 j i hij.symm
      exact ⟨r, hri, hrj⟩
    · exact hobs.pair_11_B1 i j

  classical
  -- Seed facts: lower seeds `r < 32` vanish at every bit `≥ 5`; upper seeds are `1` there.
  have SF1 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
    intro k hk r
    have hr : r.val < 2 ^ k.val :=
      lt_of_lt_of_le r.isLt (le_trans (by norm_num : 32 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by norm_num) hk))
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hr, Bool.and_false]
  have SF2 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true := by
    intro k hk r
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, SF1 k hk r]
    simp [k.isLt]
  -- Every index has a distinct partner, so the pair-pattern fields apply to a single index.
  have partner : ∀ i : Fin 64, ∃ i' : Fin 64, i ≠ i' := by
    intro i
    by_cases h : i.val = 0
    · exact ⟨1, fun h' => by rw [h'] at h; simp at h⟩
    · exact ⟨0, fun h' => h (by rw [h']; rfl)⟩
  -- Width count: `J` and the three fresh digits give `59 ≤ digitWidth rs`.
  have hD : 59 ≤ digitWidth rs := by
    have h3 : (insert α2 (insert α1 (insert α0 J))).card = 59 := by
      rw [Finset.card_insert_of_notMem hα2, Finset.card_insert_of_notMem hα1,
        Finset.card_insert_of_notMem hα0, hJcard]
    have := Finset.card_le_univ (insert α2 (insert α1 (insert α0 J)))
    rw [Fintype.card_fin] at this
    omega
  -- Capacity count: a guess with 58 true digits contradicts `hsupp` and `rs.prod ≤ 2 ^ 58`.
  have capacity : ∀ (g : Fin rs.prod) (T : Finset (Fin (digitWidth rs))), T.card = 58 →
      (∀ j ∈ T, digitBits rs g j = true) → False := by
    intro g T hT hTtrue
    have hsub : T ⊆ trueBits rs g := by
      intro j hj
      simp only [trueBits, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hTtrue j hj
    have hn : 58 ≤ (trueBits rs g).card := hT ▸ Finset.card_le_card hsub
    obtain ⟨hs1, hs2⟩ := hsupp g
    have hle : (trueBits rs g).card ≤ 58 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hs1.trans hprod)
    have heq : (trueBits rs g).card = 58 := by omega
    have hlt := hs2 (by omega)
    rw [heq] at hlt
    exact absurd (lt_of_lt_of_le hlt hprod) (lt_irrefl _)
  -- Upper seed: an upper seed clearing both obs bits makes `β`, `α0` and all of `J` true.
  have upper : ∀ (x : Fin 64), 5 ≤ x.val → ∀ (β : Fin (digitWidth rs)) (i : Fin 64),
      (∀ w : u64, digitBits rs (G w) β = (w.getLsbD x.val ^^ (obs w).getLsbD i.val)) →
      ∃ w : u64, ∀ j ∈ insert β (insert α0 J), digitBits rs (G w) j = true := by
    intro x hx β i hβ
    obtain ⟨r, hr0, hri⟩ : ∃ r : Fin 32,
        (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i0.val = false ∧
        (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false := by
      by_cases hne : i0 = i
      · subst hne
        obtain ⟨i', hi'⟩ := partner i0
        obtain ⟨r, hr, -⟩ := pair_pattern_hi hobs i0 i' false false hi'
        exact ⟨r, hr, hr⟩
      · exact pair_pattern_hi hobs i0 i false false hne
    refine ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hβ, SF2 x hx r, hri]
      rfl
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [h0, SF2 a ha r, hr0]
      rfl
    · obtain ⟨k, hk, hkj⟩ := hJ j hj
      rw [hkj, SF2 k (hSg5 k hk) r]
  rcases h1 with ⟨i1, h1⟩ | h1
  · -- Case A: `α1` carries an obs bit.
    obtain ⟨w, hw⟩ := upper b hb α1 i1 h1
    have hT : (insert α1 (insert α0 J)).card = 58 := by
      rw [Finset.card_insert_of_notMem hα1, Finset.card_insert_of_notMem hα0, hJcard]
    exact capacity (G w) _ hT hw
  rcases h2 with ⟨i2, h2⟩ | h2
  · -- Case B: `α2` carries an obs bit.
    have hα2' : α2 ∉ insert α0 J := fun h => hα2 (Finset.mem_insert_of_mem h)
    obtain ⟨w, hw⟩ := upper e he α2 i2 h2
    have hT : (insert α2 (insert α0 J)).card = 58 := by
      rw [Finset.card_insert_of_notMem hα2', Finset.card_insert_of_notMem hα0, hJcard]
    exact capacity (G w) _ hT hw
  -- Case C: `α1` and `α2` are pure seed functionals; pigeonhole on 58 pure coordinates.
  obtain ⟨x, hx, h2x⟩ : ∃ x : Fin 64, (x = a ∨ x = b) ∧
      ∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD x.val) := by
    rcases h2 with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨b, Or.inr rfl, h⟩
  have hx5 : 5 ≤ x.val := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  choose jk hjk using hcov
  obtain ⟨P, hP⟩ : ∃ P : Fin rs.prod → ({k // k ∈ Sg} → Bool) × Bool × Bool,
      ∀ g, P g = (fun k => digitBits rs g (jk k.1 k.2), digitBits rs g α1,
        digitBits rs g α2) := ⟨_, fun _ => rfl⟩
  have hcardC : Fintype.card (({k // k ∈ Sg} → Bool) × Bool × Bool) = 2 ^ 58 := by
    simp [Fintype.card_prod, Fintype.card_bool, hSgcard]
  -- `P` is surjective: build a seed hitting any prescribed pure coordinates.
  have hsurj : Function.Surjective P := by
    rintro ⟨y, e1, e2⟩
    obtain ⟨w, hwbit⟩ : ∃ w : u64, ∀ k : Fin 64, w.getLsbD k.val =
        (if hk : k ∈ Sg then y ⟨k, hk⟩ else if k = b then e1
          else if k = e then (if x = b then (e2 ^^ e1) else e2) else false) := by
      refine ⟨BitVec.ofFnLE (fun k : Fin 64 => if hk : k ∈ Sg then y ⟨k, hk⟩ else if k = b then e1
          else if k = e then (if x = b then (e2 ^^ e1) else e2) else false), ?_⟩
      intro k
      simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte, Fin.eta]
    have hwa : w.getLsbD a.val = false := by
      rw [hwbit]
      simp [haS, hab, hae]
    have hwb : w.getLsbD b.val = e1 := by
      rw [hwbit]
      simp [hbS]
    have hwe : w.getLsbD e.val = (if x = b then (e2 ^^ e1) else e2) := by
      rw [hwbit]
      simp [heS, Ne.symm hbe]
    have hwk : ∀ (k : Fin 64) (hk : k ∈ Sg), w.getLsbD k.val = y ⟨k, hk⟩ := by
      intro k hk
      rw [hwbit]
      simp [hk]
    refine ⟨G w, ?_⟩
    rw [hP]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext ⟨k, hk⟩
      rw [hjk k hk w, hwk k hk]
    · rw [h1 w, hwb, hwa, Bool.xor_false]
    · rw [h2x w, hwe]
      rcases hx with hxa | hxb
      · rw [hxa, hwa]
        simp [hab]
      · rw [hxb, hwb]
        simp
  -- Surjective onto a type of size `2 ^ 58 ≥ rs.prod`, hence injective.
  have hinjP : Function.Injective P := by
    have hle := Fintype.card_le_of_surjective P hsurj
    rw [Fintype.card_fin, hcardC] at hle
    have hcard : Fintype.card (Fin rs.prod) =
        Fintype.card (({k // k ∈ Sg} → Bool) × Bool × Bool) := by
      rw [Fintype.card_fin, hcardC]
      omega
    exact ((Fintype.bijective_iff_surjective_and_card P).mpr ⟨hsurj, hcard⟩).1
  -- All lower seeds have the same pure coordinates (all zero).
  have hlow : ∀ r : Fin 32, P (G (BitVec.ofNat 64 r.val)) = (fun _ => false, false, false) := by
    intro r
    rw [hP]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext k
      rw [hjk k.1 k.2, SF1 _ (hSg5 _ k.2) r]
    · rw [h1, SF1 b hb r, SF1 a ha r]
      rfl
    · rw [h2x, SF1 e he r, SF1 x hx5 r]
      rfl
  -- Two lower seeds differing in `o_{i0}` collide, but `α0` separates them.
  obtain ⟨i', hi'⟩ := partner i0
  obtain ⟨r0, hr0, -⟩ := pair_pattern_lo hobs i0 i' false false hi'
  obtain ⟨r1, hr1, -⟩ := pair_pattern_lo hobs i0 i' true true hi'
  have hGeq : G (BitVec.ofNat 64 r0.val) = G (BitVec.ofNat 64 r1.val) :=
    hinjP ((hlow r0).trans (hlow r1).symm)
  have e0 := h0 (BitVec.ofNat 64 r0.val)
  have e1 := h0 (BitVec.ofNat 64 r1.val)
  rw [SF1 a ha r0, hr0] at e0
  rw [SF1 a ha r1, hr1, ← hGeq, e0] at e1
  exact absurd e1 (by decide)

theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h56 : (S_guess c).card = 56) : False :=
by
  have digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod) :
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
        ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod) := by
    have two_pow_card_testBit_le : ∀ (c d : ℕ),
        2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤
          d % 2 ^ c + 1 := by
      intro c d
      induction c with
      | zero =>
        rw [Finset.card_filter, Fin.sum_univ_zero, pow_zero]
        exact Nat.le_add_left 1 _
      | succ c ih =>
        have hsplit :
            (Finset.univ.filter (fun i : Fin (c + 1) => d.testBit i.val = true)).card =
              (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card +
                (if d.testBit c = true then 1 else 0) := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
          rfl
        have hmod : d % 2 ^ (c + 1) = d % 2 ^ c + 2 ^ c * (d / 2 ^ c % 2) := Nat.mod_pow_succ
        have hbit : d.testBit c = decide (d / 2 ^ c % 2 = 1) :=
          Nat.testBit_eq_decide_div_mod_eq
        rw [hsplit, hmod]
        rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ c) with h | h
        · rw [hbit, h]
          simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
            mul_zero]
          exact ih
        · rw [hbit, h]
          simp only [decide_true, ite_true, mul_one, pow_succ]
          have hlt : d % 2 ^ c < 2 ^ c := Nat.mod_lt d (Nat.two_pow_pos c)
          omega
    have digit_two_pow_card_testBit_bound : ∀ (r d : ℕ), d < r →
        2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card ≤ r ∧
          ((Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
              < Nat.clog 2 r →
            2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
              < r) := by
      intro r d hd
      refine ⟨?_, fun hk => (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hk⟩
      have h1 := two_pow_card_testBit_le (Nat.clog 2 r) d
      have h2 : d % 2 ^ (Nat.clog 2 r) ≤ d := Nat.mod_le _ _
      omega
    have digitBits_trueBits_card_cons : ∀ (r : ℕ) (rs' : List ℕ) (g : Fin (r :: rs').prod),
        (trueBits (r :: rs') g).card =
          (Finset.univ.filter
              (fun i : Fin (Nat.clog 2 r) => (g.val / rs'.prod).testBit i.val = true)).card +
            (trueBits rs' (Fin.modNat (m := r) g)).card := by
      intro r rs' g
      simp only [trueBits]
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
      have := Fin.sum_univ_add (a := Nat.clog 2 r) (b := digitWidth rs')
        (fun e => if digitBits (r :: rs') g e = true then 1 else 0)
      refine this.trans ?_
      simp only [digitBits_cons_castAdd, digitBits_cons_natAdd]
    have aux : ∀ (rs' : List ℕ) (g : Fin rs'.prod),
        2 ^ (trueBits rs' g).card ≤ rs'.prod ∧
          ((trueBits rs' g).card < digitWidth rs' → 2 ^ (trueBits rs' g).card < rs'.prod) := by
      intro rs'
      induction rs' with
      | nil =>
        intro g
        have h0 : (trueBits [] g).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)
        rw [h0]
        exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
      | cons r rs' ih =>
        intro g
        have hg : g.val < r * rs'.prod := by simpa [List.prod_cons] using g.isLt
        have hP : 0 < rs'.prod := by
          rcases Nat.eq_zero_or_pos rs'.prod with h | h
          · rw [h] at hg; simp at hg
          · exact h
        have hd : g.val / rs'.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg
        have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
        have hsplit := digitBits_trueBits_card_cons r rs' g
        obtain ⟨hh1, hh2⟩ := digit_two_pow_card_testBit_bound r (g.val / rs'.prod) hd
        obtain ⟨ht1, ht2⟩ := ih (Fin.modNat (m := r) g)
        have hW : digitWidth (r :: rs') = Nat.clog 2 r + digitWidth rs' := rfl
        have hprod : (r :: rs').prod = r * rs'.prod := List.prod_cons
        rw [hsplit, pow_add]
        refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
        refine lt_of_lt_of_eq ?_ hprod.symm
        rcases Nat.lt_or_ge
            (Finset.univ.filter
              (fun i : Fin (Nat.clog 2 r) => (g.val / rs'.prod).testBit i.val = true)).card
            (Nat.clog 2 r) with h | h
        · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
        · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr
    exact aux rs g

  classical
  have hprod : rs.prod ≤ 2 ^ 58 := hprod_le
  have hcard56 : (S_guess c).card = 56 := h56
  have hne := hnonconst
  have hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod) :=
    digitBits_support_bound rs
  have hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 := by
    have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 64)))
      (fun k => wireUsesObs c (c.outputs k))
    have e2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 64)).filter (fun k => wireUsesObs c (c.outputs k)))
      (fun k => wireUsesGuess c (c.outputs k))
    have e3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 64)).filter (fun k => ¬wireUsesObs c (c.outputs k)))
      (fun k => wireUsesGuess c (c.outputs k))
    simp only [Finset.filter_filter] at e2 e3
    have hempty : (Finset.univ : Finset (Fin 64)).filter
        (fun k => ¬wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ ⟨hno, hng⟩
      obtain ⟨i, hi⟩ := hnonconst k
      by_cases hlt : i.val < 64
      · exact hno ⟨i, hi, hlt⟩
      · exact hng ⟨i, hi, by omega⟩
    rw [hempty, Finset.card_empty] at e3
    rw [Finset.card_univ, Fintype.card_fin] at e1
    unfold S_obs S_guess S_mix
    omega
  have hmixle : (S_mix c).card ≤ (G_mix c).card := by
    have hsub : (S_mix c).image c.outputs ⊆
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
        subst hi
        subst hj
        omega
      | gate r =>
        rw [hok] at hmem
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)] at hcard
  -- Step 1: the forced circuit shape.
  obtain ⟨hsz, hGmix, hSobs, hgates, J, hJcard, hJS, hSJ⟩ :=
    card56_structure c hsize hinj hsum hmixle hobsSub hcard56
  -- Step 2: an inverting guess for every seed, and what it says about output wires.
  choose G hG using hinv
  have T1 : ∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (c.outputs k) =
        w.getLsbD k.val := by
    intro w k
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hG w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  -- A digit output copies the seed bit it decodes.
  have hdigit : ∀ (k : Fin 64) (j : Fin (digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) →
      ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val := by
    intro k j hk w
    rw [← T1 w k, hk, Cslib.Circuits.Program.trace_input, inputWires_natAdd]
  -- Step 3: bookkeeping on output classes and gate outputs.
  have hgm : ∀ k, k ∈ S_guess c → k ∉ S_mix c := fun k hk hk' =>
    (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk').2.1
  have hgo : ∀ k, k ∈ S_guess c → k ∉ S_obs c := fun k hk hk' =>
    (Finset.mem_filter.mp hk').2.2 (Finset.mem_filter.mp hk).2.2
  have hmo : ∀ k, k ∈ S_mix c → k ∉ S_obs c := fun k hk hk' =>
    (Finset.mem_filter.mp hk').2.2 (Finset.mem_filter.mp hk).2.2
  have hge5 : ∀ k : Fin 64, k ∉ S_obs c → 5 ≤ k.val := by
    intro k hk
    rw [hSobs] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
    simp at hk
    omega
  choose out houtMix hout using hgates
  have hout_inj : ∀ r r' : Fin c.size, out r = out r' → r = r' := by
    intro r r' h
    have h' := (hout r).symm.trans ((congrArg c.outputs h).trans (hout r'))
    exact Cslib.Circuits.Wire.gate.inj h'
  obtain ⟨r0, hr0⟩ : ∃ r : Fin c.size, r.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r : Fin c.size, r.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r : Fin c.size, r.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have hGmixAll : ∀ r : Fin c.size, r ∈ G_mix c := by
    intro r
    rw [hGmix]
    exact Finset.mem_univ r
  have hab : out r0 ≠ out r1 := fun h => by
    have := congrArg Fin.val (hout_inj _ _ h)
    omega
  have hae : out r0 ≠ out r2 := fun h => by
    have := congrArg Fin.val (hout_inj _ _ h)
    omega
  have hbe : out r1 ≠ out r2 := fun h => by
    have := congrArg Fin.val (hout_inj _ _ h)
    omega
  have hout5 : ∀ r, 5 ≤ (out r).val := fun r => hge5 _ (hmo _ (houtMix r))
  have houtS : ∀ r, out r ∉ S_guess c := fun r h => hgm _ h (houtMix r)
  have hSg5 : ∀ k ∈ S_guess c, 5 ≤ k.val := fun k hk => hge5 k (hgo k hk)
  -- Step 4: digit semantics of `J`.
  have hJsem : ∀ j ∈ J, ∃ k ∈ S_guess c, ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val := by
    intro j hj
    obtain ⟨k, hk, hkj⟩ := hJS j hj
    exact ⟨k, hk, hdigit k j hkj⟩
  have hcov : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs), ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val := by
    intro k hk
    obtain ⟨j, -, hkj⟩ := hSJ k hk
    exact ⟨j, hdigit k j hkj⟩
  -- Seed facts: high bits vanish on lower seeds, are set on upper seeds, and `2^t` has only bit `t`.
  have SF1 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
    intro k hk r
    have hr : r.val < 2 ^ k.val :=
      lt_of_lt_of_le r.isLt (le_trans (by norm_num : 32 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by norm_num) hk))
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hr, Bool.and_false]
  have SF2 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true := by
    intro k hk r
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, SF1 k hk r]
    simp [k.isLt]
  have SF3 : ∀ k t : Fin 64, k ≠ t → (BitVec.twoPow 64 t.val).getLsbD k.val = false := by
    intro k t hkt
    have hval : t.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hkt)
    rw [BitVec.getLsbD_twoPow]
    simp [hval]
  -- Step 5: known-wire certificates.
  have bitCert : ∀ k t : Fin 64, 5 ≤ k.val → k ≠ t →
      (∀ r : Fin 32, (BitVec.ofNat 64 r.val).getLsbD k.val = false) ∧
      (BitVec.twoPow 64 t.val).getLsbD k.val = false ∧
      (∃ ε : Bool, ∀ r : Fin 32,
        (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = ε) :=
    fun k t hk hkt => ⟨SF1 k hk, SF3 k t hkt, true, SF2 k hk⟩
  have certJ : ∀ t : Fin 64, t ∉ S_guess c → ∀ j ∈ J, ∃ s : u64 → Bool,
      (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
      s (BitVec.twoPow 64 t.val) = false ∧
      (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
      ((∀ w : u64, digitBits rs (G w) j = s w) ∨
        ∃ i : Fin 64, ∀ w : u64, digitBits rs (G w) j = (s w ^^ (obs w).getLsbD i.val)) := by
    intro t ht j hj
    obtain ⟨k, hk, hkj⟩ := hJsem j hj
    have hkt : k ≠ t := fun h => ht (h ▸ hk)
    obtain ⟨p1, p2, p3⟩ := bitCert k t (hSg5 k hk) hkt
    exact ⟨fun w => w.getLsbD k.val, p1, p2, p3, Or.inl hkj⟩
  -- One mixed gate yields one fresh digit (s2 feeding s3).
  have conv : ∀ (r : Fin c.size) (Gs : Finset (Fin 64)),
      (∀ q : Fin c.size, q.val < r.val → out q ∈ Gs) → ∀ f : u64 → Bool,
      (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) →
      ∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val := by
    rintro r Gs hGs f ⟨q, hq, hfq⟩
    exact ⟨out q, hGs q hq, hfq⟩
  have step : ∀ (r : Fin c.size) (Gs : Finset (Fin 64)) (K : Finset (Fin (digitWidth rs))),
      (∀ q : Fin c.size, q.val < r.val → out q ∈ Gs) →
      (∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ out r) →
      (∀ j ∈ K, ∃ s : u64 → Bool,
        (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
        s (BitVec.twoPow 64 (out r).val) = false ∧
        (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
        ((∀ w : u64, digitBits rs (G w) j = s w) ∨
          ∃ i : Fin 64, ∀ w : u64, digitBits rs (G w) j = (s w ^^ (obs w).getLsbD i.val))) →
      ∃ α : Fin (digitWidth rs), α ∉ K ∧
        ((∃ i : Fin 64, ∀ w : u64,
            digitBits rs (G w) α = (w.getLsbD (out r).val ^^ (obs w).getLsbD i.val)) ∨
         (∃ g ∈ Gs, ∀ w : u64,
            digitBits rs (G w) α = (w.getLsbD (out r).val ^^ w.getLsbD g.val))) := by
    intro r Gs K hq hGs hK
    obtain ⟨isXor, f, f', hval, hf, hf', hobsUse⟩ :=
      mixed_gate_semantics G hG out hout r (hGmixAll r)
    exact gate_step_extra_wire hobs (fun w j => digitBits rs (G w) j) K Gs (out r) (hout5 r)
      hGs hK isXor f f'
      (hf.imp_right (Or.imp_left (conv r Gs hq f)))
      (hf'.imp_right (Or.imp_left (conv r Gs hq f')))
      (hobsUse.imp (Or.imp_right (conv r Gs hq f)) (Or.imp_right (conv r Gs hq f'))) hval
  -- Step 6: gate 0 (no earlier gates).
  obtain ⟨α0, hα0, h0'⟩ := step r0 ∅ J (fun q hq => absurd hq (by omega)) (by simp)
    (certJ (out r0) (houtS r0))
  obtain ⟨i0, h0⟩ : ∃ i0 : Fin 64, ∀ w : u64,
      digitBits rs (G w) α0 = (w.getLsbD (out r0).val ^^ (obs w).getLsbD i0.val) := by
    rcases h0' with h | ⟨g, hg, -⟩
    · exact h
    · simp at hg
  -- Step 7: gate 1 (earlier gate: gate 0, output bit `a = out r0`).
  have hq1 : ∀ q : Fin c.size, q.val < r1.val → out q ∈ ({out r0} : Finset (Fin 64)) := by
    intro q hq
    have : q = r0 := Fin.ext (by omega)
    simp [this]
  have hGs1 : ∀ g ∈ ({out r0} : Finset (Fin 64)), 5 ≤ g.val ∧ g ≠ out r1 := by
    intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    exact ⟨hout5 r0, hab⟩
  obtain ⟨α1, hα1, h1'⟩ := step r1 {out r0} (insert α0 J) hq1 hGs1 (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨p1, p2, p3⟩ := bitCert (out r0) (out r1) (hout5 r0) hab
      exact ⟨fun w => w.getLsbD (out r0).val, p1, p2, p3, Or.inr ⟨i0, h0⟩⟩
    · exact certJ (out r1) (houtS r1) j hj)
  have h1 : (∃ i1 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α1 = (w.getLsbD (out r1).val ^^ (obs w).getLsbD i1.val)) ∨
      (∀ w : u64, digitBits rs (G w) α1 =
        (w.getLsbD (out r1).val ^^ w.getLsbD (out r0).val)) := by
    rcases h1' with h | ⟨g, hg, hgw⟩
    · exact Or.inl h
    · rw [Finset.mem_singleton] at hg
      subst hg
      exact Or.inr hgw
  -- Step 8: gate 2 (earlier gates: gates 0 and 1, output bits `a` and `b`).
  have hq2 : ∀ q : Fin c.size, q.val < r2.val →
      out q ∈ ({out r0, out r1} : Finset (Fin 64)) := by
    intro q hq
    rcases (by omega : q.val = 0 ∨ q.val = 1) with h | h
    · have : q = r0 := Fin.ext (by omega)
      simp [this]
    · have : q = r1 := Fin.ext (by omega)
      simp [this]
  have hGs2 : ∀ g ∈ ({out r0, out r1} : Finset (Fin 64)), 5 ≤ g.val ∧ g ≠ out r2 := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ⟨hout5 r0, hae⟩
    · rw [Finset.mem_singleton] at hg
      subst hg
      exact ⟨hout5 r1, hbe⟩
  obtain ⟨α2, hα2, h2'⟩ := step r2 {out r0, out r1} (insert α1 (insert α0 J)) hq2 hGs2 (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rcases h1 with ⟨i1, hi1⟩ | hba
      · obtain ⟨p1, p2, p3⟩ := bitCert (out r1) (out r2) (hout5 r1) hbe
        exact ⟨fun w => w.getLsbD (out r1).val, p1, p2, p3, Or.inr ⟨i1, hi1⟩⟩
      · refine ⟨fun w => (w.getLsbD (out r1).val ^^ w.getLsbD (out r0).val), ?_, ?_,
          ⟨false, ?_⟩, Or.inl hba⟩
        · intro r
          simp only [SF1 _ (hout5 r1) r, SF1 _ (hout5 r0) r, Bool.xor_false]
        · simp only [SF3 _ _ hbe, SF3 _ _ hae, Bool.xor_false]
        · intro r
          simp only [SF2 _ (hout5 r1) r, SF2 _ (hout5 r0) r, Bool.xor_self]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · obtain ⟨p1, p2, p3⟩ := bitCert (out r0) (out r2) (hout5 r0) hae
        exact ⟨fun w => w.getLsbD (out r0).val, p1, p2, p3, Or.inr ⟨i0, h0⟩⟩
      · exact certJ (out r2) (houtS r2) j hj)
  have h2 : (∃ i2 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α2 = (w.getLsbD (out r2).val ^^ (obs w).getLsbD i2.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 =
        (w.getLsbD (out r2).val ^^ w.getLsbD (out r0).val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 =
        (w.getLsbD (out r2).val ^^ w.getLsbD (out r1).val)) := by
    rcases h2' with h | ⟨g, hg, hgw⟩
    · exact Or.inl h
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Or.inr (Or.inl hgw)
      · rw [Finset.mem_singleton] at hg
        subst hg
        exact Or.inr (Or.inr hgw)
  -- Step 9: the capacity count.
  exact card56_final_count hobs hprod hsupp G (S_guess c) hcard56 hSg5 J hJcard hJsem hcov
    (out r0) (out r1) (out r2) (hout5 r0) (hout5 r1) (hout5 r2) hab hae hbe
    (houtS r0) (houtS r1) (houtS r2) α0 α1 α2 hα0 hα1 hα2 i0 h0 h1 h2
