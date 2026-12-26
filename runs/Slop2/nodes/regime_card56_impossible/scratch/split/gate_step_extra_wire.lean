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
-- [END_PROOF]
