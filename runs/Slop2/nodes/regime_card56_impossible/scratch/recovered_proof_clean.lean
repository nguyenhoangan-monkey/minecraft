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
-- Recovered from 103f043 (see `findings.md`, "Recovery from 103f043") and cleaned up.
--
-- Proof outline. Counting forces three mixed gates whose outputs are seed bits `a, b, e ≥ 5`,
-- with the 56 guess-only outputs copying distinct digits `J` (`card56_structure`). Each gate
-- must read a fresh digit `α ∉ J` equal to its output bit XOR an obs bit or an earlier output
-- bit (`gate_step_extra_wire`). The 59 digits `J, α0, α1, α2` then overflow the capacity bound
-- `rs.prod ≤ 2 ^ 58` (`card56_final_count`).

/-! ### Seed bit facts -/

/-- A lower seed `r < 32` has no bit at positions `≥ 5`. -/
lemma lowSeed_getLsbD_high {k : Fin 64} (hk : 5 ≤ k.val) (r : Fin 32) :
    (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
  have hr : r.val < 2 ^ k.val :=
    lt_of_lt_of_le r.isLt (le_trans (by norm_num : 32 ≤ 2 ^ 5)
      (Nat.pow_le_pow_right (by norm_num) hk))
  rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hr, Bool.and_false]

/-- An upper seed `allOnes ^^^ r` with `r < 32` has every bit at positions `≥ 5` set. -/
lemma highSeed_getLsbD_high {k : Fin 64} (hk : 5 ≤ k.val) (r : Fin 32) :
    (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, lowSeed_getLsbD_high hk r]
  simp [k.isLt]

lemma twoPow_getLsbD_self (t : Fin 64) : (BitVec.twoPow 64 t.val).getLsbD t.val = true := by
  rw [BitVec.getLsbD_twoPow]
  simp [t.isLt]

lemma twoPow_getLsbD_of_ne {k t : Fin 64} (hkt : k ≠ t) :
    (BitVec.twoPow 64 t.val).getLsbD k.val = false := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.val_ne_of_ne (Ne.symm hkt)]

/-! ### Observation bit patterns -/

/-- Any two distinct observation bits take every pair of values on some lower seed `r < 32`.
The `(true, false)` case is the `(false, true)` field with the two bits swapped. -/
lemma pair_pattern_lo {obs : u64 → u64} (hobs : DecObsProps11 obs)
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

/-- Every observation bit takes both values on lower seeds (the pair fields with `i = j`). -/
lemma obsBit_pattern_lo {obs : u64 → u64} (hobs : DecObsProps11 obs) (i : Fin 64) (b : Bool) :
    ∃ r : Fin 32, (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = b := by
  cases b
  · obtain ⟨r, hr, -⟩ := hobs.pair_00_B0 i i
    exact ⟨r, hr⟩
  · obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i i
    exact ⟨r, hr⟩

/-- Every observation bit takes both values on upper seeds (the pair fields with `i = j`). -/
lemma obsBit_pattern_hi {obs : u64 → u64} (hobs : DecObsProps11 obs) (i : Fin 64) (b : Bool) :
    ∃ r : Fin 32, (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = b := by
  cases b
  · obtain ⟨r, hr, -⟩ := hobs.pair_00_B1 i i
    exact ⟨r, hr⟩
  · obtain ⟨r, hr, -⟩ := hobs.pair_11_B1 i i
    exact ⟨r, hr⟩

/-! ### Known wires

Fix a seed bit `t ≥ 5`. A wire is `t`-known if, on the three test families (lower seeds, the
single seed `2 ^ t`, upper seeds), it is predictable without knowing `w_t`. No AND or XOR of two
`t`-known wires computes `w_t`, which is what forces every mixed gate to read a fresh digit. -/

/-- A wire `h` is `t`-known if it is `s` or `s ⊕ o_i` for a seed function `s` that vanishes on
the lower seeds and at `2 ^ t` and is constant on the upper seeds. Observation bits, seed bits
`w_k` with `5 ≤ k ≠ t`, and XORs of these are `t`-known. -/
abbrev KnownAt (obs : u64 → u64) (t : Fin 64) (h : u64 → Bool) : Prop :=
  ∃ s : u64 → Bool,
    (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
    s (BitVec.twoPow 64 t.val) = false ∧
    (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
    ((∀ w : u64, h w = s w) ∨ ∃ i : Fin 64, ∀ w : u64, h w = (s w ^^ (obs w).getLsbD i.val))

lemma KnownAt.congr {obs : u64 → u64} {t : Fin 64} {h h' : u64 → Bool}
    (hk : KnownAt obs t h') (hh : ∀ w : u64, h w = h' w) : KnownAt obs t h := by
  obtain rfl : h = h' := funext hh
  exact hk

lemma knownAt_obsBit (obs : u64 → u64) (t i : Fin 64) :
    KnownAt obs t (fun w => (obs w).getLsbD i.val) :=
  ⟨fun _ => false, fun _ => rfl, rfl, ⟨false, fun _ => rfl⟩,
    Or.inr ⟨i, fun _ => (Bool.false_xor _).symm⟩⟩

lemma knownAt_seedBit (obs : u64 → u64) {t k : Fin 64} (hk : 5 ≤ k.val) (hkt : k ≠ t) :
    KnownAt obs t (fun w => w.getLsbD k.val) :=
  ⟨fun w => w.getLsbD k.val, lowSeed_getLsbD_high hk, twoPow_getLsbD_of_ne hkt,
    ⟨true, highSeed_getLsbD_high hk⟩, Or.inl fun _ => rfl⟩

lemma knownAt_seedBit_xor_obsBit (obs : u64 → u64) {t k : Fin 64} (hk : 5 ≤ k.val)
    (hkt : k ≠ t) (i : Fin 64) :
    KnownAt obs t (fun w => (w.getLsbD k.val ^^ (obs w).getLsbD i.val)) :=
  ⟨fun w => w.getLsbD k.val, lowSeed_getLsbD_high hk, twoPow_getLsbD_of_ne hkt,
    ⟨true, highSeed_getLsbD_high hk⟩, Or.inr ⟨i, fun _ => rfl⟩⟩

/-- `w_k ⊕ w_m` is `t`-known: both bits vanish on lower seeds and at `2 ^ t`, and on upper seeds
both are `1`, so their XOR is the constant `0`. -/
lemma knownAt_seedBit_xor_seedBit (obs : u64 → u64) {t k m : Fin 64} (hk : 5 ≤ k.val)
    (hm : 5 ≤ m.val) (hkt : k ≠ t) (hmt : m ≠ t) :
    KnownAt obs t (fun w => (w.getLsbD k.val ^^ w.getLsbD m.val)) := by
  refine ⟨fun w => (w.getLsbD k.val ^^ w.getLsbD m.val), fun r => ?_, ?_, ⟨false, fun r => ?_⟩,
    Or.inl fun _ => rfl⟩
  · simp only [lowSeed_getLsbD_high hk r, lowSeed_getLsbD_high hm r, Bool.xor_false]
  · simp only [twoPow_getLsbD_of_ne hkt, twoPow_getLsbD_of_ne hmt, Bool.xor_false]
  · simp only [highSeed_getLsbD_high hk r, highSeed_getLsbD_high hm r, Bool.xor_self]

/-- An AND with a `t`-known argument never computes `w_t` for `t ≥ 5`. If the known wire is a
seed function `s`, then at `2 ^ t` we have `w_t = 1` but `s = 0`. If it is `s ⊕ o_i`, pick an
upper seed where `o_i` equals the constant value of `s` there; then `w_t = 1` but the known wire
is `0`. -/
lemma not_and_of_knownAt {obs : u64 → u64} (hobs : DecObsProps11 obs) {t : Fin 64}
    (ht : 5 ≤ t.val) {h h' : u64 → Bool} (hh : KnownAt obs t h) :
    ¬ ∀ w : u64, w.getLsbD t.val = (h w && h' w) := by
  intro hv
  obtain ⟨s, -, hT, ⟨ε, hU⟩, hF⟩ := hh
  rcases hF with e | ⟨i, e⟩
  · have := hv (BitVec.twoPow 64 t.val)
    rw [twoPow_getLsbD_self, e, hT, Bool.false_and] at this
    exact absurd this (by decide)
  · obtain ⟨r, hri⟩ := obsBit_pattern_hi hobs i ε
    have := hv (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
    rw [highSeed_getLsbD_high ht r, e, hU r, hri, Bool.xor_self, Bool.false_and] at this
    exact absurd this (by decide)

/-- An XOR of two `t`-known wires never computes `w_t` for `t ≥ 5`. The seed parts vanish on
lower seeds and at `2 ^ t`. If no obs bit remains (none, or the same one twice), then at `2 ^ t`
we get `1 = 0`. Otherwise pick a lower seed where the remaining obs bits XOR to `1`; there
`w_t = 0`. -/
lemma not_xor_of_knownAt {obs : u64 → u64} (hobs : DecObsProps11 obs) {t : Fin 64}
    (ht : 5 ≤ t.val) {h h' : u64 → Bool} (hh : KnownAt obs t h) (hh' : KnownAt obs t h') :
    ¬ ∀ w : u64, w.getLsbD t.val = (h w ^^ h' w) := by
  intro hv
  obtain ⟨s, hL, hT, -, hF⟩ := hh
  obtain ⟨s', hL', hT', -, hF'⟩ := hh'
  rcases hF with e | ⟨i, e⟩ <;> rcases hF' with e' | ⟨k, e'⟩
  · have := hv (BitVec.twoPow 64 t.val)
    rw [twoPow_getLsbD_self, e, e', hT, hT'] at this
    exact absurd this (by decide)
  · obtain ⟨r, hrk⟩ := obsBit_pattern_lo hobs k true
    have := hv (BitVec.ofNat 64 r.val)
    rw [lowSeed_getLsbD_high ht r, e, e', hL r, hL' r, hrk] at this
    exact absurd this (by decide)
  · obtain ⟨r, hri⟩ := obsBit_pattern_lo hobs i true
    have := hv (BitVec.ofNat 64 r.val)
    rw [lowSeed_getLsbD_high ht r, e, e', hL r, hL' r, hri] at this
    exact absurd this (by decide)
  · by_cases hik : i = k
    · subst hik
      have := hv (BitVec.twoPow 64 t.val)
      rw [twoPow_getLsbD_self, e, e', hT, hT'] at this
      simp at this
    · obtain ⟨r, hri, hrk⟩ := pair_pattern_lo hobs i k true false hik
      have := hv (BitVec.ofNat 64 r.val)
      rw [lowSeed_getLsbD_high ht r, e, e', hL r, hL' r, hri, hrk] at this
      exact absurd this (by decide)

/-! ### Mixed-radix capacity -/

/-- Digits of `g` that are set. -/
def trueBits (rs : List ℕ) (g : Fin rs.prod) : Finset (Fin (digitWidth rs)) :=
  Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)

/-- If `m` of the low `c` bits of `d` are set, then `d % 2 ^ c ≥ 2 ^ m - 1`, because the smallest
number with `m` set bits is `2 ^ m - 1`. -/
lemma two_pow_card_testBit_le (c d : ℕ) :
    2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤
      d % 2 ^ c + 1 := by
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

/-- A digit `d < r` is stored in `Nat.clog 2 r` bits. If `m` of them are set then `2 ^ m ≤ r`,
and strictly so unless all of them are set. -/
lemma two_pow_card_testBit_le_of_lt {r d : ℕ} (hd : d < r) :
    2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card ≤ r ∧
      ((Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < Nat.clog 2 r →
        2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < r) := by
  refine ⟨?_, fun hk => (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hk⟩
  have h1 := two_pow_card_testBit_le (Nat.clog 2 r) d
  have h2 : d % 2 ^ (Nat.clog 2 r) ≤ d := Nat.mod_le _ _
  omega

/-- The set digit bits of `g` split into those of the leading digit and those of the tail. -/
lemma trueBits_card_cons (r : ℕ) (rs : List ℕ) (g : Fin (r :: rs).prod) :
    (trueBits (r :: rs) g).card =
      (Finset.univ.filter
          (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val = true)).card +
        (trueBits rs (Fin.modNat (m := r) g)).card := by
  simp only [trueBits]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  refine (Fin.sum_univ_add (a := Nat.clog 2 r) (b := digitWidth rs)
    (fun e => if digitBits (r :: rs) g e = true then 1 else 0)).trans ?_
  simp only [digitBits_cons_castAdd, digitBits_cons_natAdd]

/-- Mixed-radix capacity: a guess `g < rs.prod` with `m` set digit bits has `2 ^ m ≤ rs.prod`,
and strictly so unless every digit bit is set. The bound holds digit by digit
(`two_pow_card_testBit_le_of_lt`) and the per-digit bounds multiply. -/
lemma digitBits_support_bound (rs : List ℕ) : ∀ g : Fin rs.prod,
    2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod) := by
  induction rs with
  | nil =>
    intro g
    have h0 : (trueBits [] g).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)
    rw [h0]
    exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | cons r rs ih =>
    intro g
    have hg : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := by
      rcases Nat.eq_zero_or_pos rs.prod with h | h
      · rw [h] at hg; simp at hg
      · exact h
    have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
    obtain ⟨hh1, hh2⟩ := two_pow_card_testBit_le_of_lt hd
    obtain ⟨ht1, ht2⟩ := ih (Fin.modNat (m := r) g)
    have hW : digitWidth (r :: rs) = Nat.clog 2 r + digitWidth rs := rfl
    have hprod : (r :: rs).prod = r * rs.prod := List.prod_cons
    rw [trueBits_card_cons r rs g, pow_add]
    refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
    refine lt_of_lt_of_eq ?_ hprod.symm
    rcases Nat.lt_or_ge
        (Finset.univ.filter
          (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val = true)).card
        (Nat.clog 2 r) with h | h
    · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
    · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr

/-! ### Circuit shape -/

/-- If every output reads at least one input, each output is obs-only, guess-only or mixed, so
the three output classes partition the 64 outputs. -/
lemma card_output_classes {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) :
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 := by
  classical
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

/-- A mixed output reads both an obs input and a guess input, so it is not an input wire but a
mixed gate. Outputs are distinct wires, so there are at most as many mixed outputs as mixed
gates. -/
lemma card_S_mix_le_card_G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) : (S_mix c).card ≤ (G_mix c).card := by
  classical
  have hsub : (S_mix c).image c.outputs ⊆
      (G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + D)) := by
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

/-- The shape forced by `|S_guess| = 56`. There are at most 5 obs-only outputs and at most
`c.size ≤ 3` mixed outputs, so both bounds are attained: `S_obs = {0, ..., 4}`, all three gates
are mixed and each is the output of a mixed bit, and the 56 guess-only outputs are input wires
copying 56 distinct digits `J`. -/
lemma card56_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64)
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
  -- Counting: every bound is attained.
  have hO : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hG : (G_mix c).card ≤ c.size := by
    have := Finset.card_le_univ (G_mix c)
    rwa [Fintype.card_fin] at this
  have hO5 : (S_obs c).card = 5 := by omega
  have hsz : c.size = 3 := by omega
  have hGuniv : G_mix c = Finset.univ :=
    Finset.eq_univ_of_card (G_mix c) (by rw [Fintype.card_fin]; omega)
  have hSobs : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) :=
    Finset.eq_of_subset_of_card_le hobsSub (by rw [hO5]; decide)
  -- Mixed outputs are gates.
  have hmixGate : ∀ k ∈ S_mix c, ∃ r, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, H1, H2] at hmem
      omega
    | gate r => exact ⟨r, rfl⟩
  -- There are as many mixed outputs as gates, so every gate is a mixed output.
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
  -- Guess-only outputs are digit input wires: every gate is mixed, so none is guess-only.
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
  -- The copied digits, in bijection with the guess-only outputs.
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

/-! ### One mixed gate -/

/-- Programs are topologically ordered: a line only reads gates strictly before it. -/
lemma gf2Program_wires_gate_lt :
    ∀ {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) a (j : Fin g),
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

/-- If the circuit inverts `obs` with guess `G`, output wire `k` evaluates to seed bit `w_k`. -/
lemma trace_outputs_eq {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} {G : u64 → Fin rs.prod}
    (hG : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (G w))) = w)
    (w : u64) (k : Fin 64) :
    c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (c.outputs k) = w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hG w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

/-- Semantics of a mixed gate `r` whose output is seed bit `out r`. The gate is an AND or XOR of
two wires, each an obs bit, an earlier gate (hence an earlier output bit, since every gate is an
output), or a guess digit. Since the gate reads an obs input, at least one of the two arguments is
an obs bit or an earlier gate. -/
lemma mixed_gate_semantics {obs : u64 → u64} {rs : List ℕ}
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
  -- Gate `r` uses an observation input.
  have hO : wireUsesObs c (Cslib.Circuits.Wire.gate r) := (Finset.mem_filter.mp hr).2.1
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
    fun a k h => gf2Program_wires_gate_lt c.program r a k h
  -- Each argument wire is an obs bit, an earlier output bit, or a guess digit; and if it reads an
  -- obs input, it is not a guess digit.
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
        exact trace_outputs_eq hG w (out q)
      exact ⟨Or.inr (Or.inl ⟨q, hq, hval⟩), fun _ => Or.inr ⟨q, hq, hval⟩⟩
  -- Case on the operation of gate `r`.
  generalize c.program.lines r = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  have hobs2 : ∀ (ws' : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
        Finset.univ.biUnion (fun a : Fin 2 => c.program.wireSupport (ws' a)) →
      wireUsesObs c (ws' 0) ∨ wireUsesObs c (ws' 1) := by
    intro ws' hs'
    obtain ⟨t, ht, hlt⟩ := hO
    rw [hs'] at ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    obtain ⟨a, ha⟩ := ht
    match a, ha with
    | ⟨0, _⟩, ha => exact Or.inl ⟨t, ha, hlt⟩
    | ⟨1, _⟩, ha => exact Or.inr ⟨t, ha, hlt⟩
  cases op with
  | const b =>
    -- A constant gate has empty support, contradicting `hO`.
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
    rw [← trace_outputs_eq hG w (out r), hout r, hv]
    rfl
  | and =>
    obtain ⟨A0, O0⟩ := classify (ws 0) (ho 0)
    obtain ⟨A1, O1⟩ := classify (ws 1) (ho 1)
    refine ⟨false,
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 0),
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 1),
      fun w => ?_, A0, A1, (hobs2 ws hs).imp O0 O1⟩
    rw [← trace_outputs_eq hG w (out r), hout r, hv]
    rfl

/-- Fresh-digit step. Let a gate compute seed bit `w_t` (`t ≥ 5`) as an AND or XOR of two
arguments, each an obs bit, an earlier output bit `w_g` (`g ∈ Gs`), or a digit, with at least one
argument an obs bit or an earlier output bit. If every digit in `K` is `t`-known, the gate is an
XOR with a digit `α ∉ K`, and `α = w_t ⊕` (the other argument). Indeed the obs-or-output
argument `b` is `t`-known, so AND is impossible (`not_and_of_knownAt`), and so is XOR with a
`t`-known partner (`not_xor_of_knownAt`); the partner must be a digit outside `K`. -/
lemma gate_step_extra_wire {obs : u64 → u64} (hobs : DecObsProps11 obs) {D : ℕ}
    (U : u64 → Fin D → Bool) (K : Finset (Fin D)) (Gs : Finset (Fin 64)) (t : Fin 64)
    (ht : 5 ≤ t.val) (hGs : ∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ t)
    (hK : ∀ j ∈ K, KnownAt obs t (fun w => U w j))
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
  -- Obs bits and earlier output bits are `t`-known.
  have known : ∀ a : u64 → Bool,
      ((∃ i : Fin 64, ∀ w : u64, a w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, a w = w.getLsbD g.val)) → KnownAt obs t a := by
    rintro a (⟨i, hi⟩ | ⟨g, hg, hag⟩)
    · exact (knownAt_obsBit obs t i).congr hi
    · exact (knownAt_seedBit obs (hGs g hg).1 (hGs g hg).2).congr hag
  -- The claim when the second argument `b` is an obs bit or an earlier output bit.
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
    have hbK := known b hb
    cases isXor
    · exact (not_and_of_knownAt hobs ht (h' := a) hbK (fun w => by
        rw [hab w]; simp [boolBin, Bool.and_comm])).elim
    · have hx : ∀ w : u64, w.getLsbD t.val = (a w ^^ b w) := fun w => by
        rw [hab w]; simp [boolBin]
      rcases ha with ha | ha | ⟨j, hj⟩
      · exact (not_xor_of_knownAt hobs ht (known a (Or.inl ha)) hbK hx).elim
      · exact (not_xor_of_knownAt hobs ht (known a (Or.inr ha)) hbK hx).elim
      · by_cases hjK : j ∈ K
        · exact (not_xor_of_knownAt hobs ht ((hK j hjK).congr hj) hbK hx).elim
        · refine ⟨j, hjK, ?_⟩
          have hU : ∀ w : u64, U w j = (w.getLsbD t.val ^^ b w) := fun w => by
            rw [hx w, ← hj w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          rcases hb with ⟨i, hi⟩ | ⟨g, hg, hbg⟩
          · exact Or.inl ⟨i, fun w => by rw [hU w, hi w]⟩
          · exact Or.inr ⟨g, hg, fun w => by rw [hU w, hbg w]⟩
  -- By `hobsUse` one argument is an obs bit or an earlier output bit; swap if needed.
  rcases hobsUse with hfo | hf'o
  · exact core f' f hf' hfo (fun w => by
      rw [hval w]; cases isXor <;> simp [boolBin, Bool.and_comm, Bool.xor_comm])
  · exact core f f' hf hf'o hval

/-! ### Final count -/

/-- The final count. The 56 copied digits `J` and the fresh digits `α0 = w_a ⊕ o_{i0}`, `α1`,
`α2` give `digitWidth rs ≥ 59`.
* If `α1` or `α2` involves an obs bit, an upper seed clearing both obs bits makes 58 digit bits
  true. With `digitWidth rs ≥ 59` the strict capacity bound gives `2 ^ 58 < rs.prod`, contradicting
  `rs.prod ≤ 2 ^ 58`.
* Otherwise the 56 copied digits, `α1` and `α2` are 58 pure seed functionals that jointly take all
  `2 ^ 58` values, so the guess is determined by them. Two lower seeds differing in `o_{i0}` agree
  on all 58 functionals yet differ at `α0`. -/
lemma card56_final_count {obs : u64 → u64} (hobs : DecObsProps11 obs) {rs : List ℕ}
    (hprod : rs.prod ≤ 2 ^ 58)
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
  classical
  -- Width count: `J` and the three fresh digits give `59 ≤ digitWidth rs`.
  have hD : 59 ≤ digitWidth rs := by
    have h3 : (insert α2 (insert α1 (insert α0 J))).card = 59 := by
      rw [Finset.card_insert_of_notMem hα2, Finset.card_insert_of_notMem hα1,
        Finset.card_insert_of_notMem hα0, hJcard]
    have := Finset.card_le_univ (insert α2 (insert α1 (insert α0 J)))
    rw [Fintype.card_fin] at this
    omega
  -- Capacity: no guess has 58 true digit bits, since then `2 ^ 58 < rs.prod`.
  have capacity : ∀ (g : Fin rs.prod) (T : Finset (Fin (digitWidth rs))), T.card = 58 →
      (∀ j ∈ T, digitBits rs g j = true) → False := by
    intro g T hT hTtrue
    have hsub : T ⊆ trueBits rs g := by
      intro j hj
      simp only [trueBits, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hTtrue j hj
    have hn : 58 ≤ (trueBits rs g).card := hT ▸ Finset.card_le_card hsub
    obtain ⟨hs1, hs2⟩ := digitBits_support_bound rs g
    have hle : (trueBits rs g).card ≤ 58 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hs1.trans hprod)
    have heq : (trueBits rs g).card = 58 := by omega
    have hlt := hs2 (by omega)
    rw [heq] at hlt
    exact absurd (lt_of_lt_of_le hlt hprod) (lt_irrefl _)
  -- An upper seed clearing both obs bits makes `β`, `α0` and all of `J` true.
  have upper : ∀ (x : Fin 64), 5 ≤ x.val → ∀ (β : Fin (digitWidth rs)) (i : Fin 64),
      (∀ w : u64, digitBits rs (G w) β = (w.getLsbD x.val ^^ (obs w).getLsbD i.val)) →
      ∃ w : u64, ∀ j ∈ insert β (insert α0 J), digitBits rs (G w) j = true := by
    intro x hx β i hβ
    obtain ⟨r, hr0, hri⟩ := hobs.pair_00_B1 i0 i
    refine ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hβ, highSeed_getLsbD_high hx r, hri]
      rfl
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [h0, highSeed_getLsbD_high ha r, hr0]
      rfl
    · obtain ⟨k, hk, hkj⟩ := hJ j hj
      rw [hkj, highSeed_getLsbD_high (hSg5 k hk) r]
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
      rw [hjk k.1 k.2, lowSeed_getLsbD_high (hSg5 _ k.2) r]
    · rw [h1, lowSeed_getLsbD_high hb r, lowSeed_getLsbD_high ha r]
      rfl
    · rw [h2x, lowSeed_getLsbD_high he r, lowSeed_getLsbD_high hx5 r]
      rfl
  -- Two lower seeds differing in `o_{i0}` collide, but `α0` separates them.
  obtain ⟨r0, hr0⟩ := obsBit_pattern_lo hobs i0 false
  obtain ⟨r1, hr1⟩ := obsBit_pattern_lo hobs i0 true
  have hGeq : G (BitVec.ofNat 64 r0.val) = G (BitVec.ofNat 64 r1.val) :=
    hinjP ((hlow r0).trans (hlow r1).symm)
  have e0 := h0 (BitVec.ofNat 64 r0.val)
  have e1 := h0 (BitVec.ofNat 64 r1.val)
  rw [lowSeed_getLsbD_high ha r0, hr0] at e0
  rw [lowSeed_getLsbD_high ha r1, hr1, ← hGeq, e0] at e1
  exact absurd e1 (by decide)
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- [END_SUBGOALS]

-- [START_PROOF]
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h56 : (S_guess c).card = 56) : False :=
by
  classical
  -- Step 1: the forced circuit shape.
  obtain ⟨hsz, hGmix, hSobs, hgates, J, hJcard, hJS, hSJ⟩ :=
    card56_structure c hsize hinj (card_output_classes c hnonconst)
      (card_S_mix_le_card_G_mix c hinj) hobsSub h56
  -- Step 2: an inverting guess for every seed; a digit output copies the seed bit it decodes.
  choose G hG using hinv
  have hdigit : ∀ (k : Fin 64) (j : Fin (digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) →
      ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val := by
    intro k j hk w
    rw [← trace_outputs_eq hG w k, hk, Cslib.Circuits.Program.trace_input, inputWires_natAdd]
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
  -- Copied digits are `t`-known for every gate output bit `t`.
  have certJ : ∀ t : Fin 64, t ∉ S_guess c → ∀ j ∈ J,
      KnownAt obs t (fun w => digitBits rs (G w) j) := by
    intro t ht j hj
    obtain ⟨k, hk, hkj⟩ := hJsem j hj
    have hkt : k ≠ t := fun h => ht (h ▸ hk)
    exact (knownAt_seedBit obs (hSg5 k hk) hkt).congr hkj
  -- Step 5: each mixed gate yields one fresh digit (`mixed_gate_semantics` feeding
  -- `gate_step_extra_wire`).
  have step : ∀ (r : Fin c.size) (Gs : Finset (Fin 64)) (K : Finset (Fin (digitWidth rs))),
      (∀ q : Fin c.size, q.val < r.val → out q ∈ Gs) →
      (∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ out r) →
      (∀ j ∈ K, KnownAt obs (out r) (fun w => digitBits rs (G w) j)) →
      ∃ α : Fin (digitWidth rs), α ∉ K ∧
        ((∃ i : Fin 64, ∀ w : u64,
            digitBits rs (G w) α = (w.getLsbD (out r).val ^^ (obs w).getLsbD i.val)) ∨
         (∃ g ∈ Gs, ∀ w : u64,
            digitBits rs (G w) α = (w.getLsbD (out r).val ^^ w.getLsbD g.val))) := by
    intro r Gs K hq hGs hK
    obtain ⟨isXor, f, f', hval, hf, hf', hobsUse⟩ :=
      mixed_gate_semantics G hG out hout r (hGmixAll r)
    -- An earlier gate's output bit is one of the bits in `Gs`.
    have conv : ∀ f : u64 → Bool,
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) →
        ∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val := by
      rintro f ⟨q, hq', hfq⟩
      exact ⟨out q, hq q hq', hfq⟩
    exact gate_step_extra_wire hobs (fun w j => digitBits rs (G w) j) K Gs (out r) (hout5 r)
      hGs hK isXor f f'
      (hf.imp_right (Or.imp_left (conv f)))
      (hf'.imp_right (Or.imp_left (conv f')))
      (hobsUse.imp (Or.imp_right (conv f)) (Or.imp_right (conv f'))) hval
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
    · exact (knownAt_seedBit_xor_obsBit obs (hout5 r0) hab i0).congr h0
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
      · exact (knownAt_seedBit_xor_obsBit obs (hout5 r1) hbe i1).congr hi1
      · exact (knownAt_seedBit_xor_seedBit obs (hout5 r1) (hout5 r0) hbe hae).congr hba
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (knownAt_seedBit_xor_obsBit obs (hout5 r0) hae i0).congr h0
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
  exact card56_final_count hobs hprod_le G (S_guess c) h56 hSg5 J hJcard hJsem hcov
    (out r0) (out r1) (out r2) (hout5 r0) (hout5 r1) (hout5 r2) hab hae hbe
    (houtS r0) (houtS r1) (houtS r2) α0 α1 α2 hα0 hα1 hα2 i0 h0 h1 h2
-- [END_PROOF]
