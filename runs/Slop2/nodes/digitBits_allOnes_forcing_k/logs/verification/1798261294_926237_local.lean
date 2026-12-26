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
theorem digitBits_allOnes_forcing_k (rs : List ℕ) (M k : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + k)) (hcard : J.card = M) :
    digitWidth rs ≤ M + k ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        (Finset.univ.filter (fun e : Fin (digitWidth rs) =>
          e ∉ J ∧ digitBits rs g e = true)).card < k :=
by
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
      (Finset.univ.filter
          (fun e : Fin (digitWidth (r :: rs')) => digitBits (r :: rs') g e = true)).card =
        (Finset.univ.filter
            (fun i : Fin (Nat.clog 2 r) => (g.val / rs'.prod).testBit i.val = true)).card +
          (Finset.univ.filter
            (fun j : Fin (digitWidth rs') =>
              digitBits rs' (Fin.modNat (m := r) g) j = true)).card := by
    intro r rs' g
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    have := Fin.sum_univ_add (a := Nat.clog 2 r) (b := digitWidth rs')
      (fun e => if digitBits (r :: rs') g e = true then 1 else 0)
    refine this.trans ?_
    simp only [digitBits_cons_castAdd, digitBits_cons_natAdd]
  have digitBits_support_bound : ∀ (rs' : List ℕ) (g : Fin rs'.prod),
      2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs') => digitBits rs' g e = true)).card
          ≤ rs'.prod ∧
        ((Finset.univ.filter (fun e : Fin (digitWidth rs') => digitBits rs' g e = true)).card
            < digitWidth rs' →
          2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs') => digitBits rs' g e = true)).card
            < rs'.prod) := by
    intro rs'
    induction rs' with
    | nil =>
      intro g
      have h0 : (Finset.univ.filter
          (fun e : Fin (digitWidth []) => digitBits [] g e = true)).card = 0 :=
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
  by_cases hW : digitWidth rs ≤ M + k
  · exact Or.inl hW
  · right
    intro g hg
    obtain ⟨h1, h2⟩ := digitBits_support_bound rs g
    set S := Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)
    set E := Finset.univ.filter
      (fun e : Fin (digitWidth rs) => e ∉ J ∧ digitBits rs g e = true)
    have hdisj : Disjoint J E := by
      rw [Finset.disjoint_left]
      intro x hxJ hxE
      exact (Finset.mem_filter.mp hxE).2.1 hxJ
    have hsub : J ∪ E ⊆ S := by
      refine Finset.union_subset ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg j hj⟩
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
    have hcardS : M + E.card ≤ S.card := by
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hcard] at hcard_le
      exact hcard_le
    by_contra hge
    have hMk_le : M + k ≤ S.card := by omega
    rcases Nat.lt_or_ge (M + k) S.card with hlt | hleS
    · have hp : 2 ^ (M + k) < 2 ^ S.card := Nat.pow_lt_pow_right Nat.one_lt_two hlt
      omega
    · have heq : S.card = M + k := by omega
      have hstrict := h2 (by omega)
      rw [heq] at hstrict
      omega
-- [END_PROOF]