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
theorem oneObs_r1_xor_obsAnd_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, g w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
      (∀ w : u64, g w = (w.getLsbD a.val ^^ Y₀ w)))
    (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)) : False :=
by
  classical
  -- (F1) low seeds `ofNat r` (r < 32) have every bit `k ≥ 5` clear.
  have hF1 : ∀ (r : Fin 32) (k : ℕ), 5 ≤ k → (BitVec.ofNat 64 r.val).getLsbD k = false := by
    intro r k hk
    have hlt : r.val < 2 ^ k :=
      lt_of_lt_of_le r.isLt
        (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hlt, Bool.and_false]
  -- (F2)/(F3) bits of the extra test point `2^b`.
  have hF2 : (BitVec.twoPow 64 b.val).getLsbD b.val = true := by
    simp [b.isLt]
  have hF3 : ∀ m : Fin 64, m ≠ b → (BitVec.twoPow 64 b.val).getLsbD m.val = false := by
    intro m hm
    simp [Fin.val_ne_of_ne hm]
  -- The identity `hval` on the test set: `f ⊕ g` vanishes on `B₀` and is `1` at `2^b`.
  have hB0 : ∀ r : Fin 32,
      (f (BitVec.ofNat 64 r.val) ^^ g (BitVec.ofNat 64 r.val)) = false := by
    intro r
    rw [← hval, hF1 r b.val hb]
  have ht : (f (BitVec.twoPow 64 b.val) ^^ g (BitVec.twoPow 64 b.val)) = true := by
    rw [← hval, hF2]
  generalize BitVec.twoPow 64 b.val = t at hF3 ht
  -- (K) on the test set `B₀ ∪ {t}`, every seed bit `k ≥ 5`, `k ≠ b` is clear.
  have hK : ∀ k : Fin 64, 5 ≤ k.val → k ≠ b → ∀ w : u64,
      ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) → w.getLsbD k.val = false := by
    intro k hk hkb w hw
    rcases hw with ⟨r, rfl⟩ | rfl
    · exact hF1 r k.val hk
    · exact hF3 k hkb
  -- Collapse: on the test set each wire is `0`, some `o_i`, or `o_p ∧ o_q`.
  have hcol : ∀ h : u64 → Bool,
      ((∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
        (∀ w : u64, h w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
        (∀ w : u64, h w = (w.getLsbD a.val ^^ Y₀ w))) →
      (∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) → h w = false) ∨
      (∃ i : Fin 64, ∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) →
        h w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) →
        h w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) := by
    intro h hh
    rcases hh with ⟨i, hi⟩ | hA | ⟨m, hm5, hmb, hm⟩ | hX
    · exact Or.inr (Or.inl ⟨i, fun w _ => hi w⟩)
    · exact Or.inr (Or.inr fun w _ => hA w)
    · exact Or.inl fun w hw => by rw [hm w]; exact hK m hm5 hmb w hw
    · rcases hY₀ with ⟨i₀, hi₀⟩ | hYA
      · exact Or.inr (Or.inl ⟨i₀, fun w hw => by
          rw [hX w, hK a ha hab w hw, Bool.false_xor, hi₀ w]⟩)
      · exact Or.inr (Or.inr fun w hw => by
          rw [hX w, hK a ha hab w hw, Bool.false_xor, hYA w])
  have memB : ∀ r : Fin 32,
      (∃ r' : Fin 32, BitVec.ofNat 64 r.val = BitVec.ofNat 64 r'.val) ∨
        BitVec.ofNat 64 r.val = t := fun r => Or.inl ⟨r, rfl⟩
  have memt : (∃ r' : Fin 32, t = BitVec.ofNat 64 r'.val) ∨ t = t := Or.inr rfl
  -- The 3 × 3 table of forms.
  rcases hcol f hf with hfZ | ⟨i, hfO⟩ | hfA <;>
    rcases hcol g hg with hgZ | ⟨j, hgO⟩ | hgA
  · -- (Z, Z)
    rw [hfZ t memt, hgZ t memt] at ht
    simp at ht
  · -- (Z, O j)
    obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 j j
    have h1 := hB0 r
    rw [hfZ _ (memB r), hgO _ (memB r), hr] at h1
    simp at h1
  · -- (Z, A)
    obtain ⟨r, hr1, hr2⟩ := hobs.pair_11_B0 p q
    have h1 := hB0 r
    rw [hfZ _ (memB r), hgA _ (memB r), hr1, hr2] at h1
    simp at h1
  · -- (O i, Z)
    obtain ⟨r, hr, -⟩ := hobs.pair_11_B0 i i
    have h1 := hB0 r
    rw [hgZ _ (memB r), hfO _ (memB r), hr] at h1
    simp at h1
  · -- (O i, O j)
    by_cases hij : i = j
    · subst hij
      rw [hfO t memt, hgO t memt] at ht
      simp at ht
    · obtain ⟨r, hr1, hr2⟩ := hobs.pair_01_B0 i j hij
      have h1 := hB0 r
      rw [hfO _ (memB r), hgO _ (memB r), hr1, hr2] at h1
      simp at h1
  · -- (O i, A)
    by_cases hpi : p = i
    · subst hpi
      by_cases hqp : q = p
      · subst hqp
        rw [hfO t memt, hgA t memt] at ht
        simp at ht
      · obtain ⟨r, hr1, hr2⟩ := hobs.pair_01_B0 q p hqp
        have h1 := hB0 r
        rw [hfO _ (memB r), hgA _ (memB r), hr1, hr2] at h1
        simp at h1
    · obtain ⟨r, hr1, hr2⟩ := hobs.pair_01_B0 p i hpi
      have h1 := hB0 r
      rw [hfO _ (memB r), hgA _ (memB r), hr1, hr2] at h1
      simp at h1
  · -- (A, Z)
    obtain ⟨r, hr1, hr2⟩ := hobs.pair_11_B0 p q
    have h1 := hB0 r
    rw [hgZ _ (memB r), hfA _ (memB r), hr1, hr2] at h1
    simp at h1
  · -- (A, O j)
    by_cases hpj : p = j
    · subst hpj
      by_cases hqp : q = p
      · subst hqp
        rw [hfA t memt, hgO t memt] at ht
        simp at ht
      · obtain ⟨r, hr1, hr2⟩ := hobs.pair_01_B0 q p hqp
        have h1 := hB0 r
        rw [hfA _ (memB r), hgO _ (memB r), hr1, hr2] at h1
        simp at h1
    · obtain ⟨r, hr1, hr2⟩ := hobs.pair_01_B0 p j hpj
      have h1 := hB0 r
      rw [hfA _ (memB r), hgO _ (memB r), hr1, hr2] at h1
      simp at h1
  · -- (A, A)
    rw [hfA t memt, hgA t memt] at ht
    simp at ht
-- [END_PROOF]