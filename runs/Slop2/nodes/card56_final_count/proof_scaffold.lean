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
def trueBits (rs : List ℕ) (g : Fin rs.prod) : Finset (Fin (digitWidth rs)) :=
  Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- [END_SUBGOALS]

-- [START_PROOF]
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
-- [END_PROOF]
