-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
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
-/

/-- Both-odd `G = 3` lower bound: Layer 1 discharges 3-gate circuits
(`o_0..o_4 = w_0..w_4` free, `|S_guess| ≥ 56`) to a minimal `DecObsProps obs`;
Layer 2 verifies `DecObsProps (decorationSeed · 1 1)` in-kernel by reflection. -/
def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

def sep6 (t : Fin 6) : u64 :=
  match t with
  | ⟨0, _⟩ => 0xaaaaaaaaaaaaaaa1#64
  | ⟨1, _⟩ => 0xccccccccccccccc0#64
  | ⟨2, _⟩ => 0xf0f0f0f0f0f0f0e0#64
  | ⟨3, _⟩ => 0xff00ff00ff00ff01#64
  | ⟨4, _⟩ => 0xffff0000ffff0000#64
  | ⟨5, _⟩ => 0xffffffff00000003#64

structure DecObsProps11 (obs : u64 → u64) : Prop where
  low5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j
  lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
      c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64,
      (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false
  pair_pattern_lo : ∀ (i j : Fin 64) (bi bj : Bool), i ≠ j →
    ∃ r : Fin 32,
      (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
      (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = bj
  pair_pattern_hi : ∀ (i j : Fin 64) (bi bj : Bool), i ≠ j →
    ∃ r : Fin 32,
      (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
      (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = bj
  pair_not_imp_hi_b : ∀ (b : Bool) (l i : Fin 64),
    ∃ r : Fin 64,
      ((obs (seed64 r)).getLsbD l.val ^^ b ^^ decide (32 ≤ r.val)) = true ∧
      (obs (seed64 r)).getLsbD i.val = false
  triple_not_imp_hi : ∀ (c d i : Fin 64),
    ∃ r : Fin 64,
      ((obs (seed64 r)).getLsbD c.val ^^ (obs (seed64 r)).getLsbD d.val ^^
        decide (32 ≤ r.val)) = true ∧
      (obs (seed64 r)).getLsbD i.val = false
  triple_and_xor_not_zero : ∀ (i p q : Fin 64), p ≠ q →
    ∃ r : Fin 64,
      (obs (seed64 r)).getLsbD i.val = true ∧
      (obs (seed64 r)).getLsbD p.val ≠ (obs (seed64 r)).getLsbD q.val
  triple_and_sep6 : ∀ (i p q : Fin 64),
    (∃ r : Fin 64,
      (obs (seed64 r)).getLsbD i.val = true ∧
      (obs (seed64 r)).getLsbD p.val = true ∧
      (obs (seed64 r)).getLsbD q.val = true) ∨
    (∀ t : Fin 6,
      ¬ ((obs (sep6 t)).getLsbD i.val = true ∧
         (obs (sep6 t)).getLsbD p.val = true ∧
         (obs (sep6 t)).getLsbD q.val = true))

def trueBits (rs : List ℕ) (g : Fin rs.prod) : Finset (Fin (digitWidth rs)) :=
  Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)

abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

def G_const {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬ wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬ wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def S_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ ¬ wireUsesGuess c (c.outputs k))

def S_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    ¬ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def S_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop :=
  ∀ w : u64, ∃ g : Fin rs.prod,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
/-- Cardinality forcing: with 56 guess-only outputs, the circuit has exactly three gates, all mixed,
each the output of a mixed bit; the obs-only outputs are bits `0..4`; and the guess-only outputs are
56 distinct digit input wires `J`. -/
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
      (∀ k ∈ S_guess c, ∃ j ∈ J, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) := sorry

/-- A mixed gate `r` of an inverting circuit whose gates are all outputs (via `out`) computes its
output bit as `boolBin isXor (f w) (f' w)`, each argument being an obs bit, an earlier gate's output
bit, or a digit, and at least one argument being an obs bit or an earlier gate. -/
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
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val))) := sorry

/-- Extra-wire step: a gate computing the high seed bit `w_t` from "known" wires (obs bits, earlier
output bits, digits in `K`) plus at most one other digit must read a fresh digit `α ∉ K`, and that
digit equals `w_t` xor an obs bit or an earlier output bit. Uses only `pair_pattern_lo/hi`. -/
lemma gate_step_extra_wire {obs : u64 → u64} (hobs : DecObsProps11 obs) {D : ℕ}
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
       (∃ g ∈ Gs, ∀ w : u64, U w α = (w.getLsbD t.val ^^ w.getLsbD g.val))) := sorry

/-- Final capacity count: 56 digits copying the bits of `Sg` plus three fresh digits
`α0 = w_a ⊕ o_{i0}`, `α1`, `α2` contradict `rs.prod ≤ 2^58`, either through the strict half of
`hsupp` (an obs bit in `α1` or `α2`) or through a pigeonhole bijection onto `Bool^58`. -/
lemma card56_final_count {obs : u64 → u64} (hobs : DecObsProps11 obs) {rs : List ℕ}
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
    False := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) : False :=
by
  classical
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
-- [END_PROOF]