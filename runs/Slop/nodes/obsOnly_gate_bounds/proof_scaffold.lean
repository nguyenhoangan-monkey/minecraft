-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker
set_option maxHeartbeats 4000000
def gf2DotAux {m : ℕ} : ℕ → BitVec m → BitVec m → Bool
  | 0, _, _ => false
  | k + 1, u, v => Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)

def gf2InnerProduct {m : ℕ} (u v : BitVec m) : Bool :=
  gf2DotAux m u v

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

structure DecObsProps (obs : u64 → u64) : Prop where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  low_eq4 : ∀ (w : u64), (obs w).getLsbD 4 = !(w.getLsbD 4)
  lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
      c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64,
      (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false
  not_zero_B0_16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true
  not_one_B1_16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false
  not_one_B0_hi16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.ofNat 64 (16 + r.val))).getLsbD i.val = false
  ne_w4_B0 : ∀ i : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val ≠ (BitVec.ofNat 64 r.val).getLsbD 4
  pair_not_imp_hi : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((obs (seed64 r)).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
    (obs (seed64 r)).getLsbD i.val = false
  pair_not_imp_w4 : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((obs (seed64 r)).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
    (obs (seed64 r)).getLsbD i.val = false
  pair_and_not_zero_B0 : ∀ i j : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
    (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = true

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
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
theorem circuitInverts_basic (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod := sorry

theorem obsInput_output_lt_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (i : Fin (64 + digitWidth rs))
    (hk : c.outputs k = Cslib.Circuits.Wire.input i) (hi : i.val < 64) : k.val < 4 := sorry

theorem obsGate_cone_output_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 4 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Cslib.Circuits.Wire.gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r := sorry

theorem output_class_card_bounds {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Cslib.Circuits.Wire.input i →
      i.val < 64 → k.val < 4) :
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧
    (S_mix c).card ≤ (G_mix c).card ∧
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ (G_obs c).card ∧
    (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card ∧
    (∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := sorry

theorem obsGates_three_high_card_le_one (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4)
    (h3 : 3 ≤ (G_const c).card + (G_obs c).card) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1 := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem obsOnly_gate_bounds (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (((S_guess c).card = 58 ∧
      ((S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
       (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card))) ∨
     (S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) ∧
      (S_guess c).card = 57 ∧ (S_mix c).card = 3 ∧ (G_mix c).card = 3 ∧
      (G_const c).card = 0 ∧ (G_obs c).card = 0 ∧ (G_guess c).card = 0)) :=
by
  obtain ⟨hinj, hne, hcap⟩ := circuitInverts_basic obs rs c hinv
  have hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4 :=
    fun k i hk hi => obsInput_output_lt_four obs hobs rs c hinv k i hk hi
  obtain ⟨hsum, hmix, hT, hobsT, hTgate, hG⟩ := output_class_card_bounds c hinj hne hlow
  -- capacity: at most 58 guess-only outputs
  have hS58 : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hcap.trans hle)
  refine ⟨hinj, hne, hcap, ?_⟩
  set T := (S_obs c).filter (fun k => 4 ≤ k.val) with hTdef
  -- every obs-only output outside `T` sits at a bit below 4
  have hlowObs : ∀ k ∈ S_obs c, k ∉ T → k.val < 4 := by
    intro k hk hkT
    by_contra h
    exact hkT (Finset.mem_filter.mpr ⟨hk, by omega⟩)
  by_cases hA : 3 ≤ (G_const c).card + (G_obs c).card
  · -- Case A: all gates constant or obs-only; at most one high obs output, no mixed output
    exfalso
    have hT1 : T.card ≤ 1 :=
      obsGates_three_high_card_le_one obs hobs rs c hsize hinv hinj hlow hA
    omega
  · -- Case B: at most two constant/obs-only gates
    -- (C1) every high obs-only output is bit 4 and is preceded by a constant gate
    have hC1 : ∀ k ∈ T, k.val = 4 ∧ 1 ≤ (G_const c).card := by
      intro k hk
      obtain ⟨r, hr, hout⟩ := hTgate k hk
      have hk4 : 4 ≤ k.val := (Finset.mem_filter.mp hk).2
      have hsub : (G_const c ∪ G_obs c).filter (fun s => s < r) ⊆
          (G_const c ∪ G_obs c).erase r := by
        intro s hs
        rw [Finset.mem_filter] at hs
        exact Finset.mem_erase.mpr ⟨ne_of_lt hs.2, hs.1⟩
      have hrmem : r ∈ G_const c ∪ G_obs c := Finset.mem_union_right _ hr
      have hcard1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hrmem] at hcard1
      have hunion := Finset.card_union_le (G_const c) (G_obs c)
      have hpos' := Finset.card_pos.mpr ⟨r, hrmem⟩
      obtain ⟨hk4', s, hs, _⟩ :=
        obsGate_cone_output_four obs hobs rs c hinv k hk4 r hout hr (by omega)
      exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
    by_cases hTne : T.Nonempty
    · -- B1: regime 1a
      obtain ⟨k₀, hk₀⟩ := hTne
      have hnc : 1 ≤ (G_const c).card := (hC1 k₀ hk₀).2
      have hT1 : T.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact Fin.ext (by rw [(hC1 a ha).1, (hC1 b hb).1])
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
      have hsub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) := by
        intro k hk
        by_cases hkT : k ∈ T
        · have h4 := (hC1 k hkT).1
          have : k = 4 := Fin.ext h4
          simp [this]
        · have h4 := hlowObs k hk hkT
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
      have hcard5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by decide
      have hSobs5 : (S_obs c).card = 5 := by
        have := Finset.card_le_card hsub
        omega
      left
      refine ⟨by omega, Or.inl ⟨?_, by omega, by omega, by omega, by omega, by omega⟩⟩
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · -- B2: no high obs-only output
      rw [Finset.not_nonempty_iff_eq_empty] at hTne
      have hTcard : T.card = 0 := by rw [hTne]; rfl
      have hsub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) := by
        intro k hk
        have hkT : k ∉ T := by rw [hTne]; exact Finset.notMem_empty k
        have h4 := hlowObs k hk hkT
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      have hcard4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
      by_cases h58 : (S_guess c).card = 58
      · left
        exact ⟨h58, Or.inr ⟨hsub, by omega⟩⟩
      · right
        have hSobs4 : (S_obs c).card = 4 := by
          have := Finset.card_le_card hsub
          omega
        refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega, by omega, by omega,
          by omega, by omega, by omega⟩
-- [END_PROOF]