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
lemma wire_class_facts {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r) ∧
    (∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
        ∃ r ∈ G_guess c, c.outputs k = .gate r) ∧
    (∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
        ∃ r ∈ G_obs c, c.outputs k = .gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size ∧
    ((∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) →
        (S_obs c).card + (S_guess c).card + (S_mix c).card = 64) ∧
    (Function.Injective c.outputs → ∀ R : Finset (Fin c.size), R ⊆ G_mix c →
        (∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) →
        (S_mix c).card + R.card ≤ (G_mix c).card) := sorry

lemma card58_regimeA_impossible (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False := sorry

lemma card58_firstMixedOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hcount : (S_obs c).card + (S_mix c).card = 6)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)))
    (hsum3 : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card ≤ 3)
    (hGguess : (G_guess c).card = 0) (hGmix2 : 2 ≤ (G_mix c).card)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (r₀ : Fin c.size) (hr₀ : r₀ ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r₀ ≤ r)
    (a : Fin 64) (ha : c.outputs a = .gate r₀) : False := sorry

lemma card58_oneGuessGate_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
    (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False := sorry

lemma card58_secondGateOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGguess : (G_guess c).card = 0)
    (r₀ r₁ : Fin c.size) (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1)
    (hr₀mix : r₀ ∈ G_mix c) (hr₁mix : r₁ ∈ G_mix c)
    (a : Fin 64) (ha : c.outputs a = .gate r₁) : False := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem mixed_regime_card58_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hrs : rs.prod = 2 ^ 58) (hw : digitWidth rs = 58)
    (hbij : Function.Bijective (digitBits rs))
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hguess : (S_guess c).card = 58)
    (hreg :
      (S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
      (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card)) :
    False :=
by
  obtain ⟨-, -, -, hsum, hout, hcnt⟩ := wire_class_facts c
  have hcount64 := hout hnonconst
  have hguessD : (S_guess c).card = digitWidth rs := by rw [hguess, hw]
  have hcount : (S_obs c).card + (S_mix c).card = 6 := by omega
  -- Every mixed output is a distinct mixed gate.
  have hmixle : (S_mix c).card ≤ (G_mix c).card := by
    have h0 := hcnt hinj ∅ (Finset.empty_subset _) (by simp)
    simpa using h0
  rcases hreg with ⟨hobsSet, -, hGobs, hGguess, hGmix, hSmix⟩ | ⟨hobsSub, hGmix2⟩
  · exact card58_regimeA_impossible obs hobs rs c hinv hinj hguessD hobsSet hGobs hGguess
      hGmix hSmix
  · have h4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
    have hobs4 : (S_obs c).card ≤ 4 := by
      have := Finset.card_le_card hobsSub
      omega
    -- Once `|S_obs| = 4`, the subset `S_obs ⊆ {0,1,2,3}` is an equality.
    have hobsEq : (S_obs c).card = 4 → S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) := by
      intro h
      exact Finset.eq_of_subset_of_card_le hobsSub (by omega)
    by_cases hG : (G_guess c).card = 0
    · have hne : (G_mix c).Nonempty := Finset.card_pos.mp (by omega)
      have hr₀ : (G_mix c).min' hne ∈ G_mix c := Finset.min'_mem _ _
      have hmin : ∀ r ∈ G_mix c, (G_mix c).min' hne ≤ r := fun r hr => Finset.min'_le _ r hr
      by_cases hout0 : ∃ a, c.outputs a = .gate ((G_mix c).min' hne)
      · -- The first mixed gate is an output.
        obtain ⟨a, ha⟩ := hout0
        exact card58_firstMixedOutput_impossible obs hobs rs c hinv hinj hguessD hcount hobsSub
          (by omega) hG hGmix2 hmixle _ hr₀ hmin a ha
      · -- The first mixed gate is hidden: this forces three mixed gates and gate 1 an output.
        push_neg at hout0
        have h1 := hcnt hinj {(G_mix c).min' hne} (by simpa using hr₀) (by simpa using hout0)
        rw [Finset.card_singleton] at h1
        have hGmix3 : (G_mix c).card = 3 := by omega
        have hsize3 : c.size = 3 := by omega
        have hobsSet := hobsEq (by omega)
        have huniv : G_mix c = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hGmix3, Fintype.card_fin, hsize3])
        have hr₀val : ((G_mix c).min' hne).val = 0 := by
          have hle := hmin ⟨0, by omega⟩ (by rw [huniv]; exact Finset.mem_univ _)
          have hle' : ((G_mix c).min' hne).val ≤ 0 := hle
          omega
        have hz1 : (⟨1, by omega⟩ : Fin c.size) ∈ G_mix c := by
          rw [huniv]; exact Finset.mem_univ _
        have hz1out : ∃ a, c.outputs a = .gate (⟨1, by omega⟩ : Fin c.size) := by
          by_contra hno
          push_neg at hno
          have hne01 : (G_mix c).min' hne ≠ (⟨1, by omega⟩ : Fin c.size) := by
            intro h
            have := congrArg Fin.val h
            simp only at this
            omega
          have h2 := hcnt hinj {(G_mix c).min' hne, (⟨1, by omega⟩ : Fin c.size)}
            (by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr
              · exact hr₀
              · rw [Finset.mem_singleton.mp hr]; exact hz1)
            (by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr
              · exact hout0
              · rw [Finset.mem_singleton.mp hr]; exact hno)
          rw [Finset.card_pair hne01] at h2
          omega
        obtain ⟨a, ha⟩ := hz1out
        exact card58_secondGateOutput_impossible obs hobs rs c hinv hinj hguessD hobsSet hG
          _ _ hr₀val rfl hr₀ hz1 a ha
    · -- One guess-only gate: the counts are forced and both mixed gates are outputs.
      have hGg1 : (G_guess c).card = 1 := by omega
      have hGm2 : (G_mix c).card = 2 := by omega
      have hGc0 : (G_const c).card = 0 := by omega
      have hGo0 : (G_obs c).card = 0 := by omega
      have hSobs4 : (S_obs c).card = 4 := by omega
      have hobsSet := hobsEq hSobs4
      have hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r := by
        intro r hr
        by_contra hno
        push_neg at hno
        have h1 := hcnt hinj {r} (by simpa using hr) (by simpa using hno)
        rw [Finset.card_singleton] at h1
        omega
      exact card58_oneGuessGate_impossible obs hobs rs c hinv hinj hguessD hobsSet hGc0 hGo0
        hGg1 hGm2 hhit
-- [END_PROOF]