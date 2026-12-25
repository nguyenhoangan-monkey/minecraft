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
theorem card57_obs_and_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := sorry

theorem card57_obs_eq_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    (∀ (i p : Fin 64), 4 ≤ p.val →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val) ∧
    (∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val)) := sorry

theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val) := sorry

theorem card57_gf2_gate_cases {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n g),
      (∀ k : Fin g, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin g, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      p.wireSupport (Cslib.Circuits.Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
      ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
         else (p.trace gf2Interp x v && p.trace gf2Interp x v')) := sorry

theorem card57_output_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64) (hsize : c.size = 3)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGguess : (G_guess c).card = 0) :
    (∀ r : Fin c.size, ∃ x : Fin 64, 4 ≤ x.val ∧
        c.outputs x = Cslib.Circuits.Wire.gate r ∧
        wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
        wireUsesGuess c (Cslib.Circuits.Wire.gate r)) ∧
    (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧
        c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
    57 ≤ (guessInIndices c).card := sorry

theorem card57_gate0_extra (obs : u64 → u64) {D : ℕ}
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (hTwo : ∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
    (J : Finset (Fin D)) (U : u64 → Fin D → Bool) (a : Fin 64) (ha : 4 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (i : Fin 64) (j : Fin D)
    (hval : ∀ w : u64, w.getLsbD a.val =
      (if isXor then ((obs w).getLsbD i.val ^^ U w j)
       else ((obs w).getLsbD i.val && U w j))) :
    ∃ i₀ : Fin 64, ∃ α₀ : Fin D, α₀ ∉ J ∧
      ∀ w : u64, U w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) := sorry

theorem card57_gate1_extra (obs : u64 → u64) {D : ℕ}
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (hTwo : ∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
    (J : Finset (Fin D)) (U : u64 → Fin D → Bool) (a b : Fin 64)
    (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (V : u64 → Option (Fin 64 ⊕ Fin D) → Bool)
    (hVnone : ∀ w : u64, V w none = w.getLsbD a.val)
    (hVobs : ∀ (w : u64) (i : Fin 64), V w (some (Sum.inl i)) = (obs w).getLsbD i.val)
    (hVguess : ∀ (w : u64) (j : Fin D), V w (some (Sum.inr j)) = U w j)
    (isXor : Bool) (d d' : Option (Fin 64 ⊕ Fin D))
    (hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨ (∃ i, d' = some (Sum.inl i)))
    (hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨ (∃ j, d' = some (Sum.inr j)))
    (hval : ∀ w : u64, w.getLsbD b.val =
      (if isXor then (V w d ^^ V w d') else (V w d && V w d'))) :
    ∃ α₁ : Fin D, α₁ ∉ J ∧
      ((∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := sorry

theorem card57_close (obs : u64 → u64) {D : ℕ}
    (hOne : ∀ (i p : Fin 64), 4 ≤ p.val →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val)
    (hPair : ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val))
    (hB1 : ∀ i : Fin 64, ∃ r : Fin 16,
      (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false)
    (J : Finset (Fin D)) (hJcard : 57 ≤ J.card) (U : u64 → Fin D → Bool)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (i₀ : Fin 64) (α₀ α₁ : Fin D) (hα₀ : α₀ ∉ J) (hα₁ : α₁ ∉ J)
    (h0 : ∀ w : u64, U w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))
    (h1 : (∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
          (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val)))
    (hforce : D ≤ 58 ∨
      ∀ w : u64, (∀ j ∈ J, U w j = true) → ∀ e : Fin D, e ∉ J → U w e = false) :
    False := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem mixed_regime_card57_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size = 3)
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGmix : (G_mix c).card = 3)
    (hGconst : (G_const c).card = 0)
    (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 0)
    (hforce : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False :=
by
  classical
  -- Fix one guess per word; every wire now has a semantic value as a function of `w`.
  choose g hg using hinv
  -- Output bit `k` of the circuit, fed `(obs w, g w)`, is `w_k`.
  have hbit : ∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) =
        w.getLsbD k.val := by
    intro w k
    have h := congrArg (fun bv : u64 => bv.getLsbD k.val) (hg w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at h
    exact h
  -- Values of the input wires.
  have hobsIn : ∀ (w : u64) (i : Fin 64),
      inputWires rs (obs w) (g w) (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val := by
    intro w i
    rw [inputWires_castAdd]
    rfl
  have hguessIn : ∀ (w : u64) (j : Fin (digitWidth rs)),
      inputWires rs (obs w) (g w) (Fin.natAdd 64 j) = digitBits rs (g w) j :=
    fun w j => inputWires_natAdd _ _ _ _
  have hsupp_in : ∀ ι : Fin (64 + digitWidth rs),
      c.program.wireSupport (Cslib.Circuits.Wire.input ι) = {ι} :=
    fun ι => Cslib.Circuits.Program.wireSupport_input _ _
  -- Every input index is an obs index or a guess index.
  have hsplit : ∀ ι : Fin (64 + digitWidth rs),
      (∃ i : Fin 64, ι = Fin.castAdd (digitWidth rs) i) ∨
        ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j := by
    intro ι
    by_cases h : ι.val < 64
    · exact Or.inl ⟨⟨ι.val, h⟩, Fin.ext (by simp)⟩
    · exact Or.inr ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp; omega)⟩
  -- Combinatorial structure of the output classes.
  obtain ⟨hgates, hJm, hJcard⟩ :=
    card57_output_structure c hsize hinj hobsSet hguessCard hmixCard hGguess
  have h0lt : 0 < c.size := by omega
  have h1lt : 1 < c.size := by omega
  obtain ⟨a, ha, hoa, hO₀, hG₀⟩ := hgates ⟨0, h0lt⟩
  obtain ⟨b, hb, hob, hO₁, hG₁⟩ := hgates ⟨1, h1lt⟩
  have hab : a ≠ b := by
    intro h
    subst h
    rw [hoa] at hob
    have := congrArg Fin.val (Cslib.Circuits.Wire.gate.inj hob)
    simp at this
  -- Gate 0 carries `w_a`, gate 1 carries `w_b`.
  have hgv0 : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Cslib.Circuits.Wire.gate ⟨0, h0lt⟩) = w.getLsbD a.val := by
    intro w
    rw [← hoa]
    exact hbit w a
  have hgv1 : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Cslib.Circuits.Wire.gate ⟨1, h1lt⟩) = w.getLsbD b.val := by
    intro w
    rw [← hob]
    exact hbit w b
  -- Every guess wire read by an output equals a high bit `w_m`, with `m` not a gate output.
  have hJw : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, hmo⟩ := hJm j hj
    refine ⟨m, hm4, ?_, ?_, ?_⟩
    · rintro rfl
      rw [hoa] at hmo
      cases hmo
    · rintro rfl
      rw [hob] at hmo
      cases hmo
    · intro w
      rw [← hbit w m, hmo, Cslib.Circuits.Program.trace_input, hguessIn]
  -- The three consequences of `DecObsProps`.
  have hAnd := card57_obs_and_highBit obs hobs
  obtain ⟨hOne, hTwo⟩ := card57_obs_eq_highBits obs hobs
  have hPair := card57_obs_pair_highBits obs hobs
  -- Gate 0: an XOR of an obs wire with an extra guess wire.
  obtain ⟨i₀, α₀, hα₀, h0⟩ : ∃ i₀ : Fin 64, ∃ α₀ : Fin (digitWidth rs),
      α₀ ∉ guessInIndices c ∧
      ∀ w : u64, digitBits rs (g w) α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) := by
    rcases card57_gf2_gate_cases c.program ⟨0, h0lt⟩ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hO₀
      rw [hemp] at ht
      simp at ht
    · obtain ⟨ι, rfl⟩ : ∃ ι, v = Cslib.Circuits.Wire.input ι := by
        cases v with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hvlt k rfl) (by simp)
      obtain ⟨ι', rfl⟩ : ∃ ι', v' = Cslib.Circuits.Wire.input ι' := by
        cases v' with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hv'lt k rfl) (by simp)
      simp only [wireUsesObs, wireUsesGuess, hsupp, hsupp_in] at hO₀ hG₀
      have hval : ∀ w : u64, w.getLsbD a.val =
          (if isXor then (inputWires rs (obs w) (g w) ι ^^ inputWires rs (obs w) (g w) ι')
           else (inputWires rs (obs w) (g w) ι && inputWires rs (obs w) (g w) ι')) := by
        intro w
        rw [← hgv0 w, htr]
        simp only [Cslib.Circuits.Program.trace_input]
      have hJa : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
          ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
        intro j hj
        obtain ⟨m, hm4, hma, _, hmw⟩ := hJw j hj
        exact ⟨m, hm4, hma, hmw⟩
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases hsplit ι' with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · -- two obs inputs: the gate uses no guess
        exfalso
        obtain ⟨t, ht, hge⟩ := hG₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hge <;> omega
      · exact card57_gate0_extra obs hAnd hTwo (guessInIndices c)
          (fun w j => digitBits rs (g w) j) a ha hJa isXor i j' (fun w => by
            rw [hval w, hobsIn, hguessIn])
      · exact card57_gate0_extra obs hAnd hTwo (guessInIndices c)
          (fun w j => digitBits rs (g w) j) a ha hJa isXor i' j (fun w => by
            rw [hval w, hobsIn, hguessIn]
            cases isXor <;> simp [Bool.xor_comm, Bool.and_comm])
      · -- two guess inputs: the gate uses no obs
        exfalso
        obtain ⟨t, ht, hlt⟩ := hO₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hlt
  -- Gate 1: describe each argument as gate 0, an obs wire, or a guess wire.
  let V : u64 → Option (Fin 64 ⊕ Fin (digitWidth rs)) → Bool := fun w e =>
    e.elim (w.getLsbD a.val)
      (Sum.elim (fun i => (obs w).getLsbD i.val) (fun j => digitBits rs (g w) j))
  have desc : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 1) →
      ∃ e : Option (Fin 64 ⊕ Fin (digitWidth rs)),
        (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v = V w e) ∧
        ((∃ t ∈ c.program.wireSupport v, t.val < 64) → e = none ∨ ∃ i, e = some (Sum.inl i)) ∧
        ((∃ t ∈ c.program.wireSupport v, 64 ≤ t.val) → e = none ∨ ∃ j, e = some (Sum.inr j)) := by
    intro v hv
    cases v with
    | gate k =>
      have hk : k = ⟨0, h0lt⟩ := Fin.ext (by have := hv k rfl; simp; omega)
      subst hk
      exact ⟨none, fun w => hgv0 w, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | input ι =>
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨some (Sum.inl i), fun w => ?_, fun _ => Or.inr ⟨i, rfl⟩, fun h => ?_⟩
        · show c.program.trace gf2Interp _ _ = (obs w).getLsbD i.val
          rw [Cslib.Circuits.Program.trace_input, hobsIn]
        · exfalso
          obtain ⟨t, ht, hge⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hge
          omega
      · refine ⟨some (Sum.inr j), fun w => ?_, fun h => ?_, fun _ => Or.inr ⟨j, rfl⟩⟩
        · show c.program.trace gf2Interp _ _ = digitBits rs (g w) j
          rw [Cslib.Circuits.Program.trace_input, hguessIn]
        · exfalso
          obtain ⟨t, ht, hlt⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hlt
  have hJb : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, _, hmb, hmw⟩ := hJw j hj
    exact ⟨m, hm4, hmb, hmw⟩
  obtain ⟨α₁, hα₁, h1⟩ : ∃ α₁ : Fin (digitWidth rs), α₁ ∉ guessInIndices c ∧
      ((∃ i₁ : Fin 64, ∀ w : u64,
          digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    rcases card57_gf2_gate_cases c.program ⟨1, h1lt⟩ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hO₁
      rw [hemp] at ht
      simp at ht
    · obtain ⟨d, hd1, hd2, hd3⟩ := desc v hvlt
      obtain ⟨d', hd1', hd2', hd3'⟩ := desc v' hv'lt
      have hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨
          (∃ i, d' = some (Sum.inl i)) := by
        obtain ⟨t, ht, hlt⟩ := hO₁
        rw [hsupp, Finset.mem_union] at ht
        rcases ht with ht | ht
        · rcases hd2 ⟨t, ht, hlt⟩ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hd2' ⟨t, ht, hlt⟩ with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
      have hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨
          (∃ j, d' = some (Sum.inr j)) := by
        obtain ⟨t, ht, hge⟩ := hG₁
        rw [hsupp, Finset.mem_union] at ht
        rcases ht with ht | ht
        · rcases hd3 ⟨t, ht, hge⟩ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hd3' ⟨t, ht, hge⟩ with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
      have hval : ∀ w : u64, w.getLsbD b.val =
          (if isXor then (V w d ^^ V w d') else (V w d && V w d')) := by
        intro w
        rw [← hgv1 w, htr, hd1, hd1']
      exact card57_gate1_extra obs hAnd hTwo (guessInIndices c)
        (fun w j => digitBits rs (g w) j) a b ha hb hab hJb V (fun _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) isXor d d' hobsUse hguessUse hval
  -- Close with the forcing disjunction, specialised to the chosen guesses.
  have hJ8 : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, _, _, hmw⟩ := hJw j hj
    exact ⟨m, hm4, hmw⟩
  have hforce' : digitWidth rs ≤ 58 ∨
      ∀ w : u64, (∀ j ∈ guessInIndices c, digitBits rs (g w) j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs (g w) e = false :=
    hforce.imp id (fun h w => h (g w))
  exact card57_close obs hOne hPair hobs.not_one_B1_16 (guessInIndices c) hJcard
    (fun w j => digitBits rs (g w) j) hJ8 a b ha hb hab i₀ α₀ α₁ hα₀ hα₁ h0 h1 hforce'
-- [END_PROOF]