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
-- [END_SUBGOALS]

-- [START_PROOF]
theorem digitBits_pow_two_bijective (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M ∧ Function.Bijective (digitBits rs) :=
by
  induction rs generalizing M with
  | nil =>
    have h1 : (2 : ℕ) ^ M = 1 := by simpa using h.symm
    have hM : M = 0 := by
      rcases Nat.pow_eq_one.mp h1 with h2 | h2
      · omega
      · exact h2
    subst hM
    refine ⟨rfl, ?_⟩
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro g g' _
      have hg := g.isLt
      have hg' := g'.isLt
      simp only [List.prod_nil] at hg hg'
      exact Fin.ext (by omega)
    · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      simp [digitWidth]
  | cons r rs ih =>
    have hprod : r * rs.prod = 2 ^ M := by simpa [List.prod_cons] using h
    -- Factor `r * rs.prod = 2 ^ M` into two powers of two.
    obtain ⟨a, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hprod)
    obtain ⟨b, -, hP⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hprod)
    have hab : a + b = M := by
      apply Nat.pow_right_injective (le_refl 2)
      simp only [pow_add, ← hr, ← hP, hprod]
    obtain ⟨hw, hbij⟩ := ih b hP
    subst hr
    have hclog : Nat.clog 2 (2 ^ a) = a := Nat.clog_pow 2 a (by norm_num)
    have hPpos : 0 < rs.prod := by rw [hP]; positivity
    have hwidth : digitWidth (2 ^ a :: rs) = M := by
      show Nat.clog 2 (2 ^ a) + digitWidth rs = M
      rw [hclog, hw, hab]
    refine ⟨hwidth, ?_⟩
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro g g' heq
      -- Tail digits agree, so the remainders modulo `rs.prod` agree.
      have htail : digitBits rs g.modNat = digitBits rs g'.modNat := by
        funext j
        have := congrFun heq (Fin.natAdd (Nat.clog 2 (2 ^ a)) j)
        rwa [digitBits_cons_natAdd, digitBits_cons_natAdd] at this
      have hmod : g.val % rs.prod = g'.val % rs.prod :=
        congrArg Fin.val (hbij.1 htail)
      -- Head bits agree below `a`.
      have hhead : ∀ i < a, (g.val / rs.prod).testBit i = (g'.val / rs.prod).testBit i := by
        intro i hi
        have hi' : i < Nat.clog 2 (2 ^ a) := by rw [hclog]; exact hi
        have := congrFun heq (Fin.castAdd (digitWidth rs) ⟨i, hi'⟩)
        rwa [digitBits_cons_castAdd, digitBits_cons_castAdd] at this
      -- The quotients are below `2 ^ a`, so all their higher bits vanish.
      have hlt : ∀ x : Fin (2 ^ a :: rs).prod, x.val / rs.prod < 2 ^ a := by
        intro x
        have hx : x.val < 2 ^ a * rs.prod := by simpa [List.prod_cons] using x.isLt
        exact (Nat.div_lt_iff_lt_mul hPpos).2 hx
      have hdiv : g.val / rs.prod = g'.val / rs.prod := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < a
        · exact hhead i hi
        · have hpow : 2 ^ a ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt g) hpow),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt g') hpow)]
      apply Fin.ext
      rw [← Nat.div_add_mod g.val rs.prod, ← Nat.div_add_mod g'.val rs.prod, hdiv, hmod]
    · rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hwidth]
      exact h
-- [END_PROOF]