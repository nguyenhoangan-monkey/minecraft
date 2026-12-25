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
theorem digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M)
    (hsurj : Function.Surjective (fun g : Fin rs.prod => fun j : J => digitBits rs g j.val)) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false :=
by
  -- s1: a number with `k` one-bits among its low `c` bits satisfies `2^k ≤ d % 2^c + 1`.
  have s1 : ∀ c d : ℕ,
      2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤ d % 2 ^ c + 1 := by
    intro c d
    induction c with
    | zero => simp
    | succ c ih =>
      have hsplit :
          (Finset.univ.filter (fun i : Fin (c + 1) => d.testBit i.val = true)).card =
            (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card +
              (if d.testBit c = true then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp
      have hk : (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤ c := by
        simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true))
      have hpow : 2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤ 2 ^ c :=
        Nat.pow_le_pow_right (by norm_num) hk
      have hmod : d % 2 ^ (c + 1) = d % 2 ^ c + 2 ^ c * (d / 2 ^ c % 2) := Nat.mod_pow_succ
      have hbit : d.testBit c = decide (d / 2 ^ c % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
      rw [hsplit, hmod]
      rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ c) with h | h
      · rw [hbit, h]
        simpa using ih
      · rw [hbit, h]
        simp only [decide_true, ite_true, mul_one, pow_succ]
        omega
  -- s3: per-digit bound, using `Nat.lt_clog_iff_pow_lt` for the strict part.
  have s3 : ∀ r d : ℕ, d < r →
      2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card ≤ r ∧
      ((Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < Nat.clog 2 r →
        2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card < r) := by
    intro r d hd
    refine ⟨?_, fun hk => (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hk⟩
    have h1 := s1 (Nat.clog 2 r) d
    have h2 : d % 2 ^ (Nat.clog 2 r) ≤ d := Nat.mod_le _ _
    omega
  -- s4 [CRUX]: `2^s ≤ rs.prod`, strictly if some bit is zero; induction on the radix list.
  have s4 : ∀ (rs : List ℕ) (g : Fin rs.prod),
      2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          ≤ rs.prod ∧
      ((Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          < digitWidth rs →
        2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          < rs.prod) := by
    intro rs
    induction rs with
    | nil =>
      intro g
      have h0 : (Finset.univ.filter
          (fun e : Fin (digitWidth []) => digitBits [] g e = true)).card = 0 :=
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
      have hsplit :
          (Finset.univ.filter
              (fun e : Fin (digitWidth (r :: rs)) => digitBits (r :: rs) g e = true)).card =
            (Finset.univ.filter
                (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val = true)).card +
              (Finset.univ.filter
                (fun j : Fin (digitWidth rs) =>
                  digitBits rs (Fin.modNat (m := r) g) j = true)).card := by
        rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
        have := Fin.sum_univ_add (a := Nat.clog 2 r) (b := digitWidth rs)
          (fun e => if digitBits (r :: rs) g e = true then 1 else 0)
        refine this.trans ?_
        simp only [digitBits_cons_castAdd, digitBits_cons_natAdd]
      obtain ⟨hh1, hh2⟩ := s3 r (g.val / rs.prod) hd
      obtain ⟨ht1, ht2⟩ := ih (Fin.modNat (m := r) g)
      have hW : digitWidth (r :: rs) = Nat.clog 2 r + digitWidth rs := rfl
      have hprod : (r :: rs).prod = r * rs.prod := List.prod_cons
      rw [hsplit, pow_add]
      refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
      refine lt_of_lt_of_eq ?_ hprod.symm
      rcases Nat.lt_or_ge
          (Finset.univ.filter
            (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val = true)).card
          (Nat.clog 2 r) with h | h
      · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
      · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr
  -- s5: assembly.
  by_cases hW : digitWidth rs ≤ M + 1
  · exact Or.inl hW
  right
  intro g hg e he
  by_contra hbit
  have hbit' : digitBits rs g e = true := by simpa using hbit
  obtain ⟨h1, h2⟩ := s4 rs g
  set S := Finset.univ.filter (fun x : Fin (digitWidth rs) => digitBits rs g x = true) with hS
  have hsub : insert e J ⊆ S := by
    rw [Finset.insert_subset_iff]
    refine ⟨by simp [hS, hbit'], fun j hj => by simp [hS, hg j hj]⟩
  have hcardS : M + 1 ≤ S.card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem he, hcard] at this
    exact this
  rcases Nat.lt_or_ge (M + 1) S.card with h | h
  · have hp : 2 ^ (M + 2) ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) h
    have hp2 : 2 ^ (M + 1) < 2 ^ (M + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · have heq : S.card = M + 1 := by omega
    have := h2 (by omega)
    rw [heq] at this
    omega
-- [END_PROOF]