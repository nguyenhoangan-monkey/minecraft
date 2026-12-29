module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
open Cslib.Circuits

def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

lemma boolBin_true (x y : Bool) : boolBin true x y = (x ^^ y) := rfl
lemma boolBin_false (x y : Bool) : boolBin false x y = (x && y) := rfl

lemma boolBin_comm (isXor x y : Bool) : boolBin isXor x y = boolBin isXor y x := by
  cases isXor
  · exact Bool.and_comm x y
  · exact Bool.xor_comm x y

lemma ofNat_getLsbD_false_of_lt_two_pow {w n k e : ℕ} (hn : n < 2 ^ e) (hk : e ≤ k) :
    (BitVec.ofNat w n).getLsbD k = false := by
  rw [BitVec.getLsbD_ofNat,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two hk)),
    Bool.and_false]

lemma allOnes_xor_ofNat_getLsbD_true {w n k e : ℕ} (hk : k < w) (hn : n < 2 ^ e) (he : e ≤ k) :
    (BitVec.allOnes w ^^^ BitVec.ofNat w n).getLsbD k = true := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes,
    ofNat_getLsbD_false_of_lt_two_pow hn he, decide_eq_true hk, Bool.xor_false]

lemma getLsbD_eq_false_of_not {w : ℕ} {v : BitVec w} {i : Fin w}
    (hf : (~~~v).getLsbD i.val = true) :
    v.getLsbD i.val = false := by
  rw [BitVec.getLsbD_not, decide_eq_true i.isLt, Bool.true_and] at hf
  cases hv : v.getLsbD i.val
  · rfl
  · rw [hv] at hf
    exact Bool.noConfusion hf

lemma twoPow_getLsbD_self {w : ℕ} (k : Fin w) :
    (BitVec.twoPow w k.val).getLsbD k.val = true := by
  rw [BitVec.getLsbD_twoPow]
  simp [k.isLt]

lemma twoPow_getLsbD_ne {w : ℕ} (k m : Fin w) (h : m ≠ k) :
    (BitVec.twoPow w k.val).getLsbD m.val = false := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.val_ne_of_ne h.symm]

lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  rw [twoPow_getLsbD_self b, twoPow_getLsbD_ne b m hmb, Bool.false_and] at h'
  exact Bool.noConfusion h'

lemma highBit_ne_xor_other_bits {w : ℕ} {b m n : Fin w} (hmb : m ≠ b) (hnb : n ≠ b) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val ^^ x.getLsbD n.val) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  rw [twoPow_getLsbD_self b, twoPow_getLsbD_ne b m hmb, twoPow_getLsbD_ne b n hnb,
    Bool.xor_false] at h'
  exact Bool.noConfusion h'

def lowBits (n : ℕ) : Finset (Fin 64) := Finset.univ.filter (·.val < n)

lemma mem_lowBits {n : ℕ} {k : Fin 64} : k ∈ lowBits n ↔ k.val < n := by simp [lowBits]

lemma card_lowBits {n : ℕ} (hn : n ≤ 64) : (lowBits n).card = n :=
  Fin.card_filter_val_lt.trans (min_eq_right hn)

lemma eq_of_two_notMem_of_card_le {D : ℕ} {J : Finset (Fin D)} {α₀ α₁ : Fin D}
    (hα₀ : α₀ ∉ J) (hα₁ : α₁ ∉ J) (hD : D ≤ J.card + 1) : α₀ = α₁ := by
  by_contra hne
  have hα₀ins : α₀ ∉ insert α₁ J := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hne, hα₀⟩
  have hle : (insert α₀ (insert α₁ J)).card ≤ D := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (insert α₀ (insert α₁ J))
  rw [Finset.card_insert_of_notMem hα₀ins, Finset.card_insert_of_notMem hα₁] at hle
  omega

lemma two_pow_factor_of_mul_eq {r P M : ℕ} (h : r * P = 2 ^ M) :
    ∃ a b : ℕ, r = 2 ^ a ∧ P = 2 ^ b ∧ a + b = M := by
  obtain ⟨a, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h)
  obtain ⟨b, -, hP⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h)
  refine ⟨a, b, hr, hP, ?_⟩
  apply Nat.pow_right_injective (le_refl 2)
  simp only [pow_add, ← hr, ← hP, h]

lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M := by
  induction rs generalizing M with
  | nil =>
    have h1 : (2 : ℕ) ^ M = 1 := by simpa using h.symm
    rcases Nat.pow_eq_one.mp h1 with h2 | h2
    · omega
    · simp [digitWidth, h2]
  | cons r rs ih =>
    obtain ⟨a, b, hr, hP, hab⟩ := two_pow_factor_of_mul_eq (by simpa [List.prod_cons] using h)
    subst hr
    show Nat.clog 2 (2 ^ a) + digitWidth rs = M
    rw [Nat.clog_pow 2 a Nat.one_lt_two, ih b hP, hab]

lemma digitBits_zero (rs : List ℕ) (h : 0 < rs.prod) (j : Fin (digitWidth rs)) :
    digitBits rs ⟨0, h⟩ j = false := by
  induction rs with
  | nil => exact j.elim0
  | cons r rs ih =>
    have hrs : 0 < rs.prod := Nat.pos_of_mul_pos_left (by simpa [List.prod_cons] using h)
    refine Fin.addCases (fun i => ?_) (fun j' => ?_) j
    · rw [digitBits_cons_castAdd, Fin.val_mk, Nat.zero_div, Nat.zero_testBit]
    · refine (digitBits_cons_natAdd r rs ⟨0, h⟩ j').trans ?_
      convert ih hrs j' using 2
      exact Fin.ext (by simp [Fin.coe_modNat])

def weight {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => f i = true)).card

lemma two_pow_card_testBit_le (c d : ℕ) :
    2 ^ weight (fun i : Fin c => d.testBit i.val) ≤ d % 2 ^ c + 1 := by
  induction c with
  | zero =>
    rw [weight, Finset.card_filter, Fin.sum_univ_zero, pow_zero]
    exact Nat.le_add_left 1 _
  | succ c ih =>
    have hsplit :
        weight (fun i : Fin (c + 1) => d.testBit i.val) =
          weight (fun i : Fin c => d.testBit i.val) + (if d.testBit c = true then 1 else 0) := by
      rw [weight, weight, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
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
      omega

lemma digit_two_pow_card_testBit_bound (r d : ℕ) (hd : d < r) :
    2 ^ weight (fun i : Fin (Nat.clog 2 r) => d.testBit i.val) ≤ r ∧
      (weight (fun i : Fin (Nat.clog 2 r) => d.testBit i.val) < Nat.clog 2 r →
        2 ^ weight (fun i : Fin (Nat.clog 2 r) => d.testBit i.val) < r) := by
  refine ⟨?_, fun hk => (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hk⟩
  have h1 := two_pow_card_testBit_le (Nat.clog 2 r) d
  have h2 : d % 2 ^ (Nat.clog 2 r) ≤ d := Nat.mod_le _ _
  omega

lemma digitBits_trueBits_card_cons (r : ℕ) (rs : List ℕ) (g : Fin (r :: rs).prod) :
    weight (digitBits (r :: rs) g) =
      weight (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val) +
        weight (digitBits rs (Fin.modNat (m := r) g)) := by
  rw [weight, weight, weight, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  have := Fin.sum_univ_add (a := Nat.clog 2 r) (b := digitWidth rs)
    (fun e => if digitBits (r :: rs) g e = true then 1 else 0)
  refine this.trans ?_
  simp only [digitBits_cons_castAdd, digitBits_cons_natAdd]

lemma digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod) :
    2 ^ weight (digitBits rs g) ≤ rs.prod ∧
      (weight (digitBits rs g) < digitWidth rs → 2 ^ weight (digitBits rs g) < rs.prod) := by
  induction rs with
  | nil =>
    have h0 : weight (digitBits [] g) = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)
    rw [h0]
    exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | cons r rs ih =>
    have hg : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := by
      rcases Nat.eq_zero_or_pos rs.prod with h | h
      · rw [h] at hg; simp at hg
      · exact h
    have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
    have hsplit := digitBits_trueBits_card_cons r rs g
    obtain ⟨hh1, hh2⟩ := digit_two_pow_card_testBit_bound r (g.val / rs.prod) hd
    obtain ⟨ht1, ht2⟩ := ih (Fin.modNat (m := r) g)
    have hW : digitWidth (r :: rs) = Nat.clog 2 r + digitWidth rs := rfl
    have hprod : (r :: rs).prod = r * rs.prod := List.prod_cons
    rw [hsplit, pow_add]
    refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
    refine lt_of_lt_of_eq ?_ hprod.symm
    rcases Nat.lt_or_ge (weight (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val))
        (Nat.clog 2 r) with h | h
    · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
    · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr

lemma digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false := by
  by_cases hW : digitWidth rs ≤ M + 1
  · exact Or.inl hW
  right
  intro g hg e he
  cases hbit' : digitBits rs g e
  · rfl
  · exfalso
    obtain ⟨_, h2⟩ := digitBits_support_bound rs g
    have hsub : insert e J ⊆ Finset.univ.filter (fun x => digitBits rs g x = true) := by
      rw [Finset.insert_subset_iff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit'⟩, fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg j hj⟩⟩
    set S := weight (digitBits rs g)
    have hcardS : M + 1 ≤ S := by
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem he, hcard] at this
      exact this
    rcases Nat.lt_or_ge (M + 1) S with h | h
    · have hp : 2 ^ (M + 2) ≤ 2 ^ S := Nat.pow_le_pow_right Nat.zero_lt_two h
      have hp2 : 2 ^ (M + 1) < 2 ^ (M + 2) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      omega
    · have heq : S = M + 1 := by omega
      have := h2 (by omega)
      rw [heq] at this
      omega

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
  unfold seed64
  split_ifs with h
  · rw [ofNat_getLsbD_false_of_lt_two_pow (e := 5) (by omega) hk5,
      decide_eq_false (by omega)]
  · rw [allOnes_xor_ofNat_getLsbD_true hk (e := 5) (by omega) hk5,
      decide_eq_true (by omega)]

lemma seed64_getLsbD_four :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := by
  decide

@[ext]
structure ObsAffine where
  mask : u64
  c1 : Bool
  chi : Bool

namespace ObsAffine

def const (b : Bool) : ObsAffine := ⟨0#64, b, false⟩
def obsBit (i : Fin 64) : ObsAffine := ⟨BitVec.twoPow 64 i.val, false, false⟩

def seedBit (k : Fin 64) : ObsAffine :=
  if k.val < 4 then ⟨BitVec.twoPow 64 k.val, false, false⟩
  else if k.val = 4 then ⟨BitVec.twoPow 64 4, true, false⟩
  else ⟨0#64, false, true⟩

def xor (a b : ObsAffine) : ObsAffine :=
  ⟨a.mask ^^^ b.mask, a.c1 ^^ b.c1, a.chi ^^ b.chi⟩

instance : XorOp ObsAffine := ⟨ObsAffine.xor⟩

lemma xor_mask (a b : ObsAffine) : (a ^^^ b).mask = a.mask ^^^ b.mask := rfl
lemma xor_c1 (a b : ObsAffine) : (a ^^^ b).c1 = (a.c1 ^^ b.c1) := rfl
lemma xor_chi (a b : ObsAffine) : (a ^^^ b).chi = (a.chi ^^ b.chi) := rfl

def eval (f : ObsAffine) (obs : u64 → u64) (r : Fin 64) : Bool :=
  gf2InnerProduct f.mask (obs (seed64 r)) ^^ f.c1 ^^ (f.chi && decide (32 ≤ r.val))

def evalRow (f : ObsAffine) (row : Fin 64 → u64) (r : Fin 64) : Bool :=
  gf2InnerProduct f.mask (row r) ^^ f.c1 ^^ (f.chi && decide (32 ≤ r.val))

def maskWeight (f : ObsAffine) : ℕ :=
  weight fun i : Fin 64 => f.mask.getLsbD i.val

def totalWeight (f : ObsAffine) : ℕ := f.maskWeight + f.c1.toNat + f.chi.toNat

instance : Zero ObsAffine := ⟨⟨0#64, false, false⟩⟩

lemma eval_const (b : Bool) (obs : u64 → u64) (r : Fin 64) : (const b).eval obs r = b := by
  simp [eval, const]

lemma eval_obsBit (i : Fin 64) (obs : u64 → u64) (r : Fin 64) :
    (obsBit i).eval obs r = (obs (seed64 r)).getLsbD i.val := by
  rw [eval, obsBit, gf2Dot_unit]
  simp

lemma eval_xor (a b : ObsAffine) (obs : u64 → u64) (r : Fin 64) :
    (a ^^^ b).eval obs r = (a.eval obs r ^^ b.eval obs r) := by
  rw [eval, eval, eval, xor_mask, xor_c1, xor_chi, gf2Dot_xor]
  exact (by decide : ∀ x y ca cb xa xb h : Bool,
    (((x ^^ y) ^^ (ca ^^ cb)) ^^ ((xa ^^ xb) && h)) =
      (((x ^^ ca) ^^ (xa && h)) ^^ ((y ^^ cb) ^^ (xb && h)))) _ _ _ _ _ _ _

lemma maskWeight_const (b : Bool) : (const b).maskWeight = 0 := by
  simp [maskWeight, weight, const]

lemma maskWeight_obsBit (i : Fin 64) : (obsBit i).maskWeight ≤ 1 := by
  have hsub : Finset.univ.filter (fun t : Fin 64 =>
      (BitVec.twoPow 64 i.val).getLsbD t.val = true) ⊆ {i} := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ht ⊢
    by_contra hne
    rw [twoPow_getLsbD_ne i t hne] at ht
    exact Bool.noConfusion ht
  exact (Finset.card_le_card hsub).trans (by simp)

lemma maskWeight_seedBit (k : Fin 64) : (seedBit k).maskWeight ≤ 1 := by
  unfold seedBit
  split_ifs
  · exact maskWeight_obsBit k
  · exact maskWeight_obsBit ⟨4, by decide⟩
  · simp [maskWeight, weight]

lemma maskWeight_xor_le (a b : ObsAffine) :
    (a ^^^ b).maskWeight ≤ a.maskWeight + b.maskWeight := by
  have hsub : Finset.univ.filter (fun t : Fin 64 => (a.mask ^^^ b.mask).getLsbD t.val = true) ⊆
      Finset.univ.filter (fun t : Fin 64 => a.mask.getLsbD t.val = true) ∪
      Finset.univ.filter (fun t : Fin 64 => b.mask.getLsbD t.val = true) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      BitVec.getLsbD_xor] at ht ⊢
    cases ha : a.mask.getLsbD t.val <;> cases hb : b.mask.getLsbD t.val <;> simp_all
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end ObsAffine

structure ObsTableProps (row : Fin 64 → u64) : Prop where
  lin_indep : ∀ f : ObsAffine, f.totalWeight ≤ 6 →
    (∀ r : Fin 64, f.evalRow row r = false) → f = 0
  not_zero_B0_16 : ∀ i : Fin 64, ∃ r : Fin 64, r.val < 16 ∧ (row r).getLsbD i.val = true
  not_one_B1_16 : ∀ i : Fin 64, ∃ r : Fin 64,
    (32 ≤ r.val ∧ r.val < 48) ∧ (row r).getLsbD i.val = false
  not_one_B0_hi16 : ∀ i : Fin 64, ∃ r : Fin 64,
    (16 ≤ r.val ∧ r.val < 32) ∧ (row r).getLsbD i.val = false
  pair_not_imp_hi : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((row r).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧ (row r).getLsbD i.val = false
  pair_not_imp_w4 : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((row r).getLsbD l.val ^^ decide (16 ≤ r.val ∧ r.val < 48)) = true ∧
      (row r).getLsbD i.val = false
  pair_and_not_zero_B0 : ∀ i j : Fin 64, ∃ r : Fin 64,
    r.val < 32 ∧ (row r).getLsbD i.val = true ∧ (row r).getLsbD j.val = true

structure DecObsProps (obs : u64 → u64) : Prop
    extends ObsTableProps (fun r => obs (seed64 r)) where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  low_eq4 : ∀ (w : u64), (obs w).getLsbD 4 = !(w.getLsbD 4)

def obsTable : Vector u64 64 := #v[
  0xa2ca487ccbc22d70#64, 0x1a7acb25988f2031#64, 0xb9029ab86e03caf2#64, 0x3244ef938e0877d3#64,
  0xc5cab0f7b09e01d4#64, 0x052afa155a9af4f5#64, 0x79d66ac581442e36#64, 0xa110cf8a48606d57#64,
  0xbf748c1d9d462418#64, 0xca0a42aec704fc59#64, 0x8994ffb9af7b0eba#64, 0x00bcd488fa6b57fb#64,
  0x25fc2626027a909c#64, 0xa36390267e3beb9d#64, 0x975a92b0e69352de#64, 0x0bea66823d9c3b3f#64,
  0x96e84b78196c64c0#64, 0xb5bec11394ff9481#64, 0x289ceb2a341c32e2#64, 0xd076f252aa2f85c3#64,
  0xae2311d03951de44#64, 0x3b49a917c14c5ba5#64, 0xe90c493ea4a9fd66#64, 0x70878e87e04318e7#64,
  0x4d3fd27ec46dce28#64, 0x74b024dabf7eabc9#64, 0xb73500673334a50a#64, 0xb95b8146f0cc65ab#64,
  0x00eab765dd80382c#64, 0x301cebeedf8227ed#64, 0xf508a539c55f294e#64, 0x6ea258fc642f320f#64,
  0x86924210c0dd642f#64, 0x8c9284be7f0acd2e#64, 0x49a55a7fb6eba0cd#64, 0x2ba9aa3029145aac#64,
  0xe323dfc57a9ea0ab#64, 0x5f818c9dee3751aa#64, 0x3f713cb54cdcf6e9#64, 0xa010fd05b1a56d68#64,
  0xf38cd2dff28514a7#64, 0x6ed932c772c2fb06#64, 0xfcadfce9182ca485#64, 0xba0e2323dcc303c4#64,
  0xd72eb50f1fa38863#64, 0xff6086f6d2e905a2#64, 0x898bdf8de690c421#64, 0x305835ca6d2c28e0#64,
  0x01dbff45dcd1f9bf#64, 0x5b44a05d31e2b7de#64, 0xf5123e072805fc9d#64, 0x2c655e2e3c28349c#64,
  0xa6e1461095b0d45b#64, 0xbe4484f5c0fc6e1a#64, 0xf6b6dd4c13fd1a39#64, 0xcde1cefdae4a8578#64,
  0x1e1a8dafb8977ef7#64, 0x2eb000002d374416#64, 0x35e9d0ad6b5bdab5#64, 0x23103565f5a92714#64,
  0x42446519561e32b3#64, 0x6ca8df1657505cd2#64, 0xd13e3270def7b5f1#64, 0xff8ff0aedf20a330#64
]

def dualRows : Vector u64 64 := #v[
  0x1e660dc4a1f290b2#64, 0x8618758e9640ee6b#64, 0x0623d29f715ca1ed#64, 0x535bbfd09ca675cf#64,
  0x5a73723c9f2adf40#64, 0xad394cda9b6d6c19#64, 0xa0e0b9b700b38a22#64, 0xbeef185191f6f12b#64,
  0x3699f989d1107385#64, 0xa9b0ec107e8daf5e#64, 0xa0e9b72ddd7140d7#64, 0xd7f602356ebb641a#64,
  0x8b2432d61f80f57b#64, 0x1e42fa632118a969#64, 0xd636d872ae2fd065#64, 0x4af34d917cb77480#64,
  0x3aea72306906cb21#64, 0xa109a9e0d72007dd#64, 0x6ecdcddc8172226c#64, 0x30a6d363fafba6f0#64,
  0xbbc2aa9f2d5c8536#64, 0x678714c2d317fc5b#64, 0x30143b1b2c6fa2a7#64, 0x8e9a4f4dbd86ff53#64,
  0xdfda231b5ff440fd#64, 0x0ed99105b36ac987#64, 0xaa2b9ebec029c565#64, 0x57574b4df13dacc3#64,
  0x33d2f21fe74d2f4a#64, 0x972e8b94293648c2#64, 0xf1226f67530d49a5#64, 0x307dd03b9d20f984#64,
  0xc3730ae2176325b4#64, 0x61069052d6148d83#64, 0x90c92ae3cce72f0d#64, 0x220c7706c57df018#64,
  0x45336233846e30a8#64, 0xb232519ad1d08f06#64, 0x0bcea1b0104952d0#64, 0x3d08c1191a1c6e75#64,
  0xd783f70324c77000#64, 0x545785f93f9ef1c7#64, 0x6723834faffc93b7#64, 0x484eba83d4c557d3#64,
  0x19d9f2a0ad3c0974#64, 0x47ba381a7a9dfddd#64, 0x994810d3d274d9a1#64, 0x2c431ad10cabfb1f#64,
  0x38b51a449c94a26e#64, 0x7cd56e9fa2c560de#64, 0x37e577031a5dc9eb#64, 0xffaa163a3f262299#64,
  0x6a84cd95646f6458#64, 0x931b95ae017e66e8#64, 0xedf9dc8262781ccd#64, 0x436bc455b6fa65e1#64,
  0x1a47075733c38a35#64, 0xe9aa065258780a0e#64, 0xaa1f3e37dc45231e#64, 0xd00810c34c41eb63#64,
  0xff2168bd136fd586#64, 0x3d3ac04d67290d48#64, 0x109472011f82d6a4#64, 0x26071bdaf11f5e7a#64
]

def u62Cert : u64 := 0x213b40f2cde1868a#64

def u65Cert : u64 := 0xfdfbb20107d94f3c#64

def obsVHi : u64 := 0xffffffff00000000#64

def obsDualPiv (j : Fin 64) : u64 :=
  if j.val < 62 then BitVec.twoPow 64 j.val
  else if j.val = 62 then BitVec.twoPow 64 63 else 0#64

def obsRowCombAux (tbl : Vector u64 64) (d : u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => obsRowCombAux tbl d k ^^^
      if h : k < 64 then (if d.getLsbD k then tbl[k] else 0#64) else 0#64

def obsBatchIdx (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 :=
  ⟨base + r.val, by have := r.isLt; omega⟩

lemma obsTable_eq_00_16 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 0 (by decide) r)) =
      obsTable[obsBatchIdx 0 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_16_32 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 16 (by decide) r)) =
      obsTable[obsBatchIdx 16 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_32_48 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 32 (by decide) r)) =
      obsTable[obsBatchIdx 32 (by decide) r] := by
  decide +kernel

lemma obsTable_eq_48_64 :
    ∀ r : Fin 16, decorationObs 1 0 (seed64 (obsBatchIdx 48 (by decide) r)) =
      obsTable[obsBatchIdx 48 (by decide) r] := by
  decide +kernel

lemma obsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = obsTable[r] := by
  intro r
  by_cases h16 : r.val < 16
  · have hr : r = obsBatchIdx 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [obsBatchIdx])
    rw [hr]
    exact obsTable_eq_00_16 ⟨r.val, h16⟩
  · by_cases h32 : r.val < 32
    · have hr : r = obsBatchIdx 16 (by decide) ⟨r.val - 16, by omega⟩ :=
        Fin.ext (by simp [obsBatchIdx]; omega)
      rw [hr]
      exact obsTable_eq_16_32 ⟨r.val - 16, by omega⟩
    · by_cases h48 : r.val < 48
      · have hr : r = obsBatchIdx 32 (by decide) ⟨r.val - 32, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]
        exact obsTable_eq_32_48 ⟨r.val - 32, by omega⟩
      · have hr : r = obsBatchIdx 48 (by decide) ⟨r.val - 48, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx]; omega)
        rw [hr]
        exact obsTable_eq_48_64 ⟨r.val - 48, by omega⟩

lemma decorationObs_xor16_low5 (w : u64) (j : ℕ) (hj : j < 5) :
    ((decorationObs 1 0 w).getLsbD j ^^ (16#64 : u64).getLsbD j) = w.getLsbD j := by
  have h := decorationSeed_xor_mask_setWidth w 1 0 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hm : (16 * 1 + 16 * 0 : u64) = 16#64 := by decide
  rw [hm] at h
  have hb := congrArg (fun v => v.getLsbD j) h
  have hj5 : j < 0 + 5 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true,
    Bool.true_and] at hb
  exact hb

lemma mask16_getLsbD : ∀ j : Fin 5, (16#64 : u64).getLsbD j.val = decide (j.val = 4) := by
  decide

lemma decorationObs_low_lt4 (w : u64) (j : ℕ) (hj : j < 4) :
    (decorationObs 1 0 w).getLsbD j = w.getLsbD j := by
  have h := decorationObs_xor16_low5 w j (by omega)
  have hb := mask16_getLsbD ⟨j, by omega⟩
  simp only [show j ≠ 4 by omega, decide_false] at hb
  rw [hb, Bool.xor_false] at h
  exact h

lemma decorationObs_low_eq4 (w : u64) :
    (decorationObs 1 0 w).getLsbD 4 = !(w.getLsbD 4) := by
  have h := decorationObs_xor16_low5 w 4 (by omega)
  have hb := mask16_getLsbD ⟨4, by omega⟩
  simp only [decide_true] at hb
  rw [hb, Bool.xor_true] at h
  rw [← h, Bool.not_not]

def orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => orMaskAux tbl p f k |||
      if h : k < 64 then (if p ⟨k, h⟩ tbl[k] then f tbl[k] else 0#64) else 0#64

lemma exists_of_getLsbD_orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (i k : ℕ) (h : (orMaskAux tbl p f k).getLsbD i = true) :
    ∃ r : Fin 64, r.val < k ∧ p r tbl[r] = true ∧ (f tbl[r]).getLsbD i = true := by
  induction k with
  | zero => simp [orMaskAux] at h
  | succ k ih =>
    simp only [orMaskAux, BitVec.getLsbD_or, Bool.or_eq_true] at h
    rcases h with hprev | hcur
    · obtain ⟨r, hr, hp, hf⟩ := ih hprev
      exact ⟨r, by omega, hp, hf⟩
    · split_ifs at hcur with hk hp
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp, hcur⟩
      · simp at hcur
      · simp at hcur

lemma exists_of_orMask_eq_allOnes (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (h : orMaskAux tbl p f 64 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := by
  have hi : (orMaskAux tbl p f 64).getLsbD i.val = true := by
    rw [h, BitVec.getLsbD_allOnes]
    simp [i.isLt]
  obtain ⟨r, -, hp, hf⟩ := exists_of_getLsbD_orMaskAux tbl p f i.val 64 hi
  exact ⟨r, hp, hf⟩

def obsCovers (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : Bool :=
  orMaskAux tbl p f 64 == BitVec.allOnes 64

def obsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r.val < 16)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val ∧ r.val < 48)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (16 ≤ r.val ∧ r.val < 32)) (fun x => ~~~x) &&
  (List.finRange 64).all (fun l =>
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r.val)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (16 ≤ r.val ∧ r.val < 48)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val) (fun x => x))

lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := by
  decide +kernel

lemma obs_gf2Dot_ite_right (m a : u64) (b : Bool) :
    gf2InnerProduct m (if b then a else 0#64) = (b && gf2InnerProduct m a) := by
  cases b
  · simp [gf2Dot_zero_right]
  · simp

lemma obsLin_swap_step (A B C D E c1 chi h : Bool)
    (ih : (A ^^ (c1 && B) ^^ (chi && C)) = false)
    (hrow : (E ^^ c1 ^^ (chi && h)) = false) :
    ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
  revert A B C D E c1 chi h
  decide

lemma obsLin_swap (tbl : Vector u64 64) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (d : u64) :
    (gf2InnerProduct f.mask (obsRowCombAux tbl d 64) ^^
      (f.c1 && gf2DotAux 64 d (BitVec.allOnes 64)) ^^
      (f.chi && gf2DotAux 64 d obsVHi)) = false := by
  suffices h : ∀ k ≤ 64, (gf2InnerProduct f.mask (obsRowCombAux tbl d k) ^^
      (f.c1 && gf2DotAux k d (BitVec.allOnes 64)) ^^
      (f.chi && gf2DotAux k d obsVHi)) = false from h 64 le_rfl
  intro k hk
  induction k with
  | zero => simp only [obsRowCombAux, gf2DotAux, gf2Dot_zero_right, Bool.and_false, Bool.xor_false]
  | succ k ih =>
    have hk' : k < 64 := by omega
    simp only [obsRowCombAux, hk', ↓reduceDIte]
    rw [gf2DotAux, gf2DotAux, BitVec.getLsbD_allOnes,
      decide_eq_true hk', obsVHi_getLsbD ⟨k, hk'⟩, gf2Dot_xor_right, obs_gf2Dot_ite_right]
    exact obsLin_swap_step _ _ _ _ _ _ _ _ (ih (by omega)) (hrow ⟨k, hk'⟩)

structure DualCert (tbl rows : Vector u64 64) (u62 u65 : u64) : Prop where
  rowComb : ∀ j : Fin 64, obsRowCombAux tbl rows[j] 64 =
    obsDualPiv j ^^^ (if u62.getLsbD j.val then BitVec.twoPow 64 62 else 0#64)
  dot_allOnes : ∀ j : Fin 64, gf2InnerProduct rows[j] (BitVec.allOnes 64) = decide (j.val = 63)
  dot_vHi : ∀ j : Fin 64, gf2InnerProduct rows[j] obsVHi = u65.getLsbD j.val
  weight_u62 : 7 ≤ weight (fun t : Fin 64 => t.val < 62 && u62.getLsbD t.val)
  weight_u65 : 7 ≤ weight (fun t : Fin 64 => t.val < 62 && u65.getLsbD t.val)
  weight_xor : 7 ≤ weight (fun t : Fin 64 => t.val < 62 && (u62 ^^^ u65).getLsbD t.val)

def checkDualCert (tbl rows : Vector u64 64) (u62 u65 : u64) : Bool :=
  (List.finRange 64).all (fun j =>
    obsRowCombAux tbl rows[j] 64 ==
        obsDualPiv j ^^^ (if u62.getLsbD j.val then BitVec.twoPow 64 62 else 0#64) &&
      gf2InnerProduct rows[j] (BitVec.allOnes 64) == decide (j.val = 63) &&
      gf2InnerProduct rows[j] obsVHi == u65.getLsbD j.val) &&
  decide (7 ≤ weight (fun t : Fin 64 => t.val < 62 && u62.getLsbD t.val)) &&
  decide (7 ≤ weight (fun t : Fin 64 => t.val < 62 && u65.getLsbD t.val)) &&
  decide (7 ≤ weight (fun t : Fin 64 => t.val < 62 && (u62 ^^^ u65).getLsbD t.val))

lemma checkDualCert_sound {tbl rows : Vector u64 64} {u62 u65 : u64}
    (h : checkDualCert tbl rows u62 u65 = true) : DualCert tbl rows u62 u65 := by
  simp only [checkDualCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hj, h62⟩, h65⟩, hx⟩ := h
  exact ⟨fun j => (hj j).1.1, fun j => (hj j).1.2, fun j => (hj j).2, h62, h65, hx⟩

namespace DualCert

variable {tbl rows : Vector u64 64} {u62 u65 : u64}

lemma obsLin_key (hc : DualCert tbl rows u62 u65) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (j : Fin 64) :
    ((gf2InnerProduct f.mask (obsDualPiv j) ^^ (u62.getLsbD j.val && f.mask.getLsbD 62)) ^^
      (f.c1 && decide (j.val = 63)) ^^ (f.chi && u65.getLsbD j.val)) = false := by
  have hs := obsLin_swap tbl f hrow rows[j]
  have hC2 : gf2DotAux 64 rows[j] (BitVec.allOnes 64) = decide (j.val = 63) :=
    hc.dot_allOnes j
  have hC3 : gf2DotAux 64 rows[j] obsVHi = u65.getLsbD j.val := hc.dot_vHi j
  rw [hc.rowComb j, hC2, hC3, gf2Dot_xor_right, obs_gf2Dot_ite_right,
    gf2Dot_unit_right f.mask ⟨62, by omega⟩] at hs
  simpa using hs

lemma obsLin_mask_lo (hc : DualCert tbl rows u62 u65) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (t : Fin 64) (ht : t.val < 62) :
    f.mask.getLsbD t.val =
      ((u62.getLsbD t.val && f.mask.getLsbD 62) ^^ (f.chi && u65.getLsbD t.val)) := by
  have hk := hc.obsLin_key f hrow t
  simp only [obsDualPiv, ht, ↓reduceIte, gf2Dot_unit_right f.mask t,
    decide_eq_false (by omega : t.val ≠ 63), Bool.and_false, Bool.xor_false] at hk
  simpa [Bool.xor_assoc] using hk

lemma obsLin_mask_63 (hc : DualCert tbl rows u62 u65) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) :
    f.mask.getLsbD 63 =
      ((u62.getLsbD 62 && f.mask.getLsbD 62) ^^ (f.chi && u65.getLsbD 62)) := by
  have hk := hc.obsLin_key f hrow 62
  rw [show obsDualPiv 62 = BitVec.twoPow 64 63 from rfl,
      gf2Dot_unit_right f.mask ⟨63, by decide⟩,
      (by decide : decide ((62 : Fin 64).val = 63) = false),
      Bool.and_false, Bool.xor_false] at hk
  simpa [Bool.xor_assoc] using hk

lemma obsLin_c1 (hc : DualCert tbl rows u62 u65) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) :
    f.c1 = ((u62.getLsbD 63 && f.mask.getLsbD 62) ^^ (f.chi && u65.getLsbD 63)) := by
  have hk := hc.obsLin_key f hrow 63
  rw [show obsDualPiv 63 = 0#64 from rfl, gf2Dot_zero_right, Bool.false_xor,
      (by decide : decide ((63 : Fin 64).val = 63) = true),
      Bool.and_true, Bool.xor_comm _ f.c1] at hk
  simpa [Bool.xor_assoc] using hk

end DualCert

lemma obsLin_weight_of_lo62 (mask V : u64)
    (hV : 7 ≤ weight (fun t : Fin 64 => t.val < 62 && V.getLsbD t.val))
    (hm : ∀ t : Fin 64, t.val < 62 → mask.getLsbD t.val = V.getLsbD t.val) :
    7 ≤ weight (fun i : Fin 64 => mask.getLsbD i.val) := by
  refine le_trans hV (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    decide_eq_true_eq] at ht ⊢
  rw [hm t ht.1]
  exact ht.2

lemma DualCert.lin_indep {tbl rows : Vector u64 64} {u62 u65 : u64}
    (hc : DualCert tbl rows u62 u65) (f : ObsAffine) (hcard : f.totalWeight ≤ 6)
    (h : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) : f = 0 := by
  have hlow := hc.obsLin_mask_lo f h
  have h63 := hc.obsLin_mask_63 f h
  have hc1 := hc.obsLin_c1 f h
  obtain ⟨mask, c1, chi⟩ := f
  dsimp only at hlow h63 hc1
  simp only [ObsAffine.totalWeight, ObsAffine.maskWeight] at hcard
  cases h62 : mask.getLsbD 62 <;> cases chi
  · have hmask : mask = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_zero]
      by_cases hi62 : i < 62
      · rw [hlow ⟨i, hi⟩ hi62, h62, Bool.and_false, Bool.false_and, Bool.xor_false]
      · rcases (show i = 62 ∨ i = 63 by omega) with rfl | rfl
        · exact h62
        · rw [h63, h62, Bool.and_false, Bool.false_and, Bool.xor_false]
    have hc : c1 = false := by rw [hc1, h62, Bool.and_false, Bool.false_and, Bool.xor_false]
    subst hmask hc
    rfl
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask u65 hc.weight_u65 (fun t ht => by
      rw [hlow t ht, h62, Bool.and_false, Bool.true_and, Bool.false_xor])
    simp only [Bool.toNat_true] at hcard
    omega
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask u62 hc.weight_u62 (fun t ht => by
      rw [hlow t ht, h62, Bool.and_true, Bool.false_and, Bool.xor_false])
    simp only [Bool.toNat_false] at hcard
    omega
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask (u62 ^^^ u65) hc.weight_xor
      (fun t ht => by
        rw [hlow t ht, h62, BitVec.getLsbD_xor, Bool.and_true, Bool.true_and])
    simp only [Bool.toNat_true] at hcard
    omega

lemma obsTableCheck_sound {tbl rows : Vector u64 64} {u62 u65 : u64}
    (hcov : obsTableCheck tbl = true) (hdual : DualCert tbl rows u62 u65) :
    ObsTableProps (fun r => tbl[r]) := by
  simp only [obsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hcov
  obtain ⟨⟨⟨hB0, hB1⟩, hB0hi⟩, hpair⟩ := hcov
  refine ⟨hdual.lin_indep, fun i => ?_, fun i => ?_, fun i => ?_, fun l i => ?_,
    fun l i => ?_, fun i j => ?_⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0 i
    exact ⟨r, of_decide_eq_true hp, hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB1 i
    exact ⟨r, of_decide_eq_true hp, getLsbD_eq_false_of_not hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0hi i
    exact ⟨r, of_decide_eq_true hp, getLsbD_eq_false_of_not hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1 i
    exact ⟨r, hp, getLsbD_eq_false_of_not hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.2 i
    exact ⟨r, hp, getLsbD_eq_false_of_not hb⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair i).2 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨r, hp.1, hp.2, hb⟩

lemma obsTableCheck_valid : ObsTableProps (fun r => obsTable[r]) :=
  obsTableCheck_sound (show obsTableCheck obsTable = true by decide +kernel)
    (checkDualCert_sound (show checkDualCert obsTable dualRows u62Cert u65Cert = true by
      decide +kernel))

lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) where
  toObsTableProps := by
    have h : (fun r => decorationObs 1 0 (seed64 r)) = (fun r => obsTable[r]) :=
      funext obsTable_eq
    rw [h]
    exact obsTableCheck_valid
  low_lt4 := decorationObs_low_lt4
  low_eq4 := decorationObs_low_eq4

namespace ObsAffine

lemma eval_seedBit {obs : u64 → u64} (hobs : DecObsProps obs) (k r : Fin 64) :
    (seedBit k).eval obs r = (seed64 r).getLsbD k.val := by
  unfold seedBit eval
  split_ifs with h4 heq
  · rw [gf2Dot_unit, hobs.low_lt4 _ _ h4]; simp
  · rw [gf2Dot_unit _ ⟨4, by decide⟩, hobs.low_eq4, heq]; simp
  · rw [gf2Dot_zero, seed64_getLsbD_hi r k.val (by omega) k.isLt]; simp

lemma eq_of_eval_eq {obs : u64 → u64} (hobs : DecObsProps obs)
    {f g : ObsAffine} (hw : f.maskWeight + g.maskWeight ≤ 4)
    (h : ∀ r : Fin 64, f.eval obs r = g.eval obs r) : f = g := by
  have hfg := maskWeight_xor_le f g
  have hc1 : (f.c1 ^^ g.c1).toNat ≤ 1 := by cases f.c1 <;> cases g.c1 <;> decide
  have hchi : (f.chi ^^ g.chi).toNat ≤ 1 := by cases f.chi <;> cases g.chi <;> decide
  have h0 := hobs.lin_indep (f ^^^ g)
    (by rw [totalWeight, xor_c1, xor_chi]; omega)
    (fun r => by
      have hr := congrArg (· ^^ g.eval obs r) (h r)
      rw [Bool.xor_self, ← eval_xor] at hr
      exact hr)
  have hmask : f.mask ^^^ g.mask = 0 := congrArg ObsAffine.mask h0
  have hc : (f.c1 ^^ g.c1) = false := congrArg ObsAffine.c1 h0
  have hx : (f.chi ^^ g.chi) = false := congrArg ObsAffine.chi h0
  apply ObsAffine.ext
  · have := congrArg (· ^^^ g.mask) hmask
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      show (0 : u64) = 0#64 from rfl, BitVec.zero_xor] at this
    exact this
  · cases hfc : f.c1 <;> cases hgc : g.c1 <;> simp_all
  · cases hfx : f.chi <;> cases hgx : g.chi <;> simp_all

lemma eval_obsBit_ne_seedBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i k : Fin 64) (hk : 4 ≤ k.val)
    (h : ∀ r : Fin 64, (obs (seed64 r)).getLsbD i.val = (seed64 r).getLsbD k.val) : False := by
  have heq : obsBit i = seedBit k :=
    eq_of_eval_eq hobs
      (by have := maskWeight_obsBit i; have := maskWeight_seedBit k; omega)
      (fun r => by rw [eval_obsBit, eval_seedBit hobs]; exact h r)
  unfold seedBit at heq
  split_ifs at heq with h4 heq4
  · omega
  · have := congrArg ObsAffine.c1 heq; simp [obsBit] at this
  · have := congrArg ObsAffine.chi heq; simp [obsBit] at this

lemma eval_obsBit_ne_xor_seedBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val)
    (h : ∀ r : Fin 64, (obs (seed64 r)).getLsbD i.val =
      ((seed64 r).getLsbD a.val ^^ (seed64 r).getLsbD m.val)) : False := by
  have heq : obsBit i = seedBit a ^^^ seedBit m :=
    eq_of_eval_eq hobs
      (by have := maskWeight_obsBit i
          have := maskWeight_xor_le (seedBit a) (seedBit m)
          have := maskWeight_seedBit a; have := maskWeight_seedBit m; omega)
      (fun r => by rw [eval_obsBit, eval_xor, eval_seedBit hobs, eval_seedBit hobs]; exact h r)
  have hm := congrArg ObsAffine.mask heq
  have hc := congrArg ObsAffine.c1 heq
  have hχ := congrArg ObsAffine.chi heq
  simp only [obsBit, seedBit, xor_mask, xor_c1, xor_chi] at hm hc hχ
  split_ifs at hm hc hχ
  all_goals
    dsimp only at hm hc hχ
    first
    | omega
    | (simp at hc; done)
    | (simp at hχ; done)
    | (rw [BitVec.xor_self] at hm
       have hb := congrArg (fun v : u64 => v.getLsbD i.val) hm
       rw [twoPow_getLsbD_self i, BitVec.getLsbD_zero] at hb
       exact Bool.noConfusion hb)

lemma eval_ne_xor_highSeedBits {obs : u64 → u64} (hobs : DecObsProps obs)
    {f : ObsAffine} (hw : f.maskWeight ≤ 2) (hchi : f.chi = false) (hmask : f.mask ≠ 0#64)
    {a b : Fin 64} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (h : ∀ r : Fin 64, f.eval obs r = ((seed64 r).getLsbD a.val ^^ (seed64 r).getLsbD b.val)) :
    False := by
  have heq : f = seedBit a ^^^ seedBit b :=
    eq_of_eval_eq hobs
      (by have := maskWeight_xor_le (seedBit a) (seedBit b)
          have := maskWeight_seedBit a; have := maskWeight_seedBit b; omega)
      (fun r => by rw [eval_xor, eval_seedBit hobs, eval_seedBit hobs]; exact h r)
  have hm := congrArg ObsAffine.mask heq
  have hχ := congrArg ObsAffine.chi heq
  simp only [seedBit, xor_mask, xor_chi, hchi, show ¬ a.val < 4 by omega,
    show ¬ b.val < 4 by omega, ↓reduceIte] at hm hχ
  split_ifs at hm hχ with hae hbe hbe
  · exact hab (Fin.ext (by omega))
  · simp at hχ
  · simp at hχ
  · rw [BitVec.xor_self] at hm
    exact hmask hm

lemma eval_xor_obsBits_ne_xor_highSeedBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i₀ i₁ a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (h : ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val)) : False := by
  by_cases hi : i₀ = i₁
  · subst hi
    have htp := h (BitVec.twoPow 64 a.val)
    rw [Bool.xor_self, twoPow_getLsbD_self a, twoPow_getLsbD_ne a b (Ne.symm hab),
      Bool.xor_false] at htp
    exact Bool.noConfusion htp
  · refine eval_ne_xor_highSeedBits hobs (f := obsBit i₀ ^^^ obsBit i₁)
      (by have := maskWeight_xor_le (obsBit i₀) (obsBit i₁)
          have := maskWeight_obsBit i₀; have := maskWeight_obsBit i₁; omega)
      rfl ?_ ha hb hab (fun r => by rw [eval_xor, eval_obsBit, eval_obsBit]; exact h (seed64 r))
    intro hm
    have hb' := congrArg (fun v : u64 => v.getLsbD i₀.val) hm
    simp only [xor_mask, obsBit, BitVec.getLsbD_xor, twoPow_getLsbD_self i₀,
      twoPow_getLsbD_ne i₁ i₀ hi, BitVec.getLsbD_zero, Bool.xor_false] at hb'
    exact Bool.noConfusion hb'

end ObsAffine

lemma obs_exists_highZeros_set {obs : u64 → u64} (hobs : DecObsProps obs) (i : Fin 64) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
      (obs w).getLsbD i.val = true := by
  obtain ⟨r, hr, hb⟩ := hobs.not_zero_B0_16 i
  refine ⟨seed64 r, fun p hp => ?_, hb⟩
  rcases (show p.val = 4 ∨ 5 ≤ p.val by omega) with h4 | h5
  · rw [h4, seed64_getLsbD_four, decide_eq_false (show ¬ (16 ≤ r.val ∧ r.val < 48) by omega)]
  · rw [seed64_getLsbD_hi r p.val h5 p.isLt, decide_eq_false (show ¬ 32 ≤ r.val by omega)]

lemma obs_exists_highOnes_clear {obs : u64 → u64} (hobs : DecObsProps obs) (i : Fin 64) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = true) ∧
      (obs w).getLsbD i.val = false := by
  obtain ⟨r, hr, hb⟩ := hobs.not_one_B1_16 i
  refine ⟨seed64 r, fun p hp => ?_, hb⟩
  rcases (show p.val = 4 ∨ 5 ≤ p.val by omega) with h4 | h5
  · rw [h4, seed64_getLsbD_four, decide_eq_true (show 16 ≤ r.val ∧ r.val < 48 by omega)]
  · rw [seed64_getLsbD_hi r p.val h5 p.isLt, decide_eq_true (show 32 ≤ r.val by omega)]

lemma obs_and_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := obs_exists_highOnes_clear hobs i
  have hspec := h w
  rw [hi, hhigh x hx, Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  have h4hi : ∀ (h : Fin 64), 5 ≤ h.val →
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
        (w.getLsbD 4 ^^ w.getLsbD h.val) := by
    intro h hh H
    obtain ⟨r, hr, hb⟩ := hobs.not_one_B0_hi16 i
    have hbit := H (seed64 r)
    rw [hb, seed64_getLsbD_four, decide_eq_true (show 16 ≤ r.val ∧ r.val < 48 by omega),
      seed64_getLsbD_hi r h.val hh h.isLt, decide_eq_false (show ¬ 32 ≤ r.val by omega)] at hbit
    exact Bool.noConfusion hbit
  intro H
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨r, hr, hr1, hr2⟩ := hobs.pair_and_not_zero_B0 i j
      have hbit := H (seed64 r)
      rw [hr1, hr2, seed64_getLsbD_hi r a.val ha5 a.isLt, seed64_getLsbD_hi r m.val hm5 m.isLt,
        decide_eq_false (show ¬ 32 ≤ r.val by omega)] at hbit
      exact Bool.noConfusion hbit
    · exact h4hi a ha5 (fun w => by rw [H w, Bool.xor_comm, show m.val = 4 by omega])
  · have hm5 : 5 ≤ m.val := by
      have : a.val ≠ m.val := fun h => ham (Fin.ext h)
      omega
    exact h4hi m hm5 (fun w => by rw [H w, show a.val = 4 by omega])

lemma obs_and_xor_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i j l k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val) =
      w.getLsbD k.val := by
  intro H
  by_cases h5 : 5 ≤ k.val
  · obtain ⟨s, hs1, hs2⟩ := hobs.pair_not_imp_hi l i
    have hw := H (seed64 s)
    rw [hs2, seed64_getLsbD_hi s k.val h5 k.isLt, Bool.false_and, Bool.false_xor] at hw
    rw [hw] at hs1
    simp at hs1
  · have hk4 : k.val = 4 := by omega
    obtain ⟨s, hs1, hs2⟩ := hobs.pair_not_imp_w4 l i
    have hw := H (seed64 s)
    rw [hs2, hk4, seed64_getLsbD_four, Bool.false_and, Bool.false_xor] at hw
    rw [hw] at hs1
    simp at hs1

def ObsSimple (obs : u64 → u64) (hasConst : Prop) (F : u64 → Bool) : Prop :=
  (∃ f : ObsAffine, f.maskWeight ≤ 3 ∧ f.chi = false ∧
      (f.c1 = true → hasConst) ∧
      ∀ t : Fin 64, F (seed64 t) = f.eval obs t) ∨
  (∃ (i : Fin 64) (Y : u64 → Bool), ∀ w : u64, F w = ((obs w).getLsbD i.val && Y w)) ∨
  (∃ i j l : Fin 64, ∀ w : u64,
      F w = (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val))

lemma ObsSimple.output_eq_four {obs : u64 → u64} {hasConst : Prop} (hobs : DecObsProps obs)
    {k : Fin 64} (hk : 4 ≤ k.val)
    (h : ObsSimple obs hasConst (fun w => w.getLsbD k.val)) :
    k.val = 4 ∧ hasConst := by
  rcases h with ⟨f, hw, hchi, hc1, heval⟩ | ⟨i, Y, hand⟩ | ⟨i, j, l, hax⟩
  · have hfeq : f = ObsAffine.seedBit k :=
      ObsAffine.eq_of_eval_eq hobs
        (by have := ObsAffine.maskWeight_seedBit k; omega)
        (fun t => (heval t).symm.trans (ObsAffine.eval_seedBit hobs k t).symm)
    have hk4 : k.val = 4 := by
      have hchi' : (ObsAffine.seedBit k).chi = false := hfeq ▸ hchi
      unfold ObsAffine.seedBit at hchi'
      split_ifs at hchi'
      · omega
      · assumption
    have hfc1 : f.c1 = true := by
      rw [hfeq]; simp [ObsAffine.seedBit, hk4]
    exact ⟨hk4, hc1 hfc1⟩
  · exact (obs_and_ne_highBit hobs i k hk Y (fun w => (hand w).symm)).elim
  · exact (obs_and_xor_ne_highBit hobs i j l k hk (fun w => (hax w).symm)).elim

lemma obs_bin_zeroOnLow_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (S : Finset (Fin 64)) {a i : Fin 64} (ha : 4 ≤ a.val)
    (hS : ∀ k ∈ S, 4 ≤ k.val ∧ k ≠ a) (isXor : Bool) (Y : u64 → Bool)
    (hY : ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := by
  cases isXor
  · have h := hval (BitVec.twoPow 64 a.val)
    rw [hY _ (fun k hk => twoPow_getLsbD_ne a k (hS k hk).2), boolBin_false,
      Bool.and_false, twoPow_getLsbD_self a] at h
    exact Bool.noConfusion h
  · obtain ⟨w, hlow, hi⟩ := obs_exists_highZeros_set hobs i
    have h := hval w
    rw [hY w (fun k hk => hlow k (hS k hk).1), hlow a ha, hi, boolBin_true, Bool.xor_false] at h
    exact Bool.noConfusion h

lemma obs_bin_seedBit_impossible {obs : u64 → u64} (hobs : DecObsProps obs)
    {a m i : Fin 64} (ham : a ≠ m) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False := by
  cases isXor
  · exact highBit_ne_bit_and ham.symm (fun w => (obs w).getLsbD i.val) (fun w => by
      simpa [boolBin_false, Bool.and_comm] using hval w)
  · exact ObsAffine.eval_obsBit_ne_xor_seedBits hobs i a m hpos fun r => by
      rw [hval (seed64 r), boolBin_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma gate0_extra_wire {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {J : Finset (Fin D)} {U : u64 → Fin D → Bool} {a : Fin 64} (ha : 4 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (i : Fin 64) (j : Fin D)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (U w j)) :
    j ∉ J ∧ ∀ w : u64, U w j = (w.getLsbD a.val ^^ (obs w).getLsbD i.val) := by
  cases isXor
  · exact (obs_and_ne_highBit hobs i a ha (fun w => U w j) (fun w => (hval w).symm)).elim
  · refine ⟨fun hjJ => ?_, fun w => by
        rw [hval w, boolBin_true]; cases (obs w).getLsbD i.val <;> cases U w j <;> rfl⟩
    obtain ⟨m, hma, hmw⟩ := hJ j hjJ
    exact obs_bin_seedBit_impossible hobs hma.symm (Or.inl ha) true
      (fun w => by simpa [hmw w] using hval w)

lemma obs_extra_wire_pair_impossible {obs : u64 → u64} (hobs : DecObsProps obs)
    {i₀ a b : Fin 64} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    {U : u64 → Bool}
    (h0 : ∀ w : u64, U w = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))
    (h1 : (∃ i₁ : Fin 64, ∀ w : u64, U w = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
          (∀ w : u64, U w = (w.getLsbD b.val ^^ w.getLsbD a.val))) : False := by
  rcases h1 with ⟨i₁, h1'⟩ | h1'
  · exact ObsAffine.eval_xor_obsBits_ne_xor_highSeedBits hobs i₀ i₁ a b ha hb hab fun w => by
      have hw := (h0 w).symm.trans (h1' w)
      revert hw
      cases (obs w).getLsbD i₀.val <;> cases (obs w).getLsbD i₁.val <;>
        cases w.getLsbD a.val <;> cases w.getLsbD b.val <;> decide
  · exact ObsAffine.eval_obsBit_ne_seedBit hobs i₀ b hb fun r => by
      have hw := (h0 (seed64 r)).symm.trans (h1' (seed64 r))
      revert hw
      cases (obs (seed64 r)).getLsbD i₀.val <;> cases (seed64 r).getLsbD a.val <;>
        cases (seed64 r).getLsbD b.val <;> decide

inductive WireClass where
  | const | obs | guess | mix
  deriving DecidableEq

namespace WireClass

def join : WireClass → WireClass → WireClass
  | .const, y | y, .const => y
  | .obs, .obs => .obs
  | .guess, .guess => .guess
  | _, _ => .mix

def hasObs : WireClass → Bool
  | .obs | .mix => true
  | _ => false

def hasGuess : WireClass → Bool
  | .guess | .mix => true
  | _ => false

lemma hasObs_join (a b : WireClass) : (a.join b).hasObs = (a.hasObs || b.hasObs) := by
  cases a <;> cases b <;> rfl

lemma hasGuess_join (a b : WireClass) : (a.join b).hasGuess = (a.hasGuess || b.hasGuess) := by
  cases a <;> cases b <;> rfl

lemma join_comm (a b : WireClass) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

lemma ext {a b : WireClass} (ho : a.hasObs = b.hasObs) (hg : a.hasGuess = b.hasGuess) :
    a = b := by
  cases a <;> cases b <;> simp_all [hasObs, hasGuess]

def ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) : WireClass :=
  match decide (∃ i ∈ s, i.val < 64), decide (∃ i ∈ s, 64 ≤ i.val) with
  | false, false => .const
  | true, false => .obs
  | false, true => .guess
  | true, true => .mix

lemma hasObs_ofSupport_eq {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = decide (∃ i ∈ s, i.val < 64) := by
  unfold ofSupport
  cases decide (∃ i ∈ s, i.val < 64) <;> cases decide (∃ i ∈ s, 64 ≤ i.val) <;> rfl

lemma hasGuess_ofSupport_eq {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = decide (∃ i ∈ s, 64 ≤ i.val) := by
  unfold ofSupport
  cases decide (∃ i ∈ s, i.val < 64) <;> cases decide (∃ i ∈ s, 64 ≤ i.val) <;> rfl

lemma hasObs_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = true ↔ ∃ i ∈ s, i.val < 64 := by
  rw [hasObs_ofSupport_eq, decide_eq_true_eq]

lemma hasGuess_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = true ↔ ∃ i ∈ s, 64 ≤ i.val := by
  rw [hasGuess_ofSupport_eq, decide_eq_true_eq]

lemma ofSupport_empty {D : ℕ} : ofSupport (∅ : Finset (Fin (64 + D))) = .const := by
  simp [ofSupport]

lemma ofSupport_union {D : ℕ} (s t : Finset (Fin (64 + D))) :
    ofSupport (s ∪ t) = (ofSupport s).join (ofSupport t) := by
  apply ext
  · rw [hasObs_join, hasObs_ofSupport_eq, hasObs_ofSupport_eq, hasObs_ofSupport_eq]
    by_cases hs : ∃ i ∈ s, i.val < 64 <;> by_cases ht : ∃ i ∈ t, i.val < 64 <;>
      simp [hs, ht, Finset.mem_union, or_and_right, exists_or]
  · rw [hasGuess_join, hasGuess_ofSupport_eq, hasGuess_ofSupport_eq, hasGuess_ofSupport_eq]
    by_cases hs : ∃ i ∈ s, 64 ≤ i.val <;> by_cases ht : ∃ i ∈ t, 64 ≤ i.val <;>
      simp [hs, ht, Finset.mem_union, or_and_right, exists_or]

lemma ofSupport_eq_const_iff {D : ℕ} (s : Finset (Fin (64 + D))) :
    ofSupport s = .const ↔ s = ∅ := by
  constructor
  · intro h
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    by_cases hlt : i.val < 64
    · have ho := (hasObs_ofSupport s).mpr ⟨i, hi, hlt⟩
      rw [h] at ho; exact Bool.noConfusion ho
    · have hg := (hasGuess_ofSupport s).mpr ⟨i, hi, by omega⟩
      rw [h] at hg; exact Bool.noConfusion hg
  · rintro rfl
    exact ofSupport_empty

end WireClass

lemma finset_biUnion_fin2 {α : Type*} [DecidableEq α] (f : Fin 2 → Finset α) :
    Finset.univ.biUnion f = f 0 ∪ f 1 := by
  rw [Finset.univ_fin2]
  simp

def classInterp : Interpretation gf2Sig WireClass
  | .const _, _ => .const
  | .xor, x => (x 0).join (x 1)
  | .and, x => (x 0).join (x 1)

def inputClass {D : ℕ} (i : Fin (64 + D)) : WireClass :=
  if i.val < 64 then .obs else .guess

lemma WireClass.ofSupport_singleton {D : ℕ} (i : Fin (64 + D)) :
    WireClass.ofSupport ({i} : Finset (Fin (64 + D))) = inputClass i := by
  unfold inputClass
  split_ifs with h
  · apply WireClass.ext
    · rw [WireClass.hasObs_ofSupport_eq]; simp [WireClass.hasObs, h]
    · rw [WireClass.hasGuess_ofSupport_eq]; simp [WireClass.hasGuess, show ¬ 64 ≤ i.val by omega]
  · apply WireClass.ext
    · rw [WireClass.hasObs_ofSupport_eq]; simp [WireClass.hasObs, h]
    · rw [WireClass.hasGuess_ofSupport_eq]; simp [WireClass.hasGuess, show 64 ≤ i.val by omega]

def wireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) : WireClass :=
  c.program.trace classInterp inputClass v

def ofSupportHom (D : ℕ) : Homomorphism (supportInterpretation gf2Sig (64 + D)) classInterp where
  map := WireClass.ofSupport
  homomorphic op input := by
    cases op with
    | const _ =>
      have hemp : Finset.univ.biUnion input = ∅ := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨a, _⟩; exact Fin.elim0 a
      exact (congrArg WireClass.ofSupport hemp).trans WireClass.ofSupport_empty
    | xor | and =>
      change WireClass.ofSupport (Finset.univ.biUnion input) =
        (WireClass.ofSupport (input 0)).join (WireClass.ofSupport (input 1))
      rw [finset_biUnion_fin2, WireClass.ofSupport_union]

lemma wireClass_eq_ofSupport {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) :
    wireClass c v = WireClass.ofSupport (c.program.wireSupport v) := by
  have hmap := congrFun (c.program.map_trace (ofSupportHom D) (fun i => {i})) v
  have hcomp : (ofSupportHom D).map ∘ (fun i : Fin (64 + D) => ({i} : Finset (Fin (64 + D)))) =
      inputClass :=
    funext WireClass.ofSupport_singleton
  rw [hcomp] at hmap
  exact hmap.symm

lemma wireClass_eq_const_iff {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) :
    wireClass c v = .const ↔ c.program.wireSupport v = ∅ := by
  rw [wireClass_eq_ofSupport, WireClass.ofSupport_eq_const_iff]

lemma wireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireClass c (.input (Fin.castAdd D i)) = .obs := by
  simp [wireClass, inputClass, i.isLt]

lemma wireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireClass c (.input (Fin.natAdd 64 j)) = .guess := by
  simp [wireClass, inputClass]

abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

lemma wireUsesObs_iff {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) :
    wireUsesObs c v ↔ (wireClass c v).hasObs = true := by
  rw [wireClass_eq_ofSupport, WireClass.hasObs_ofSupport]

lemma wireUsesGuess_iff {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) :
    wireUsesGuess c v ↔ (wireClass c v).hasGuess = true := by
  rw [wireClass_eq_ofSupport, WireClass.hasGuess_ofSupport]

def gatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r => wireClass c (.gate r) = k)

def outputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin 64) :=
  Finset.univ.filter (fun i => wireClass c (c.outputs i) = k)

@[simp] lemma mem_gatesOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {r : Fin c.size} :
    r ∈ gatesOf c k ↔ wireClass c (.gate r) = k := by
  simp [gatesOf]

@[simp] lemma mem_outputsOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {i : Fin 64} :
    i ∈ outputsOf c k ↔ wireClass c (c.outputs i) = k := by
  simp [outputsOf]

def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k : Fin 64, c.outputs k = Wire.input (Fin.natAdd 64 j))

def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop :=
  ∀ w : u64, ∃ g : Fin rs.prod,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w

structure InvWitness (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) where
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

noncomputable def CircuitInverts.witness {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    InvWitness obs rs c :=
  ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩

abbrev InvWitness.env {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (w : u64) :
    Fin (64 + digitWidth rs) → Bool :=
  inputWires rs (obs w) (W.guess w)

abbrev InvWitness.tr {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (v : Wire (64 + digitWidth rs) c.size) : Bool :=
  c.program.trace gf2Interp (W.env w) v

abbrev InvWitness.digit {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (j : Fin (digitWidth rs)) : Bool :=
  digitBits rs (W.guess w) j

lemma InvWitness.tr_output {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (k : Fin 64) :
    W.tr w (c.outputs k) = w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (W.eval_eq w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

lemma InvWitness.tr_obs {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (i : Fin 64) :
    W.tr w (.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val := by
  rw [InvWitness.tr, Program.trace_input, InvWitness.env, inputWires_castAdd]
  rfl

lemma InvWitness.tr_guess {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (w : u64) (j : Fin (digitWidth rs)) :
    W.tr w (.input (Fin.natAdd 64 j)) = W.digit w j := by
  rw [InvWitness.tr, Program.trace_input, InvWitness.env, inputWires_natAdd]

lemma InvWitness.tr_gate_of_output {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {k : Fin 64} {r : Fin c.size} (h : c.outputs k = .gate r) (w : u64) :
    W.tr w (.gate r) = w.getLsbD k.val := by
  rw [← h]; exact W.tr_output w k

lemma InvWitness.digit_of_output {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {k : Fin 64} {j : Fin (digitWidth rs)} (h : c.outputs k = .input (Fin.natAdd 64 j))
    (w : u64) : W.digit w j = w.getLsbD k.val := by
  rw [← W.tr_guess w j, ← h]; exact W.tr_output w k

lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := by
  rw [inputWires_castAdd]; rfl

lemma inputWires_guess_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod)
    (j : Fin (digitWidth rs)) :
    inputWires rs o g (Fin.natAdd 64 j) = digitBits rs g j :=
  inputWires_natAdd rs o g j

lemma inputWires_guess_indep_obs (rs : List ℕ) (o o' : u64) (g : Fin rs.prod)
    (i : Fin (64 + digitWidth rs)) (hi : 64 ≤ i.val) :
    inputWires rs o g i = inputWires rs o' g i := by
  have hi' : i = Fin.natAdd 64 (⟨i.val - 64, by omega⟩ : Fin (digitWidth rs)) :=
    Fin.ext (by simp [Fin.natAdd]; omega)
  rw [hi', inputWires_natAdd, inputWires_natAdd]

lemma wire_cases {D s : ℕ} (v : Wire (64 + D) s) :
    (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨
    (∃ k : Fin s, v = .gate k) := by
  cases v with
  | input ι =>
    exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) ι
  | gate k => exact Or.inr (Or.inr ⟨k, rfl⟩)

lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : ¬ wireUsesObs c v)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := by
  apply Program.trace_congr
  intro i hi
  exact inputWires_guess_indep_obs rs o o' g i (by by_contra hlt; exact hnobs ⟨i, hi, by omega⟩)

lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) (he : c.program.wireSupport v = ∅)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := by
  apply Program.trace_congr
  intro i hi
  exact absurd (he ▸ hi) (Finset.notMem_empty i)

lemma wireUsesObs_input {D : ℕ} (c : Gf2Circuit (64 + D) 64) (idx : Fin (64 + D)) :
    wireUsesObs c (Wire.input idx) ↔ idx.val < 64 := by
  simp [wireUsesObs, Program.wireSupport_input]

lemma wireUsesGuess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64) (idx : Fin (64 + D)) :
    wireUsesGuess c (Wire.input idx) ↔ 64 ≤ idx.val := by
  simp [wireUsesGuess, Program.wireSupport_input]

lemma wireUsesObs_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireUsesObs c (.input (Fin.castAdd D i)) := by
  rw [wireUsesObs_input, Fin.val_castAdd]; exact i.isLt

lemma not_wireUsesGuess_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    ¬ wireUsesGuess c (.input (Fin.castAdd D i)) := by
  rw [wireUsesGuess_input, Fin.val_castAdd]; omega

lemma not_wireUsesObs_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    ¬ wireUsesObs c (.input (Fin.natAdd 64 j)) := by
  rw [wireUsesObs_input, Fin.val_natAdd]; omega

lemma wireUsesGuess_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireUsesGuess c (.input (Fin.natAdd 64 j)) := by
  rw [wireUsesGuess_input, Fin.val_natAdd]; omega

lemma wireUsesObs_empty_false {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v : Wire (64 + D) c.size} (he : c.program.wireSupport v = ∅)
    (h : wireUsesObs c v) : False := by
  obtain ⟨t, ht, _⟩ := h; rw [he] at ht; exact Finset.notMem_empty t ht

lemma wireUsesGuess_empty_false {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v : Wire (64 + D) c.size} (he : c.program.wireSupport v = ∅)
    (h : wireUsesGuess c v) : False := by
  obtain ⟨t, ht, _⟩ := h; rw [he] at ht; exact Finset.notMem_empty t ht

lemma wireUsesObs_union_iff {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v u u' : Wire (64 + D) c.size}
    (hsupp : c.program.wireSupport v = c.program.wireSupport u ∪ c.program.wireSupport u') :
    wireUsesObs c v ↔ wireUsesObs c u ∨ wireUsesObs c u' := by
  simp only [wireUsesObs, hsupp, Finset.mem_union]
  constructor
  · rintro ⟨t, ht | ht, hlt⟩
    · exact Or.inl ⟨t, ht, hlt⟩
    · exact Or.inr ⟨t, ht, hlt⟩
  · rintro (⟨t, ht, hlt⟩ | ⟨t, ht, hlt⟩)
    · exact ⟨t, Or.inl ht, hlt⟩
    · exact ⟨t, Or.inr ht, hlt⟩

lemma wireUsesGuess_union_iff {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    {v u u' : Wire (64 + D) c.size}
    (hsupp : c.program.wireSupport v = c.program.wireSupport u ∪ c.program.wireSupport u') :
    wireUsesGuess c v ↔ wireUsesGuess c u ∨ wireUsesGuess c u' := by
  simp only [wireUsesGuess, hsupp, Finset.mem_union]
  constructor
  · rintro ⟨t, ht | ht, hge⟩
    · exact Or.inl ⟨t, ht, hge⟩
    · exact Or.inr ⟨t, ht, hge⟩
  · rintro (⟨t, ht, hge⟩ | ⟨t, ht, hge⟩)
    · exact ⟨t, Or.inl ht, hge⟩
    · exact ⟨t, Or.inr ht, hge⟩

lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .mix, ∃ r ∈ gatesOf c .mix, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_outputsOf.mp hk
  rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · rw [hi, wireClass_castAdd] at hmem; cases hmem
  · rw [hj, wireClass_natAdd] at hmem; cases hmem
  · exact ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

lemma S_guess_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .guess, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
      ∃ r ∈ gatesOf c .guess, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_outputsOf.mp hk
  rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · rw [hi, wireClass_castAdd] at hmem; cases hmem
  · exact Or.inl ⟨j, hj⟩
  · exact Or.inr ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

lemma S_obs_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .obs, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
      ∃ r ∈ gatesOf c .obs, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_outputsOf.mp hk
  rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨i, hi⟩
  · rw [hj, wireClass_natAdd] at hmem; cases hmem
  · exact Or.inr ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (gatesOf c .const).card + (gatesOf c .obs).card +
      (gatesOf c .guess).card + (gatesOf c .mix).card = c.size := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin c.size)))
    (t := ({.const, .obs, .guess, .mix} : Finset WireClass))
    (f := fun r => wireClass c (.gate r))
    (fun r _ => by cases hc : wireClass c (.gate r) <;> simp [hc])
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, reduceCtorEq, or_self,
    not_false_eq_true] at h
  unfold gatesOf
  omega

lemma output_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) :
    (outputsOf c .obs).card + (outputsOf c .guess).card + (outputsOf c .mix).card = 64 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin 64)))
    (t := ({.obs, .guess, .mix} : Finset WireClass))
    (f := fun k => wireClass c (c.outputs k))
    (fun k _ => by
      cases hc : wireClass c (c.outputs k)
      · exact absurd ((wireClass_eq_const_iff c _).mp hc)
          (Finset.ne_empty_iff_nonempty.mpr (hne k))
      · simp [hc]
      · simp [hc]
      · simp [hc])
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.sum_singleton, reduceCtorEq, or_self,
    not_false_eq_true] at h
  unfold outputsOf
  omega

lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ gatesOf c .mix) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (outputsOf c .mix).card + R.card ≤ (gatesOf c .mix).card := by
  have hmaps : Set.MapsTo c.outputs (outputsOf c .mix : Set (Fin 64))
      (↑(((gatesOf c .mix) \ R).image (Wire.gate (inputCount := 64 + D))) :
        Set (Wire (64 + D) c.size)) := by
    intro k hk
    obtain ⟨r, hr, hkr⟩ := S_mix_output_is_gate c k hk
    have hrR : r ∉ R := fun hrR => hRout r hrR k hkr
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨r, Finset.mem_sdiff.mpr ⟨hr, hrR⟩, hkr.symm⟩
  have hle := Finset.card_le_card_of_injOn c.outputs hmaps (fun a _ b _ h => hinj h)
  rw [Finset.card_image_of_injective _ (fun a b h => Wire.gate.inj h),
    Finset.card_sdiff_of_subset hR] at hle
  have hRle := Finset.card_le_card hR
  omega

lemma S_mix_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) :
    (outputsOf c .mix).card ≤ (gatesOf c .mix).card := by
  simpa using S_mix_card_add_unused_le c hinj ∅ (Finset.empty_subset _) (by simp)

lemma S_guess_is_guess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hG : gatesOf c .guess = ∅) :
    ∀ k ∈ outputsOf c .guess, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j) := by
  intro k hk
  rcases S_guess_output_shape c k hk with h | ⟨r, hr, _⟩
  · exact h
  · rw [hG] at hr; exact (Finset.notMem_empty r hr).elim

lemma guessInput_cover_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (T : Finset (Fin 64))
    (hT : ∀ k ∈ T, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
    T.card ≤ (Finset.univ.filter (fun j : Fin D =>
      ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))).card := by
  let φ : Fin D → Wire (64 + D) c.size := fun j => .input (Fin.natAdd 64 j)
  have hφ : Function.Injective φ := fun j j' h => by
    have h' := congrArg Fin.val (Wire.input.inj h)
    simp only [Fin.val_natAdd] at h'
    exact Fin.ext (by omega)
  calc T.card = (T.image c.outputs).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.univ.filter (fun j : Fin D =>
          ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))).image φ).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hj⟩ := hT k hk
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hj⟩, hj.symm⟩
    _ = _ := Finset.card_image_of_injective _ hφ

lemma S_guess_covers_guess_inputs_of_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hcard : (outputsOf c .guess).card = D)
    (hSin : ∀ k ∈ outputsOf c .guess, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
    ∀ j : Fin D, ∃ m ∈ outputsOf c .guess, c.outputs m = .input (Fin.natAdd 64 j) := by
  let Cov := Finset.univ.filter (fun j : Fin D =>
    ∃ k ∈ outputsOf c .guess, c.outputs k = .input (Fin.natAdd 64 j))
  have hle' : (outputsOf c .guess).card ≤ Cov.card :=
    guessInput_cover_card_le c hinj (outputsOf c .guess) hSin
  have hle : D ≤ Cov.card := by omega
  have huniv : Cov = Finset.univ := Finset.eq_univ_of_card Cov (by
    have := Finset.card_le_univ Cov; rw [Fintype.card_fin] at this ⊢; omega)
  intro j
  have hj : j ∈ Cov := by rw [huniv]; exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

lemma S_guess_covers_guess_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hG : (gatesOf c .guess).card = 0) (hcard : (outputsOf c .guess).card = D) :
    ∀ j : Fin D, ∃ m ∈ outputsOf c .guess, c.outputs m = .input (Fin.natAdd 64 j) :=
  S_guess_covers_guess_inputs_of_input c hinj hcard
    (S_guess_is_guess_input c (Finset.card_eq_zero.mp hG))

lemma guessInIndices_card_eq {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hGguess : (gatesOf c .guess).card = 0) :
    (guessInIndices c).card = (outputsOf c .guess).card := by
  have hSin := S_guess_is_guess_input c (Finset.card_eq_zero.mp hGguess)
  symm
  refine Finset.card_bij (fun k hk => (hSin k hk).choose) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (hSin k hk).choose_spec⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    exact hinj (by rw [(hSin k₁ hk₁).choose_spec, (hSin k₂ hk₂).choose_spec, heq])
  · intro j hj
    obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hj
    have hkS : k ∈ outputsOf c .guess := mem_outputsOf.mpr (by rw [hk, wireClass_natAdd])
    refine ⟨k, hkS, ?_⟩
    have hval := congrArg Fin.val (Wire.input.inj (hk.symm.trans (hSin k hkS).choose_spec))
    simp only [Fin.val_natAdd] at hval
    exact Fin.ext (by omega)

lemma card_le_of_outputs_are_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (S : Finset (Fin 64)) (G : Finset (Fin c.size))
    (hSG : ∀ k ∈ S, ∃ r ∈ G, c.outputs k = Wire.gate r) : S.card ≤ G.card := by
  have hsub : S.image c.outputs ⊆ G.image Wire.gate := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, hout⟩ := hSG k hk
    exact Finset.mem_image.mpr ⟨r, hr, hout.symm⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (fun a b h => Wire.gate.inj h)] at hcard

lemma high_obs_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Wire.input i →
      i.val < 64 → k.val < 4) :
    ∀ k ∈ (outputsOf c .obs).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ gatesOf c .obs, c.outputs k = Wire.gate r := by
  intro k hk
  obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
  rcases S_obs_output_shape c k hkS with ⟨i, hi⟩ | hgate
  · have := hlow k (Fin.castAdd D i) hi (by simp); omega
  · exact hgate

lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (outputsOf c .obs).card ≤ 4 + ((outputsOf c .obs).filter (fun k => 4 ≤ k.val)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := outputsOf c .obs)
    (fun k : Fin 64 => 4 ≤ k.val)
  have hsub : (outputsOf c .obs).filter (fun k : Fin 64 => ¬ 4 ≤ k.val) ⊆
      Finset.univ.filter (fun k : Fin 64 => k.val < 4) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by have := (Finset.mem_filter.mp hk).2; omega⟩
  have hlow4 : (Finset.univ.filter (fun k : Fin 64 => k.val < 4)).card = 4 := by
    rw [Fin.card_filter_val_lt]; rfl
  have := Finset.card_le_card hsub
  omega

lemma mix_outputs_onto_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hcard : c.size ≤ (outputsOf c .mix).card) :
    ∀ r : Fin c.size, ∃ x ∈ outputsOf c .mix, c.outputs x = Wire.gate r := by
  let T := (outputsOf c .mix).image c.outputs
  let Gs : Finset (Wire (64 + D) c.size) :=
    (Finset.univ : Finset (Fin c.size)).image (Wire.gate (inputCount := 64 + D))
  have hsub : T ⊆ Gs := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨r, _, hr⟩ := S_mix_output_is_gate c k hk
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
  have hT : T.card = (outputsOf c .mix).card := Finset.card_image_of_injective _ hinj
  have hG : Gs.card = c.size := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Wire.gate.inj h),
      Finset.card_univ, Fintype.card_fin]
  have heq : T = Gs := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro r
  have : Wire.gate r ∈ T := by rw [heq]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  exact Finset.mem_image.mp this

lemma S_guess_eval_surjective {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    Function.Surjective fun (g : Fin rs.prod) (k : outputsOf c .guess) =>
      c.program.trace gf2Interp (inputWires rs 0#64 g) (c.outputs k.val) := by
  let W := hinv.witness
  intro f
  let w : u64 := BitVec.ofFnLE fun k : Fin 64 => if h : k ∈ outputsOf c .guess then f ⟨k, h⟩ else false
  refine ⟨W.guess w, funext fun ⟨k, hk⟩ => ?_⟩
  have hnobs : ¬ wireUsesObs c (c.outputs k) := by
    rw [wireUsesObs_iff, mem_outputsOf.mp hk]; decide
  have htr := trace_indep_obs rs c (c.outputs k) hnobs (obs w) 0#64 (W.guess w)
  show c.program.trace gf2Interp (inputWires rs 0#64 (W.guess w)) (c.outputs k) = f ⟨k, hk⟩
  rw [← htr]
  have hout := W.tr_output w k
  dsimp only [InvWitness.tr, InvWitness.env] at hout
  rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]

lemma circuitInverts_basic {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (outputsOf c .guess).card ≤ rs.prod := by
  let W := hinv.witness
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ heq
    have h1 := W.tr_output (BitVec.twoPow 64 k₁.val) k₁
    have h2 := W.tr_output (BitVec.twoPow 64 k₁.val) k₂
    rw [heq, h2] at h1
    by_cases hk : k₂ = k₁
    · exact hk.symm
    · rw [twoPow_getLsbD_ne k₁ k₂ hk, twoPow_getLsbD_self k₁] at h1
      exact Bool.noConfusion h1
  · intro k
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have htr := trace_const_of_empty_support c (c.outputs k) hne
      (W.env 0#64) (W.env (BitVec.allOnes 64))
    have e0 := W.tr_output 0#64 k
    have e1 := W.tr_output (BitVec.allOnes 64) k
    dsimp only [InvWitness.tr] at e0 e1
    rw [htr, e1, BitVec.getLsbD_allOnes, decide_eq_true k.isLt, BitVec.getLsbD_zero] at e0
    exact Bool.noConfusion e0
  · have hcard := Fintype.card_le_of_surjective _ (S_guess_eval_surjective hinv)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard

lemma program_wire_gate_lt {n g : ℕ} (p : Program gf2Sig n g)
    (r : Fin g) a (j : Fin g) (h : (p.lines r).wires a = Wire.gate j) : j < r := by
  suffices ∀ {g : ℕ} (p : Program gf2Sig n g)
      (r : Fin g) a (j : Fin g), (p.lines r).wires a = Wire.gate j → j < r from
    this p r a j h
  intro g p
  induction p with
  | empty => intro r; exact r.elim0
  | @gate g q line ih =>
    intro r
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = line.mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < Fin.last g := by
        rintro _ rfl a j h
        change Wire.Renaming.castSucc.apply (line.wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : line.wires a with
        | input _ => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h; simp [Wire.castSucc] at h; subst h
          exact Fin.castSucc_lt_last j'
      exact key _ (Program.lines_gate_last q line)
    · have key : ∀ l : Line gf2Sig n (g + 1),
          l = (q.lines r').mapWires Wire.Renaming.castSucc.apply →
          ∀ a (j : Fin (g + 1)), l.wires a = Wire.gate j → j < r'.castSucc := by
        rintro _ rfl a j h
        change Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
        rw [Wire.Renaming.castSucc_apply] at h
        cases hw : (q.lines r').wires a with
        | input _ => rw [hw] at h; simp [Wire.castSucc] at h
        | gate j' =>
          rw [hw] at h; simp [Wire.castSucc] at h; subst h
          exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
      exact key _ (Program.lines_gate_castSucc q line r')

lemma program_trace_gate {σ : Signature} {U : Type*} {n g : ℕ} (p : Program σ n g)
    (I : Interpretation σ U) (x : Fin n → U) (r : Fin g) :
    p.trace I x (Wire.gate r) =
      I (p.lines r).op (fun a => p.trace I x ((p.lines r).wires a)) := by
  show p.eval I x r = _; rw [← Program.lines_eval]; rfl

structure BinGate {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) where
  isXor : Bool
  lhs : Wire n g
  rhs : Wire n g
  lhs_lt : ∀ k : Fin g, lhs = .gate k → k < r
  rhs_lt : ∀ k : Fin g, rhs = .gate k → k < r
  supp_eq : p.wireSupport (.gate r) = p.wireSupport lhs ∪ p.wireSupport rhs
  trace_eq : ∀ x, p.trace gf2Interp x (.gate r) =
    boolBin isXor (p.trace gf2Interp x lhs) (p.trace gf2Interp x rhs)

def BinGate.swap {n g : ℕ} {p : Program gf2Sig n g} {r : Fin g} (G : BinGate p r) :
    BinGate p r where
  isXor := G.isXor
  lhs := G.rhs
  rhs := G.lhs
  lhs_lt := G.rhs_lt
  rhs_lt := G.lhs_lt
  supp_eq := by rw [G.supp_eq, Finset.union_comm]
  trace_eq x := by rw [G.trace_eq, boolBin_comm]

lemma BinGate.wireClass_eq {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size}
    (G : BinGate c.program r) :
    wireClass c (.gate r) = (wireClass c G.lhs).join (wireClass c G.rhs) := by
  rw [wireClass_eq_ofSupport, wireClass_eq_ofSupport, wireClass_eq_ofSupport,
    G.supp_eq, WireClass.ofSupport_union]

lemma gf2_gate_cases {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) = b) ∨
    Nonempty (BinGate p r) := by
  have hs : p.wireSupport (Wire.gate r) =
      Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) :=
    program_trace_gate p (supportInterpretation gf2Sig n) (fun i => {i}) r
  have hv := fun x => program_trace_gate p gf2Interp x r
  have ho : ∀ a (k : Fin g), (p.lines r).wires a = Wire.gate k → k.val < r.val :=
    fun a k h => program_wire_gate_lt p r a k h
  generalize p.lines r = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  cases op with
  | const b =>
    left
    refine ⟨?_, b, fun x => (hv x).trans rfl⟩
    rw [hs]; ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨a, _⟩; exact Fin.elim0 a
  | xor =>
    exact Or.inr ⟨⟨true, ws 0, ws 1, ho 0, ho 1,
      by rw [hs]; exact finset_biUnion_fin2 (fun a => p.wireSupport (ws a)),
      fun x => (hv x).trans rfl⟩⟩
  | and =>
    exact Or.inr ⟨⟨false, ws 0, ws 1, ho 0, ho 1,
      by rw [hs]; exact finset_biUnion_fin2 (fun a => p.wireSupport (ws a)),
      fun x => (hv x).trans rfl⟩⟩

lemma binGate_of_nonconst {D : ℕ} (c : Gf2Circuit (64 + D) 64) {r : Fin c.size}
    (hne : wireUsesObs c (.gate r) ∨ wireUsesGuess c (.gate r)) :
    Nonempty (BinGate c.program r) := by
  rcases gf2_gate_cases c.program r with ⟨hemp, _⟩ | hbin
  · rcases hne with hO | hG
    · exact (wireUsesObs_empty_false hemp hO).elim
    · exact (wireUsesGuess_empty_false hemp hG).elim
  · exact hbin

lemma obsFree_guessWire_false_of_guess_zero {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hpos : 0 < rs.prod) (hdisj : gatesOf c .const = ∅ ∨ gatesOf c .guess = ∅)
    (o : u64) (v : Wire (64 + digitWidth rs) c.size)
    (hnO : ¬ wireUsesObs c v) (hG : wireUsesGuess c v) :
    c.program.trace gf2Interp (inputWires rs o ⟨0, hpos⟩) v = false := by
  let g0 : Fin rs.prod := ⟨0, hpos⟩
  have hguessIn : ∀ j : Fin (digitWidth rs),
      c.program.trace gf2Interp (inputWires rs o g0) (.input (Fin.natAdd 64 j)) = false := by
    intro j
    rw [Program.trace_input, inputWires_natAdd, digitBits_zero]
  have hgate : ∀ n, ∀ r : Fin c.size, r.val = n →
      ¬ wireUsesObs c (.gate r) → wireUsesGuess c (.gate r) →
      c.program.trace gf2Interp (inputWires rs o g0) (.gate r) = false := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hrn hnO hG
      rcases hdisj with hGc | hGg
      · obtain ⟨G⟩ := binGate_of_nonconst c (Or.inr hG)
        have hnOu : ¬ wireUsesObs c G.lhs := fun h =>
          hnO ((wireUsesObs_union_iff G.supp_eq).mpr (Or.inl h))
        have hnOu' : ¬ wireUsesObs c G.rhs := fun h =>
          hnO ((wireUsesObs_union_iff G.supp_eq).mpr (Or.inr h))
        have hwire : ∀ w : Wire (64 + digitWidth rs) c.size,
            (∀ k : Fin c.size, w = .gate k → k < r) →
            ¬ wireUsesObs c w →
            c.program.trace gf2Interp (inputWires rs o g0) w = false := by
          intro w hwlt hwO
          rcases wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · exact absurd (wireUsesObs_castAdd c i) hwO
          · exact hguessIn j
          · by_cases hwG : wireUsesGuess c (.gate k)
            · exact ih k.val (hrn ▸ hwlt k rfl) k rfl hwO hwG
            · exact absurd (hGc ▸ mem_gatesOf.mpr (by
                cases h : wireClass c (.gate k) <;>
                  simp_all [wireUsesObs_iff, wireUsesGuess_iff, WireClass.hasObs,
                    WireClass.hasGuess])) (Finset.notMem_empty k)
        rw [G.trace_eq, hwire _ G.lhs_lt hnOu, hwire _ G.rhs_lt hnOu']
        cases G.isXor <;> rfl
      · exact absurd (hGg ▸ mem_gatesOf.mpr (by
          cases h : wireClass c (.gate r) <;>
            simp_all [wireUsesObs_iff, wireUsesGuess_iff, WireClass.hasObs,
              WireClass.hasGuess])) (Finset.notMem_empty r)
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · exact absurd (wireUsesObs_castAdd c i) hnO
  · exact hguessIn j
  · exact hgate r.val r rfl hnO hG

lemma S_guess_clear_forces_guess_zero {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hinv : CircuitInverts obs rs c) (hprod : rs.prod = 2 ^ (outputsOf c .guess).card)
    (hdisj : gatesOf c .const = ∅ ∨ gatesOf c .guess = ∅) :
    ∀ w : u64, (∀ k ∈ outputsOf c .guess, w.getLsbD k.val = false) →
      (W.guess w).val = 0 ∧
      (∀ j : Fin (digitWidth rs), W.digit w j = false) ∧
      (∀ v : Wire (64 + digitWidth rs) c.size,
        ¬ wireUsesObs c v → wireUsesGuess c v → W.tr w v = false) := by
  have hpos : 0 < rs.prod := by rw [hprod]; exact Nat.two_pow_pos _
  let g0 : Fin rs.prod := ⟨0, hpos⟩
  let F : Fin rs.prod → (outputsOf c .guess → Bool) := fun g k =>
    c.program.trace gf2Interp (inputWires rs 0#64 g) (c.outputs k.val)
  have hsurj : Function.Surjective F := S_guess_eval_surjective hinv
  have hcard : Fintype.card (Fin rs.prod) = Fintype.card (outputsOf c .guess → Bool) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hprod]
  have hinjF : Function.Injective F :=
    ((Fintype.bijective_iff_surjective_and_card F).mpr ⟨hsurj, hcard⟩).1
  have hF0 : F g0 = fun _ => false := by
    funext k
    exact obsFree_guessWire_false_of_guess_zero hpos hdisj 0#64 (c.outputs k.val)
      (by rw [wireUsesObs_iff, mem_outputsOf.mp k.property]; decide)
      (by rw [wireUsesGuess_iff, mem_outputsOf.mp k.property]; rfl)
  intro w hw
  have hFw : F (W.guess w) = fun _ => false := by
    funext k
    have hnobs : ¬ wireUsesObs c (c.outputs k.val) := by
      rw [wireUsesObs_iff, mem_outputsOf.mp k.property]; decide
    have htr := trace_indep_obs rs c (c.outputs k.val) hnobs (obs w) 0#64 (W.guess w)
    change c.program.trace gf2Interp (inputWires rs 0#64 (W.guess w)) (c.outputs k.val) = false
    rw [← htr]
    exact (W.tr_output w k.val).trans (hw k.val k.property)
  have hg : W.guess w = g0 := hinjF (hFw.trans hF0.symm)
  refine ⟨congrArg Fin.val hg, fun j => ?_, fun v hnO hG => ?_⟩
  · rw [InvWitness.digit, hg, digitBits_zero]
  · have htr := trace_indep_obs rs c v hnO (obs w) 0#64 (W.guess w)
    dsimp only [InvWitness.tr, InvWitness.env]
    rw [htr, hg]
    exact obsFree_guessWire_false_of_guess_zero hpos hdisj 0#64 v hnO hG

lemma guessFree_gate_cases {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : ¬ wireUsesGuess c (Wire.gate r)) :
    (c.program.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) = b) ∨
    ∃ G : BinGate c.program r,
      ((∃ i : Fin 64, G.lhs = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, G.lhs = Wire.gate j ∧ j < r ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs) ∧
      ((∃ i : Fin 64, G.rhs = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, G.rhs = Wire.gate j ∧ j < r ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs) := by
  rcases gf2_gate_cases c.program r with hconst | hG
  · exact Or.inl hconst
  · obtain ⟨G⟩ := hG
    have harg : ∀ (u : Wire (64 + D) c.size),
        (∀ k : Fin c.size, u = Wire.gate k → k < r) →
        c.program.wireSupport u ⊆ c.program.wireSupport (Wire.gate r) →
        (∃ i : Fin 64, u = Wire.input (Fin.castAdd D i)) ∨
          ∃ j : Fin c.size, u = Wire.gate j ∧ j < r ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs := by
      intro u hult hsub
      rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact absurd ⟨Fin.natAdd 64 j, hsub (by simp [Program.wireSupport_input]), by simp⟩ hr
      · have hklt : k < r := hult k rfl
        have hng : ¬ wireUsesGuess c (Wire.gate k) :=
          fun ⟨t, ht, hge⟩ => hr ⟨t, hsub ht, hge⟩
        by_cases ho : wireUsesObs c (Wire.gate k)
        · exact Or.inr ⟨k, rfl, hklt, Finset.mem_union_right _ (mem_gatesOf.mpr (by
            cases h : wireClass c (.gate k) <;>
              simp_all [wireUsesObs_iff, wireUsesGuess_iff, WireClass.hasObs, WireClass.hasGuess]))⟩
        · exact Or.inr ⟨k, rfl, hklt, Finset.mem_union_left _ (mem_gatesOf.mpr (by
            cases h : wireClass c (.gate k) <;>
              simp_all [wireUsesObs_iff, wireUsesGuess_iff, WireClass.hasObs, WireClass.hasGuess]))⟩
    exact Or.inr ⟨G,
      harg G.lhs G.lhs_lt (by rw [G.supp_eq]; exact Finset.subset_union_left),
      harg G.rhs G.rhs_lt (by rw [G.supp_eq]; exact Finset.subset_union_right)⟩

inductive ObsAtom (hasConst : Prop) where
  | affine (f : ObsAffine) (hw : f.maskWeight ≤ 2) (hchi : f.chi = false)
      (hc : f.c1 = true → hasConst)
  | and (i j : Fin 64)

def ObsAtom.MatchesOn {hasConst : Prop} (obs : u64 → u64) (F : u64 → Bool) :
    ObsAtom hasConst → Prop
  | .affine f _ _ _ => ∀ t : Fin 64, F (seed64 t) = f.eval obs t
  | .and i j => ∀ w : u64, F w = ((obs w).getLsbD i.val && (obs w).getLsbD j.val)

lemma guessFree_cone_atom {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (r s : Fin c.size)
    (hs : s ∈ (gatesOf c .const ∪ gatesOf c .obs).filter (fun t => t < r))
    (hsmall : ((gatesOf c .const ∪ gatesOf c .obs).filter (fun t => t < r)).card ≤ 1) :
    ∃ a : ObsAtom (s ∈ gatesOf c .const), a.MatchesOn obs (fun w => W.tr w (.gate s)) := by
  have hsF : s < r := (Finset.mem_filter.mp hs).2
  have hsG : s ∈ gatesOf c .const ∪ gatesOf c .obs := (Finset.mem_filter.mp hs).1
  have hng : ¬ wireUsesGuess c (.gate s) := by
    rcases Finset.mem_union.mp hsG with h | h <;>
      simp [wireUsesGuess_iff, mem_gatesOf.mp h, WireClass.hasGuess]
  rcases guessFree_gate_cases c s hng with
      ⟨hemp, b, hb⟩ | ⟨⟨isXor, u, u', _, _, _, htr⟩, hu, hu'⟩
  · exact ⟨.affine (ObsAffine.const b) (by simp [ObsAffine.maskWeight_const]) rfl
      (fun _ => mem_gatesOf.mpr ((wireClass_eq_const_iff c _).mpr hemp)),
      fun t => by dsimp only; rw [InvWitness.tr, hb, ObsAffine.eval_const]⟩
  · have hnotGate : ∀ w : Wire (64 + digitWidth rs) c.size,
        ((∃ i : Fin 64, w = .input (Fin.castAdd _ i)) ∨
          ∃ j : Fin c.size, w = .gate j ∧ j < s ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs) →
        ∃ i : Fin 64, w = .input (Fin.castAdd _ i) := by
      rintro w (h | ⟨j, rfl, hjlt, hjG⟩)
      · exact h
      · have hjF : j ∈ (gatesOf c .const ∪ gatesOf c .obs).filter (fun t => t < r) :=
          Finset.mem_filter.mpr ⟨hjG, lt_trans hjlt hsF⟩
        have := (Finset.card_le_one.mp hsmall) j hjF s hs
        exact absurd (this ▸ hjlt) (lt_irrefl _)
    obtain ⟨i, rfl⟩ := hnotGate u hu
    obtain ⟨j, rfl⟩ := hnotGate u' hu'
    cases isXor
    · exact ⟨.and i j, fun w => by
        dsimp only
        rw [InvWitness.tr, htr, boolBin_false, ← InvWitness.tr, ← InvWitness.tr,
          W.tr_obs, W.tr_obs]⟩
    · refine ⟨.affine (ObsAffine.obsBit i ^^^ ObsAffine.obsBit j)
        ((ObsAffine.maskWeight_xor_le _ _).trans
          (Nat.add_le_add (ObsAffine.maskWeight_obsBit i) (ObsAffine.maskWeight_obsBit j)))
        rfl (fun h => Bool.noConfusion h), fun t => by
        dsimp only
        rw [InvWitness.tr, htr, boolBin_true, ← InvWitness.tr, ← InvWitness.tr,
          W.tr_obs, W.tr_obs, ObsAffine.eval_xor, ObsAffine.eval_obsBit, ObsAffine.eval_obsBit]⟩

lemma obsGate_obsSimple_of_le_one {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (r : Fin c.size)
    (hr : r ∈ gatesOf c .obs)
    (hsmall : ((gatesOf c .const ∪ gatesOf c .obs).filter (fun s => s < r)).card ≤ 1) :
    ObsSimple obs (∃ s ∈ gatesOf c .const, s < r) (fun w => W.tr w (.gate r)) := by
  have hrO := mem_gatesOf.mp hr
  have ho : wireUsesObs c (.gate r) := (wireUsesObs_iff c _).mpr (by rw [hrO]; rfl)
  have hng : ¬ wireUsesGuess c (.gate r) := by rw [wireUsesGuess_iff, hrO]; decide
  rcases guessFree_gate_cases c r hng with
      ⟨hemp, _⟩ | ⟨⟨isXor, v, v', _, _, _, htr⟩, hv, hv'⟩
  · exact (wireUsesObs_empty_false hemp ho).elim
  · have toCone : ∀ {w : Wire (64 + digitWidth rs) c.size},
        ((∃ i : Fin 64, w = .input (Fin.castAdd _ i)) ∨
          ∃ j : Fin c.size, w = .gate j ∧ j < r ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs) →
        (∃ i : Fin 64, w = .input (Fin.castAdd _ i)) ∨
          ∃ s : Fin c.size, w = .gate s ∧ s ∈ (gatesOf c .const ∪ gatesOf c .obs).filter (fun t => t < r) :=
      fun h => h.imp id (fun ⟨j, hw, hlt, hjG⟩ => ⟨j, hw, Finset.mem_filter.mpr ⟨hjG, hlt⟩⟩)
    have hvC := toCone hv
    have hv'C := toCone hv'
    cases isXor with
    | false =>
      rcases hvC with ⟨i, rfl⟩ | ⟨s, rfl, hsF⟩
      · exact Or.inr (Or.inl ⟨i, fun w => W.tr w v', fun w => by
          dsimp only; rw [InvWitness.tr, htr, boolBin_false, ← InvWitness.tr, W.tr_obs]⟩)
      · rcases hv'C with ⟨l, rfl⟩ | ⟨s', rfl, hsF'⟩
        · exact Or.inr (Or.inl ⟨l, fun w => W.tr w (.gate s), fun w => by
            dsimp only
            rw [InvWitness.tr, htr, boolBin_false, ← InvWitness.tr, ← InvWitness.tr,
              W.tr_obs, Bool.and_comm]⟩)
        · obtain rfl : s = s' := (Finset.card_le_one.mp hsmall) s hsF s' hsF'
          obtain ⟨a, ha⟩ := guessFree_cone_atom W r s hsF hsmall
          cases a with
          | affine f hfw hchi hc1 =>
            simp only [ObsAtom.MatchesOn] at ha
            exact Or.inl ⟨f, by omega, hchi,
              fun h => ⟨s, hc1 h, (Finset.mem_filter.mp hsF).2⟩,
              fun t => by
                dsimp only
                rw [InvWitness.tr, htr, boolBin_false, ← InvWitness.tr, Bool.and_self, ha]⟩
          | and i j =>
            simp only [ObsAtom.MatchesOn] at ha
            exact Or.inr (Or.inl ⟨i, fun w => (obs w).getLsbD j.val, fun w => by
              dsimp only
              rw [InvWitness.tr, htr, boolBin_false, ← InvWitness.tr, Bool.and_self, ha]⟩)
    | true =>
      have hXorIG : ∀ (l : Fin 64) {s : Fin c.size}
          (hsF : s ∈ (gatesOf c .const ∪ gatesOf c .obs).filter (fun t => t < r)),
          (∀ w : u64, W.tr w (.gate r) = ((obs w).getLsbD l.val ^^ W.tr w (.gate s))) →
          ObsSimple obs (∃ s ∈ gatesOf c .const, s < r) (fun w => W.tr w (.gate r)) := by
        intro l s hsF hlr
        obtain ⟨a, ha⟩ := guessFree_cone_atom W r s hsF hsmall
        cases a with
        | affine f hfw hchi hc1 =>
          simp only [ObsAtom.MatchesOn] at ha
          refine Or.inl ⟨ObsAffine.obsBit l ^^^ f,
            by have := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit l) f
               have := ObsAffine.maskWeight_obsBit l; omega,
            by rw [ObsAffine.xor_chi, hchi]; rfl,
            fun h => ⟨s, hc1 (by simpa [ObsAffine.xor_c1, ObsAffine.obsBit] using h),
              (Finset.mem_filter.mp hsF).2⟩,
            fun t => by dsimp only; rw [hlr, ha, ObsAffine.eval_xor, ObsAffine.eval_obsBit]⟩
        | and i j =>
          simp only [ObsAtom.MatchesOn] at ha
          exact Or.inr (Or.inr ⟨i, j, l, fun w => by dsimp only; rw [hlr, ha, Bool.xor_comm]⟩)
      rcases hvC with ⟨l, rfl⟩ | ⟨s, rfl, hsF⟩
      · rcases hv'C with ⟨j, rfl⟩ | ⟨s', rfl, hsF'⟩
        · refine Or.inl ⟨ObsAffine.obsBit l ^^^ ObsAffine.obsBit j,
            by have := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit l) (ObsAffine.obsBit j)
               have := ObsAffine.maskWeight_obsBit l; have := ObsAffine.maskWeight_obsBit j; omega,
            rfl, fun h => Bool.noConfusion h, fun t => by
            dsimp only
            rw [InvWitness.tr, htr, boolBin_true, ← InvWitness.tr, ← InvWitness.tr,
              W.tr_obs, W.tr_obs, ObsAffine.eval_xor, ObsAffine.eval_obsBit, ObsAffine.eval_obsBit]⟩
        · exact hXorIG l hsF' fun w => by
            rw [InvWitness.tr, htr, boolBin_true, ← InvWitness.tr, ← InvWitness.tr, W.tr_obs]
      · rcases hv'C with ⟨l, rfl⟩ | ⟨s', rfl, hsF'⟩
        · exact hXorIG l hsF fun w => by
            rw [InvWitness.tr, htr, boolBin_true, ← InvWitness.tr, ← InvWitness.tr,
              W.tr_obs, Bool.xor_comm]
        · obtain rfl : s = s' := (Finset.card_le_one.mp hsmall) s hsF s' hsF'
          exact Or.inl ⟨ObsAffine.const false, by simp [ObsAffine.maskWeight_const], rfl,
            fun h => Bool.noConfusion h, fun t => by
            dsimp only
            rw [InvWitness.tr, htr, boolBin_true, ← InvWitness.tr, Bool.xor_self,
              ObsAffine.eval_const]⟩

lemma obsCone_card_le_one_of_lt_three {D : ℕ} (c : Gf2Circuit (64 + D) 64) {r : Fin c.size}
    (hr : r ∈ gatesOf c .obs) (hlt : (gatesOf c .const).card + (gatesOf c .obs).card < 3) :
    ((gatesOf c .const ∪ gatesOf c .obs).filter (fun s => s < r)).card ≤ 1 := by
  have hsub : (gatesOf c .const ∪ gatesOf c .obs).filter (fun s => s < r) ⊆
      (gatesOf c .const ∪ gatesOf c .obs).erase r := by
    intro s hs
    obtain ⟨hmem, hslt⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_erase.mpr ⟨ne_of_lt hslt, hmem⟩
  have hrmem : r ∈ gatesOf c .const ∪ gatesOf c .obs := Finset.mem_union_right _ hr
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hrmem] at hcard1
  have hunion := Finset.card_union_le (gatesOf c .const) (gatesOf c .obs)
  have hpos := Finset.card_pos.mpr ⟨r, hrmem⟩
  omega

lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr : r.val = 0) (hrMix : r ∈ gatesOf c .mix) :
    ∃ (isXor : Bool) (i : Fin 64) (j : Fin D),
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          boolBin isXor (x (Fin.castAdd D i)) (x (Fin.natAdd 64 j)) := by
  have hrM := mem_gatesOf.mp hrMix
  have hO : wireUsesObs c (.gate r) := (wireUsesObs_iff c _).mpr (by rw [hrM]; rfl)
  have hG : wireUsesGuess c (.gate r) := (wireUsesGuess_iff c _).mpr (by rw [hrM]; rfl)
  obtain ⟨G⟩ := binGate_of_nonconst c (Or.inl hO)
  have hinput : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = .gate k → k < r) →
      (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
      (∃ j : Fin D, u = .input (Fin.natAdd 64 j)) := fun u hu => by
    rcases wire_cases u with h | h | ⟨k, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hu k rfl : k.val < r.val) (by omega)
  obtain ⟨G', ⟨i, hi⟩, ⟨j, hj⟩⟩ : ∃ G' : BinGate c.program r,
      (∃ i, G'.lhs = .input (Fin.castAdd D i)) ∧ (∃ j, G'.rhs = .input (Fin.natAdd 64 j)) := by
    have hGu := (wireUsesGuess_union_iff G.supp_eq).mp hG
    have hOu := (wireUsesObs_union_iff G.supp_eq).mp hO
    rcases hinput G.lhs G.lhs_lt with ⟨i, hi⟩ | ⟨j, hj⟩ <;>
      rcases hinput G.rhs G.rhs_lt with ⟨i', hi'⟩ | ⟨j', hj'⟩
    · rw [hi, hi'] at hGu
      exact absurd hGu (not_or.mpr ⟨not_wireUsesGuess_castAdd c i, not_wireUsesGuess_castAdd c i'⟩)
    · exact ⟨G, ⟨i, hi⟩, ⟨j', hj'⟩⟩
    · exact ⟨G.swap, ⟨i', hi'⟩, ⟨j, hj⟩⟩
    · rw [hj, hj'] at hOu
      exact absurd hOu (not_or.mpr ⟨not_wireUsesObs_natAdd c j, not_wireUsesObs_natAdd c j'⟩)
  exact ⟨G'.isXor, i, j, fun x => by simpa [hi, hj, Program.trace_input] using G'.trace_eq x⟩

abbrev Gate1MixedShape {D s : ℕ} (r₀ : Fin s) (u u' : Wire (64 + D) s) : Prop :=
  (u = .gate r₀ ∧ u' = .gate r₀) ∨
  (∃ i : Fin 64, u = .gate r₀ ∧ u' = .input (Fin.castAdd D i)) ∨
  (∃ j : Fin D, u = .gate r₀ ∧ u' = .input (Fin.natAdd 64 j)) ∨
  (∃ (i : Fin 64) (j : Fin D),
    u = .input (Fin.castAdd D i) ∧ u' = .input (Fin.natAdd 64 j))

lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ r₁ : Fin c.size} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hr₁Mix : r₁ ∈ gatesOf c .mix) :
    ∃ G : BinGate c.program r₁, Gate1MixedShape r₀ G.lhs G.rhs := by
  have hrM := mem_gatesOf.mp hr₁Mix
  have hO : wireUsesObs c (.gate r₁) := (wireUsesObs_iff c _).mpr (by rw [hrM]; rfl)
  have hG : wireUsesGuess c (.gate r₁) := (wireUsesGuess_iff c _).mpr (by rw [hrM]; rfl)
  obtain ⟨G⟩ := binGate_of_nonconst c (Or.inl hO)
  have toR₀ : ∀ {u : Wire (64 + D) c.size} {k : Fin c.size},
      (∀ k, u = .gate k → k < r₁) → u = .gate k → u = .gate r₀ := fun {_ k} hlt hk =>
    hk.trans (congrArg Wire.gate (Fin.ext (by have : k.val < r₁.val := hlt k hk; omega)))
  have hShape : Gate1MixedShape r₀ G.lhs G.rhs ∨ Gate1MixedShape r₀ G.rhs G.lhs := by
    have hGu := (wireUsesGuess_union_iff G.supp_eq).mp hG
    have hOu := (wireUsesObs_union_iff G.supp_eq).mp hO
    rcases wire_cases G.lhs with ⟨i, hv⟩ | ⟨j, hv⟩ | ⟨k, hv⟩ <;>
      rcases wire_cases G.rhs with ⟨i', hv'⟩ | ⟨j', hv'⟩ | ⟨k', hv'⟩
    · rw [hv, hv'] at hGu
      exact absurd hGu (not_or.mpr ⟨not_wireUsesGuess_castAdd c i, not_wireUsesGuess_castAdd c i'⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨i, j', hv, hv'⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨i, toR₀ G.rhs_lt hv', hv⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i', j, hv', hv⟩)))
    · rw [hv, hv'] at hOu
      exact absurd hOu (not_or.mpr ⟨not_wireUsesObs_natAdd c j, not_wireUsesObs_natAdd c j'⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, toR₀ G.rhs_lt hv', hv⟩)))
    · exact Or.inl (Or.inr (Or.inl ⟨i', toR₀ G.lhs_lt hv, hv'⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨j', toR₀ G.lhs_lt hv, hv'⟩)))
    · exact Or.inl (Or.inl ⟨toR₀ G.lhs_lt hv, toR₀ G.rhs_lt hv'⟩)
  exact hShape.elim (⟨G, ·⟩) (⟨G.swap, ·⟩)

lemma gate1_extra_wire {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (W : InvWitness obs rs c) {J : Finset (Fin (digitWidth rs))}
    {r₀ r₁ : Fin c.size} {a b : Fin 64} (hb : 4 ≤ b.val) (hab : a ≠ b)
    (hoa : c.outputs a = .gate r₀) (hob : c.outputs b = .gate r₁)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (G : BinGate c.program r₁) (hshape : Gate1MixedShape r₀ G.lhs G.rhs) :
    ∃ α₁ : Fin (digitWidth rs), α₁ ∉ J ∧
      ((∃ i₁ : Fin 64, ∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
  obtain ⟨isXor, u, u', _, _, _, htr⟩ := G
  have hval : ∀ w : u64, w.getLsbD b.val = boolBin isXor (W.tr w u) (W.tr w u') := fun w =>
    (W.tr_gate_of_output hob w).symm.trans (htr (W.env w))
  rcases hshape with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
  · exfalso
    have h' := hval (BitVec.twoPow 64 b.val)
    rw [W.tr_gate_of_output hoa, twoPow_getLsbD_self b, twoPow_getLsbD_ne b a hab] at h'
    cases isXor <;> simp [boolBin] at h'
  · exfalso
    have hv : ∀ w, w.getLsbD b.val = boolBin isXor (w.getLsbD a.val) ((obs w).getLsbD i.val) :=
      fun w => by simpa [W.tr_gate_of_output hoa, W.tr_obs] using hval w
    cases isXor
    · exact obs_and_ne_highBit hobs i b hb (fun w => w.getLsbD a.val)
        (fun w => by rw [Bool.and_comm]; exact (hv w).symm)
    · exact ObsAffine.eval_obsBit_ne_xor_seedBits hobs i b a (Or.inl hb) fun r => by
        rw [hv (seed64 r), boolBin_true]
        cases (obs (seed64 r)).getLsbD i.val <;> cases (seed64 r).getLsbD a.val <;> rfl
  · have hv : ∀ w, w.getLsbD b.val = boolBin isXor (w.getLsbD a.val) (W.digit w j) :=
      fun w => by simpa [W.tr_gate_of_output hoa, W.tr_guess] using hval w
    cases isXor
    · exact (highBit_ne_bit_and hab (fun w => W.digit w j) hv).elim
    · by_cases hj : j ∈ J
      · obtain ⟨m, hmb, hmw⟩ := hJ j hj
        exact (highBit_ne_xor_other_bits hab hmb
          (fun w => by simpa [hmw w, boolBin_true] using hv w)).elim
      · exact ⟨j, hj, Or.inr fun w => by
          rw [hv w, boolBin_true]; cases w.getLsbD a.val <;> cases W.digit w j <;> rfl⟩
  · obtain ⟨hj, hU⟩ := gate0_extra_wire hobs hb hJ isXor i j
      (fun w => by simpa [W.tr_obs, W.tr_guess] using hval w)
    exact ⟨j, hj, Or.inl ⟨i, hU⟩⟩

lemma gate1_covered_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (W : InvWitness obs rs c) {r₀ r₁ : Fin c.size} {a : Fin 64} (ha : 4 ≤ a.val)
    (hoa : c.outputs a = .gate r₁)
    (hU : ∀ j : Fin (digitWidth rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    {isXor₀ : Bool} {i₀ : Fin 64} {j₀ : Fin (digitWidth rs)}
    (hg0 : ∀ w : u64, W.tr w (.gate r₀) = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w j₀))
    (G : BinGate c.program r₁) (hshape : Gate1MixedShape r₀ G.lhs G.rhs) :
    False := by
  obtain ⟨isXor, u, u', _, _, _, htr⟩ := G
  have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (W.tr w u) (W.tr w u') := fun w =>
    (W.tr_gate_of_output hoa w).symm.trans (htr (W.env w))
  obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀
  cases isXor with
  | false =>
    rcases hshape with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
    · cases isXor₀
      · have h := hval (BitVec.twoPow 64 a.val)
        simp only [hg0, boolBin_false, hm₀, twoPow_getLsbD_self a,
          twoPow_getLsbD_ne a m₀ hm₀a, Bool.and_false, Bool.and_self] at h
        exact Bool.noConfusion h
      · obtain ⟨w, hlow, hi₀⟩ := obs_exists_highZeros_set hobs i₀
        have h := hval w
        simp only [hg0, boolBin_false, boolBin_true, hm₀, hlow a ha, hlow m₀ hm₀4, hi₀,
          Bool.xor_false, Bool.and_self] at h
        exact Bool.noConfusion h
    · exact obs_and_ne_highBit hobs i a ha (fun w => W.tr w (.gate r₀)) (fun w => by
        simpa [boolBin_false, W.tr_obs, Bool.and_comm] using (hval w).symm)
    · obtain ⟨m, _, hma, hmw⟩ := hU j
      exact highBit_ne_bit_and hma (fun w => W.tr w (.gate r₀)) (fun w => by
        simpa [boolBin_false, W.tr_guess, hmw, Bool.and_comm] using hval w)
    · exact obs_and_ne_highBit hobs i a ha (fun w => W.digit w j) (fun w => by
        simpa [boolBin_false, W.tr_obs, W.tr_guess] using (hval w).symm)
  | true =>
    rcases hshape with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
    · have hw := hval (BitVec.twoPow 64 a.val)
      rw [boolBin_true, Bool.xor_self, twoPow_getLsbD_self a] at hw
      exact Bool.noConfusion hw
    · cases isXor₀
      · obtain ⟨w, hlow, hi⟩ := obs_exists_highZeros_set hobs i
        have hw := hval w
        simp only [hg0, W.tr_obs, boolBin_true, boolBin_false, hm₀, hlow a ha, hlow m₀ hm₀4, hi,
          Bool.and_false, Bool.false_xor] at hw
        exact Bool.noConfusion hw
      · exact ObsAffine.eval_xor_obsBits_ne_xor_highSeedBits hobs i₀ i a m₀ ha hm₀4 (Ne.symm hm₀a)
          fun w => by
            have hw := hval w
            simp only [hg0, W.tr_obs, boolBin_true, hm₀] at hw
            rw [hw]
            cases (obs w).getLsbD i₀.val <;> cases (obs w).getLsbD i.val <;>
              cases w.getLsbD m₀.val <;> rfl
    · obtain ⟨m', hm'4, hm'a, hm'⟩ := hU j
      cases isXor₀
      · have hw := hval (BitVec.twoPow 64 a.val)
        simp only [hg0, W.tr_guess, boolBin_true, boolBin_false, hm₀, hm', twoPow_getLsbD_self a,
          twoPow_getLsbD_ne a m₀ hm₀a, twoPow_getLsbD_ne a m' hm'a,
          Bool.and_false, Bool.xor_false] at hw
        exact Bool.noConfusion hw
      · obtain ⟨w, hlow, hi₀⟩ := obs_exists_highZeros_set hobs i₀
        have hw := hval w
        simp only [hg0, W.tr_guess, boolBin_true, hm₀, hm', hlow a ha, hlow m₀ hm₀4, hlow m' hm'4,
          hi₀, Bool.xor_false] at hw
        exact Bool.noConfusion hw
    · obtain ⟨m', _, _, hm'⟩ := hU j
      exact ObsAffine.eval_obsBit_ne_xor_seedBits hobs i a m' (Or.inl ha) fun r => by
        have hw := hval (seed64 r)
        simp only [boolBin_true, W.tr_obs, W.tr_guess, hm'] at hw
        rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma earliestMixGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hr₀ : r₀ ∈ gatesOf c .mix) (hmin : ∀ r ∈ gatesOf c .mix, r₀ ≤ r) :
    ∃ G : BinGate c.program r₀,
      (wireUsesObs c G.lhs ∧ ¬ wireUsesGuess c G.lhs) ∧
      (¬ wireUsesObs c G.rhs ∧ wireUsesGuess c G.rhs) := by
  have hrM := mem_gatesOf.mp hr₀
  have hr₀O : wireUsesObs c (.gate r₀) := (wireUsesObs_iff c _).mpr (by rw [hrM]; rfl)
  have hr₀G : wireUsesGuess c (.gate r₀) := (wireUsesGuess_iff c _).mpr (by rw [hrM]; rfl)
  obtain ⟨G⟩ := binGate_of_nonconst c (Or.inl hr₀O)
  have hnotBoth : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = .gate k → k < r₀) →
      ¬ (wireUsesObs c u ∧ wireUsesGuess c u) := by
    intro u hu ⟨hO, hG⟩
    rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact not_wireUsesGuess_castAdd c i hG
    · exact not_wireUsesObs_natAdd c j hO
    · exact absurd (hmin k (mem_gatesOf.mpr (by
        cases h : wireClass c (.gate k) <;>
          simp_all [wireUsesObs_iff, wireUsesGuess_iff, WireClass.hasObs,
            WireClass.hasGuess]))) (not_le.mpr (hu k rfl))
  obtain ⟨G', hlO⟩ : ∃ G' : BinGate c.program r₀, wireUsesObs c G'.lhs :=
    ((wireUsesObs_union_iff G.supp_eq).mp hr₀O).elim (⟨G, ·⟩) (⟨G.swap, ·⟩)
  have hlnG : ¬ wireUsesGuess c G'.lhs := fun hG => hnotBoth _ G'.lhs_lt ⟨hlO, hG⟩
  have hrG : wireUsesGuess c G'.rhs :=
    ((wireUsesGuess_union_iff G'.supp_eq).mp hr₀G).resolve_left hlnG
  exact ⟨G', ⟨hlO, hlnG⟩, fun hO => hnotBoth _ G'.rhs_lt ⟨hO, hrG⟩, hrG⟩

lemma obsGate_size1_ne_xor_highSeedBits {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (W : InvWitness obs rs c) {r' : Fin c.size} (hr'O : r' ∈ gatesOf c .obs)
    (hGo : (gatesOf c .obs).card = 1) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, W.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, b = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 a.val)
    simp only [BitVec.getLsbD_zero, twoPow_getLsbD_self a,
      twoPow_getLsbD_ne a m ham.symm, Bool.xor_false] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hobsConst : ∀ (isXor : Bool) (p : Fin 64) (b : Bool),
      ¬ ∀ w : u64, boolBin isXor ((obs w).getLsbD p.val) b =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro isXor p b h
    cases isXor
    · cases b
      · exact hnotConst false fun w => by simpa [boolBin_false] using h w
      · exact ObsAffine.eval_obsBit_ne_xor_seedBits hobs p a m (Or.inl ha) fun r => by
          simpa [boolBin_false] using h (seed64 r)
    · refine ObsAffine.eval_ne_xor_highSeedBits hobs (f := ObsAffine.obsBit p ^^^ ObsAffine.const b)
        (by have := ObsAffine.maskWeight_xor_le (ObsAffine.obsBit p) (ObsAffine.const b)
            have := ObsAffine.maskWeight_obsBit p
            have := ObsAffine.maskWeight_const b; omega)
        rfl ?_ ha hm ham fun r => by
          rw [ObsAffine.eval_xor, ObsAffine.eval_obsBit, ObsAffine.eval_const]
          exact h (seed64 r)
      intro hmask
      have hb := congrArg (fun v : u64 => v.getLsbD p.val) hmask
      simp only [ObsAffine.xor_mask, ObsAffine.obsBit, ObsAffine.const, BitVec.xor_zero,
        twoPow_getLsbD_self p, BitVec.getLsbD_zero] at hb
      exact Bool.noConfusion hb
  have hrO := mem_gatesOf.mp hr'O
  have ho : wireUsesObs c (.gate r') := (wireUsesObs_iff c _).mpr (by rw [hrO]; rfl)
  have hng : ¬ wireUsesGuess c (.gate r') := by rw [wireUsesGuess_iff, hrO]; decide
  rcases guessFree_gate_cases c r' hng with
      ⟨hemp, _⟩ | ⟨⟨isXor, v, v', _, _, _, htr⟩, hv, hv'⟩
  · exact wireUsesObs_empty_false hemp ho
  · have harg : ∀ u : Wire (64 + digitWidth rs) c.size,
        ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
          ∃ j : Fin c.size, u = .gate j ∧ j < r' ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs) →
        (∃ i : Fin 64, ∀ w : u64, W.tr w u = (obs w).getLsbD i.val) ∨
        (∃ b : Bool, ∀ w : u64, W.tr w u = b) := by
      rintro u (⟨i, rfl⟩ | ⟨j, rfl, hjlt, hjG⟩)
      · exact Or.inl ⟨i, fun w => W.tr_obs w i⟩
      · rcases Finset.mem_union.mp hjG with hjC | hjO
        · exact Or.inr ⟨W.tr 0#64 (.gate j), fun w =>
            trace_const_of_empty_support c (.gate j) ((wireClass_eq_const_iff c _).mp (mem_gatesOf.mp hjC))
              (W.env w) (W.env 0#64)⟩
        · have heq := Finset.card_le_one.mp (le_of_eq hGo) j hjO r' hr'O
          exact absurd (heq ▸ hjlt) (lt_irrefl _)
    have hbin : ∀ w : u64, boolBin isXor (W.tr w v) (W.tr w v') =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w =>
      (htr (W.env w)).symm.trans (hval w)
    rcases harg v hv with ⟨p, hp⟩ | ⟨b₁, hb₁⟩ <;> rcases harg v' hv' with ⟨q, hq⟩ | ⟨b₂, hb₂⟩
    · cases isXor
      · exact obs_and_ne_xor_highBits hobs p q a m ham ha hm fun w => by
          simpa [hp w, hq w, boolBin_false] using hbin w
      · exact ObsAffine.eval_xor_obsBits_ne_xor_highSeedBits hobs p q a m ha hm ham fun w => by
          simpa [hp w, hq w, boolBin_true] using hbin w
    · exact hobsConst isXor p b₂ fun w => by simpa [hp w, hb₂ w] using hbin w
    · exact hobsConst isXor q b₁ fun w => by
        rw [boolBin_comm]; simpa [hb₁ w, hq w] using hbin w
    · exact hnotConst (boolBin isXor b₁ b₂) fun w => by simpa [hb₁ w, hb₂ w] using hbin w

lemma obsInput_output_lt_four {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} {i : Fin (64 + digitWidth rs)}
    (hk : c.outputs k = Wire.input i) (hi : i.val < 64) : k.val < 4 := by
  by_contra hlt4
  have h4 : 4 ≤ k.val := Nat.le_of_not_lt hlt4
  let W := hinv.witness
  let i64 : Fin 64 := ⟨i.val, hi⟩
  have hi_eq : i = Fin.castAdd (digitWidth rs) i64 := Fin.ext rfl
  exact ObsAffine.eval_obsBit_ne_seedBit hobs i64 k h4 fun r => by
    have hbit := W.tr_output (seed64 r) k
    rw [hk, hi_eq, W.tr_obs] at hbit
    exact hbit

lemma obsGates_three_high_card_le_one {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) :
    ((outputsOf c .obs).filter (fun k => 4 ≤ k.val)).card ≤ 1 := by
  let W := hinv.witness
  set T := (outputsOf c .obs).filter (fun k => 4 ≤ k.val)
  have hTgate := high_obs_output_is_gate c (fun _ _ hk hi => obsInput_output_lt_four hobs hinv hk hi)
  have key : ∀ {ka kb : Fin 64} {ra rb : Fin c.size}, ka ∈ T → kb ∈ T → ka ≠ kb →
      c.outputs ka = .gate ra → c.outputs kb = .gate rb →
      ra ∈ gatesOf c .obs → rb ∈ gatesOf c .obs → ra < rb → False := by
    intro ka kb ra rb hka hkb hkab houta houtb hra hrb hlt
    have hlt' : ra.val < rb.val := hlt
    have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt hsize
    have hsmall : ((gatesOf c .const ∪ gatesOf c .obs).filter (fun s => s < ra)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs s' hs'
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)
    have hsimpA : ObsSimple obs (∃ s ∈ gatesOf c .const, s < ra) (fun w => w.getLsbD ka.val) := by
      simpa only [W.tr_gate_of_output houta] using obsGate_obsSimple_of_le_one W ra hra hsmall
    obtain ⟨hka4, κ, hκ, hκlt⟩ :=
      ObsSimple.output_eq_four hobs (Finset.mem_filter.mp hka).2 hsimpA
    have hκlt' : κ.val < ra.val := hκlt
    have hκ0 : κ.val = 0 := by omega
    have hra1 : ra.val = 1 := by omega
    have hrb2 : rb.val = 2 := by omega
    have hκempty := (wireClass_eq_const_iff c _).mp (mem_gatesOf.mp hκ)
    let b₀ : Bool := W.tr 0#64 (.gate κ)
    have hκval : ∀ w : u64, W.tr w (.gate κ) = b₀ := fun w =>
      trace_const_of_empty_support c (.gate κ) hκempty (W.env w) (W.env 0#64)
    have hraval : ∀ t : Fin 64, W.tr (seed64 t) (.gate ra) = (ObsAffine.seedBit 4).eval obs t := by
      intro t
      rw [W.tr_gate_of_output houta, hka4, ObsAffine.eval_seedBit hobs 4 t]
      rfl
    have hsimpB : ObsSimple obs True (fun w => w.getLsbD kb.val) := by
      rcases guessFree_gate_cases c rb
          (by rw [wireUsesGuess_iff, mem_gatesOf.mp hrb]; decide) with
          ⟨hemp, _⟩ | ⟨⟨isXor, v, v', _, _, _, htr⟩, hv, hv'⟩
      · exact absurd ((wireClass_eq_const_iff c _).mpr hemp) (by simp [mem_gatesOf.mp hrb])
      · have hwire : ∀ u : Wire (64 + digitWidth rs) c.size,
            ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
              ∃ j : Fin c.size, u = .gate j ∧ j < rb ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs) →
            (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨ u = .gate κ ∨ u = .gate ra := by
          rintro u (h | ⟨j, rfl, hjlt, _⟩)
          · exact Or.inl h
          · have hjlt' : j.val < rb.val := hjlt
            by_cases hj0 : j.val = 0
            · exact Or.inr (Or.inl (congrArg Wire.gate (Fin.ext (by omega))))
            · exact Or.inr (Or.inr (congrArg Wire.gate (Fin.ext (by omega))))
        have haff : ∀ u : Wire (64 + digitWidth rs) c.size,
            ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨ u = .gate κ ∨ u = .gate ra) →
            ∃ f : ObsAffine, f.maskWeight ≤ 1 ∧ f.chi = false ∧
              ∀ t : Fin 64, W.tr (seed64 t) u = f.eval obs t := by
          rintro u (⟨i, rfl⟩ | rfl | rfl)
          · exact ⟨ObsAffine.obsBit i, ObsAffine.maskWeight_obsBit i, rfl,
              fun t => by rw [W.tr_obs, ObsAffine.eval_obsBit]⟩
          · exact ⟨ObsAffine.const b₀, by simp [ObsAffine.maskWeight_const], rfl,
              fun t => by rw [hκval, ObsAffine.eval_const]⟩
          · exact ⟨ObsAffine.seedBit 4, ObsAffine.maskWeight_seedBit 4, rfl, hraval⟩
        have hvW := hwire v hv
        have hv'W := hwire v' hv'
        have htrB : ∀ w : u64, w.getLsbD kb.val = boolBin isXor (W.tr w v) (W.tr w v') :=
          fun w => (W.tr_gate_of_output houtb w).symm.trans (htr (W.env w))
        cases isXor with
        | true =>
          obtain ⟨f, hfw, hfχ, hf⟩ := haff v hvW
          obtain ⟨g, hgw, hgχ, hg⟩ := haff v' hv'W
          exact Or.inl ⟨f ^^^ g,
            by have := ObsAffine.maskWeight_xor_le f g; omega,
            by rw [ObsAffine.xor_chi, hfχ, hgχ]; rfl,
            fun _ => trivial,
            fun t => by dsimp only; rw [htrB, boolBin_true, hf, hg, ObsAffine.eval_xor]⟩
        | false =>
          have hconst_and_w4 :
              (∀ t : Fin 64, (seed64 t).getLsbD kb.val = (b₀ && (ObsAffine.seedBit 4).eval obs t)) →
              ObsSimple obs True (fun w => w.getLsbD kb.val) := fun hbw =>
            Or.inl ⟨if b₀ then ObsAffine.seedBit 4 else ObsAffine.const false,
              by cases b₀
                 · simp [ObsAffine.maskWeight_const]
                 · exact (ObsAffine.maskWeight_seedBit 4).trans (by decide),
              by cases b₀ <;> rfl,
              fun _ => trivial,
              fun t => by
                dsimp only; rw [hbw]
                cases b₀ <;> simp [ObsAffine.eval_const]⟩
          rcases hvW with ⟨i, rfl⟩ | rfl | rfl
          · exact Or.inr (Or.inl ⟨i, fun w => W.tr w v', fun w => by
              dsimp only; rw [htrB, boolBin_false, W.tr_obs]⟩)
          · rcases hv'W with ⟨i, rfl⟩ | rfl | rfl
            · exact Or.inr (Or.inl ⟨i, fun w => W.tr w (.gate κ), fun w => by
                dsimp only; rw [htrB, boolBin_false, W.tr_obs, Bool.and_comm]⟩)
            · exact Or.inl ⟨ObsAffine.const (b₀ && b₀), by simp [ObsAffine.maskWeight_const], rfl,
                fun _ => trivial,
                fun t => by dsimp only; rw [htrB, boolBin_false, hκval, ObsAffine.eval_const]⟩
            · exact hconst_and_w4 fun t => by rw [htrB, boolBin_false, hκval, hraval]
          · rcases hv'W with ⟨i, rfl⟩ | rfl | rfl
            · exact Or.inr (Or.inl ⟨i, fun w => W.tr w (.gate ra), fun w => by
                dsimp only; rw [htrB, boolBin_false, W.tr_obs, Bool.and_comm]⟩)
            · exact hconst_and_w4 fun t => by
                rw [htrB, boolBin_false, hκval, hraval, Bool.and_comm]
            · exact Or.inl ⟨ObsAffine.seedBit 4,
                (ObsAffine.maskWeight_seedBit 4).trans (by decide), rfl,
                fun _ => trivial,
                fun t => by dsimp only; rw [htrB, boolBin_false, hraval, Bool.and_self]⟩
    have hkb4 := (ObsSimple.output_eq_four hobs (Finset.mem_filter.mp hkb).2 hsimpB).1
    exact hkab (Fin.ext (by omega))
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  by_contra hne12
  obtain ⟨r₁, hr₁, ho₁⟩ := hTgate k₁ hk₁
  obtain ⟨r₂, hr₂, ho₂⟩ := hTgate k₂ hk₂
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · exact key hk₁ hk₂ hne12 ho₁ ho₂ hr₁ hr₂ h
  · exact hne12 (hinj (ho₁.trans ho₂.symm))
  · exact key hk₂ hk₁ (Ne.symm hne12) ho₂ ho₁ hr₂ hr₁ h

inductive Regime (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop where
  | covered
      (hprod : rs.prod = 2 ^ (outputsOf c .guess).card)
      (hcount : (outputsOf c .obs).card + (outputsOf c .mix).card = 6)
      (hobsHigh : ∀ k ∈ outputsOf c .obs, 4 ≤ k.val → k.val = 4 ∧ 1 ≤ (gatesOf c .const).card)
  | oneSlack
      (hprod : rs.prod ≤ 2 ^ ((outputsOf c .guess).card + 1))
      (hobsSet : outputsOf c .obs = lowBits 4)
      (hmix : (outputsOf c .mix).card = 3)

lemma classify_circuit {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hle : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧ Regime rs c := by
  obtain ⟨hinj, hne, hcap⟩ := circuitInverts_basic hinv
  have hsum := output_classes_card c hne
  have hmix := S_mix_card_le c hinj
  have hTgate := high_obs_output_is_gate c (fun _ _ hk hi => obsInput_output_lt_four hobs hinv hk hi)
  have hT := card_le_of_outputs_are_gates c hinj _ _ hTgate
  have hobsT := S_obs_card_le_four_add_high c
  have hG := gate_classes_card c
  have hS58 : (outputsOf c .guess).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (hcap.trans hle)
  refine ⟨hinj, ?_⟩
  set T := (outputsOf c .obs).filter (fun k => 4 ≤ k.val)
  by_cases hA : 3 ≤ (gatesOf c .const).card + (gatesOf c .obs).card
  · exfalso
    have hT1 : T.card ≤ 1 := obsGates_three_high_card_le_one hobs hsize hinv hinj
    omega
  · have hC1 : ∀ k ∈ outputsOf c .obs, 4 ≤ k.val → k.val = 4 ∧ 1 ≤ (gatesOf c .const).card := by
      intro k hk hk4
      obtain ⟨r, hr, hout⟩ := hTgate k (Finset.mem_filter.mpr ⟨hk, hk4⟩)
      have hsmall := obsCone_card_le_one_of_lt_three c hr (by omega)
      have hsimp : ObsSimple obs (∃ s ∈ gatesOf c .const, s < r) (fun w => w.getLsbD k.val) := by
        simpa only [hinv.witness.tr_gate_of_output hout] using
          obsGate_obsSimple_of_le_one hinv.witness r hr hsmall
      obtain ⟨hk4', s, hs, _⟩ := ObsSimple.output_eq_four hobs hk4 hsimp
      exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
    by_cases h58 : (outputsOf c .guess).card = 58
    · exact .covered (by rw [h58] at hcap ⊢; omega) (by omega) hC1
    · have hT0 : T = ∅ := by
        by_contra hTne
        obtain ⟨k₀, hk₀⟩ := Finset.ne_empty_iff_nonempty.mp hTne
        have hnc : 1 ≤ (gatesOf c .const).card :=
          (hC1 k₀ (Finset.mem_filter.mp hk₀).1 (Finset.mem_filter.mp hk₀).2).2
        have hT1 : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
          Fin.ext (by rw [(hC1 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2).1,
                          (hC1 b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).1])
        have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
        omega
      have hsub : outputsOf c .obs ⊆ lowBits 4 := fun k hk =>
        mem_lowBits.mpr (by
          by_contra h
          exact Finset.notMem_empty k (hT0 ▸ Finset.mem_filter.mpr ⟨hk, by omega⟩))
      have hTcard : T.card = 0 := by rw [hT0]; rfl
      have hcard4 := card_lowBits (n := 4) (by decide)
      have hSobs4 : (outputsOf c .obs).card = 4 := by have := Finset.card_le_card hsub; omega
      have h57 : (outputsOf c .guess).card = 57 := by omega
      exact .oneSlack (by rw [h57]; exact hle) (Finset.eq_of_subset_of_card_le hsub (by omega))
        (by omega)

lemma earliestMixedOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hprod : rs.prod = 2 ^ (outputsOf c .guess).card)
    (hGobs : (gatesOf c .obs).card ≤ 1)
    (hGobsGg : (gatesOf c .obs).card = 1 → (gatesOf c .guess).card = 0)
    (hdisj : gatesOf c .const = ∅ ∨ gatesOf c .guess = ∅)
    (hlowPair : ∀ a m : Fin 64, a ∉ outputsOf c .obs → m ∉ outputsOf c .obs → a ≠ m → 4 ≤ a.val ∨ 4 ≤ m.val)
    (hge4 : 1 ≤ (gatesOf c .obs).card + (gatesOf c .guess).card → ∀ k : Fin 64, k ∉ outputsOf c .obs → 4 ≤ k.val)
    {r₀ : Fin c.size} (hleast : r₀ ∈ gatesOf c .mix ∧ ∀ r ∈ gatesOf c .mix, r₀ ≤ r)
    {a : Fin 64} (ha : c.outputs a = .gate r₀) : False := by
  let W := hinv.witness
  have hguessD : (outputsOf c .guess).card = digitWidth rs :=
    (digitWidth_of_prod_eq_two_pow rs (outputsOf c .guess).card hprod).symm
  obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
    earliestMixGate_inputs c hleast.1 hleast.2
  have haO : a ∉ outputsOf c .obs := fun h => by
    have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hleast.1] at this; cases this
  have hGuessSeed : (gatesOf c .guess).card = 0 →
      ∃ m ∈ outputsOf c .guess, a ≠ m ∧ ∀ w : u64, W.tr w uGuess = w.getLsbD m.val := fun hGg => by
    have hGg0 : gatesOf c .guess = ∅ := Finset.card_eq_zero.mp hGg
    obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth rs), uGuess = .input (Fin.natAdd 64 j) := by
      rcases wire_cases uGuess with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
      · exact absurd huGuess.2 (not_wireUsesGuess_castAdd c i)
      · exact ⟨j, rfl⟩
      · exact absurd (hGg0 ▸ mem_gatesOf.mpr (by
          cases h : wireClass c (.gate k) <;>
            simp_all [wireUsesObs_iff, wireUsesGuess_iff, WireClass.hasObs,
              WireClass.hasGuess])) (Finset.notMem_empty k)
    obtain ⟨m, hmS, hm⟩ := S_guess_covers_guess_inputs c hinj hGg hguessD j
    exact ⟨m, hmS, (fun h => by rw [h, hm] at ha; cases ha),
      fun w => by rw [W.tr_guess, W.digit_of_output hm w]⟩
  rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
  · by_cases hGg : (gatesOf c .guess).card = 0
    · obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
      have hmO : m ∉ outputsOf c .obs := fun h => by
        have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); cases this
      exact obs_bin_seedBit_impossible hobs ham (hlowPair a m haO hmO ham) isXor fun w => by
        rw [← W.tr_gate_of_output ha w, InvWitness.tr, htr, ← InvWitness.tr, ← InvWitness.tr,
          W.tr_obs, hmw w]
    · have h4 := hge4 (by omega)
      have hZ := S_guess_clear_forces_guess_zero W hinv hprod hdisj
      have hS : ∀ k ∈ outputsOf c .guess, 4 ≤ k.val ∧ k ≠ a := fun k hk =>
        ⟨h4 k (fun h => by have := (mem_outputsOf.mp hk).symm.trans (mem_outputsOf.mp h); cases this),
         fun h => by have := mem_outputsOf.mp hk; rw [h, ha, mem_gatesOf.mp hleast.1] at this; cases this⟩
      exact obs_bin_zeroOnLow_ne_highBit hobs (outputsOf c .guess) (h4 a haO) hS isXor
        (fun w => W.tr w uGuess)
        (fun w hw => (hZ w hw).2.2 uGuess huGuess.1 huGuess.2)
        (fun w => by
          rw [← W.tr_gate_of_output ha w, InvWitness.tr, htr, ← InvWitness.tr, W.tr_obs])
  · exact absurd huObs.1 (not_wireUsesObs_natAdd c j)
  · have hr'O : r' ∈ gatesOf c .obs := mem_gatesOf.mpr (by
      cases h : wireClass c (.gate r') <;>
        simp_all [wireUsesObs_iff, wireUsesGuess_iff, WireClass.hasObs, WireClass.hasGuess])
    have hGo1 : (gatesOf c .obs).card = 1 := by
      have := Finset.card_pos.mpr ⟨r', hr'O⟩; omega
    have hGg : (gatesOf c .guess).card = 0 := hGobsGg hGo1
    have h4 := hge4 (by omega)
    obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
    have hmO : m ∉ outputsOf c .obs := fun h => by
      have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); cases this
    have hmain : ∀ w : u64,
        w.getLsbD a.val = boolBin isXor (W.tr w (.gate r')) (w.getLsbD m.val) := fun w => by
      rw [← W.tr_gate_of_output ha w, InvWitness.tr, htr, ← InvWitness.tr, ← InvWitness.tr, hmw w]
    cases isXor
    · exact highBit_ne_bit_and ham.symm (fun w => W.tr w (.gate r')) (fun w => by
        simpa [boolBin_false, Bool.and_comm] using hmain w)
    · exact obsGate_size1_ne_xor_highSeedBits hobs W hr'O hGo1 (h4 a haO) (h4 m hmO) ham fun w => by
        have hw := hmain w
        rw [boolBin_true] at hw
        rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma covered_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hprod : rs.prod = 2 ^ (outputsOf c .guess).card)
    (hcount : (outputsOf c .obs).card + (outputsOf c .mix).card = 6)
    (hobsHigh : ∀ k ∈ outputsOf c .obs, 4 ≤ k.val → k.val = 4 ∧ 1 ≤ (gatesOf c .const).card) : False := by
  have hsum := gate_classes_card c
  have hmixle := S_mix_card_le c hinj
  have hguessD : (outputsOf c .guess).card = digitWidth rs :=
    (digitWidth_of_prod_eq_two_pow rs (outputsOf c .guess).card hprod).symm
  have h4card := card_lowBits (n := 4) (by decide)
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsSub5 : outputsOf c .obs ⊆ lowBits 5 := fun k hk => by
    by_cases hk4 : 4 ≤ k.val
    · have := (hobsHigh k hk hk4).1
      exact mem_lowBits.mpr (by omega)
    · exact mem_lowBits.mpr (by omega)
  have hobsLe5 : (outputsOf c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hGbounds : (gatesOf c .mix).Nonempty ∧ (gatesOf c .obs).card ≤ 1 ∧
      ((gatesOf c .obs).card = 1 → (gatesOf c .guess).card = 0) ∧
      (gatesOf c .const = ∅ ∨ gatesOf c .guess = ∅) ∧
      (∀ a m : Fin 64, a ∉ outputsOf c .obs → m ∉ outputsOf c .obs → a ≠ m → 4 ≤ a.val ∨ 4 ≤ m.val) ∧
      (1 ≤ (gatesOf c .obs).card + (gatesOf c .guess).card → ∀ k : Fin 64, k ∉ outputsOf c .obs → 4 ≤ k.val) ∧
      ((outputsOf c .mix).card + 1 ≤ (gatesOf c .mix).card →
        outputsOf c .obs = lowBits 4 ∧ (gatesOf c .mix).card = 3 ∧ c.size = 3) := by
    by_cases h4 : (4 : Fin 64) ∈ outputsOf c .obs
    · have hGc1 : 1 ≤ (gatesOf c .const).card := (hobsHigh 4 h4 (by decide)).2
      have hGo1 : 1 ≤ (gatesOf c .obs).card := by
        obtain ⟨r, hr, _⟩ := high_obs_output_is_gate c
          (fun _ _ hk hi => obsInput_output_lt_four hobs hinv hk hi) 4
          (Finset.mem_filter.mpr ⟨h4, by decide⟩)
        exact Finset.card_pos.mpr ⟨r, hr⟩
      have hSobs5 : outputsOf c .obs = lowBits 5 :=
        Finset.eq_of_subset_of_card_le hobsSub5 (by omega)
      have hge5 : ∀ k : Fin 64, k ∉ outputsOf c .obs → 4 ≤ k.val := fun k hk => by
        rw [hSobs5] at hk
        by_contra hlt
        exact hk (mem_lowBits.mpr (by omega))
      refine ⟨Finset.card_pos.mp (by omega), by omega, fun _ => by omega,
        Or.inr (Finset.card_eq_zero.mp (by omega)),
        fun a _ ha _ _ => Or.inl (hge5 a ha), fun _ => hge5, fun _ => by omega⟩
    · have hobsSub4 : outputsOf c .obs ⊆ lowBits 4 := fun k hk =>
        mem_lowBits.mpr (by
          by_contra hlt
          have hk4 : k = 4 := Fin.ext (hobsHigh k hk (by omega)).1
          exact h4 (hk4 ▸ hk))
      have hobsLe4 : (outputsOf c .obs).card ≤ 4 := h4card ▸ Finset.card_le_card hobsSub4
      have hpair : ∀ a m : Fin 64, a ∉ outputsOf c .obs → m ∉ outputsOf c .obs → a ≠ m →
          4 ≤ a.val ∨ 4 ≤ m.val := fun a m ha hm ham => by
        by_contra hcon
        push Not at hcon
        have hsub : insert a (insert m (outputsOf c .obs)) ⊆ lowBits 4 := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact mem_lowBits.mpr hcon.1
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact mem_lowBits.mpr hcon.2
          exact hobsSub4 hk
        have haM : a ∉ insert m (outputsOf c .obs) := by rw [Finset.mem_insert, not_or]; exact ⟨ham, ha⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem haM, Finset.card_insert_of_notMem hm, h4card] at hcard
        omega
      refine ⟨Finset.card_pos.mp (by omega), by omega, fun _ => by omega,
        by by_cases hGg : (gatesOf c .guess).card = 0
           · exact Or.inr (Finset.card_eq_zero.mp hGg)
           · exact Or.inl (Finset.card_eq_zero.mp (by omega)),
        hpair,
        fun hgate k hk => not_lt.mp (by
          rwa [← mem_lowBits, ← Finset.eq_of_subset_of_card_le hobsSub4 (by omega)]),
        fun h => ⟨Finset.eq_of_subset_of_card_le hobsSub4 (by omega), by omega, by omega⟩⟩
  obtain ⟨hGmix_ne, hGobs, hGobsGg, hdisj, hlowPair, hge4, hnotOut⟩ := hGbounds
  let r₀ := (gatesOf c .mix).min' hGmix_ne
  have hr₀ : r₀ ∈ gatesOf c .mix := Finset.min'_mem _ hGmix_ne
  have hmin : ∀ r ∈ gatesOf c .mix, r₀ ≤ r := fun r hr => Finset.min'_le _ r hr
  by_cases hout0 : ∃ a, c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := hout0
    exact earliestMixedOutput_impossible hobs hinv hinj hprod hGobs hGobsGg hdisj
      hlowPair hge4 ⟨hr₀, hmin⟩ ha
  · push Not at hout0
    have h1 := S_mix_card_add_unused_le c hinj {r₀}
      (Finset.singleton_subset_iff.mpr hr₀)
      (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact hout0 k)
    rw [Finset.card_singleton] at h1
    obtain ⟨hobsSet, hGmix3, hsize3⟩ := hnotOut h1
    have hSobs4 : (outputsOf c .obs).card = 4 := by rw [hobsSet]; exact h4card
    have huniv : gatesOf c .mix = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hGmix3, Fintype.card_fin, hsize3])
    have hGguess : (gatesOf c .guess).card = 0 := by omega
    have hr₀0 : r₀.val = 0 := by
      have hle : r₀.val ≤ 0 := hmin ⟨0, by omega⟩ (by rw [huniv]; exact Finset.mem_univ _)
      omega
    let r₁ : Fin c.size := ⟨1, by omega⟩
    have hne01 : r₀ ≠ r₁ := fun h => by
      have := congrArg Fin.val h; simp only [r₁] at this; omega
    have hr₁out : ∃ a, c.outputs a = .gate r₁ := by
      by_contra hno
      push Not at hno
      have h2 := S_mix_card_add_unused_le c hinj {r₀, r₁}
        (by rw [huniv]; exact Finset.subset_univ _)
        (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact hout0
                        · rw [Finset.mem_singleton.mp hr]; exact hno)
      rw [Finset.card_pair hne01] at h2
      omega
    obtain ⟨a, ha⟩ := hr₁out
    let W := hinv.witness
    have hhigh : ∀ k : Fin 64, wireUsesGuess c (c.outputs k) → 4 ≤ k.val := fun k hk =>
      not_lt.mp (by
        rw [← mem_lowBits, ← hobsSet]
        intro h; rw [wireUsesGuess_iff, mem_outputsOf.mp h] at hk; cases hk)
    have hr₁mix : r₁ ∈ gatesOf c .mix := by rw [huniv]; exact Finset.mem_univ _
    have ha4 : 4 ≤ a.val := hhigh a (by rw [wireUsesGuess_iff, ha, mem_gatesOf.mp hr₁mix]; rfl)
    have hcov := S_guess_covers_guess_inputs c hinj hGguess hguessD
    have hU : ∀ j : Fin (digitWidth rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val := fun j => by
      obtain ⟨m, hm, hmo⟩ := hcov j
      exact ⟨m, hhigh m (by rw [wireUsesGuess_iff, mem_outputsOf.mp hm]; rfl),
        (fun h => by rw [h, ha] at hmo; cases hmo),
        W.digit_of_output hmo⟩
    obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape c hr₀0 hr₀
    have hg0 : ∀ w : u64, W.tr w (.gate r₀) =
        boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w j₀) := fun w => by
      rw [InvWitness.tr, htr₀, InvWitness.env, inputWires_obs_bit, inputWires_guess_bit]
    obtain ⟨G₁, hshape⟩ := gate1_mixed_decomp c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
    exact gate1_covered_impossible hobs W ha4 ha hU hg0 G₁ hshape

lemma oneSlack_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hprod : rs.prod ≤ 2 ^ ((outputsOf c .guess).card + 1))
    (hobsSet : outputsOf c .obs = lowBits 4)
    (hmixCard : (outputsOf c .mix).card = 3) : False := by
  let W := hinv.witness
  have hsum := gate_classes_card c
  have hmixle := S_mix_card_le c hinj
  have hsize3 : c.size = 3 := by omega
  have hGguess : (gatesOf c .guess).card = 0 := by omega
  have hGmix : gatesOf c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hge4 : ∀ k : Fin 64, wireUsesGuess c (c.outputs k) → 4 ≤ k.val := fun k hk =>
    not_lt.mp (by
      rw [← mem_lowBits, ← hobsSet]
      intro h; rw [wireUsesGuess_iff, mem_outputsOf.mp h] at hk; cases hk)
  let r₀ : Fin c.size := ⟨0, by omega⟩
  let r₁ : Fin c.size := ⟨1, by omega⟩
  obtain ⟨a, haS, hoa⟩ := mix_outputs_onto_gates c hinj (by omega) r₀
  obtain ⟨b, hbS, hob⟩ := mix_outputs_onto_gates c hinj (by omega) r₁
  have ha : 4 ≤ a.val := hge4 a (by rw [wireUsesGuess_iff, mem_outputsOf.mp haS]; rfl)
  have hb : 4 ≤ b.val := hge4 b (by rw [wireUsesGuess_iff, mem_outputsOf.mp hbS]; rfl)
  have hab : a ≠ b := fun h => by
    subst h; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  have hJw : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmo⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨m, hge4 m (by rw [hmo]; exact wireUsesGuess_natAdd c j),
      (fun h => by rw [h, hoa] at hmo; cases hmo),
      (fun h => by rw [h, hob] at hmo; cases hmo), W.digit_of_output hmo⟩
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  obtain ⟨hα₀, h0⟩ := gate0_extra_wire hobs ha
    (fun j hj => let ⟨m, _, hma, _, hmw⟩ := hJw j hj; ⟨m, hma, hmw⟩) isXor₀ i₀ α₀
    (fun w => by
      rw [← W.tr_gate_of_output hoa w, InvWitness.tr, htr₀, InvWitness.env,
        inputWires_obs_bit, inputWires_guess_bit])
  obtain ⟨G₁, hshape⟩ :=
    gate1_mixed_decomp c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  obtain ⟨α₁, hα₁, h1⟩ := gate1_extra_wire hobs W hb hab hoa hob
    (fun j hj => let ⟨m, _, _, hmb, hmw⟩ := hJw j hj; ⟨m, hmb, hmw⟩) G₁ hshape
  have hJcard : (guessInIndices c).card = (outputsOf c .guess).card :=
    guessInIndices_card_eq c hinj hGguess
  rcases digitBits_allOnes_forcing rs (outputsOf c .guess).card (guessInIndices c) hprod hJcard with
      hD | hF
  · have heq := eq_of_two_notMem_of_card_le hα₀ hα₁ (by omega)
    subst heq
    exact obs_extra_wire_pair_impossible hobs ha hb hab h0 h1
  · obtain ⟨w, hhigh, hi₀⟩ := obs_exists_highOnes_clear hobs i₀
    have hJtrue : ∀ j ∈ guessInIndices c, W.digit w j = true := fun j hj => by
      obtain ⟨m, hm4, _, _, hmw⟩ := hJw j hj
      rw [hmw w, hhigh m hm4]
    have hU0 : W.digit w α₀ = false := hF (W.guess w) hJtrue α₀ hα₀
    rw [h0 w, hhigh a ha, hi₀] at hU0
    simp at hU0

public theorem example_1_0 :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) := by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 0) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps (decorationObs 1 0) := decorationSeed_empirical_props
  obtain ⟨hinj, hreg⟩ := classify_circuit hobs hprod_le hsize hinv
  cases hreg with
  | covered hprod hcount hobsHigh =>
    exact covered_impossible hobs hsize hinv hinj hprod hcount hobsHigh
  | oneSlack hprod hobsSet hmixCard =>
    exact oneSlack_impossible hobs hsize hinv hinj hprod hobsSet hmixCard
