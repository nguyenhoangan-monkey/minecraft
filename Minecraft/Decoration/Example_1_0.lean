module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
import Batteries.Data.BitVec.Lemmas
import Init.Data.Vector.Lemmas

open Cslib.Circuits

/-!
# `example_1_0`

The main theorem `example_1_0` (`¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)`) is
proved at the bottom of this file, organized into four decoupled layers:

1. **Pure `BitVec` / `Bool` / `Fin` / mixed-radix layer** — bit-level facts,
   GF(2) masks, `Gate1Arg`/`Gate1Pair` shapes, and mixed-radix encoding bounds
   (`digitWidth_of_prod_eq_two_pow`, `digitBits_allOnes_forcing`).
2. **Pure `DecObsProps` layer** — the 64-seed empirical certificate for
   `decorationObs 1 0` (`decorationSeed_empirical_props`) and its abstract
   observation-exclusion consequences.
3. **Pure circuit / wire layer** — support partitions, `InvWitness`, GF(2) gate
   decompositions, small-cone shapes, and structural wire classifications.
4. **Regime-impossibility orchestrators & `example_1_0`** — obs-only gate
   bounds, the card-58 and all-3-mixed-gates regimes, and the main theorem.

(`concreteUFast_gf2Fast` is `public` in `Minecraft.Computability.Unranker` and
reused directly, and `gf2InnerProduct` / `gf2Dot_*` are reused from
`Minecraft.Computability.CircuitIR`.)
-/

/-! ## Layer 1: Pure `BitVec` / `Bool` / `Fin` / mixed-radix lemmas -/

/-- Binary GF(2) gate operation: `xor` when `isXor = true`, `and` otherwise. -/
def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

@[simp] lemma boolBin_true (x y : Bool) : boolBin true x y = (x ^^ y) := rfl
@[simp] lemma boolBin_false (x y : Bool) : boolBin false x y = (x && y) := rfl

/-- `xor` and `and` do not depend on the order of their arguments. -/
lemma boolBin_comm (isXor x y : Bool) : boolBin isXor x y = boolBin isXor y x := by
  cases isXor <;> simp [Bool.xor_comm, Bool.and_comm]

/-- From a vanishing XOR of three bits, the first bit is the XOR of the other two. -/
lemma bool_eq_xor_of_xor3_false {a b c : Bool}
    (h : ((a ^^ b) ^^ c) = false) : a = (b ^^ c) := by
  revert a b c; decide

lemma bool_xor_eq_right {a b c : Bool} (h : a = (b ^^ c)) : c = (a ^^ b) := by
  revert a b c h; decide

lemma bool_xor_eq_left {a b c : Bool} (h : a = (b ^^ c)) : b = (a ^^ c) := by
  revert a b c h; decide

lemma bool_xor_eq_xor_iff {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) :
    (b ^^ d) = (a ^^ c) := by
  revert a b c d h; decide

lemma bool_xor_cancel_left {a b c : Bool} (h : (a ^^ b) = (a ^^ c)) : b = c := by
  revert a b c h; decide

lemma bool_xor_swap_mid {a b c d : Bool} (h : a = ((b ^^ c) ^^ d)) :
    (b ^^ d) = (a ^^ c) := by
  revert a b c d h; decide

/-- A number smaller than `2^e` has every bit at position `≥ e` clear. -/
lemma ofNat_getLsbD_false_of_lt_two_pow {w n k e : ℕ} (hn : n < 2 ^ e) (hk : e ≤ k) :
    (BitVec.ofNat w n).getLsbD k = false := by
  rw [BitVec.getLsbD_ofNat,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two hk)),
    Bool.and_false]

/-- Adding a number smaller than `2^e` to `2^e` leaves bit `e` set (within width `w`). -/
lemma ofNat_two_pow_add_getLsbD_true {w n e : ℕ} (he : e < w) (hn : n < 2 ^ e) :
    (BitVec.ofNat w (2 ^ e + n)).getLsbD e = true := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hn]
  simp [he]

/-- Complementing a small number sets every bit at position `≥ e` (within width `w`). -/
lemma allOnes_xor_ofNat_getLsbD_true {w n k e : ℕ} (hk : k < w) (hn : n < 2 ^ e) (he : e ≤ k) :
    (BitVec.allOnes w ^^^ BitVec.ofNat w n).getLsbD k = true := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes,
    ofNat_getLsbD_false_of_lt_two_pow hn he, decide_eq_true hk, Bool.xor_false]

/-- A set bit of the complement is a clear bit of the original word. -/
lemma getLsbD_eq_false_of_not {w : ℕ} {v : BitVec w} {i : Fin w}
    (hf : (~~~v).getLsbD i.val = true) :
    v.getLsbD i.val = false := by
  rw [BitVec.getLsbD_not, decide_eq_true i.isLt, Bool.true_and] at hf
  cases hv : v.getLsbD i.val
  · rfl
  · rw [hv] at hf
    exact Bool.noConfusion hf

/-- Bit `k` of `2^k` is set. -/
lemma twoPow_getLsbD_self {w : ℕ} (k : Fin w) :
    (BitVec.twoPow w k.val).getLsbD k.val = true := by
  rw [BitVec.getLsbD_twoPow]
  simp [k.isLt]

/-- Bit `m ≠ k` of `2^k` is clear. -/
lemma twoPow_getLsbD_ne {w : ℕ} (k m : Fin w) (h : m ≠ k) :
    (BitVec.twoPow w k.val).getLsbD m.val = false := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.val_ne_of_ne h.symm]

/-- A seed bit `w_b` cannot equal `w_m ∧ Y w` for `m ≠ b` (test at `2^b`). -/
lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  rw [twoPow_getLsbD_self b, twoPow_getLsbD_ne b m hmb, Bool.false_and] at h'
  exact Bool.noConfusion h'

/-- A seed bit `w_b` cannot equal `w_m ⊕ w_n` when neither `m` nor `n` is `b` (test at `2^b`). -/
lemma highBit_ne_xor_other_bits {w : ℕ} {b m n : Fin w} (hmb : m ≠ b) (hnb : n ≠ b) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val ^^ x.getLsbD n.val) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  rw [twoPow_getLsbD_self b, twoPow_getLsbD_ne b m hmb, twoPow_getLsbD_ne b n hnb,
    Bool.xor_false] at h'
  exact Bool.noConfusion h'

/-- Membership in `{0,1,2,3}` is the same as having value `< 4`. -/
lemma mem_fin64_lt4_iff (k : Fin 64) :
    k ∈ ({0, 1, 2, 3} : Finset (Fin 64)) ↔ k.val < 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Membership in `{0,1,2,3,4}` is the same as having value `< 5`. -/
lemma mem_fin64_lt5_iff (k : Fin 64) :
    k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ↔ k.val < 5 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

lemma card_fin64_lt4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by
  decide

lemma card_fin64_lt5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by
  decide

lemma ge_four_of_notMem_lt4 {k : Fin 64} (hk : k ∉ ({0, 1, 2, 3} : Finset (Fin 64))) :
    4 ≤ k.val :=
  Nat.le_of_not_lt (mt (mem_fin64_lt4_iff k).mpr hk)

lemma ge_five_of_notMem_lt5 {k : Fin 64} (hk : k ∉ ({0, 1, 2, 3, 4} : Finset (Fin 64))) :
    5 ≤ k.val :=
  Nat.le_of_not_lt (mt (mem_fin64_lt5_iff k).mpr hk)

/-- When a subset `J ⊆ Fin D` leaves at most one element outside, any two
elements outside `J` must coincide. -/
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

/--
The GF(2) mask whose bits are the indices listed in `L`. Duplicate indices
cancel, so the Hamming weight is at most `L.length`.
-/
def obsMask (L : List (Fin 64)) : u64 :=
  L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64

lemma obsMask_nil : obsMask [] = 0#64 := rfl

lemma obsMask_cons (i : Fin 64) (L : List (Fin 64)) :
    obsMask (i :: L) = BitVec.twoPow 64 i.val ^^^ obsMask L := rfl

/-- Inner product against `obsMask L` recovers the XOR of the listed bits. -/
lemma gf2Dot_obsMask (L : List (Fin 64)) (b : Bool) (v : u64) :
    (gf2InnerProduct (obsMask L) v ^^ b) =
      L.foldr (fun i acc => v.getLsbD i.val ^^ acc) b := by
  induction L with
  | nil => rw [obsMask_nil, gf2Dot_zero]; simp
  | cons i L ih =>
    rw [obsMask_cons, gf2Dot_xor, gf2Dot_unit, Bool.xor_assoc, ih, List.foldr_cons]

/-- The mask of a list has Hamming weight at most the list length. -/
lemma obsMask_weight_le (L : List (Fin 64)) :
    (Finset.univ.filter (fun t : Fin 64 => (obsMask L).getLsbD t.val = true)).card ≤
      L.length := by
  induction L with
  | nil =>
    rw [obsMask_nil]
    simp
  | cons i L ih =>
    calc _ ≤ (insert i (Finset.univ.filter (fun t : Fin 64 =>
            (obsMask L).getLsbD t.val = true))).card := by
          apply Finset.card_le_card
          intro t ht
          rw [Finset.mem_filter, obsMask_cons, BitVec.getLsbD_xor] at ht
          rw [Finset.mem_insert, Finset.mem_filter]
          by_cases hti : i = t
          · exact Or.inl hti.symm
          · right
            refine ⟨Finset.mem_univ t, ?_⟩
            have h2 : (BitVec.twoPow 64 i.val).getLsbD t.val = false :=
              twoPow_getLsbD_ne i t (Ne.symm hti)
            rw [h2, Bool.false_xor] at ht
            exact ht.2
      _ ≤ _ := (Finset.card_insert_le _ _).trans (by simp only [List.length_cons]; omega)

/-- An argument wire to gate 1: either gate 0, an observation input, or a guess input. -/
inductive Gate1Arg (D : ℕ) where
  | gate0
  | obs (i : Fin 64)
  | guess (j : Fin D)

/-- Evaluate a `Gate1Arg` given gate-0's value, the observation map, and guess bits. -/
def Gate1Arg.eval {D : ℕ} (g0 : u64 → Bool) (obs : u64 → u64) (U : u64 → Fin D → Bool)
    (w : u64) : Gate1Arg D → Bool
  | .gate0 => g0 w
  | .obs i => (obs w).getLsbD i.val
  | .guess j => U w j

def Gate1Arg.mayUseObs {D : ℕ} : Gate1Arg D → Prop
  | .gate0 | .obs _ => True
  | .guess _ => False

def Gate1Arg.mayUseGuess {D : ℕ} : Gate1Arg D → Prop
  | .gate0 | .guess _ => True
  | .obs _ => False

/-- Pair of arguments for a mixed gate 1: at least one can see an observation and
at least one can see a guess. -/
structure Gate1Pair (D : ℕ) where
  arg0 : Gate1Arg D
  arg1 : Gate1Arg D
  obsUse : arg0.mayUseObs ∨ arg1.mayUseObs
  guessUse : arg0.mayUseGuess ∨ arg1.mayUseGuess

/--
A mixed gate-1 pair is, up to swapping the two arguments, one of four shapes:
gate 0 with gate 0, gate 0 with an observation bit, gate 0 with a guess bit, or
an observation bit with a guess bit. The two `obs`/`obs` and `guess`/`guess`
pairs are impossible: the first uses no guess wire, and the second uses no
observation wire.
-/
lemma Gate1Pair.cases_symm {D : ℕ} (P : Gate1Pair D) {motive : Prop}
    (gg : P.arg0 = .gate0 → P.arg1 = .gate0 → motive)
    (go : ∀ i, (P.arg0 = .gate0 ∧ P.arg1 = .obs i) ∨
               (P.arg0 = .obs i ∧ P.arg1 = .gate0) → motive)
    (gj : ∀ j, (P.arg0 = .gate0 ∧ P.arg1 = .guess j) ∨
               (P.arg0 = .guess j ∧ P.arg1 = .gate0) → motive)
    (oj : ∀ i j, (P.arg0 = .obs i ∧ P.arg1 = .guess j) ∨
                 (P.arg0 = .guess j ∧ P.arg1 = .obs i) → motive) : motive := by
  have hO := P.obsUse; have hG := P.guessUse
  cases h0 : P.arg0 <;> cases h1 : P.arg1
  · exact gg h0 h1
  · exact go _ (Or.inl ⟨h0, h1⟩)
  · exact gj _ (Or.inl ⟨h0, h1⟩)
  · exact go _ (Or.inr ⟨h0, h1⟩)
  · rw [h0, h1] at hG; rcases hG with h | h <;> exact h.elim
  · exact oj _ _ (Or.inl ⟨h0, h1⟩)
  · exact gj _ (Or.inr ⟨h0, h1⟩)
  · exact oj _ _ (Or.inr ⟨h0, h1⟩)
  · rw [h0, h1] at hO; rcases hO with h | h <;> exact h.elim

/--
If a product of two naturals is a power of two, each factor is a power of two
and the exponents add. This is the unique factorization of `2 ^ M`.
-/
lemma two_pow_factor_of_mul_eq {r P M : ℕ} (h : r * P = 2 ^ M) :
    ∃ a b : ℕ, r = 2 ^ a ∧ P = 2 ^ b ∧ a + b = M := by
  obtain ⟨a, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h)
  obtain ⟨b, -, hP⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h)
  refine ⟨a, b, hr, hP, ?_⟩
  apply Nat.pow_right_injective (le_refl 2)
  simp only [pow_add, ← hr, ← hP, h]

/--
If the mixed-radix bases multiply to `2^M`, the encoding uses exactly `M` bits:
each base is itself a power of two, and `Nat.clog 2 (2^a) = a`.
-/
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

/--
A natural with `k` one-bits among its low `c` bits is at least `2 ^ k − 1`,
so `2 ^ k ≤ (d % 2 ^ c) + 1`. The bound is proved by peeling the highest of
those `c` bits.
-/
lemma two_pow_card_testBit_le (c d : ℕ) :
    2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤
      d % 2 ^ c + 1 := by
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
      omega

/--
If `d < r` and `k` is the number of one-bits of `d` among its low `clog 2 r`
bits, then `2 ^ k ≤ r`. If moreover `k < clog 2 r`, the inequality is strict:
a missing bit forces `2 ^ k < r` by the defining property of `clog`.
-/
lemma digit_two_pow_card_testBit_bound (r d : ℕ) (hd : d < r) :
    2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card ≤ r ∧
      ((Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < Nat.clog 2 r →
        2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
          < r) := by
  refine ⟨?_, fun hk => (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hk⟩
  have h1 := two_pow_card_testBit_le (Nat.clog 2 r) d
  have h2 : d % 2 ^ (Nat.clog 2 r) ≤ d := Nat.mod_le _ _
  omega

/--
The one-bits of a mixed-radix encoding split into the head digit's bits and
the tail encoding's bits. This is the counting form of
`digitBits_cons_castAdd` / `digitBits_cons_natAdd`.
-/
lemma digitBits_trueBits_card_cons (r : ℕ) (rs : List ℕ) (g : Fin (r :: rs).prod) :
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

/--
Let `s` be the number of `true` bits of `digitBits rs g`. Then `2 ^ s ≤ rs.prod`,
and the inequality is strict whenever some encoded bit is `false`. Each digit
`d < r` with `k` one-bits contributes a factor `2 ^ k ≤ r`, and a zero bit in
any digit makes that factor strict.
-/
lemma digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod) :
    2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
        ≤ rs.prod ∧
      ((Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          < digitWidth rs →
        2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
          < rs.prod) := by
  induction rs with
  | nil =>
    have h0 : (Finset.univ.filter
        (fun e : Fin (digitWidth []) => digitBits [] g e = true)).card = 0 :=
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
    rcases Nat.lt_or_ge
        (Finset.univ.filter
          (fun i : Fin (Nat.clog 2 r) => (g.val / rs.prod).testBit i.val = true)).card
        (Nat.clog 2 r) with h | h
    · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
    · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr

/--
If `|J| = M` and `rs.prod ≤ 2^{M+1}`, then either the encoding is at most `M+1`
bits wide, or any guess that sets every bit of `J` must leave every bit outside
`J` clear. A guess with `M+1` or more one-bits would force `rs.prod ≥ 2^{M+1}`,
and equality with width `≥ M+2` is impossible because a missing encoded bit
makes the support bound strict.
-/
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
    set S := Finset.univ.filter (fun x : Fin (digitWidth rs) => digitBits rs g x = true)
    have hsub : insert e J ⊆ S := by
      rw [Finset.insert_subset_iff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit'⟩, fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg j hj⟩⟩
    have hcardS : M + 1 ≤ S.card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem he, hcard] at this
      exact this
    rcases Nat.lt_or_ge (M + 1) S.card with h | h
    · have hp : 2 ^ (M + 2) ≤ 2 ^ S.card := Nat.pow_le_pow_right Nat.zero_lt_two h
      have hp2 : 2 ^ (M + 1) < 2 ^ (M + 2) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      omega
    · have heq : S.card = M + 1 := by omega
      have := h2 (by omega)
      rw [heq] at this
      omega

/-! ## Layer 2: Pure `DecObsProps` layer & empirical certificate -/

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

/-- On the 64 test seeds, bits `≥ 5` record whether the seed is in the upper half. -/
lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
  unfold seed64
  split_ifs with h
  · rw [ofNat_getLsbD_false_of_lt_two_pow (e := 5) (by omega) hk5,
      decide_eq_false (by omega)]
  · rw [allOnes_xor_ofNat_getLsbD_true hk (e := 5) (by omega) hk5,
      decide_eq_true (by omega)]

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

/-- Precomputed outputs `decorationSeed (seed64 r) 1 0` for `r = 0, ..., 63`. -/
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

/-- Explicit 64×64 GF(2) inverse rows for pivot columns `[0..61, 63, 64]` of `[obsTable, 1, v_hi]`. -/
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

/-- Dual-basis coordinates of non-pivot column 62 (popcount 28; total nullspace weight 29). -/
def u62Cert : u64 := 0x213b40f2cde1868a#64

/-- Dual-basis coordinates of non-pivot column 65 (popcount 36; total weight 37; XOR with `u62Cert` is `0xdcc0f2f3ca38c9b6#64`, popcount 34, total weight 36). -/
def u65Cert : u64 := 0xfdfbb20107d94f3c#64

/-- The column `v_hi` of the test matrix: bit `r` is set exactly when `32 ≤ r`. -/
def obsVHi : u64 := 0xffffffff00000000#64

/-- What the dual row `dualRows[j]` extracts from the 64 table columns: the unit
vector of the pivot column `j` (for `j < 62`), of column `63` (for `j = 62`),
and nothing for `j = 63`, whose pivot is the all-ones column. -/
def obsDualPiv (j : Fin 64) : u64 :=
  if j.val < 62 then BitVec.twoPow 64 j.val
  else if j.val = 62 then BitVec.twoPow 64 63 else 0#64

/--
XOR of the remaining table rows selected by `d`, walking `xs` from index `r`.
A tail-recursive pass over `obsTable.toList` avoids the quadratic cost of
indexing a `Vector` from the front at every row.
-/
def obsRowCombAux (d : u64) : ℕ → List u64 → u64 → u64
  | _, [], acc => acc
  | r, x :: xs, acc =>
    obsRowCombAux d (r + 1) xs (acc ^^^ if d.getLsbD r then x else 0#64)

/-! ## The 64 concrete evaluations, in batches of 16 seeds -/

/-- The seed index `base + r` of a 16-wide batch. -/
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

/-- The only place `decorationSeed` is evaluated: each of the 64 test seeds
matches the corresponding `obsTable` entry. -/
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

lemma seed64_of_lt32 (r : Fin 64) (hr : r.val < 32) :
    BitVec.ofNat 64 r.val = seed64 r := by
  simp [seed64, hr]

lemma seed64_of_ge32 (r : Fin 64) (hr : 32 ≤ r.val) :
    BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32) = seed64 r := by
  simp [seed64, show ¬ r.val < 32 by omega]

/-! ## Low five bits, from the 2-adic mask identity at `k = 0` -/

/-- At chunk `(1, 0)` the mask is `16`, so bits `0..4` of
`decorationSeed w 1 0 ^^^ 16` equal those of `w`. -/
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

/-! ## Finite table facts, checked on `obsTable` -/

/--
OR the rows of `xs` that satisfy `p`, after transforming each selected row by
`f`. A set bit of the result is a bit witnessed by some selected row, so one
pass over the table replaces a nested `∀ i, ∃ r` search.
-/
def orMaskList (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) : ℕ → List u64 → u64
  | _, [] => 0#64
  | r, x :: xs =>
    if p r x then f r x ||| orMaskList p f (r + 1) xs else orMaskList p f (r + 1) xs

lemma exists_of_getLsbD_orMaskList (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64)
    (i : ℕ) (r : ℕ) (xs : List u64)
    (h : (orMaskList p f r xs).getLsbD i = true) :
    ∃ (k : ℕ) (x : u64), xs[k]? = some x ∧ p (r + k) x = true ∧
      (f (r + k) x).getLsbD i = true := by
  induction xs generalizing r with
  | nil => simp [orMaskList] at h
  | cons x xs ih =>
    cases hp : p r x
    · simp only [orMaskList, hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k, y, hget, hp', hf'⟩ := ih (r + 1) h
      refine ⟨k + 1, y, by simpa using hget, ?_, ?_⟩
      · rw [show r + (k + 1) = r + 1 + k by omega]
        exact hp'
      · rw [show r + (k + 1) = r + 1 + k by omega]
        exact hf'
    · simp only [orMaskList, hp, ↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true] at h
      rcases h with hx | hrest
      · exact ⟨0, x, by simp, by simpa using hp, by simpa using hx⟩
      · obtain ⟨k, y, hget, hp', hf'⟩ := ih (r + 1) hrest
        refine ⟨k + 1, y, by simpa using hget, ?_, ?_⟩
        · rw [show r + (k + 1) = r + 1 + k by omega]
          exact hp'
        · rw [show r + (k + 1) = r + 1 + k by omega]
          exact hf'

lemma obsTable_toList_length : obsTable.toList.length = 64 :=
  Vector.length_toList

lemma obsTable_toList_getElem? (k : Fin 64) :
    obsTable.toList[k.val]? = some obsTable[k] := by
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact k.isLt),
      Vector.getElem_toList]
  rfl

/-- The first 32 table rows, enough to witness every pair of bits on `B0`. -/
def obsTableLo32 : List u64 := obsTable.toList.take 32

lemma obsTableLo32_length : obsTableLo32.length = 32 := by
  rw [obsTableLo32, List.length_take, obsTable_toList_length]
  decide

lemma obsTableLo32_getElem? (k : ℕ) (hk : k < 32) :
    obsTableLo32[k]? =
      some obsTable[(⟨k, Nat.lt_of_lt_of_le hk (by decide : (32 : ℕ) ≤ 64)⟩ : Fin 64)] := by
  rw [obsTableLo32, List.getElem?_take]
  simp only [hk, ↓reduceIte]
  exact obsTable_toList_getElem? ⟨k, Nat.lt_of_lt_of_le hk (by decide)⟩

lemma exists_of_orMask_eq_allOnes (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64)
    (h : orMaskList p f 0 obsTable.toList = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r.val obsTable[r] = true ∧
      (f r.val obsTable[r]).getLsbD i.val = true := by
  have hi : (orMaskList p f 0 obsTable.toList).getLsbD i.val = true := by
    rw [h, BitVec.getLsbD_allOnes]
    simp [i.isLt]
  obtain ⟨k, x, hget, hp, hf⟩ := exists_of_getLsbD_orMaskList p f i.val 0 obsTable.toList hi
  have hk64 : k < 64 := by
    by_contra hge
    have hnone : obsTable.toList[k]? = none :=
      List.getElem?_eq_none (by rw [obsTable_toList_length]; omega)
    rw [hnone] at hget
    cases hget
  have hx : x = obsTable[(⟨k, hk64⟩ : Fin 64)] :=
    Option.some.inj (hget.symm.trans (obsTable_toList_getElem? ⟨k, hk64⟩))
  subst hx
  exact ⟨⟨k, hk64⟩, by simpa using hp, by simpa using hf⟩

lemma seed64_getLsbD_4 :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := by
  decide +kernel

lemma obsTable_mask_not_imp_hi :
    ∀ l : Fin 64,
      orMaskList (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r)) (fun _ x => ~~~x)
        0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

lemma obsTable_mask_not_imp_w4 :
    ∀ l : Fin 64,
      orMaskList (fun r x => x.getLsbD l.val ^^ decide (16 ≤ r ∧ r < 48)) (fun _ x => ~~~x)
        0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

lemma obsTable_mask_and_B0 :
    ∀ i : Fin 64,
      orMaskList (fun _ x => x.getLsbD i.val) (fun _ x => x)
        0 obsTableLo32 = BitVec.allOnes 64 := by
  decide +kernel

/-- Rows `0..15` together set every output bit. -/
lemma obsTable_mask_B0_16 :
    orMaskList (fun r _ => decide (r < 16)) (fun _ x => x)
      0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

/-- Complements of rows `32..47` together set every output bit. -/
lemma obsTable_mask_not_B1_16 :
    orMaskList (fun r _ => decide (32 ≤ r ∧ r < 48)) (fun _ x => ~~~x)
      0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

/-- Complements of rows `16..31` together set every output bit. -/
lemma obsTable_mask_not_B0_hi16 :
    orMaskList (fun r _ => decide (16 ≤ r ∧ r < 32)) (fun _ x => ~~~x)
      0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

/--
On rows `0..31`, bit 4 of `seed64` is false below 16 and true from 16 onward,
so OR-ing the row or its complement witnesses every output bit disagreeing
with bit 4.
-/
lemma obsTable_mask_ne_w4_B0 :
    orMaskList (fun r _ => decide (r < 32))
      (fun r x => if 16 ≤ r then ~~~x else x)
      0 obsTable.toList = BitVec.allOnes 64 := by
  decide +kernel

lemma obsTable_not_zero_B0_16 :
    ∀ i : Fin 64, ∃ r : Fin 64, r.val < 16 ∧ (obsTable[r]).getLsbD i.val = true := by
  intro i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ obsTable_mask_B0_16 i
  exact ⟨r, of_decide_eq_true hp, hf⟩

lemma obsTable_not_one_B1_16 :
    ∀ i : Fin 64, ∃ r : Fin 64, 32 ≤ r.val ∧ r.val < 48 ∧
      (obsTable[r]).getLsbD i.val = false := by
  intro i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ obsTable_mask_not_B1_16 i
  simp only [decide_eq_true_eq] at hp
  exact ⟨r, hp.1, hp.2, getLsbD_eq_false_of_not hf⟩

lemma obsTable_not_one_B0_hi16 :
    ∀ i : Fin 64, ∃ r : Fin 64, 16 ≤ r.val ∧ r.val < 32 ∧
      (obsTable[r]).getLsbD i.val = false := by
  intro i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ obsTable_mask_not_B0_hi16 i
  simp only [decide_eq_true_eq] at hp
  exact ⟨r, hp.1, hp.2, getLsbD_eq_false_of_not hf⟩

lemma obsTable_ne_w4_B0 :
    ∀ i : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
      (obsTable[r]).getLsbD i.val ≠ (seed64 r).getLsbD 4 := by
  intro i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ obsTable_mask_ne_w4_B0 i
  have hr : r.val < 32 := of_decide_eq_true hp
  refine ⟨r, hr, ?_⟩
  rw [seed64_getLsbD_4 r]
  by_cases h16 : 16 ≤ r.val
  · rw [ite_eq_left h16] at hf
    rw [getLsbD_eq_false_of_not hf, decide_eq_true ⟨h16, by omega⟩]
    exact Bool.false_ne_true
  · rw [ite_eq_right h16] at hf
    rw [hf, decide_eq_false (fun h => h16 h.1)]
    exact Bool.false_ne_true.symm

lemma obsTable_pair_not_imp_hi :
    ∀ l i : Fin 64, ∃ r : Fin 64,
      ((obsTable[r]).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
        (obsTable[r]).getLsbD i.val = false := by
  intro l i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ (obsTable_mask_not_imp_hi l) i
  refine ⟨r, hp, getLsbD_eq_false_of_not hf⟩

lemma obsTable_pair_not_imp_w4 :
    ∀ l i : Fin 64, ∃ r : Fin 64,
      ((obsTable[r]).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
        (obsTable[r]).getLsbD i.val = false := by
  intro l i
  obtain ⟨r, hp, hf⟩ := exists_of_orMask_eq_allOnes _ _ (obsTable_mask_not_imp_w4 l) i
  refine ⟨r, ?_, getLsbD_eq_false_of_not hf⟩
  rwa [seed64_getLsbD_4 r]

lemma exists_of_orMaskLo32_eq_allOnes (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64)
    (h : orMaskList p f 0 obsTableLo32 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, r.val < 32 ∧ p r.val obsTable[r] = true ∧
      (f r.val obsTable[r]).getLsbD i.val = true := by
  have hi : (orMaskList p f 0 obsTableLo32).getLsbD i.val = true := by
    rw [h, BitVec.getLsbD_allOnes]
    simp [i.isLt]
  obtain ⟨k, x, hget, hp, hf⟩ := exists_of_getLsbD_orMaskList p f i.val 0 obsTableLo32 hi
  have hk32 : k < 32 := by
    by_contra hge
    have hnone : obsTableLo32[k]? = none :=
      List.getElem?_eq_none (by rw [obsTableLo32_length]; omega)
    rw [hnone] at hget
    cases hget
  have hk64 : k < 64 := Nat.lt_of_lt_of_le hk32 (by decide)
  have hx : x = obsTable[(⟨k, hk64⟩ : Fin 64)] :=
    Option.some.inj (hget.symm.trans (obsTableLo32_getElem? k hk32))
  subst hx
  exact ⟨⟨k, hk64⟩, hk32, by simpa using hp, by simpa using hf⟩

lemma obsTable_pair_and_not_zero_B0 :
    ∀ i j : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
      (obsTable[r]).getLsbD i.val = true ∧ (obsTable[r]).getLsbD j.val = true := by
  intro i j
  obtain ⟨r, hr, hp, hf⟩ :=
    exists_of_orMaskLo32_eq_allOnes _ _ (obsTable_mask_and_B0 i) j
  exact ⟨r, hr, hp, hf⟩

/-! ## Partial GF(2) inner products, for the row-combination swap

`gf2InnerProduct` is the full 64-bit product. The swap below peels one table
row at a time, so it needs the same linearity on a prefix of length `k`.
-/
lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := by
  decide +kernel

lemma obs_gf2Dot_ite_right (m a : u64) (b : Bool) :
    gf2InnerProduct m (if b then a else 0#64) = (b && gf2InnerProduct m a) := by
  cases b
  · simp [gf2Dot_zero_right]
  · simp

/-! ## Dual-basis certificate -/

lemma obsDual_rowComb :
    ∀ j : Fin 64, obsRowCombAux dualRows[j] 0 obsTable.toList 0#64 =
      obsDualPiv j ^^^ (if u62Cert.getLsbD j.val then BitVec.twoPow 64 62 else 0#64) := by
  decide +kernel

lemma obsDual_allOnes :
    ∀ j : Fin 64, gf2InnerProduct dualRows[j] (BitVec.allOnes 64) = decide (j.val = 63) := by
  decide +kernel

lemma obsDual_vHi :
    ∀ j : Fin 64, gf2InnerProduct dualRows[j] obsVHi = u65Cert.getLsbD j.val := by
  decide +kernel

lemma obsDualPiv_62 : obsDualPiv 62 = BitVec.twoPow 64 63 := rfl

lemma obsDualPiv_63 : obsDualPiv 63 = 0#64 := rfl

/--
A 7-element witness of bits `< 62` that are set in `v` already shows that `v`
has weight at least 7 on those bits.
-/
lemma weight_lo62_of_witness (v : u64) (t : Finset (Fin 64)) (hcard : t.card = 7)
    (h : ∀ x ∈ t, x.val < 62 ∧ v.getLsbD x.val = true) :
    7 ≤ (Finset.univ.filter (fun x : Fin 64 => x.val < 62 ∧ v.getLsbD x.val = true)).card :=
  hcard ▸ Finset.card_le_card fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x hx⟩

lemma u65Cert_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ u65Cert.getLsbD t.val = true)).card :=
  weight_lo62_of_witness u65Cert {(2 : Fin 64), 3, 4, 5, 8, 9, 10} (by decide) (by decide)

lemma u62Cert_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ u62Cert.getLsbD t.val = true)).card :=
  weight_lo62_of_witness u62Cert {(1 : Fin 64), 3, 7, 9, 10, 15, 16} (by decide) (by decide)

lemma u62_xor_u65_weight_lo62 :
    7 ≤ (Finset.univ.filter (fun t : Fin 64 =>
      t.val < 62 ∧ (u62Cert ^^^ u65Cert).getLsbD t.val = true)).card :=
  weight_lo62_of_witness (u62Cert ^^^ u65Cert) {(1 : Fin 64), 2, 4, 5, 7, 8, 11}
    (by decide) (by decide)

/-- Adding one selected row keeps the combined equation zero, because the new
term is `D · (E ⊕ c1 ⊕ chi · h) = D · 0`. -/
lemma obsLin_swap_step (A B C D E c1 chi h : Bool)
    (ih : (A ^^ (c1 && B) ^^ (chi && C)) = false)
    (hrow : (E ^^ c1 ^^ (chi && h)) = false) :
    ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
  revert A B C D E c1 chi h
  decide

/--
Peel the remaining table rows one at a time. The invariant `r + xs.length = 64`
says `xs` is the unread suffix of `obsTable`, so the head of `xs` is row `r`.
-/
lemma obsLin_swap_list (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (d : u64) :
    ∀ (r : ℕ) (xs : List u64) (acc : u64),
      r + xs.length = 64 →
      xs = obsTable.toList.drop r →
      (gf2InnerProduct mask acc ^^ (c1 && gf2DotAux r d (BitVec.allOnes 64)) ^^
        (chi && gf2DotAux r d obsVHi)) = false →
      (gf2InnerProduct mask (obsRowCombAux d r xs acc) ^^
        (c1 && gf2DotAux 64 d (BitVec.allOnes 64)) ^^
        (chi && gf2DotAux 64 d obsVHi)) = false := by
  intro r xs
  induction xs generalizing r with
  | nil =>
    intro acc hlen _ hacc
    have hr : r = 64 := hlen
    subst hr
    exact hacc
  | cons x xs ih =>
    intro acc hlen hdrop hacc
    have hr : r < 64 := by
      rw [List.length_cons] at hlen
      omega
    have hx : x = obsTable[(⟨r, hr⟩ : Fin 64)] := by
      have h0 : (x :: xs)[0]? = some x := rfl
      have hdrop0 : (obsTable.toList.drop r)[0]? = obsTable.toList[r]? := by
        rw [List.getElem?_drop, Nat.add_zero]
      rw [hdrop] at h0
      exact Option.some.inj
        (h0.symm.trans (hdrop0.trans (obsTable_toList_getElem? ⟨r, hr⟩)))
    have hdrop' : xs = obsTable.toList.drop (r + 1) := by
      have := congrArg List.tail hdrop
      rw [List.tail_drop] at this
      exact this
    have e2 : gf2DotAux (r + 1) d (BitVec.allOnes 64) =
        (gf2DotAux r d (BitVec.allOnes 64) ^^ (d.getLsbD r && true)) := by
      show (gf2DotAux r d (BitVec.allOnes 64) ^^
          (d.getLsbD r && (BitVec.allOnes 64).getLsbD r)) = _
      rw [BitVec.getLsbD_allOnes, decide_eq_true hr]
    have e3 : gf2DotAux (r + 1) d obsVHi =
        (gf2DotAux r d obsVHi ^^ (d.getLsbD r && decide (32 ≤ r))) := by
      show (gf2DotAux r d obsVHi ^^ (d.getLsbD r && obsVHi.getLsbD r)) = _
      rw [obsVHi_getLsbD ⟨r, hr⟩]
    have hacc' :
        (gf2InnerProduct mask (acc ^^^ if d.getLsbD r then x else 0#64) ^^
          (c1 && gf2DotAux (r + 1) d (BitVec.allOnes 64)) ^^
          (chi && gf2DotAux (r + 1) d obsVHi)) = false := by
      rw [e2, e3, gf2Dot_xor_right, obs_gf2Dot_ite_right, hx]
      exact obsLin_swap_step _ _ _ _ _ _ _ _ hacc (hrow ⟨r, hr⟩)
    have hlen' : r + 1 + xs.length = 64 := by
      rw [List.length_cons] at hlen
      omega
    exact ih (r + 1) (acc ^^^ if d.getLsbD r then x else 0#64) hlen' hdrop' hacc'

/-- XOR-ing the 64 row equations selected by `d` produces one equation on the
combined observation, the combined constant, and the combined `v_hi` bit. -/
lemma obsLin_swap (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (d : u64) :
    (gf2InnerProduct mask (obsRowCombAux d 0 obsTable.toList 0#64) ^^
      (c1 && gf2DotAux 64 d (BitVec.allOnes 64)) ^^
      (chi && gf2DotAux 64 d obsVHi)) = false :=
  obsLin_swap_list mask c1 chi hrow d 0 obsTable.toList 0#64
    (by rw [Nat.zero_add, obsTable_toList_length])
    List.drop_zero.symm
    (by simp only [gf2DotAux, gf2Dot_zero_right, Bool.and_false, Bool.xor_false])

/-- Dual-basis readout: coordinate `j` of any linear dependence is determined by
the two free bits `mask[62]` and `chi`. -/
lemma obsLin_key (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (j : Fin 64) :
    ((gf2InnerProduct mask (obsDualPiv j) ^^ (u62Cert.getLsbD j.val && mask.getLsbD 62)) ^^
      (c1 && decide (j.val = 63)) ^^ (chi && u65Cert.getLsbD j.val)) = false := by
  have hs := obsLin_swap mask c1 chi hrow dualRows[j]
  have hC2 : gf2DotAux 64 dualRows[j] (BitVec.allOnes 64) = decide (j.val = 63) :=
    obsDual_allOnes j
  have hC3 : gf2DotAux 64 dualRows[j] obsVHi = u65Cert.getLsbD j.val :=
    obsDual_vHi j
  rw [obsDual_rowComb j, hC2, hC3, gf2Dot_xor_right, obs_gf2Dot_ite_right,
    gf2Dot_unit_right mask ⟨62, by omega⟩] at hs
  simpa using hs

lemma obsLin_mask_lo (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false)
    (t : Fin 64) (ht : t.val < 62) :
    mask.getLsbD t.val =
      ((u62Cert.getLsbD t.val && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD t.val)) := by
  have hk := obsLin_key mask c1 chi hrow t
  simp only [obsDualPiv, ht, ↓reduceIte, gf2Dot_unit_right mask t,
    decide_eq_false (by omega : t.val ≠ 63), Bool.and_false, Bool.xor_false] at hk
  exact bool_eq_xor_of_xor3_false hk

lemma obsLin_mask_63 (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    mask.getLsbD 63 =
      ((u62Cert.getLsbD 62 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 62)) := by
  have hk := obsLin_key mask c1 chi hrow 62
  rw [obsDualPiv_62, gf2Dot_unit_right mask ⟨63, by decide⟩,
      (by decide : decide ((62 : Fin 64).val = 63) = false),
      Bool.and_false, Bool.xor_false] at hk
  exact bool_eq_xor_of_xor3_false hk

lemma obsLin_c1 (mask : u64) (c1 chi : Bool)
    (hrow : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    c1 = ((u62Cert.getLsbD 63 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 63)) := by
  have hk := obsLin_key mask c1 chi hrow 63
  rw [obsDualPiv_63, gf2Dot_zero_right, Bool.false_xor,
      (by decide : decide ((63 : Fin 64).val = 63) = true),
      Bool.and_true, Bool.xor_comm _ c1] at hk
  exact bool_eq_xor_of_xor3_false hk

/-- If `mask` agrees with a vector of weight at least 7 on bits `0..61`, then
`mask` itself has weight at least 7. -/
lemma obsLin_weight_of_lo62 (mask V : u64)
    (hV : 7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ V.getLsbD t.val = true)).card)
    (hm : ∀ t : Fin 64, t.val < 62 → mask.getLsbD t.val = V.getLsbD t.val) :
    7 ≤ (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card := by
  refine le_trans hV (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  rw [hm t ht.1]
  exact ht.2

/-- No nonzero combination of at most 6 of the 66 columns
`obs_0, …, obs_63, 1, v_hi` vanishes on the 64 test seeds. The three nonzero
nullspace weights are 29, 37, and 36. -/
lemma obsTable_lin_indep (mask : u64) (c1 chi : Bool)
    (hcard :
      (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
        c1.toNat + chi.toNat ≤ 6)
    (h : ∀ r : Fin 64,
      (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) :
    mask = 0 ∧ c1 = false ∧ chi = false := by
  have hlow := obsLin_mask_lo mask c1 chi h
  have h63 := obsLin_mask_63 mask c1 chi h
  have hc1 := obsLin_c1 mask c1 chi h
  cases h62 : mask.getLsbD 62 <;> cases chi
  · refine ⟨?_, ?_, rfl⟩
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [show (0 : u64) = 0#64 from rfl, BitVec.getLsbD_zero]
      by_cases hi62 : i < 62
      · rw [hlow ⟨i, hi⟩ hi62, h62, Bool.and_false, Bool.false_and, Bool.xor_false]
      · rcases (show i = 62 ∨ i = 63 by omega) with rfl | rfl
        · exact h62
        · rw [h63, h62, Bool.and_false, Bool.false_and, Bool.xor_false]
    · rw [hc1, h62, Bool.and_false, Bool.false_and, Bool.xor_false]
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask u65Cert u65Cert_weight_lo62 (fun t ht => by
      rw [hlow t ht, h62, Bool.and_false, Bool.true_and, Bool.false_xor])
    simp only [Bool.toNat_true] at hcard
    omega
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask u62Cert u62Cert_weight_lo62 (fun t ht => by
      rw [hlow t ht, h62, Bool.and_true, Bool.false_and, Bool.xor_false])
    simp only [Bool.toNat_false] at hcard
    omega
  · exfalso
    have h7 := obsLin_weight_of_lo62 mask (u62Cert ^^^ u65Cert) u62_xor_u65_weight_lo62
      (fun t ht => by
        rw [hlow t ht, h62, BitVec.getLsbD_xor, Bool.and_true, Bool.true_and])
    simp only [Bool.toNat_true] at hcard
    omega

/-! ## Assembly -/

/--
The 64 test seeds give the empirical observation properties: the low bits match
the seed, the dual rows certify linear independence of weight at most 6, and
each remaining table fact is an `orMaskList` all-ones check transported along
`obsTable_eq`.
-/
lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact decorationObs_low_lt4
  · exact decorationObs_low_eq4
  · intro mask c1 chi hcard h
    refine obsTable_lin_indep mask c1 chi hcard ?_
    intro r
    have := h r
    rw [obsTable_eq r] at this
    exact this
  · intro i
    obtain ⟨r, hr, hb⟩ := obsTable_not_zero_B0_16 i
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val = true
    rw [seed64_of_lt32 r (by omega), obsTable_eq]
    exact hb
  · intro i
    obtain ⟨r, h1, h2, hb⟩ := obsTable_not_one_B1_16 i
    refine ⟨⟨r.val - 32, by omega⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32))).getLsbD i.val
      = false
    rw [seed64_of_ge32 r h1, obsTable_eq]
    exact hb
  · intro i
    obtain ⟨r, h1, h2, hb⟩ := obsTable_not_one_B0_hi16 i
    refine ⟨⟨r.val - 16, by omega⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 (16 + (r.val - 16)))).getLsbD i.val = false
    rw [show 16 + (r.val - 16) = r.val by omega, seed64_of_lt32 r h2, obsTable_eq]
    exact hb
  · intro i
    obtain ⟨r, hr, hb⟩ := obsTable_ne_w4_B0 i
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val ≠
      (BitVec.ofNat 64 r.val).getLsbD 4
    rw [seed64_of_lt32 r hr, obsTable_eq]
    exact hb
  · intro l i
    simp only [obsTable_eq]
    exact obsTable_pair_not_imp_hi l i
  · intro l i
    simp only [obsTable_eq]
    exact obsTable_pair_not_imp_w4 l i
  · intro i j
    obtain ⟨r, hr, h1, h2⟩ := obsTable_pair_and_not_zero_B0 i j
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
      (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD j.val = true
    rw [seed64_of_lt32 r hr, obsTable_eq]
    exact ⟨h1, h2⟩

/-! ### Abstract `DecObsProps` consequences -/

/-- Every observation bit is set on some seed whose bits `≥ 4` are all clear. -/
lemma obs_exists_highZeros_set {obs : u64 → u64} (hobs : DecObsProps obs) (i : Fin 64) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
      (obs w).getLsbD i.val = true := by
  obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
  exact ⟨BitVec.ofNat 64 r.val,
    fun p hp => ofNat_getLsbD_false_of_lt_two_pow (e := 4) (lt_of_lt_of_le r.isLt (by decide)) hp,
    hr⟩

/-- Every observation bit is clear on some seed whose bits `≥ 4` are all set. -/
lemma obs_exists_highOnes_clear {obs : u64 → u64} (hobs : DecObsProps obs) (i : Fin 64) :
    ∃ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = true) ∧
      (obs w).getLsbD i.val = false := by
  obtain ⟨r, hr⟩ := hobs.not_one_B1_16 i
  exact ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val,
    fun p hp => allOnes_xor_ofNat_getLsbD_true p.isLt (e := 4)
      (lt_of_lt_of_le r.isLt (by decide)) hp,
    hr⟩

/--
An observation bit AND an arbitrary function cannot equal a seed bit `≥ 4`:
some seed with all high bits set clears the observation bit.
-/
lemma obs_and_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := obs_exists_highOnes_clear hobs i
  have hspec := h w
  rw [hi, hhigh x hx, Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

/-- An observation bit cannot equal any seed bit `≥ 4`. -/
lemma obs_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (i p : Fin 64) (hp : 4 ≤ p.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val := by
  intro h
  obtain ⟨w, hlow, hi⟩ := obs_exists_highZeros_set hobs i
  have h1 := h w
  rw [hi, hlow p hp] at h1
  exact Bool.noConfusion h1

/-- An observation bit cannot equal the XOR of a low seed bit (`< 4`) and a high
seed bit (`≥ 4`). -/
lemma obs_ne_xor_low_high {obs : u64 → u64} (hobs : DecObsProps obs)
    (i l h : Fin 64) (hl : l.val < 4) (hh : 4 ≤ h.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD l.val ^^ w.getLsbD h.val) := by
  intro H
  by_cases h4 : h.val = 4
  · obtain ⟨r, hr1, hr2⟩ := hobs.pair_not_imp_w4 l i
    have := H (seed64 r)
    rw [hr2, ← hobs.low_lt4 _ _ hl, h4, hr1] at this
    exact Bool.false_ne_true this
  · obtain ⟨r, hr1, hr2⟩ := hobs.pair_not_imp_hi l i
    have := H (seed64 r)
    rw [hr2, ← hobs.low_lt4 _ _ hl, seed64_getLsbD_hi r h.val (by omega) h.isLt, hr1] at this
    exact Bool.false_ne_true this

/-- An observation bit cannot equal `w_a ⊕ w_m` whenever at least one of `a, m`
is a high bit (`≥ 4`). -/
lemma obs_xor_ne_bits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val) :
    ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  intro H
  by_cases ha : 4 ≤ a.val
  · by_cases hm : 4 ≤ m.val
    · obtain ⟨w, hlow, hi⟩ := obs_exists_highZeros_set hobs i
      have h := H w
      rw [hi, hlow a ha, hlow m hm] at h
      exact Bool.noConfusion h
    · exact obs_ne_xor_low_high hobs i m a (by omega) ha (fun w => by rw [H w, Bool.xor_comm])
  · exact obs_ne_xor_low_high hobs i a m (by omega) (by omega) H

/--
The XOR of two observation bits cannot equal `w_4 ⊕ w_q` for `q ≥ 5`: adding
`o_4` produces a weight-≤5 GF(2) relation against `v_hi` and `1`.
-/
lemma obs_pair_xor_ne_w4_hi {obs : u64 → u64} (hobs : DecObsProps obs)
    (i₀ i₁ p q : Fin 64) (hp4 : p.val = 4) (hq5 : 5 ≤ q.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD p.val ^^ w.getLsbD q.val) := by
  intro hpq
  let i4 : Fin 64 := ⟨4, by decide⟩
  have hweight : (Finset.univ.filter (fun i : Fin 64 =>
      (obsMask [i₀, i₁, i4]).getLsbD i.val = true)).card ≤ 3 :=
    (obsMask_weight_le _).trans (by simp)
  have hrel : ∀ r : Fin 64,
      (gf2InnerProduct (obsMask [i₀, i₁, i4]) (obs (seed64 r)) ^^ true ^^
        (true && decide (32 ≤ r.val))) = false := by
    intro r
    have e1 := hpq (seed64 r)
    rw [hp4, seed64_getLsbD_hi r q.val hq5 q.isLt] at e1
    have e2 := hobs.low_eq4 (seed64 r)
    rw [gf2Dot_obsMask [i₀, i₁, i4] true]
    simp only [List.foldr_cons, List.foldr_nil]
    generalize (obs (seed64 r)).getLsbD i₀.val = A0 at *
    generalize (obs (seed64 r)).getLsbD i₁.val = A1 at *
    generalize (obs (seed64 r)).getLsbD i4.val = A4 at *
    generalize (seed64 r).getLsbD 4 = A at *
    generalize decide (32 ≤ r.val) = B at *
    revert e1 e2 A0 A1 A4 A B
    decide
  have := (hobs.lin_indep _ true true (by simp only [Bool.toNat_true]; omega) hrel).2.1
  exact absurd this (by decide)

/--
The XOR of two observation bits cannot equal the XOR of two distinct high seed
bits. Equal observation bits cancel, and a mixed pair has weight at most 3
against a linear form of weight 7.
-/
lemma obs_pair_xor_ne_highBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i₀ i₁ a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := by
  intro h
  by_cases hi : i₀ = i₁
  · subst hi
    have := h (BitVec.twoPow 64 a.val)
    rw [twoPow_getLsbD_self a, twoPow_getLsbD_ne a b (Ne.symm hab), Bool.xor_self] at this
    exact Bool.false_ne_true this
  by_cases ha4 : a.val = 4
  · exact obs_pair_xor_ne_w4_hi hobs i₀ i₁ a b ha4 (by omega) h
  by_cases hb4 : b.val = 4
  · exact obs_pair_xor_ne_w4_hi hobs i₀ i₁ b a hb4 (by omega) (fun w => by rw [h w, Bool.xor_comm])
  have hweight : (Finset.univ.filter (fun i : Fin 64 =>
      (obsMask [i₀, i₁]).getLsbD i.val = true)).card ≤ 2 :=
    (obsMask_weight_le _).trans (by simp)
  have hrel : ∀ r : Fin 64,
      (gf2InnerProduct (obsMask [i₀, i₁]) (obs (seed64 r)) ^^
        false ^^ (false && decide (32 ≤ r.val))) = false := by
    intro r
    rw [gf2Dot_obsMask [i₀, i₁] false]
    simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false, Bool.false_and]
    rw [h (seed64 r), seed64_getLsbD_hi r a.val (by omega) a.isLt,
      seed64_getLsbD_hi r b.val (by omega) b.isLt, Bool.xor_self]
  have hmask := (hobs.lin_indep _ false false (by simp only [Bool.toNat_false]; omega) hrel).1
  have := congrArg (fun x : u64 => x.getLsbD i₀.val) hmask
  simp only [obsMask, List.foldr_cons, List.foldr_nil, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
    twoPow_getLsbD_self i₀, twoPow_getLsbD_ne i₁ i₀ hi] at this
  have h0 : BitVec.getLsbD (0 : u64) i₀.val = false := BitVec.getLsbD_zero
  rw [h0, Bool.xor_false, Bool.xor_false] at this
  exact Bool.noConfusion this

/-- The AND of two observation bits cannot equal the XOR of two distinct high seed bits. -/
lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : DecObsProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  have h4hi : ∀ (h : Fin 64), 5 ≤ h.val →
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
        (w.getLsbD 4 ^^ w.getLsbD h.val) := by
    intro h hh H
    obtain ⟨r, hr⟩ := hobs.not_one_B0_hi16 i
    have hbit := H (BitVec.ofNat 64 (16 + r.val))
    have h4 : (BitVec.ofNat 64 (16 + r.val)).getLsbD 4 = true :=
      ofNat_two_pow_add_getLsbD_true (w := 64) (e := 4) (by decide) r.isLt
    rw [hr, h4, ofNat_getLsbD_false_of_lt_two_pow (e := 5) (by omega) hh] at hbit
    exact Bool.noConfusion hbit
  intro H
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨r, hr1, hr2⟩ := hobs.pair_and_not_zero_B0 i j
      have hbit := H (BitVec.ofNat 64 r.val)
      rw [hr1, hr2,
        ofNat_getLsbD_false_of_lt_two_pow (e := 5) (lt_of_lt_of_le r.isLt (by decide)) ha5,
        ofNat_getLsbD_false_of_lt_two_pow (e := 5) (lt_of_lt_of_le r.isLt (by decide)) hm5] at hbit
      exact Bool.noConfusion hbit
    · exact h4hi a ha5 (fun w => by rw [H w, Bool.xor_comm, show m.val = 4 by omega])
  · have hm5 : 5 ≤ m.val := by
      have : a.val ≠ m.val := fun h => ham (Fin.ext h)
      omega
    exact h4hi m hm5 (fun w => by rw [H w, show a.val = 4 by omega])

/-- `(o_i ∧ o_j) ⊕ o_l` cannot equal any high seed bit `w_k` (`k ≥ 4`). -/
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
    rw [hs2, hk4, Bool.false_and, Bool.false_xor] at hw
    rw [hw] at hs1
    simp at hs1

/--
An obs-affine form of length at most 4 equals a high bit `w_k` (`k ≥ 4`) only for
bit 4 with constant term `true` (`o_4 ⊕ 1`). For `k ≥ 5` the form plus `v_hi` is a
low-weight GF(2) relation; for `k = 4` the same holds after adding `o_4`.
-/
lemma obs_affine_ne_bit {obs : u64 → u64} (hobs : DecObsProps obs)
    (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
    (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) :
    k.val = 4 ∧ b = true := by
  by_cases h5 : 5 ≤ k.val
  · exfalso
    have hw := obsMask_weight_le L
    have hb1 : b.toNat ≤ 1 := by cases b <;> decide
    have hli := hobs.lin_indep (obsMask L) b true
      (by simp only [Bool.toNat_true]; omega)
      (by
        intro s
        rw [gf2Dot_obsMask L b (obs (seed64 s)), h (seed64 s),
          seed64_getLsbD_hi s k.val h5 k.isLt, Bool.true_and]
        cases b <;> cases decide (32 ≤ s.val) <;> rfl)
    exact Bool.noConfusion hli.2.2
  · have hk4 : k.val = 4 := by omega
    refine ⟨hk4, ?_⟩
    let i4 : Fin 64 := ⟨4, by decide⟩
    have hw := obsMask_weight_le (i4 :: L)
    simp only [List.length_cons] at hw
    have hb1 : (!b).toNat ≤ 1 := by cases b <;> decide
    have hli := hobs.lin_indep (obsMask (i4 :: L)) (!b) false
      (by simp only [Bool.toNat_false]; omega)
      (by
        intro s
        have e1 := gf2Dot_obsMask L b (obs (seed64 s))
        rw [h (seed64 s), hk4] at e1
        have hbool : ∀ (X b W : Bool), (X ^^ b) = W → (((!W) ^^ X) ^^ (!b)) = false := by
          decide
        rw [obsMask_cons, gf2Dot_xor, gf2Dot_unit (obs (seed64 s)) i4, hobs.low_eq4 (seed64 s),
          Bool.false_and, Bool.xor_false]
        exact hbool _ _ _ e1)
    have hb := hli.2.1
    cases b
    · exact Bool.noConfusion hb
    · rfl

/-- Each atom (`o_i`, `w_4`, or a constant) is an obs-affine form of length at most 1. -/
lemma atom_obs_affine {obs : u64 → u64} (hobs : DecObsProps obs) (A : u64 → Bool)
    (hA : (∃ i : Fin 64, ∀ w : u64, A w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, A w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A w = b) :
    ∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 1 ∧
      ∀ w : u64, A w = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b := by
  rcases hA with ⟨i, hi⟩ | h4 | ⟨b, hb⟩
  · exact ⟨[i], false, by simp, fun w => by simp [hi]⟩
  · refine ⟨[⟨4, by decide⟩], true, by simp, fun w => ?_⟩
    simp only [List.foldr_cons, List.foldr_nil, h4, hobs.low_eq4]
    cases w.getLsbD 4 <;> rfl
  · exact ⟨[], b, by simp, fun w => hb w⟩

/-- An XOR of two length-≤1 obs-affine forms is an obs-affine form of length ≤ 2. -/
lemma obs_affine_xor (obs : u64 → u64)
    (L₀ L₁ : List (Fin 64)) (b₀ b₁ : Bool) (h₀ : L₀.length ≤ 1) (h₁ : L₁.length ≤ 1) :
    (L₀ ++ L₁).length ≤ 2 ∧
      ∀ w : u64,
        ((L₀.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b₀) ^^
          (L₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b₁)) =
        (L₀ ++ L₁).foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (b₀ ^^ b₁) := by
  have hfx : ∀ (L : List (Fin 64)) (b : Bool) (w : u64),
      L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b =
        (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false ^^ b) := by
    intro L b w
    induction L with
    | nil => exact (Bool.false_xor b).symm
    | cons i L ih =>
      rw [List.foldr_cons, ih, List.foldr_cons, Bool.xor_assoc]
  refine ⟨by rw [List.length_append]; omega, fun w => ?_⟩
  rw [hfx L₀ b₀ w, hfx L₁ b₁ w, List.foldr_append]
  rw [hfx L₀ (L₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (b₀ ^^ b₁)) w]
  rw [hfx L₁ (b₀ ^^ b₁) w]
  exact (by decide : ∀ A B b₀ b₁ : Bool,
    ((A ^^ b₀) ^^ (B ^^ b₁)) = (A ^^ (B ^^ (b₀ ^^ b₁)))) _ _ _ _

/--
A GF(2) gate whose arguments are atoms `o_i`, `w_4`, or constants never computes
a bit `w_k` with `k ≥ 5`. XOR reduces to an obs-affine form; AND with an obs bit
is killed by `obs_and_ne_highBit`; AND of `w_4`/constants is invariant between
`0` and `2^k`.
-/
lemma gf2Gate_atoms_ne_highBit {obs : u64 → u64} (hobs : DecObsProps obs)
    (k : Fin 64) (hk : 5 ≤ k.val) (op : Gf2Op) (A : Fin (gf2Sig.Arity op) → u64 → Bool)
    (hA : ∀ a, (∃ i : Fin 64, ∀ w : u64, A a w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, A a w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A a w = b)
    (h : ∀ w : u64, gf2Interp op (fun a => A a w) = w.getLsbD k.val) : False := by
  have htp4 : (BitVec.twoPow 64 k.val).getLsbD 4 = false :=
    twoPow_getLsbD_ne k ⟨4, by decide⟩ (fun heq => by
      have : (4 : ℕ) = k.val := congrArg Fin.val heq
      omega)
  have hinv : ∀ a,
      ((∀ w : u64, A a w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A a w = b) →
        A a 0#64 = A a (BitVec.twoPow 64 k.val) := by
    intro a ha
    rcases ha with h4 | ⟨b, hb⟩
    · rw [h4, h4, BitVec.getLsbD_zero, htp4]
    · rw [hb, hb]
  cases op with
  | const b0 =>
    have h0 := h 0#64
    have htp := h (BitVec.twoPow 64 k.val)
    simp [gf2Interp] at h0 htp
    exact Bool.noConfusion (h0.symm.trans htp)
  | xor =>
    obtain ⟨L0, b0, hL0, hf0⟩ := atom_obs_affine hobs (A 0) (hA 0)
    obtain ⟨L1, b1, hL1, hf1⟩ := atom_obs_affine hobs (A 1) (hA 1)
    obtain ⟨hlen, hxor⟩ := obs_affine_xor obs L0 L1 b0 b1 hL0 hL1
    have hform : ∀ w : u64,
        (L0 ++ L1).foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (b0 ^^ b1) =
          w.getLsbD k.val := fun w => by
      have := h w
      change (A 0 w ^^ A 1 w) = w.getLsbD k.val at this
      rw [hf0, hf1, hxor] at this
      exact this
    have := obs_affine_ne_bit hobs (L0 ++ L1) (by omega) (b0 ^^ b1) k (by omega) hform
    omega
  | and =>
    have hand : ∀ w : u64, (A 0 w && A 1 w) = w.getLsbD k.val := h
    rcases hA 0 with ⟨i, hi⟩ | h0
    · exact obs_and_ne_highBit hobs i k (by omega) (A 1) (fun w => by rw [← hi w]; exact hand w)
    · rcases hA 1 with ⟨i, hi⟩ | h1
      · exact obs_and_ne_highBit hobs i k (by omega) (A 0) (fun w => by
          rw [← hi w, Bool.and_comm]; exact hand w)
      · have h0z := hand 0#64
        have htp := hand (BitVec.twoPow 64 k.val)
        rw [BitVec.getLsbD_zero] at h0z
        rw [twoPow_getLsbD_self k] at htp
        rw [hinv 0 h0, hinv 1 h1, htp] at h0z
        exact Bool.noConfusion h0z

/-- Neither `w_m ∧ Y w` nor `w_m ⊕ Y w` can equal `w_b` when `b ≥ 5`, `m ≠ b`,
and `Y` is either an observation bit or `w_4`. -/
lemma highBit_ne_bin_obs_or_w4 {obs : u64 → u64} (hobs : DecObsProps obs)
    {b m : Fin 64} (hb : 5 ≤ b.val) (hmb : m ≠ b)
    (isXor : Bool) (Y : u64 → Bool)
    (hY : (∃ i : Fin 64, ∀ w : u64, Y w = (obs w).getLsbD i.val) ∨
      ∀ w : u64, Y w = w.getLsbD 4) :
    ¬ ∀ w : u64, w.getLsbD b.val = boolBin isXor (w.getLsbD m.val) (Y w) := by
  intro h
  cases isXor
  · exact highBit_ne_bit_and hmb Y h
  · rcases hY with ⟨i, hi⟩ | h4
    · exact obs_xor_ne_bits hobs i b m (Or.inl (by omega)) (fun w => by
        have hw := h w
        rw [boolBin_true, hi w] at hw
        exact bool_xor_eq_right hw)
    · have hne4 : (⟨4, by decide⟩ : Fin 64) ≠ b := fun heq => by
        have : (4 : ℕ) = b.val := congrArg Fin.val heq
        omega
      exact highBit_ne_xor_other_bits hmb hne4 (fun w => by simpa [h4 w] using h w)

/--
If `Y w = false` whenever all bits in `S` are clear, and every bit of `S` is
high (`≥ 4`) and distinct from `a ≥ 4`, then `boolBin isXor (o_i) (Y w)` cannot
compute `w_a`.
-/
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

/-- Gate 0 computing high bit `w_a` from an observation bit and a guess wire must
be an `xor` using an extra guess wire outside `J`. -/
lemma gate0_extra_wire {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {J : Finset (Fin D)} {U : u64 → Fin D → Bool} {a : Fin 64} (ha : 4 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (i : Fin 64) (j : Fin D)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (U w j)) :
    j ∉ J ∧ ∀ w : u64, U w j = (w.getLsbD a.val ^^ (obs w).getLsbD i.val) := by
  cases isXor
  · exact (obs_and_ne_highBit hobs i a ha (fun w => U w j) (fun w => (hval w).symm)).elim
  · have hU : ∀ w : u64, U w j = (w.getLsbD a.val ^^ (obs w).getLsbD i.val) :=
      fun w => bool_xor_eq_right (hval w)
    refine ⟨?_, hU⟩
    intro hjJ
    obtain ⟨m, hm4, _, hmw⟩ := hJ j hjJ
    exact obs_xor_ne_bits hobs i a m (Or.inl ha) (fun w => by
      have hw := hval w
      rw [boolBin_true, hmw w] at hw
      exact bool_xor_eq_left hw)

/--
Gate 1 computing high bit `w_b` (`b ≠ a`) when gate 0 outputs `w_a` must use an
extra guess wire `α₁ ∉ J` equal to `w_b ⊕ o_{i₁}` or `w_b ⊕ w_a`.
-/
lemma gate1_extra_wire {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {J : Finset (Fin D)} {U : u64 → Fin D → Bool} {a b : Fin 64}
    (hb : 4 ≤ b.val) (hab : a ≠ b)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (P : Gate1Pair D)
    (hval : ∀ w : u64, w.getLsbD b.val =
      boolBin isXor (P.arg0.eval (fun w => w.getLsbD a.val) obs U w)
        (P.arg1.eval (fun w => w.getLsbD a.val) obs U w)) :
    ∃ α₁ : Fin D, α₁ ∉ J ∧
      ((∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
  have hval_swap : ∀ w : u64, w.getLsbD b.val =
      boolBin isXor (P.arg1.eval (fun w => w.getLsbD a.val) obs U w)
        (P.arg0.eval (fun w => w.getLsbD a.val) obs U w) :=
    fun w => (hval w).trans (boolBin_comm isXor _ _)
  have hg0_obs (i' : Fin 64)
      (hv : ∀ w, w.getLsbD b.val = boolBin isXor (w.getLsbD a.val) ((obs w).getLsbD i'.val)) :
      False := by
    cases isXor
    · exact obs_and_ne_highBit hobs i' b hb (fun w => w.getLsbD a.val)
        (fun w => by rw [Bool.and_comm]; exact (hv w).symm)
    · exact obs_xor_ne_bits hobs i' b a (Or.inl hb) (fun w => bool_xor_eq_right (hv w))
  have hg0_guess (j' : Fin D)
      (hv : ∀ w, w.getLsbD b.val = boolBin isXor (w.getLsbD a.val) (U w j')) :
      ∃ α₁ : Fin D, α₁ ∉ J ∧
        ((∃ i₁ : Fin 64, ∀ w, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
         (∀ w, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    cases isXor
    · exact (highBit_ne_bit_and hab (fun w => U w j') hv).elim
    · by_cases hj : j' ∈ J
      · obtain ⟨m, _, hmb, hmw⟩ := hJ j' hj
        exact (highBit_ne_xor_other_bits hab hmb (fun w => by simpa [hmw w] using hv w)).elim
      · exact ⟨j', hj, Or.inr fun w => bool_xor_eq_right (hv w)⟩
  have hobs_guess (i : Fin 64) (j' : Fin D)
      (hv : ∀ w, w.getLsbD b.val = boolBin isXor ((obs w).getLsbD i.val) (U w j')) :
      ∃ α₁ : Fin D, α₁ ∉ J ∧
        ((∃ i₁ : Fin 64, ∀ w, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
         (∀ w, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    obtain ⟨hj, hU⟩ := gate0_extra_wire hobs hb hJ isXor i j' hv
    exact ⟨j', hj, Or.inl ⟨i, hU⟩⟩
  refine P.cases_symm ?gg ?go ?gj ?oj
  · intro h0 h1
    exfalso
    have h' := hval (BitVec.twoPow 64 b.val)
    rw [h0, h1] at h'
    simp only [Gate1Arg.eval, twoPow_getLsbD_self b, twoPow_getLsbD_ne b a hab] at h'
    cases isXor
    · rw [boolBin_false, Bool.and_false] at h'
      exact Bool.noConfusion h'
    · rw [boolBin_true, Bool.xor_false] at h'
      exact Bool.noConfusion h'
  · intro i h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact (hg0_obs i (fun w => by
        have hw := hval w; rwa [h0, h1] at hw)).elim
    · exact (hg0_obs i (fun w => by
        have hw := hval_swap w; rwa [h0, h1] at hw)).elim
  · intro j h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hg0_guess j (fun w => by
        have hw := hval w; rwa [h0, h1] at hw)
    · exact hg0_guess j (fun w => by
        have hw := hval_swap w; rwa [h0, h1] at hw)
  · intro i j h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hobs_guess i j (fun w => by
        have hw := hval w; rwa [h0, h1] at hw)
    · exact hobs_guess i j (fun w => by
        have hw := hval_swap w; rwa [h0, h1] at hw)

/-- A single guess wire `u` cannot simultaneously equal `w_a ⊕ o_{i₀}` and either
`w_b ⊕ o_{i₁}` or `w_b ⊕ w_a` for distinct high bits `a, b ≥ 4`. -/
lemma obs_extra_wire_pair_impossible {obs : u64 → u64} (hobs : DecObsProps obs)
    {a b i₀ : Fin 64} (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
    (u : u64 → Bool)
    (h0 : ∀ w : u64, u w = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))
    (h1 : (∃ i₁ : Fin 64, ∀ w : u64, u w = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
          (∀ w : u64, u w = (w.getLsbD b.val ^^ w.getLsbD a.val))) : False := by
  rcases h1 with ⟨i₁, h1'⟩ | h1'
  · exact obs_pair_xor_ne_highBits hobs i₀ i₁ a b ha hb hab
      (fun w => bool_xor_eq_xor_iff ((h0 w).symm.trans (h1' w)))
  · exact obs_ne_highBit hobs i₀ b hb (fun w =>
      bool_xor_cancel_left ((h0 w).symm.trans ((h1' w).trans (Bool.xor_comm _ _))))

/--
If every guess wire `U · j` equals some high seed bit `w_m ≠ w_a`, and gate 0
computes `boolBin isXor₀ o_{i₀} (U · j₀)`, then gate 1 as an `and` cannot
compute `w_a`.
-/
lemma gate1_covered_and_impossible {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {U : u64 → Fin D → Bool} {a : Fin 64} (ha : 4 ≤ a.val)
    (hU : ∀ j : Fin D, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin D) (d d' : Gate1Arg D)
    (hval : ∀ w : u64, w.getLsbD a.val =
      (d.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)) obs U w &&
       d'.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)) obs U w)) :
    False := by
  let g0 : u64 → Bool := fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)
  have hguess (j : Fin D) (Y : u64 → Bool) (h : ∀ w, w.getLsbD a.val = (U w j && Y w)) : False := by
    obtain ⟨m, _, hma, hmw⟩ := hU j
    exact highBit_ne_bit_and hma Y (fun w => by simpa [hmw w] using h w)
  cases d with
  | obs i => exact obs_and_ne_highBit hobs i a ha _ (fun w => (hval w).symm)
  | guess j => exact hguess j _ hval
  | gate0 =>
    cases d' with
    | obs i' =>
      exact obs_and_ne_highBit hobs i' a ha g0 (fun w => by
        rw [Bool.and_comm]; exact (hval w).symm)
    | guess j' =>
      exact hguess j' g0 (fun w => (hval w).trans (Bool.and_comm _ _))
    | gate0 =>
      obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀
      cases isXor₀
      · have h := hval (BitVec.twoPow 64 a.val)
        simp only [Gate1Arg.eval, boolBin_false, hm₀, twoPow_getLsbD_self a,
          twoPow_getLsbD_ne a m₀ hm₀a, Bool.and_false, Bool.and_self] at h
        exact Bool.noConfusion h
      · obtain ⟨w, hlow, hi₀⟩ := obs_exists_highZeros_set hobs i₀
        have h := hval w
        simp only [Gate1Arg.eval, boolBin_true, hm₀, hlow a ha, hlow m₀ hm₀4, hi₀,
          Bool.xor_false, Bool.and_self] at h
        exact Bool.noConfusion h

/--
Under the same hypotheses as `gate1_covered_and_impossible`, gate 1 as an `xor`
cannot compute `w_a` either.
-/
lemma gate1_covered_xor_impossible {obs : u64 → u64} {D : ℕ} (hobs : DecObsProps obs)
    {U : u64 → Fin D → Bool} {a : Fin 64} (ha : 4 ≤ a.val)
    (hU : ∀ j : Fin D, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin D) (P : Gate1Pair D)
    (hval : ∀ w : u64, w.getLsbD a.val =
      (P.arg0.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)) obs U w ^^
       P.arg1.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)) obs U w)) :
    False := by
  let g0 : u64 → Bool := fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (U w j₀)
  obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀
  have hval_swap : ∀ w, w.getLsbD a.val =
      (P.arg1.eval g0 obs U w ^^ P.arg0.eval g0 obs U w) :=
    fun w => (hval w).trans (Bool.xor_comm _ _)
  have hg0_obs (i' : Fin 64) (h : ∀ w, w.getLsbD a.val = (g0 w ^^ (obs w).getLsbD i'.val)) :
      False := by
    cases isXor₀
    · obtain ⟨w, hlow, hi'⟩ := obs_exists_highZeros_set hobs i'
      have hw := h w
      simp only [g0, boolBin_false, hm₀, hlow a ha, hlow m₀ hm₀4, hi',
        Bool.and_false, Bool.false_xor] at hw
      exact Bool.noConfusion hw
    · exact obs_pair_xor_ne_highBits hobs i₀ i' a m₀ ha hm₀4 (Ne.symm hm₀a) (fun w => by
        have hw := h w
        simp only [g0, boolBin_true, hm₀] at hw
        exact bool_xor_swap_mid hw)
  have hg0_guess (j' : Fin D) (h : ∀ w, w.getLsbD a.val = (g0 w ^^ U w j')) : False := by
    obtain ⟨m', hm'4, hm'a, hm'⟩ := hU j'
    cases isXor₀
    · have hw := h (BitVec.twoPow 64 a.val)
      simp only [g0, boolBin_false, hm₀, hm', twoPow_getLsbD_self a,
        twoPow_getLsbD_ne a m₀ hm₀a, twoPow_getLsbD_ne a m' hm'a,
        Bool.and_false, Bool.xor_false] at hw
      exact Bool.noConfusion hw
    · obtain ⟨w, hlow, hi₀⟩ := obs_exists_highZeros_set hobs i₀
      have hw := h w
      simp only [g0, boolBin_true, hm₀, hm', hlow a ha, hlow m₀ hm₀4, hlow m' hm'4, hi₀,
        Bool.xor_false] at hw
      exact Bool.noConfusion hw
  have hobs_guess (i : Fin 64) (j' : Fin D)
      (h : ∀ w, w.getLsbD a.val = ((obs w).getLsbD i.val ^^ U w j')) : False := by
    obtain ⟨m', _, _, hm'⟩ := hU j'
    exact obs_xor_ne_bits hobs i a m' (Or.inl ha) (fun w =>
      bool_xor_eq_left (by simpa [hm' w] using h w))
  refine P.cases_symm ?gg ?go ?gj ?oj
  · intro h0 h1
    have hw := hval (BitVec.twoPow 64 a.val)
    rw [h0, h1, Bool.xor_self, twoPow_getLsbD_self a] at hw
    exact Bool.noConfusion hw
  · intro i h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hg0_obs i (fun w => by
        have hw := hval w; rwa [h0, h1] at hw)
    · exact hg0_obs i (fun w => by
        have hw := hval_swap w; rwa [h0, h1] at hw)
  · intro j h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hg0_guess j (fun w => by
        have hw := hval w; rwa [h0, h1] at hw)
    · exact hg0_guess j (fun w => by
        have hw := hval_swap w; rwa [h0, h1] at hw)
  · intro i j h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact hobs_guess i j (fun w => by
        have hw := hval w; rwa [h0, h1] at hw)
    · exact hobs_guess i j (fun w => by
        have hw := hval_swap w; rwa [h0, h1] at hw)

/-! ## Layer 3: Pure circuit / wire layer -/

abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

def G_const {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬wireUsesObs c (Wire.gate r) ∧ ¬wireUsesGuess c (Wire.gate r))

def G_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Wire.gate r) ∧ ¬wireUsesGuess c (Wire.gate r))

def G_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬wireUsesObs c (Wire.gate r) ∧ wireUsesGuess c (Wire.gate r))

def G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Wire.gate r) ∧ wireUsesGuess c (Wire.gate r))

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
    ∃ k : Fin 64, c.outputs k = Wire.input (Fin.natAdd 64 j))

def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop :=
  ∀ w : u64, ∃ g : Fin rs.prod,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w

/-- A chosen inverting guess function for a circuit, bundling the trace and
guess-digit accessors reused across the regime proofs. -/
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

/-- An observation wire of `inputWires` is the corresponding observation bit. -/
lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := by
  rw [inputWires_castAdd]; rfl

/-- A guess wire of `inputWires` is the corresponding mixed-radix digit. -/
lemma inputWires_guess_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod)
    (j : Fin (digitWidth rs)) :
    inputWires rs o g (Fin.natAdd 64 j) = digitBits rs g j :=
  inputWires_natAdd rs o g j

/-- Guess-digit inputs ignore the observation word. -/
lemma inputWires_guess_indep_obs (rs : List ℕ) (o o' : u64) (g : Fin rs.prod)
    (i : Fin (64 + digitWidth rs)) (hi : 64 ≤ i.val) :
    inputWires rs o g i = inputWires rs o' g i := by
  have hi' : i = Fin.natAdd 64 (⟨i.val - 64, by omega⟩ : Fin (digitWidth rs)) :=
    Fin.ext (by simp [Fin.natAdd]; omega)
  rw [hi', inputWires_natAdd, inputWires_natAdd]

/-- Every input index is either an observation bit or a guess digit. -/
lemma inputIndex_obs_or_guess {D : ℕ} (ι : Fin (64 + D)) :
    (∃ i : Fin 64, ι = Fin.castAdd D i) ∨
      ∃ j : Fin D, ι = Fin.natAdd 64 j := by
  by_cases h : ι.val < 64
  · exact Or.inl ⟨⟨ι.val, h⟩, Fin.ext (by simp)⟩
  · exact Or.inr ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp; omega)⟩

/-- If a wire uses no observation input, its trace is independent of the observation word. -/
lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : ¬ wireUsesObs c v)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := by
  apply Program.trace_congr
  intro i hi
  apply inputWires_guess_indep_obs
  by_contra hlt
  exact hnobs ⟨i, hi, by omega⟩

/-- A wire with empty support evaluates to a constant, independent of all inputs. -/
lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) (he : c.program.wireSupport v = ∅)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := by
  apply Program.trace_congr
  intro i hi
  rw [he] at hi
  exact absurd hi (Finset.notMem_empty i)

lemma wireUsesObs_input {D : ℕ} (c : Gf2Circuit (64 + D) 64) (idx : Fin (64 + D)) :
    wireUsesObs c (Wire.input idx) ↔ idx.val < 64 := by
  simp [wireUsesObs, Program.wireSupport_input]

lemma wireUsesGuess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64) (idx : Fin (64 + D)) :
    wireUsesGuess c (Wire.input idx) ↔ 64 ≤ idx.val := by
  simp [wireUsesGuess, Program.wireSupport_input]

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

lemma mem_G_const {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size} :
    r ∈ G_const c ↔ ¬ wireUsesObs c (.gate r) ∧ ¬ wireUsesGuess c (.gate r) := by
  simp [G_const]

lemma mem_G_obs {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size} :
    r ∈ G_obs c ↔ wireUsesObs c (.gate r) ∧ ¬ wireUsesGuess c (.gate r) := by
  simp [G_obs]

lemma mem_G_guess {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size} :
    r ∈ G_guess c ↔ ¬ wireUsesObs c (.gate r) ∧ wireUsesGuess c (.gate r) := by
  simp [G_guess]

lemma mem_G_mix {D : ℕ} {c : Gf2Circuit (64 + D) 64} {r : Fin c.size} :
    r ∈ G_mix c ↔ wireUsesObs c (.gate r) ∧ wireUsesGuess c (.gate r) := by
  simp [G_mix]

lemma mem_S_obs {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : Fin 64} :
    k ∈ S_obs c ↔ wireUsesObs c (c.outputs k) ∧ ¬ wireUsesGuess c (c.outputs k) := by
  simp [S_obs]

lemma mem_S_guess {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : Fin 64} :
    k ∈ S_guess c ↔ ¬ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k) := by
  simp [S_guess]

lemma mem_S_mix {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : Fin 64} :
    k ∈ S_mix c ↔ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k) := by
  simp [S_mix]

/-- A mixed output cannot be an input wire, so it is a mixed gate. -/
lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_S_mix.mp hk
  cases hok : c.outputs k with
  | input idx =>
    rw [hok, wireUsesObs_input, wireUsesGuess_input] at hmem
    omega
  | gate r =>
    rw [hok] at hmem
    exact ⟨r, mem_G_mix.mpr hmem, rfl⟩

/-- A guess-only output is a guess input wire or a guess-only gate. -/
lemma S_guess_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
      ∃ r ∈ G_guess c, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_S_guess.mp hk
  cases hok : c.outputs k with
  | input idx =>
    rw [hok, wireUsesObs_input, wireUsesGuess_input] at hmem
    left
    refine ⟨⟨idx.val - 64, by omega⟩, ?_⟩
    congr 1; exact Fin.ext (by simp [Fin.natAdd]; omega)
  | gate r =>
    rw [hok] at hmem
    exact Or.inr ⟨r, mem_G_guess.mpr hmem, rfl⟩

/-- An obs-only output is an observation input wire or an obs-only gate. -/
lemma S_obs_output_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
      ∃ r ∈ G_obs c, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_S_obs.mp hk
  cases hok : c.outputs k with
  | input idx =>
    rw [hok, wireUsesObs_input, wireUsesGuess_input] at hmem
    exact Or.inl ⟨⟨idx.val, by omega⟩, rfl⟩
  | gate r =>
    rw [hok] at hmem
    exact Or.inr ⟨r, mem_G_obs.mpr hmem, rfl⟩

/-- The four gate classes partition the gates. -/
lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
  have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c.size)))
    (fun r => wireUsesObs c (Wire.gate r))
  have e2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin c.size)).filter (fun r => wireUsesObs c (Wire.gate r)))
    (fun r => wireUsesGuess c (Wire.gate r))
  have e3 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin c.size)).filter (fun r => ¬wireUsesObs c (Wire.gate r)))
    (fun r => wireUsesGuess c (Wire.gate r))
  simp only [Finset.filter_filter] at e2 e3
  rw [Finset.card_univ, Fintype.card_fin] at e1
  unfold G_const G_obs G_guess G_mix
  omega

/-- If every output has nonempty support, the three output classes partition the 64 outputs. -/
lemma output_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) :
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 := by
  have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 64)))
    (fun k => wireUsesObs c (c.outputs k))
  have e2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 64)).filter (fun k => wireUsesObs c (c.outputs k)))
    (fun k => wireUsesGuess c (c.outputs k))
  have e3 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 64)).filter (fun k => ¬wireUsesObs c (c.outputs k)))
    (fun k => wireUsesGuess c (c.outputs k))
  simp only [Finset.filter_filter] at e2 e3
  have hempty : (Finset.univ : Finset (Fin 64)).filter
      (fun k => ¬wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _ ⟨hno, hng⟩
    obtain ⟨i, hi⟩ := hne k
    by_cases hlt : i.val < 64
    · exact hno ⟨i, hi, hlt⟩
    · exact hng ⟨i, hi, by omega⟩
  rw [hempty, Finset.card_empty] at e3
  rw [Finset.card_univ, Fintype.card_fin] at e1
  unfold S_obs S_guess S_mix
  omega

/-- If outputs are injective, mixed outputs plus unused mixed gates cannot exceed `|G_mix|`. -/
lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ G_mix c) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (S_mix c).card + R.card ≤ (G_mix c).card := by
  have hmaps : Set.MapsTo c.outputs (S_mix c : Set (Fin 64))
      (↑(((G_mix c) \ R).image (Wire.gate (inputCount := 64 + D))) :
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

/-- Injective outputs send mixed bits onto mixed gates, so `|S_mix| ≤ |G_mix|`. -/
lemma S_mix_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) :
    (S_mix c).card ≤ (G_mix c).card := by
  simpa using S_mix_card_add_unused_le c hinj ∅ (Finset.empty_subset _) (by simp)

/-- If no gate is guess-only, every guess-only output is a guess input wire. -/
lemma S_guess_is_guess_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hG : G_guess c = ∅) :
    ∀ k ∈ S_guess c, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j) := by
  intro k hk
  rcases S_guess_output_shape c k hk with h | ⟨r, hr, _⟩
  · exact h
  · rw [hG] at hr; exact (Finset.notMem_empty r hr).elim

/-- Injectivity of `j ↦ Wire.input (Fin.natAdd 64 j)` gives a cardinality bound on
the guess inputs covered by any set `T` of guess-input outputs. -/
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

/-- If outputs are injective, `|S_guess| = D`, and every guess-only output is a
guess input wire, then every guess input appears as some guess-only output. -/
lemma S_guess_covers_guess_inputs_of_input {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hcard : (S_guess c).card = D)
    (hSin : ∀ k ∈ S_guess c, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
    ∀ j : Fin D, ∃ m ∈ S_guess c, c.outputs m = .input (Fin.natAdd 64 j) := by
  let Cov := Finset.univ.filter (fun j : Fin D =>
    ∃ k ∈ S_guess c, c.outputs k = .input (Fin.natAdd 64 j))
  have hle' : (S_guess c).card ≤ Cov.card :=
    guessInput_cover_card_le c hinj (S_guess c) hSin
  have hle : D ≤ Cov.card := by omega
  have huniv : Cov = Finset.univ := Finset.eq_univ_of_card Cov (by
    have := Finset.card_le_univ Cov; rw [Fintype.card_fin] at this ⊢; omega)
  intro j
  have hj : j ∈ Cov := by rw [huniv]; exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

/-- Specialization of `S_guess_covers_guess_inputs_of_input` when no gate is guess-only. -/
lemma S_guess_covers_guess_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hG : (G_guess c).card = 0) (hcard : (S_guess c).card = D) :
    ∀ j : Fin D, ∃ m ∈ S_guess c, c.outputs m = .input (Fin.natAdd 64 j) :=
  S_guess_covers_guess_inputs_of_input c hinj hcard
    (S_guess_is_guess_input c (Finset.card_eq_zero.mp hG))

/-- When outputs are injective and no gate is guess-only, `S_guess c` and
`guessInIndices c` are in bijection, so they have the same cardinality. -/
lemma guessInIndices_card_eq {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hGguess : (G_guess c).card = 0) :
    (guessInIndices c).card = (S_guess c).card := by
  have hSin := S_guess_is_guess_input c (Finset.card_eq_zero.mp hGguess)
  symm
  refine Finset.card_bij (fun k hk => (hSin k hk).choose) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (hSin k hk).choose_spec⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    exact hinj (by rw [(hSin k₁ hk₁).choose_spec, (hSin k₂ hk₂).choose_spec, heq])
  · intro j hj
    obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hj
    have hkS : k ∈ S_guess c := mem_S_guess.mpr
      ⟨by rw [hk]; exact not_wireUsesObs_natAdd c j,
       by rw [hk]; exact wireUsesGuess_natAdd c j⟩
    refine ⟨k, hkS, ?_⟩
    have hval := congrArg Fin.val (Wire.input.inj (hk.symm.trans (hSin k hkS).choose_spec))
    simp only [Fin.val_natAdd] at hval
    exact Fin.ext (by omega)

/-- If outputs are injective and every wire of `S` is a gate from `G`, then `|S| ≤ |G|`. -/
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

/-- If observation inputs only produce bits `< 4`, every high obs-only output is an obs-only gate. -/
lemma high_obs_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Wire.input i →
      i.val < 64 → k.val < 4) :
    ∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Wire.gate r := by
  intro k hk
  obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
  rcases S_obs_output_shape c k hkS with ⟨i, hi⟩ | hgate
  · have := hlow k (Fin.castAdd D i) hi (by simp); omega
  · exact hgate

/-- At most four obs-only outputs can sit in bits `< 4`. -/
lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S_obs c)
    (fun k : Fin 64 => 4 ≤ k.val)
  have hsub : (S_obs c).filter (fun k : Fin 64 => ¬ 4 ≤ k.val) ⊆
      Finset.univ.filter (fun k : Fin 64 => k.val < 4) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by have := (Finset.mem_filter.mp hk).2; omega⟩
  have hlow4 : (Finset.univ.filter (fun k : Fin 64 => k.val < 4)).card = 4 := by
    rw [Fin.card_filter_val_lt]; rfl
  have := Finset.card_le_card hsub
  omega

/-- If outputs are injective and `c.size ≤ |S_mix|`, every gate is a mixed output. -/
lemma mix_outputs_onto_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hcard : c.size ≤ (S_mix c).card) :
    ∀ r : Fin c.size, ∃ x ∈ S_mix c, c.outputs x = Wire.gate r := by
  let T := (S_mix c).image c.outputs
  let Gs : Finset (Wire (64 + D) c.size) :=
    (Finset.univ : Finset (Fin c.size)).image (Wire.gate (inputCount := 64 + D))
  have hsub : T ⊆ Gs := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨r, _, hr⟩ := S_mix_output_is_gate c k hk
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.symm⟩
  have hT : T.card = (S_mix c).card := Finset.card_image_of_injective _ hinj
  have hG : Gs.card = c.size := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Wire.gate.inj h),
      Finset.card_univ, Fintype.card_fin]
  have heq : T = Gs := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro r
  have : Wire.gate r ∈ T := by rw [heq]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  exact Finset.mem_image.mp this

/--
An inverting circuit has injective, non-constant outputs, and the guess-only
outputs are a surjective image of the guess space, so `2 ^ |S_guess| ≤ rs.prod`.
-/
lemma circuitInverts_basic {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod := by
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
  · set S := S_guess c
    let Ψ : Fin rs.prod → (S → Bool) := fun g k =>
      c.program.trace gf2Interp (inputWires rs 0#64 g) (c.outputs k.val)
    have hsurj : Function.Surjective Ψ := by
      intro f
      let w : u64 := BitVec.ofFnLE fun k : Fin 64 => if h : k ∈ S then f ⟨k, h⟩ else false
      refine ⟨W.guess w, funext fun ⟨k, hk⟩ => ?_⟩
      have hnobs := (mem_S_guess.mp hk).1
      have htr := trace_indep_obs rs c (c.outputs k) hnobs (obs w) 0#64 (W.guess w)
      show c.program.trace gf2Interp (inputWires rs 0#64 (W.guess w)) (c.outputs k) = f ⟨k, hk⟩
      rw [← htr]
      have hout := W.tr_output w k
      dsimp only [InvWitness.tr, InvWitness.env] at hout
      rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]
    have hcard := Fintype.card_le_of_surjective Ψ hsurj
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard

/-- A gate may only read earlier gates: line `r` only refers to `gate j` with `j < r`. -/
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

/-- A gate evaluates as its line applied to the traces of its arguments. -/
lemma program_trace_gate {n g : ℕ} (p : Program gf2Sig n g) (x : Fin n → Bool) (r : Fin g) :
    p.trace gf2Interp x (Wire.gate r) =
      gf2Interp (p.lines r).op (fun a => p.trace gf2Interp x ((p.lines r).wires a)) := by
  show p.eval gf2Interp x r = _; rw [← Program.lines_eval]; rfl

/-- Support of a gate is the union of the supports of its arguments. -/
lemma program_wireSupport_gate {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) :
    p.wireSupport (Wire.gate r) =
      Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) := by
  show p.eval _ _ r = _; rw [← Program.lines_eval]; rfl

/-- A GF(2) gate is either a constant with empty support, or an `xor`/`and` of two earlier wires. -/
lemma gf2_gate_cases {n g : ℕ} (p : Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Wire n g),
      (∀ k : Fin g, v = Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin g, v' = Wire.gate k → k.val < r.val) ∧
      p.wireSupport (Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
      ∀ x : Fin n → Bool, p.trace gf2Interp x (Wire.gate r) =
        boolBin isXor (p.trace gf2Interp x v) (p.trace gf2Interp x v') := by
  have hs := program_wireSupport_gate p r
  have hv := fun x => program_trace_gate p x r
  have ho : ∀ a (k : Fin g), (p.lines r).wires a = Wire.gate k → k.val < r.val :=
    fun a k h => program_wire_gate_lt p r a k h
  have hbi2 : ∀ (ws : Fin 2 → Wire n g) (t : Fin n),
      t ∈ Finset.univ.biUnion (fun a : Fin 2 => p.wireSupport (ws a)) ↔
        t ∈ p.wireSupport (ws 0) ∪ p.wireSupport (ws 1) := by
    intro ws t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨a, ha⟩ => match a, ha with | ⟨0, _⟩, ha => Or.inl ha | ⟨1, _⟩, ha => Or.inr ha,
      fun h => h.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)⟩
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
    exact Or.inr ⟨true, ws 0, ws 1, ho 0, ho 1, by rw [hs]; ext t; exact hbi2 ws t,
      fun x => (hv x).trans rfl⟩
  | and =>
    exact Or.inr ⟨false, ws 0, ws 1, ho 0, ho 1, by rw [hs]; ext t; exact hbi2 ws t,
      fun x => (hv x).trans rfl⟩

/-- Any gate with nonempty support (e.g., using an observation or guess input) is
a binary `xor`/`and` gate of two earlier wires. -/
lemma gf2_gate_nonempty_cases {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hne : wireUsesObs c (.gate r) ∨ wireUsesGuess c (.gate r)) :
    ∃ (isXor : Bool) (v v' : Wire (64 + D) c.size),
      (∀ k : Fin c.size, v = Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin c.size, v' = Wire.gate k → k.val < r.val) ∧
      c.program.wireSupport (Wire.gate r) =
        c.program.wireSupport v ∪ c.program.wireSupport v' ∧
      ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Wire.gate r) =
        boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v') := by
  rcases gf2_gate_cases c.program r with ⟨hemp, _⟩ | hbin
  · rcases hne with hO | hG
    · exact (wireUsesObs_empty_false hemp hO).elim
    · exact (wireUsesGuess_empty_false hemp hG).elim
  · exact hbin

/-- A support-free gate at index `0` has no earlier gates and cannot read inputs,
so its line operation must be a `const`. -/
lemma gate_op_const_of_zero_no_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr0 : r.val = 0) (hr : r ∈ G_const c) :
    ∃ b : Bool, (c.program.lines r).op = Gf2Op.const b := by
  have hmem := mem_G_const.mp hr
  have hall : ∀ a : Fin (gf2Sig.Arity (c.program.lines r).op), False := by
    intro a
    cases hw : (c.program.lines r).wires a with
    | input i =>
      have hi : i ∈ c.program.wireSupport (Wire.gate r) := by
        rw [program_wireSupport_gate, Finset.mem_biUnion]
        refine ⟨a, Finset.mem_univ a, ?_⟩
        rw [hw, Program.wireSupport_input]; exact Finset.mem_singleton_self i
      by_cases hi64 : i.val < 64
      · exact hmem.1 ⟨i, hi, hi64⟩
      · exact hmem.2 ⟨i, hi, by omega⟩
    | gate j =>
      have hj : j.val < r.val := program_wire_gate_lt c.program r a j hw
      omega
  revert hall
  generalize (c.program.lines r).op = op
  intro hall
  cases op with
  | const b => exact ⟨b, rfl⟩
  | xor => exact (hall ⟨0, Nat.zero_lt_two⟩).elim
  | and => exact (hall ⟨0, Nat.zero_lt_two⟩).elim

/-- A guess-free gate is either a constant with empty support, or `boolBin` of two
earlier wires, each an observation input or an earlier constant/obs-only gate. -/
lemma guessFree_gate_cases {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : ¬ wireUsesGuess c (Wire.gate r)) :
    (c.program.wireSupport (Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Wire (64 + D) c.size),
      (∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Wire.gate r) =
        boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v')) ∧
      ((∃ i : Fin 64, v = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, v = Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) ∧
      ((∃ i : Fin 64, v' = Wire.input (Fin.castAdd D i)) ∨
        ∃ j : Fin c.size, v' = Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) := by
  rcases gf2_gate_cases c.program r with hconst | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
  · exact Or.inl hconst
  · have harg : ∀ (u : Wire (64 + D) c.size),
        (∀ k : Fin c.size, u = Wire.gate k → k.val < r.val) →
        c.program.wireSupport u ⊆ c.program.wireSupport (Wire.gate r) →
        (∃ i : Fin 64, u = Wire.input (Fin.castAdd D i)) ∨
          ∃ j : Fin c.size, u = Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c := by
      intro u hult hsub
      cases u with
      | input idx =>
        have hmem : idx ∈ c.program.wireSupport (Wire.gate r) :=
          hsub (by rw [Program.wireSupport_input]; exact Finset.mem_singleton_self idx)
        have hlt : idx.val < 64 := by by_contra hge; exact hr ⟨idx, hmem, by omega⟩
        exact Or.inl ⟨⟨idx.val, hlt⟩, rfl⟩
      | gate j =>
        have hjlt : j < r := hult j rfl
        have hng : ¬ wireUsesGuess c (Wire.gate j) :=
          fun ⟨t, ht, hge⟩ => hr ⟨t, hsub ht, hge⟩
        by_cases ho : wireUsesObs c (Wire.gate j)
        · exact Or.inr ⟨j, rfl, hjlt, Finset.mem_union_right _ (mem_G_obs.mpr ⟨ho, hng⟩)⟩
        · exact Or.inr ⟨j, rfl, hjlt, Finset.mem_union_left _ (mem_G_const.mpr ⟨ho, hng⟩)⟩
    exact Or.inr ⟨isXor, v, v', htr,
      harg v hvlt (by rw [hsupp]; exact Finset.subset_union_left),
      harg v' hv'lt (by rw [hsupp]; exact Finset.subset_union_right)⟩

/-- An earlier constant/obs-only gate in a cone of size at most 1 is a constant,
an XOR of two observation bits, or an AND of two observation bits. -/
lemma guessFree_cone_atom {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r s : Fin c.size)
    (hs : s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (hsmall : ((G_const c ∪ G_obs c).filter (fun t => t < r)).card ≤ 1) :
    (s ∈ G_const c ∧ ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) = b) ∨
    (∃ i j : Fin 64, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) =
          (x (Fin.castAdd D i) ^^ x (Fin.castAdd D j))) ∨
    (∃ i j : Fin 64, ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate s) =
          (x (Fin.castAdd D i) && x (Fin.castAdd D j))) := by
  have hsF : s < r := (Finset.mem_filter.mp hs).2
  have hsG : s ∈ G_const c ∪ G_obs c := (Finset.mem_filter.mp hs).1
  have hng : ¬ wireUsesGuess c (Wire.gate s) := by
    rcases Finset.mem_union.mp hsG with h | h
    · exact (mem_G_const.mp h).2
    · exact (mem_G_obs.mp h).2
  rcases guessFree_gate_cases c s hng with ⟨hemp, b, hb⟩ | ⟨isXor, u, u', htr, hu, hu'⟩
  · exact Or.inl ⟨mem_G_const.mpr ⟨fun ho => wireUsesObs_empty_false hemp ho, hng⟩, b, hb⟩
  · have hnotGate : ∀ w : Wire (64 + D) c.size,
        ((∃ i : Fin 64, w = Wire.input (Fin.castAdd D i)) ∨
          ∃ j : Fin c.size, w = Wire.gate j ∧ j < s ∧ j ∈ G_const c ∪ G_obs c) →
        ∃ i : Fin 64, w = Wire.input (Fin.castAdd D i) := by
      rintro w (h | ⟨j, rfl, hjlt, hjG⟩)
      · exact h
      · have hjF : j ∈ (G_const c ∪ G_obs c).filter (fun t => t < r) :=
          Finset.mem_filter.mpr ⟨hjG, lt_trans hjlt hsF⟩
        have := (Finset.card_le_one.mp hsmall) j hjF s hs
        exact absurd (this ▸ hjlt) (lt_irrefl _)
    obtain ⟨i, rfl⟩ := hnotGate u hu
    obtain ⟨j, rfl⟩ := hnotGate u' hu'
    cases isXor
    · exact Or.inr (Or.inr ⟨i, j, fun x => by simpa [Program.trace_input] using htr x⟩)
    · exact Or.inr (Or.inl ⟨i, j, fun x => by simpa [Program.trace_input] using htr x⟩)

/-- The three shapes an obs-only gate can take when at most one earlier gate is
constant or obs-only: an obs-affine form of length ≤ 3 (needing a constant gate
when the constant bit is `true`), an AND with an observation bit, or `(o_i ∧ o_j) ⊕ o_l`. -/
def SmallObsConeShape {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size) : Prop :=
  (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 3 ∧
      (b = true → ∃ s ∈ G_const c, s < r) ∧
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          L.foldr (fun i acc => x (Fin.castAdd D i) ^^ acc) b) ∨
  (∃ (i : Fin 64) (Y : (Fin (64 + D) → Bool) → Bool), ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) = (x (Fin.castAdd D i) && Y x)) ∨
  (∃ (i j l : Fin 64), ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          ((x (Fin.castAdd D i) && x (Fin.castAdd D j)) ^^ x (Fin.castAdd D l)))

/-- Helper for `obsGate_small_cone_shapes`: XOR of an observation input and a cone gate. -/
lemma obsGate_small_cone_xor_input_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r s : Fin c.size} (hsF : s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (hsmall : ((G_const c ∪ G_obs c).filter (fun t => t < r)).card ≤ 1) (l : Fin 64)
    (htr : ∀ x : Fin (64 + D) → Bool,
      c.program.trace gf2Interp x (.gate r) =
        (x (Fin.castAdd D l) ^^ c.program.trace gf2Interp x (.gate s))) :
    SmallObsConeShape c r := by
  rcases guessFree_cone_atom c r s hsF hsmall with ⟨hsC, b, hb⟩ | ⟨i, j, hx⟩ | ⟨i, j, ha⟩
  · exact Or.inl ⟨[l], b, (by decide : (1 : ℕ) ≤ 3), fun _ => ⟨s, hsC, (Finset.mem_filter.mp hsF).2⟩,
      fun x => by rw [htr x, hb, List.foldr_cons, List.foldr_nil]⟩
  · exact Or.inl ⟨[l, i, j], false, (by decide : (3 : ℕ) ≤ 3), fun h => Bool.noConfusion h,
      fun x => by
        rw [htr x, hx, List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil,
          Bool.xor_false]⟩
  · exact Or.inr (Or.inr ⟨i, j, l, fun x => by rw [htr x, ha, Bool.xor_comm]⟩)

/-- Helper for `obsGate_small_cone_shapes`: AND of two small-cone arguments. -/
lemma obsGate_small_cone_and {D : ℕ} (c : Gf2Circuit (64 + D) 64) {r : Fin c.size}
    (hsmall : ((G_const c ∪ G_obs c).filter (fun t => t < r)).card ≤ 1)
    {v v' : Wire (64 + D) c.size}
    (hv : (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
      ∃ s : Fin c.size, v = .gate s ∧ s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (hv' : (∃ i : Fin 64, v' = .input (Fin.castAdd D i)) ∨
      ∃ s : Fin c.size, v' = .gate s ∧ s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r))
    (htr : ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (.gate r) =
      (c.program.trace gf2Interp x v && c.program.trace gf2Interp x v')) :
    SmallObsConeShape c r := by
  rcases hv with ⟨i, rfl⟩ | ⟨s, rfl, hsF⟩
  · exact Or.inr (Or.inl ⟨i, fun x => c.program.trace gf2Interp x v',
      fun x => by rw [htr x, Program.trace_input]⟩)
  · rcases hv' with ⟨l, rfl⟩ | ⟨s', rfl, hsF'⟩
    · exact Or.inr (Or.inl ⟨l, fun x => c.program.trace gf2Interp x (.gate s),
        fun x => by rw [htr x, Program.trace_input, Bool.and_comm]⟩)
    · obtain rfl : s = s' := (Finset.card_le_one.mp hsmall) s hsF s' hsF'
      rcases guessFree_cone_atom c r s hsF hsmall with ⟨hsC, b, hb⟩ | ⟨i, j, hx⟩ | ⟨i, j, ha⟩
      · exact Or.inl ⟨[], b, (by decide : (0 : ℕ) ≤ 3), fun _ => ⟨s, hsC, (Finset.mem_filter.mp hsF).2⟩,
          fun x => by rw [htr x, hb, Bool.and_self]; rfl⟩
      · exact Or.inl ⟨[i, j], false, (by decide : (2 : ℕ) ≤ 3), fun h => Bool.noConfusion h,
          fun x => by
            rw [htr x, hx, Bool.and_self, List.foldr_cons, List.foldr_cons, List.foldr_nil,
              Bool.xor_false]⟩
      · exact Or.inr (Or.inl ⟨i, fun x => x (Fin.castAdd D j),
          fun x => by rw [htr x, ha, Bool.and_self]⟩)

/-- An obs-only gate with at most one earlier constant/obs-only gate has `SmallObsConeShape`. -/
lemma obsGate_small_cone_shapes {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    SmallObsConeShape c r := by
  obtain ⟨ho, hng⟩ := mem_G_obs.mp hr
  rcases guessFree_gate_cases c r hng with ⟨hemp, _⟩ | ⟨isXor, v, v', htr, hv, hv'⟩
  · exact (wireUsesObs_empty_false hemp ho).elim
  · have toCone : ∀ {w : Wire (64 + D) c.size},
        ((∃ i : Fin 64, w = .input (Fin.castAdd D i)) ∨
          ∃ j : Fin c.size, w = .gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) →
        (∃ i : Fin 64, w = .input (Fin.castAdd D i)) ∨
          ∃ s : Fin c.size, w = .gate s ∧ s ∈ (G_const c ∪ G_obs c).filter (fun t => t < r) :=
      fun h => h.imp id (fun ⟨j, hw, hlt, hjG⟩ => ⟨j, hw, Finset.mem_filter.mpr ⟨hjG, hlt⟩⟩)
    have hvC := toCone hv
    have hv'C := toCone hv'
    cases isXor with
    | false => exact obsGate_small_cone_and c hsmall hvC hv'C htr
    | true =>
      rcases hvC with ⟨l, rfl⟩ | ⟨s, rfl, hsF⟩
      · rcases hv'C with ⟨j, rfl⟩ | ⟨s', rfl, hsF'⟩
        · exact Or.inl ⟨[l, j], false, (by decide : (2 : ℕ) ≤ 3), fun h => Bool.noConfusion h,
            fun x => by
              rw [htr x, boolBin_true, Program.trace_input, Program.trace_input,
                List.foldr_cons, List.foldr_cons, List.foldr_nil, Bool.xor_false]⟩
        · exact obsGate_small_cone_xor_input_gate c hsF' hsmall l
            (fun x => by rw [htr x, boolBin_true, Program.trace_input])
      · rcases hv'C with ⟨l, rfl⟩ | ⟨s', rfl, hsF'⟩
        · exact obsGate_small_cone_xor_input_gate c hsF hsmall l
            (fun x => by rw [htr x, boolBin_true, Program.trace_input, Bool.xor_comm])
        · obtain rfl : s = s' := (Finset.card_le_one.mp hsmall) s hsF s' hsF'
          exact Or.inl ⟨[], false, (by decide : (0 : ℕ) ≤ 3), fun h => Bool.noConfusion h,
            fun x => by rw [htr x, boolBin_true, Bool.xor_self]; rfl⟩

/-- If fewer than 3 gates are constant/obs-only, any obs-only gate has at most 1 earlier one. -/
lemma obsCone_card_le_one_of_lt_three {D : ℕ} (c : Gf2Circuit (64 + D) 64) {r : Fin c.size}
    (hr : r ∈ G_obs c) (hlt : (G_const c).card + (G_obs c).card < 3) :
    ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1 := by
  have hsub : (G_const c ∪ G_obs c).filter (fun s => s < r) ⊆
      (G_const c ∪ G_obs c).erase r := by
    intro s hs
    obtain ⟨hmem, hslt⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_erase.mpr ⟨ne_of_lt hslt, hmem⟩
  have hrmem : r ∈ G_const c ∪ G_obs c := Finset.mem_union_right _ hr
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hrmem] at hcard1
  have hunion := Finset.card_union_le (G_const c) (G_obs c)
  have hpos := Finset.card_pos.mpr ⟨r, hrmem⟩
  omega

/-- Along an inverting witness, every argument of a guess-free line whose gate
arguments are the bit-4 output gate or `const` lines evaluates to `o_i`, `w_4`, or a constant. -/
lemma w4ConstGate_arg_atoms {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (r : Fin c.size) (hr : ¬ wireUsesGuess c (Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Wire.gate j →
      c.outputs 4 = Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b)
    (a : Fin (gf2Sig.Arity (c.program.lines r).op)) :
    (∃ i : Fin 64, ∀ w : u64, W.tr w ((c.program.lines r).wires a) = (obs w).getLsbD i.val) ∨
    (∀ w : u64, W.tr w ((c.program.lines r).wires a) = w.getLsbD 4) ∨
    ∃ b : Bool, ∀ w : u64, W.tr w ((c.program.lines r).wires a) = b := by
  cases hv : (c.program.lines r).wires a with
  | input i =>
    have hiMem : i ∈ c.program.wireSupport (Wire.gate r) := by
      rw [program_wireSupport_gate, Finset.mem_biUnion]
      refine ⟨a, Finset.mem_univ a, ?_⟩
      rw [hv, Program.wireSupport_input]; exact Finset.mem_singleton_self i
    have hi : i.val < 64 := by by_contra hge; exact hr ⟨i, hiMem, by omega⟩
    have hiEq : i = Fin.castAdd (digitWidth rs) (⟨i.val, hi⟩ : Fin 64) := Fin.ext rfl
    refine Or.inl ⟨⟨i.val, hi⟩, fun w => ?_⟩
    have htr : W.tr w (.input i) = W.tr w (.input (Fin.castAdd (digitWidth rs) ⟨i.val, hi⟩)) :=
      congrArg (fun idx => W.tr w (.input idx)) hiEq
    exact htr.trans (W.tr_obs w ⟨i.val, hi⟩)
  | gate j =>
    rcases hargs a j hv with h4 | ⟨b, hb⟩
    · exact Or.inr (Or.inl fun w => W.tr_gate_of_output h4 w)
    · refine Or.inr (Or.inr ⟨b, fun w => ?_⟩)
      rw [InvWitness.tr, program_trace_gate]
      have key : ∀ (op : Gf2Op) (args : Fin (gf2Sig.Arity op) → Bool),
          op = Gf2Op.const b → gf2Interp op args = b := by rintro _ _ rfl; rfl
      exact key _ _ hb

/-- A mixed gate of index 0 can only read inputs, so it is `boolBin` of one
observation bit and one guess bit. -/
lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr : r.val = 0) (hrMix : r ∈ G_mix c) :
    ∃ (isXor : Bool) (i : Fin 64) (j : Fin D),
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          boolBin isXor (x (Fin.castAdd D i)) (x (Fin.natAdd 64 j)) := by
  obtain ⟨hO, hG⟩ := mem_G_mix.mp hrMix
  obtain ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩ :=
    gf2_gate_nonempty_cases c r (Or.inl hO)
  have hinput : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = Wire.gate k → k.val < r.val) → ∃ ι, u = Wire.input ι := by
    rintro (ι | k) hu
    · exact ⟨ι, rfl⟩
    · exact absurd (hu k rfl) (by omega)
  obtain ⟨ι, rfl⟩ := hinput v hvlt
  obtain ⟨ι', rfl⟩ := hinput v' hv'lt
  rcases inputIndex_obs_or_guess ι with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases inputIndex_obs_or_guess ι' with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · exfalso
    rcases (wireUsesGuess_union_iff hsupp).mp hG with h | h
    · exact not_wireUsesGuess_castAdd c i h
    · exact not_wireUsesGuess_castAdd c i' h
  · exact ⟨isXor, i, j', fun x => by simpa [Program.trace_input] using htr x⟩
  · exact ⟨isXor, i', j, fun x => by
      simpa [Program.trace_input] using (htr x).trans (boolBin_comm isXor _ _)⟩
  · exfalso
    rcases (wireUsesObs_union_iff hsupp).mp hO with h | h
    · exact not_wireUsesObs_natAdd c j h
    · exact not_wireUsesObs_natAdd c j' h

/-- Realize a `Gate1Arg` as an actual circuit wire given gate 0's index `r₀`. -/
def Gate1Arg.toWire {D s : ℕ} (r₀ : Fin s) : Gate1Arg D → Wire (64 + D) s
  | .gate0 => .gate r₀
  | .obs i => .input (Fin.castAdd D i)
  | .guess j => .input (Fin.natAdd 64 j)

/-- Structural decomposition of a mixed gate 1 into a binary op and a `Gate1Pair`. -/
structure Gate1Decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r₀ r₁ : Fin c.size) where
  isXor : Bool
  pair : Gate1Pair D
  trace_eq : ∀ x : Fin (64 + D) → Bool,
    c.program.trace gf2Interp x (.gate r₁) =
      boolBin isXor
        (c.program.trace gf2Interp x (pair.arg0.toWire r₀))
        (c.program.trace gf2Interp x (pair.arg1.toWire r₀))

lemma Gate1Arg.trace_eq_eval {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) (r₀ : Fin c.size)
    (g0 : u64 → Bool) (hg0 : ∀ w : u64, W.tr w (.gate r₀) = g0 w)
    (d : Gate1Arg (digitWidth rs)) (w : u64) :
    W.tr w (d.toWire r₀) = d.eval g0 obs W.digit w := by
  cases d with
  | gate0 => exact hg0 w
  | obs i => exact W.tr_obs w i
  | guess j => exact W.tr_guess w j

lemma Gate1Decomp.eval_eq {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) {r₀ r₁ : Fin c.size}
    (decomp : Gate1Decomp c r₀ r₁) (g0 : u64 → Bool) (hg0 : ∀ w : u64, W.tr w (.gate r₀) = g0 w)
    (w : u64) :
    W.tr w (.gate r₁) =
      boolBin decomp.isXor (decomp.pair.arg0.eval g0 obs W.digit w)
        (decomp.pair.arg1.eval g0 obs W.digit w) := by
  rw [InvWitness.tr, decomp.trace_eq]
  change boolBin decomp.isXor (W.tr w (decomp.pair.arg0.toWire r₀))
    (W.tr w (decomp.pair.arg1.toWire r₀)) = _
  rw [Gate1Arg.trace_eq_eval W r₀ g0 hg0, Gate1Arg.trace_eq_eval W r₀ g0 hg0]

/-- Classify a mixed gate 1 into a `Gate1Decomp` referencing gate 0, obs inputs, or guess inputs. -/
lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ r₁ : Fin c.size} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hr₁Mix : r₁ ∈ G_mix c) :
    Nonempty (Gate1Decomp c r₀ r₁) := by
  obtain ⟨hO, hG⟩ := mem_G_mix.mp hr₁Mix
  obtain ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩ :=
    gf2_gate_nonempty_cases c r₁ (Or.inl hO)
  have classify : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = .gate k → k.val < r₁.val) →
      ∃ d : Gate1Arg D, u = d.toWire r₀ ∧
        (wireUsesObs c u → d.mayUseObs) ∧ (wireUsesGuess c u → d.mayUseGuess) := by
    intro u hu
    cases u with
    | gate k =>
      have hk : k = r₀ := Fin.ext (by have := hu k rfl; omega)
      exact ⟨.gate0, by rw [hk]; rfl, fun _ => trivial, fun _ => trivial⟩
    | input ι =>
      rcases inputIndex_obs_or_guess ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨.obs i, rfl, fun _ => trivial,
          fun h => (not_wireUsesGuess_castAdd c i h).elim⟩
      · exact ⟨.guess j, rfl, fun h => (not_wireUsesObs_natAdd c j h).elim,
          fun _ => trivial⟩
  obtain ⟨d, rfl, hdO, hdG⟩ := classify v hvlt
  obtain ⟨d', rfl, hd'O, hd'G⟩ := classify v' hv'lt
  have hobsUse : d.mayUseObs ∨ d'.mayUseObs :=
    ((wireUsesObs_union_iff hsupp).mp hO).imp hdO hd'O
  have hguessUse : d.mayUseGuess ∨ d'.mayUseGuess :=
    ((wireUsesGuess_union_iff hsupp).mp hG).imp hdG hd'G
  exact ⟨⟨isXor, ⟨d, d', hobsUse, hguessUse⟩, htr⟩⟩

/--
In Regime A (`G_guess = ∅`, `G_mix = {rm}`, `G_obs = {ro}`), every wire before
`rm` is either a guess input (obs-free) or guess-free (and if it uses obs, it is
either an obs input or `ro`).
-/
lemma regimeA_arg_classify {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {rm ro : Fin c.size} (hGg : G_guess c = ∅) (hGm : G_mix c = {rm}) (hGo : G_obs c = {ro})
    (u : Wire (64 + D) c.size) (hu : ∀ j : Fin c.size, u = .gate j → j.val < rm.val) :
    (¬ wireUsesObs c u ∧ ∃ j : Fin D, u = .input (Fin.natAdd 64 j)) ∨
    (¬ wireUsesGuess c u ∧ (wireUsesObs c u →
      (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨ u = .gate ro)) := by
  cases u with
  | input idx =>
    rcases inputIndex_obs_or_guess idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr ⟨not_wireUsesGuess_castAdd c i, fun _ => Or.inl ⟨i, rfl⟩⟩
    · exact Or.inl ⟨not_wireUsesObs_natAdd c j, j, rfl⟩
  | gate j =>
    have hjlt := hu j rfl
    have hnG : ¬ wireUsesGuess c (.gate j) := by
      intro hG
      by_cases hO : wireUsesObs c (.gate j)
      · have hmem : j ∈ G_mix c := mem_G_mix.mpr ⟨hO, hG⟩
        rw [hGm, Finset.mem_singleton] at hmem; omega
      · have hmem : j ∈ G_guess c := mem_G_guess.mpr ⟨hO, hG⟩
        rw [hGg] at hmem; exact Finset.notMem_empty j hmem
    refine Or.inr ⟨hnG, fun hO => Or.inr ?_⟩
    have hmem : j ∈ G_obs c := mem_G_obs.mpr ⟨hO, hnG⟩
    rw [hGo, Finset.mem_singleton] at hmem
    rw [hmem]

/-- Helper for `earliestMixGate_shape_noGuessGate`: when `u` carries a guess input
and no gate before `r₀` uses guesses, `u` is a guess input and `u'` is an obs
input or an earlier obs-only gate. -/
lemma earliestMixGate_arg_split {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hr₀O : wireUsesObs c (.gate r₀))
    (hprev : ∀ k : Fin c.size, k < r₀ → ¬ wireUsesGuess c (.gate k))
    (isXor : Bool) {u u' : Wire (64 + D) c.size}
    (hu : ∀ k : Fin c.size, u = .gate k → k.val < r₀.val)
    (hu' : ∀ k : Fin c.size, u' = .gate k → k.val < r₀.val)
    (hsupp : c.program.wireSupport (.gate r₀) =
      c.program.wireSupport u ∪ c.program.wireSupport u')
    (htr : ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (.gate r₀) =
      boolBin isXor (c.program.trace gf2Interp x u) (c.program.trace gf2Interp x u'))
    (huG : wireUsesGuess c u) :
    ∃ (j : Fin D) (Y : Wire (64 + D) c.size),
      ((∃ i : Fin 64, Y = .input (Fin.castAdd D i)) ∨
        ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = .gate r') ∧
      ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (.gate r₀) =
        boolBin isXor (x (Fin.natAdd 64 j)) (c.program.trace gf2Interp x Y) := by
  obtain ⟨idx, hidx, hge⟩ := huG
  have hu_eq : u = .input idx := by
    cases u with
    | input i => rw [Program.wireSupport_input, Finset.mem_singleton] at hidx; rw [hidx]
    | gate k => exact absurd ⟨idx, hidx, hge⟩ (hprev k (hu k rfl))
  subst hu_eq
  let j : Fin D := ⟨idx.val - 64, by omega⟩
  have hidxeq : idx = Fin.natAdd 64 j := Fin.ext (by simp [j, Fin.natAdd]; omega)
  rw [hidxeq] at hsupp htr
  have hu'O : wireUsesObs c u' :=
    ((wireUsesObs_union_iff hsupp).mp hr₀O).resolve_left (not_wireUsesObs_natAdd c j)
  refine ⟨j, u', ?_, fun x => by rw [htr x, Program.trace_input]⟩
  cases u' with
  | input i₁ =>
    obtain ⟨t, ht, hlt⟩ := hu'O
    rw [Program.wireSupport_input, Finset.mem_singleton] at ht; subst ht
    exact Or.inl ⟨⟨t.val, hlt⟩, rfl⟩
  | gate k =>
    exact Or.inr ⟨k, hu' k rfl, mem_G_obs.mpr ⟨hu'O, hprev k (hu' k rfl)⟩, rfl⟩

/-- When `G_guess = ∅`, the earliest mixed gate `r₀` combines a guess input with
either an observation input or an earlier obs-only gate. -/
lemma earliestMixGate_shape_noGuessGate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hGg : G_guess c = ∅) (hr₀ : r₀ ∈ G_mix c)
    (hmin : ∀ r ∈ G_mix c, r₀ ≤ r) :
    ∃ (isXor : Bool) (j : Fin D) (Y : Wire (64 + D) c.size),
      ((∃ i : Fin 64, Y = .input (Fin.castAdd D i)) ∨
        ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = .gate r') ∧
      ∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (.gate r₀) =
        boolBin isXor (x (Fin.natAdd 64 j)) (c.program.trace gf2Interp x Y) := by
  have hprev : ∀ k : Fin c.size, k < r₀ → ¬ wireUsesGuess c (.gate k) := by
    intro k hk hG
    by_cases hO : wireUsesObs c (.gate k)
    · exact absurd (hmin k (mem_G_mix.mpr ⟨hO, hG⟩)) (not_le.mpr hk)
    · have hkG : k ∈ G_guess c := mem_G_guess.mpr ⟨hO, hG⟩
      rw [hGg] at hkG; exact Finset.notMem_empty k hkG
  obtain ⟨hr₀O, hr₀G⟩ := mem_G_mix.mp hr₀
  obtain ⟨isXor, v, v', hv, hv', hsupp, htr⟩ :=
    gf2_gate_nonempty_cases c r₀ (Or.inl hr₀O)
  rcases (wireUsesGuess_union_iff hsupp).mp hr₀G with hvG | hv'G
  · obtain ⟨j, Y, hY, htrY⟩ :=
      earliestMixGate_arg_split c hr₀O hprev isXor hv hv' hsupp htr hvG
    exact ⟨isXor, j, Y, hY, htrY⟩
  · obtain ⟨j, Y, hY, htrY⟩ :=
      earliestMixGate_arg_split c hr₀O hprev isXor hv' hv
        (by rw [hsupp, Finset.union_comm])
        (fun x => (htr x).trans (boolBin_comm isXor _ _)) hv'G
    exact ⟨isXor, j, Y, hY, htrY⟩

/-- If `G_const = G_guess = ∅`, `|G_obs| = 1`, and `r'` precedes the earliest
mixed gate `r₀`, then no gate precedes `r'` (so `r'.val = 0`). -/
lemma obsGate_before_earliestMix_val_zero {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r' r₀ : Fin c.size} (hGc : G_const c = ∅) (hGg : G_guess c = ∅)
    (hGo : (G_obs c).card = 1) (hr'O : r' ∈ G_obs c) (hr'lt : r' < r₀)
    (hmin : ∀ r ∈ G_mix c, r₀ ≤ r) : r'.val = 0 := by
  by_contra hne
  let k : Fin c.size := ⟨0, by omega⟩
  have hkr' : k < r' := by show (0 : ℕ) < r'.val; omega
  have hklt : k < r₀ := lt_trans hkr' hr'lt
  by_cases hG : wireUsesGuess c (.gate k)
  · by_cases hO : wireUsesObs c (.gate k)
    · exact absurd (hmin k (mem_G_mix.mpr ⟨hO, hG⟩)) (not_le.mpr hklt)
    · have hkG : k ∈ G_guess c := mem_G_guess.mpr ⟨hO, hG⟩
      rw [hGg] at hkG; exact Finset.notMem_empty k hkG
  · by_cases hO : wireUsesObs c (.gate k)
    · have hkO : k ∈ G_obs c := mem_G_obs.mpr ⟨hO, hG⟩
      have heq := Finset.card_le_one.mp (le_of_eq hGo) k hkO r' hr'O
      rw [heq] at hkr'; exact lt_irrefl _ hkr'
    · have hkC : k ∈ G_const c := mem_G_const.mpr ⟨hO, hG⟩
      rw [hGc] at hkC; exact Finset.notMem_empty k hkC

/-- An obs-only gate at index `0` computes `boolBin` of two observation inputs. -/
lemma obsGate_zero_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r' : Fin c.size} (hr'0 : r'.val = 0) (hr'O : r' ∈ G_obs c) :
    ∃ (isXor : Bool) (p q : Fin 64), ∀ x : Fin (64 + D) → Bool,
      c.program.trace gf2Interp x (.gate r') =
        boolBin isXor (x (Fin.castAdd D p)) (x (Fin.castAdd D q)) := by
  obtain ⟨ho, hng⟩ := mem_G_obs.mp hr'O
  rcases guessFree_gate_cases c r' hng with ⟨hemp, _⟩ | ⟨isXor, v, v', htr, hv, hv'⟩
  · exact (wireUsesObs_empty_false hemp ho).elim
  · have hIn : ∀ {u : Wire (64 + D) c.size},
        ((∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
          ∃ j : Fin c.size, u = .gate j ∧ j < r' ∧ j ∈ G_const c ∪ G_obs c) →
        ∃ i : Fin 64, u = .input (Fin.castAdd D i) := by
      rintro u (h | ⟨j, _, hlt, _⟩)
      · exact h
      · have : j.val < r'.val := hlt; omega
    obtain ⟨p, rfl⟩ := hIn hv
    obtain ⟨q, rfl⟩ := hIn hv'
    exact ⟨isXor, p, q, fun x => by simpa [Program.trace_input] using htr x⟩

/-- When `G_const = ∅` and `G_guess = {γ}`, gate `γ` computes `boolBin` of two guess inputs. -/
lemma unique_guessGate_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) {γ : Fin c.size}
    (hGc : G_const c = ∅) (hGg : G_guess c = {γ}) :
    ∃ (isXor : Bool) (p q : Fin D), ∀ x : Fin (64 + D) → Bool,
      c.program.trace gf2Interp x (.gate γ) =
        boolBin isXor (x (Fin.natAdd 64 p)) (x (Fin.natAdd 64 q)) := by
  have hγmem : γ ∈ G_guess c := by rw [hGg]; exact Finset.mem_singleton_self γ
  obtain ⟨hγO, hγG⟩ := mem_G_guess.mp hγmem
  obtain ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩ :=
    gf2_gate_nonempty_cases c γ (Or.inr hγG)
  have harg : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = .gate k → k.val < γ.val) →
      c.program.wireSupport u ⊆ c.program.wireSupport (.gate γ) →
      ∃ j : Fin D, u = .input (Fin.natAdd 64 j) := by
    intro u hult hsub
    cases u with
    | gate k =>
      exfalso
      have hklt := hult k rfl
      have hkO : ¬ wireUsesObs c (.gate k) := fun ⟨i, hi, hlt⟩ => hγO ⟨i, hsub hi, hlt⟩
      by_cases hkG : wireUsesGuess c (.gate k)
      · have hk : k ∈ G_guess c := mem_G_guess.mpr ⟨hkO, hkG⟩
        rw [hGg, Finset.mem_singleton] at hk; omega
      · have hk : k ∈ G_const c := mem_G_const.mpr ⟨hkO, hkG⟩
        rw [hGc] at hk; exact Finset.notMem_empty k hk
    | input ι =>
      rcases inputIndex_obs_or_guess ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exfalso; apply hγO
        refine ⟨Fin.castAdd D i, hsub ?_, by simp⟩
        rw [Program.wireSupport_input]; exact Finset.mem_singleton_self _
      · exact ⟨j, rfl⟩
  obtain ⟨p, rfl⟩ := harg v hvlt (by rw [hsupp]; exact Finset.subset_union_left)
  obtain ⟨q, rfl⟩ := harg v' hv'lt (by rw [hsupp]; exact Finset.subset_union_right)
  exact ⟨isXor, p, q, fun x => by simpa [Program.trace_input] using htr x⟩

/--
Helper for `oneGuessGate_zero_on_S_guess`: when the unique guess-only gate `γ`
is itself an output `k₀`, any seed clearing all `S_guess` bits clears every
guess digit (and `γ`).
-/
lemma oneGuessGate_zero_of_output {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    {γ : Fin c.size} (hGg : G_guess c = {γ}) {k₀ : Fin 64} (hk₀ : c.outputs k₀ = .gate γ)
    (isXor : Bool) (p q : Fin (digitWidth rs))
    (hγval : ∀ w : u64, W.tr w (.gate γ) = boolBin isXor (W.digit w p) (W.digit w q)) :
    ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
      (∀ j : Fin (digitWidth rs), W.digit w j = false) ∧ W.tr w (.gate γ) = false := by
  have hγmem : γ ∈ G_guess c := by rw [hGg]; exact Finset.mem_singleton_self γ
  have hk₀S : k₀ ∈ S_guess c := mem_S_guess.mpr (by rw [hk₀]; exact mem_G_guess.mp hγmem)
  have hTin : ∀ k ∈ (S_guess c).erase k₀, ∃ j : Fin (digitWidth rs),
      c.outputs k = .input (Fin.natAdd 64 j) := by
    intro k hk
    obtain ⟨hne, hkS⟩ := Finset.mem_erase.mp hk
    rcases S_guess_output_shape c k hkS with h | ⟨r, hr, hout⟩
    · exact h
    · rw [hGg, Finset.mem_singleton] at hr; subst hr
      exact absurd (hinj (hout.trans hk₀.symm)) hne
  let Cov := Finset.univ.filter (fun j : Fin (digitWidth rs) =>
    ∃ k ∈ (S_guess c).erase k₀, c.outputs k = .input (Fin.natAdd 64 j))
  have hCovCard : ((S_guess c).erase k₀).card ≤ Cov.card :=
    guessInput_cover_card_le c hinj _ hTin
  have hTcard : ((S_guess c).erase k₀).card + 1 = digitWidth rs := by
    rw [Finset.card_erase_of_mem hk₀S]
    have := Finset.card_pos.mpr ⟨k₀, hk₀S⟩; omega
  have hunc : (Finset.univ \ Cov).card ≤ 1 := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin]; omega
  have hC : ∀ j ∈ Cov, ∃ m ∈ S_guess c, m ≠ k₀ ∧ ∀ x : u64, W.digit x j = x.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmT, hm⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hne, hmS⟩ := Finset.mem_erase.mp hmT
    exact ⟨m, hmS, hne, W.digit_of_output hm⟩
  have hCe : ∀ j ∈ Cov, W.digit (BitVec.twoPow 64 k₀.val) j = false := by
    intro j hj; obtain ⟨m, _, hne, hm⟩ := hC j hj
    rw [hm, twoPow_getLsbD_ne k₀ m hne]
  intro w hw
  have hCw : ∀ j ∈ Cov, W.digit w j = false := by
    intro j hj; obtain ⟨m, hmS, _, hm⟩ := hC j hj; rw [hm, hw m hmS]
  refine ⟨fun j => ?_, by rw [W.tr_gate_of_output hk₀ w, hw k₀ hk₀S]⟩
  by_cases hj : j ∈ Cov
  · exact hCw j hj
  · have hall : ∀ j', j' ≠ j → j' ∈ Cov := fun j' hne => by
      by_contra hj'
      exact hne (Finset.card_le_one.mp hunc j'
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj'⟩) j
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩))
    have hide := (W.tr_gate_of_output hk₀ (BitVec.twoPow 64 k₀.val)).symm.trans
      (hγval (BitVec.twoPow 64 k₀.val))
    rw [twoPow_getLsbD_self k₀] at hide
    have hidw := (W.tr_gate_of_output hk₀ w).symm.trans (hγval w)
    rw [hw k₀ hk₀S] at hidw
    by_cases hp : p = j <;> by_cases hq : q = j
    · subst hp; subst hq
      cases isXor
      · simp only [boolBin_false, Bool.and_self] at hidw; exact hidw.symm
      · simp only [boolBin_true, Bool.xor_self] at hide; exact Bool.noConfusion hide
    · subst hp
      rw [hCe q (hall q hq)] at hide; rw [hCw q (hall q hq)] at hidw
      cases isXor
      · simp only [boolBin_false, Bool.and_false] at hide; exact Bool.noConfusion hide
      · simp only [boolBin_true, Bool.xor_false] at hidw; exact hidw.symm
    · subst hq
      rw [hCe p (hall p hp)] at hide; rw [hCw p (hall p hp)] at hidw
      cases isXor
      · simp only [boolBin_false, Bool.false_and] at hide; exact Bool.noConfusion hide
      · simp only [boolBin_true, Bool.false_xor] at hidw; exact hidw.symm
    · rw [hCe p (hall p hp), hCe q (hall q hq)] at hide
      cases isXor
      · simp only [boolBin_false, Bool.and_self] at hide; exact Bool.noConfusion hide
      · simp only [boolBin_true, Bool.xor_self] at hide; exact Bool.noConfusion hide

/--
When `|S_guess| = D` and `G_guess = {γ}` with `γ` computing `boolBin` of guess
inputs `p, q`, any seed that clears every bit of `S_guess` forces every guess
digit and gate `γ` to `false`.
-/
lemma oneGuessGate_zero_on_S_guess {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    {γ : Fin c.size} (hGg : G_guess c = {γ})
    (isXor : Bool) (p q : Fin (digitWidth rs))
    (hγval : ∀ w : u64, W.tr w (.gate γ) = boolBin isXor (W.digit w p) (W.digit w q)) :
    ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
      (∀ j : Fin (digitWidth rs), W.digit w j = false) ∧ W.tr w (.gate γ) = false := by
  by_cases hγout : ∃ k₀, c.outputs k₀ = .gate γ
  · obtain ⟨k₀, hk₀⟩ := hγout
    exact oneGuessGate_zero_of_output W hinj hguessD hGg hk₀ isXor p q hγval
  · push Not at hγout
    have hSin : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
        c.outputs k = .input (Fin.natAdd 64 j) := by
      intro k hk
      rcases S_guess_output_shape c k hk with h | ⟨r, hr, hout⟩
      · exact h
      · rw [hGg, Finset.mem_singleton] at hr; subst hr; exact absurd hout (hγout k)
    have hcov := S_guess_covers_guess_inputs_of_input c hinj hguessD hSin
    intro w hw
    have hall : ∀ j : Fin (digitWidth rs), W.digit w j = false := by
      intro j
      obtain ⟨k, hk, hkj⟩ := hcov j
      rw [W.digit_of_output hkj w, hw k hk]
    refine ⟨hall, ?_⟩
    rw [hγval w, hall p, hall q]
    cases isXor <;> rfl

/--
When `G_const = G_obs = ∅`, `G_guess = {γ}`, and `r₀` is minimal in `G_mix`,
every wire before `r₀` is either an observation input, or obs-free and equal to
`.gate γ` or a guess input.
-/
lemma earliestMixGate_arg_of_oneGuessGate {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {γ r₀ : Fin c.size} (hGc : G_const c = ∅) (hGo : G_obs c = ∅) (hGg : G_guess c = {γ})
    (hmin : ∀ r ∈ G_mix c, r₀ ≤ r) (u : Wire (64 + D) c.size)
    (hu : ∀ k : Fin c.size, u = .gate k → k.val < r₀.val) :
    (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
    (¬ wireUsesObs c u ∧ (u = .gate γ ∨ ∃ j : Fin D, u = .input (Fin.natAdd 64 j))) := by
  cases u with
  | input ι =>
    rcases inputIndex_obs_or_guess ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨not_wireUsesObs_natAdd c j, Or.inr ⟨j, rfl⟩⟩
  | gate k =>
    have hklt := hu k rfl
    have hkO : ¬ wireUsesObs c (.gate k) := by
      intro hO
      by_cases hG : wireUsesGuess c (.gate k)
      · exact absurd (hmin k (mem_G_mix.mpr ⟨hO, hG⟩)) (not_le.mpr hklt)
      · have hk : k ∈ G_obs c := mem_G_obs.mpr ⟨hO, hG⟩
        rw [hGo] at hk; exact Finset.notMem_empty k hk
    have hkγ : k = γ := by
      by_cases hG : wireUsesGuess c (.gate k)
      · have hk : k ∈ G_guess c := mem_G_guess.mpr ⟨hkO, hG⟩
        rw [hGg, Finset.mem_singleton] at hk; exact hk
      · have hk : k ∈ G_const c := mem_G_const.mpr ⟨hkO, hG⟩
        rw [hGc] at hk; exact (Finset.notMem_empty k hk).elim
    exact Or.inr ⟨hkO, Or.inl (congrArg Wire.gate hkγ)⟩

/-! ## Layer 4: Thin regime-impossibility orchestrators & `example_1_0` -/

/-- Any output wired directly to an observation input must be one of the low 4 bits. -/
lemma obsInput_output_lt_four {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} {i : Fin (64 + digitWidth rs)}
    (hk : c.outputs k = Wire.input i) (hi : i.val < 64) : k.val < 4 := by
  by_contra hlt4
  have h4 : 4 ≤ k.val := Nat.le_of_not_lt hlt4
  let W := hinv.witness
  have hi_eq : i = Fin.castAdd (digitWidth rs) ⟨i.val, hi⟩ := Fin.ext rfl
  exact obs_ne_highBit hobs ⟨i.val, hi⟩ k h4 (fun w => by
    have hbit := W.tr_output w k
    rw [hk, hi_eq, W.tr_obs w ⟨i.val, hi⟩] at hbit
    exact hbit)

/--
An obs-only gate with at most one earlier constant/obs-only gate can output a
high bit (`k ≥ 4`) only when `k = 4` and an earlier constant gate exists.
-/
lemma obsGate_cone_output_four {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} (hk : 4 ≤ k.val) {r : Fin c.size}
    (hout : c.outputs k = .gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r := by
  let W := hinv.witness
  have hH : ∀ w : u64, W.tr w (.gate r) = w.getLsbD k.val := W.tr_gate_of_output hout
  have hIN := fun w i => inputWires_obs_bit rs (obs w) (W.guess w) i
  rcases obsGate_small_cone_shapes c r hr hsmall with
      ⟨L, b, hL, hb, hf⟩ | ⟨i, Y, hf⟩ | ⟨i, j, l, hf⟩
  · obtain ⟨hk4, hbt⟩ := obs_affine_ne_bit hobs L (by omega) b k hk (fun w => by
      rw [← hH w, InvWitness.tr, hf]; simp only [InvWitness.env, hIN])
    exact ⟨hk4, hb hbt⟩
  · exact absurd (fun w => by rw [← hH w, InvWitness.tr, hf, InvWitness.env, hIN])
      (obs_and_ne_highBit hobs i k hk (fun w => Y (W.env w)))
  · exact (obs_and_xor_ne_highBit hobs i j l k hk (fun w => by
      rw [← hH w, InvWitness.tr, hf]; simp only [InvWitness.env, hIN])).elim

/-- A guess-free gate whose gate arguments are the bit-4 output gate or `const`
lines cannot output a bit `k ≥ 5`. -/
lemma obsGate_after_w4_not_high {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) {k : Fin 64} (hk : 5 ≤ k.val) {r : Fin c.size}
    (hout : c.outputs k = Wire.gate r) (hr : ¬ wireUsesGuess c (Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Wire.gate j →
      c.outputs 4 = Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b) :
    False := by
  let W := hinv.witness
  exact gf2Gate_atoms_ne_highBit hobs k hk (c.program.lines r).op
    (fun a w => W.tr w ((c.program.lines r).wires a))
    (fun a => w4ConstGate_arg_atoms W r hr hargs a)
    (fun w => (program_trace_gate c.program (W.env w) r).symm.trans (W.tr_gate_of_output hout w))

/-- A size-≤3 inverting circuit has at most one obs-only output at bit `≥ 4`. -/
lemma obsGates_three_high_card_le_one {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1 := by
  set T := (S_obs c).filter (fun k => 4 ≤ k.val)
  have hTgate := high_obs_output_is_gate c (fun _ _ hk hi => obsInput_output_lt_four hobs hinv hk hi)
  have key : ∀ {ka kb : Fin 64} {ra rb : Fin c.size}, ka ∈ T → kb ∈ T → ka ≠ kb →
      c.outputs ka = .gate ra → c.outputs kb = .gate rb →
      ra ∈ G_obs c → rb ∈ G_obs c → ra < rb → False := by
    intro ka kb ra rb hka hkb hkab houta houtb hra hrb hlt
    have hlt' : ra.val < rb.val := hlt
    have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt hsize
    have hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < ra)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs s' hs'
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)
    obtain ⟨hka4, κ, hκ, hκlt⟩ :=
      obsGate_cone_output_four hobs hinv (Finset.mem_filter.mp hka).2 houta hra hsmall
    have hκlt' : κ.val < ra.val := hκlt
    have hκ0 : κ.val = 0 := by omega
    have hra1 : ra.val = 1 := by omega
    have hrb2 : rb.val = 2 := by omega
    have hkb5 : 5 ≤ kb.val := by
      have h4 : 4 ≤ kb.val := (Finset.mem_filter.mp hkb).2
      by_contra hcon; exact hkab (Fin.ext (by omega))
    have hκconst := gate_op_const_of_zero_no_support c hκ0 hκ
    have hargs : ∀ a (j : Fin c.size), (c.program.lines rb).wires a = .gate j →
        c.outputs 4 = .gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b := by
      intro a j hj
      have hjlt : j.val < rb.val := program_wire_gate_lt c.program rb a j hj
      by_cases hj1 : j.val = 1
      · left
        have hjra : j = ra := Fin.ext (by omega)
        have hka' : ka = 4 := Fin.ext (by rw [hka4]; rfl)
        rw [← hka', houta, hjra]
      · right; rw [show j = κ from Fin.ext (by omega)]; exact hκconst
    exact obsGate_after_w4_not_high hobs hinv hkb5 houtb (mem_G_obs.mp hrb).2 hargs
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  by_contra hne12
  obtain ⟨r₁, hr₁, ho₁⟩ := hTgate k₁ hk₁
  obtain ⟨r₂, hr₂, ho₂⟩ := hTgate k₂ hk₂
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · exact key hk₁ hk₂ hne12 ho₁ ho₂ hr₁ hr₂ h
  · exact hne12 (hinj (ho₁.trans ho₂.symm))
  · exact key hk₂ hk₁ (Ne.symm hne12) ho₂ ho₁ hr₂ hr₁ h

/--
An inverting circuit of size at most 3 with `rs.prod ≤ 2 ^ 58` must fall into
either the card-58 mixed regime (Subregime A or B) or the all-3-mixed-gates regime.
-/
lemma obsOnly_gate_bounds {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hle : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (((S_guess c).card = 58 ∧
      ((S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
       (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card))) ∨
     (S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) ∧
      (S_guess c).card = 57 ∧ (S_mix c).card = 3)) := by
  obtain ⟨hinj, hne, hcap⟩ := circuitInverts_basic hinv
  have hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = .input i → i.val < 64 → k.val < 4 :=
    fun _ _ hk hi => obsInput_output_lt_four hobs hinv hk hi
  have hsum := output_classes_card c hne
  have hmix := S_mix_card_le c hinj
  have hTgate := high_obs_output_is_gate c hlow
  have hT := card_le_of_outputs_are_gates c hinj _ _ hTgate
  have hobsT := S_obs_card_le_four_add_high c
  have hG := gate_classes_card c
  have hS58 : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (hcap.trans hle)
  refine ⟨hinj, hne, hcap, ?_⟩
  set T := (S_obs c).filter (fun k => 4 ≤ k.val)
  have hlowObs : ∀ k ∈ S_obs c, k ∉ T → k.val < 4 := fun k hk hkT => by
    by_contra h; exact hkT (Finset.mem_filter.mpr ⟨hk, by omega⟩)
  by_cases hA : 3 ≤ (G_const c).card + (G_obs c).card
  · exfalso
    have hT1 : T.card ≤ 1 := obsGates_three_high_card_le_one hobs hsize hinv hinj
    omega
  · have hC1 : ∀ k ∈ T, k.val = 4 ∧ 1 ≤ (G_const c).card := by
      intro k hk
      obtain ⟨r, hr, hout⟩ := hTgate k hk
      have hsmall := obsCone_card_le_one_of_lt_three c hr (by omega)
      obtain ⟨hk4', s, hs, _⟩ :=
        obsGate_cone_output_four hobs hinv (Finset.mem_filter.mp hk).2 hout hr hsmall
      exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
    by_cases hTne : T.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hTne
      have hnc : 1 ≤ (G_const c).card := (hC1 k₀ hk₀).2
      have hT1 : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
        Fin.ext (by rw [(hC1 a ha).1, (hC1 b hb).1])
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
      have hsub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) := fun k hk => by
        by_cases hkT : k ∈ T
        · have : k = 4 := Fin.ext (hC1 k hkT).1; simp [this]
        · exact (mem_fin64_lt5_iff k).mpr (by have := hlowObs k hk hkT; omega)
      have hcard5 := card_fin64_lt5
      have hSobs5 : (S_obs c).card = 5 := by have := Finset.card_le_card hsub; omega
      exact Or.inl ⟨by omega, Or.inl ⟨Finset.eq_of_subset_of_card_le hsub (by omega),
        by omega, by omega, by omega, by omega⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      have hTcard : T.card = 0 := by rw [hTne]; rfl
      have hsub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) := fun k hk =>
        (mem_fin64_lt4_iff k).mpr (hlowObs k hk (by rw [hTne]; exact Finset.notMem_empty k))
      have hcard4 := card_fin64_lt4
      by_cases h58 : (S_guess c).card = 58
      · exact Or.inl ⟨h58, Or.inr ⟨hsub, by omega⟩⟩
      · have hSobs4 : (S_obs c).card = 4 := by have := Finset.card_le_card hsub; omega
        exact Or.inr ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega, by omega⟩

/--
Subregime A (`S_obs = {0..4}`, 1 obs-only gate, 1 mixed gate, 0 guess-only gates):
the sole mixed gate combines a guess-input high bit `w_m` with either an
observation bit or `w_4`, contradicting `highBit_ne_bin_obs_or_w4`.
-/
lemma card58_regimeA_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False := by
  let W := hinv.witness
  obtain ⟨rm, hrm⟩ := Finset.card_eq_one.mp hGmix
  obtain ⟨ro, hro⟩ := Finset.card_eq_one.mp hGobs
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hSmix
  have hGg : G_guess c = ∅ := Finset.card_eq_zero.mp hGguess
  have h5 : ∀ k : Fin 64, k ∉ S_obs c → 5 ≤ k.val := fun k hk =>
    ge_five_of_notMem_lt5 (by rwa [← hobsSet])
  have hbmem : b ∈ S_mix c := by rw [hb]; exact Finset.mem_singleton_self b
  obtain ⟨r, hr, hbout⟩ := S_mix_output_is_gate c b hbmem
  rw [hrm, Finset.mem_singleton] at hr
  rw [hr] at hbout
  have hb5 : 5 ≤ b.val := h5 b (fun h => (mem_S_obs.mp h).2 (mem_S_mix.mp hbmem).2)
  have h4out : c.outputs 4 = .gate ro := by
    have h4mem : (4 : Fin 64) ∈ S_obs c := by rw [hobsSet]; exact (mem_fin64_lt5_iff 4).mpr (by decide)
    rcases S_obs_output_shape c 4 h4mem with ⟨i, hi⟩ | ⟨r', hr', hout⟩
    · have := obsInput_output_lt_four hobs hinv hi (by simp); omega
    · rw [hro, Finset.mem_singleton] at hr'; rwa [hr'] at hout
  have hcover := S_guess_covers_guess_inputs c hinj hGguess hguessD
  have hrmMem : rm ∈ G_mix c := by rw [hrm]; exact Finset.mem_singleton_self rm
  obtain ⟨hrmO, hrmG⟩ := mem_G_mix.mp hrmMem
  obtain ⟨isXor, u0, u1, h0, h1, hsupp, htr⟩ := gf2_gate_nonempty_cases c rm (Or.inl hrmO)
  have hO := (wireUsesObs_union_iff hsupp).mp hrmO
  have hG := (wireUsesGuess_union_iff hsupp).mp hrmG
  have hclose (j : Fin (digitWidth rs)) (u : Wire (64 + digitWidth rs) c.size)
      (hu : (∃ i : Fin 64, u = .input (Fin.castAdd (digitWidth rs) i)) ∨ u = .gate ro)
      (hrel : ∀ w : u64, w.getLsbD b.val = boolBin isXor (W.digit w j) (W.tr w u)) : False := by
    obtain ⟨m, hmS, hm⟩ := hcover j
    have hmb : m ≠ b := fun h => by rw [h, hbout] at hm; cases hm
    have hY : (∃ i : Fin 64, ∀ w, W.tr w u = (obs w).getLsbD i.val) ∨
        ∀ w, W.tr w u = w.getLsbD 4 :=
      hu.imp (fun ⟨i, hi⟩ => ⟨i, fun w => by rw [hi]; exact W.tr_obs w i⟩)
        (fun hro_eq w => by rw [hro_eq]; exact W.tr_gate_of_output h4out w)
    exact highBit_ne_bin_obs_or_w4 hobs hb5 hmb isXor (fun w => W.tr w u) hY
      (fun w => by rw [hrel w, W.digit_of_output hm w])
  rcases regimeA_arg_classify c hGg hrm hro u0 h0 with ⟨hn0, j, rfl⟩ | ⟨hn0, hy0⟩ <;>
    rcases regimeA_arg_classify c hGg hrm hro u1 h1 with ⟨hn1, j', rfl⟩ | ⟨hn1, hy1⟩
  · exact hO.elim hn0 hn1
  · exact hclose j u1 (hy1 (hO.resolve_left hn0)) (fun w => by
      rw [← W.tr_gate_of_output hbout w, InvWitness.tr, htr, ← InvWitness.tr, W.tr_guess])
  · exact hclose j' u0 (hy0 (hO.resolve_right hn1)) (fun w => by
      rw [← W.tr_gate_of_output hbout w, InvWitness.tr, htr, boolBin_comm, ← InvWitness.tr,
        W.tr_guess])
  · exact hG.elim hn0 hn1

/--
Subregime B1 (`G_guess = ∅`, earliest mixed gate `r₀` is output `a`): `r₀`
combines a covered guess bit `w_m` with either an observation input or an
index-0 obs-only gate, contradicting Layer-2 observation bounds.
-/
lemma card58_firstMixedOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hcount : (S_obs c).card + (S_mix c).card = 6)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)))
    (hsize : c.size ≤ 3) (hGguess : (G_guess c).card = 0)
    {r₀ : Fin c.size} (hleast : r₀ ∈ G_mix c ∧ ∀ r ∈ G_mix c, r₀ ≤ r)
    {a : Fin 64} (ha : c.outputs a = .gate r₀) : False := by
  let W := hinv.witness
  have hsum := gate_classes_card c
  have hmixle := S_mix_card_le c hinj
  have h4 := card_fin64_lt4
  have hobsLe4 : (S_obs c).card ≤ 4 := h4 ▸ Finset.card_le_card hobsSub
  have hGg0 : G_guess c = ∅ := Finset.card_eq_zero.mp hGguess
  obtain ⟨isXor, j, Y, hY, htr⟩ :=
    earliestMixGate_shape_noGuessGate c hGg0 hleast.1 hleast.2
  obtain ⟨m, hmS, hm⟩ := S_guess_covers_guess_inputs c hinj hGguess hguessD j
  have haO : a ∉ S_obs c := fun h => (mem_S_obs.mp h).2 (by rw [ha]; exact (mem_G_mix.mp hleast.1).2)
  have hmO : m ∉ S_obs c := fun h => (mem_S_guess.mp hmS).1 (mem_S_obs.mp h).1
  have ham : a ≠ m := fun h => by rw [h, hm] at ha; cases ha
  have hmain : ∀ w : u64, w.getLsbD a.val = boolBin isXor (w.getLsbD m.val) (W.tr w Y) := fun w => by
    rw [← W.tr_gate_of_output ha w, InvWitness.tr, htr, ← InvWitness.tr,
      show W.env w (Fin.natAdd 64 j) = W.digit w j from inputWires_natAdd ..,
      W.digit_of_output hm w]
  cases isXor
  · exact highBit_ne_bit_and ham.symm (fun w => W.tr w Y) hmain
  · rcases hY with ⟨i, rfl⟩ | ⟨r', hr'lt, hr'O, rfl⟩
    · have hpos : 4 ≤ a.val ∨ 4 ≤ m.val := by
        by_contra hcon
        push Not at hcon
        have hsub : insert a (insert m (S_obs c)) ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact (mem_fin64_lt4_iff k).mpr hcon.1
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact (mem_fin64_lt4_iff k).mpr hcon.2
          exact hobsSub hk
        have haM : a ∉ insert m (S_obs c) := by rw [Finset.mem_insert, not_or]; exact ⟨ham, haO⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem haM, Finset.card_insert_of_notMem hmO, h4] at hcard
        omega
      exact obs_xor_ne_bits hobs i a m hpos (fun w =>
        bool_xor_eq_right (by simpa [W.tr_obs] using hmain w))
    · have hGo1 : 1 ≤ (G_obs c).card := Finset.card_pos.mpr ⟨r', hr'O⟩
      have hGo : (G_obs c).card = 1 := by omega
      have hGc0 : G_const c = ∅ := Finset.card_eq_zero.mp (by omega)
      have hSeq : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) :=
        Finset.eq_of_subset_of_card_le hobsSub (by omega)
      have ha4 : 4 ≤ a.val := ge_four_of_notMem_lt4 (by rwa [← hSeq])
      have hm4 : 4 ≤ m.val := ge_four_of_notMem_lt4 (by rwa [← hSeq])
      have hr'0 := obsGate_before_earliestMix_val_zero c hGc0 hGg0 hGo hr'O hr'lt hleast.2
      obtain ⟨isXor', p, q, htr'⟩ := obsGate_zero_shape c hr'0 hr'O
      have hmain' : ∀ w : u64,
          boolBin isXor' ((obs w).getLsbD p.val) ((obs w).getLsbD q.val) =
            (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w => by
        have hw := hmain w
        rw [boolBin_true, InvWitness.tr, htr', InvWitness.env,
          inputWires_obs_bit, inputWires_obs_bit] at hw
        exact bool_xor_eq_right hw
      cases isXor'
      · exact obs_and_ne_xor_highBits hobs p q a m ham ha4 hm4 hmain'
      · exact obs_pair_xor_ne_highBits hobs p q a m ha4 hm4 ham hmain'

/--
Subregime B2 (`G_mix = univ`, `c.size > 1`, gate 1 is output `a`): every guess
input is covered by `S_guess`, so gate 0 and gate 1 reduce directly to
`gate1_covered_and_impossible` / `gate1_covered_xor_impossible`.
-/
lemma card58_secondGateOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGmix : G_mix c = Finset.univ) (h1 : 1 < c.size)
    {a : Fin 64} (ha : c.outputs a = .gate ⟨1, h1⟩) : False := by
  let W := hinv.witness
  have hGguess : (G_guess c).card = 0 := by
    have hsum := gate_classes_card c
    have hGm : (G_mix c).card = c.size := by rw [hGmix, Finset.card_univ, Fintype.card_fin]
    omega
  have hhigh : ∀ k : Fin 64, wireUsesGuess c (c.outputs k) → 4 ≤ k.val := fun k hk =>
    ge_four_of_notMem_lt4 (by rw [← hobsSet]; exact fun h => (mem_S_obs.mp h).2 hk)
  let r₀ : Fin c.size := ⟨0, by omega⟩
  let r₁ : Fin c.size := ⟨1, h1⟩
  have hr₀mix : r₀ ∈ G_mix c := by rw [hGmix]; exact Finset.mem_univ _
  have hr₁mix : r₁ ∈ G_mix c := by rw [hGmix]; exact Finset.mem_univ _
  have ha4 : 4 ≤ a.val := hhigh a (by rw [ha]; exact (mem_G_mix.mp hr₁mix).2)
  have hcov := S_guess_covers_guess_inputs c hinj hGguess hguessD
  have hU : ∀ j : Fin (digitWidth rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val := fun j => by
    obtain ⟨m, hm, hmo⟩ := hcov j
    exact ⟨m, hhigh m (mem_S_guess.mp hm).2, (fun h => by rw [h, ha] at hmo; cases hmo),
      W.digit_of_output hmo⟩
  obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape c rfl hr₀mix
  have hg0 : ∀ w : u64, W.tr w (.gate r₀) =
      boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w j₀) := fun w => by
    rw [InvWitness.tr, htr₀, InvWitness.env, inputWires_obs_bit, inputWires_guess_bit]
  obtain ⟨decomp⟩ := gate1_mixed_decomp c (r₀ := r₀) (r₁ := r₁) rfl rfl hr₁mix
  have hval : ∀ w : u64, w.getLsbD a.val =
      boolBin decomp.isXor
        (decomp.pair.arg0.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w j₀))
          obs W.digit w)
        (decomp.pair.arg1.eval (fun w => boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w j₀))
          obs W.digit w) := fun w => by
    rw [← W.tr_gate_of_output ha w, decomp.eval_eq W _ hg0 w]
  cases his : decomp.isXor
  · exact gate1_covered_and_impossible hobs ha4 hU isXor₀ i₀ j₀ decomp.pair.arg0 decomp.pair.arg1
      (fun w => by
        have this := hval w
        rwa [his, boolBin_false] at this)
  · exact gate1_covered_xor_impossible hobs ha4 hU isXor₀ i₀ j₀ decomp.pair
      (fun w => by
        have this := hval w
        rwa [his, boolBin_true] at this)

/--
Subregime B3 (`|G_guess| = 1`, `|G_mix| = 2`, both mixed gates are outputs):
the unique guess-only gate `γ` and all guess digits vanish whenever every bit of
`S_guess` is clear, so the earliest mixed gate contradicts `obs_bin_zeroOnLow_ne_highBit`.
-/
lemma card58_oneGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hsize : c.size ≤ 3) (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
    (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False := by
  let W := hinv.witness
  have hsum := gate_classes_card c
  have hGc : G_const c = ∅ := Finset.card_eq_zero.mp (by omega)
  have hGo : G_obs c = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨γ, hγ⟩ := Finset.card_eq_one.mp hGguess
  obtain ⟨isXor, p, q, hγtr⟩ := unique_guessGate_shape c hGc hγ
  have hZ := oneGuessGate_zero_on_S_guess W hinj hguessD hγ isXor p q (fun w => by
    rw [InvWitness.tr, hγtr, InvWitness.env, inputWires_guess_bit, inputWires_guess_bit])
  have hne : (G_mix c).Nonempty := Finset.card_pos.mp (by omega)
  let r₀ := (G_mix c).min' hne
  have hr₀ : r₀ ∈ G_mix c := Finset.min'_mem _ hne
  have hmin : ∀ r ∈ G_mix c, r₀ ≤ r := fun r hr => Finset.min'_le _ r hr
  obtain ⟨a, ha⟩ := hhit r₀ hr₀
  obtain ⟨hr₀O, hr₀G⟩ := mem_G_mix.mp hr₀
  have h4 : ∀ k : Fin 64, k ∉ S_obs c → 4 ≤ k.val := fun k hk =>
    ge_four_of_notMem_lt4 (by rwa [← hobsSet])
  have ha4 : 4 ≤ a.val := h4 a (fun h => (mem_S_obs.mp h).2 (by rw [ha]; exact hr₀G))
  have hS : ∀ k ∈ S_guess c, 4 ≤ k.val ∧ k ≠ a := fun k hk =>
    ⟨h4 k (fun h => (mem_S_guess.mp hk).1 (mem_S_obs.mp h).1),
     fun h => (mem_S_guess.mp hk).1 (by rw [h, ha]; exact hr₀O)⟩
  obtain ⟨isXor', v, v', hvlt, hv'lt, hsupp, htr⟩ :=
    gf2_gate_nonempty_cases c r₀ (Or.inl hr₀O)
  have hvanish : ∀ u : Wire (64 + digitWidth rs) c.size,
      (u = .gate γ ∨ ∃ j : Fin (digitWidth rs), u = .input (Fin.natAdd 64 j)) →
      ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) → W.tr w u = false := by
    rintro u (rfl | ⟨j, rfl⟩) w hw
    · exact (hZ w hw).2
    · rw [W.tr_guess]; exact (hZ w hw).1 j
  rcases earliestMixGate_arg_of_oneGuessGate c hGc hGo hγ hmin v hvlt with
      ⟨i, rfl⟩ | ⟨hvO, hvU⟩ <;>
    rcases earliestMixGate_arg_of_oneGuessGate c hGc hGo hγ hmin v' hv'lt with
      ⟨i', rfl⟩ | ⟨hv'O, hv'U⟩
  · exact ((wireUsesGuess_union_iff hsupp).mp hr₀G).elim
      (not_wireUsesGuess_castAdd c i) (not_wireUsesGuess_castAdd c i')
  · exact obs_bin_zeroOnLow_ne_highBit hobs (S_guess c) ha4 hS isXor' (fun w => W.tr w v')
      (hvanish v' hv'U) (fun w => by
        rw [← W.tr_gate_of_output ha w, InvWitness.tr, htr, ← InvWitness.tr, W.tr_obs])
  · exact obs_bin_zeroOnLow_ne_highBit hobs (S_guess c) ha4 hS isXor' (fun w => W.tr w v)
      (hvanish v hvU) (fun w => by
        rw [← W.tr_gate_of_output ha w, InvWitness.tr, htr, boolBin_comm, ← InvWitness.tr,
          W.tr_obs])
  · exact ((wireUsesObs_union_iff hsupp).mp hr₀O).elim hvO hv'O

/--
The card-58 mixed regime (`|S_guess| = digitWidth rs = 58`) is impossible:
Subregime A delegates to `card58_regimeA_impossible`, and Subregime B splits on
whether a guess-only gate exists (`B3`) and whether the earliest mixed gate is
an output (`B1` vs `B2`).
-/
lemma mixed_regime_card58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hw : digitWidth rs = 58) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hguess : (S_guess c).card = 58)
    (hreg :
      (S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
      (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card)) :
    False := by
  have hsum := gate_classes_card c
  have hcount64 := output_classes_card c hnonconst
  have hguessD : (S_guess c).card = digitWidth rs := by rw [hguess, hw]
  have hcount : (S_obs c).card + (S_mix c).card = 6 := by omega
  have hmixle := S_mix_card_le c hinj
  rcases hreg with ⟨hobsSet, hGobs, hGguess, hGmix, hSmix⟩ | ⟨hobsSub, hGmix2⟩
  · exact card58_regimeA_impossible hobs hinv hinj hguessD hobsSet hGobs hGguess hGmix hSmix
  · have h4 := card_fin64_lt4
    have hobs4 : (S_obs c).card ≤ 4 := h4 ▸ Finset.card_le_card hobsSub
    have hobsEq : (S_obs c).card = 4 → S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) :=
      fun h => Finset.eq_of_subset_of_card_le hobsSub (by omega)
    by_cases hG : (G_guess c).card = 0
    · have hne : (G_mix c).Nonempty := Finset.card_pos.mp (by omega)
      let r₀ := (G_mix c).min' hne
      have hr₀ : r₀ ∈ G_mix c := Finset.min'_mem _ hne
      have hmin : ∀ r ∈ G_mix c, r₀ ≤ r := fun r hr => Finset.min'_le _ r hr
      by_cases hout0 : ∃ a, c.outputs a = .gate r₀
      · obtain ⟨a, ha⟩ := hout0
        exact card58_firstMixedOutput_impossible hobs hinv hinj hguessD hcount hobsSub hsize hG
          ⟨hr₀, hmin⟩ ha
      · push Not at hout0
        have h1 := S_mix_card_add_unused_le c hinj {r₀}
          (Finset.singleton_subset_iff.mpr hr₀)
          (fun r hr k => by
            rw [Finset.mem_singleton] at hr
            subst hr
            exact hout0 k)
        rw [Finset.card_singleton] at h1
        have hGmix3 : (G_mix c).card = 3 := by omega
        have hsize3 : c.size = 3 := by omega
        have huniv : G_mix c = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hGmix3, Fintype.card_fin, hsize3])
        have hr₀val : r₀.val = 0 := by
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
        exact card58_secondGateOutput_impossible hobs hinv hinj hguessD (hobsEq (by omega))
          huniv (by omega) ha
    · have hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r := fun r hr => by
        by_contra hno
        push Not at hno
        have h1 := S_mix_card_add_unused_le c hinj {r}
          (Finset.singleton_subset_iff.mpr hr)
          (fun r' hr' k => by
            rw [Finset.mem_singleton] at hr'
            subst hr'
            exact hno k)
        rw [Finset.card_singleton] at h1
        omega
      exact card58_oneGuessGate_impossible hobs hinv hinj hguessD (hobsEq (by omega)) hsize
        (by omega) (by omega) hhit

/--
All-three-mixed-gates regime (`|S_mix| = 3`, `c.size ≤ 3`, `S_obs = {0,1,2,3}`,
`rs.prod ≤ 2 ^ (|S_guess| + 1)`): gates 0 and 1 each require an extra guess
wire outside `J = guessInIndices c`. If `digitWidth rs ≤ |J| + 1` those two
wires coincide and contradict `obs_extra_wire_pair_impossible`; otherwise
all-ones forcing clears the gate-0 extra wire on a high-ones witness.
-/
lemma mixed_allThree_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps obs)
    (hprod : rs.prod ≤ 2 ^ ((S_guess c).card + 1)) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 3) : False := by
  let W := hinv.witness
  have hsum := gate_classes_card c
  have hmixle := S_mix_card_le c hinj
  have hsize3 : c.size = 3 := by omega
  have hGguess : (G_guess c).card = 0 := by omega
  have hGmix : G_mix c = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hge4 : ∀ k : Fin 64, wireUsesGuess c (c.outputs k) → 4 ≤ k.val := fun k hk =>
    ge_four_of_notMem_lt4 (by rw [← hobsSet]; exact fun h => (mem_S_obs.mp h).2 hk)
  let r₀ : Fin c.size := ⟨0, by omega⟩
  let r₁ : Fin c.size := ⟨1, by omega⟩
  obtain ⟨a, haS, hoa⟩ := mix_outputs_onto_gates c hinj (by omega) r₀
  obtain ⟨b, hbS, hob⟩ := mix_outputs_onto_gates c hinj (by omega) r₁
  have ha : 4 ≤ a.val := hge4 a (mem_S_mix.mp haS).2
  have hb : 4 ≤ b.val := hge4 b (mem_S_mix.mp hbS).2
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
    (fun j hj => let ⟨m, hm4, hma, _, hmw⟩ := hJw j hj; ⟨m, hm4, hma, hmw⟩) isXor₀ i₀ α₀
    (fun w => by
      rw [← W.tr_gate_of_output hoa w, InvWitness.tr, htr₀, InvWitness.env,
        inputWires_obs_bit, inputWires_guess_bit])
  obtain ⟨decomp⟩ :=
    gate1_mixed_decomp c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  obtain ⟨α₁, hα₁, h1⟩ := gate1_extra_wire hobs hb hab
    (fun j hj => let ⟨m, hm4, _, hmb, hmw⟩ := hJw j hj; ⟨m, hm4, hmb, hmw⟩)
    decomp.isXor decomp.pair (fun w => by
      rw [← W.tr_gate_of_output hob w, decomp.eval_eq W _ (W.tr_gate_of_output hoa) w])
  have hJcard : (guessInIndices c).card = (S_guess c).card :=
    guessInIndices_card_eq c hinj hGguess
  rcases digitBits_allOnes_forcing rs (S_guess c).card (guessInIndices c) hprod hJcard with
      hD | hF
  · have heq := eq_of_two_notMem_of_card_le hα₀ hα₁ (by omega)
    subst heq
    exact obs_extra_wire_pair_impossible hobs ha hb hab (fun w => W.digit w α₀) h0 h1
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
  obtain ⟨rs, hrs, c, hsize, heval⟩ := concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 0) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps (decorationObs 1 0) := decorationSeed_empirical_props
  obtain ⟨hinj, hnonconst, hcap, hsplit⟩ := obsOnly_gate_bounds hobs hprod_le hsize hinv
  rcases hsplit with ⟨hcard58, hreg⟩ | ⟨hobsSet, hguessCard, hmixCard⟩
  · have hw58 := digitWidth_of_prod_eq_two_pow rs 58 (by rw [hcard58] at hcap; omega)
    exact mixed_regime_card58_impossible hobs hw58 hsize hinv hinj hnonconst hcard58 hreg
  · exact mixed_allThree_impossible hobs (by rw [hguessCard]; exact hprod_le)
      hsize hinv hinj hobsSet hmixCard
