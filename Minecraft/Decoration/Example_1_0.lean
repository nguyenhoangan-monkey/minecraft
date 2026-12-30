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

lemma twoPow_getLsbD {w : ℕ} (k m : Fin w) :
    (BitVec.twoPow w k.val).getLsbD m.val = decide (m = k) := by
  rw [BitVec.getLsbD_twoPow]
  simp [Fin.ext_iff, eq_comm]

lemma highBit_ne_bit_and {w : ℕ} {b m : Fin w} (hmb : m ≠ b) (Y : BitVec w → Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = (x.getLsbD m.val && Y x) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hmb, Bool.false_and] at h'
  exact Bool.noConfusion h'

lemma highBit_ne_boolBin_bits {w : ℕ} {a b m : Fin w} (hab : a ≠ b) (hmb : m ≠ b) (isXor : Bool) :
    ¬ ∀ x : BitVec w, x.getLsbD b.val = boolBin isXor (x.getLsbD a.val) (x.getLsbD m.val) := by
  intro h
  have h' := h (BitVec.twoPow w b.val)
  simp only [twoPow_getLsbD, decide_true, decide_eq_false hab, decide_eq_false hmb] at h'
  cases isXor <;> exact Bool.noConfusion h'

def lowBits (n : ℕ) : Finset (Fin 64) := Finset.univ.filter (·.val < n)

lemma mem_lowBits {n : ℕ} {k : Fin 64} : k ∈ lowBits n ↔ k.val < n := by simp [lowBits]

lemma card_lowBits {n : ℕ} (hn : n ≤ 64) : (lowBits n).card = n :=
  Fin.card_filter_val_lt.trans (min_eq_right hn)

def weight {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => f i = true)).card

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

lemma seed64_getLsbD_hi (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
    (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
  have hofNat : ∀ n < 2 ^ 5, (BitVec.ofNat 64 n).getLsbD k = false := fun n hn => by
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two hk5)),
      Bool.and_false]
  unfold seed64
  split_ifs with h
  · rw [hofNat _ (by omega), decide_eq_false (by omega)]
  · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hofNat _ (by omega),
      decide_eq_true hk, Bool.xor_false, decide_eq_true (by omega)]

lemma seed64_getLsbD_four :
    ∀ r : Fin 64, (seed64 r).getLsbD 4 = decide (16 ≤ r.val ∧ r.val < 48) := by
  decide

lemma seed64_getLsbD_highConst {r p : Fin 64} {b : Bool} (hp : 4 ≤ p.val)
    (h4 : decide (16 ≤ r.val ∧ r.val < 48) = b) (hhi : decide (32 ≤ r.val) = b) :
    (seed64 r).getLsbD p.val = b := by
  rcases (show p.val = 4 ∨ 5 ≤ p.val by omega) with hp4 | hp5
  · rw [hp4, seed64_getLsbD_four, h4]
  · rw [seed64_getLsbD_hi r p.val hp5 p.isLt, hhi]

lemma digitWidth_of_prod_eq_two_pow (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M := by
  induction rs generalizing M with
  | nil =>
    have h1 : (2 : ℕ) ^ M = 1 := by simpa using h.symm
    rcases Nat.pow_eq_one.mp h1 with h2 | h2
    · omega
    · simp [digitWidth, h2]
  | cons r rs ih =>
    have hmul : r * rs.prod = 2 ^ M := by simpa [List.prod_cons] using h
    obtain ⟨a, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
    obtain ⟨b, -, hP⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hmul)
    have hab : a + b = M :=
      Nat.pow_right_injective (le_refl 2) (by simp only [pow_add, ← hr, ← hP, hmul])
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
    set d := g.val / rs.prod
    set c := Nat.clog 2 r
    have hsplit : weight (digitBits (r :: rs) g) =
        weight (fun i : Fin c => d.testBit i.val) +
          weight (digitBits rs (Fin.modNat (m := r) g)) := by
      rw [weight, weight, weight, Finset.card_filter, Finset.card_filter, Finset.card_filter]
      refine (Fin.sum_univ_add (a := c) (b := digitWidth rs)
        (fun e => if digitBits (r :: rs) g e = true then 1 else 0)).trans ?_
      simp only [digitBits_cons_castAdd, digitBits_cons_natAdd, d, c]
    have hh2 : weight (fun i : Fin c => d.testBit i.val) < c →
        2 ^ weight (fun i : Fin c => d.testBit i.val) < r :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
    have hh1 : 2 ^ weight (fun i : Fin c => d.testBit i.val) ≤ r := by
      by_cases hlt : weight (fun i : Fin c => d.testBit i.val) < c
      · exact (hh2 hlt).le
      · let S := Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)
        have hle : S.card ≤ c := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have heq : S.card = c := by change ¬ S.card < c at hlt; omega
        have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact heq)
        have hall : BitVec.ofNat c d = BitVec.allOnes c :=
          BitVec.eq_of_getLsbD_eq fun i hi => by
            rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_allOnes, decide_eq_true hi, Bool.true_and]
            have hmem : (⟨i, hi⟩ : Fin c) ∈ S := huniv ▸ Finset.mem_univ _
            exact (Finset.mem_filter.mp hmem).2
        have hnat := congrArg BitVec.toNat hall
        rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes] at hnat
        have hmod : d % 2 ^ c ≤ d := Nat.mod_le d (2 ^ c)
        have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
        change 2 ^ S.card ≤ r
        rw [heq]; omega
    obtain ⟨ht1, ht2⟩ := ih (Fin.modNat (m := r) g)
    have hW : digitWidth (r :: rs) = c + digitWidth rs := rfl
    have hprod : (r :: rs).prod = r * rs.prod := List.prod_cons
    rw [hsplit, pow_add]
    refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
    refine lt_of_lt_of_eq ?_ hprod.symm
    rcases Nat.lt_or_ge (weight (fun i : Fin c => d.testBit i.val)) c with h | h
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
    obtain ⟨h1, h2⟩ := digitBits_support_bound rs g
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
      exact absurd (hp2.trans_le (hp.trans h1)) (not_lt.mpr hle)
    · have heq : S = M + 1 := le_antisymm h hcardS
      have h_weight_lt_width : S < digitWidth rs := by omega
      have h_prod_gt : 2 ^ (M + 1) < rs.prod := by
        rw [← heq]
        exact h2 h_weight_lt_width
      exact absurd h_prod_gt (not_lt.mpr hle)

@[ext]
structure WireClass where
  hasObs : Bool
  hasGuess : Bool
  deriving DecidableEq

namespace WireClass

abbrev const : WireClass := ⟨false, false⟩
abbrev obs : WireClass := ⟨true, false⟩
abbrev guess : WireClass := ⟨false, true⟩
abbrev mix : WireClass := ⟨true, true⟩

def join (a b : WireClass) : WireClass :=
  ⟨a.hasObs || b.hasObs, a.hasGuess || b.hasGuess⟩

def ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) : WireClass :=
  ⟨decide (∃ i ∈ s, i.val < 64), decide (∃ i ∈ s, 64 ≤ i.val)⟩

lemma hasObs_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasObs = true ↔ ∃ i ∈ s, i.val < 64 := decide_eq_true_iff

lemma hasGuess_ofSupport {D : ℕ} (s : Finset (Fin (64 + D))) :
    (ofSupport s).hasGuess = true ↔ ∃ i ∈ s, 64 ≤ i.val := decide_eq_true_iff

lemma ofSupport_union {D : ℕ} (s t : Finset (Fin (64 + D))) :
    ofSupport (s ∪ t) = (ofSupport s).join (ofSupport t) := by
  ext <;> simp [join, ofSupport, Finset.mem_union, or_and_right, exists_or]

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
    simp [ofSupport]

end WireClass

def wireClass {D : ℕ} (c : Gf2Circuit (64 + D) 64) (v : Wire (64 + D) c.size) : WireClass :=
  WireClass.ofSupport (c.program.wireSupport v)

lemma wireClass_castAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (i : Fin 64) :
    wireClass c (.input (Fin.castAdd D i)) = .obs := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport, i.isLt]

lemma wireClass_natAdd {D : ℕ} (c : Gf2Circuit (64 + D) 64) (j : Fin D) :
    wireClass c (.input (Fin.natAdd 64 j)) = .guess := by
  ext <;> simp [wireClass, WireClass.ofSupport, Program.wireSupport]

def gatesOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r => wireClass c (.gate r) = k)

def outputsOf {D : ℕ} (c : Gf2Circuit (64 + D) 64) (k : WireClass) : Finset (Fin 64) :=
  Finset.univ.filter (fun i => wireClass c (c.outputs i) = k)

lemma mem_gatesOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {r : Fin c.size} :
    r ∈ gatesOf c k ↔ wireClass c (.gate r) = k := by
  simp [gatesOf]

lemma mem_outputsOf {D : ℕ} {c : Gf2Circuit (64 + D) 64} {k : WireClass}
    {i : Fin 64} :
    i ∈ outputsOf c k ↔ wireClass c (c.outputs i) = k := by
  simp [outputsOf]

def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k ∈ outputsOf c .guess, c.outputs k = .input (Fin.natAdd 64 j))

structure InvCircuit where
  obs : u64 → u64
  rs : List ℕ
  c : Gf2Circuit (64 + digitWidth rs) 64
  guess : u64 → Fin rs.prod
  eval_eq : ∀ w : u64,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (guess w))) = w

lemma inputWires_obs_bit (rs : List ℕ) (o : u64) (g : Fin rs.prod) (i : Fin 64) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = o.getLsbD i.val := by
  rw [inputWires_castAdd]; rfl

namespace InvCircuit

abbrev env (I : InvCircuit) (w : u64) : Fin (64 + digitWidth I.rs) → Bool :=
  inputWires I.rs (I.obs w) (I.guess w)

abbrev tr (I : InvCircuit) (w : u64) (v : Wire (64 + digitWidth I.rs) I.c.size) : Bool :=
  I.c.program.trace gf2Interp (I.env w) v

abbrev digit (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) : Bool :=
  digitBits I.rs (I.guess w) j

lemma tr_output (I : InvCircuit) (w : u64) (k : Fin 64) :
    I.tr w (I.c.outputs k) = w.getLsbD k.val := by
  have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (I.eval_eq w)
  simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
  exact hbit

lemma tr_obs (I : InvCircuit) (w : u64) (i : Fin 64) :
    I.tr w (.input (Fin.castAdd (digitWidth I.rs) i)) = (I.obs w).getLsbD i.val := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_obs_bit]

lemma tr_guess (I : InvCircuit) (w : u64) (j : Fin (digitWidth I.rs)) :
    I.tr w (.input (Fin.natAdd 64 j)) = I.digit w j := by
  rw [InvCircuit.tr, Program.trace_input, InvCircuit.env, inputWires_natAdd]

lemma tr_gate_of_output (I : InvCircuit) {k : Fin 64} {r : Fin I.c.size}
    (h : I.c.outputs k = .gate r) (w : u64) :
    I.tr w (.gate r) = w.getLsbD k.val := by
  rw [← h]; exact I.tr_output w k

lemma digit_of_output (I : InvCircuit) {k : Fin 64} {j : Fin (digitWidth I.rs)}
    (h : I.c.outputs k = .input (Fin.natAdd 64 j)) (w : u64) :
    I.digit w j = w.getLsbD k.val := by
  rw [← I.tr_guess w j, ← h]; exact I.tr_output w k

end InvCircuit

lemma wire_cases {D s : ℕ} (v : Wire (64 + D) s) :
    (∃ i : Fin 64, v = .input (Fin.castAdd D i)) ∨
    (∃ j : Fin D, v = .input (Fin.natAdd 64 j)) ∨
    (∃ k : Fin s, v = .gate k) := by
  cases v with
  | input ι =>
    exact Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr (Or.inl ⟨j, rfl⟩)) ι
  | gate k => exact Or.inr (Or.inr ⟨k, rfl⟩)

lemma trace_indep_obs (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64)
    (v : Wire (64 + digitWidth rs) c.size) (hnobs : (wireClass c v).hasObs = false)
    (o o' : u64) (g : Fin rs.prod) :
    c.program.trace gf2Interp (inputWires rs o g) v =
      c.program.trace gf2Interp (inputWires rs o' g) v := by
  apply Program.trace_congr
  intro i hi
  have hge : 64 ≤ i.val := by
    by_contra hlt
    have hobs : (wireClass c v).hasObs = true := by
      rw [wireClass, WireClass.hasObs_ofSupport]
      exact ⟨i, hi, by omega⟩
    rw [hnobs] at hobs
    exact Bool.noConfusion hobs
  have hi' : i = Fin.natAdd 64 (⟨i.val - 64, by omega⟩ : Fin (digitWidth rs)) :=
    Fin.ext (by simp [Fin.natAdd]; omega)
  rw [hi', inputWires_natAdd, inputWires_natAdd]

lemma trace_const_of_empty_support {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Wire (64 + D) c.size) (hc : wireClass c v = .const)
    (x y : Fin (64 + D) → Bool) :
    c.program.trace gf2Interp x v = c.program.trace gf2Interp y v := by
  apply Program.trace_congr
  intro i hi
  have hemp : c.program.wireSupport v = ∅ :=
    (WireClass.ofSupport_eq_const_iff _).mp hc
  exact absurd (hemp ▸ hi) (Finset.notMem_empty i)

lemma S_mix_output_is_gate {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    ∀ k ∈ outputsOf c .mix, ∃ r ∈ gatesOf c .mix, c.outputs k = .gate r := by
  intro k hk
  have hmem := mem_outputsOf.mp hk
  rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · rw [hi, wireClass_castAdd] at hmem; simp at hmem
  · rw [hj, wireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

lemma card_wireClass_partition {α : Type*} [Fintype α] (f : α → WireClass) :
    (Finset.univ.filter (f · = .const)).card + (Finset.univ.filter (f · = .obs)).card +
      (Finset.univ.filter (f · = .guess)).card + (Finset.univ.filter (f · = .mix)).card =
      Fintype.card α := by
  have hsplit : ∀ b : Bool,
      (Finset.univ.filter (f · = ⟨b, false⟩)).card + (Finset.univ.filter (f · = ⟨b, true⟩)).card =
        (Finset.univ.filter (fun x => (f x).hasObs = b)).card := fun b => by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x => (f x).hasObs = b)) (fun x => (f x).hasGuess = true)
    simp only [Finset.filter_filter, Bool.not_eq_true] at h
    have hf : ∀ g : Bool, Finset.univ.filter (fun x => (f x).hasObs = b ∧ (f x).hasGuess = g) =
        Finset.univ.filter (f · = ⟨b, g⟩) := fun g => by ext x; simp [WireClass.ext_iff]
    rw [hf true, hf false] at h; omega
  have htop := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun x => (f x).hasObs = true)
  simp only [Finset.card_univ, Bool.not_eq_true] at htop
  have h0 := hsplit false; have h1 := hsplit true
  dsimp only [WireClass.const, WireClass.obs, WireClass.guess, WireClass.mix]
  omega

lemma gate_classes_card {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (gatesOf c .const).card + (gatesOf c .obs).card +
      (gatesOf c .guess).card + (gatesOf c .mix).card = c.size := by
  simpa [gatesOf, Fintype.card_fin] using card_wireClass_partition (fun r => wireClass c (.gate r))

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

lemma S_mix_card_add_unused_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (R : Finset (Fin c.size))
    (hR : R ⊆ gatesOf c .mix) (hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) :
    (outputsOf c .mix).card + R.card ≤ (gatesOf c .mix).card := by
  have hle := card_le_of_outputs_are_gates c hinj (outputsOf c .mix) (gatesOf c .mix \ R)
    fun k hk => let ⟨r, hr, hkr⟩ := S_mix_output_is_gate c k hk
      ⟨r, Finset.mem_sdiff.mpr ⟨hr, fun hrR => hRout r hrR k hkr⟩, hkr⟩
  rw [Finset.card_sdiff_of_subset hR] at hle
  have := Finset.card_le_card hR; omega

lemma card_guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) (hG : (gatesOf c .guess).card = 0) :
    (guessInIndices c).card = (outputsOf c .guess).card := by
  let φ : Fin D → Wire (64 + D) c.size := fun j => .input (Fin.natAdd 64 j)
  have hφ : Function.Injective φ := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
  have hG0 : gatesOf c .guess = ∅ := Finset.card_eq_zero.mp hG
  have himg : (guessInIndices c).image φ = (outputsOf c .guess).image c.outputs := by
    ext x
    simp only [guessInIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
      exact ⟨k, hk, hkj⟩
    · rintro ⟨k, hk, rfl⟩
      have hmem := mem_outputsOf.mp hk
      rcases wire_cases (c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
      · rw [hi, wireClass_castAdd] at hmem; simp at hmem
      · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
      · exact absurd (hG0 ▸ mem_gatesOf.mpr (hr ▸ hmem)) (Finset.notMem_empty r)
  calc (guessInIndices c).card
      = ((guessInIndices c).image φ).card := (Finset.card_image_of_injective _ hφ).symm
    _ = ((outputsOf c .guess).image c.outputs).card := congrArg Finset.card himg
    _ = (outputsOf c .guess).card := Finset.card_image_of_injective _ hinj

lemma InvCircuit.guess_eval_surjective (I : InvCircuit) :
    Function.Surjective fun (g : Fin I.rs.prod) (k : outputsOf I.c .guess) =>
      I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val) := by
  intro f
  let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
    if h : k ∈ outputsOf I.c .guess then f ⟨k, h⟩ else false
  refine ⟨I.guess w, funext fun ⟨k, hk⟩ => ?_⟩
  have hnobs : (wireClass I.c (I.c.outputs k)).hasObs = false := by
    rw [mem_outputsOf.mp hk]
  have htr := trace_indep_obs I.rs I.c (I.c.outputs k) hnobs (I.obs w) 0#64 (I.guess w)
  show I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k) = f ⟨k, hk⟩
  rw [← htr]
  have hout := I.tr_output w k
  dsimp only [InvCircuit.tr, InvCircuit.env] at hout
  rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]

lemma InvCircuit.outputs_injective (I : InvCircuit) : Function.Injective I.c.outputs := by
  intro k₁ k₂ heq
  have h1 := I.tr_output (BitVec.twoPow 64 k₁.val) k₁
  have h2 := I.tr_output (BitVec.twoPow 64 k₁.val) k₂
  rw [heq, h2] at h1
  by_cases hk : k₂ = k₁
  · exact hk.symm
  · rw [twoPow_getLsbD k₁ k₂, twoPow_getLsbD k₁ k₁] at h1
    simp [hk] at h1

lemma InvCircuit.outputsOf_const_empty (I : InvCircuit) : outputsOf I.c .const = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun k _ hconst => by
    have htr := trace_const_of_empty_support I.c (I.c.outputs k) hconst
      (I.env 0#64) (I.env (BitVec.allOnes 64))
    have e0 := I.tr_output 0#64 k
    have e1 := I.tr_output (BitVec.allOnes 64) k
    dsimp only [InvCircuit.tr] at e0 e1
    rw [htr, e1, BitVec.getLsbD_allOnes, decide_eq_true k.isLt, BitVec.getLsbD_zero] at e0
    exact Bool.noConfusion e0

lemma InvCircuit.two_pow_outputsOf_guess_le (I : InvCircuit) :
    2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := by
  have hcard := Fintype.card_le_of_surjective _ I.guess_eval_surjective
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard
  exact hcard

lemma InvCircuit.outputsOf_guess_card_le (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ 58) :
    (outputsOf I.c .guess).card ≤ 58 :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (I.two_pow_outputsOf_guess_le.trans hle)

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
  rw [wireClass, wireClass, wireClass, G.supp_eq, WireClass.ofSupport_union]

lemma wire_cases_guessFree {D : ℕ} {c : Gf2Circuit (64 + D) 64} {u : Wire (64 + D) c.size}
    (hu : (wireClass c u).hasGuess = false) :
    (∃ i : Fin 64, u = .input (Fin.castAdd D i)) ∨
    ∃ j : Fin c.size, u = .gate j ∧ j ∈ gatesOf c .const ∪ gatesOf c .obs := by
  rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · rw [wireClass_natAdd] at hu; cases hu
  · cases ho : (wireClass c (.gate k)).hasObs
    · exact Or.inr ⟨k, rfl, Finset.mem_union_left _ (mem_gatesOf.mpr (WireClass.ext ho hu))⟩
    · exact Or.inr ⟨k, rfl, Finset.mem_union_right _ (mem_gatesOf.mpr (WireClass.ext ho hu))⟩

lemma binGate_of_nonconst {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hne : wireClass c (.gate r) ≠ .const) :
    Nonempty (BinGate c.program r) := by
  have htrace : ∀ {U : Type} (I : Interpretation gf2Sig U) (x : Fin (64 + D) → U),
      c.program.trace I x (.gate r) =
        I (c.program.lines r).op (fun a => c.program.trace I x ((c.program.lines r).wires a)) :=
    fun I x => by show c.program.eval I x r = _; rw [← Program.lines_eval]; rfl
  have hs : c.program.wireSupport (.gate r) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) :=
    htrace (supportInterpretation gf2Sig (64 + D)) (fun i => {i})
  have hv := fun x => htrace gf2Interp x
  have ho : ∀ a (k : Fin c.size), (c.program.lines r).wires a = Wire.gate k → k.val < r.val :=
    fun a k h => program_wire_gate_lt c.program r a k h
  generalize c.program.lines r = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  cases op with
  | const b =>
    have hemp : c.program.wireSupport (.gate r) = ∅ := by
      rw [hs]; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; rintro ⟨a, _⟩; exact Fin.elim0 a
    exact absurd ((WireClass.ofSupport_eq_const_iff _).mpr hemp) hne
  | xor =>
    exact ⟨⟨true, ws 0, ws 1, ho 0, ho 1,
      by rw [hs, Finset.univ_fin2]; simp,
      fun x => (hv x).trans rfl⟩⟩
  | and =>
    exact ⟨⟨false, ws 0, ws 1, ho 0, ho 1,
      by rw [hs, Finset.univ_fin2]; simp,
      fun x => (hv x).trans rfl⟩⟩

lemma S_obs_card_le_four_add_high {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (outputsOf c .obs).card ≤ 4 + ((outputsOf c .obs).filter (fun k => 4 ≤ k.val)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := outputsOf c .obs)
    (fun k : Fin 64 => 4 ≤ k.val)
  have hsub : (outputsOf c .obs).filter (fun k : Fin 64 => ¬ 4 ≤ k.val) ⊆ lowBits 4 := fun k hk =>
    mem_lowBits.mpr (by have := (Finset.mem_filter.mp hk).2; omega)
  have hle := (Finset.card_le_card hsub).trans_eq (card_lowBits (n := 4) (by decide))
  omega

lemma trace_guess_eq_false_at_zero (I : InvCircuit) (hpos : 0 < I.rs.prod)
    (hdisj : gatesOf I.c .const = ∅ ∨ gatesOf I.c .guess = ∅) (o : u64)
    (v : Wire (64 + digitWidth I.rs) I.c.size) (hv : wireClass I.c v = .guess) :
    I.c.program.trace gf2Interp (inputWires I.rs o ⟨0, hpos⟩) v = false := by
  have hinput : ∀ j : Fin (digitWidth I.rs),
      I.c.program.trace gf2Interp (inputWires I.rs o ⟨0, hpos⟩) (.input (Fin.natAdd 64 j)) =
        false := fun j => by
    rw [Program.trace_input, inputWires_natAdd, digitBits_zero]
  have hgate : ∀ r : Fin I.c.size, wireClass I.c (.gate r) = .guess →
      I.c.program.trace gf2Interp (inputWires I.rs o ⟨0, hpos⟩) (.gate r) = false := by
    rcases hdisj with hc | hg
    · intro r
      induction r using WellFoundedLT.induction with
      | _ r ih =>
        intro hr
        obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [hr])
        have hjoin := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasObs G.wireClass_eq.symm).trans (by rw [hr]))
        have hchild : ∀ w : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ k : Fin I.c.size, w = .gate k → k < r) →
            (wireClass I.c w).hasObs = false →
            I.c.program.trace gf2Interp (inputWires I.rs o ⟨0, hpos⟩) w = false := by
          intro w hwlt hwO
          rcases wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at hwO; cases hwO
          · exact hinput j
          · cases hk : (wireClass I.c (.gate k)).hasGuess
            · exact absurd (hc ▸ mem_gatesOf.mpr (WireClass.ext hwO hk)) (Finset.notMem_empty k)
            · exact ih k (hwlt k rfl) (WireClass.ext hwO hk)
        rw [G.trace_eq, hchild _ G.lhs_lt hjoin.1, hchild _ G.rhs_lt hjoin.2]
        cases G.isXor <;> rfl
    · exact fun r hr => absurd (hg ▸ mem_gatesOf.mpr hr) (Finset.notMem_empty r)
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · rw [wireClass_castAdd] at hv; simp at hv
  · exact hinput j
  · exact hgate r hv

lemma S_guess_clear_forces_guess_zero (I : InvCircuit)
    (hprod : I.rs.prod = 2 ^ (outputsOf I.c .guess).card)
    (hdisj : gatesOf I.c .const = ∅ ∨ gatesOf I.c .guess = ∅) :
    ∀ w : u64, (∀ k ∈ outputsOf I.c .guess, w.getLsbD k.val = false) →
      ∀ v : Wire (64 + digitWidth I.rs) I.c.size,
        wireClass I.c v = .guess → I.tr w v = false := by
  have hpos : 0 < I.rs.prod := by rw [hprod]; exact Nat.two_pow_pos _
  let g0 : Fin I.rs.prod := ⟨0, hpos⟩
  let F : Fin I.rs.prod → (outputsOf I.c .guess → Bool) := fun g k =>
    I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val)
  have hcard : Fintype.card (Fin I.rs.prod) = Fintype.card (outputsOf I.c .guess → Bool) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hprod]
  have hinjF : Function.Injective F :=
    ((Fintype.bijective_iff_surjective_and_card F).mpr ⟨I.guess_eval_surjective, hcard⟩).1
  have hF0 : F g0 = fun _ => false := funext fun k =>
    trace_guess_eq_false_at_zero I hpos hdisj 0#64 _ (mem_outputsOf.mp k.property)
  intro w hw v hv
  have hFw : F (I.guess w) = fun _ => false := by
    funext k
    have hnobs : (wireClass I.c (I.c.outputs k.val)).hasObs = false := by
      rw [mem_outputsOf.mp k.property]
    have htr := trace_indep_obs I.rs I.c (I.c.outputs k.val) hnobs (I.obs w) 0#64 (I.guess w)
    change I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k.val) = false
    rw [← htr]
    exact (I.tr_output w k.val).trans (hw k.val k.property)
  have hg : I.guess w = g0 := hinjF (hFw.trans hF0.symm)
  rw [InvCircuit.tr, InvCircuit.env, hg]
  exact trace_guess_eq_false_at_zero I hpos hdisj (I.obs w) v hv

lemma earliestMixGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ : Fin c.size} (hmin : IsLeast ↑(gatesOf c .mix) r₀) :
    ∃ G : BinGate c.program r₀,
      wireClass c G.lhs = .obs ∧ wireClass c G.rhs = .guess := by
  have hrM := mem_gatesOf.mp hmin.1
  obtain ⟨G⟩ := binGate_of_nonconst c r₀ (by simp [hrM])
  have hnotMix : ∀ u : Wire (64 + D) c.size,
      (∀ k : Fin c.size, u = .gate k → k < r₀) → wireClass c u ≠ .mix := by
    intro u hu hM
    rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [wireClass_castAdd] at hM; simp at hM
    · rw [wireClass_natAdd] at hM; simp at hM
    · exact absurd (hmin.2 (mem_gatesOf.mpr hM)) (not_le.mpr (hu k rfl))
  have hjoin : (wireClass c G.lhs).join (wireClass c G.rhs) = .mix :=
    G.wireClass_eq.symm.trans hrM
  have hjoin_split : ∀ a b : WireClass, a.join b = .mix → a ≠ .mix → b ≠ .mix →
      (a = .obs ∧ b = .guess) ∨ (a = .guess ∧ b = .obs) := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;> decide
  rcases hjoin_split _ _ hjoin (hnotMix G.lhs G.lhs_lt) (hnotMix G.rhs G.rhs_lt) with
    ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨G, hl, hr⟩
  · exact ⟨G.swap, hr, hl⟩

lemma gate0_mixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r : Fin c.size} (hr : r.val = 0) (hrMix : r ∈ gatesOf c .mix) :
    ∃ (isXor : Bool) (i : Fin 64) (j : Fin D),
      ∀ x : Fin (64 + D) → Bool,
        c.program.trace gf2Interp x (Wire.gate r) =
          boolBin isXor (x (Fin.castAdd D i)) (x (Fin.natAdd 64 j)) := by
  obtain ⟨G, hl, hg⟩ :=
    earliestMixGate_inputs c (r₀ := r) ⟨hrMix, fun k _ => by rw [Fin.le_def]; omega⟩
  have hnotGate : ∀ u : Wire (64 + D) c.size, (∀ k, u = .gate k → k < r) → ∀ k, u ≠ .gate k :=
    fun u hu k hk => absurd (hu k hk : k.val < r.val) (by omega)
  obtain ⟨i, hi⟩ : ∃ i : Fin 64, G.lhs = .input (Fin.castAdd D i) := by
    rcases wire_cases G.lhs with h | ⟨j, hj⟩ | ⟨k, hk⟩
    · exact h
    · rw [hj, wireClass_natAdd] at hl; simp at hl
    · exact absurd hk (hnotGate _ G.lhs_lt k)
  obtain ⟨j, hj⟩ : ∃ j : Fin D, G.rhs = .input (Fin.natAdd 64 j) := by
    rcases wire_cases G.rhs with ⟨i', hi'⟩ | h | ⟨k, hk⟩
    · rw [hi', wireClass_castAdd] at hg; simp at hg
    · exact h
    · exact absurd hk (hnotGate _ G.rhs_lt k)
  exact ⟨G.isXor, i, j, fun x => by simpa [hi, hj, Program.trace_input] using G.trace_eq x⟩

inductive Gate1MixedShape {D s : ℕ} (r₀ : Fin s) : Wire (64 + D) s → Wire (64 + D) s → Prop
  | gateGate : Gate1MixedShape r₀ (.gate r₀) (.gate r₀)
  | gateObs (i : Fin 64) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.castAdd D i))
  | gateGuess (j : Fin D) : Gate1MixedShape r₀ (.gate r₀) (.input (Fin.natAdd 64 j))
  | obsGuess (i : Fin 64) (j : Fin D) :
      Gate1MixedShape r₀ (.input (Fin.castAdd D i)) (.input (Fin.natAdd 64 j))

lemma gate1_mixed_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    {r₀ r₁ : Fin c.size} (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hr₁Mix : r₁ ∈ gatesOf c .mix) :
    ∃ G : BinGate c.program r₁, Gate1MixedShape r₀ G.lhs G.rhs := by
  have hrM := mem_gatesOf.mp hr₁Mix
  obtain ⟨G⟩ := binGate_of_nonconst c r₁ (by simp [hrM])
  have toR₀ : ∀ {u : Wire (64 + D) c.size} {k : Fin c.size},
      (∀ k, u = .gate k → k < r₁) → u = .gate k → u = .gate r₀ := fun {_ k} hlt hk =>
    hk.trans (congrArg Wire.gate (Fin.ext (by have : k.val < r₁.val := hlt k hk; omega)))
  have hShape : Gate1MixedShape r₀ G.lhs G.rhs ∨ Gate1MixedShape r₀ G.rhs G.lhs := by
    have hjoin : (wireClass c G.lhs).join (wireClass c G.rhs) = .mix :=
      G.wireClass_eq.symm.trans hrM
    rcases wire_cases G.lhs with ⟨i, hv⟩ | ⟨j, hv⟩ | ⟨k, hv⟩ <;>
      rcases wire_cases G.rhs with ⟨i', hv'⟩ | ⟨j', hv'⟩ | ⟨k', hv'⟩
    · rw [hv, hv', wireClass_castAdd, wireClass_castAdd] at hjoin; simp [WireClass.join] at hjoin
    · exact Or.inl (by rw [hv, hv']; exact .obsGuess i j')
    · exact Or.inr (by rw [hv, toR₀ G.rhs_lt hv']; exact .gateObs i)
    · exact Or.inr (by rw [hv, hv']; exact .obsGuess i' j)
    · rw [hv, hv', wireClass_natAdd, wireClass_natAdd] at hjoin; simp [WireClass.join] at hjoin
    · exact Or.inr (by rw [hv, toR₀ G.rhs_lt hv']; exact .gateGuess j)
    · exact Or.inl (by rw [hv', toR₀ G.lhs_lt hv]; exact .gateObs i')
    · exact Or.inl (by rw [hv', toR₀ G.lhs_lt hv]; exact .gateGuess j')
    · exact Or.inl (by rw [toR₀ G.lhs_lt hv, toR₀ G.rhs_lt hv']; exact .gateGate)
  exact hShape.elim (⟨G, ·⟩) (⟨G.swap, ·⟩)

structure Covered (I : InvCircuit) : Prop where
  prod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card
  obs_add_mix : (outputsOf I.c .obs).card + (outputsOf I.c .mix).card = 6
  obs_high : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
    k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card
  const_le_one : (gatesOf I.c .const).card ≤ 1

structure OneSlack (I : InvCircuit) : Prop where
  prod_le : I.rs.prod ≤ 2 ^ ((outputsOf I.c .guess).card + 1)
  obs_eq : outputsOf I.c .obs = lowBits 4
  mix_card : (outputsOf I.c .mix).card = 3
  const_empty : gatesOf I.c .const = ∅

structure XorXorAny (I : InvCircuit) : Prop where
  obs_triple_xor : ∃ (k l i j : Fin 64), 4 ≤ k.val ∧
    ∀ w : u64, w.getLsbD k.val =
      ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val))

public structure Tier1LowBitsProps (obs : u64 → u64) : Prop where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  low_eq4 : ∀ (w : u64), (obs w).getLsbD 4 = !(w.getLsbD 4)

lemma decorationObs_low5 (w : u64) (j : ℕ) (hj : j < 5) :
    (decorationObs 1 0 w).getLsbD j = (w.getLsbD j ^^ decide (j = 4)) := by
  have h := decorationSeed_xor_mask_setWidth w 1 0 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
  have hm : (16 * 1 + 16 * 0 : u64) = 16#64 := by decide
  rw [hm] at h
  have hb := congrArg (fun v => v.getLsbD j) h
  have hj5 : j < 0 + 5 := by omega
  have h16 : (16#64 : u64).getLsbD j = decide (j = 4) :=
    (by decide : ∀ k : Fin 5, (16#64 : u64).getLsbD k.val = decide (k.val = 4)) ⟨j, hj⟩
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true,
    Bool.true_and, h16] at hb
  rw [← hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  rfl

lemma decorationObs_tier1 : Tier1LowBitsProps (decorationObs 1 0) where
  low_lt4 := fun w j hj => by simpa [hj.ne] using decorationObs_low5 w j (by omega)
  low_eq4 := fun w => by simpa using decorationObs_low5 w 4 (by decide)

public structure Tier2WitnessProps (obs : u64 → u64) : Prop extends Tier1LowBitsProps obs where
  highConst_flip : ∀ (b : Bool) (i : Fin 64), ∃ w : u64,
    (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = b) ∧ (obs w).getLsbD i.val = !b
  bit4Only_zero : ∀ i : Fin 64, ∃ w : u64,
    (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = decide (p.val = 4)) ∧ (obs w).getLsbD i.val = false
  hiZero_and : ∀ i j : Fin 64, ∃ w : u64,
    (∀ p : Fin 64, 5 ≤ p.val → w.getLsbD p.val = false) ∧
      (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  highZero_xor : ∀ i j : Fin 64, i ≠ j → ∃ w : u64,
    (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) ∧
      (obs w).getLsbD i.val ≠ (obs w).getLsbD j.val
  highBit_ne_and_zero : ∀ l i x : Fin 64, 4 ≤ x.val → ∃ w : u64,
    (obs w).getLsbD l.val ≠ w.getLsbD x.val ∧ (obs w).getLsbD i.val = false

structure Tier2Inv extends InvCircuit where
  hobs : Tier2WitnessProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

instance : Coe Tier2Inv InvCircuit := ⟨Tier2Inv.toInvCircuit⟩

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

def orMaskAux (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => orMaskAux tbl p f k |||
      if h : k < 64 then (if p ⟨k, h⟩ tbl[k] then f tbl[k] else 0#64) else 0#64

lemma exists_of_orMask_getLsbD (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (i : Fin 64) {k : ℕ} (hk : (orMaskAux tbl p f k).getLsbD i.val = true) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true := by
  induction k with
  | zero => simp [orMaskAux] at hk
  | succ k ih =>
    simp only [orMaskAux, BitVec.getLsbD_or, Bool.or_eq_true] at hk
    rcases hk with hprev | hcur
    · exact ih hprev
    · split_ifs at hcur with hlt hp
      · exact ⟨⟨k, hlt⟩, hp, hcur⟩
      · simp at hcur
      · simp at hcur

lemma exists_of_orMask_eq_allOnes (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool)
    (f : u64 → u64) (h : orMaskAux tbl p f 64 = BitVec.allOnes 64) (i : Fin 64) :
    ∃ r : Fin 64, p r tbl[r] = true ∧ (f tbl[r]).getLsbD i.val = true :=
  exists_of_orMask_getLsbD tbl p f i (by rw [h, BitVec.getLsbD_allOnes]; simp [i.isLt])

def obsCovers (tbl : Vector u64 64) (p : Fin 64 → u64 → Bool) (f : u64 → u64) : Bool :=
  orMaskAux tbl p f 64 == BitVec.allOnes 64

def obsTableCheck (tbl : Vector u64 64) : Bool :=
  obsCovers tbl (fun r _ => decide (r.val < 16)) (fun x => x) &&
  obsCovers tbl (fun r _ => decide (32 ≤ r.val ∧ r.val < 48)) (fun x => ~~~x) &&
  obsCovers tbl (fun r _ => decide (16 ≤ r.val ∧ r.val < 32)) (fun x => ~~~x) &&
  (List.finRange 64).all (fun l =>
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (32 ≤ r.val)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => x.getLsbD l.val ^^ decide (16 ≤ r.val ∧ r.val < 48)) (fun x => ~~~x) &&
    obsCovers tbl (fun r x => decide (r.val < 32) && x.getLsbD l.val) (fun x => x) &&
    ((orMaskAux tbl (fun r _ => decide (r.val < 16))
      (fun x => if x.getLsbD l.val then ~~~x else x) 64 ||| BitVec.twoPow 64 l.val) ==
      BitVec.allOnes 64))

lemma obsTableCheck_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (h1 : Tier1LowBitsProps obs) (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hcov : obsTableCheck tbl = true) : Tier2WitnessProps obs := by
  have hnot : ∀ {v : u64} {i : Fin 64}, (~~~v).getLsbD i.val = true → v.getLsbD i.val = false := by
    intro v i hf
    simpa [BitVec.getLsbD_not, i.isLt] using hf
  simp only [obsTableCheck, obsCovers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at hcov
  have hxor_ne : ∀ x y : Bool, (x ^^ y) = true → x ≠ y := by decide
  obtain ⟨⟨⟨hB0, hB1⟩, hB0hi⟩, hpair⟩ := hcov
  refine ⟨h1, fun b i => ?_, fun i => ?_, fun i j => ?_, fun i j hij => ?_, fun l i x hx => ?_⟩
  · cases b
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0 i
      have hr : r.val < 16 := of_decide_eq_true hp
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_false (by omega)) (decide_eq_false (by omega))
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB1 i
      have hr : 32 ≤ r.val ∧ r.val < 48 := of_decide_eq_true hp
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hnot hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_true (by omega)) (decide_eq_true (by omega))
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0hi i
    have hr : 16 ≤ r.val ∧ r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hnot hb⟩
    rcases (show p.val = 4 ∨ 5 ≤ p.val by omega) with hp4 | hp5
    · rw [hp4, seed64_getLsbD_four, decide_eq_true (show 16 ≤ r.val ∧ r.val < 48 by omega)]
      rfl
    · rw [seed64_getLsbD_hi r p.val hp5 p.isLt, decide_eq_false (show ¬ 32 ≤ r.val by omega),
        decide_eq_false (show p.val ≠ 4 by omega)]
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair i).1.2 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, fun p hp5 => ?_, by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
    rw [seed64_getLsbD_hi r p.val hp5 p.isLt, decide_eq_false (show ¬ 32 ≤ r.val by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD j.val) (hpair i).2
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ j hbit
    have hr : r.val < 16 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hp4 => ?_, ?_⟩
    · exact seed64_getLsbD_highConst hp4 (decide_eq_false (by omega)) (decide_eq_false (by omega))
    rw [heq r]
    cases hi : tbl[r].getLsbD i.val
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hb
      rw [hb]; decide
    · simp only [hi, ↓reduceIte] at hb
      rw [hnot hb]; decide
  · rcases (show x.val = 4 ∨ 5 ≤ x.val by omega) with hx4 | hx5
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.2 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [hx4, seed64_getLsbD_four, heq r]
      exact hxor_ne _ _ hp
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair l).1.1.1 i
      refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
      rw [seed64_getLsbD_hi r x.val hx5 x.isLt, heq r]
      exact hxor_ne _ _ hp

lemma decorationSeed_tier2 : Tier2WitnessProps (decorationObs 1 0) :=
  obsTableCheck_sound decorationObs_tier1 obsTable_eq
    (show obsTableCheck obsTable = true by decide +kernel)

lemma obs_and_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := hobs.highConst_flip true i
  have hspec := h w
  rw [hi, hhigh x hx, Bool.not_true, Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

lemma obs_not_ne_hiBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i k : Fin 64) (hk5 : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(obs w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  obtain ⟨w, hhigh, hi⟩ := hobs.bit4Only_zero i
  have hw := h w
  rw [hi, Bool.not_false, hhigh k (by omega), decide_eq_false (show k.val ≠ 4 by omega)] at hw
  exact Bool.noConfusion hw

lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  have h4hi : ∀ (h : Fin 64), 5 ≤ h.val →
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
        (w.getLsbD 4 ^^ w.getLsbD h.val) := by
    intro h hh H
    obtain ⟨w, hhigh, hb⟩ := hobs.bit4Only_zero i
    have hw4 : w.getLsbD 4 = true := hhigh ⟨4, by decide⟩ le_rfl
    have hbit := H w
    rw [hb, hw4, hhigh h (by omega), decide_eq_false (show h.val ≠ 4 by omega)] at hbit
    exact Bool.noConfusion hbit
  intro H
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨w, hhi, hw1, hw2⟩ := hobs.hiZero_and i j
      have hbit := H w
      rw [hw1, hw2, hhi a ha5, hhi m hm5] at hbit
      exact Bool.noConfusion hbit
    · exact h4hi a ha5 (fun w => by rw [H w, Bool.xor_comm, show m.val = 4 by omega])
  · have hm5 : 5 ≤ m.val := by
      have : a.val ≠ m.val := fun h => ham (Fin.ext h)
      omega
    exact h4hi m hm5 (fun w => by rw [H w, show a.val = 4 by omega])

lemma obs_bin_zeroOnLow_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    {a i : Fin 64} (ha : 4 ≤ a.val) (isXor : Bool) (Y : u64 → Bool)
    (hY : ∀ w : u64, (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := by
  cases isXor
  · exact obs_and_ne_highBit hobs i a ha Y fun w => by rw [hval w, boolBin_false]
  · obtain ⟨w, hlow, hi⟩ := hobs.highConst_flip false i
    have h := hval w
    rw [hY w hlow, hlow a ha, hi, boolBin_true] at h
    simp at h

lemma obs_bin_seedBit_impossible {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    {a m i : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False :=
  obs_bin_zeroOnLow_ne_highBit hobs ha isXor (fun w => w.getLsbD m.val) (fun _ hw => hw m hm) hval

lemma obs_ne_xor_seedBits {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hLoHi : ∀ (lo hi : Fin 64), lo.val < 4 → 4 ≤ hi.val →
      (∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False := by
    intro lo hi hlo hhi h'
    by_cases hio : i = lo
    · subst hio
      have hw := h' (BitVec.twoPow 64 hi.val)
      rw [hobs.low_lt4 _ _ hlo, twoPow_getLsbD hi i, twoPow_getLsbD hi hi,
        decide_eq_false (by intro heq; subst heq; omega), decide_eq_true rfl] at hw
      exact Bool.noConfusion hw
    · obtain ⟨w, hhigh, hne⟩ := hobs.highZero_xor i lo hio
      have hw := h' w
      rw [hhigh hi hhi, Bool.xor_false, ← hobs.low_lt4 _ _ hlo] at hw
      exact hne hw
  by_cases ha4 : 4 ≤ a.val
  · by_cases hm4 : 4 ≤ m.val
    · obtain ⟨w, hlow, hi⟩ := hobs.highConst_flip false i
      have hw := h w
      rw [hi, hlow a ha4, hlow m hm4] at hw
      exact Bool.noConfusion hw
    · exact hLoHi m a (by omega) ha4 fun w => by rw [h w, Bool.xor_comm]
  · exact hLoHi a m (by omega) (by omega) h

lemma obs_xor_obs_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i j k : Fin 64) (hk : 4 ≤ k.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) = w.getLsbD k.val := by
  intro h
  by_cases hij : i = j
  · subst hij
    have htp := h (BitVec.twoPow 64 k.val)
    simp only [Bool.xor_self, twoPow_getLsbD, decide_true] at htp
    exact Bool.noConfusion htp
  · obtain ⟨w, hhigh, hne⟩ := hobs.highZero_xor i j hij
    have hw := h w
    rw [hhigh k hk] at hw
    exact hne ((by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ hw)

lemma obs_xor_obs_ne_xor_highSeedBits {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i₀ i₁ a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b) :
    ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
      (w.getLsbD a.val ^^ w.getLsbD b.val) := by
  intro h
  by_cases hi : i₀ = i₁
  · subst hi
    have htp := h (BitVec.twoPow 64 a.val)
    simp only [Bool.xor_self, twoPow_getLsbD, decide_true, decide_eq_false hab.symm,
      Bool.xor_false] at htp
    exact Bool.noConfusion htp
  · obtain ⟨w, hhigh, hne⟩ := hobs.highZero_xor i₀ i₁ hi
    have hw := h w
    rw [hhigh a ha, hhigh b hb, Bool.xor_false] at hw
    exact hne ((by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ hw)

lemma obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (l i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hi⟩ := hobs.highBit_ne_and_zero l i x hx
  have hw := h w
  rw [hi, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma high_obs_output_is_gate (I : Tier2Inv) :
    ∀ k ∈ (outputsOf I.c .obs).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ gatesOf I.c .obs, I.c.outputs k = Wire.gate r := by
  intro k hk
  obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
  have hmem := mem_outputsOf.mp hkS
  rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · obtain ⟨w, hlow, hi'⟩ := I.hobs.highConst_flip false i
    have hbit := I.tr_output w k
    rw [hi, I.tr_obs, hi', hlow k hk4] at hbit
    simp at hbit
  · rw [hj, wireClass_natAdd] at hmem; simp at hmem
  · exact ⟨r, mem_gatesOf.mpr (hr ▸ hmem), hr⟩

lemma obsGate_high_output_eq_four_or_tripleXor (I : Tier2Inv) {k : Fin 64} {r : Fin I.c.size}
    (hk : 4 ≤ k.val) (hout : I.c.outputs k = .gate r) (hr : r ∈ gatesOf I.c .obs)
    (hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < r)).card ≤ 1) :
    (k.val = 4 ∧ ∃ s ∈ gatesOf I.c .const, s < r) ∨
    (∃ s ∈ gatesOf I.c .obs, s < r ∧
      ∃ l i j : Fin 64,
        (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
        (∀ w : u64, w.getLsbD k.val =
          ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)))) := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, w.getLsbD k.val = b := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 k.val)
    rw [BitVec.getLsbD_zero] at h0
    rw [twoPow_getLsbD k k, decide_eq_true rfl] at h1
    rw [← h0] at h1
    exact Bool.noConfusion h1
  have hLeaf : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
        ∃ s, u = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r)) →
      (∃ i : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD i.val) ∨
      (∃ s ∈ gatesOf I.c .const, s < r ∧ ∃ b : Bool, ∀ w : u64, I.tr w u = b) ∨
      (∃ i j : Fin 64, ∀ w : u64,
        I.tr w u = ((I.obs w).getLsbD i.val && (I.obs w).getLsbD j.val)) ∨
      (∃ s ∈ gatesOf I.c .obs, s < r ∧
        ∃ i j : Fin 64,
          (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
          (∀ w : u64, I.tr w u = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val))) := by
    rintro u (⟨i, rfl⟩ | ⟨s, rfl, hs⟩)
    · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
    obtain ⟨hsG, hsr⟩ := Finset.mem_filter.mp hs
    by_cases hconst : wireClass I.c (.gate s) = .const
    · exact Or.inr (Or.inl ⟨s, mem_gatesOf.mpr hconst, hsr, I.tr 0#64 (.gate s), fun w =>
        trace_const_of_empty_support I.c _ hconst (I.env w) (I.env 0#64)⟩)
    obtain ⟨G⟩ := binGate_of_nonconst I.c s hconst
    have hng : (wireClass I.c (.gate s)).hasGuess = false := by
      rcases Finset.mem_union.mp hsG with h | h <;> rw [mem_gatesOf.mp h]
    have hsO : s ∈ gatesOf I.c .obs := by
      rcases Finset.mem_union.mp hsG with h | h
      · exact absurd (mem_gatesOf.mp h) hconst
      · exact h
    have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans hng)
    have hinput : ∀ {w : Wire (64 + digitWidth I.rs) I.c.size},
        (∀ j : Fin I.c.size, w = .gate j → j < s) → (wireClass I.c w).hasGuess = false →
        ∃ i : Fin 64, w = .input (Fin.castAdd _ i) :=
      fun hwlt hw => (wire_cases_guessFree hw).resolve_right fun ⟨j, hj, hjG⟩ => by
        have hjF : j ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r) :=
          Finset.mem_filter.mpr ⟨hjG, lt_trans (hwlt j hj) hsr⟩
        exact lt_irrefl _ ((Finset.card_le_one.mp hsmall j hjF s hs) ▸ hwlt j hj)
    obtain ⟨i, hi⟩ := hinput G.lhs_lt hl
    obtain ⟨j, hj⟩ := hinput G.rhs_lt hr'
    have hval : ∀ w : u64, I.tr w (.gate s) =
        boolBin G.isXor ((I.obs w).getLsbD i.val) ((I.obs w).getLsbD j.val) := fun w => by
      rw [InvCircuit.tr, G.trace_eq, hi, hj, ← InvCircuit.tr, ← InvCircuit.tr, I.tr_obs, I.tr_obs]
    cases hisXor : G.isXor
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, fun w => by rw [hval w, hisXor, boolBin_false]⟩))
    · have hval' : ∀ w : u64, I.tr w (.gate s) =
          ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val) := fun w => by
        rw [hval w, hisXor, boolBin_true]
      exact Or.inr (Or.inr (Or.inr ⟨s, hsO, hsr, i, j, hval', hval'⟩))
  have hrO := mem_gatesOf.mp hr
  obtain ⟨G⟩ := binGate_of_nonconst I.c r (by simp [hrO])
  have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [hrO]))
  have toCone : ∀ {w : Wire (64 + digitWidth I.rs) I.c.size},
      (∀ j : Fin I.c.size, w = .gate j → j < r) → (wireClass I.c w).hasGuess = false →
      (∃ i : Fin 64, w = .input (Fin.castAdd _ i)) ∨
        ∃ s, w = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r) :=
    fun hwlt hw => (wire_cases_guessFree hw).imp id
      fun ⟨j, hj, hjG⟩ => ⟨j, hj, Finset.mem_filter.mpr ⟨hjG, hwlt j hj⟩⟩
  have hv := toCone G.lhs_lt hl
  have hv' := toCone G.rhs_lt hr'
  have hval : ∀ w : u64, w.getLsbD k.val = boolBin G.isXor (I.tr w G.lhs) (I.tr w G.rhs) :=
    fun w => (I.tr_gate_of_output hout w).symm.trans (G.trace_eq (I.env w))
  have hObsIn : ∀ (l : Fin 64) (u : Wire (64 + digitWidth I.rs) I.c.size),
      ((∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨
        ∃ s, u = .gate s ∧ s ∈ (gatesOf I.c .const ∪ gatesOf I.c .obs).filter (· < r)) →
      (∀ w : u64, w.getLsbD k.val = boolBin G.isXor ((I.obs w).getLsbD l.val) (I.tr w u)) →
      (k.val = 4 ∧ ∃ s ∈ gatesOf I.c .const, s < r) ∨
      (∃ s ∈ gatesOf I.c .obs, s < r ∧
        ∃ l i j : Fin 64,
          (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
          (∀ w : u64, w.getLsbD k.val =
            ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)))) := by
    intro l u hu hlu
    cases hisXor : G.isXor
    · exact (obs_and_ne_highBit I.hobs l k hk _ fun w => by
        rw [hlu w, hisXor, boolBin_false]).elim
    rcases hLeaf u hu with ⟨i, hf⟩ | ⟨s, hsC, hsr, b, hf⟩ | ⟨i, j, hf⟩ |
        ⟨s, hsO, hsr, i, j, hsVal, hf⟩
    · exact (obs_xor_obs_ne_highBit I.hobs l i k hk fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]).elim
    · cases b
      · obtain ⟨w, hlow, hl'⟩ := I.hobs.highConst_flip false l
        have hw := hlu w
        rw [hisXor, boolBin_true, hf w, Bool.xor_false, hl', hlow k hk] at hw
        exact Bool.noConfusion hw
      · rcases (show k.val = 4 ∨ 5 ≤ k.val by omega) with hk4 | hk5
        · exact Or.inl ⟨hk4, s, hsC, hsr⟩
        · exact (obs_not_ne_hiBit I.hobs l k hk5 fun w => by
            rw [hlu w, hisXor, boolBin_true, hf w, Bool.xor_true]).elim
    · exact (obs_xor_and_ne_highBit I.hobs l i k hk _ fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]).elim
    · exact Or.inr ⟨s, hsO, hsr, l, i, j, hsVal, fun w => by
        rw [hlu w, hisXor, boolBin_true, hf w]⟩
  rcases hv with ⟨l, hl'⟩ | ⟨s, hsEq, hs⟩
  · exact hObsIn l G.rhs hv' fun w => by rw [hval w, hl', I.tr_obs]
  rcases hv' with ⟨l, hl'⟩ | ⟨s', hs'Eq, hs'⟩
  · exact hObsIn l (.gate s) (.inr ⟨s, rfl, hs⟩) fun w => by
      rw [hval w, hsEq, hl', boolBin_comm, I.tr_obs]
  obtain rfl : s = s' := Finset.card_le_one.mp hsmall s hs s' hs'
  cases hisXor : G.isXor
  · rcases hLeaf (.gate s) (.inr ⟨s, rfl, hs⟩) with ⟨i, hf⟩ | ⟨_, _, _, b, hf⟩ | ⟨i, j, hf⟩ |
        ⟨_, _, _, i, j, _, hf⟩
    · obtain ⟨w, hlow, hi⟩ := I.hobs.highConst_flip false i
      have hw := hval w
      rw [hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w, hi, hlow k hk] at hw
      exact Bool.noConfusion hw
    · exact (hnotConst b fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (obs_and_ne_highBit I.hobs i k hk (fun w => (I.obs w).getLsbD j.val) fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (obs_xor_obs_ne_highBit I.hobs i j k hk fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
  · exact (hnotConst false fun w => by
      rw [hval w, hisXor, hsEq, hs'Eq, boolBin_true, Bool.xor_self]).elim

lemma obs_high_output_pair_implies_xorXorAny (I : Tier2Inv) {ka kb : Fin 64} {ra rb : Fin I.c.size}
    (hka : 4 ≤ ka.val) (hkb : 4 ≤ kb.val) (hkab : ka ≠ kb)
    (houta : I.c.outputs ka = .gate ra) (houtb : I.c.outputs kb = .gate rb)
    (hra : ra ∈ gatesOf I.c .obs) (hrb : rb ∈ gatesOf I.c .obs) (hlt : ra < rb) :
    XorXorAny I := by
  have hlt' : ra.val < rb.val := hlt
  have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt I.hsize
  have hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < ra)).card ≤ 1 :=
    Finset.card_le_one.mpr fun s hs s' hs' => by
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)
  rcases obsGate_high_output_eq_four_or_tripleXor I hka houta hra hsmall with
      ⟨hka4, κ, hκ, hκlt⟩ | ⟨_, _, _, l, i, j, _, hraVal⟩
  · exfalso
    have hκlt' : κ.val < ra.val := hκlt
    have hkb5 : 5 ≤ kb.val := by
      have : ka.val ≠ kb.val := fun h => hkab (Fin.ext h)
      omega
    let b₀ : Bool := I.tr 0#64 (.gate κ)
    have hκval : ∀ w : u64, I.tr w (.gate κ) = b₀ := fun w =>
      trace_const_of_empty_support I.c (.gate κ) (mem_gatesOf.mp hκ) (I.env w) (I.env 0#64)
    have hraval : ∀ w : u64, I.tr w (.gate ra) = w.getLsbD 4 := fun w => by
      rw [I.tr_gate_of_output houta, hka4]
    obtain ⟨G⟩ := binGate_of_nonconst I.c rb (by simp [mem_gatesOf.mp hrb])
    have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hrb]))
    obtain ⟨isXor, v, v', hvlt, hv'lt, _, htr⟩ := G
    dsimp only at hl hr'
    have htrB : ∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w v) (I.tr w v') :=
      fun w => (I.tr_gate_of_output houtb w).symm.trans (htr (I.env w))
    have hinput : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ j : Fin I.c.size, u = .gate j → j < rb) →
        (wireClass I.c u).hasGuess = false →
        (∃ i : Fin 64, u = .input (Fin.castAdd _ i)) ∨ u = .gate κ ∨ u = .gate ra := by
      intro u hult hu
      rcases wire_cases_guessFree hu with h | ⟨j, rfl, _⟩
      · exact Or.inl h
      · have hjlt : j.val < rb.val := hult j rfl
        by_cases hj0 : j.val = 0
        · exact Or.inr (Or.inl (congrArg Wire.gate (Fin.ext (by omega))))
        · exact Or.inr (Or.inr (congrArg Wire.gate (Fin.ext (by omega))))
    have hvW := hinput v hvlt hl
    have hv'W := hinput v' hv'lt hr'
    have hsame : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, u = .gate κ ∨ u = .gate ra →
        I.tr 0#64 u = I.tr (BitVec.twoPow 64 kb.val) u := by
      rintro u (rfl | rfl)
      · rw [hκval, hκval]
      · rw [hraval, hraval, BitVec.getLsbD_zero, BitVec.getLsbD_twoPow,
          decide_eq_false (show kb.val ≠ 4 by omega), Bool.and_false]
    cases isXor with
    | true =>
      have hObsOther : ∀ (p : Fin 64) (u : Wire (64 + digitWidth I.rs) I.c.size),
          ((∃ q : Fin 64, u = .input (Fin.castAdd _ q)) ∨ u = .gate κ ∨ u = .gate ra) →
          (∀ w : u64, w.getLsbD kb.val = ((I.obs w).getLsbD p.val ^^ I.tr w u)) → False := by
        rintro p u (⟨q, rfl⟩ | rfl | rfl) heq
        · exact obs_xor_obs_ne_highBit I.hobs p q kb hkb fun w => by rw [heq w, I.tr_obs]
        · cases hb0 : b₀
          · obtain ⟨w, hlow, hp⟩ := I.hobs.highConst_flip false p
            have hw := heq w
            rw [hκval w, hb0, Bool.xor_false, hp, hlow kb hkb] at hw
            exact Bool.noConfusion hw
          · exact obs_not_ne_hiBit I.hobs p kb hkb5 fun w => by
              rw [heq w, hκval w, hb0, Bool.xor_true]
        · exact obs_bin_seedBit_impossible I.hobs hkb (by decide : 4 ≤ (4 : Fin 64).val) true
            fun w => by rw [heq w, hraval w]; rfl
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact hObsOther p v' hv'W fun w => by rw [htrB w, boolBin_true, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact hObsOther p v (.inr hv) fun w => by rw [htrB w, boolBin_true, I.tr_obs, Bool.xor_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD kb kb,
        decide_eq_true rfl] at h0
      exact Bool.noConfusion h0
    | false =>
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact obs_and_ne_highBit I.hobs p kb hkb (fun w => I.tr w v') fun w => by
          rw [htrB, boolBin_false, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact obs_and_ne_highBit I.hobs p kb hkb (fun w => I.tr w v) fun w => by
          rw [htrB, boolBin_false, I.tr_obs, Bool.and_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD kb kb,
        decide_eq_true rfl] at h0
      exact Bool.noConfusion h0
  · exact ⟨ka, l, i, j, hka, hraVal⟩

lemma obsGate_size1_ne_xor_highSeedBits (I : Tier2Inv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hGo : (gatesOf I.c .obs).card = 1) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hnotConst : ∀ b : Bool, ¬ ∀ w : u64, b = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro b hb
    have h0 := hb 0#64
    have h1 := hb (BitVec.twoPow 64 a.val)
    simp only [BitVec.getLsbD_zero, twoPow_getLsbD, decide_true, decide_eq_false ham.symm,
      Bool.xor_false] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  have hobsConst : ∀ (isXor : Bool) (p : Fin 64) (b : Bool),
      ¬ ∀ w : u64, boolBin isXor ((I.obs w).getLsbD p.val) b =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    intro isXor p b h
    cases isXor
    · cases b
      · exact hnotConst false fun w => by simpa [boolBin_false] using h w
      · obtain ⟨w, hhigh, hp⟩ := I.hobs.highConst_flip false p
        have hw := h w
        rw [hhigh a ha, hhigh m hm, Bool.xor_self, boolBin_false, hp] at hw
        simp at hw
    · obtain ⟨w, hhigh, hp⟩ := I.hobs.highConst_flip b p
      have hw := h w
      rw [hhigh a ha, hhigh m hm, Bool.xor_self, boolBin_true, hp] at hw
      cases b <;> simp at hw
  have hrO := mem_gatesOf.mp hr'O
  obtain ⟨G⟩ := binGate_of_nonconst I.c r' (by simp [hrO])
  have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [hrO]))
  obtain ⟨isXor, v, v', hlt, hlt', _, htr⟩ := G
  dsimp only at hl hr'
  have harg : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k : Fin I.c.size, u = .gate k → k < r') →
      (wireClass I.c u).hasGuess = false →
      (∃ i : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD i.val) ∨
      (∃ b : Bool, ∀ w : u64, I.tr w u = b) := by
    intro u hult hu
    rcases wire_cases_guessFree hu with ⟨i, rfl⟩ | ⟨j, rfl, hjG⟩
    · exact Or.inl ⟨i, fun w => I.tr_obs w i⟩
    · rcases Finset.mem_union.mp hjG with hjC | hjO
      · exact Or.inr ⟨I.tr 0#64 (.gate j), fun w =>
          trace_const_of_empty_support I.c (.gate j) (mem_gatesOf.mp hjC)
            (I.env w) (I.env 0#64)⟩
      · have heq := Finset.card_le_one.mp (le_of_eq hGo) j hjO r' hr'O
        exact absurd (heq ▸ hult j rfl) (lt_irrefl _)
  have hbin : ∀ w : u64, boolBin isXor (I.tr w v) (I.tr w v') =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w =>
    (htr (I.env w)).symm.trans (hval w)
  rcases harg v hlt hl with ⟨p, hp⟩ | ⟨b₁, hb₁⟩ <;> rcases harg v' hlt' hr' with ⟨q, hq⟩ | ⟨b₂, hb₂⟩
  · cases isXor
    · exact obs_and_ne_xor_highBits I.hobs p q a m ham ha hm fun w => by
        simpa [hp w, hq w, boolBin_false] using hbin w
    · exact obs_xor_obs_ne_xor_highSeedBits I.hobs p q a m ha hm ham fun w => by
        simpa [hp w, hq w, boolBin_true] using hbin w
  · exact hobsConst isXor p b₂ fun w => by simpa [hp w, hb₂ w] using hbin w
  · exact hobsConst isXor q b₁ fun w => by
      rw [boolBin_comm]; simpa [hb₁ w, hq w] using hbin w
  · exact hnotConst (boolBin isXor b₁ b₂) fun w => by simpa [hb₁ w, hb₂ w] using hbin w

lemma classify_circuit (I : Tier2Inv) : Covered I ∨ OneSlack I ∨ XorXorAny I := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum : (outputsOf I.c .obs).card + (outputsOf I.c .guess).card +
      (outputsOf I.c .mix).card = 64 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0 : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0 ⊢; omega
  have hmix := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hT := card_le_of_outputs_are_gates I.c hinj _ _ (high_obs_output_is_gate I)
  have hobsT := S_obs_card_le_four_add_high I.c
  have hG := gate_classes_card I.c
  have hS58 : (outputsOf I.c .guess).card ≤ 58 := I.toInvCircuit.outputsOf_guess_card_le hle
  set T := (outputsOf I.c .obs).filter (fun k => 4 ≤ k.val)
  have h_need_six : 6 ≤ (outputsOf I.c .obs).card + (outputsOf I.c .mix).card := by omega
  have h_obs_add_mix_ge_two : 2 ≤ (gatesOf I.c .obs).card + (gatesOf I.c .mix).card := by omega
  have h_const_add_guess_le_one :
      (gatesOf I.c .const).card + (gatesOf I.c .guess).card ≤ 1 := by omega
  have h_const_le_one : (gatesOf I.c .const).card ≤ 1 := by omega
  by_cases hT2 : 2 ≤ T.card
  · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨r₁, hr₁, ho₁⟩ := high_obs_output_is_gate I k₁ hk₁
    obtain ⟨r₂, hr₂, ho₂⟩ := high_obs_output_is_gate I k₂ hk₂
    have h4₁ := (Finset.mem_filter.mp hk₁).2
    have h4₂ := (Finset.mem_filter.mp hk₂).2
    rcases lt_trichotomy r₁ r₂ with h | rfl | h
    · exact Or.inr (Or.inr (obs_high_output_pair_implies_xorXorAny I h4₁ h4₂ hne ho₁ ho₂ hr₁ hr₂ h))
    · exact (hne (I.outputs_injective (ho₁.trans ho₂.symm))).elim
    · exact Or.inr (Or.inr (obs_high_output_pair_implies_xorXorAny I h4₂ h4₁ (Ne.symm hne) ho₂ ho₁ hr₂ hr₁ h))
  · have hT1 : T.card ≤ 1 := by omega
    have h_obs_le_five : (outputsOf I.c .obs).card ≤ 5 := by omega
    have h_mix_pos : 1 ≤ (gatesOf I.c .mix).card := by omega
    have h_not_all_obsConst : (gatesOf I.c .const).card + (gatesOf I.c .obs).card < 3 := by omega
    have hC1 : ∀ k ∈ outputsOf I.c .obs, 4 ≤ k.val →
        k.val = 4 ∧ 1 ≤ (gatesOf I.c .const).card := by
      intro k hk hk4
      obtain ⟨r, hr, hout⟩ := high_obs_output_is_gate I k (Finset.mem_filter.mpr ⟨hk, hk4⟩)
      have hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < r)).card ≤ 1 := by
        have hrU : r ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := Finset.mem_union_right _ hr
        have hssub := Finset.card_lt_card
          ((Finset.filter_ssubset (p := fun s => s < r)).mpr ⟨r, hrU, lt_irrefl r⟩)
        have hunion := Finset.card_union_le (gatesOf I.c .const) (gatesOf I.c .obs)
        omega
      rcases obsGate_high_output_eq_four_or_tripleXor I hk4 hout hr hsmall with
          ⟨hk4', s, hs, _⟩ | ⟨s, hsO, hsr, _, i, j, hsVal, _⟩
      · exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
      · exfalso
        have hGo2 : 2 ≤ (gatesOf I.c .obs).card := by
          have hsub : ({s, r} : Finset (Fin I.c.size)) ⊆ gatesOf I.c .obs :=
            Finset.insert_subset hsO (Finset.singleton_subset_iff.mpr hr)
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hsr.ne] at this
        have hGo_eq2 : (gatesOf I.c .obs).card = 2 := by omega
        have hGm_eq1 : (gatesOf I.c .mix).card = 1 := by omega
        have hGg_eq0 : (gatesOf I.c .guess).card = 0 := by omega
        have hT_eq1 : T.card = 1 := by
          have : 1 ≤ T.card := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hk4⟩⟩
          omega
        have hSobs5 : (outputsOf I.c .obs).card = 5 := by omega
        have hSmix1 : (outputsOf I.c .mix).card = 1 := by omega
        have hSguess58 : (outputsOf I.c .guess).card = 58 := by omega
        have hprod_eq : I.rs.prod = 2 ^ (outputsOf I.c .guess).card := by
          rw [hSguess58] at hcap ⊢; omega
        have hlow4 : ∀ x : Fin 64, x ∉ outputsOf I.c .obs → 4 ≤ x.val := by
          intro x hx
          have hsplit := Finset.card_filter_add_card_filter_not (s := outputsOf I.c .obs)
            (fun y : Fin 64 => 4 ≤ y.val)
          have hsub : (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) ⊆ lowBits 4 :=
            fun y hy => mem_lowBits.mpr (by have := (Finset.mem_filter.mp hy).2; omega)
          have hcard4 := card_lowBits (n := 4) (by decide)
          have heq4 : (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) = lowBits 4 :=
            Finset.eq_of_subset_of_card_le hsub (by change T.card + _ = _ at hsplit; omega)
          by_contra hlt4
          have hmem : x ∈ (outputsOf I.c .obs).filter (fun y : Fin 64 => ¬ 4 ≤ y.val) := by
            rw [heq4, mem_lowBits]; omega
          exact hx (Finset.mem_filter.mp hmem).1
        obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
        obtain ⟨r_mix, hr_mix, ha⟩ := S_mix_output_is_gate I.c a haS
        have hmin : IsLeast ↑(gatesOf I.c .mix) r_mix :=
          ⟨hr_mix, fun q hq => by
            rw [Finset.card_le_one.mp (le_of_eq hGm_eq1) q hq r_mix hr_mix]⟩
        obtain ⟨G, huObs, huGuess⟩ := earliestMixGate_inputs I.c hmin
        have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg_eq0
        obtain ⟨j_g, hj_g⟩ : ∃ j_g : Fin (digitWidth I.rs), G.rhs = .input (Fin.natAdd 64 j_g) := by
          rcases wire_cases G.rhs with ⟨p, hp⟩ | ⟨j_g, hj_g⟩ | ⟨q, hq⟩
          · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
          · exact ⟨j_g, hj_g⟩
          · exact absurd (hGg0 ▸ mem_gatesOf.mpr (hq ▸ huGuess)) (Finset.notMem_empty q)
        have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
          (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card hprod_eq).symm
        have hunivG : guessInIndices I.c = Finset.univ :=
          Finset.eq_univ_of_card _
            (by rw [card_guessInIndices I.c hinj hGg_eq0, hguessD, Fintype.card_fin])
        obtain ⟨m, hmS, hm⟩ := (Finset.mem_filter.mp (hunivG ▸ Finset.mem_univ j_g)).2
        have haO : a ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h); simp at this
        have hmO : m ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
        have ha4 : 4 ≤ a.val := hlow4 a haO
        have hm4 : 4 ≤ m.val := hlow4 m hmO
        have ham : a ≠ m := fun h => by rw [h, hm] at ha; cases ha
        have hka : k ≠ a := fun h => haO (h ▸ hk)
        have hvalM : ∀ w : u64,
            w.getLsbD a.val = boolBin G.isXor (I.tr w G.lhs) (w.getLsbD m.val) := fun w => by
          rw [← I.tr_gate_of_output ha w, InvCircuit.tr, G.trace_eq, hj_g,
            ← InvCircuit.tr, ← InvCircuit.tr, I.tr_guess, I.digit_of_output hm w]
        rcases wire_cases G.lhs with ⟨p, hp⟩ | ⟨j', hj'⟩ | ⟨q, hq⟩
        · exact obs_bin_seedBit_impossible I.hobs ha4 hm4 G.isXor fun w => by
            rw [hvalM w, hp, I.tr_obs]
        · rw [hj', wireClass_natAdd] at huObs; simp at huObs
        · have hGo_pair : gatesOf I.c .obs = {s, r} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hsO (Finset.singleton_subset_iff.mpr hr))
              (by rw [Finset.card_pair hsr.ne, hGo_eq2])).symm
          have hqO : q ∈ ({s, r} : Finset (Fin I.c.size)) :=
            hGo_pair ▸ mem_gatesOf.mpr (hq ▸ huObs)
          rcases Finset.mem_insert.mp hqO with rfl | hqr
          · cases hisXor : G.isXor
            · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate q)) fun w => by
                simpa [hisXor, hq, boolBin_false, Bool.and_comm] using hvalM w
            · exact obs_xor_obs_ne_xor_highSeedBits I.hobs i j a m ha4 hm4 ham fun w => by
                have hw := hvalM w
                rw [hisXor, hq, boolBin_true, hsVal w] at hw
                rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · rw [Finset.mem_singleton.mp hqr] at hq
            exact highBit_ne_boolBin_bits hka ham.symm G.isXor fun w => by
              rw [hvalM w, hq, I.tr_gate_of_output hout w]
    by_cases h58 : (outputsOf I.c .guess).card = 58
    · exact Or.inl ⟨by rw [h58] at hcap ⊢; omega, by omega, hC1, h_const_le_one⟩
    · have hT0 : T = ∅ := by
        by_contra hTne
        obtain ⟨k₀, hk₀⟩ := Finset.ne_empty_iff_nonempty.mp hTne
        have hnc : 1 ≤ (gatesOf I.c .const).card :=
          (hC1 k₀ (Finset.mem_filter.mp hk₀).1 (Finset.mem_filter.mp hk₀).2).2
        have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
        have h_need_seven : 7 ≤ (outputsOf I.c .obs).card + (outputsOf I.c .mix).card := by omega
        have h_mix_le_one : (gatesOf I.c .mix).card ≤ 1 := by omega
        omega
      have hsub : outputsOf I.c .obs ⊆ lowBits 4 := fun k hk =>
        mem_lowBits.mpr (by
          by_contra h
          exact Finset.notMem_empty k (hT0 ▸ Finset.mem_filter.mpr ⟨hk, by omega⟩))
      have hTcard : T.card = 0 := by rw [hT0]; rfl
      have hcard4 := card_lowBits (n := 4) (by decide)
      have hSobs4 : (outputsOf I.c .obs).card = 4 := by have := Finset.card_le_card hsub; omega
      have hSmix3 : (outputsOf I.c .mix).card = 3 := by omega
      have h57 : (outputsOf I.c .guess).card = 57 := by omega
      have h_const_zero : (gatesOf I.c .const).card = 0 := by omega
      exact Or.inr (Or.inl ⟨by rw [h57]; exact hle,
        Finset.eq_of_subset_of_card_le hsub (by omega), hSmix3,
        Finset.card_eq_zero.mp h_const_zero⟩)

lemma covered_impossible (I : Tier2Inv) (h : Covered I) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hobsHigh := h.obs_high
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h4card := card_lowBits (n := 4) (by decide)
  have h5card := card_lowBits (n := 5) (by decide)
  have hobsSub5 : outputsOf I.c .obs ⊆ lowBits 5 := fun k hk => by
    by_cases hk4 : 4 ≤ k.val
    · have := (hobsHigh k hk hk4).1
      exact mem_lowBits.mpr (by omega)
    · exact mem_lowBits.mpr (by omega)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 := h5card ▸ Finset.card_le_card hobsSub5
  have hobsSub4 : (4 : Fin 64) ∉ outputsOf I.c .obs → outputsOf I.c .obs ⊆ lowBits 4 :=
    fun h4 k hk => mem_lowBits.mpr (by
      by_contra hlt
      have hk4 : k = 4 := Fin.ext (hobsHigh k hk (by omega)).1
      exact h4 (hk4 ▸ hk))
  have hfourGates : (4 : Fin 64) ∈ outputsOf I.c .obs →
      1 ≤ (gatesOf I.c .const).card ∧ 1 ≤ (gatesOf I.c .obs).card := fun h4 => by
    obtain ⟨r, hr, _⟩ := high_obs_output_is_gate I 4 (Finset.mem_filter.mpr ⟨h4, by decide⟩)
    exact ⟨(hobsHigh 4 h4 (by decide)).2, Finset.card_pos.mpr ⟨r, hr⟩⟩
  have hobsEq5 : (4 : Fin 64) ∈ outputsOf I.c .obs → outputsOf I.c .obs = lowBits 5 :=
    fun h4 => by
      have h_const_obs := hfourGates h4
      have h_mix_le_one : (gatesOf I.c .mix).card ≤ 1 := by omega
      exact Finset.eq_of_subset_of_card_le hobsSub5 (by omega)
  have h_obs_regime : (outputsOf I.c .obs).card ≤ 4 ∨
      (1 ≤ (gatesOf I.c .const).card ∧ 1 ≤ (gatesOf I.c .obs).card) := by
    by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
    · exact Or.inr (hfourGates h4)
    · exact Or.inl (h4card ▸ Finset.card_le_card (hobsSub4 h4))
  have h_mix_output_pos : 1 ≤ (outputsOf I.c .mix).card := by omega
  have hne : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (h_mix_output_pos.trans hmixle)
  have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
    (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card h.prod_eq).symm
  have hcov : (gatesOf I.c .guess).card = 0 →
      ∀ j : Fin (digitWidth I.rs),
        ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun hGg j => by
    have huniv : guessInIndices I.c = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [card_guessInIndices I.c hinj hGg, hguessD, Fintype.card_fin])
    have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  let r₀ := (gatesOf I.c .mix).min' hne
  have hmin := (gatesOf I.c .mix).isLeast_min' hne
  by_cases h_earliestMix_isOutput : ∃ a, I.c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := h_earliestMix_isOutput
    have hNotObsHigh : 1 ≤ (gatesOf I.c .obs).card + (gatesOf I.c .guess).card →
        ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 4 ≤ k.val := fun h_obs_or_guess k hk => by
      by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
      · rw [hobsEq5 h4, mem_lowBits] at hk
        omega
      · have h_obs_ge_four : 4 ≤ (outputsOf I.c .obs).card := by omega
        rw [Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega), mem_lowBits] at hk
        omega
    obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
      earliestMixGate_inputs I.c hmin
    have haO : a ∉ outputsOf I.c .obs := fun h => by
      have := mem_outputsOf.mp h; rw [ha, mem_gatesOf.mp hmin.1] at this; simp at this
    have hGuessSeed : (gatesOf I.c .guess).card = 0 →
        ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val :=
      fun hGg => by
        have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg
        obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth I.rs), uGuess = .input (Fin.natAdd 64 j) := by
          rcases wire_cases uGuess with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huGuess; simp at huGuess
          · exact ⟨j, rfl⟩
          · exact absurd (hGg0 ▸ mem_gatesOf.mpr huGuess) (Finset.notMem_empty k)
        obtain ⟨m, hmS, hm⟩ := hcov hGg j
        exact ⟨m, hmS, (fun h => by rw [h, hm] at ha; cases ha),
          fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩
    rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · by_cases hGg : (gatesOf I.c .guess).card = 0
      · obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
        have hmO : m ∉ outputsOf I.c .obs := fun h => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
        have hPairHigh : 4 ≤ a.val ∨ 4 ≤ m.val := by
          by_cases h4 : (4 : Fin 64) ∈ outputsOf I.c .obs
          · have ha_notLow5 : ¬ a.val < 5 := by rw [← mem_lowBits, ← hobsEq5 h4]; exact haO
            exact Or.inl (by omega)
          · by_contra hcon
            push Not at hcon
            have hsub : insert a (insert m (outputsOf I.c .obs)) ⊆ lowBits 4 := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.1
              rcases Finset.mem_insert.mp hk with rfl | hk
              · exact mem_lowBits.mpr hcon.2
              exact hobsSub4 h4 hk
            have haM : a ∉ insert m (outputsOf I.c .obs) := by
              rw [Finset.mem_insert, not_or]; exact ⟨ham, haO⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem haM, Finset.card_insert_of_notMem hmO, h4card] at hcard
            have h_need_four_mix : 4 ≤ (gatesOf I.c .mix).card := by omega
            omega
        have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (w.getLsbD m.val) :=
          fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr,
              I.tr_obs, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hval w)
        · exact obs_ne_xor_seedBits I.hobs i a m hPairHigh fun w => by
            rw [hval w, boolBin_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · have h4 := hNotObsHigh (by omega)
        have h_no_const : (gatesOf I.c .const).card = 0 := by omega
        have hZ := S_guess_clear_forces_guess_zero I h.prod_eq
          (Or.inl (Finset.card_eq_zero.mp h_no_const))
        have hGuessHigh : ∀ k ∈ outputsOf I.c .guess, 4 ≤ k.val := fun k hk =>
          h4 k (fun h => by have := (mem_outputsOf.mp hk).symm.trans (mem_outputsOf.mp h); simp at this)
        exact obs_bin_zeroOnLow_ne_highBit I.hobs (h4 a haO) isXor (fun w => I.tr w uGuess)
          (fun w hw => hZ w (fun k hk => hw k (hGuessHigh k hk)) uGuess huGuess)
          (fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, I.tr_obs])
    · rw [wireClass_natAdd] at huObs; simp at huObs
    · have hr'O : r' ∈ gatesOf I.c .obs := mem_gatesOf.mpr huObs
      have hobsLe1 : (gatesOf I.c .obs).card ≤ 1 := by omega
      have hGo1 : (gatesOf I.c .obs).card = 1 :=
        le_antisymm hobsLe1 (Finset.card_pos.mpr ⟨r', hr'O⟩)
      have hGg : (gatesOf I.c .guess).card = 0 := by omega
      have h4 := hNotObsHigh (by omega)
      obtain ⟨m, hmS, ham, hmw⟩ := hGuessSeed hGg
      have hmO : m ∉ outputsOf I.c .obs := fun h => by
        have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h); simp at this
      have hmain : ∀ w : u64,
          w.getLsbD a.val = boolBin isXor (I.tr w (.gate r')) (w.getLsbD m.val) := fun w => by
        rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr, hmw w]
      cases isXor
      · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate r')) (fun w => by
          simpa [boolBin_false, Bool.and_comm] using hmain w)
      · exact obsGate_size1_ne_xor_highSeedBits I hr'O hGo1 (h4 a haO) (h4 m hmO) ham fun w => by
          have hw := hmain w
          rw [boolBin_true] at hw
          rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · push Not at h_earliestMix_isOutput
    have h1 := S_mix_card_add_unused_le I.c hinj {r₀}
      (Finset.singleton_subset_iff.mpr hmin.1)
      (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact h_earliestMix_isOutput k)
    rw [Finset.card_singleton] at h1
    have h4 : (4 : Fin 64) ∉ outputsOf I.c .obs := fun h4 => by
      have h_const_obs := hfourGates h4
      have h_need_four_gates : 4 ≤ I.c.size := by omega
      omega
    have hobsSet : outputsOf I.c .obs = lowBits 4 := by
      have h_mix_le_two : (outputsOf I.c .mix).card ≤ 2 := by omega
      exact Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega)
    have hSobs4 : (outputsOf I.c .obs).card = 4 := by rw [hobsSet]; exact h4card
    have hGmix3 : (gatesOf I.c .mix).card = 3 := by omega
    have hsize3 : I.c.size = 3 := by omega
    have huniv : gatesOf I.c .mix = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hGmix3, Fintype.card_fin, hsize3])
    have hGguess : (gatesOf I.c .guess).card = 0 := by omega
    have hr₀0 : r₀.val = 0 := by
      have hle : r₀.val ≤ 0 :=
        hmin.2 (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin I.c.size))
      omega
    let r₁ : Fin I.c.size := ⟨1, by omega⟩
    have hne01 : r₀ ≠ r₁ := fun h => by
      have := congrArg Fin.val h; simp only [r₁] at this; omega
    have hr₁out : ∃ a, I.c.outputs a = .gate r₁ := by
      by_contra hno
      push Not at hno
      have h2 := S_mix_card_add_unused_le I.c hinj {r₀, r₁}
        (by rw [huniv]; exact Finset.subset_univ _)
        (fun r hr => by rcases Finset.mem_insert.mp hr with rfl | hr
                        · exact h_earliestMix_isOutput
                        · rw [Finset.mem_singleton.mp hr]; exact hno)
      rw [Finset.card_pair hne01] at h2
      omega
    obtain ⟨a, ha⟩ := hr₁out
    have hhigh : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 4 ≤ k.val :=
      fun k hk => not_lt.mp (by
        rw [← mem_lowBits, ← hobsSet]
        intro h; rw [mem_outputsOf.mp h] at hk; cases hk)
    have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
    have ha4 : 4 ≤ a.val := hhigh a (by rw [ha, mem_gatesOf.mp hr₁mix])
    have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
        ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
      obtain ⟨m, hm, hmo⟩ := hcov hGguess j
      exact ⟨m, hhigh m (by rw [mem_outputsOf.mp hm]),
        (fun h => by rw [h, ha] at hmo; cases hmo),
        I.digit_of_output hmo⟩
    obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
    have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
      rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
    obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
      gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
    have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
      (I.tr_gate_of_output ha w).symm.trans (htr (I.env w))
    obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀
    cases isXor with
    | false =>
      cases hshape with
      | gateGate =>
        exact obs_bin_seedBit_impossible I.hobs ha4 hm₀4 isXor₀ fun w => by
          rw [hval w, boolBin_false, Bool.and_self, hg0, hm₀]
      | gateObs i =>
        exact obs_and_ne_highBit I.hobs i a ha4 (fun w => I.tr w (.gate r₀)) (fun w => by
          simpa [boolBin_false, I.tr_obs, Bool.and_comm] using (hval w).symm)
      | gateGuess j =>
        obtain ⟨m, _, hma, hmw⟩ := hU j
        exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) (fun w => by
          simpa [boolBin_false, I.tr_guess, hmw, Bool.and_comm] using hval w)
      | obsGuess i j =>
        exact obs_and_ne_highBit I.hobs i a ha4 (fun w => I.digit w j) (fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hval w).symm)
    | true =>
      cases hshape with
      | gateGate =>
        have hw := hval (BitVec.twoPow 64 a.val)
        simp only [boolBin_true, Bool.xor_self, twoPow_getLsbD, decide_true] at hw
        exact Bool.noConfusion hw
      | gateObs i =>
        cases isXor₀
        · obtain ⟨w, hlow, hi⟩ := I.hobs.highConst_flip false i
          have hw := hval w
          simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hlow a ha4, hlow m₀ hm₀4, hi,
            Bool.not_false, Bool.and_false, Bool.false_xor] at hw
          exact Bool.noConfusion hw
        · exact obs_xor_obs_ne_xor_highSeedBits I.hobs i₀ i a m₀ ha4 hm₀4
            (Ne.symm hm₀a) fun w => by
              have hw := hval w
              simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
              rw [hw]
              cases (I.obs w).getLsbD i₀.val <;> cases (I.obs w).getLsbD i.val <;>
                cases w.getLsbD m₀.val <;> rfl
      | gateGuess j =>
        obtain ⟨m', hm'4, hm'a, hm'⟩ := hU j
        cases isXor₀
        · have hw := hval (BitVec.twoPow 64 a.val)
          simp only [hg0, I.tr_guess, boolBin_true, boolBin_false, hm₀, hm', twoPow_getLsbD,
            decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
            Bool.xor_false] at hw
          exact Bool.noConfusion hw
        · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highConst_flip false i₀
          have hw := hval w
          simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm', hlow a ha4, hlow m₀ hm₀4, hlow m' hm'4,
            hi₀, Bool.not_false, Bool.xor_false] at hw
          exact Bool.noConfusion hw
      | obsGuess i j =>
        obtain ⟨m', hm'4, _, hm'⟩ := hU j
        exact obs_bin_seedBit_impossible I.hobs ha4 hm'4 true fun w => by
          rw [hval w, I.tr_obs, I.tr_guess, hm']

lemma oneSlack_impossible (I : Tier2Inv) (h : OneSlack I) : False := by
  have hprod := h.prod_le
  have hobsSet := h.obs_eq
  have hmixCard := h.mix_card
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hsize3 : I.c.size = 3 := by omega
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hge4 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 4 ≤ k.val :=
    fun k hk => not_lt.mp (by
      rw [← mem_lowBits, ← hobsSet]
      intro h; rw [mem_outputsOf.mp h] at hk; cases hk)
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r => by
    by_contra hno
    push Not at hno
    have h1 := S_mix_card_add_unused_le I.c hinj {r}
      (by rw [hGmix]; exact Finset.subset_univ _)
      (fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hno)
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  have ha : 4 ≤ a.val := hge4 a (by rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)])
  have hb : 4 ≤ b.val := hge4 b (by rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)])
  have hab : a ≠ b := fun h => by
    subst h; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  have h_gate0_isXor : isXor₀ = true := by
    cases isXor₀
    · exact (obs_and_ne_highBit I.hobs i₀ a ha (fun w => I.digit w α₀) (fun w => (hg0 w).symm)).elim
    · rfl
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hge4 m (by rw [mem_outputsOf.mp hmS]),
      (fun h => by rw [h, hob] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hObsXorGuess : ∀ {x : Fin 64}, 4 ≤ x.val → ∀ {i : Fin 64} {j : Fin (digitWidth I.rs)},
      (∀ w : u64, w.getLsbD x.val = ((I.obs w).getLsbD i.val ^^ I.digit w j)) →
      j ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) := by
    intro x hx i j hval
    have hxor : ∀ o d : Bool, d = ((o ^^ d) ^^ o) := by decide
    refine ⟨fun hj => ?_, fun w => by rw [hval w]; exact hxor _ _⟩
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact obs_bin_seedBit_impossible I.hobs hx (hge4 m (by rw [mem_outputsOf.mp hmS])) true
      fun w => by rw [hval w, I.digit_of_output hmo]; rfl
  subst h_gate0_isXor
  obtain ⟨hα₀, h0⟩ := hObsXorGuess ha hg0
  have hJcard : (guessInIndices I.c).card = (outputsOf I.c .guess).card :=
    card_guessInIndices I.c hinj hGguess
  rcases digitBits_allOnes_forcing I.rs (outputsOf I.c .guess).card (guessInIndices I.c)
      hprod hJcard with hD | hF
  · have huniq : ∀ j ∉ guessInIndices I.c, j = α₀ := fun j hj =>
      Finset.card_le_one.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
        j (Finset.mem_compl.mpr hj) α₀ (Finset.mem_compl.mpr hα₀)
    obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
      gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
    have hval : ∀ w : u64, w.getLsbD b.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
      (I.tr_gate_of_output hob w).symm.trans (htr (I.env w))
    cases hshape with
    | gateGate =>
      exact highBit_ne_boolBin_bits hab hab isXor fun w => by
        rw [hval w, I.tr_gate_of_output hoa]
    | gateObs i =>
      exact obs_bin_seedBit_impossible I.hobs hb ha isXor fun w => by
        rw [hval w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]
    | gateGuess j =>
      have hv : ∀ w, w.getLsbD b.val = boolBin isXor (w.getLsbD a.val) (I.digit w j) :=
        fun w => by rw [hval w, I.tr_gate_of_output hoa, I.tr_guess]
      by_cases hj : j ∈ guessInIndices I.c
      · obtain ⟨m, _, hmb, hmw⟩ := hJw j hj
        exact highBit_ne_boolBin_bits hab hmb isXor fun w => by rw [hv w, hmw]
      obtain rfl : j = α₀ := huniq j hj
      cases isXor
      · exact highBit_ne_bit_and hab (fun w => I.digit w j) hv
      · obtain ⟨w, hlow, hi'⟩ := I.hobs.highConst_flip false i₀
        have hw := hv w
        rw [boolBin_true, h0, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hi', hlow b hb] at hw
        simp at hw
    | obsGuess i j =>
      cases isXor
      · exact obs_and_ne_highBit I.hobs i b hb (fun w => I.digit w j) fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hval w).symm
      · obtain ⟨hj, h1⟩ := hObsXorGuess hb fun w => by
          simpa [boolBin_true, I.tr_obs, I.tr_guess] using hval w
        obtain rfl : j = α₀ := huniq j hj
        have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
        exact obs_xor_obs_ne_xor_highSeedBits I.hobs i₀ i a b ha hb hab fun w =>
          hxor _ _ _ _ ((h0 w).symm.trans (h1 w))
  · obtain ⟨w, hhigh, hi₀⟩ := I.hobs.highConst_flip true i₀
    have hJtrue : ∀ j ∈ guessInIndices I.c, I.digit w j = true := fun j hj => by
      obtain ⟨m, hm4, _, hmw⟩ := hJw j hj
      rw [hmw w, hhigh m hm4]
    have hU0 : I.digit w α₀ = false := hF (I.guess w) hJtrue α₀ hα₀
    rw [h0 w, hhigh a ha, hi₀] at hU0
    simp at hU0

@[ext]
structure ObsAffine where
  mask : u64
  c1 : Bool
  chi : Bool

namespace ObsAffine

def obsBit (i : Fin 64) : ObsAffine := ⟨BitVec.twoPow 64 i.val, false, false⟩

def seedBit (k : Fin 64) : ObsAffine :=
  if k.val < 4 then ⟨BitVec.twoPow 64 k.val, false, false⟩
  else if k.val = 4 then ⟨BitVec.twoPow 64 4, true, false⟩
  else ⟨0#64, false, true⟩

instance : XorOp ObsAffine := ⟨fun a b => ⟨a.mask ^^^ b.mask, a.c1 ^^ b.c1, a.chi ^^ b.chi⟩⟩

lemma xor_mask (a b : ObsAffine) : (a ^^^ b).mask = a.mask ^^^ b.mask := rfl
lemma xor_c1 (a b : ObsAffine) : (a ^^^ b).c1 = (a.c1 ^^ b.c1) := rfl
lemma xor_chi (a b : ObsAffine) : (a ^^^ b).chi = (a.chi ^^ b.chi) := rfl

def evalRow (f : ObsAffine) (row : Fin 64 → u64) (r : Fin 64) : Bool :=
  gf2InnerProduct f.mask (row r) ^^ f.c1 ^^ (f.chi && decide (32 ≤ r.val))

abbrev eval (f : ObsAffine) (obs : u64 → u64) (r : Fin 64) : Bool :=
  f.evalRow (fun t => obs (seed64 t)) r

def maskWeight (f : ObsAffine) : ℕ :=
  weight fun i : Fin 64 => f.mask.getLsbD i.val

def totalWeight (f : ObsAffine) : ℕ := f.maskWeight + f.c1.toNat + f.chi.toNat

instance : Zero ObsAffine := ⟨⟨0#64, false, false⟩⟩

lemma eval_obsBit (i : Fin 64) (obs : u64 → u64) (r : Fin 64) :
    (obsBit i).eval obs r = (obs (seed64 r)).getLsbD i.val := by
  rw [eval, evalRow, obsBit, gf2Dot_unit]
  simp

lemma eval_xor (a b : ObsAffine) (obs : u64 → u64) (r : Fin 64) :
    (a ^^^ b).eval obs r = (a.eval obs r ^^ b.eval obs r) := by
  rw [eval, eval, eval, evalRow, evalRow, evalRow, xor_mask, xor_c1, xor_chi, gf2Dot_xor]
  exact (by decide : ∀ x y ca cb xa xb h : Bool,
    (((x ^^ y) ^^ (ca ^^ cb)) ^^ ((xa ^^ xb) && h)) =
      (((x ^^ ca) ^^ (xa && h)) ^^ ((y ^^ cb) ^^ (xb && h)))) _ _ _ _ _ _ _

lemma eval_seedBit {obs : u64 → u64} (hobs : Tier1LowBitsProps obs) (k r : Fin 64) :
    (seedBit k).eval obs r = (seed64 r).getLsbD k.val := by
  unfold seedBit eval evalRow
  split_ifs with h4 heq
  · rw [gf2Dot_unit, hobs.low_lt4 _ _ h4]; simp
  · rw [gf2Dot_unit _ ⟨4, by decide⟩, hobs.low_eq4, heq]; simp
  · rw [gf2Dot_zero, seed64_getLsbD_hi r k.val (by omega) k.isLt]; simp

lemma maskWeight_obsBit (i : Fin 64) : (obsBit i).maskWeight ≤ 1 := by
  have hsub : Finset.univ.filter (fun t : Fin 64 =>
      (BitVec.twoPow 64 i.val).getLsbD t.val = true) ⊆ {i} := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      twoPow_getLsbD, decide_eq_true_eq] at ht ⊢
    exact ht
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
    have hxor_true : ∀ x y : Bool, (x ^^ y) = true → x = true ∨ y = true := by decide
    exact hxor_true _ _ ht
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end ObsAffine

structure DecObsProps (obs : u64 → u64) : Prop extends Tier2WitnessProps obs where
  lin_indep : ∀ f : ObsAffine, f.totalWeight ≤ 6 →
    (∀ r : Fin 64, f.eval obs r = false) → f = 0

structure DecInv extends InvCircuit where
  hobs : DecObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

def DecInv.toTier2 (I : DecInv) : Tier2Inv :=
  { I.toInvCircuit with hobs := I.hobs.toTier2WitnessProps, hsize := I.hsize, hle := I.hle }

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

lemma obsVHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := by
  decide +kernel

lemma obsLin_swap (tbl : Vector u64 64) (f : ObsAffine)
    (hrow : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) (d : u64) :
    (gf2InnerProduct f.mask (obsRowCombAux tbl d 64) ^^
      (f.c1 && gf2InnerProduct d (BitVec.allOnes 64)) ^^
      (f.chi && gf2InnerProduct d obsVHi)) = false := by
  suffices h : ∀ k ≤ 64, (gf2InnerProduct f.mask (obsRowCombAux tbl d k) ^^
      (f.c1 && gf2DotAux k d (BitVec.allOnes 64)) ^^
      (f.chi && gf2DotAux k d obsVHi)) = false by
    simpa only [gf2InnerProduct] using h 64 le_rfl
  intro k hk
  induction k with
  | zero => simp only [obsRowCombAux, gf2DotAux, gf2Dot_zero_right, Bool.and_false, Bool.xor_false]
  | succ k ih =>
    have hk' : k < 64 := by omega
    simp only [obsRowCombAux, hk', ↓reduceDIte]
    rw [gf2DotAux, gf2DotAux, BitVec.getLsbD_allOnes,
      decide_eq_true hk', obsVHi_getLsbD ⟨k, hk'⟩, gf2Dot_xor_right, gf2Dot_ite_zero_right]
    have hstep : ∀ A B C D E c1 chi h : Bool,
        (A ^^ (c1 && B) ^^ (chi && C)) = false →
        (E ^^ c1 ^^ (chi && h)) = false →
        ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
      decide
    exact hstep _ _ _ _ _ _ _ _ (ih (by omega)) (hrow ⟨k, hk'⟩)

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

lemma DualCert.lin_indep {tbl rows : Vector u64 64} {u62 u65 : u64}
    (hc : DualCert tbl rows u62 u65) (f : ObsAffine) (hcard : f.totalWeight ≤ 6)
    (h : ∀ r : Fin 64, f.evalRow (fun r => tbl[r]) r = false) : f = 0 := by
  have hkey : ∀ j : Fin 64,
      ((gf2InnerProduct f.mask (obsDualPiv j) ^^ (u62.getLsbD j.val && f.mask.getLsbD 62)) ^^
        (f.c1 && decide (j.val = 63)) ^^ (f.chi && u65.getLsbD j.val)) = false := by
    intro j
    have hs := obsLin_swap tbl f h rows[j]
    rw [hc.rowComb j, hc.dot_allOnes j, hc.dot_vHi j, gf2Dot_xor_right, gf2Dot_ite_zero_right,
      gf2Dot_unit_right f.mask ⟨62, by omega⟩] at hs
    simpa using hs
  have hlow : ∀ t : Fin 64, t.val < 62 →
      f.mask.getLsbD t.val =
        ((u62.getLsbD t.val && f.mask.getLsbD 62) ^^ (f.chi && u65.getLsbD t.val)) := by
    intro t ht
    have hk := hkey t
    simp only [obsDualPiv, ht, ↓reduceIte, gf2Dot_unit_right f.mask t,
      decide_eq_false (by omega : t.val ≠ 63), Bool.and_false, Bool.xor_false] at hk
    simpa [Bool.xor_assoc] using hk
  have hweight : ∀ V : u64,
      7 ≤ weight (fun t : Fin 64 => t.val < 62 && V.getLsbD t.val) →
      (∀ t : Fin 64, t.val < 62 → f.mask.getLsbD t.val = V.getLsbD t.val) → False := by
    intro V hV hm
    have h7 : 7 ≤ f.maskWeight := by
      unfold ObsAffine.maskWeight weight
      refine le_trans hV (Finset.card_le_card fun t ht => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at ht ⊢
      rw [hm t ht.1]
      exact ht.2
    simp only [ObsAffine.totalWeight] at hcard
    omega
  cases h62 : f.mask.getLsbD 62 <;> cases hchi : f.chi
  · have h63 : f.mask.getLsbD 63 = false := by
      have hk := hkey 62
      rw [show obsDualPiv 62 = BitVec.twoPow 64 63 from rfl,
        gf2Dot_unit_right f.mask ⟨63, by decide⟩, h62, hchi,
        (by decide : decide ((62 : Fin 64).val = 63) = false)] at hk
      simpa using hk
    have hc1 : f.c1 = false := by
      have hk := hkey 63
      rw [show obsDualPiv 63 = 0#64 from rfl, gf2Dot_zero_right, h62, hchi,
        (by decide : decide ((63 : Fin 64).val = 63) = true)] at hk
      simpa using hk
    apply ObsAffine.ext
    · change f.mask = 0#64
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_zero]
      by_cases hi62 : i < 62
      · rw [hlow ⟨i, hi⟩ hi62, h62, hchi, Bool.and_false, Bool.false_and, Bool.xor_false]
      · rcases (show i = 62 ∨ i = 63 by omega) with rfl | rfl
        · exact h62
        · exact h63
    · exact hc1
    · exact hchi
  · exact (hweight u65 hc.weight_u65 fun t ht => by
      rw [hlow t ht, h62, hchi, Bool.and_false, Bool.true_and, Bool.false_xor]).elim
  · exact (hweight u62 hc.weight_u62 fun t ht => by
      rw [hlow t ht, h62, hchi, Bool.and_true, Bool.false_and, Bool.xor_false]).elim
  · exact (hweight (u62 ^^^ u65) hc.weight_xor fun t ht => by
      rw [hlow t ht, h62, hchi, BitVec.getLsbD_xor, Bool.and_true, Bool.true_and]).elim

lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) where
  toTier2WitnessProps := decorationSeed_tier2
  lin_indep := fun f hcard h =>
    (checkDualCert_sound (show checkDualCert obsTable dualRows u62Cert u65Cert = true by
      decide +kernel)).lin_indep f hcard (fun r => by
        have heq : (fun t => decorationObs 1 0 (seed64 t)) = (fun t => obsTable[t]) :=
          funext obsTable_eq
        have hr := h r
        dsimp only [ObsAffine.eval] at hr
        rwa [heq] at hr)

lemma ObsAffine.eq_of_eval_eq {obs : u64 → u64} (hobs : DecObsProps obs)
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
  have hmask : f.mask ^^^ g.mask = 0#64 := congrArg ObsAffine.mask h0
  have hc : (f.c1 ^^ g.c1) = false := congrArg ObsAffine.c1 h0
  have hx : (f.chi ^^ g.chi) = false := congrArg ObsAffine.chi h0
  have hxor_cancel : ∀ x y : Bool, (x ^^ y) = false → x = y := by decide
  apply ObsAffine.ext
  · have := congrArg (· ^^^ g.mask) hmask
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
    exact this
  · exact hxor_cancel _ _ hc
  · exact hxor_cancel _ _ hx

lemma ObsAffine.eval_tripleXor_obsBits_ne_highSeedBit {obs : u64 → u64} (hobs : DecObsProps obs)
    {k l i j : Fin 64} (hk : 4 ≤ k.val)
    (h : ∀ w : u64, w.getLsbD k.val =
      ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val))) : False := by
  let f : ObsAffine := obsBit l ^^^ (obsBit i ^^^ obsBit j)
  have hfw : f.maskWeight ≤ 3 := by
    have h1 := maskWeight_xor_le (obsBit l) (obsBit i ^^^ obsBit j)
    have h2 := maskWeight_xor_le (obsBit i) (obsBit j)
    have hl := maskWeight_obsBit l
    have hi := maskWeight_obsBit i
    have hj := maskWeight_obsBit j
    dsimp only [f]
    omega
  have hfeq : f = seedBit k :=
    eq_of_eval_eq hobs (by have := maskWeight_seedBit k; omega) fun r => by
      rw [eval_xor, eval_xor, eval_obsBit, eval_obsBit, eval_obsBit,
        eval_seedBit hobs.toTier1LowBitsProps]
      exact (h (seed64 r)).symm
  rcases (show k.val = 4 ∨ 5 ≤ k.val by omega) with hk4 | hk5
  · have hc := congrArg ObsAffine.c1 hfeq
    simp [f, obsBit, seedBit, xor_c1, hk4] at hc
  · have hχ := congrArg ObsAffine.chi hfeq
    simp [f, obsBit, seedBit, xor_chi, show ¬ k.val < 4 by omega, show k.val ≠ 4 by omega] at hχ

lemma xorXorAny_impossible (I : DecInv) (h : XorXorAny I.toTier2) : False := by
  obtain ⟨k, l, i, j, hk, hval⟩ := h.obs_triple_xor
  exact ObsAffine.eval_tripleXor_obsBits_ne_highSeedBit I.hobs hk hval

public theorem example_1_0 :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) := by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ := circuitDecoder_bitVec_iff.mp hdec
  let I : DecInv := {
    obs := decorationObs 1 0
    rs := rs
    c := c
    guess := fun w => (R.witness w).cast hrs.symm
    eval_eq := fun w => by
      rw [heval]
      have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
      rw [hcast]
      exact R.complete w
    hobs := decorationSeed_empirical_props
    hsize := hsize
    hle := hrs ▸ hNle
  }
  rcases classify_circuit I.toTier2 with h | h | h
  · exact covered_impossible I.toTier2 h
  · exact oneSlack_impossible I.toTier2 h
  · exact xorXorAny_impossible I h
