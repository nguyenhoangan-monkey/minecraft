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

lemma testBit_top_ge {c t d : ℕ} (ht : t ≤ c)
    (h : ∀ i : Fin c, c - t ≤ i.val → d.testBit i.val = true) :
    2 ^ c - 2 ^ (c - t) ≤ d := by
  let q := d / 2 ^ (c - t)
  have hall : BitVec.ofNat t q = BitVec.allOnes t :=
    BitVec.eq_of_getLsbD_eq fun j hj => by
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_allOnes, decide_eq_true hj, Bool.true_and]
      have hdiv : q.testBit j = d.testBit (c - t + j) := by
        show (d / 2 ^ (c - t)).testBit j = d.testBit (c - t + j)
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      rw [hdiv]
      exact h ⟨c - t + j, by omega⟩ (by simp)
  have hnat := congrArg BitVec.toNat hall
  rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes] at hnat
  have hq : 2 ^ t - 1 ≤ q := hnat ▸ Nat.mod_le q (2 ^ t)
  have hmul : (2 ^ t - 1) * 2 ^ (c - t) ≤ q * 2 ^ (c - t) := Nat.mul_le_mul_right _ hq
  have hpow : (2 ^ t - 1) * 2 ^ (c - t) = 2 ^ c - 2 ^ (c - t) := by
    rw [Nat.sub_mul, one_mul, ← pow_add, show t + (c - t) = c by omega]
  rw [hpow] at hmul
  exact hmul.trans (Nat.div_mul_le_self d (2 ^ (c - t)))

lemma card_fin_add_split {a b : ℕ} (J : Finset (Fin (a + b))) :
    J.card = (Finset.univ.filter fun i : Fin a => Fin.castAdd b i ∈ J).card +
      (Finset.univ.filter fun j : Fin b => Fin.natAdd a j ∈ J).card := by
  have hcard_eq : ∀ {n : ℕ} (S : Finset (Fin n)), S.card = ∑ x : Fin n, if x ∈ S then 1 else 0 :=
    fun S => by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [hcard_eq J, hcard_eq, hcard_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Fin.sum_univ_add (a := a) (b := b) (fun x => if x ∈ J then 1 else 0)

lemma digitBits_allTrue_bound (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g : Fin rs.prod) (hg : ∀ j ∈ J, digitBits rs g j = true) :
    2 ^ J.card ≤ rs.prod ∧ (J.card < digitWidth rs → 2 ^ J.card < rs.prod) := by
  induction rs with
  | nil =>
    have h0 : J.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x => x.elim0)
    rw [h0]
    exact ⟨by simp, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | cons r rs ih =>
    have hg_lt : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := by
      rcases Nat.eq_zero_or_pos rs.prod with h | h
      · rw [h] at hg_lt; simp at hg_lt
      · exact h
    have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg_lt
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hd
    let c := Nat.clog 2 r
    let J' : Finset (Fin (c + digitWidth rs)) := J
    let J_head : Finset (Fin c) := Finset.univ.filter fun i => Fin.castAdd (digitWidth rs) i ∈ J'
    let J_tail : Finset (Fin (digitWidth rs)) := Finset.univ.filter fun j => Fin.natAdd c j ∈ J'
    have hJsplit : J.card = J_head.card + J_tail.card := card_fin_add_split J'
    have hh2 : J_head.card < c → 2 ^ J_head.card < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
    have hh1 : 2 ^ J_head.card ≤ r := by
      by_cases hlt : J_head.card < c
      · exact (hh2 hlt).le
      · have hle : J_head.card ≤ c := by simpa [Fintype.card_fin] using Finset.card_le_univ J_head
        have heq : J_head.card = c := by omega
        have huniv : J_head = Finset.univ :=
          Finset.eq_univ_of_card J_head (by rw [Fintype.card_fin]; exact heq)
        have htop := testBit_top_ge (c := c) (t := c) (d := g.val / rs.prod) le_rfl fun i _ => by
          have hi : i ∈ J_head := huniv ▸ Finset.mem_univ i
          have hiJ : Fin.castAdd (digitWidth rs) i ∈ J := (Finset.mem_filter.mp hi).2
          exact (digitBits_cons_castAdd r rs g i).symm.trans (hg _ hiJ)
        simp only [Nat.sub_self, pow_zero] at htop
        rw [heq]; omega
    obtain ⟨ht1, ht2⟩ := ih J_tail (Fin.modNat (m := r) g) fun j hj =>
      (digitBits_cons_natAdd r rs g j).symm.trans (hg _ (Finset.mem_filter.mp hj).2)
    have hW : digitWidth (r :: rs) = c + digitWidth rs := rfl
    have hprod : (r :: rs).prod = r * rs.prod := List.prod_cons
    rw [hJsplit, pow_add]
    refine ⟨(Nat.mul_le_mul hh1 ht1).trans_eq hprod.symm, fun hlt => ?_⟩
    refine lt_of_lt_of_eq ?_ hprod.symm
    rcases Nat.lt_or_ge J_head.card c with h | h
    · exact Nat.mul_lt_mul_of_lt_of_le (hh2 h) ht1 hP
    · exact Nat.mul_lt_mul_of_le_of_lt hh1 (ht2 (by rw [hW] at hlt; omega)) hr

lemma digitBits_extract_radix (rs : List ℕ) (J : Finset (Fin (digitWidth rs)))
    (g : Fin rs.prod) (hg : ∀ j ∈ J, digitBits rs g j = true)
    (e : Fin (digitWidth rs)) (he : e ∉ J) :
    ∃ (r : ℕ) (a₀ : Fin (Nat.clog 2 r)) (J₁ : Finset (Fin (Nat.clog 2 r)))
      (emb : Fin (Nat.clog 2 r) ↪ Fin (digitWidth rs)) (P' M' W' : ℕ),
      a₀ ∉ J₁ ∧
      rs.prod = r * P' ∧
      digitWidth rs = Nat.clog 2 r + W' ∧
      J.card = J₁.card + M' ∧
      (∀ i, emb i ∈ J ↔ i ∈ J₁) ∧
      emb a₀ = e ∧
      (∀ g' : Fin rs.prod, ∃ d < r, ∀ i : Fin (Nat.clog 2 r),
        digitBits rs g' (emb i) = d.testBit i.val) ∧
      2 ^ M' ≤ P' ∧ (M' < W' → 2 ^ M' < P') := by
  induction rs with
  | nil => exact e.elim0
  | cons r rs ih =>
    have hg_lt : g.val < r * rs.prod := by simpa [List.prod_cons] using g.isLt
    have hP : 0 < rs.prod := by
      rcases Nat.eq_zero_or_pos rs.prod with h | h
      · rw [h] at hg_lt; simp at hg_lt
      · exact h
    let c := Nat.clog 2 r
    let J' : Finset (Fin (c + digitWidth rs)) := J
    let J_head : Finset (Fin c) := Finset.univ.filter fun i => Fin.castAdd (digitWidth rs) i ∈ J'
    let J_tail : Finset (Fin (digitWidth rs)) := Finset.univ.filter fun j => Fin.natAdd c j ∈ J'
    have hJsplit : J.card = J_head.card + J_tail.card := card_fin_add_split J'
    have hgtail : ∀ j ∈ J_tail, digitBits rs (Fin.modNat (m := r) g) j = true := fun j hj =>
      (digitBits_cons_natAdd r rs g j).symm.trans (hg _ (Finset.mem_filter.mp hj).2)
    have hhead_bound : 2 ^ J_head.card ≤ r ∧ (J_head.card < c → 2 ^ J_head.card < r) := by
      have hd : g.val / rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr hg_lt
      have hh2 : J_head.card < c → 2 ^ J_head.card < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
      refine ⟨?_, hh2⟩
      by_cases hlt : J_head.card < c
      · exact (hh2 hlt).le
      · have hle : J_head.card ≤ c := by simpa [Fintype.card_fin] using Finset.card_le_univ J_head
        have heq : J_head.card = c := by omega
        have huniv : J_head = Finset.univ :=
          Finset.eq_univ_of_card J_head (by rw [Fintype.card_fin]; exact heq)
        have htop := testBit_top_ge (c := c) (t := c) (d := g.val / rs.prod) le_rfl fun i _ => by
          have hi : i ∈ J_head := huniv ▸ Finset.mem_univ i
          have hiJ : Fin.castAdd (digitWidth rs) i ∈ J := (Finset.mem_filter.mp hi).2
          exact (digitBits_cons_castAdd r rs g i).symm.trans (hg _ hiJ)
        simp only [Nat.sub_self, pow_zero] at htop
        rw [heq]; omega
    revert he
    refine Fin.addCases (fun a₀ ha₀ => ?_) (fun e' he' => ?_) e
    · refine ⟨r, a₀, J_head, ⟨Fin.castAdd (digitWidth rs), Fin.castAdd_injective _ _⟩,
        rs.prod, J_tail.card, digitWidth rs,
        fun h => ha₀ (Finset.mem_filter.mp h).2, List.prod_cons, rfl, hJsplit,
        fun i => by
          simp only [J_head, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Iff.rfl,
        rfl, fun g' => ?_,
        digitBits_allTrue_bound rs J_tail (Fin.modNat (m := r) g) hgtail⟩
      have hg' : g'.val < r * rs.prod := by simpa [List.prod_cons] using g'.isLt
      exact ⟨g'.val / rs.prod, (Nat.div_lt_iff_lt_mul hP).mpr hg', fun i =>
        digitBits_cons_castAdd r rs g' i⟩
    · have he'J : e' ∉ J_tail := fun h => he' (Finset.mem_filter.mp h).2
      obtain ⟨r₁, a₀, J₁, emb', P'', M'', W'', ha₀, hprod', hW', hJ', hembJ, hemba, hdig',
        hP''1, hP''2⟩ := ih J_tail (Fin.modNat (m := r) g) hgtail e' he'J
      have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) ((Nat.div_lt_iff_lt_mul hP).mpr hg_lt)
      have hP''_pos : 0 < P'' := by
        rcases Nat.eq_zero_or_pos P'' with h | h
        · rw [h, mul_zero] at hprod'; omega
        · exact h
      let natEmb : Fin (digitWidth rs) ↪ Fin (digitWidth (r :: rs)) :=
        ⟨Fin.natAdd c, Fin.natAdd_injective _ _⟩
      refine ⟨r₁, a₀, J₁, emb'.trans natEmb, r * P'', J_head.card + M'', c + W'',
        ha₀, by rw [List.prod_cons, hprod']; ring,
        by show c + digitWidth rs = _; rw [hW']; omega,
        by omega, fun i => by
          change Fin.natAdd c (emb' i) ∈ J' ↔ i ∈ J₁
          simpa only [J_tail, Finset.mem_filter, Finset.mem_univ, true_and] using hembJ i,
        by change Fin.natAdd c (emb' a₀) = _; rw [hemba],
        fun g' => ?_, ?_, ?_⟩
      · obtain ⟨d, hd, hdig⟩ := hdig' (Fin.modNat (m := r) g')
        exact ⟨d, hd, fun i => (digitBits_cons_natAdd r rs g' (emb' i)).trans (hdig i)⟩
      · rw [pow_add]
        exact Nat.mul_le_mul hhead_bound.1 hP''1
      · intro hlt
        rw [pow_add]
        rcases Nat.lt_or_ge J_head.card c with h | h
        · exact Nat.mul_lt_mul_of_lt_of_le (hhead_bound.2 h) hP''1 hP''_pos
        · exact Nat.mul_lt_mul_of_le_of_lt hhead_bound.1 (hP''2 (by omega)) hr_pos

lemma digitBits_local_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M)
    (hAll : ∃ g : Fin rs.prod, ∀ j ∈ J, digitBits rs g j = true)
    (e : Fin (digitWidth rs)) (he : e ∉ J) :
    digitWidth rs ≤ M + 1 ∨
      ∃ K : Finset (Fin (digitWidth rs)), K ⊆ J ∧ K.card ≤ M / 2 ∧
        ∀ g : Fin rs.prod, (∀ j ∈ K, digitBits rs g j = true) → digitBits rs g e = false := by
  by_cases hW : digitWidth rs ≤ M + 1
  · exact Or.inl hW
  right
  obtain ⟨g_all, hg_all⟩ := hAll
  obtain ⟨r, a₀, J₁, emb, P', M', W', ha₀, hprod, hWsplit, hJcard, hembJ, hemba, hdig,
    hP'1, hP'2⟩ := digitBits_extract_radix rs J g_all hg_all e he
  let c := Nat.clog 2 r
  have hJ₁_le : J₁.card ≤ c - 1 := by
    have hsub : J₁ ⊆ Finset.univ.erase a₀ := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hi), Finset.mem_univ i⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin] at this
  have hJ₁_eq : J₁.card = c - 1 := by
    by_contra hne
    have hlt : J₁.card + 1 < c := by omega
    have hr_gt : 2 ^ (J₁.card + 1) < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp hlt
    have hP'_pos : 0 < P' := lt_of_lt_of_le (Nat.two_pow_pos M') hP'1
    have hmul : 2 ^ (J₁.card + 1) * 2 ^ M' < r * P' :=
      Nat.mul_lt_mul_of_lt_of_le hr_gt hP'1 hP'_pos
    rw [← pow_add, ← hprod] at hmul
    have hexp : J₁.card + 1 + M' = M + 1 := by omega
    rw [hexp] at hmul
    omega
  have hJ₁_eq_erase : J₁ = Finset.univ.erase a₀ := by
    refine Finset.eq_of_subset_of_card_le
      (fun i hi => Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hi), Finset.mem_univ i⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
    omega
  have hc_pos : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) a₀.isLt
  have hM'_lt : M' < W' := by omega
  have hP'_gt : 2 ^ M' < P' := hP'2 hM'_lt
  have hr_le : r ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two r
  have hr_lt : r < 2 ^ c := by
    rcases lt_or_eq_of_le hr_le with h | heq
    · exact h
    · exfalso
      have hr_pos : 0 < r := by rw [heq]; exact Nat.two_pow_pos c
      have hmul : r * 2 ^ M' < r * P' := Nat.mul_lt_mul_of_pos_left hP'_gt hr_pos
      rw [← hprod] at hmul
      rw [heq, ← pow_add] at hmul
      have hexp : c + M' = M + 1 := by omega
      rw [hexp] at hmul
      omega
  by_cases hc_small : c ≤ M / 2 + 1
  · refine ⟨J₁.map emb, fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (hembJ i).mpr hi,
      by rw [Finset.card_map]; omega, fun g hg => ?_⟩
    cases hbit : digitBits rs g e
    · rfl
    · exfalso
      obtain ⟨d, hd, hdg⟩ := hdig g
      have hall : ∀ i : Fin c, c - c ≤ i.val → d.testBit i.val = true := fun i _ => by
        rw [← hdg i]
        by_cases hi : i = a₀
        · subst hi; rw [hemba, hbit]
        · exact hg (emb i) (Finset.mem_map.mpr ⟨i, hJ₁_eq_erase ▸
            Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
      have hge := testBit_top_ge (c := c) (t := c) (d := d) le_rfl hall
      simp only [Nat.sub_self, pow_zero] at hge
      omega
  · let t := M' + 1
    have ht_le : t ≤ c := by omega
    have hr_gap : r ≤ 2 ^ c - 2 ^ (c - t) := by
      have h1 : r * (2 ^ M' + 1) ≤ 2 ^ (M + 1) :=
        (Nat.mul_le_mul_left r hP'_gt).trans (hprod ▸ hle)
      have h2 : 2 ^ (M + 1) = 2 ^ c * 2 ^ M' := by
        rw [← pow_add]; congr 1; omega
      rw [h2] at h1
      set Δ := 2 ^ c - r
      have hΔ : r + Δ = 2 ^ c := Nat.add_sub_of_le hr_le
      have hstep : 2 ^ c ≤ Δ * (2 ^ M' + 1) := by
        have : (r + Δ) * (2 ^ M' + 1) = 2 ^ c * 2 ^ M' + 2 ^ c := by rw [hΔ, mul_add, mul_one]
        rw [add_mul] at this
        omega
      have hpow_le : 2 ^ M' + 1 ≤ 2 ^ t := by
        show 2 ^ M' + 1 ≤ 2 ^ (M' + 1)
        rw [pow_succ]; have := Nat.two_pow_pos M'; omega
      have hstep2 : 2 ^ c ≤ Δ * 2 ^ t := hstep.trans (Nat.mul_le_mul_left Δ hpow_le)
      have hsplit : 2 ^ c = 2 ^ (c - t) * 2 ^ t := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hstep2
      have hΔge : 2 ^ (c - t) ≤ Δ := Nat.le_of_mul_le_mul_right hstep2 (Nat.two_pow_pos t)
      omega
    have ha₀_top : c - t ≤ a₀.val := by
      by_contra hlt
      obtain ⟨d, hd, hdg⟩ := hdig g_all
      have htop : ∀ i : Fin c, c - t ≤ i.val → d.testBit i.val = true := fun i hi => by
        rw [← hdg i]
        have hne : i ≠ a₀ := fun h => hlt (h ▸ hi)
        exact hg_all (emb i) ((hembJ i).mpr (hJ₁_eq_erase ▸
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩))
      have hge := testBit_top_ge ht_le htop
      omega
    let Top : Finset (Fin c) := (Finset.univ.filter (fun i : Fin c => c - t ≤ i.val)).erase a₀
    have hTop_card : Top.card = M' := by
      have hmem : a₀ ∈ Finset.univ.filter (fun i : Fin c => c - t ≤ i.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_top⟩
      rw [Finset.card_erase_of_mem hmem]
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
        (fun i : Fin c => i.val < c - t)
      have hlt_card : (Finset.univ.filter (fun i : Fin c => i.val < c - t)).card = c - t :=
        Fin.card_filter_val_lt.trans (min_eq_right (Nat.sub_le c t))
      have hge_eq : Finset.univ.filter (fun i : Fin c => c - t ≤ i.val) =
          Finset.univ.filter (fun i : Fin c => ¬ i.val < c - t) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [← hge_eq, Finset.card_univ, Fintype.card_fin] at hcomp
      omega
    refine ⟨Top.map emb, fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (hembJ i).mpr (hJ₁_eq_erase ▸ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩),
      by rw [Finset.card_map, hTop_card]; omega, fun g hg => ?_⟩
    cases hbit : digitBits rs g e
    · rfl
    · exfalso
      obtain ⟨d, hd, hdg⟩ := hdig g
      have htop : ∀ i : Fin c, c - t ≤ i.val → d.testBit i.val = true := fun i hi => by
        rw [← hdg i]
        by_cases hia : i = a₀
        · subst hia; rw [hemba, hbit]
        · exact hg (emb i) (Finset.mem_map.mpr ⟨i, Finset.mem_erase.mpr
            ⟨hia, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, rfl⟩)
      have hge := testBit_top_ge ht_le htop
      omega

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

lemma trace_guess_eq_false_of_support_zero {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hconst : gatesOf c .const = ∅) (x : Fin (64 + D) → Bool)
    (v : Wire (64 + D) c.size) (hv : wireClass c v = .guess)
    (hx : ∀ ι ∈ c.program.wireSupport v, x ι = false) :
    c.program.trace gf2Interp x v = false := by
  have hgate : ∀ r : Fin c.size, wireClass c (.gate r) = .guess →
      (∀ ι ∈ c.program.wireSupport (.gate r), x ι = false) →
      c.program.trace gf2Interp x (.gate r) = false := by
    intro r
    induction r using WellFoundedLT.induction with
    | _ r ih =>
      intro hr hxr
      obtain ⟨G⟩ := binGate_of_nonconst c r (by simp [hr])
      have hjoin := Bool.or_eq_false_iff.mp
        ((congrArg WireClass.hasObs G.wireClass_eq.symm).trans (by rw [hr]))
      have hchild : ∀ w : Wire (64 + D) c.size,
          (∀ k : Fin c.size, w = .gate k → k < r) →
          (wireClass c w).hasObs = false →
          (∀ ι ∈ c.program.wireSupport w, x ι = false) →
          c.program.trace gf2Interp x w = false := by
        intro w hwlt hwO hxw
        rcases wire_cases w with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
        · rw [wireClass_castAdd] at hwO; cases hwO
        · rw [Program.trace_input]
          exact hxw _ (by simp [Program.wireSupport])
        · cases hk : (wireClass c (.gate k)).hasGuess
          · exact absurd (hconst ▸ mem_gatesOf.mpr (WireClass.ext hwO hk)) (Finset.notMem_empty k)
          · exact ih k (hwlt k rfl) (WireClass.ext hwO hk) hxw
      rw [G.trace_eq,
        hchild _ G.lhs_lt hjoin.1 (fun ι hι => hxr ι (G.supp_eq ▸ Finset.mem_union_left _ hι)),
        hchild _ G.rhs_lt hjoin.2 (fun ι hι => hxr ι (G.supp_eq ▸ Finset.mem_union_right _ hι))]
      cases G.isXor <;> rfl
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · rw [wireClass_castAdd] at hv; simp at hv
  · rw [Program.trace_input]
    exact hx _ (by simp [Program.wireSupport])
  · exact hgate r hv hx

lemma S_guess_local_clear_forces_guess_zero (I : InvCircuit)
    (hprod : I.rs.prod = 2 ^ (outputsOf I.c .guess).card)
    (hconst : gatesOf I.c .const = ∅)
    (hGg : (gatesOf I.c .guess).card ≤ 1)
    (v : Wire (64 + digitWidth I.rs) I.c.size) (hv : wireClass I.c v = .guess) :
    ∃ S : Finset (Fin 64), S ⊆ outputsOf I.c .guess ∧ S.card ≤ 2 ∧
      ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w v = false := by
  classical
  set D := digitWidth I.rs
  have hD : D = (outputsOf I.c .guess).card :=
    digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card hprod
  let Φ : (Fin D → Bool) → (outputsOf I.c .guess → Bool) := fun x k =>
    I.c.program.trace gf2Interp (Fin.addCases (fun _ => false) x) (I.c.outputs k.val)
  have hΦ_eq : ∀ (o : u64) (g : Fin I.rs.prod) (k : outputsOf I.c .guess),
      I.c.program.trace gf2Interp (inputWires I.rs o g) (I.c.outputs k.val) =
        Φ (digitBits I.rs g) k := fun o g k => by
    apply Program.trace_congr
    intro ι hι
    have hnobs : (wireClass I.c (I.c.outputs k.val)).hasObs = false := by
      rw [mem_outputsOf.mp k.property]
    have hge : 64 ≤ ι.val := by
      by_contra hlt
      have hobs : (wireClass I.c (I.c.outputs k.val)).hasObs = true := by
        rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
      rw [hnobs] at hobs; cases hobs
    have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    rw [hι', inputWires_natAdd, Fin.addCases_right]
  have hsurjΦ : Function.Surjective Φ := fun f => by
    obtain ⟨g, hg⟩ := I.guess_eval_surjective f
    refine ⟨digitBits I.rs g, funext fun k => ?_⟩
    rw [← hΦ_eq 0#64 g k]
    exact congrFun hg k
  have hinjΦ : Function.Injective Φ :=
    ((Fintype.bijective_iff_surjective_and_card Φ).mpr
      ⟨hsurjΦ, by rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_coe, hD]⟩).1
  let T : Finset (Fin D) := Finset.univ.filter fun j =>
    ∃ r ∈ gatesOf I.c .guess, Fin.natAdd 64 j ∈ I.c.program.wireSupport (.gate r)
  have hTcard : T.card ≤ 2 := by
    let wireToGuess : Wire (64 + D) I.c.size → Finset (Fin D)
      | .input ι => Fin.addCases (fun _ => ∅) (fun j => {j}) ι
      | .gate _ => ∅
    have hwCard : ∀ u : Wire (64 + D) I.c.size, (wireToGuess u).card ≤ 1 := fun u => by
      rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
      · simp [wireToGuess]
      · simp [wireToGuess]
      · simp [wireToGuess]
    let dir : Fin I.c.size → Finset (Fin D) := fun r =>
      if hr : wireClass I.c (.gate r) ≠ .const then
        let G := Classical.choice (binGate_of_nonconst I.c r hr)
        wireToGuess G.lhs ∪ wireToGuess G.rhs
      else ∅
    have hdirCard : ∀ r, (dir r).card ≤ 2 := fun r => by
      dsimp only [dir]
      split_ifs with hr
      · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hwCard _) (hwCard _))
      · simp
    have hreach : ∀ r : Fin I.c.size, r ∈ gatesOf I.c .guess →
        ∀ j : Fin D, Fin.natAdd 64 j ∈ I.c.program.wireSupport (.gate r) →
          j ∈ (gatesOf I.c .guess).biUnion dir := by
      intro r
      induction r using WellFoundedLT.induction with
      | _ r ih =>
        intro hr j hj
        have hrne : wireClass I.c (.gate r) ≠ .const := by simp [mem_gatesOf.mp hr]
        let G := Classical.choice (binGate_of_nonconst I.c r hrne)
        have hjoin := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasObs G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr]))
        have hstep : ∀ u : Wire (64 + D) I.c.size,
            (∀ k, u = .gate k → k < r) → (wireClass I.c u).hasObs = false →
            Fin.natAdd 64 j ∈ I.c.program.wireSupport u →
            (u = G.lhs ∨ u = G.rhs) → j ∈ (gatesOf I.c .guess).biUnion dir := by
          intro u hult huO hju huLR
          rcases wire_cases u with ⟨i, rfl⟩ | ⟨j', rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huO; cases huO
          · simp only [Program.wireSupport, Program.trace_input, Finset.mem_singleton] at hju
            have hjj' : j = j' := Fin.ext (Nat.add_left_cancel (congrArg Fin.val hju))
            subst hjj'
            refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
            dsimp only [dir]; rw [dite_eq_left hrne]
            rcases huLR with hL | hR
            · exact Finset.mem_union_left _ (by rw [← hL]; simp [wireToGuess])
            · exact Finset.mem_union_right _ (by rw [← hR]; simp [wireToGuess])
          · cases hk : (wireClass I.c (.gate k)).hasGuess
            · exact absurd (hconst ▸ mem_gatesOf.mpr (WireClass.ext huO hk)) (Finset.notMem_empty k)
            · exact ih k (hult k rfl) (mem_gatesOf.mpr (WireClass.ext huO hk)) j hju
        rw [G.supp_eq, Finset.mem_union] at hj
        rcases hj with hL | hR
        · exact hstep G.lhs G.lhs_lt hjoin.1 hL (Or.inl rfl)
        · exact hstep G.rhs G.rhs_lt hjoin.2 hR (Or.inr rfl)
    have hsub : T ⊆ (gatesOf I.c .guess).biUnion dir := fun j hj => by
      obtain ⟨r, hr, hjr⟩ := (Finset.mem_filter.mp hj).2
      exact hreach r hr j hjr
    calc T.card ≤ ((gatesOf I.c .guess).biUnion dir).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ gatesOf I.c .guess, (dir r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ gatesOf I.c .guess, 2 := Finset.sum_le_sum fun r _ => hdirCard r
      _ = (gatesOf I.c .guess).card * 2 := by simp
      _ ≤ 2 := by omega
  let J := guessInIndices I.c
  have hJc_sub_T : Jᶜ ⊆ T := by
    intro j hj
    by_contra hjT
    have hjJ : j ∉ J := Finset.mem_compl.mp hj
    let x0 : Fin D → Bool := fun _ => false
    let x1 : Fin D → Bool := fun j' => decide (j' = j)
    have hΦeq : Φ x0 = Φ x1 := funext fun ⟨k, hk⟩ => by
      apply Program.trace_congr
      intro ι hι
      have hne : ι ≠ Fin.natAdd 64 j := by
        intro hEq
        subst hEq
        rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j', hj'⟩ | ⟨r, hr⟩
        · have := mem_outputsOf.mp hk; rw [hi, wireClass_castAdd] at this; simp at this
        · rw [hj'] at hι
          simp only [Program.wireSupport, Program.trace_input, Finset.mem_singleton] at hι
          have hjj' : j = j' := Fin.ext (Nat.add_left_cancel (congrArg Fin.val hι))
          exact hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hjj' ▸ hj'⟩)
        · rw [hr] at hι
          have hrG : r ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
          exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrG, hι⟩)
      revert hne
      refine Fin.addCases (fun _ _ => by simp) (fun j' hne => ?_) ι
      simp only [Fin.addCases_right, x0, x1]
      have hne' : j' ≠ j := fun h => hne (by subst h; rfl)
      simp [hne']
    have h01 := congrFun (hinjΦ hΦeq) j
    simp [x0, x1] at h01
  let E := (outputsOf I.c .guess).filter (fun k => ∃ r, I.c.outputs k = .gate r)
  let S_TJ := (outputsOf I.c .guess).filter (fun k => ∃ j ∈ T, I.c.outputs k = .input (Fin.natAdd 64 j))
  let S_E := E ∪ S_TJ
  have hS_E_sub : S_E ⊆ outputsOf I.c .guess :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hS_E_card : S_E.card ≤ 2 := by
    let φ : Fin D → Wire (64 + D) I.c.size := fun j => .input (Fin.natAdd 64 j)
    have hφ : Function.Injective φ := fun _ _ h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
    have hJimg : J.image φ = (outputsOf I.c .guess \ E).image I.c.outputs := by
      ext u
      simp only [J, guessInIndices, E, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, ⟨k, hk, hkj⟩, rfl⟩
        exact ⟨k, ⟨hk, fun ⟨_, r, hr⟩ => by rw [hkj] at hr; cases hr⟩, hkj⟩
      · rintro ⟨k, ⟨hk, hnotG⟩, rfl⟩
        rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
        · have := mem_outputsOf.mp hk; rw [hi, wireClass_castAdd] at this; simp at this
        · exact ⟨j, ⟨k, hk, hj⟩, hj.symm⟩
        · exact absurd ⟨hk, r, hr⟩ hnotG
    have hJcard : J.card = (outputsOf I.c .guess \ E).card := by
      calc J.card = (J.image φ).card := (Finset.card_image_of_injective _ hφ).symm
        _ = ((outputsOf I.c .guess \ E).image I.c.outputs).card := congrArg Finset.card hJimg
        _ = (outputsOf I.c .guess \ E).card := Finset.card_image_of_injective _ I.outputs_injective
    have hTJimg : (T ∩ J).image φ = S_TJ.image I.c.outputs := by
      ext u
      simp only [S_TJ, J, guessInIndices, Finset.mem_image, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, ⟨hjT, k, hk, hkj⟩, rfl⟩
        exact ⟨k, ⟨hk, j, hjT, hkj⟩, hkj⟩
      · rintro ⟨k, ⟨hk, j, hjT, hkj⟩, rfl⟩
        exact ⟨j, ⟨hjT, k, hk, hkj⟩, hkj.symm⟩
    have hTJcard : S_TJ.card = (T ∩ J).card := by
      calc S_TJ.card = (S_TJ.image I.c.outputs).card :=
            (Finset.card_image_of_injective _ I.outputs_injective).symm
        _ = ((T ∩ J).image φ).card := congrArg Finset.card hTJimg.symm
        _ = (T ∩ J).card := Finset.card_image_of_injective _ hφ
    have hdisj : Disjoint E S_TJ := Finset.disjoint_left.mpr fun k hkE hkTJ => by
      obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hkE
      obtain ⟨_, j, _, hj⟩ := Finset.mem_filter.mp hkTJ
      rw [hr] at hj; cases hj
    have hEcard : E.card = Jᶜ.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hJcard
      change J.card = (outputsOf I.c .guess).card - E.card at hJcard
      have hEle : E.card ≤ (outputsOf I.c .guess).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_compl, Fintype.card_fin]
      change E.card = D - J.card
      omega
    have hTsplit : (T ∩ J).card + Jᶜ.card = T.card := by
      have hunion : (T ∩ J) ∪ Jᶜ = T := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        exact ⟨fun h => h.elim (·.1) (fun hj => hJc_sub_T (Finset.mem_compl.mpr hj)),
          fun hjT => by by_cases hj : j ∈ J <;> [exact Or.inl ⟨hjT, hj⟩; exact Or.inr hj]⟩
      have hd : Disjoint (T ∩ J) Jᶜ := Finset.disjoint_left.mpr fun j hj1 hj2 =>
        Finset.mem_compl.mp hj2 (Finset.mem_inter.mp hj1).2
      rw [← Finset.card_union_of_disjoint hd, hunion]
    rw [Finset.card_union_of_disjoint hdisj, hEcard, hTJcard]
    omega
  have hS_E_zero : ∀ w : u64, (∀ k ∈ S_E, w.getLsbD k.val = false) →
      ∀ j ∈ T, I.digit w j = false := by
    intro w hw
    let x' : Fin D → Bool := fun j => if j ∈ T then false else I.digit w j
    have hΦeq : Φ (I.digit w) = Φ x' := funext fun ⟨k, hk⟩ => by
      rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
      · have := mem_outputsOf.mp hk; rw [hi, wireClass_castAdd] at this; simp at this
      · simp only [Φ, hj, Program.trace_input, Fin.addCases_right, x']
        split_ifs with hjT
        · have hkS : k ∈ S_E := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, j, hjT, hj⟩)
          exact (I.digit_of_output hj w).trans (hw k hkS)
        · rfl
      · have hkE : k ∈ S_E := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, r, hr⟩)
        have hLHS : Φ (I.digit w) ⟨k, hk⟩ = false := by
          rw [← hΦ_eq (I.obs w) (I.guess w) ⟨k, hk⟩]
          exact (I.tr_output w k).trans (hw k hkE)
        have hRHS : Φ x' ⟨k, hk⟩ = false := by
          refine trace_guess_eq_false_of_support_zero I.c hconst _ _ (mem_outputsOf.mp hk) fun ι hι => ?_
          have hrG : r ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr ▸ mem_outputsOf.mp hk)
          have hge : 64 ≤ ι.val := by
            by_contra hlt
            have hobs : (wireClass I.c (I.c.outputs k)).hasObs = true := by
              rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
            rw [mem_outputsOf.mp hk] at hobs; cases hobs
          have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
            Fin.ext (by simp [Fin.natAdd]; omega)
          rw [hι', Fin.addCases_right]
          have hjT : (⟨ι.val - 64, by omega⟩ : Fin D) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hrG, hr ▸ hι' ▸ hι⟩
          simp [x', hjT]
        rw [hLHS, hRHS]
    intro j hjT
    have hEq := congrFun (hinjΦ hΦeq) j
    simpa [x', hjT] using hEq
  rcases wire_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r, rfl⟩
  · rw [wireClass_castAdd] at hv; simp at hv
  · by_cases hjJ : j ∈ J
    · obtain ⟨k, hk, hkj⟩ := (Finset.mem_filter.mp hjJ).2
      refine ⟨{k}, Finset.singleton_subset_iff.mpr hk, by simp, fun w hw => ?_⟩
      rw [I.tr_guess, I.digit_of_output hkj w]
      exact hw k (Finset.mem_singleton_self k)
    · refine ⟨S_E, hS_E_sub, hS_E_card, fun w hw => ?_⟩
      rw [I.tr_guess]
      exact hS_E_zero w hw j (hJc_sub_T (Finset.mem_compl.mpr hjJ))
  · refine ⟨S_E, hS_E_sub, hS_E_card, fun w hw => ?_⟩
    refine trace_guess_eq_false_of_support_zero I.c hconst _ _ hv fun ι hι => ?_
    have hge : 64 ≤ ι.val := by
      by_contra hlt
      have hobs : (wireClass I.c (.gate r)).hasObs = true := by
        rw [wireClass, WireClass.hasObs_ofSupport]; exact ⟨ι, hι, by omega⟩
      rw [hv] at hobs; cases hobs
    have hι' : ι = Fin.natAdd 64 (⟨ι.val - 64, by omega⟩ : Fin D) :=
      Fin.ext (by simp [Fin.natAdd]; omega)
    rw [hι', InvCircuit.env, inputWires_natAdd]
    exact hS_E_zero w hw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, mem_gatesOf.mpr hv, hι' ▸ hι⟩)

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
  highBits_zero_obs_true : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 3 →
    (∀ p ∈ S, 4 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val = true
  highBits_one_obs_false : ∀ (S : Finset (Fin 64)) (i : Fin 64), S.card ≤ 29 →
    (∀ p ∈ S, 4 ≤ p.val) → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = true) ∧ (obs w).getLsbD i.val = false
  hiBit_zero_obs_false : ∀ (k i : Fin 64), 5 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val = false ∧ (obs w).getLsbD i.val = false
  bit4_one_hiBit_zero_obs_false : ∀ (h i : Fin 64), 5 ≤ h.val → ∃ w : u64,
    w.getLsbD 4 = true ∧ w.getLsbD h.val = false ∧ (obs w).getLsbD i.val = false
  hiBits_zero_obs_and : ∀ (a m i j : Fin 64), 5 ≤ a.val → 5 ≤ m.val → ∃ w : u64,
    w.getLsbD a.val = false ∧ w.getLsbD m.val = false ∧
      (obs w).getLsbD i.val = true ∧ (obs w).getLsbD j.val = true
  highBits_zero_obs_xor : ∀ (S : Finset (Fin 64)) (i j : Fin 64), S.card ≤ 2 →
    (∀ p ∈ S, 4 ≤ p.val) → i ≠ j → ∃ w : u64,
      (∀ p ∈ S, w.getLsbD p.val = false) ∧ (obs w).getLsbD i.val ≠ (obs w).getLsbD j.val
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
  have hConstFlip : ∀ (b : Bool) (i : Fin 64), ∃ w : u64,
      (∀ p : Fin 64, 4 ≤ p.val → w.getLsbD p.val = b) ∧ (obs w).getLsbD i.val = !b := by
    intro b i
    cases b
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0 i
      have hr : r.val < 16 := of_decide_eq_true hp
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_false (by omega)) (decide_eq_false (by omega))
    · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB1 i
      have hr : 32 ≤ r.val ∧ r.val < 48 := of_decide_eq_true hp
      refine ⟨seed64 r, fun p hp4 => ?_, by rw [heq r]; exact hnot hb⟩
      exact seed64_getLsbD_highConst hp4 (decide_eq_true (by omega)) (decide_eq_true (by omega))
  refine ⟨h1,
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip false i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun S i _ hS => let ⟨w, hw, hi⟩ := hConstFlip true i; ⟨w, fun p hp => hw p (hS p hp), hi⟩,
    fun k i hk => ?_, fun h i hh => ?_, fun a m i j ha hm => ?_,
    fun S i j _ hS hij => ?_, fun l i x hx => ?_⟩
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0hi i
    have hr : 16 ≤ r.val ∧ r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, ?_, by rw [heq r]; exact hnot hb⟩
    rw [seed64_getLsbD_hi r k.val hk k.isLt, decide_eq_false (by omega)]
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ hB0hi i
    have hr : 16 ≤ r.val ∧ r.val < 32 := of_decide_eq_true hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hnot hb⟩
    · rw [seed64_getLsbD_four, decide_eq_true (by omega)]
    · rw [seed64_getLsbD_hi r h.val hh h.isLt, decide_eq_false (by omega)]
  · obtain ⟨r, hp, hb⟩ := exists_of_orMask_eq_allOnes tbl _ _ (hpair i).1.2 j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨seed64 r, ?_, ?_, by rw [heq r]; exact hp.2, by rw [heq r]; exact hb⟩
    · rw [seed64_getLsbD_hi r a.val ha a.isLt, decide_eq_false (by omega)]
    · rw [seed64_getLsbD_hi r m.val hm m.isLt, decide_eq_false (by omega)]
  · have hbit := congrArg (fun v : u64 => v.getLsbD j.val) (hpair i).2
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, j.isLt, decide_true,
      twoPow_getLsbD, decide_eq_false hij.symm, Bool.or_false] at hbit
    obtain ⟨r, hp, hb⟩ := exists_of_orMask_getLsbD tbl _ _ j hbit
    have hr : r.val < 16 := of_decide_eq_true hp
    refine ⟨seed64 r, fun p hp => ?_, ?_⟩
    · exact seed64_getLsbD_highConst (hS p hp)
        (decide_eq_false (by omega)) (decide_eq_false (by omega))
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
  obtain ⟨w, hhigh, hi⟩ := hobs.highBits_one_obs_false {x} i (by simp) (by simpa using hx)
  have hspec := h w
  rw [hi, hhigh x (Finset.mem_singleton_self x), Bool.false_and] at hspec
  exact Bool.false_ne_true hspec

lemma obs_not_ne_hiBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i k : Fin 64) (hk5 : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(obs w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  obtain ⟨w, hk, hi⟩ := hobs.hiBit_zero_obs_false k i hk5
  have hw := h w
  rw [hi, Bool.not_false, hk] at hw
  exact Bool.noConfusion hw

lemma obs_and_ne_xor_highBits {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (i j a m : Fin 64) (ham : a ≠ m) (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) :
    ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
      (w.getLsbD a.val ^^ w.getLsbD m.val) := by
  have h4hi : ∀ (h : Fin 64), 5 ≤ h.val →
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
        (w.getLsbD 4 ^^ w.getLsbD h.val) := by
    intro h hh H
    obtain ⟨w, hw4, hwh, hb⟩ := hobs.bit4_one_hiBit_zero_obs_false h i hh
    have hbit := H w
    rw [hb, hw4, hwh] at hbit
    exact Bool.noConfusion hbit
  intro H
  by_cases ha5 : 5 ≤ a.val
  · by_cases hm5 : 5 ≤ m.val
    · obtain ⟨w, hwa, hwm, hw1, hw2⟩ := hobs.hiBits_zero_obs_and a m i j ha5 hm5
      have hbit := H w
      rw [hw1, hw2, hwa, hwm] at hbit
      exact Bool.noConfusion hbit
    · exact h4hi a ha5 (fun w => by rw [H w, Bool.xor_comm, show m.val = 4 by omega])
  · have hm5 : 5 ≤ m.val := by
      have : a.val ≠ m.val := fun h => ham (Fin.ext h)
      omega
    exact h4hi m hm5 (fun w => by rw [H w, show a.val = 4 by omega])

lemma obs_bin_zeroOnLow_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    {a i : Fin 64} (ha : 4 ≤ a.val) (isXor : Bool) (Y : u64 → Bool)
    (S : Finset (Fin 64)) (hScard : S.card ≤ 2) (hShigh : ∀ p ∈ S, 4 ≤ p.val)
    (hY : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = false) → Y w = false)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (Y w)) :
    False := by
  cases isXor
  · exact obs_and_ne_highBit hobs i a ha Y fun w => by rw [hval w, boolBin_false]
  · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true (insert a S) i
      ((Finset.card_insert_le a S).trans (by omega))
      (fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ha
        · exact hShigh p hp)
    have h := hval w
    rw [hY w (fun p hp => hlow p (Finset.mem_insert_of_mem hp)),
      hlow a (Finset.mem_insert_self a S), hi, boolBin_true] at h
    exact Bool.noConfusion h

lemma obs_bin_seedBit_impossible {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    {a m i : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (isXor : Bool)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((obs w).getLsbD i.val) (w.getLsbD m.val)) :
    False := by
  cases isXor
  · exact obs_and_ne_highBit hobs i a ha (fun w => w.getLsbD m.val) fun w => by
      rw [hval w, boolBin_false]
  · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true {a, m} i
      ((Finset.card_le_two).trans (by decide))
      (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                      · exact ha
                      · rw [Finset.mem_singleton.mp hp]; exact hm)
    have h := hval w
    rw [hlow a (Finset.mem_insert_self a {m}),
      hlow m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), hi, boolBin_true] at h
    exact Bool.noConfusion h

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
    · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {hi} i lo (by simp)
        (by simpa using hhi) hio
      have hw := h' w
      rw [hhigh hi (Finset.mem_singleton_self hi), Bool.xor_false, ← hobs.low_lt4 _ _ hlo] at hw
      exact hne hw
  by_cases ha4 : 4 ≤ a.val
  · by_cases hm4 : 4 ≤ m.val
    · obtain ⟨w, hlow, hi⟩ := hobs.highBits_zero_obs_true {a, m} i
        ((Finset.card_le_two).trans (by decide))
        (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                        · exact ha4
                        · rw [Finset.mem_singleton.mp hp]; exact hm4)
      have hw := h w
      rw [hi, hlow a (Finset.mem_insert_self a {m}),
        hlow m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at hw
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
  · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {k} i j (by simp)
      (by simpa using hk) hij
    have hw := h w
    rw [hhigh k (Finset.mem_singleton_self k)] at hw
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
  · obtain ⟨w, hhigh, hne⟩ := hobs.highBits_zero_obs_xor {a, b} i₀ i₁ Finset.card_le_two
      (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hp
                      · exact ha
                      · rw [Finset.mem_singleton.mp hp]; exact hb) hi
    have hw := h w
    rw [hhigh a (Finset.mem_insert_self a {b}),
      hhigh b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Bool.xor_false] at hw
    exact hne ((by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ hw)

lemma obs_xor_and_ne_highBit {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (l i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hi⟩ := hobs.highBit_ne_and_zero l i x hx
  have hw := h w
  rw [hi, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

lemma Tier2WitnessProps.highBit_zero_obs_true {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    {x : Fin 64} (hx : 4 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD x.val = false ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {x} i (by simp) (by simpa using hx)
  exact ⟨w, hw x (Finset.mem_singleton_self x), hi⟩

lemma Tier2WitnessProps.highPair_flip {obs : u64 → u64} (hobs : Tier2WitnessProps obs)
    (b : Bool) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val) (i : Fin 64) :
    ∃ w : u64, w.getLsbD a.val = b ∧ w.getLsbD m.val = b ∧ (obs w).getLsbD i.val = !b := by
  have hmem : ∀ p ∈ ({a, m} : Finset (Fin 64)), 4 ≤ p.val := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ha
    · rw [Finset.mem_singleton.mp hp]; exact hm
  cases b
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_zero_obs_true {a, m} i
      (Finset.card_le_two.trans (by decide)) hmem
    exact ⟨w, hw a (Finset.mem_insert_self a {m}),
      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), hi⟩
  · obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false {a, m} i
      (Finset.card_le_two.trans (by decide)) hmem
    exact ⟨w, hw a (Finset.mem_insert_self a {m}),
      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)), hi⟩

lemma high_obs_output_is_gate (I : Tier2Inv) :
    ∀ k ∈ (outputsOf I.c .obs).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ gatesOf I.c .obs, I.c.outputs k = Wire.gate r := by
  intro k hk
  obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
  have hmem := mem_outputsOf.mp hkS
  rcases wire_cases (I.c.outputs k) with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨r, hr⟩
  · obtain ⟨w, hlow, hi'⟩ := I.hobs.highBit_zero_obs_true hk4 i
    have hbit := I.tr_output w k
    rw [hi, I.tr_obs, hi', hlow] at hbit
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
      · obtain ⟨w, hlow, hl'⟩ := I.hobs.highBit_zero_obs_true hk l
        have hw := hlu w
        rw [hisXor, boolBin_true, hf w, Bool.xor_false, hl', hlow] at hw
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
    · obtain ⟨w, hlow, hi⟩ := I.hobs.highBit_zero_obs_true hk i
      have hw := hval w
      rw [hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w, hi, hlow] at hw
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
          · obtain ⟨w, hlow, hp⟩ := I.hobs.highBit_zero_obs_true hkb p
            have hw := heq w
            rw [hκval w, hb0, Bool.xor_false, hp, hlow] at hw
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
      · obtain ⟨w, hwa, hwm, hp⟩ := I.hobs.highPair_flip false ha hm p
        have hw := h w
        rw [hwa, hwm, Bool.xor_self, boolBin_false, hp] at hw
        simp at hw
    · obtain ⟨w, hwa, hwm, hp⟩ := I.hobs.highPair_flip b ha hm p
      have hw := h w
      rw [hwa, hwm, Bool.xor_self, boolBin_true, hp] at hw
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
        have hGg_le1 : (gatesOf I.c .guess).card ≤ 1 := by omega
        obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I h.prod_eq
          (Finset.card_eq_zero.mp h_no_const) hGg_le1 uGuess huGuess
        have hGuessHigh : ∀ k ∈ S, 4 ≤ k.val := fun k hk =>
          h4 k (fun h => by
            have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)
        exact obs_bin_zeroOnLow_ne_highBit I.hobs (h4 a haO) isXor (fun w => I.tr w uGuess)
          S hScard hGuessHigh hZ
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
        · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha4 hm₀4 i
          have hw := hval w
          simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hwa, hwm, hi,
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
        · obtain ⟨w, hlow, hi₀⟩ := I.hobs.highBits_zero_obs_true {a, m₀, m'} i₀
            (by have := Finset.card_insert_le a {m₀, m'}; have := Finset.card_le_two (a := m₀) (b := m'); omega)
            (fun p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact ha4
              rcases Finset.mem_insert.mp hp with rfl | hp
              · exact hm₀4
              · rw [Finset.mem_singleton.mp hp]; exact hm'4)
          have hw := hval w
          simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm',
            hlow a (Finset.mem_insert_self a _),
            hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _)),
            hlow m' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))),
            hi₀, Bool.xor_false] at hw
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
  have hM57 : (outputsOf I.c .guess).card = 57 := by
    have hpart := card_wireClass_partition (fun k => wireClass I.c (I.c.outputs k))
    have h0c : (outputsOf I.c .const).card = 0 := by rw [I.toInvCircuit.outputsOf_const_empty]; rfl
    have hobs4 : (outputsOf I.c .obs).card = 4 := by
      rw [hobsSet]; exact card_lowBits (n := 4) (by decide)
    simp only [Fintype.card_fin] at hpart
    unfold outputsOf at h0c hobs4 hmixCard ⊢; omega
  have hAll : ∃ g : Fin I.rs.prod, ∀ j ∈ guessInIndices I.c, digitBits I.rs g j = true := by
    obtain ⟨g, hg⟩ := I.guess_eval_surjective (fun _ => true)
    refine ⟨g, fun j hj => ?_⟩
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    have hm := congrFun hg ⟨m, hmS⟩
    simpa [hmo, Program.trace_input, inputWires_natAdd] using hm
  rcases digitBits_local_forcing I.rs (outputsOf I.c .guess).card (guessInIndices I.c)
      hprod hJcard hAll α₀ hα₀ with hD | ⟨K, hKsub, hKcard, hF⟩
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
      · obtain ⟨w, hlow, hi'⟩ := I.hobs.highBit_zero_obs_true hb i₀
        have hw := hv w
        rw [boolBin_true, h0, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hi', hlow] at hw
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
  · let S_K : Finset (Fin 64) :=
      (outputsOf I.c .guess).filter (fun m => ∃ j ∈ K, I.c.outputs m = .input (Fin.natAdd 64 j))
    have hS_K_card : S_K.card ≤ 28 := by
      let φ : Fin (digitWidth I.rs) → Wire (64 + digitWidth I.rs) I.c.size :=
        fun j => .input (Fin.natAdd 64 j)
      have hφ : Function.Injective φ := fun _ _ h =>
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Wire.input.inj h)))
      have himg : S_K.image I.c.outputs ⊆ K.image φ := by
        intro u hu
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨_, j, hjK, hmj⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_image.mpr ⟨j, hjK, hmj.symm⟩
      have hle := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hφ] at hle
      omega
    obtain ⟨w, hhigh, hi₀⟩ := I.hobs.highBits_one_obs_false (insert a S_K) i₀
      ((Finset.card_insert_le a S_K).trans (by omega))
      (fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ha
        · exact hge4 p (by rw [mem_outputsOf.mp (Finset.mem_filter.mp hp).1]))
    have hKtrue : ∀ j ∈ K, I.digit w j = true := fun j hj => by
      obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp (hKsub hj)).2
      rw [I.digit_of_output hmo w]
      exact hhigh m (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmS, j, hj, hmo⟩))
    have hU0 : I.digit w α₀ = false := hF (I.guess w) hKtrue
    rw [h0 w, hhigh a (Finset.mem_insert_self a S_K), hi₀] at hU0
    simp at hU0

structure DecObsProps (obs : u64 → u64) : Prop extends Tier2WitnessProps obs where
  tripleXor_ne_highBit : ∀ (k l i j : Fin 64), 4 ≤ k.val → ∃ w : u64,
    w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val))

structure DecInv extends InvCircuit where
  hobs : DecObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

def DecInv.toTier2 (I : DecInv) : Tier2Inv :=
  { I.toInvCircuit with hobs := I.hobs.toTier2WitnessProps, hsize := I.hsize, hle := I.hle }

def orMaskTripleAux (rows : List (Bool × u64)) (l i : Fin 64) (acc : u64) : Bool :=
  if acc == BitVec.allOnes 64 then true
  else match rows with
  | [] => false
  | (b, x) :: rest =>
    let flip := b ^^ x.getLsbD l.val ^^ x.getLsbD i.val
    orMaskTripleAux rest l i (acc ||| if flip then ~~~x else x)

lemma orMaskTripleAux_sound (rows : List (Bool × u64)) (l i : Fin 64) (acc : u64)
    (h : orMaskTripleAux rows l i acc = true) (j : Fin 64) :
    acc.getLsbD j.val = true ∨
      ∃ p ∈ rows, p.1 ≠ (p.2.getLsbD l.val ^^ (p.2.getLsbD i.val ^^ p.2.getLsbD j.val)) := by
  induction rows generalizing acc with
  | nil =>
    unfold orMaskTripleAux at h
    split_ifs at h with hall
    left
    rw [beq_iff_eq.mp hall, BitVec.getLsbD_allOnes, decide_eq_true j.isLt]
  | cons p rest ih =>
    rcases p with ⟨b, x⟩
    unfold orMaskTripleAux at h
    split_ifs at h with hall
    · left
      rw [beq_iff_eq.mp hall, BitVec.getLsbD_allOnes, decide_eq_true j.isLt]
    · rcases ih _ h with hacc | ⟨q, hq, hne⟩
      · simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hacc
        rcases hacc with hprev | hcur
        · exact Or.inl hprev
        · right
          refine ⟨(b, x), List.mem_cons_self .., ?_⟩
          have hbit : ∀ (fb xl xi xj : Bool),
              (if (fb ^^ xl ^^ xi) then !xj else xj) = true →
              fb ≠ (xl ^^ (xi ^^ xj)) := by decide
          have hcur' : (if (b ^^ x.getLsbD l.val ^^ x.getLsbD i.val) then
              !(x.getLsbD j.val) else x.getLsbD j.val) = true := by
            split_ifs at hcur ⊢
            · simpa [BitVec.getLsbD_not, j.isLt] using hcur
            · exact hcur
          exact hbit _ _ _ _ hcur'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hne⟩

def checkTripleXor (tbl : Vector u64 64) : Bool :=
  let rows4 := (List.finRange 64).map fun r => (decide (16 ≤ r.val ∧ r.val < 48), tbl[r])
  let rowsHi := (List.finRange 64).map fun r => (decide (32 ≤ r.val), tbl[r])
  (List.finRange 64).all fun l =>
    (List.finRange 64).all fun i =>
      if i.val < l.val then true
      else orMaskTripleAux rows4 l i 0#64 && orMaskTripleAux rowsHi l i 0#64

lemma checkTripleXor_sound {obs : u64 → u64} {tbl : Vector u64 64}
    (heq : ∀ r : Fin 64, obs (seed64 r) = tbl[r])
    (hchk : checkTripleXor tbl = true) :
    ∀ (k l i j : Fin 64), 4 ≤ k.val → ∃ w : u64,
      w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val)) := by
  have hsymm : ∀ (k l i j : Fin 64), 4 ≤ k.val → l.val ≤ i.val → ∃ w : u64,
      w.getLsbD k.val ≠ ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val)) := by
    intro k l i j hk hli
    simp only [checkTripleXor, List.all_eq_true, List.mem_finRange, forall_const] at hchk
    have hli' := hchk l i
    simp only [show ¬ i.val < l.val by omega, ↓reduceIte, Bool.and_eq_true] at hli'
    rcases (show k.val = 4 ∨ 5 ≤ k.val by omega) with hk4 | hk5
    · rcases orMaskTripleAux_sound _ l i 0#64 hli'.1 j with h0 | ⟨p, hp, hne⟩
      · simp at h0
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨seed64 r, ?_⟩
        rw [hk4, seed64_getLsbD_four, heq r]
        exact hne
    · rcases orMaskTripleAux_sound _ l i 0#64 hli'.2 j with h0 | ⟨p, hp, hne⟩
      · simp at h0
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
        refine ⟨seed64 r, ?_⟩
        rw [seed64_getLsbD_hi r k.val hk5 k.isLt, heq r]
        exact hne
  intro k l i j hk
  rcases le_total l.val i.val with hli | hil
  · exact hsymm k l i j hk hli
  · obtain ⟨w, hw⟩ := hsymm k i l j hk hil
    refine ⟨w, fun h => hw ?_⟩
    rw [h]
    exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = (b ^^ (a ^^ c))) _ _ _

lemma decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) where
  toTier2WitnessProps := decorationSeed_tier2
  tripleXor_ne_highBit := checkTripleXor_sound obsTable_eq
    (show checkTripleXor obsTable = true by decide +kernel)

lemma xorXorAny_impossible (I : DecInv) (h : XorXorAny I.toTier2) : False := by
  obtain ⟨k, l, i, j, hk, hval⟩ := h.obs_triple_xor
  obtain ⟨w, hw⟩ := I.hobs.tripleXor_ne_highBit k l i j hk
  exact hw (hval w)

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
