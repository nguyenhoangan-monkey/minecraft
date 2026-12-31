module

public import Minecraft.Decoration.DontHave3Gates.EvenCovered
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

open Cslib.Circuits

lemma EvenParityObsProps.exists_pins_one_obs_false {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {S : Finset (Fin 64)} (hSc : S.card ≤ 8)
    (hSh : ∀ p ∈ S, 5 ≤ p.val) {x : Fin 64} (hx : 5 ≤ x.val) (i : Fin 64) :
    ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧ w.getLsbD x.val = true ∧
      (obs w).getLsbD i.val = false := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_false (insert x S) i
    ((Finset.card_insert_le x S).trans (by omega)) ((Finset.forall_mem_insert _ _ _).mpr ⟨hx, hSh⟩)
  exact ⟨w, fun p hp => hw p (Finset.mem_insert_of_mem hp), hw x (Finset.mem_insert_self x S), hi⟩

lemma EvenParityObsProps.exists_pins_two_obs_true {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {S : Finset (Fin 64)} (hSc : S.card ≤ 7)
    (hSh : ∀ p ∈ S, 5 ≤ p.val) {x y : Fin 64} (hx : 5 ≤ x.val) (hy : 5 ≤ y.val) (i : Fin 64) :
    ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧ w.getLsbD x.val = true ∧
      w.getLsbD y.val = true ∧ (obs w).getLsbD i.val = true := by
  obtain ⟨w, hw, hi⟩ := hobs.highBits_one_obs_true (insert x (insert y S)) i
    (by have := Finset.card_insert_le x (insert y S); have := Finset.card_insert_le y S; omega)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨hx, (Finset.forall_mem_insert _ _ _).mpr ⟨hy, hSh⟩⟩)
  exact ⟨w, fun p hp => hw p (by simp [hp]), hw x (by simp), hw y (by simp), hi⟩

lemma EvenParityObsProps.xor_obs_not_forced {obs : u64 → u64}
    (hobs : EvenParityObsProps obs) {S : Finset (Fin 64)} (hSc : S.card ≤ 8)
    (hSh : ∀ p ∈ S, 5 ≤ p.val) {x i : Fin 64} (hx : 5 ≤ x.val) {d : u64 → Bool}
    (hd : ∀ w, d w = (w.getLsbD x.val ^^ (obs w).getLsbD i.val))
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) : False := by
  obtain ⟨w, hw, hx1, hi⟩ := hobs.exists_pins_one_obs_false hSc hSh hx i
  have h' := hF w hw
  rw [hd w, hx1, hi] at h'
  exact Bool.noConfusion h'

lemma EvenParityInv.kill_forced_partner (I : EvenParityInv) {c : Fin 64} (hc5 : 5 ≤ c.val)
    {S : Finset (Fin 64)} (hSc : S.card ≤ 4) (hSh : ∀ p ∈ S, 5 ≤ p.val) (hcS : c ∉ S)
    {d f : u64 → Bool} (hF : ∀ w, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false)
    (isX : Bool) (heq : ∀ w, w.getLsbD c.val = boolBin isX (f w) (d w))
    (hf : PinnedAtom I.obs S c f) : False :=
  pinnedAtom_ne_highBit I.hobs hc5 hcS hSh hSc hf
    (forcedGate_eq hF isX fun w => by rw [heq w, boolBin_comm])

lemma not_forced_of_hit {S : Finset (Fin 64)} {d e : u64 → Bool} (hd : ∀ w, d w = e w)
    (hhit : ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧ e w = true)
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) : False := by
  obtain ⟨w, hw, he⟩ := hhit
  rw [← hd w, hF w hw] at he
  exact Bool.noConfusion he

inductive Gate1Digit (I : EvenParityInv) (a b : Fin 64) (d : u64 → Bool) : Prop
  | obsXor (i : Fin 64) :
      (∀ w, d w = (w.getLsbD b.val ^^ (I.obs w).getLsbD i.val)) → Gate1Digit I a b d
  | seedXor : (∀ w, d w = (w.getLsbD a.val ^^ w.getLsbD b.val)) → Gate1Digit I a b d

lemma Gate1Digit.not_forced {I : EvenParityInv} {a b : Fin 64} {d : u64 → Bool}
    (hd : Gate1Digit I a b d) (hab : a ≠ b) {S : Finset (Fin 64)} (hbS : b ∉ S)
    (hxor : ∀ i : Fin 64, ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧
      (w.getLsbD b.val ^^ (I.obs w).getLsbD i.val) = true)
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false) : False := by
  cases hd with
  | obsXor i h1 => exact not_forced_of_hit h1 (hxor i) hF
  | seedXor h1 =>
    refine not_forced_of_hit h1 ⟨pinSeed (insert a S),
      fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp), ?_⟩ hF
    rw [pinSeed_mem (Finset.mem_insert_self a S), pinSeed_not_mem (by
      rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hab, hbS⟩)]
    rfl

lemma EvenParityInv.obsXorDigit (I : EvenParityInv) {x : Fin 64} {r : Fin I.c.size} (hx : I.c.outputs x = .gate r) {i : Fin 64}
    {j : Fin (digitWidth I.rs)}
    (hval : ∀ w : u64, w.getLsbD x.val = ((I.obs w).getLsbD i.val ^^ I.digit w j)) :
    j ∉ guessInIndices I.c ∧
      ∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) := by
  refine ⟨fun hj => ?_, fun w => by rw [hval w]; exact bool_xor_solve _ _⟩
  obtain ⟨m, -, hmg, hm⟩ := I.coveredDigit_copies_seed hj
  have hsolve : ∀ p q : Bool, p = ((p ^^ q) ^^ q) := by decide
  exact obs_ne_xor_seedBits_even I.hobs i x m (Ne.symm (hmg hx)) fun w => by
    rw [hval w, hm w]; exact hsolve _ _

structure ThreeMixSnap (I : EvenParityInv) where
  a : Fin 64
  b : Fin 64
  c : Fin 64
  hsize : I.c.size = 3
  hoa : I.c.outputs a = .gate ⟨0, by omega⟩
  hob : I.c.outputs b = .gate ⟨1, by omega⟩
  hoc : I.c.outputs c = .gate ⟨2, by omega⟩
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  hGguess : (gatesOf I.c .guess).card = 0
  hGmix : gatesOf I.c .mix = Finset.univ

lemma three_mix_snap (I : EvenParityInv) (hmix : (outputsOf I.c .mix).card = 3) :
    Nonempty (ThreeMixSnap I) := by
  have hsize := I.hsize
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c I.outputs_injective _ _ (S_mix_output_is_gate I.c)
  have hsize3 : I.c.size = 3 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r =>
    exists_output_of_mix_gate I.c I.outputs_injective (by omega) (hGmix ▸ Finset.mem_univ r)
  have hne : ∀ {x y : Fin 64} {r s : Fin I.c.size}, I.c.outputs x = .gate r →
      I.c.outputs y = .gate s → r.val ≠ s.val → x ≠ y := fun hx hy hrs h' =>
    hrs (congrArg Fin.val (Wire.gate.inj (hx.symm.trans (h' ▸ hy))))
  obtain ⟨a, hoa⟩ := honto ⟨0, by omega⟩
  obtain ⟨b, hob⟩ := honto ⟨1, by omega⟩
  obtain ⟨c, hoc⟩ := honto ⟨2, by omega⟩
  exact ⟨⟨a, b, c, hsize3, hoa, hob, hoc, hne hoa hob (by simp), hne hoa hoc (by simp),
    hne hob hoc (by simp), by omega, hGmix⟩⟩

namespace ThreeMixSnap

variable {I : EvenParityInv} (M : ThreeMixSnap I)

include M

lemma hmix (r : Fin I.c.size) : wireClass I.c (.gate r) = .mix :=
  mem_gatesOf.mp (M.hGmix ▸ Finset.mem_univ r)

lemma out_notMem {x : Fin 64} {r : Fin I.c.size} {k : WireClass} (hx : I.c.outputs x = .gate r)
    (hk : k ≠ .mix) : x ∉ outputsOf I.c k := fun h' =>
  hk ((mem_outputsOf.mp h').symm.trans (by rw [hx, M.hmix]))

lemma coveredDigit {j : Fin (digitWidth I.rs)} (hj : j ∈ guessInIndices I.c) :
    ∃ m ∈ outputsOf I.c .guess, (m ≠ M.a ∧ m ≠ M.b ∧ m ≠ M.c) ∧
      ∀ w, I.digit w j = w.getLsbD m.val := by
  obtain ⟨m, hmS, hmg, hm⟩ := I.coveredDigit_copies_seed hj
  exact ⟨m, hmS, ⟨hmg M.hoa, hmg M.hob, hmg M.hoc⟩, hm⟩

lemma early_gate {q : Fin I.c.size} (hq : q.val < 2) :
    (∀ w, I.tr w (.gate q) = w.getLsbD M.a.val) ∨ ∀ w, I.tr w (.gate q) = w.getLsbD M.b.val := by
  have hsize := M.hsize
  rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
  · exact .inl fun w => by rw [show q = ⟨0, by omega⟩ from Fin.ext hq0, I.tr_gate_of_output M.hoa]
  · exact .inr fun w => by rw [show q = ⟨1, by omega⟩ from Fin.ext hq1, I.tr_gate_of_output M.hob]

lemma gate0 : ∃ (isXor₀ : Bool) (i₀ : Fin 64) (α₀ : Fin (digitWidth I.rs)), ∀ w : u64,
    w.getLsbD M.a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := by
  have hsize := M.hsize
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := ⟨0, by omega⟩) rfl (by rw [M.hGmix]; exact Finset.mem_univ _)
  exact ⟨isXor₀, i₀, α₀, fun w => by
    rw [← I.tr_gate_of_output M.hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]⟩

lemma gate1 : ∃ (isXor₁ : Bool) (u₁ v₁ : Wire (64 + digitWidth I.rs) I.c.size),
    Gate1MixedShape ⟨0, by have := M.hsize; omega⟩ u₁ v₁ ∧
      ∀ w : u64, w.getLsbD M.b.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := by
  have hsize := M.hsize
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := ⟨0, by omega⟩) (r₁ := ⟨1, by omega⟩) rfl rfl
      (by rw [M.hGmix]; exact Finset.mem_univ _)
  exact ⟨isXor₁, u₁, v₁, hshape₁, fun w =>
    (I.tr_gate_of_output M.hob w).symm.trans (htr₁ (I.env w))⟩

lemma gate2 : ∃ (isXor₂ : Bool) (u₂ v₂ : Wire (64 + digitWidth I.rs) I.c.size),
    (∀ k, u₂ = .gate k → k.val < 2) ∧ (∀ k, v₂ = .gate k → k.val < 2) ∧
      ∀ w : u64, w.getLsbD M.c.val = boolBin isXor₂ (I.tr w u₂) (I.tr w v₂) := by
  have hsize := M.hsize
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c ⟨2, by omega⟩ (by simp [M.hmix])
  exact ⟨G₂.isXor, G₂.lhs, G₂.rhs, G₂.lhs_lt, G₂.rhs_lt, fun w =>
    (I.tr_gate_of_output M.hoc w).symm.trans (G₂.trace_eq (I.env w))⟩

lemma digit0 (ha5 : 5 ≤ M.a.val) : ∃ (i₀ : Fin 64) (α₀ : Fin (digitWidth I.rs)),
    α₀ ∉ guessInIndices I.c ∧
      ∀ w, I.digit w α₀ = (w.getLsbD M.a.val ^^ (I.obs w).getLsbD i₀.val) := by
  obtain ⟨isXor₀, i₀, α₀, hg0⟩ := M.gate0
  cases isXor₀
  · exact (I.hobs.obs_and_ne_highBit i₀ M.a ha5 (fun w => I.digit w α₀) fun w => (hg0 w).symm).elim
  · exact ⟨i₀, α₀, I.obsXorDigit M.hoa hg0⟩

lemma digit1 (ha5 : 5 ≤ M.a.val) (hb5 : 5 ≤ M.b.val) {i₀ : Fin 64} {α₀ : Fin (digitWidth I.rs)}
    (h0 : ∀ w, I.digit w α₀ = (w.getLsbD M.a.val ^^ (I.obs w).getLsbD i₀.val)) :
    ∃ α₁ : Fin (digitWidth I.rs), α₁ ∉ guessInIndices I.c ∧ α₁ ≠ α₀ ∧
      Gate1Digit I M.a M.b (fun w => I.digit w α₁) := by
  obtain ⟨isXor₁, u₁, v₁, hshape₁, hg1⟩ := M.gate1
  cases hshape₁ with
  | gateGate =>
    exact (highBit_ne_boolBin_bits M.hab M.hab isXor₁ fun w => by
      rw [hg1 w, I.tr_gate_of_output M.hoa]).elim
  | gateObs i =>
    exact (I.hobs.obs_bin_seedBit_impossible hb5 ha5 isXor₁ fun w => by
      rw [hg1 w, I.tr_gate_of_output M.hoa, I.tr_obs, boolBin_comm]).elim
  | gateGuess j =>
    have hv : ∀ w, w.getLsbD M.b.val = boolBin isXor₁ (w.getLsbD M.a.val) (I.digit w j) :=
      fun w => by rw [hg1 w, I.tr_gate_of_output M.hoa, I.tr_guess]
    by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, -, ⟨-, hmb, -⟩, hmw⟩ := M.coveredDigit hj
      exact (highBit_ne_boolBin_bits M.hab hmb isXor₁ fun w => by rw [hv w, hmw]).elim
    cases isXor₁
    · exact (highBit_ne_bit_and M.hab (fun w => I.digit w j) hv).elim
    by_cases hj0 : j = α₀
    · subst hj0
      exact (affine1_ne_highBit I.hobs i₀ M.b false hb5 fun w => by
        have hw := hv w; rw [boolBin_true, h0 w] at hw
        rw [hw, Bool.xor_false]
        exact bool_xor_cancel_left _ _).elim
    · exact ⟨j, hj, hj0, .seedXor fun w => by
        have hw := hv w; rw [boolBin_true] at hw
        rw [hw]; exact (bool_xor_cancel_left _ _).symm⟩
  | obsGuess i j =>
    cases isXor₁
    · exact (I.hobs.obs_and_ne_highBit i M.b hb5 (fun w => I.digit w j) fun w => by
        simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
    obtain ⟨hj, h1⟩ := I.obsXorDigit M.hob fun w => by
      simpa [boolBin_true, I.tr_obs, I.tr_guess] using hg1 w
    by_cases hj0 : j = α₀
    · subst hj0
      have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
      exact (I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i M.a M.b ha5 hb5 M.hab fun w =>
        hxor _ _ _ _ ((h0 w).symm.trans (h1 w))).elim
    · exact ⟨j, hj, hj0, .obsXor i h1⟩

end ThreeMixSnap

structure TwoSlackSnap (I : EvenParityInv) extends ThreeMixSnap I where
  hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val
  hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card

lemma twoSlack_snap (I : EvenParityInv) (h : TwoSlack I.toInvCircuit) :
    Nonempty (TwoSlackSnap I) := by
  obtain ⟨M⟩ := three_mix_snap I h.mix_card
  have hM56 : (outputsOf I.c .guess).card = 56 := by
    have hsum' := I.toInvCircuit.card_outputs_classes
    have hobs5 : (outputsOf I.c .obs).card = 5 := by
      rw [h.obs_eq]; exact card_lowBits (n := 5) (by decide)
    have := h.mix_card
    omega
  have hprod := h.prod_le
  rw [hM56] at hprod
  have hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card := by
    rw [card_guessInIndices I.c I.outputs_injective M.hGguess, hM56]
    exact hprod.trans (by norm_num)
  exact ⟨{ M with hge5 := le_of_hasGuess I.c h.obs_eq, hle }⟩

namespace TwoSlackSnap

variable {I : EvenParityInv} (S : TwoSlackSnap I)

include S

lemma ha5 : 5 ≤ S.a.val := S.hge5 S.a (by rw [S.hoa, S.hmix])

lemma hb5 : 5 ≤ S.b.val := S.hge5 S.b (by rw [S.hob, S.hmix])

lemma hc5 : 5 ≤ S.c.val := S.hge5 S.c (by rw [S.hoc, S.hmix])

lemma guessOut {p : Fin 64} (hp : p ∈ outputsOf I.c .guess) :
    5 ≤ p.val ∧ p ≠ S.a ∧ p ≠ S.b ∧ p ≠ S.c := by
  have hpS := mem_outputsOf.mp hp
  refine ⟨S.hge5 p (by rw [hpS]), ?_, ?_, ?_⟩ <;> rintro rfl <;>
    simp [S.hoa, S.hob, S.hoc, S.hmix] at hpS

lemma highCoveredDigit {j : Fin (digitWidth I.rs)} (hj : j ∈ guessInIndices I.c) :
    ∃ m : Fin 64, (5 ≤ m.val ∧ m ≠ S.a ∧ m ≠ S.b ∧ m ≠ S.c) ∧
      ∀ w, I.digit w j = w.getLsbD m.val := by
  obtain ⟨m, hmS, -, hm⟩ := S.coveredDigit hj
  exact ⟨m, S.guessOut hmS, hm⟩

end TwoSlackSnap

structure TwoSlackDigits (I : EvenParityInv) extends TwoSlackSnap I where
  i₀ : Fin 64
  α₀ : Fin (digitWidth I.rs)
  α₁ : Fin (digitWidth I.rs)
  hα₀ : α₀ ∉ guessInIndices I.c
  hα₁ : α₁ ∉ guessInIndices I.c
  hα₁₀ : α₁ ≠ α₀
  h0 : ∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)
  h1 : Gate1Digit I a b (fun w => I.digit w α₁)

lemma TwoSlackSnap.digits {I : EvenParityInv} (S : TwoSlackSnap I) : Nonempty (TwoSlackDigits I) := by
  obtain ⟨i₀, α₀, hα₀, h0⟩ := S.digit0 S.ha5
  obtain ⟨α₁, hα₁, hα₁₀, h1⟩ := S.digit1 S.ha5 S.hb5 h0
  exact ⟨{ S with i₀, α₀, α₁, hα₀, hα₁, hα₁₀, h0, h1 }⟩

namespace TwoSlackDigits

variable {I : EvenParityInv} (D : TwoSlackDigits I)

include D

lemma xor_hit {S : Finset (Fin 64)} (hS : S ⊆ outputsOf I.c .guess) (hSc : S.card ≤ 2)
    {x : Fin 64} (hx5 : 5 ≤ x.val) (i : Fin 64) : ∃ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) ∧
      (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) = true := by
  obtain ⟨w, hw, hx1, hi⟩ :=
    I.hobs.exists_pins_one_obs_false (by omega) (fun p hp => (D.guessOut (hS hp)).1) hx5 i
  exact ⟨w, hw, by rw [hx1, hi]; rfl⟩

lemma digit_not_forced {γ : Fin (digitWidth I.rs)} (hγ : γ = D.α₀ ∨ γ = D.α₁)
    {S : Finset (Fin 64)} (hS : S ⊆ outputsOf I.c .guess) (hSc : S.card ≤ 2)
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false) : False := by
  rcases hγ with rfl | rfl
  · exact not_forced_of_hit D.h0 (D.xor_hit hS hSc D.ha5 D.i₀) hF
  · exact D.h1.not_forced D.hab (fun hbS => D.out_notMem D.hob (by simp) (hS hbS))
      (D.xor_hit hS hSc D.hb5) hF

lemma force {γ : Fin (digitWidth I.rs)} (hγ : γ ∉ guessInIndices I.c) (hγ₀ : γ ≠ D.α₀)
    (hγ₁ : γ ≠ D.α₁) : ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 2 ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false := by
  obtain ⟨S, hS, hSc, e, he, hF⟩ :=
    I.three_forcing D.hle D.hα₀ D.hα₁ hγ D.hα₁₀.symm (Ne.symm hγ₀) (Ne.symm hγ₁)
  rcases he with rfl | rfl | rfl
  · exact (D.digit_not_forced (.inl rfl) hS hSc hF).elim
  · exact (D.digit_not_forced (.inr rfl) hS hSc hF).elim
  · exact ⟨S, hS, hSc, hF⟩

lemma digit_pinned (j : Fin (digitWidth I.rs)) (T : Finset (Fin 64)) :
    PinnedAtom I.obs T D.c (fun w => I.digit w j) := by
  by_cases hj : j ∈ guessInIndices I.c
  · obtain ⟨m, ⟨hm5, -, -, hmc⟩, hm⟩ := D.highCoveredDigit hj
    exact .seedBit hm5 hmc hm
  by_cases hj0 : j = D.α₀
  · subst hj0; exact .seedXorObs D.ha5 D.hac D.i₀ D.h0
  by_cases hj1 : j = D.α₁
  · subst hj1
    rcases D.h1 with ⟨i₁, h1⟩ | h1
    · exact .seedXorObs D.hb5 D.hbc i₁ h1
    · exact .seedXorSeed D.ha5 D.hac D.hb5 D.hbc h1
  obtain ⟨S, hS, hSc, hF⟩ := D.force hj hj0 hj1
  exact .zeroOnTrue S hSc (fun p hp => ⟨(D.guessOut (hS hp)).1, (D.guessOut (hS hp)).2.2.2⟩) hF

lemma wire_pinned (u : Wire (64 + digitWidth I.rs) I.c.size) (hult : ∀ k, u = .gate k → k.val < 2)
    (T : Finset (Fin 64)) : PinnedAtom I.obs T D.c (fun w => I.tr w u) := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
  · exact .obsBit p fun w => I.tr_obs w p
  · exact pred_of_pointwise (D.digit_pinned j T) fun w => I.tr_guess w j
  · rcases D.early_gate (hult q rfl) with h | h
    · exact .seedBit D.ha5 D.hac h
    · exact .seedBit D.hb5 D.hbc h

lemma knownWire_shape (u : Wire (64 + digitWidth I.rs) I.c.size)
    (hult : ∀ k, u = .gate k → k.val < 2)
    (hjok : ∀ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) →
      j ∈ guessInIndices I.c ∨ j = D.α₀ ∨ j = D.α₁) :
    EvenShape I.obs D.c (fun w => I.tr w u) := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
  · exact .obsBit p fun w => I.tr_obs w p
  · rcases hjok j rfl with hj | rfl | rfl
    · obtain ⟨m, ⟨hm5, -, -, hmc⟩, hm⟩ := D.highCoveredDigit hj
      exact .seed hm5 hmc fun w => by rw [I.tr_guess, hm w]
    · exact .seedXorObs D.a D.i₀ D.ha5 D.hac fun w => by rw [I.tr_guess, D.h0 w]
    · rcases D.h1 with ⟨i₁, h1⟩ | h1
      · exact .seedXorObs D.b i₁ D.hb5 D.hbc fun w => by rw [I.tr_guess, h1 w]
      · exact .seedXorSeed D.ha5 D.hb5 D.hac D.hbc fun w => by rw [I.tr_guess, h1 w]
  · rcases D.early_gate (hult q rfl) with h | h
    · exact .seed D.ha5 D.hac h
    · exact .seed D.hb5 D.hbc h

lemma kill_fresh {isX : Bool} (u : Wire (64 + digitWidth I.rs) I.c.size)
    (hult : ∀ k, u = .gate k → k.val < 2) {α₂ : Fin (digitWidth I.rs)}
    (hα₂ : α₂ ∉ guessInIndices I.c) (hα₂₀ : α₂ ≠ D.α₀) (hα₂₁ : α₂ ≠ D.α₁)
    (heq : ∀ w, w.getLsbD D.c.val = boolBin isX (I.tr w u) (I.digit w α₂)) : False := by
  obtain ⟨S, hS, hSc, hF⟩ := D.force hα₂ hα₂₀ hα₂₁
  exact I.kill_forced_partner D.hc5 (by omega) (fun p hp => (D.guessOut (hS hp)).1)
    (fun hcS => (D.guessOut (hS hcS)).2.2.2 rfl) hF isX heq (D.wire_pinned u hult S)

lemma kill : False := by
  obtain ⟨isX, u, v, hu, hv, hval⟩ := D.gate2
  by_cases hL : ∀ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) →
      j ∈ guessInIndices I.c ∨ j = D.α₀ ∨ j = D.α₁
  · by_cases hR : ∀ j : Fin (digitWidth I.rs), v = .input (Fin.natAdd 64 j) →
        j ∈ guessInIndices I.c ∨ j = D.α₀ ∨ j = D.α₁
    · exact evenShape_bin_ne_highBit I.hobs D.hc5 isX
        (D.knownWire_shape u hu hL) (D.knownWire_shape v hv hR) hval
    · push Not at hR
      obtain ⟨α₂, rfl, hα₂, hα₂₀, hα₂₁⟩ := hR
      exact D.kill_fresh u hu hα₂ hα₂₀ hα₂₁ fun w => by simpa [I.tr_guess] using hval w
  · push Not at hL
    obtain ⟨α₂, rfl, hα₂, hα₂₀, hα₂₁⟩ := hL
    exact D.kill_fresh v hv hα₂ hα₂₀ hα₂₁ fun w => by
      simpa [I.tr_guess, boolBin_comm] using hval w

end TwoSlackDigits

lemma twoSlack_impossible (I : EvenParityInv) (h : TwoSlack I.toInvCircuit) : False := by
  obtain ⟨S⟩ := twoSlack_snap I h
  obtain ⟨D⟩ := S.digits
  exact D.kill

inductive LateInput (I : InvCircuit) (c : Fin 64) (f : u64 → Bool) : Prop
  | obsBit (p : Fin 64) : (∀ w, f w = (I.obs w).getLsbD p.val) → LateInput I c f
  | seed (y : Fin 64) : 5 ≤ y.val → y ≠ c → (∀ w, f w = w.getLsbD y.val) → LateInput I c f
  | digit (j : Fin (digitWidth I.rs)) : (∀ w, f w = I.digit w j) → LateInput I c f

lemma lateGate_one_free_digit_impossible (I : EvenParityInv)
    (hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card)
    (hGhigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val)
    {c x i : Fin 64} (hc5 : 5 ≤ c.val) (hcG : c ∉ outputsOf I.c .guess) (hx5 : 5 ≤ x.val)
    (hxc : x ≠ c) {α : Fin (digitWidth I.rs)} (hα : α ∉ guessInIndices I.c)
    (hαv : ∀ w, I.digit w α = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val))
    (isX : Bool) {f g : u64 → Bool} (hf : LateInput I.toInvCircuit c f)
    (hg : LateInput I.toInvCircuit c g)
    (heq : ∀ w, w.getLsbD c.val = boolBin isX (f w) (g w)) : False := by
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ c ∧
      m ∈ outputsOf I.c .guess ∧ ∀ w, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, -, hm⟩ := I.coveredDigit_copies_seed hj
    exact ⟨m, hGhigh m hmS, fun h => hcG (h ▸ hmS), hmS, hm⟩
  have hLin : ∀ {f : u64 → Bool}, LateInput I.toInvCircuit c f →
      (¬ ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, f w = I.digit w γ) → EvenShape I.obs c f := by
    intro f hf hnf
    rcases hf with ⟨p, hp⟩ | ⟨y, hy5, hyc, hy⟩ | ⟨j, hj⟩
    · exact .obsBit p hp
    · exact .seed hy5 hyc hy
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m, hm5, hmc, -, hm⟩ := hJw j hjJ
        exact .seed hm5 hmc fun w => by rw [hj w, hm w]
      · by_cases hjα : j = α
        · subst hjα; exact .seedXorObs x i hx5 hxc fun w => by rw [hj w, hαv w]
        · exact (hnf ⟨j, hjJ, hjα, hj⟩).elim
  have hforce : ∀ γ ∉ guessInIndices I.c, γ ≠ α → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false := by
    intro γ hγ hγα
    obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle hα hγ (Ne.symm hγα)
    rcases he with rfl | rfl
    · exact (I.hobs.xor_obs_not_forced (by omega) (fun p hp => hGhigh p (hS hp)) hx5 hαv hF).elim
    · exact ⟨S, hS, hSc, hF⟩
  have hfresh : ∀ {f : u64 → Bool} (γ : Fin (digitWidth I.rs)), LateInput I.toInvCircuit c f →
      γ ∉ guessInIndices I.c → γ ≠ α →
      (∀ w, w.getLsbD c.val = boolBin isX (f w) (I.digit w γ)) → False := by
    intro f γ hf hγ hγα heq
    obtain ⟨S, hS, hSc, hF⟩ := hforce γ hγ hγα
    have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => hGhigh p (hS hp)
    have hcS : c ∉ S := fun h => hcG (hS h)
    have hkill := I.kill_forced_partner hc5 (by omega) hSh hcS hF isX heq
    rcases hf with ⟨p, hp⟩ | ⟨y, hy5, hyc, hy⟩ | ⟨j, hj⟩
    · exact hkill (.obsBit p hp)
    · exact hkill (.seedBit hy5 hyc hy)
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m, hm5, hmc, -, hm⟩ := hJw j hjJ
        exact hkill (.seedBit hm5 hmc fun w => (hj w).trans (hm w))
      by_cases hjα : j = α
      · subst hjα; exact hkill (.seedXorObs hx5 hxc i fun w => (hj w).trans (hαv w))
      · obtain ⟨S', hS', hS'c, hF'⟩ := hforce j hjJ hjα
        exact hkill (.zeroOnTrue S' (by omega)
          (fun p hp => ⟨hGhigh p (hS' hp), fun h => hcG (h ▸ hS' hp)⟩)
          fun w hw => (hj w).trans (hF' w hw))
  by_cases hfn : ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, f w = I.digit w γ
  · obtain ⟨γ, hγ, hγα, hfγ⟩ := hfn
    exact hfresh γ hg hγ hγα fun w => by rw [heq w, hfγ w, boolBin_comm]
  by_cases hgn : ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, g w = I.digit w γ
  · obtain ⟨γ, hγ, hγα, hgγ⟩ := hgn
    exact hfresh γ hf hγ hγα fun w => by rw [heq w, hgγ w]
  exact evenShape_bin_ne_highBit I.hobs hc5 isX (hLin hf hfn) (hLin hg hgn) heq

structure Obs4Snap (I : EvenParityInv) extends ThreeMixSnap I where
  hobsSub : outputsOf I.c .obs ⊆ lowBits 5
  hobs4 : (outputsOf I.c .obs).card = 4
  hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card

lemma obs4_snap (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo4 : (outputsOf I.c .obs).card = 4) :
    Nonempty (Obs4Snap I) := by
  have hcount := h.obs_add_mix
  obtain ⟨M⟩ := three_mix_snap I (by omega)
  have hprod := h.prod_le
  rw [hM57] at hprod
  have hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
    rw [card_guessInIndices I.c I.outputs_injective M.hGguess, hM57]
    exact hprod.trans (by norm_num)
  exact ⟨{ M with hobsSub := h.obs_sub, hobs4 := hSo4, hle }⟩

namespace Obs4Snap

variable {I : EvenParityInv} (O : Obs4Snap I)

include O

lemma notObs {x : Fin 64} {r : Fin I.c.size} (hx : I.c.outputs x = .gate r) :
    x ∉ outputsOf I.c .obs := O.out_notMem hx (by simp)

lemma notGuess {x : Fin 64} {r : Fin I.c.size} (hx : I.c.outputs x = .gate r) :
    x ∉ outputsOf I.c .guess := O.out_notMem hx (by simp)

lemma notBothLow {x y : Fin 64} (hxy : x ≠ y) (hxO : x ∉ outputsOf I.c .obs)
    (hyO : y ∉ outputsOf I.c .obs) : 5 ≤ x.val ∨ 5 ≤ y.val := by
  by_contra hcon; push Not at hcon
  have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
    intro k hk
    simp only [Finset.mem_insert] at hk
    rcases hk with rfl | rfl | hk
    · exact mem_lowBits.mpr hcon.1
    · exact mem_lowBits.mpr hcon.2
    · exact O.hobsSub hk
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
    Finset.card_insert_of_notMem hyO, O.hobs4, card_lowBits (n := 5) (by decide)] at hcard
  omega

lemma high_of_low {x y : Fin 64} {r s : Fin I.c.size} (hx : I.c.outputs x = .gate r)
    (hy : I.c.outputs y = .gate s) (hxy : x ≠ y) (hx5 : ¬ 5 ≤ x.val) : 5 ≤ y.val :=
  (O.notBothLow hxy (O.notObs hx) (O.notObs hy)).resolve_left hx5

lemma guessHigh {x : Fin 64} {r : Fin I.c.size} (hx : I.c.outputs x = .gate r)
    (hx5 : ¬ 5 ≤ x.val) : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm =>
  (O.notBothLow (fun h' : x = m => O.notGuess hx (h' ▸ hm)) (O.notObs hx) fun h' => by
    have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h'); simp at this).resolve_left hx5

lemma lateInput (ha : LateInput I.toInvCircuit O.c (fun w => w.getLsbD O.a.val))
    (hb : LateInput I.toInvCircuit O.c (fun w => w.getLsbD O.b.val))
    (u : Wire (64 + digitWidth I.rs) I.c.size) (hult : ∀ k, u = .gate k → k.val < 2) :
    LateInput I.toInvCircuit O.c (fun w => I.tr w u) := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
  · exact .obsBit p fun w => I.tr_obs w p
  · exact .digit j fun w => I.tr_guess w j
  · rcases O.early_gate (hult q rfl) with h | h
    · exact pred_of_pointwise ha h
    · exact pred_of_pointwise hb h

lemma kill_late {z : Fin 64} {r : Fin I.c.size} (hz : I.c.outputs z = .gate r) (hz5 : ¬ 5 ≤ z.val)
    (hc5 : 5 ≤ O.c.val) (ha : LateInput I.toInvCircuit O.c (fun w => w.getLsbD O.a.val))
    (hb : LateInput I.toInvCircuit O.c (fun w => w.getLsbD O.b.val)) {x i : Fin 64}
    (hx5 : 5 ≤ x.val) (hxc : x ≠ O.c) {α : Fin (digitWidth I.rs)} (hα : α ∉ guessInIndices I.c)
    (hαv : ∀ w, I.digit w α = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val)) : False := by
  obtain ⟨isX, u, v, hu, hv, hval⟩ := O.gate2
  exact lateGate_one_free_digit_impossible I O.hle (O.guessHigh hz hz5) hc5 (O.notGuess O.hoc)
    hx5 hxc hα hαv isX (O.lateInput ha hb u hu) (O.lateInput ha hb v hv) hval

lemma kill_high_high (ha5 : 5 ≤ O.a.val) (hb5 : 5 ≤ O.b.val) : False := by
  obtain ⟨i₀, α₀, hα₀, h0⟩ := O.digit0 ha5
  obtain ⟨α₁, hα₁, hα₁₀, h1⟩ := O.digit1 ha5 hb5 h0
  obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing O.hle hα₀ hα₁ (Ne.symm hα₁₀)
  rcases he with rfl | rfl
  · exact not_forced_of_hit h0
      (I.hobs.exists_pins_xor_obs hSc ha5 (fun h' => O.notGuess O.hoa (hS h')) i₀) hF
  · exact h1.not_forced O.hab (fun h' => O.notGuess O.hob (hS h'))
      (I.hobs.exists_pins_xor_obs hSc hb5 fun h' => O.notGuess O.hob (hS h')) hF

lemma kill_high_low (ha5 : 5 ≤ O.a.val) (hb5 : ¬ 5 ≤ O.b.val) : False := by
  obtain ⟨i₀, α₀, hα₀, h0⟩ := O.digit0 ha5
  exact O.kill_late O.hob hb5 (O.high_of_low O.hob O.hoc O.hbc hb5)
    (.seed O.a ha5 O.hac fun _ => rfl)
    (.obsBit O.b fun w => (I.hobs.low_lt5 w O.b.val (by omega)).symm) ha5 O.hac hα₀ h0

lemma digit1_low (ha5 : ¬ 5 ≤ O.a.val) : ∃ (α₁ : Fin (digitWidth I.rs)) (p₁ : Fin 64),
    α₁ ∉ guessInIndices I.c ∧
      ∀ w : u64, I.digit w α₁ = (w.getLsbD O.b.val ^^ (I.obs w).getLsbD p₁.val) := by
  have hb5 := O.high_of_low O.hoa O.hob O.hab ha5
  have hlow : ∀ w, (I.obs w).getLsbD O.a.val = w.getLsbD O.a.val := fun w =>
    I.hobs.low_lt5 w O.a.val (by omega)
  obtain ⟨isXor₁, u₁, v₁, hshape₁, hg1⟩ := O.gate1
  cases hshape₁ with
  | gateGate =>
    exact (highBit_ne_boolBin_bits O.hab O.hab isXor₁ fun w => by
      rw [hg1 w, I.tr_gate_of_output O.hoa]).elim
  | gateObs i =>
    cases isXor₁
    · exact (I.hobs.obs_and_ne_highBit i O.b hb5 (fun w => w.getLsbD O.a.val) fun w => by
        rw [hg1 w, boolBin_false, I.tr_gate_of_output O.hoa, I.tr_obs, Bool.and_comm]).elim
    · exact (affine2_ne_highBit I.hobs O.a i O.b false hb5 fun w => by
        rw [hg1 w, boolBin_true, I.tr_gate_of_output O.hoa, I.tr_obs, hlow w, Bool.xor_false]).elim
  | gateGuess j =>
    have hv : ∀ w, w.getLsbD O.b.val = boolBin isXor₁ (w.getLsbD O.a.val) (I.digit w j) :=
      fun w => by rw [hg1 w, I.tr_gate_of_output O.hoa, I.tr_guess]
    by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, -, ⟨-, hmb, -⟩, hm⟩ := O.coveredDigit hj
      exact (highBit_ne_boolBin_bits O.hab hmb isXor₁ fun w => by rw [hv w, hm w]).elim
    cases isXor₁
    · exact (highBit_ne_bit_and O.hab (fun w => I.digit w j) hv).elim
    · exact ⟨j, O.a, hj, fun w => by
        have hw := hv w; rw [boolBin_true, ← hlow w] at hw
        rw [hw]; exact bool_xor_solve _ _⟩
  | obsGuess i j =>
    cases isXor₁
    · exact (I.hobs.obs_and_ne_highBit i O.b hb5 (fun w => I.digit w j) fun w => by
        simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
    obtain ⟨hj, h1⟩ := I.obsXorDigit O.hob fun w => by
      simpa [boolBin_true, I.tr_obs, I.tr_guess] using hg1 w
    exact ⟨j, i, hj, h1⟩

lemma kill_low (ha5 : ¬ 5 ≤ O.a.val) : False := by
  have hb5 := O.high_of_low O.hoa O.hob O.hab ha5
  obtain ⟨α₁, p₁, hα₁, h1⟩ := O.digit1_low ha5
  exact O.kill_late O.hoa ha5 (O.high_of_low O.hoa O.hoc O.hac ha5)
    (.obsBit O.a fun w => (I.hobs.low_lt5 w O.a.val (by omega)).symm)
    (.seed O.b hb5 O.hbc fun _ => rfl) hb5 O.hbc hα₁ h1

end Obs4Snap

lemma oneSlack_obs4_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo4 : (outputsOf I.c .obs).card = 4) : False := by
  obtain ⟨O⟩ := obs4_snap I h hM57 hSo4
  by_cases ha5 : 5 ≤ O.a.val
  · by_cases hb5 : 5 ≤ O.b.val
    · exact O.kill_high_high ha5 hb5
    · exact O.kill_high_low ha5 hb5
  · exact O.kill_low ha5

inductive GuessGateFirst (I : EvenParityInv) (r_g : Fin I.c.size) (a i₀ : Fin 64) : Prop
  | digit (α₀ : Fin (digitWidth I.rs)) : α₀ ∉ guessInIndices I.c →
      (∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) → GuessGateFirst I r_g a i₀
  | gate : (∀ w, I.tr w (.gate r_g) = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) →
      GuessGateFirst I r_g a i₀

structure GuessGateSnap (I : EvenParityInv) where
  h : EvenOneSlack I.toInvCircuit
  hM57 : (outputsOf I.c .guess).card = 57
  r_g : Fin I.c.size
  hr_g_uniq : ∀ q ∈ gatesOf I.c .guess, q = r_g
  isXorG : Bool
  j₁ : Fin (digitWidth I.rs)
  j₂ : Fin (digitWidth I.rs)
  hrg_val : ∀ w : u64, I.tr w (.gate r_g) = boolBin isXorG (I.digit w j₁) (I.digit w j₂)
  a : Fin 64
  b : Fin 64
  ha5 : 5 ≤ a.val
  hb5 : 5 ≤ b.val
  hab : a ≠ b
  haM : wireClass I.c (I.c.outputs a) = .mix
  hbM : wireClass I.c (I.c.outputs b) = .mix
  i₀ : Fin 64
  hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val
  hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
    5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val
  hgate1 : SmallPinnedAtom I.obs b (fun w => I.tr w (.gate r_g)) →
    (∀ j ∉ guessInIndices I.c, SmallPinnedAtom I.obs b (fun w => I.digit w j)) → False
  first : GuessGateFirst I r_g a i₀

structure GuessGateOut (I : EvenParityInv) extends GuessGateSnap I where
  m_g : Fin 64
  hm_gS : m_g ∈ outputsOf I.c .guess
  hmg : I.c.outputs m_g = .gate r_g
  α₀ : Fin (digitWidth I.rs)
  hα₀ : α₀ ∉ guessInIndices I.c
  h0 : ∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)

namespace GuessGateOut

variable {I : EvenParityInv} (G : GuessGateOut I)

include G

lemma hmg5 : 5 ≤ G.m_g.val := G.hge5 G.m_g (by rw [mem_outputsOf.mp G.hm_gS])

lemma hmga : G.m_g ≠ G.a := fun h' => by
  have := (mem_outputsOf.mp G.hm_gS).symm.trans (h' ▸ G.haM); simp at this

lemma hmgb : G.m_g ≠ G.b := fun h' => by
  have := (mem_outputsOf.mp G.hm_gS).symm.trans (h' ▸ G.hbM); simp at this

lemma hmg_eq (w : u64) :
    w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w G.j₁) (I.digit w G.j₂) :=
  (I.tr_gate_of_output G.hmg w).symm.trans (G.hrg_val w)

lemma covered_ne {j : Fin (digitWidth I.rs)} (hj : j ∈ guessInIndices I.c) {m : Fin 64}
    (hm : ∀ w, I.digit w j = w.getLsbD m.val) : m ≠ G.m_g := fun h' => by
  have := I.output_of_digit_eq hj hm; rw [h', G.hmg] at this; cases this

lemma hJcard : (guessInIndices I.c).card = 56 := by
  rw [card_guessInIndices_erase_gate I.c I.outputs_injective G.hr_g_uniq G.hm_gS G.hmg, G.hM57]

lemma hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card := by
  have hprod := G.h.prod_le
  rw [G.hJcard]; rw [G.hM57] at hprod; exact hprod.trans (by norm_num)

lemma copies : CopiesSeeds I.toInvCircuit (guessInIndices I.c)
    (fun m => 5 ≤ m.val ∧ m ≠ G.a ∧ m ≠ G.b ∧ m ≠ G.m_g) := fun j hj => by
  obtain ⟨m, _, hm5, hma, hmb, hm⟩ := G.hJw j hj
  exact ⟨m, ⟨hm5, hma, hmb, G.covered_ne hj hm⟩, hm⟩

lemma force3 {e₁ e₂ : Fin (digitWidth I.rs)} (h₁ : e₁ ∉ guessInIndices I.c)
    (h₂ : e₂ ∉ guessInIndices I.c) (h12 : e₁ ≠ e₂) (h₁0 : e₁ ≠ G.α₀) (h₂0 : e₂ ≠ G.α₀) :
    ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b ∧ p ≠ G.m_g) ∧
      ∃ e, (e = e₁ ∨ e = e₂) ∧
        ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
  obtain ⟨S, hSc, hSP, e, he, hF⟩ :=
    G.copies.three_forcing G.hle G.hα₀ h₁ h₂ (Ne.symm h₁0) (Ne.symm h₂0) h12
  rcases he with rfl | he
  · exact (I.hobs.xor_obs_not_forced (by omega) (fun p hp => (hSP p hp).1) G.ha5 G.h0 hF).elim
  · exact ⟨S, hSc, hSP, e, he, hF⟩

lemma vanish {γ : Fin (digitWidth I.rs)} {S : Finset (Fin 64)} (hSc : S.card ≤ 2)
    (hSP : ∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b ∧ p ≠ G.m_g)
    (hF : ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false) :
    SmallPinnedAtom I.obs G.b (fun w => I.digit w γ) :=
  ⟨S, hSc, fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2.1⟩, PinnedAtom.zero hF⟩

lemma r1 (hcl : ∀ j ∉ guessInIndices I.c, j ≠ G.α₀ →
    SmallPinnedAtom I.obs G.b (fun w => I.digit w j)) : False :=
  G.hgate1 (PinnedAtom.seedBit G.hmg5 G.hmgb (I.tr_gate_of_output G.hmg)).small fun j hj => by
    by_cases hj0 : j = G.α₀
    · rw [hj0]; exact (PinnedAtom.seedXorObs G.ha5 G.hab G.i₀ G.h0).small
    · exact hcl j hj hj0

lemma class_rest {e : Fin (digitWidth I.rs)} (heJ : e ∉ guessInIndices I.c) (he0 : e ≠ G.α₀)
    (hpin : SmallPinnedAtom I.obs G.b (fun w => I.digit w e))
    (hkill : ∀ S : Finset (Fin 64), S.card ≤ 2 →
      (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b ∧ p ≠ G.m_g) →
      (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false) → False) : False :=
  G.r1 fun j hj hj0 => by
    by_cases hje : j = e
    · subst hje; exact hpin
    obtain ⟨S, hSc, hSP, e', he', hF⟩ := G.force3 heJ hj (Ne.symm hje) he0 hj0
    rcases he' with rfl | rfl
    · exact (hkill S hSc hSP hF).elim
    · exact G.vanish hSc hSP hF

lemma kill_α₀_partner {v : Fin (digitWidth I.rs)}
    (huv : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w G.α₀) (I.digit w v)) :
    False := by
  have hα : EvenShape I.obs G.m_g (fun w => I.digit w G.α₀) :=
    .seedXorObs G.a G.i₀ G.ha5 G.hmga.symm G.h0
  by_cases hvJ : v ∈ guessInIndices I.c
  · obtain ⟨m, _, hm5, _, _, hm⟩ := G.hJw v hvJ
    exact evenShape_bin_ne_highBit I.hobs G.hmg5 G.isXorG hα (.seed hm5 (G.covered_ne hvJ hm) hm) huv
  by_cases hvu : v = G.α₀
  · rw [hvu] at huv
    exact evenShape_bin_ne_highBit I.hobs G.hmg5 G.isXorG hα hα huv
  cases his : G.isXorG
  · obtain ⟨w, hhigh, hi₀1⟩ := I.hobs.highBits_one_obs_true {G.m_g, G.a} G.i₀
      (Finset.card_le_two.trans (by norm_num)) (highPair_ge G.hmg5 G.ha5)
    have hw := huv w
    rw [his, boolBin_false, G.h0 w, hhigh G.m_g (Finset.mem_insert_self G.m_g _),
      hhigh G.a (Finset.mem_insert_of_mem (Finset.mem_singleton_self G.a)),
      hi₀1, Bool.xor_self, Bool.false_and] at hw
    exact Bool.noConfusion hw
  · have hv_eq : ∀ w : u64,
        I.digit w v = (w.getLsbD G.m_g.val ^^ w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val) :=
      fun w => by
        have hw := huv w; rw [his, boolBin_true, G.h0 w] at hw
        rw [hw]; exact (by decide : ∀ x y z : Bool, z = (((x ^^ y) ^^ z) ^^ x ^^ y)) _ _ _
    refine G.class_rest hvJ hvu
      ((PinnedAtom.seed2 G.hmg5 G.hmgb G.ha5 G.hab true true G.i₀ fun w => by
        rw [hv_eq w, boolBin_true, Bool.true_and]).small) fun S _ hSP hF => ?_
    obtain ⟨w, hw, hmg1, ha1, hi⟩ := I.hobs.exists_pins_two_obs_true (by omega)
      (fun p hp => (hSP p hp).1) G.hmg5 G.ha5 G.i₀
    have hd := hF w hw
    rw [hv_eq w, hmg1, ha1, hi] at hd
    exact Bool.noConfusion hd

lemma kill_covered_partner {u v : Fin (digitWidth I.rs)} (hu : u ∉ guessInIndices I.c)
    (hu0 : u ≠ G.α₀) (hvJ : v ∈ guessInIndices I.c)
    (huv : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w u) (I.digit w v)) : False := by
  obtain ⟨m, _, hm5, -, hmb, hm⟩ := G.hJw v hvJ
  have hmmg : m ≠ G.m_g := G.covered_ne hvJ hm
  cases his : G.isXorG
  · exact highBit_ne_bit_and hmmg (fun w => I.digit w u) fun w => by
      simpa [his, boolBin_false, hm w, Bool.and_comm] using huv w
  · have hu_eq : ∀ w : u64, I.digit w u = (w.getLsbD G.m_g.val ^^ w.getLsbD m.val) := fun w => by
      have hw := huv w; rw [his, boolBin_true, hm w] at hw
      rw [hw]; exact bool_xor_solve_left _ _
    refine G.class_rest hu hu0
      ((PinnedAtom.seedXorSeed G.hmg5 G.hmgb hm5 hmb hu_eq).small) fun S _ hSP hF => ?_
    refine not_forced_of_hit hu_eq ⟨pinSeed (insert m S),
      fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp), ?_⟩ hF
    rw [pinSeed_mem (p := m) (Finset.mem_insert_self m S), pinSeed_not_mem (p := G.m_g) (by
      rw [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hmmg, fun h' => (hSP G.m_g h').2.2.2 rfl⟩)]
    rfl

lemma kill_self {u : Fin (digitWidth I.rs)} (hu : u ∉ guessInIndices I.c) (hu0 : u ≠ G.α₀)
    (huu : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w u) (I.digit w u)) : False := by
  cases his : G.isXorG
  · have hmg_u : ∀ w : u64, I.digit w u = w.getLsbD G.m_g.val := fun w => by
      have hw := huu w; rw [his, boolBin_false, Bool.and_self] at hw; exact hw.symm
    have hcopies' : CopiesSeeds I.toInvCircuit (insert u (guessInIndices I.c))
        (fun m => 5 ≤ m.val ∧ m ≠ G.a ∧ m ≠ G.b) := fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨G.m_g, ⟨G.hmg5, G.hmga, G.hmgb⟩, hmg_u⟩
      · obtain ⟨m, _, hm5, hma, hmb, hm⟩ := G.hJw j hj
        exact ⟨m, ⟨hm5, hma, hmb⟩, hm⟩
    have hle' : I.rs.prod ≤ 2 * 2 ^ (insert u (guessInIndices I.c)).card := by
      have hprod := G.h.prod_le
      rw [Finset.card_insert_of_notMem hu, G.hJcard]; rw [G.hM57] at hprod
      exact hprod.trans (by norm_num)
    refine G.r1 fun j hj hj0 => ?_
    by_cases hju : j = u
    · subst hju
      exact (PinnedAtom.seedBit G.hmg5 G.hmgb hmg_u).small
    obtain ⟨S, hSc, hSP, e, he, hF⟩ := hcopies'.pair_forcing hle' (e₀ := G.α₀) (e₁ := j)
      (by simp [Ne.symm hu0, G.hα₀]) (by simp [hju, hj]) (Ne.symm hj0)
    rcases he with rfl | rfl
    · exact (I.hobs.xor_obs_not_forced (by omega) (fun p hp => (hSP p hp).1) G.ha5 G.h0 hF).elim
    · exact ⟨S, hSc.trans (by norm_num), fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2⟩,
        PinnedAtom.zero hF⟩
  · exact not_const_highBit G.m_g false fun w => by
      simpa [his, boolBin_true, Bool.xor_self] using huu w

lemma finish {e₁ o : Fin (digitWidth I.rs)} (ho : o ∉ guessInIndices I.c) (ho0 : o ≠ G.α₀)
    {S₁ : Finset (Fin 64)} (hS₁c : S₁.card ≤ 2)
    (hS₁P : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b ∧ p ≠ G.m_g)
    (hF₁ : ∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) → I.digit w e₁ = false)
    (ho_eq : ∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) →
      I.digit w o = w.getLsbD G.m_g.val) : False := by
  have hS₁b : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ G.b := fun p hp => ⟨(hS₁P p hp).1, (hS₁P p hp).2.2.1⟩
  refine G.r1 fun j hj hj0 => ?_
  by_cases hje : j = e₁
  · subst hje; exact ⟨S₁, hS₁c, hS₁b, PinnedAtom.zero hF₁⟩
  by_cases hjo : j = o
  · subst hjo
    exact ⟨S₁, hS₁c, hS₁b, {G.m_g}, true, false, 0, by simp, by simpa using ⟨G.hmg5, G.hmgb⟩,
      fun w hw hY => by
        show I.digit w _ = _
        rw [ho_eq w hw, hY G.m_g (Finset.mem_singleton_self G.m_g)]; rfl⟩
  obtain ⟨S, hSc, hSP, e, he, hF⟩ := G.force3 ho hj (Ne.symm hjo) ho0 hj0
  rcases he with rfl | rfl
  · have h1 := ho_eq (pinSeed (insert G.m_g (S₁ ∪ S))) fun p hp => pinSeed_mem (by simp [hp])
    rw [hF _ fun p hp => pinSeed_mem (by simp [hp]), pinSeed_mem (p := G.m_g) (by simp)] at h1
    exact Bool.noConfusion h1
  · exact G.vanish hSc hSP hF

lemma kill_free_pair {u v : Fin (digitWidth I.rs)} (hu : u ∉ guessInIndices I.c)
    (hu0 : u ≠ G.α₀) (hvJ : v ∉ guessInIndices I.c) (hv0 : v ≠ G.α₀) (hvu : v ≠ u)
    (huv : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w u) (I.digit w v)) : False := by
  obtain ⟨S, hSc, hSP, e, he, hF⟩ := G.force3 hu hvJ (Ne.symm hvu) hu0 hv0
  cases his : G.isXorG
  · have hw := huv (pinSeed (insert G.m_g S))
    have hpins : ∀ p ∈ S, (pinSeed (insert G.m_g S)).getLsbD p.val = true := fun p hp =>
      pinSeed_mem (Finset.mem_insert_of_mem hp)
    rw [his, boolBin_false, pinSeed_mem (p := G.m_g) (Finset.mem_insert_self G.m_g S)] at hw
    rcases he with rfl | rfl
    · rw [hF _ hpins, Bool.false_and] at hw; exact Bool.noConfusion hw
    · rw [hF _ hpins, Bool.and_false] at hw; exact Bool.noConfusion hw
  · rcases he with rfl | rfl
    · exact G.finish hvJ hv0 hSc hSP hF fun w hw => by
        have h' := huv w; rw [his, boolBin_true, hF w hw, Bool.false_xor] at h'; exact h'.symm
    · exact G.finish hu hu0 hSc hSP hF fun w hw => by
        have h' := huv w; rw [his, boolBin_true, hF w hw, Bool.xor_false] at h'; exact h'.symm

lemma kill_partner {u v : Fin (digitWidth I.rs)} (hu : u ∉ guessInIndices I.c)
    (hvα : u = G.α₀ ∨ v ≠ G.α₀)
    (huv : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w u) (I.digit w v)) : False := by
  by_cases hu0 : u = G.α₀
  · rw [hu0] at huv; exact G.kill_α₀_partner huv
  by_cases hvJ : v ∈ guessInIndices I.c
  · exact G.kill_covered_partner hu hu0 hvJ huv
  by_cases hvu : v = u
  · rw [hvu] at huv; exact G.kill_self hu hu0 huv
  exact G.kill_free_pair hu hu0 hvJ (hvα.resolve_left hu0) hvu huv

lemma notBothJ : G.j₁ ∉ guessInIndices I.c ∨ G.j₂ ∉ guessInIndices I.c := by
  by_contra hcon; push Not at hcon
  obtain ⟨m₁, _, _, _, _, hm₁⟩ := G.hJw G.j₁ hcon.1
  obtain ⟨m₂, _, _, _, _, hm₂⟩ := G.hJw G.j₂ hcon.2
  exact highBit_ne_boolBin_bits (G.covered_ne hcon.1 hm₁) (G.covered_ne hcon.2 hm₂) G.isXorG
    fun w => by rw [G.hmg_eq w, hm₁ w, hm₂ w]

lemma kill : False := by
  have hswap : ∀ w, w.getLsbD G.m_g.val = boolBin G.isXorG (I.digit w G.j₂) (I.digit w G.j₁) :=
    fun w => by rw [G.hmg_eq w, boolBin_comm]
  by_cases hj₁0 : G.j₁ = G.α₀
  · exact G.kill_partner (by rw [hj₁0]; exact G.hα₀) (.inl hj₁0) G.hmg_eq
  by_cases hj₂0 : G.j₂ = G.α₀
  · exact G.kill_partner (by rw [hj₂0]; exact G.hα₀) (.inl hj₂0) hswap
  rcases G.notBothJ with hj₁' | hj₂'
  · exact G.kill_partner hj₁' (.inr hj₂0) G.hmg_eq
  · exact G.kill_partner hj₂' (.inr hj₁0) hswap

end GuessGateOut

lemma GuessGateSnap.kill_out {I : EvenParityInv} (S : GuessGateSnap I) {m_g : Fin 64}
    (hm_gS : m_g ∈ outputsOf I.c .guess) (hmg : I.c.outputs m_g = .gate S.r_g) : False := by
  cases S.first with
  | digit α₀ hα₀ h0 => exact GuessGateOut.kill { S with m_g, hm_gS, hmg, α₀, hα₀, h0 }
  | gate hq =>
    have hsolve : ∀ x y : Bool, x = (y ^^ (x ^^ y)) := by decide
    exact I.hobs.obs_bin_seedBit_impossible S.ha5 (S.hge5 m_g (by rw [mem_outputsOf.mp hm_gS]))
      true fun w => by rw [boolBin_true, ← I.tr_gate_of_output hmg w, hq w]; exact hsolve _ _

structure GuessGateInner (I : EvenParityInv) extends GuessGateSnap I where
  hrg_out : ∀ m_g ∈ outputsOf I.c .guess, I.c.outputs m_g ≠ .gate r_g

namespace GuessGateInner

variable {I : EvenParityInv} (G : GuessGateInner I)

include G

lemma hJcard : (guessInIndices I.c).card = 57 := by
  rw [card_guessInIndices_of_no_gate_out I.c I.outputs_injective G.hr_g_uniq G.hrg_out, G.hM57]

lemma hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
  have hprod := G.h.prod_le
  rw [G.hJcard]; rw [G.hM57] at hprod; exact hprod.trans (by norm_num)

lemma copies : CopiesSeeds I.toInvCircuit (guessInIndices I.c)
    (fun m => 5 ≤ m.val ∧ m ≠ G.a ∧ m ≠ G.b) := fun j hj => by
  obtain ⟨m, _, hm5, hma, hmb, hm⟩ := G.hJw j hj
  exact ⟨m, ⟨hm5, hma, hmb⟩, hm⟩

lemma pair {o j : Fin (digitWidth I.rs)} (ho : o ∉ guessInIndices I.c)
    (hj : j ∉ guessInIndices I.c) (hoj : o ≠ j)
    (hno : ∀ S : Finset (Fin 64), S.card ≤ 1 → (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b) →
      (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w o = false) → False) :
    ∃ S : Finset (Fin 64), S.card ≤ 1 ∧ (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ G.b) ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false := by
  obtain ⟨S, hSc, hSP, e, he, hF⟩ := G.copies.pair_forcing G.hle ho hj hoj
  rcases he with rfl | rfl
  · exact (hno S hSc hSP hF).elim
  · exact ⟨S, hSc, fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2⟩, hF⟩

lemma kill_digit {α₀ : Fin (digitWidth I.rs)} (hα₀ : α₀ ∉ guessInIndices I.c)
    (h0 : ∀ w, I.digit w α₀ = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val)) : False := by
  have hkind : ∀ j, DigitKind I.obs G.b G.a G.i₀ (fun w => I.digit w j) := fun j => by
    by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, _, hm5, _, hmb, hm⟩ := G.hJw j hj
      exact .seed m hm5 hmb hm
    by_cases hj0 : j = α₀
    · subst hj0; exact .seedXorObs h0
    obtain ⟨S, hSc, hSP, hF⟩ := G.pair hα₀ hj (Ne.symm hj0) fun S hSc hSP hF =>
      I.hobs.xor_obs_not_forced (by omega) (fun p hp => (hSP p hp).1) G.ha5 h0 hF
    exact .zeroOnTrue S hSc hSP hF
  exact G.hgate1 (pred_of_pointwise
      (DigitKind.boolBin_small G.ha5 G.hab (hkind G.j₁) (hkind G.j₂) G.isXorG) G.hrg_val)
    fun j _ => (hkind j).small G.ha5 G.hab

lemma r1_gate
    (hrg_a : ∀ w, I.tr w (.gate G.r_g) = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val))
    (hcl : ∀ j ∉ guessInIndices I.c, SmallPinnedAtom I.obs G.b (fun w => I.digit w j)) : False :=
  G.hgate1 (PinnedAtom.seedXorObs G.ha5 G.hab G.i₀ hrg_a).small hcl

lemma oneInJ
    (hrg_a : ∀ w, I.tr w (.gate G.r_g) = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val))
    {u v : Fin (digitWidth I.rs)} (hu : u ∈ guessInIndices I.c) (hv : v ∉ guessInIndices I.c)
    (huv : ∀ w, boolBin G.isXorG (I.digit w u) (I.digit w v) =
      (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val)) : False := by
  obtain ⟨m, _, hm5, _, hmb, hm⟩ := G.hJw u hu
  cases his : G.isXorG
  · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {G.a, m} G.i₀
      (Finset.card_le_two.trans (by decide)) (highPair_ge G.ha5 hm5)
    have hw := huv w
    rw [his, boolBin_false, hm w, hlow G.a (by simp), hlow m (by simp), hi₀1,
      Bool.false_and] at hw
    exact Bool.noConfusion hw
  · have hv_eq : ∀ w : u64, I.digit w v = (boolBin true (w.getLsbD m.val) (w.getLsbD G.a.val) ^^
        (true && (I.obs w).getLsbD G.i₀.val)) := fun w => by
      have hw := huv w; rw [his, boolBin_true, hm w] at hw
      rw [boolBin_true, Bool.true_and, Bool.xor_assoc, ← hw]
      exact (bool_xor_cancel_left _ _).symm
    refine G.r1_gate hrg_a fun j hj => ?_
    by_cases hjv : j = v
    · subst hjv; exact (PinnedAtom.seed2 hm5 hmb G.ha5 G.hab true true G.i₀ hv_eq).small
    obtain ⟨S, hSc, hSP, hF⟩ := G.pair hv hj (Ne.symm hjv) fun S hSc hSP hF => by
      obtain ⟨w, hw, hm1, ha1, hi⟩ := I.hobs.exists_pins_two_obs_true (by omega)
        (fun p hp => (hSP p hp).1) hm5 G.ha5 G.i₀
      have hd := hF w hw
      rw [hv_eq w, hm1, ha1, hi] at hd
      exact Bool.noConfusion hd
    exact ⟨S, hSc.trans (by norm_num), hSP, PinnedAtom.zero hF⟩

lemma finish_gate
    (hrg_a : ∀ w, I.tr w (.gate G.r_g) = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val))
    {S₁ : Finset (Fin 64)} (hS₁c : S₁.card ≤ 1) (hS₁P : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ G.a ∧ p ≠ G.b)
    {e₁ o : Fin (digitWidth I.rs)} (ho : o ∉ guessInIndices I.c)
    (hF₁ : ∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) → I.digit w e₁ = false)
    (ho_eq : ∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) →
      I.digit w o = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val)) : False := by
  have hS₁b : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ G.b := fun p hp => ⟨(hS₁P p hp).1, (hS₁P p hp).2.2⟩
  refine G.r1_gate hrg_a fun j hj => ?_
  by_cases hje : j = e₁
  · subst hje; exact ⟨S₁, hS₁c.trans (by norm_num), hS₁b, PinnedAtom.zero hF₁⟩
  by_cases hjo : j = o
  · subst hjo
    exact ⟨S₁, hS₁c.trans (by norm_num), hS₁b, {G.a}, true, true, G.i₀, by simp,
      by simpa using ⟨G.ha5, G.hab⟩, fun w hw hY => by
        show I.digit w _ = _
        rw [ho_eq w hw, hY G.a (Finset.mem_singleton_self G.a), Bool.true_and]⟩
  obtain ⟨S, hSc, hSP, hF⟩ := G.pair ho hj (Ne.symm hjo) fun S hSc hSP hF => by
    obtain ⟨w, hw, ha1, hi⟩ := I.hobs.exists_pins_one_obs_false (S := S₁ ∪ S)
      (by have := Finset.card_union_le S₁ S; omega) (fun p hp => by
        rcases Finset.mem_union.mp hp with hp | hp
        exacts [(hS₁P p hp).1, (hSP p hp).1]) G.ha5 G.i₀
    have h' := ho_eq w fun p hp => hw p (Finset.mem_union_left _ hp)
    rw [hF w fun p hp => hw p (Finset.mem_union_right _ hp), ha1, hi] at h'
    exact Bool.noConfusion h'
  exact ⟨S, hSc.trans (by norm_num), hSP, PinnedAtom.zero hF⟩

lemma kill_gate
    (hrg_a : ∀ w, I.tr w (.gate G.r_g) = (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val)) :
    False := by
  have hrg0 : ∀ w : u64, boolBin G.isXorG (I.digit w G.j₁) (I.digit w G.j₂) =
      (w.getLsbD G.a.val ^^ (I.obs w).getLsbD G.i₀.val) := fun w => by
    rw [← G.hrg_val w, hrg_a w]
  by_cases h1 : G.j₁ ∈ guessInIndices I.c <;> by_cases h2 : G.j₂ ∈ guessInIndices I.c
  · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := G.hJw G.j₁ h1
    obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := G.hJw G.j₂ h2
    obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {G.a, m₁, m₂} G.i₀
      (by have := Finset.card_insert_le G.a {m₁, m₂}; have := Finset.card_le_two (a := m₁) (b := m₂); omega)
      ((Finset.forall_mem_insert _ _ _).mpr ⟨G.ha5, highPair_ge hm₁5 hm₂5⟩)
    have hw := hrg0 w
    rw [hm₁ w, hm₂ w, hlow G.a (by simp), hlow m₁ (by simp), hlow m₂ (by simp), hi₀1] at hw
    revert hw; cases G.isXorG <;> decide
  · exact G.oneInJ hrg_a h1 h2 hrg0
  · exact G.oneInJ hrg_a h2 h1 fun w => by rw [boolBin_comm, hrg0 w]
  by_cases hj12 : G.j₁ = G.j₂
  · rw [← hj12] at hrg0
    cases his : G.isXorG
    · exact G.kill_digit h1 fun w => by
        have hw := hrg0 w; rwa [his, boolBin_false, Bool.and_self] at hw
    · exact affine1_ne_highBit I.hobs G.i₀ G.a false G.ha5 fun w => by
        have hw := hrg0 w; rw [his, boolBin_true, Bool.xor_self] at hw
        rw [Bool.xor_false]
        exact bool_false_eq_xor _ _ hw
  obtain ⟨S₁, hS₁c, hS₁P, e₁, he₁, hF₁⟩ := G.copies.pair_forcing G.hle h1 h2 hj12
  cases his : G.isXorG
  · obtain ⟨w, hw, ha1, hi⟩ := I.hobs.exists_pins_one_obs_false (by omega)
      (fun p hp => (hS₁P p hp).1) G.ha5 G.i₀
    have hd := hF₁ w hw
    have h' := hrg0 w
    rw [his, boolBin_false, ha1, hi] at h'
    rcases he₁ with rfl | rfl
    · rw [hd, Bool.false_and] at h'; exact Bool.noConfusion h'
    · rw [hd, Bool.and_false] at h'; exact Bool.noConfusion h'
  · rcases he₁ with rfl | rfl
    · exact G.finish_gate hrg_a hS₁c hS₁P h2 hF₁ fun w hw => by
        have h' := hrg0 w; rwa [his, boolBin_true, hF₁ w hw, Bool.false_xor] at h'
    · exact G.finish_gate hrg_a hS₁c hS₁P h1 hF₁ fun w hw => by
        have h' := hrg0 w; rwa [his, boolBin_true, hF₁ w hw, Bool.xor_false] at h'

lemma kill : False := by
  cases G.first with
  | digit α₀ hα₀ h0 => exact G.kill_digit hα₀ h0
  | gate hq => exact G.kill_gate hq

end GuessGateInner

lemma oneSlack_guessGate_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hGg1 : (gatesOf I.c .guess).card = 1) : False := by
  have hobsSub5 := h.obs_sub
  have hcount := h.obs_add_mix
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card hobsSub5
  have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
  have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
  have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
  have hGc0 : (gatesOf I.c .const).card = 0 := by omega
  have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
  have hobsEq5 : outputsOf I.c .obs = lowBits 5 :=
    Finset.eq_of_subset_of_card_le hobsSub5 (by rw [hSo5, card_lowBits (n := 5) (by decide)])
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    le_of_hasGuess I.c hobsEq5
  obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
  have hr_g_uniq : ∀ q ∈ gatesOf I.c .guess, q = r_g := fun q hq =>
    Finset.card_le_one.mp (le_of_eq hGg1) q hq r_g hr_g
  have hneMix : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (by omega)
  let r₀ := (gatesOf I.c .mix).min' hneMix
  have hmin := (gatesOf I.c .mix).isLeast_min' hneMix
  have hmix_onto : ∀ r ∈ gatesOf I.c .mix, ∃ x, I.c.outputs x = .gate r := fun r hr =>
    exists_output_of_mix_gate I.c hinj (by omega) hr
  obtain ⟨a, hoa⟩ := hmix_onto r₀ hmin.1
  have ha5 : 5 ≤ a.val := hge5 a (by rw [hoa, mem_gatesOf.mp hmin.1])
  obtain ⟨r₁, hr₁M, hne01⟩ := Finset.exists_mem_ne (by omega : 1 < (gatesOf I.c .mix).card) r₀
  obtain ⟨b, hob⟩ := hmix_onto r₁ hr₁M
  have hb5 : 5 ≤ b.val := hge5 b (by rw [hob, mem_gatesOf.mp hr₁M])
  have hab : a ≠ b := fun h' => hne01 (Wire.gate.inj (hoa.symm.trans (h' ▸ hob))).symm
  have hGmix_pair : gatesOf I.c .mix = {r₀, r₁} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
      (by rw [Finset.card_pair hne01.symm, hGm2])).symm
  obtain ⟨Gg⟩ := binGate_of_nonconst I.c r_g (by simp [mem_gatesOf.mp hr_g])
  have ⟨hglO, hgrO⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
  have hgChild : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r_g) → (wireClass I.c u).hasObs = false →
      ∃ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) := fun u hult huO => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [wireClass_castAdd] at huO; cases huO
    · exact ⟨j, rfl⟩
    · cases hkg : (wireClass I.c (.gate k)).hasGuess
      · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr (WireClass.ext huO hkg))
          (Finset.notMem_empty k)
      · exact absurd (hr_g_uniq k (mem_gatesOf.mpr (WireClass.ext huO hkg)) ▸ hult k rfl) (lt_irrefl _)
  obtain ⟨j₁, hj₁⟩ := hgChild Gg.lhs Gg.lhs_lt hglO
  obtain ⟨j₂, hj₂⟩ := hgChild Gg.rhs Gg.rhs_lt hgrO
  have hrg_val : ∀ w : u64, I.tr w (.gate r_g) =
      boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) := fun w => by
    rw [InvCircuit.tr, Gg.trace_eq, hj₁, hj₂, ← InvCircuit.tr, ← InvCircuit.tr,
      I.tr_guess, I.tr_guess]
  obtain ⟨⟨isXor₀, uObs₀, uGuess₀, _, _, _, htr₀⟩, huObs₀, huGuess₀⟩ :=
    earliestMixGate_inputs I.c hmin
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 64, uObs₀ = .input (Fin.castAdd _ i₀) := by
    rcases wire_cases uObs₀ with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨p, rfl⟩
    · rw [wireClass_natAdd] at huObs₀; simp at huObs₀
    · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr huObs₀) (Finset.notMem_empty k)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.tr w uGuess₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, hi₀, ← InvCircuit.tr, I.tr_obs]
  have h_isXor₀ : isXor₀ = true := by
    cases isXor₀
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha5 (fun w => I.tr w uGuess₀) fun w => (hg0 w).symm).elim
    · rfl
  subst h_isXor₀
  have huG0_eq : ∀ w : u64, I.tr w uGuess₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
    fun w => by
      have hw := hg0 w; rw [boolBin_true] at hw
      rw [hw]; exact bool_xor_solve _ _
  obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
  have hg1 : ∀ w : u64, w.getLsbD b.val =
      boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (G₁.trace_eq (I.env w))
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmg, hm⟩ := I.coveredDigit_copies_seed hj
    exact ⟨m, hmS, hge5 m (by rw [mem_outputsOf.mp hmS]), hmg hoa, hmg hob, hm⟩
  have hwire1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₁) →
      (∃ p : Fin 64, u = .input (Fin.castAdd _ p)) ∨
      (∃ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j)) ∨
      u = .gate r₀ ∨ u = .gate r_g := fun u hult => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · cases hqc : wireClass I.c (.gate q) with
      | mk ho hg =>
        cases ho <;> cases hg
        · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
        · exact Or.inr (Or.inr (Or.inr (congrArg Wire.gate (hr_g_uniq q (mem_gatesOf.mpr hqc)))))
        · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
        · rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr hqc) with rfl | hq1
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
  have hgate1 : SmallPinnedAtom I.obs b (fun w => I.tr w (.gate r_g)) →
      (∀ j ∉ guessInIndices I.c, SmallPinnedAtom I.obs b (fun w => I.digit w j)) → False := by
    intro hrg hcl
    have hin : ∀ x : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, x = .gate k → k < r₁) →
        SmallPinnedAtom I.obs b (fun w => I.tr w x) := fun x hult => by
      rcases hwire1 x hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
      · exact (PinnedAtom.obsBit p fun w => I.tr_obs w p).small
      · rw [show (fun w => I.tr w (.input (Fin.natAdd 64 j))) = fun w => I.digit w j from
          funext fun w => I.tr_guess w j]
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw j hj
          exact (PinnedAtom.seedBit hm5 hmb hm).small
        · exact hcl j hj
      · exact (PinnedAtom.seedBit ha5 hab (I.tr_gate_of_output hoa)).small
      · exact hrg
    exact pinnedGate_ne_highBit I.hobs hb5 (hin G₁.lhs G₁.lhs_lt) (hin G₁.rhs G₁.rhs_lt)
      G₁.isXor hg1
  have first : GuessGateFirst I r_g a i₀ := by
    rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀in⟩ | ⟨q, hq⟩
    · have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
      rw [hp, wireClass_castAdd] at hwc; simp at hwc
    · have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
        fun w => by have hw := huG0_eq w; rwa [hα₀in, I.tr_guess] at hw
      refine .digit α₀ (fun hmem => ?_) h0
      obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hmem
      exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
        have hw := h0 w; rw [hm w] at hw
        rw [boolBin_true, hw]; exact (bool_xor_cancel_right _ _).symm
    · have hqg : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
      exact .gate fun w => by rw [← hqg, ← hq, huG0_eq w]
  let ctx : GuessGateSnap I :=
    { h, hM57, r_g, hr_g_uniq, isXorG := Gg.isXor, j₁, j₂, hrg_val, a, b, ha5, hb5, hab,
      haM := hoa ▸ mem_gatesOf.mp hmin.1, hbM := hob ▸ mem_gatesOf.mp hr₁M,
      i₀, hge5, hJw, hgate1, first }
  by_cases hrg_out : ∃ m_g ∈ outputsOf I.c .guess, I.c.outputs m_g = .gate r_g
  · obtain ⟨m_g, hm_gS, hmg⟩ := hrg_out
    exact ctx.kill_out hm_gS hmg
  · push Not at hrg_out
    exact GuessGateInner.kill { ctx with hrg_out }

def missingDigit (I : InvCircuit) (d : u64 → Bool) : Prop :=
  ∃ j ∉ guessInIndices I.c, ∀ w, d w = I.digit w j

def forcedDigit (I : InvCircuit) (d : u64 → Bool) : Prop :=
  ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
    ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false

lemma missingDigit_pair (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1))
    {d d' : u64 → Bool} (hd : missingDigit I d) (hd' : missingDigit I d') :
    (∀ w, d w = d' w) ∨ forcedDigit I d ∨ forcedDigit I d' := by
  obtain ⟨j, hj, hdj⟩ := hd
  obtain ⟨j', hj', hdj'⟩ := hd'
  by_cases hjj : j = j'
  · subst hjj; exact Or.inl fun w => (hdj w).trans (hdj' w).symm
  obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing (by rw [← pow_succ']; exact hle) hj hj' hjj
  rcases he with rfl | rfl
  · exact Or.inr (Or.inl ⟨S, hS, hSc, fun w hw => (hdj w).trans (hF w hw)⟩)
  · exact Or.inr (Or.inr ⟨S, hS, hSc, fun w hw => (hdj' w).trans (hF w hw)⟩)

structure Obs5Snap (I : EvenParityInv) where
  h : EvenOneSlack I.toInvCircuit
  hM57 : (outputsOf I.c .guess).card = 57
  hSo5 : (outputsOf I.c .obs).card = 5
  hGg0 : (gatesOf I.c .guess).card = 0
  P : Fin 64
  Q : Fin 64
  rP : Fin I.c.size
  rQ : Fin I.c.size
  hPQ : P ≠ Q
  hoP : I.c.outputs P = .gate rP
  hoQ : I.c.outputs Q = .gate rQ
  hPmix : wireClass I.c (.gate rP) = .mix
  hQmix : wireClass I.c (.gate rQ) = .mix
  hrPQ : rP < rQ

inductive Obs5Pair {I : EvenParityInv} (ctx : Obs5Snap I) : Fin 64 → Fin 64 → Prop
  | pq : Obs5Pair ctx ctx.P ctx.Q
  | qp : Obs5Pair ctx ctx.Q ctx.P

lemma Obs5Pair.swap {I : EvenParityInv} {ctx : Obs5Snap I} {b c : Fin 64}
    (hbc : Obs5Pair ctx b c) : Obs5Pair ctx c b := by
  cases hbc
  exacts [.qp, .pq]

lemma Obs5Pair.left {I : EvenParityInv} {ctx : Obs5Snap I} {b c : Fin 64}
    (hbc : Obs5Pair ctx b c) : b = ctx.P ∨ b = ctx.Q := by
  cases hbc
  exacts [.inl rfl, .inr rfl]

inductive Obs5Class {I : EvenParityInv} (ctx : Obs5Snap I) (u : Wire (64 + digitWidth I.rs) I.c.size) :
    Prop
  | base : BaseAtom I.obs ctx.P ctx.Q (fun w => I.tr w u) → Obs5Class ctx u
  | missing : missingDigit I.toInvCircuit (fun w => I.tr w u) → Obs5Class ctx u
  | gateP : u = .gate ctx.rP → Obs5Class ctx u
  | gateQ : u = .gate ctx.rQ → Obs5Class ctx u
  | extra (k : Fin I.c.size) : k ≠ ctx.rP → k ≠ ctx.rQ → u = .gate k → Obs5Class ctx u

lemma Obs5Snap.hge5 {I : EvenParityInv} (ctx : Obs5Snap I) :
    ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
  le_of_hasGuess I.c
    (Finset.eq_of_subset_of_card_le ctx.h.obs_sub (by rw [ctx.hSo5, card_lowBits (n := 5) (by decide)]))

lemma Obs5Snap.hP5 {I : EvenParityInv} (ctx : Obs5Snap I) : 5 ≤ ctx.P.val :=
  ctx.hge5 ctx.P (by rw [ctx.hoP, ctx.hPmix])

lemma Obs5Snap.hQ5 {I : EvenParityInv} (ctx : Obs5Snap I) : 5 ≤ ctx.Q.val :=
  ctx.hge5 ctx.Q (by rw [ctx.hoQ, ctx.hQmix])

lemma Obs5Snap.hle {I : EvenParityInv} (ctx : Obs5Snap I) :
    I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1) := by
  rw [card_guessInIndices I.c I.outputs_injective ctx.hGg0]; exact ctx.h.prod_le

lemma Obs5Snap.hJw {I : EvenParityInv} (ctx : Obs5Snap I) :
    ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ ctx.P ∧ m ≠ ctx.Q ∧
      ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j hj => by
  obtain ⟨m, hmS, hmg, hm⟩ := I.coveredDigit_copies_seed hj
  exact ⟨m, ctx.hge5 m (by rw [mem_outputsOf.mp hmS]), hmg ctx.hoP, hmg ctx.hoQ, hm⟩

lemma Obs5Snap.hwire {I : EvenParityInv} (ctx : Obs5Snap I)
    (u : Wire (64 + digitWidth I.rs) I.c.size) : Obs5Class ctx u := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact .base (.obsBit p fun w => I.tr_obs w p)
  · by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, hm5, hmP, hmQ, hm⟩ := ctx.hJw j hj
      exact .base (.seed m hm5 hmP hmQ fun w => by rw [I.tr_guess, hm w])
    · exact .missing ⟨j, hj, fun w => I.tr_guess w j⟩
  · by_cases hkP : k = ctx.rP
    · exact .gateP (congrArg Wire.gate hkP)
    by_cases hkQ : k = ctx.rQ
    · exact .gateQ (congrArg Wire.gate hkQ)
    · exact .extra k hkP hkQ rfl

lemma Obs5Snap.hextra {I : EvenParityInv} (ctx : Obs5Snap I) :
    ∀ k k' : Fin I.c.size, k ≠ ctx.rP → k ≠ ctx.rQ → k' ≠ ctx.rP → k' ≠ ctx.rQ → k = k' := by
  intro k k' hkP hkQ hk'P hk'Q
  by_contra hkk
  have h4 : ({ctx.rP, ctx.rQ, k, k'} : Finset (Fin I.c.size)).card = 4 := by
    simp [ctx.hrPQ.ne, hkP.symm, hk'P.symm, hkQ.symm, hk'Q.symm, hkk]
  have hle4 := Finset.card_le_univ ({ctx.rP, ctx.rQ, k, k'} : Finset (Fin I.c.size))
  have hsize := I.hsize
  rw [h4, Fintype.card_fin] at hle4
  omega

lemma Obs5Snap.hobsGate {I : EvenParityInv} (ctx : Obs5Snap I)
    (k : Fin I.c.size) (hkobs : wireClass I.c (.gate k) = .obs) :
    ∃ (isX : Bool) (p q : Fin 64), ∀ w, I.tr w (.gate k) =
      boolBin isX ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) := by
  have hkP : k ≠ ctx.rP := fun h' => by rw [h', ctx.hPmix] at hkobs; cases hkobs
  have hkQ : k ≠ ctx.rQ := fun h' => by rw [h', ctx.hQmix] at hkobs; cases hkobs
  obtain ⟨Gk⟩ := binGate_of_nonconst I.c k (by simp [hkobs])
  have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess Gk.wireClass_eq.symm).trans (by rw [hkobs]))
  have hleaf : ∀ v : Wire (64 + digitWidth I.rs) I.c.size, (∀ j, v = .gate j → j < k) →
      (wireClass I.c v).hasGuess = false → ∃ i : Fin 64, v = .input (Fin.castAdd _ i) :=
    fun v hvlt hv => (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
      have hne : ∀ r, wireClass I.c (.gate r) = .mix → j ≠ r := fun r hr h' => by
        have := hjG; rw [h'] at this
        rcases Finset.mem_union.mp this with h'' | h'' <;> rw [mem_gatesOf.mp h''] at hr <;> cases hr
      exact lt_irrefl _ (ctx.hextra j k (hne _ ctx.hPmix) (hne _ ctx.hQmix) hkP hkQ ▸ hvlt j hj)
  obtain ⟨i₁, hi₁⟩ := hleaf Gk.lhs Gk.lhs_lt hl
  obtain ⟨i₂, hi₂⟩ := hleaf Gk.rhs Gk.rhs_lt hr
  refine ⟨Gk.isXor, i₁, i₂, fun w => (Gk.trace_eq (I.env w)).trans ?_⟩
  rw [hi₁, hi₂]
  exact congrArg₂ (boolBin Gk.isXor) (I.tr_obs w i₁) (I.tr_obs w i₂)

lemma Obs5Snap.hpins {I : EvenParityInv} (ctx : Obs5Snap I)
    {b c : Fin 64} (hbc : Obs5Pair ctx b c) :
    5 ≤ b.val ∧ ∀ x ∈ insert c (outputsOf I.c .guess), 5 ≤ x.val ∧ x ≠ b := by
  have hsub : ∀ x ∈ outputsOf I.c .guess, 5 ≤ x.val ∧ x ≠ ctx.P ∧ x ≠ ctx.Q := fun x hx => by
    have hxg := mem_outputsOf.mp hx
    refine ⟨ctx.hge5 x (by rw [hxg]), fun h' => ?_, fun h' => ?_⟩
    · rw [h', ctx.hoP, ctx.hPmix] at hxg; cases hxg
    · rw [h', ctx.hoQ, ctx.hQmix] at hxg; cases hxg
  cases hbc
  · refine ⟨ctx.hP5, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [⟨ctx.hQ5, ctx.hPQ.symm⟩, ⟨(hsub x hx).1, (hsub x hx).2.1⟩]
  · refine ⟨ctx.hQ5, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [⟨ctx.hP5, ctx.hPQ⟩, ⟨(hsub x hx).1, (hsub x hx).2.2⟩]

lemma Obs5Snap.hforced {I : EvenParityInv} (ctx : Obs5Snap I)
    {b c : Fin 64} {d : u64 → Bool} (hbc : Obs5Pair ctx b c)
    (hd : forcedDigit I.toInvCircuit d) : PinnedAtom I.obs ∅ b d := by
  obtain ⟨S, hS, hSc, hS0⟩ := hd
  exact ⟨S, false, false, 0, by omega,
    fun x hx => (ctx.hpins hbc).2 x (Finset.mem_insert_of_mem (hS hx)),
    fun w _ hw => by rw [hS0 w hw]; rfl⟩

inductive Obs5Leaf (I : EvenParityInv) (P Q : Fin 64) (α f : u64 → Bool) : Prop
  | leaf : OutLeaf I.obs P Q α f → Obs5Leaf I P Q α f
  | forced : forcedDigit I.toInvCircuit f → Obs5Leaf I P Q α f

inductive Obs5Wire (I : EvenParityInv) (P Q : Fin 64) (α X f : u64 → Bool) : Prop
  | leaf : Obs5Leaf I P Q α f → Obs5Wire I P Q α X f
  | extra : (∀ w, f w = X w) → Obs5Wire I P Q α X f

inductive Obs5Extra (I : EvenParityInv) (P Q : Fin 64) (α : u64 → Bool) (isXL : Bool)
    (p q : Fin 64) (X : u64 → Bool) : Prop
  | lhs : (∀ w, X w = boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) →
      Obs5Extra I P Q α isXL p q X
  | const (c : Bool) : p = q → isXL = false → (∀ w, X w = c) → Obs5Extra I P Q α isXL p q X
  | obsGate (isX : Bool) (p' q' : Fin 64) : p = q → isXL = false →
      (∀ w, X w = boolBin isX ((I.obs w).getLsbD p'.val) ((I.obs w).getLsbD q'.val)) →
      Obs5Extra I P Q α isXL p q X
  | mix (isXN : Bool) (a b : u64 → Bool) : p = q → isXL = false → Obs5Leaf I P Q α a →
      Obs5Leaf I P Q α b → (∀ w, X w = boolBin isXN (a w) (b w)) → Obs5Extra I P Q α isXL p q X

lemma oneSlack_obs5_outputFirst {I : EvenParityInv} (ctx : Obs5Snap I)
    (G₀ : BinGate I.c.program ctx.rP) (hG₀l : wireClass I.c G₀.lhs = .obs)
    {j₀ : Fin (digitWidth I.rs)}
    (hg₀ : ∀ w, I.tr w (.gate ctx.rP) = boolBin G₀.isXor (I.tr w G₀.lhs) (I.digit w j₀))
    (hδ₀ : missingDigit I.toInvCircuit (fun w => I.digit w j₀) ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧
      m₀ ≠ ctx.P ∧ m₀ ≠ ctx.Q ∧ ∀ w, I.digit w j₀ = w.getLsbD m₀.val) : False := by
  have hobs := I.hobs
  obtain ⟨GQ⟩ := binGate_of_nonconst I.c ctx.rQ (by simp [ctx.hQmix])
  have hgQ : ∀ w : u64, w.getLsbD ctx.Q.val =
      boolBin GQ.isXor (I.tr w GQ.lhs) (I.tr w GQ.rhs) := fun w =>
    (I.tr_gate_of_output ctx.hoQ w).symm.trans (GQ.trace_eq (I.env w))
  have hsmall : ∀ {T : Finset (Fin 64)} {u : u64 → Bool},
      T ⊆ insert ctx.P (outputsOf I.c .guess) → T.card ≤ 2 →
      PinnedAtom I.obs T ctx.Q u → SmallPinnedAtom I.obs ctx.Q u := fun hT hTc hu =>
    ⟨_, hTc, fun x hx => (ctx.hpins (.qp)).2 x (hT hx), hu⟩
  have hkillObs : ∀ {b c : Fin 64} {T : Finset (Fin 64)},
      Obs5Pair ctx b c →
      T ⊆ insert c (outputsOf I.c .guess) → T.card ≤ 8 → ∀ (i j : Fin 64) (G : Bool → Bool → Bool),
      (∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
        w.getLsbD b.val = G ((I.obs w).getLsbD i.val) ((I.obs w).getLsbD j.val)) → False :=
    fun hbc hT hTc i j G heq => pinnedObsFn_ne_highBit hobs (ctx.hpins hbc).1
      (fun h' => ((ctx.hpins hbc).2 _ (hT h')).2 rfl) (fun x hx => ((ctx.hpins hbc).2 x (hT hx)).1)
      hTc i j G heq
  have hkillT : ∀ {T : Finset (Fin 64)}, T ⊆ insert ctx.P (outputsOf I.c .guess) → T.card ≤ 4 →
      ∀ {f g : u64 → Bool}, PinnedAtom I.obs T ctx.Q f → PinnedAtom I.obs T ctx.Q g →
      ∀ isX : Bool, (∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
        w.getLsbD ctx.Q.val = boolBin isX (f w) (g w)) → False :=
    fun hT hTc _ _ hf hg isX heq => pinnedAtom_bin_ne_highBit hobs ctx.hQ5
      (fun h' => ((ctx.hpins (.qp)).2 _ (hT h')).2 rfl)
      (fun x hx => ((ctx.hpins (.qp)).2 x (hT hx)).1) hTc hf hg isX heq
  obtain ⟨isXL, p, q, hLe, hLX⟩ : ∃ (isXL : Bool) (p q : Fin 64),
      (∀ w, I.tr w G₀.lhs = boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) ∧
      ((p = q ∧ isXL = false) ∨ ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ G₀.lhs = .gate k) := by
    rcases wire_cases_guessFree (u := G₀.lhs) (by rw [hG₀l]) with ⟨p, hp⟩ | ⟨k, hk, _⟩
    · exact ⟨false, p, p, fun w => by rw [hp, I.tr_obs, boolBin_false, Bool.and_self],
        Or.inl ⟨rfl, rfl⟩⟩
    · have hkobs : wireClass I.c (.gate k) = .obs := hk ▸ hG₀l
      obtain ⟨isX, p, q, hpq⟩ := ctx.hobsGate k hkobs
      exact ⟨isX, p, q, fun w => by rw [hk, hpq w],
        Or.inr ⟨k, (fun h' => by rw [h', ctx.hPmix] at hkobs; cases hkobs),
          (fun h' => by rw [h', ctx.hQmix] at hkobs; cases hkobs), hk⟩⟩
  have hP0 : ∀ w : u64, w.getLsbD ctx.P.val = boolBin G₀.isXor
      (boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) (I.digit w j₀) :=
    fun w => by rw [← I.tr_gate_of_output ctx.hoP w, hg₀ w, hLe w]
  obtain ⟨hX0, hD0⟩ := outputFirst_pin hobs ctx.hP5 isXL G₀.isXor (missingDigit I.toInvCircuit)
    (hδ₀.imp_right fun ⟨m, hm5, hmP, _, hm⟩ => ⟨m, hm5, hmP, hm⟩) hP0
  by_cases hF0 : forcedDigit I.toInvCircuit (fun w => I.digit w j₀)
  · obtain ⟨S, hS, hSc, hS0⟩ := hF0
    exact hkillObs (.pq) (hS.trans (Finset.subset_insert _ _)) (by omega) p q
      (boolBin isXL) fun w hw => by
        rw [hP0 w, hX0, boolBin_true, show I.digit w j₀ = false from hS0 w hw, Bool.xor_false]
  obtain ⟨α, hαD, hαF, hPeq⟩ : ∃ α : u64 → Bool, missingDigit I.toInvCircuit α ∧
      ¬forcedDigit I.toInvCircuit α ∧ ∀ w : u64, w.getLsbD ctx.P.val =
        (boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) ^^ α w) :=
    ⟨_, hD0, hF0, fun w => by rw [hP0 w, hX0, boolBin_true]⟩
  have hmiss : ∀ d, missingDigit I.toInvCircuit d →
      (∀ w, d w = α w) ∨ forcedDigit I.toInvCircuit d := fun d hd =>
    (missingDigit_pair I.toInvCircuit ctx.hle hd hαD).imp_right fun h' => h'.resolve_right hαF
  have hcls : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rQ) →
      Obs5Leaf I ctx.P ctx.Q α (fun w => I.tr w u) ∨
        ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ k < ctx.rQ ∧ u = .gate k := by
    intro u hult
    rcases ctx.hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
    · exact .inl (.leaf (.base hu))
    · rcases hmiss _ hu with hu | hu
      · exact .inl (.leaf (.digit hu))
      · exact .inl (.forced hu)
    · exact .inl (.leaf (.seedP (I.tr_gate_of_output ctx.hoP)))
    · exact absurd (hult ctx.rQ rfl) (lt_irrefl _)
    · exact .inr ⟨k, hkP, hkQ, hult k rfl, rfl⟩
  obtain ⟨X, hX, hin⟩ : ∃ X : u64 → Bool, Obs5Extra I ctx.P ctx.Q α isXL p q X ∧
      ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rQ) →
        Obs5Wire I ctx.P ctx.Q α X (fun w => I.tr w u) := by
    by_cases hex : ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ k < ctx.rQ
    swap
    · refine ⟨_, .lhs fun _ => rfl, fun u hult => ?_⟩
      rcases hcls u hult with hu | ⟨k, hkP, hkQ, hklt, _⟩
      · exact .leaf hu
      · exact absurd ⟨k, hkP, hkQ, hklt⟩ hex
    obtain ⟨kX, hkXP, hkXQ, hkXlt⟩ := hex
    refine ⟨fun w => I.tr w (.gate kX), ?_, fun u hult => ?_⟩
    · rcases hLX with ⟨rfl, rfl⟩ | ⟨k, hkP, hkQ, hk⟩
      swap
      · exact .lhs fun w => by rw [← hLe w, hk, ctx.hextra k kX hkP hkQ hkXP hkXQ]
      cases hc : wireClass I.c (.gate kX) with
      | mk ho hg =>
        cases ho <;> cases hg
        · exact .const (I.tr 0#64 (.gate kX)) rfl rfl fun w =>
            trace_const_of_empty_support I.c _ hc (I.env w) (I.env 0#64)
        · exact absurd (Finset.card_eq_zero.mp ctx.hGg0 ▸ mem_gatesOf.mpr hc) (Finset.notMem_empty kX)
        · obtain ⟨isX, p', q', hpq⟩ := ctx.hobsGate kX hc
          exact .obsGate isX p' q' rfl rfl hpq
        · obtain ⟨GN⟩ := binGate_of_nonconst I.c kX (by rw [hc]; intro h'; cases h')
          have hinN : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < kX) →
              Obs5Leaf I ctx.P ctx.Q α (fun w => I.tr w u) := by
            intro u hult
            rcases hcls u fun k hk => lt_trans (hult k hk) hkXlt with hu | ⟨k, hkP, hkQ, -, rfl⟩
            · exact hu
            · exact absurd (ctx.hextra k kX hkP hkQ hkXP hkXQ ▸ hult k rfl) (lt_irrefl _)
          exact .mix GN.isXor _ _ rfl rfl (hinN _ GN.lhs_lt) (hinN _ GN.rhs_lt)
            fun w => GN.trace_eq (I.env w)
    · rcases hcls u hult with hu | ⟨k, hkP, hkQ, _, rfl⟩
      · exact .leaf hu
      · exact .extra fun w => by rw [ctx.hextra k kX hkP hkQ hkXP hkXQ]
  have hunit : p = q → isXL = false → ∀ {a : u64 → Bool}, Obs5Leaf I ctx.P ctx.Q α a →
      ∃ T ⊆ outputsOf I.c .guess, T.card ≤ 1 ∧ PinnedAtom I.obs T ctx.Q a := by
    rintro rfl rfl a ((ha | ha | ha) | ⟨S, hS, hSc, hS0⟩)
    · exact ⟨∅, Finset.empty_subset _, by simp, ha.pinned (Or.inr rfl) ∅⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, .seedXorObs ctx.hP5 ctx.hPQ p fun w => ?_⟩
      rw [ha w, hPeq w, boolBin_false, Bool.and_self]
      exact bool_xor_solve _ _
    · exact ⟨∅, Finset.empty_subset _, by simp, .seedBit ctx.hP5 ctx.hPQ ha⟩
    · exact ⟨S, hS, hSc, .zero hS0⟩
  have hPsmall : SmallPinnedAtom I.obs ctx.Q (fun w => w.getLsbD ctx.P.val) :=
    (PinnedAtom.seedBit ctx.hP5 ctx.hPQ fun _ => rfl).small
  have hforcedQ : ∀ {d g : u64 → Bool}, forcedDigit I.toInvCircuit d →
      Obs5Wire I ctx.P ctx.Q α X g → ∀ isX : Bool,
      (∀ w, w.getLsbD ctx.Q.val = boolBin isX (d w) (g w)) → False := by
    intro d g hd hg isX heq
    have hdS := (ctx.hforced (.qp) hd).small
    obtain ⟨S, hS, hSc, hS0⟩ := hd
    have hS' : S ⊆ insert ctx.P (outputsOf I.c .guess) := hS.trans (Finset.subset_insert _ _)
    have hQg := forcedGate_eq hS0 isX heq
    rcases hg with ((hg | hg | hg) | hg) | hg
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (hg.pinned (Or.inr rfl) ∅).small isX heq
    · refine hkillObs (.qp) (Finset.insert_subset_insert ctx.P hS)
        ((Finset.card_insert_le _ _).trans (by omega)) p q (fun x y => !boolBin isXL x y)
        fun w hw => ?_
      have h' := hPeq w
      rw [hw ctx.P (Finset.mem_insert_self ctx.P S)] at h'
      rw [hQg w fun x hx => hw x (Finset.mem_insert_of_mem hx), hg w]
      exact (by decide : ∀ a l : Bool, true = (l ^^ a) → a = !l) _ _ h'
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (pred_of_pointwise hPsmall hg) isX heq
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (ctx.hforced (.qp) hg).small isX heq
    rcases hX with hXL | ⟨c, rfl, rfl, hc⟩ | ⟨isX', p', q', rfl, rfl, hXo⟩ |
      ⟨isXN, a, b, rfl, rfl, ha, hb, hXe⟩
    · exact hkillObs (.qp) hS' (by omega) p q (boolBin isXL) fun w hw => by
        rw [hQg w hw, hg w, hXL w]
    · exact hkillObs (.qp) hS' (by omega) p p (fun _ _ => c) fun w hw => by
        rw [hQg w hw, hg w, hc w]
    · exact hkillObs (.qp) hS' (by omega) p' q' (boolBin isX') fun w hw => by
        rw [hQg w hw, hg w, hXo w]
    · obtain ⟨Ta, hTa, hTac, hua⟩ := hunit rfl rfl ha
      obtain ⟨Tb, hTb, hTbc, hub⟩ := hunit rfl rfl hb
      have hsubT : ∀ {x}, x ∈ S ∨ x ∈ Ta ∨ x ∈ Tb → x ∈ S ∪ Ta ∪ Tb := fun hx => by
        simp [Finset.mem_union] at hx ⊢; tauto
      refine hkillT
        ((Finset.union_subset (Finset.union_subset hS hTa) hTb).trans (Finset.subset_insert _ _))
        (by have := Finset.card_union_le (S ∪ Ta) Tb; have := Finset.card_union_le S Ta; omega)
        (hua.mono fun x hx => hsubT (Or.inr (Or.inl hx)))
        (hub.mono fun x hx => hsubT (Or.inr (Or.inr hx))) isXN fun w hw => ?_
      rw [hQg w fun x hx => hw x (hsubT (Or.inl hx)), hg w, hXe w]
  have hnf : ∀ {u : u64 → Bool}, Obs5Wire I ctx.P ctx.Q α X u → ¬forcedDigit I.toInvCircuit u →
      OutWire I.obs ctx.P ctx.Q α X u := by
    rintro u ((hu | hu) | hu) hnu
    exacts [.leaf hu, absurd hu hnu, .extra hu]
  have hf := hin _ GQ.lhs_lt
  have hg := hin _ GQ.rhs_lt
  by_cases hfF : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.lhs)
  · exact hforcedQ (g := fun w => I.tr w GQ.rhs) hfF hg GQ.isXor hgQ
  by_cases hgF : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.rhs)
  · exact hforcedQ (g := fun w => I.tr w GQ.lhs) hgF hf GQ.isXor fun w => by rw [hgQ w, boolBin_comm]
  refine outputFirst_narrow_impossible hobs ctx.hP5 ctx.hQ5 ctx.hPQ isXL GQ.isXor hPeq ?_
    (hnf hf hfF) (hnf hg hgF) hgQ
  rcases hX with hXL | ⟨c, rfl, rfl, hc⟩ | ⟨isX', p', q', rfl, rfl, hXo⟩ |
    ⟨isXN, a, b, rfl, rfl, ha, hb, hXe⟩
  · exact .lhs hXL
  · exact .shape rfl rfl (.const c hc)
  · exact .shape rfl rfl (pred_of_pointwise (.obs1 (Obs1.of_boolBin isX' p' q')) hXo)
  have hXkill : ∀ {a' b' : u64 → Bool} (isX' : Bool), forcedDigit I.toInvCircuit a' →
      Obs5Leaf I ctx.P ctx.Q α b' → (∀ w, X w = boolBin isX' (b' w) (a' w)) → False := by
    rintro a' b' isX' ⟨Sa, hSa, hSac, hSa0⟩ hb' hXe'
    obtain ⟨Tb, hTb, hTbc, hub⟩ := hunit rfl rfl hb'
    have hXs : SmallPinnedAtom I.obs ctx.Q X := hsmall
      ((Finset.union_subset hSa hTb).trans (Finset.subset_insert _ _))
      ((Finset.card_union_le _ _).trans (by omega))
      (.bin_zero (fun w hw => hSa0 w fun x hx => hw x (Finset.subset_union_left hx))
        (hub.mono Finset.subset_union_right) isX' hXe')
    have hαs : SmallPinnedAtom I.obs ctx.Q α := by
      obtain ⟨T', hT', hT'c, hT⟩ := hunit rfl rfl (.leaf (.digit fun _ => rfl))
      exact hsmall (hT'.trans (Finset.subset_insert _ _)) (by omega) hT
    have hu : ∀ {u : u64 → Bool}, OutWire I.obs ctx.P ctx.Q α X u →
        SmallPinnedAtom I.obs ctx.Q u := fun hu =>
      hu.elim (fun _ hx => (hx.pinned (Or.inr rfl) ∅).small) hαs hPsmall hXs
    exact pinnedGate_ne_highBit hobs ctx.hQ5 (hu (hnf hf hfF)) (hu (hnf hg hgF)) GQ.isXor hgQ
  have hnfL : ∀ {u : u64 → Bool}, Obs5Leaf I ctx.P ctx.Q α u → ¬forcedDigit I.toInvCircuit u →
      OutLeaf I.obs ctx.P ctx.Q α u := by
    rintro u (hu | hu) hnu
    exacts [hu, absurd hu hnu]
  by_cases haF : forcedDigit I.toInvCircuit a
  · exact (hXkill isXN haF hb fun w => by rw [hXe w, boolBin_comm]).elim
  by_cases hbF : forcedDigit I.toInvCircuit b
  · exact (hXkill isXN hbF ha hXe).elim
  exact .mix isXN a b rfl rfl (hnfL ha haF) (hnfL hb hbF) hXe

lemma oneSlack_obs5_mixFirst {I : EvenParityInv} (ctx : Obs5Snap I)
    {r₀ : Fin I.c.size} (hr₀lt : r₀ < ctx.rP)
    (G₀ : BinGate I.c.program r₀) (hG₀l : wireClass I.c G₀.lhs = .obs)
    {j₀ : Fin (digitWidth I.rs)}
    (hg₀ : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor (I.tr w G₀.lhs) (I.digit w j₀))
    (hδ₀ : missingDigit I.toInvCircuit (fun w => I.digit w j₀) ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧
      m₀ ≠ ctx.P ∧ m₀ ≠ ctx.Q ∧ ∀ w, I.digit w j₀ = w.getLsbD m₀.val) : False := by
  have hobs := I.hobs
  obtain ⟨GP⟩ := binGate_of_nonconst I.c ctx.rP (by simp [ctx.hPmix])
  obtain ⟨GQ⟩ := binGate_of_nonconst I.c ctx.rQ (by simp [ctx.hQmix])
  have hgP : ∀ w : u64, w.getLsbD ctx.P.val =
      boolBin GP.isXor (I.tr w GP.lhs) (I.tr w GP.rhs) := fun w =>
    (I.tr_gate_of_output ctx.hoP w).symm.trans (GP.trace_eq (I.env w))
  have hgQ : ∀ w : u64, w.getLsbD ctx.Q.val =
      boolBin GQ.isXor (I.tr w GQ.lhs) (I.tr w GQ.rhs) := fun w =>
    (I.tr_gate_of_output ctx.hoQ w).symm.trans (GQ.trace_eq (I.env w))
  have hr₀Q : r₀ ≠ ctx.rQ := (lt_trans hr₀lt ctx.hrPQ).ne
  have hone : ∀ k, k ≠ ctx.rP → k ≠ ctx.rQ → k = r₀ :=
    fun k hkP hkQ => ctx.hextra k r₀ hkP hkQ hr₀lt.ne hr₀Q
  obtain ⟨i, hi⟩ : ∃ i : Fin 64, G₀.lhs = .input (Fin.castAdd _ i) := by
    rcases wire_cases_guessFree (u := G₀.lhs) (by rw [hG₀l]) with ⟨p, hp⟩ | ⟨k, hk, _⟩
    · exact ⟨p, hp⟩
    · exfalso
      have hkobs : wireClass I.c (.gate k) = .obs := hk ▸ hG₀l
      have hk0 : k = r₀ := hone k (fun h' => by rw [h', ctx.hPmix] at hkobs; cases hkobs)
        (fun h' => by rw [h', ctx.hQmix] at hkobs; cases hkobs)
      exact lt_irrefl _ (hk0 ▸ G₀.lhs_lt k hk)
  have hN : ∀ w, I.tr w (.gate r₀) =
      boolBin G₀.isXor ((I.obs w).getLsbD i.val) (I.digit w j₀) := fun w => by
    rw [hg₀ w, hi, I.tr_obs]
  have hkillT : ∀ {b c : Fin 64} {T : Finset (Fin 64)},
      Obs5Pair ctx b c →
      T ⊆ insert c (outputsOf I.c .guess) → T.card ≤ 4 → ∀ {f g : u64 → Bool},
      PinnedAtom I.obs T b f → PinnedAtom I.obs T b g → ∀ isX : Bool,
      (∀ w : u64, (∀ x ∈ T, w.getLsbD x.val = true) →
        w.getLsbD b.val = boolBin isX (f w) (g w)) → False :=
    fun hbc hT hTc _ _ hf hg isX heq => pinnedAtom_bin_ne_highBit hobs (ctx.hpins hbc).1
      (fun h' => ((ctx.hpins hbc).2 _ (hT h')).2 rfl)
      (fun x hx => ((ctx.hpins hbc).2 x (hT hx)).1) hTc hf hg isX heq
  obtain ⟨α, hmiss⟩ : ∃ α : u64 → Bool, ∀ d, missingDigit I.toInvCircuit d →
      (∀ w, d w = α w) ∨ forcedDigit I.toInvCircuit d := by
    by_cases hε : ∃ ε, missingDigit I.toInvCircuit ε ∧ ¬forcedDigit I.toInvCircuit ε
    · obtain ⟨ε, hεD, hεF⟩ := hε
      exact ⟨ε, fun d hd =>
        (missingDigit_pair I.toInvCircuit ctx.hle hd hεD).imp_right fun h' => h'.resolve_right hεF⟩
    · push Not at hε; exact ⟨fun _ => false, fun d hd => Or.inr (hε d hd)⟩
  have hinP' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rP) →
      BaseAtom I.obs ctx.P ctx.Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
        (∀ w, I.tr w u = I.tr w (.gate r₀)) ∨ forcedDigit I.toInvCircuit (fun w => I.tr w u) := by
    intro u hult
    rcases ctx.hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
    · exact Or.inl hu
    · rcases hmiss _ hu with hu | hu
      exacts [Or.inr (Or.inl hu), Or.inr (Or.inr (Or.inr hu))]
    · exact absurd (hult ctx.rP rfl) (lt_irrefl _)
    · exact absurd (lt_trans (hult ctx.rQ rfl) ctx.hrPQ) (lt_irrefl _)
    · exact Or.inr (Or.inr (Or.inl fun w => by rw [hone k hkP hkQ]))
  have hinQ' : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rQ) →
      BaseAtom I.obs ctx.P ctx.Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
        (∀ w, I.tr w u = I.tr w (.gate r₀)) ∨ forcedDigit I.toInvCircuit (fun w => I.tr w u) ∨
        ∀ w, I.tr w u = w.getLsbD ctx.P.val := by
    intro u hult
    rcases ctx.hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
    · exact Or.inl hu
    · rcases hmiss _ hu with hu | hu
      exacts [Or.inr (Or.inl hu), Or.inr (Or.inr (Or.inr (Or.inl hu)))]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (I.tr_gate_of_output ctx.hoP))))
    · exact absurd (hult ctx.rQ rfl) (lt_irrefl _)
    · exact Or.inr (Or.inr (Or.inl fun w => by rw [hone k hkP hkQ]))
  have hU : ∀ {x : u64 → Bool}, (BaseAtom I.obs ctx.P ctx.Q x ∨ forcedDigit I.toInvCircuit x) →
      ∀ {b c : Fin 64}, Obs5Pair ctx b c → PinnedAtom I.obs ∅ b x := by
    rintro x (hx | hx) b c hbc
    · exact hx.pinned hbc.left ∅
    · exact ctx.hforced hbc hx
  have hclass : ∀ {b c : Fin 64} {T : Finset (Fin 64)} {x : u64 → Bool},
      Obs5Pair ctx b c → PinnedAtom I.obs T b α →
      PinnedAtom I.obs T b (fun w => I.tr w (.gate r₀)) →
      (BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨ (∀ w, x w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit x ∨ ∀ w, x w = w.getLsbD c.val) →
      PinnedAtom I.obs T b x := by
    rintro b c T x hbc hα hN' (hx | hx | hx | hx | hx)
    · exact (hU (Or.inl hx) hbc).mono (Finset.empty_subset _)
    · exact pred_of_pointwise hα hx
    · exact pred_of_pointwise hN' hx
    · exact (hU (Or.inr hx) hbc).mono (Finset.empty_subset _)
    · have hc := (ctx.hpins hbc).2 c (Finset.mem_insert_self _ _)
      exact .seedBit hc.1 hc.2 hx
  have hliftP : ∀ {x : u64 → Bool}, (BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨
      (∀ w, x w = I.tr w (.gate r₀)) ∨ forcedDigit I.toInvCircuit x) →
      BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨ (∀ w, x w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit x ∨ ∀ w, x w = w.getLsbD ctx.Q.val :=
    fun hx => hx.imp_right (Or.imp_right (Or.imp_right Or.inl))
  by_cases hNα : ∀ w, I.digit w j₀ = α w
  swap
  · have hNU : ∀ {b c : Fin 64}, Obs5Pair ctx b c →
        PinnedAtom I.obs ∅ b (fun w => I.tr w (.gate r₀)) := by
      intro b c hbc
      rcases hδ₀ with hd | ⟨m₀, hm5, hmP, hmQ, hm⟩
      · rcases hmiss _ hd with hd | ⟨S, hS, hSc, hS0⟩
        · exact absurd hd hNα
        · refine ⟨S, false, G₀.isXor, i, by omega,
            fun x hx => (ctx.hpins hbc).2 x (Finset.mem_insert_of_mem (hS hx)), fun w _ hw => ?_⟩
          show I.tr w (.gate r₀) = _
          rw [hN w, show I.digit w j₀ = false from hS0 w hw]
          cases G₀.isXor <;> cases (I.obs w).getLsbD i.val <;> rfl
      · refine .obs_bin_seed hm5 ?_ i G₀.isXor fun w => by rw [hN w, hm w]
        cases hbc <;> assumption
    have hinPU : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rP) →
        (∀ {b c : Fin 64}, Obs5Pair ctx b c →
          PinnedAtom I.obs ∅ b (fun w => I.tr w u)) ∨ ∀ w, I.tr w u = α w := by
      intro u hult
      rcases hinP' u hult with hu | hu | hu | hu
      · exact Or.inl fun hbc => hU (Or.inl hu) hbc
      · exact Or.inr hu
      · exact Or.inl fun hbc => pred_of_pointwise (hNU hbc) hu
      · exact Or.inl fun hbc => hU (Or.inr hu) hbc
    have hαQ : PinnedAtom I.obs (insert ctx.P ∅) ctx.Q α := by
      rcases hinPU _ GP.lhs_lt with hu | hu <;> rcases hinPU _ GP.rhs_lt with hv | hv
      · exact (pinnedGate_ne_highBit hobs ctx.hP5 (hu (.pq)).small
          (hv (.pq)).small GP.isXor hgP).elim
      · exact pinnedAtom_solve hobs ctx.hP5 (by simp) (by simp) (hu (.qp)) GP.isXor
          fun w _ => by rw [hgP w, hv w, boolBin_comm]
      · exact pinnedAtom_solve hobs ctx.hP5 (by simp) (by simp) (hv (.qp)) GP.isXor
          fun w _ => by rw [hgP w, hu w]
      · cases hX : GP.isXor
        · exact .seedBit ctx.hP5 ctx.hPQ fun w => by
            have h' := hgP w
            rw [hX, hu w, hv w, boolBin_false, Bool.and_self] at h'
            exact h'.symm
        · exact (not_const_highBit ctx.P false fun w => by
            rw [hgP w, hX, hu w, hv w, boolBin_true, Bool.xor_self]).elim
    have hQin := fun u (hult : ∀ k, u = .gate k → k < ctx.rQ) => hclass (.qp) hαQ
      ((hNU (.qp)).mono (Finset.empty_subset _)) (hinQ' u hult)
    exact hkillT (.qp) (Finset.insert_subset_insert ctx.P (Finset.empty_subset _))
      (by simp) (hQin _ GQ.lhs_lt) (hQin _ GQ.rhs_lt) GQ.isXor fun w _ => hgQ w
  have hNα' : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor ((I.obs w).getLsbD i.val) (α w) :=
    fun w => by rw [hN w, hNα w]
  have hsolve : ∀ {b c : Fin 64} {S : Finset (Fin 64)} {v : u64 → Bool},
      Obs5Pair ctx b c → S ⊆ outputsOf I.c .guess → S.card ≤ 1 →
      ((∀ w, v w = α w) ∨ ∀ w, v w = I.tr w (.gate r₀)) →
      (∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = true) → w.getLsbD c.val = v w) →
      PinnedAtom I.obs (insert c S) b α ∧
        PinnedAtom I.obs (insert c S) b (fun w => I.tr w (.gate r₀)) := by
    intro b c S v hbc hS hSc hv hcv
    have hpin : ∀ {w : u64}, (∀ x ∈ insert c S, w.getLsbD x.val = true) →
        (∀ x ∈ S, w.getLsbD x.val = true) ∧ w.getLsbD c.val = true := fun hw =>
      ⟨fun x hx => hw x (Finset.mem_insert_of_mem hx), hw c (Finset.mem_insert_self c S)⟩
    rcases hv with hv | hv
    · have hα1 : ∀ w : u64, (∀ x ∈ insert c S, w.getLsbD x.val = true) → α w = true :=
        fun w hw => by rw [← hv w, ← hcv w (hpin hw).1, (hpin hw).2]
      exact ⟨.of_fn i (fun _ => true) hα1,
        .of_fn i (fun x => boolBin G₀.isXor x true) fun w hw => by rw [hNα' w, hα1 w hw]⟩
    cases hX : G₀.isXor
    · exfalso
      obtain ⟨w, hw, hi0⟩ := hobs.highBits_one_obs_false (insert c S) i
        ((Finset.card_insert_le _ _).trans (by omega))
        fun x hx => ((ctx.hpins hbc).2 x (Finset.insert_subset_insert c hS hx)).1
      have h' := hcv w (hpin hw).1
      rw [(hpin hw).2, hv w, hNα' w, hX, hi0, boolBin_false, Bool.false_and] at h'
      exact Bool.noConfusion h'
    · have hα : ∀ w : u64, (∀ x ∈ insert c S, w.getLsbD x.val = true) →
          α w = !(I.obs w).getLsbD i.val := fun w hw => by
        have h' := hcv w (hpin hw).1
        rw [(hpin hw).2, hv w, hNα' w, hX, boolBin_true] at h'
        exact (by decide : ∀ x a : Bool, true = (x ^^ a) → a = !x) _ _ h'
      exact ⟨.of_fn i (fun x => !x) hα, .of_fn i (fun _ => true) fun w hw => by
        rw [hNα' w, hX, hα w hw, boolBin_true]
        simp⟩
  have hforcedIn : ∀ {b c : Fin 64} {d e : u64 → Bool},
      Obs5Pair ctx b c → forcedDigit I.toInvCircuit d →
      (BaseAtom I.obs ctx.P ctx.Q e ∨ (∀ w, e w = α w) ∨ (∀ w, e w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit e ∨ ∀ w, e w = w.getLsbD b.val) → ∀ isX : Bool,
      (∀ w, w.getLsbD c.val = boolBin isX (d w) (e w)) → ∀ {f g : u64 → Bool},
      (BaseAtom I.obs ctx.P ctx.Q f ∨ (∀ w, f w = α w) ∨ (∀ w, f w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit f ∨ ∀ w, f w = w.getLsbD c.val) →
      (BaseAtom I.obs ctx.P ctx.Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit g ∨ ∀ w, g w = w.getLsbD c.val) → ∀ isX' : Bool,
      (∀ w, w.getLsbD b.val = boolBin isX' (f w) (g w)) → False := by
    intro b c d e hbc hd he isX heq f g hf hg isX' heq'
    have hcb := hbc.swap
    have hdc := (ctx.hforced hcb hd).small
    obtain ⟨S, hS, hSc, hS0⟩ := hd
    have hce := forcedGate_eq hS0 isX heq
    have hkill : ∀ {v : u64 → Bool}, ((∀ w, v w = α w) ∨ ∀ w, v w = I.tr w (.gate r₀)) →
        (∀ w, e w = v w) → False := fun hv hev => by
      obtain ⟨hα, hN'⟩ := hsolve hbc hS hSc hv fun w hw => (hce w hw).trans (hev w)
      exact hkillT hbc (Finset.insert_subset_insert c hS)
        ((Finset.card_insert_le _ _).trans (by omega)) (hclass hbc hα hN' hf)
        (hclass hbc hα hN' hg) isX' fun w _ => heq' w
    rcases he with he | he | he | he | he
    · exact pinnedGate_ne_highBit hobs (ctx.hpins hcb).1 hdc (hU (Or.inl he) hcb).small isX heq
    · exact hkill (v := α) (Or.inl fun _ => rfl) he
    · exact hkill (v := fun w => I.tr w (.gate r₀)) (Or.inr fun _ => rfl) he
    · exact pinnedGate_ne_highBit hobs (ctx.hpins hcb).1 hdc (hU (Or.inr he) hcb).small isX heq
    · have hb := (ctx.hpins hcb).2 b (Finset.mem_insert_self _ _)
      exact pinnedGate_ne_highBit hobs (ctx.hpins hcb).1 hdc
        (PinnedAtom.seedBit hb.1 hb.2 he).small isX heq
  have hP1 := hinP' _ GP.lhs_lt
  have hP2 := hinP' _ GP.rhs_lt
  have hQ1 := hinQ' _ GQ.lhs_lt
  have hQ2 := hinQ' _ GQ.rhs_lt
  by_cases h1 : forcedDigit I.toInvCircuit (fun w => I.tr w GP.lhs)
  · exact hforcedIn (.qp) h1 (hliftP hP2) GP.isXor hgP hQ1 hQ2 GQ.isXor hgQ
  by_cases h2 : forcedDigit I.toInvCircuit (fun w => I.tr w GP.rhs)
  · exact hforcedIn (.qp) h2 (hliftP hP1) GP.isXor
      (fun w => by rw [hgP w, boolBin_comm]) hQ1 hQ2 GQ.isXor hgQ
  by_cases h3 : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.lhs)
  · exact hforcedIn (.pq) h3 hQ2 GQ.isXor hgQ (hliftP hP1) (hliftP hP2) GP.isXor hgP
  by_cases h4 : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.rhs)
  · exact hforcedIn (.pq) h4 hQ1 GQ.isXor (fun w => by rw [hgQ w, boolBin_comm])
      (hliftP hP1) (hliftP hP2) GP.isXor hgP
  have hstripP : ∀ {x : u64 → Bool}, (BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨
      (∀ w, x w = I.tr w (.gate r₀)) ∨ forcedDigit I.toInvCircuit x) →
      ¬forcedDigit I.toInvCircuit x →
      BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨ ∀ w, x w = I.tr w (.gate r₀) :=
    fun hx hxF => by
      rcases hx with hx | hx | hx | hx
      exacts [Or.inl hx, Or.inr (Or.inl hx), Or.inr (Or.inr hx), absurd hx hxF]
  have hstripQ : ∀ {x : u64 → Bool}, (BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨
      (∀ w, x w = I.tr w (.gate r₀)) ∨ forcedDigit I.toInvCircuit x ∨
        ∀ w, x w = w.getLsbD ctx.P.val) → ¬forcedDigit I.toInvCircuit x →
      BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨ (∀ w, x w = I.tr w (.gate r₀)) ∨
        ∀ w, x w = w.getLsbD ctx.P.val := fun hx hxF => by
    rcases hx with hx | hx | hx | hx | hx
    exacts [Or.inl hx, Or.inr (Or.inl hx), Or.inr (Or.inr (Or.inl hx)), absurd hx hxF,
      Or.inr (Or.inr (Or.inr hx))]
  exact mixFirst_narrow_impossible hobs ctx.hP5 ctx.hQ5 ctx.hPQ G₀.isXor GP.isXor GQ.isXor
    (Or.inl hNα) hN (hstripP hP1 h1) (hstripP hP2 h2) hgP (hstripQ hQ1 h3) (hstripQ hQ2 h4) hgQ

lemma oneSlack_obs5_ordered_impossible {I : EvenParityInv} (ctx : Obs5Snap I) : False := by
  obtain ⟨r₀, hmin⟩ : ∃ r₀, IsLeast (↑(gatesOf I.c .mix) : Set (Fin I.c.size)) r₀ :=
    ⟨_, (gatesOf I.c .mix).isLeast_min' ⟨ctx.rP, mem_gatesOf.mpr ctx.hPmix⟩⟩
  have hr₀P : r₀ ≤ ctx.rP := hmin.2 (mem_gatesOf.mpr ctx.hPmix)
  obtain ⟨G₀, hG₀l, hG₀r⟩ := earliestMixGate_inputs I.c hmin
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, G₀.rhs = .input (Fin.natAdd 64 j₀) := by
    rcases wire_cases G₀.rhs with ⟨p, hp⟩ | ⟨j, hj⟩ | ⟨k, hk⟩
    · rw [hp, wireClass_castAdd] at hG₀r; simp at hG₀r
    · exact ⟨j, hj⟩
    · exact absurd (Finset.card_eq_zero.mp ctx.hGg0 ▸ mem_gatesOf.mpr (hk ▸ hG₀r))
        (Finset.notMem_empty k)
  have hg₀ : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor (I.tr w G₀.lhs) (I.digit w j₀) :=
    fun w => (G₀.trace_eq (I.env w)).trans (by rw [hj₀]; exact congrArg _ (I.tr_guess w j₀))
  have hδ₀ : missingDigit I.toInvCircuit (fun w => I.digit w j₀) ∨ ∃ m₀ : Fin 64, 5 ≤ m₀.val ∧
      m₀ ≠ ctx.P ∧ m₀ ≠ ctx.Q ∧ ∀ w, I.digit w j₀ = w.getLsbD m₀.val := by
    by_cases hj : j₀ ∈ guessInIndices I.c
    · exact Or.inr (ctx.hJw j₀ hj)
    · exact Or.inl ⟨j₀, hj, fun _ => rfl⟩
  by_cases hr₀ : r₀ = ctx.rP
  · subst hr₀
    exact oneSlack_obs5_outputFirst ctx G₀ hG₀l hg₀ hδ₀
  · exact oneSlack_obs5_mixFirst ctx (lt_of_le_of_ne hr₀P hr₀) G₀ hG₀l hg₀ hδ₀

lemma oneSlack_obs5_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo5 : (outputsOf I.c .obs).card = 5)
    (hGg0 : (gatesOf I.c .guess).card = 0) : False := by
  have hcount := h.obs_add_mix
  obtain ⟨P, Q, hPQ, hPQeq⟩ := Finset.card_eq_two.mp (by omega : (outputsOf I.c .mix).card = 2)
  obtain ⟨rP, hrP, hoP⟩ := S_mix_output_is_gate I.c P
    (by rw [hPQeq]; exact Finset.mem_insert_self P _)
  obtain ⟨rQ, hrQ, hoQ⟩ := S_mix_output_is_gate I.c Q
    (by rw [hPQeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self Q))
  have hr : rP ≠ rQ := fun h' => hPQ (I.outputs_injective (by rw [hoP, hoQ, h']))
  rcases lt_or_gt_of_ne hr with hlt | hlt
  · exact oneSlack_obs5_ordered_impossible
      ⟨h, hM57, hSo5, hGg0, P, Q, rP, rQ, hPQ, hoP, hoQ, mem_gatesOf.mp hrP, mem_gatesOf.mp hrQ, hlt⟩
  · exact oneSlack_obs5_ordered_impossible
      ⟨h, hM57, hSo5, hGg0, Q, P, rQ, rP, hPQ.symm, hoQ, hoP, mem_gatesOf.mp hrQ, mem_gatesOf.mp hrP, hlt⟩

lemma oneSlack_impossible_even (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit) :
    False := by
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := I.toInvCircuit.card_outputs_classes
  have hcount := h.obs_add_mix
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hG := gate_classes_card I.c
  have hM57 : (outputsOf I.c .guess).card = 57 := by omega
  by_cases hSo4 : (outputsOf I.c .obs).card = 4
  · exact oneSlack_obs4_impossible I h hM57 hSo4
  · by_cases hGg1 : (gatesOf I.c .guess).card = 1
    · exact oneSlack_guessGate_impossible I h hM57 hGg1
    · exact oneSlack_obs5_impossible I h hM57 (by omega) (by omega)

public theorem evenParity_3_2pow58_impossible
    (obs : u64 → u64) (hobs : EvenParityObsProps obs) :
    ¬ DecorationSeedTheoremFor obs 3 (2 ^ 58) := by
  intro hdec
  obtain ⟨I₀, rfl, hsize, hle⟩ := InvCircuit.exists_of_decoder hdec
  let I : EvenParityInv := ⟨I₀, hobs, hsize, hle⟩
  rcases classify_circuit_even I with h | h | h
  · exact covered_impossible_even I h
  · exact oneSlack_impossible_even I h
  · exact twoSlack_impossible I h

public theorem example_1_1 : ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
  evenParity_3_2pow58_impossible (decorationObs 1 1) decorationSeed11_empirical_props
