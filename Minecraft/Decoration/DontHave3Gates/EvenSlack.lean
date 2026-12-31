module

public import Minecraft.Decoration.DontHave3Gates.EvenCovered
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

open Cslib.Circuits

/-!
# Even-Parity 1-Slack (`EvenOneSlack`) and 2-Slack (`TwoSlack`) Impossibility

This module completes the even-parity impossibility proof (`evenParity_3_2pow58_impossible` and
`example_1_1`) by ruling out the two positive-slack regimes:

1. **`TwoSlack`** (`twoSlack_impossible`): 56 guess outputs, `outputsOf .obs = lowBits 5`, and all
   3 gates are mixed outputs. The first two gates pin two non-covered digits `α₀, α₁`; three-way
   mixed-radix forcing (`InvCircuit.three_forcing`) forces any third non-covered digit to vanish
   under `≤ 2` true seed pins, collapsing the third gate to `linTerm_bin_ne_highBit`.
2. **`EvenOneSlack`** (`oneSlack_impossible_even`): 57 guess outputs and `obs + mix = 7`, split into:
   - `oneSlack_obs4_impossible`: 4 observation outputs and 3 mixed outputs (`lateGate_one_free_digit_impossible`).
   - `oneSlack_guessGate_impossible`: 5 observation outputs, 1 guess gate, 2 mixed outputs.
   - `oneSlack_obs5_impossible`: 5 observation outputs, 0 guess gates, 2 mixed outputs `P < Q`,
     split cleanly into `oneSlack_obs5_outputFirst` (`r₀ = rP`) and `oneSlack_obs5_mixFirst` (`r₀ < rP`).
-/

/-! ### 2-Slack Regime -/

private lemma twoSlack_impossible (I : EvenParityInv) (h : TwoSlack I.toInvCircuit) : False := by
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
  have hge5 : ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
    le_of_hasGuess I.c hobsSet
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  let r₂ : Fin I.c.size := ⟨2, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r =>
    exists_output_of_mix_gate I.c hinj (by omega) (hGmix ▸ Finset.mem_univ r)
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  obtain ⟨c, hoc⟩ := honto r₂
  have ha : 5 ≤ a.val := hge5 a (by rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)])
  have hb : 5 ≤ b.val := hge5 b (by rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)])
  have hc : 5 ≤ c.val := hge5 c (by rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hab : a ≠ b := fun h' => by
    subst h'; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  have hac : a ≠ c := fun h' => by
    subst h'; rw [hoa] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₀, r₂] at this
  have hbc : b ≠ c := fun h' => by
    subst h'; rw [hob] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₁, r₂] at this
  have hM56 : (outputsOf I.c .guess).card = 56 := by
    have hsum' := I.toInvCircuit.card_outputs_classes
    have hobs5 : (outputsOf I.c .obs).card = 5 := by
      rw [hobsSet]; exact card_lowBits (n := 5) (by decide)
    omega
  have hJcard : (guessInIndices I.c).card = 56 := by
    rw [card_guessInIndices I.c hinj hGguess, hM56]
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, hge5 m (by rw [mem_outputsOf.mp hmS]),
      (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo),
      (fun h' => by rw [h', hoc] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hObsXorGuess : ∀ {x : Fin 64}, 5 ≤ x.val → ∀ {i : Fin 64} {j : Fin (digitWidth I.rs)},
      (∀ w : u64, w.getLsbD x.val = ((I.obs w).getLsbD i.val ^^ I.digit w j)) →
      j ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w j = (w.getLsbD x.val ^^ (I.obs w).getLsbD i.val) := by
    intro x hx i j hval
    have hxor : ∀ o d : Bool, d = ((o ^^ d) ^^ o) := by decide
    refine ⟨fun hj => ?_, fun w => by rw [hval w]; exact hxor _ _⟩
    obtain ⟨m, _, hm5, _, _, _, hm⟩ := hJw j hj
    exact I.hobs.obs_bin_seedBit_impossible hx hm5 true fun w => by rw [hval w, hm w]; rfl
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  have h_gate0_isXor : isXor₀ = true := by
    cases isXor₀
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha (fun w => I.digit w α₀) fun w => (hg0 w).symm).elim
    · rfl
  subst h_gate0_isXor
  obtain ⟨hα₀, h0⟩ := hObsXorGuess ha hg0
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg1 : ∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (htr₁ (I.env w))
  have hα₁_ex : ∃ α₁ : Fin (digitWidth I.rs), α₁ ∉ guessInIndices I.c ∧ α₁ ≠ α₀ ∧
      ((∃ i₁ : Fin 64, ∀ w, I.digit w α₁ = (w.getLsbD b.val ^^ (I.obs w).getLsbD i₁.val)) ∨
        (∀ w, I.digit w α₁ = (w.getLsbD a.val ^^ w.getLsbD b.val))) := by
    cases hshape₁ with
    | gateGate =>
      exact (highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa]).elim
    | gateObs i =>
      exact (I.hobs.obs_bin_seedBit_impossible hb ha isXor₁ fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]).elim
    | gateGuess j =>
      have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) := fun w => by
        rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
      by_cases hj : j ∈ guessInIndices I.c
      · obtain ⟨m, _, _, _, hmb, _, hmw⟩ := hJw j hj
        exact (highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hmw]).elim
      cases isXor₁
      · exact (highBit_ne_bit_and hab (fun w => I.digit w j) hv).elim
      · by_cases hj0 : j = α₀
        · subst hj0
          exact (affine1_ne_highBit I.hobs i₀ b false hb fun w => by
            have hw := hv w; rw [boolBin_true, h0 w] at hw
            rw [hw, Bool.xor_false]
            exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y)) = y) _ _).elim
        · exact ⟨j, hj, hj0, Or.inr fun w => by
            have hw := hv w; rw [boolBin_true] at hw
            rw [hw]; exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _⟩
    | obsGuess i j =>
      cases isXor₁
      · exact (I.hobs.obs_and_ne_highBit i b hb (fun w => I.digit w j) fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
      · obtain ⟨hj, h1⟩ := hObsXorGuess hb fun w => by
          simpa [boolBin_true, I.tr_obs, I.tr_guess] using hg1 w
        by_cases hj0 : j = α₀
        · subst hj0
          have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
          exact (I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha hb hab fun w =>
            hxor _ _ _ _ ((h0 w).symm.trans (h1 w))).elim
        · exact ⟨j, hj, hj0, Or.inl ⟨i, h1⟩⟩
  obtain ⟨α₁, hα₁, hα₁₀, hα₁_spec⟩ := hα₁_ex
  have hLin_of_known : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size),
      (∀ k, u = .gate k → k < r₂) →
      (∀ j : Fin (digitWidth I.rs), u = .input (Fin.natAdd 64 j) →
        j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁) →
      LinTerm I.obs c (fun w => I.tr w u) := fun u hult hjok => by
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact .obsBit p fun w => I.tr_obs w p
    · rcases hjok j rfl with hj | rfl | rfl
      · obtain ⟨m, _, hm5, _, _, hmc, hm⟩ := hJw j hj
        exact .seed hm5 hmc fun w => by rw [I.tr_guess, hm w]
      · exact .seed1XorObs a i₀ ha hac fun w => by rw [I.tr_guess, h0 w]
      · rcases hα₁_spec with ⟨i₁, h1⟩ | h1
        · exact .seed1XorObs b i₁ hb hbc fun w => by rw [I.tr_guess, h1 w]
        · exact LinTerm.seedZero₂ ha hb hac hbc fun w h1' h2' => by
            rw [I.tr_guess, h1 w, h1', h2', Bool.xor_false]
    · have hqlt : q.val < 2 := hult q rfl
      rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
      · exact .seed ha hac fun w => by rw [show q = r₀ from Fin.ext hq0, I.tr_gate_of_output hoa w]
      · exact .seed hb hbc fun w => by rw [show q = r₁ from Fin.ext hq1, I.tr_gate_of_output hob w]
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hval2 : ∀ w : u64, w.getLsbD c.val =
      boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
    (I.tr_gate_of_output hoc w).symm.trans (G₂.trace_eq (I.env w))
  have hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card := by
    rw [hJcard]; rw [hM56] at hprod; exact hprod.trans (by norm_num)
  have hpin : ∀ S ⊆ outputsOf I.c .guess, ∀ p ∈ S, 5 ≤ p.val ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c := by
    intro S hS p hp
    have hpS := mem_outputsOf.mp (hS hp)
    refine ⟨hge5 p (by rw [hpS]), ?_, ?_, ?_⟩ <;> rintro rfl
    · rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)] at hpS; simp at hpS
    · rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at hpS; simp at hpS
    · rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)] at hpS; simp at hpS
  have hα₀_free : ∀ S ⊆ outputsOf I.c .guess, S.card ≤ 2 →
      ¬ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₀ = false := by
    intro S hS hSc H
    obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a S) i₀
      ((Finset.card_insert_le a S).trans (by omega))
      ((Finset.forall_mem_insert _ _ _).mpr ⟨ha, fun p hp => (hpin S hS p hp).1⟩)
    have hd := H w fun p hp => hw p (Finset.mem_insert_of_mem hp)
    rw [h0 w, hw a (Finset.mem_insert_self a S), hi] at hd
    exact Bool.noConfusion hd
  have hα₁_free : ∀ S ⊆ outputsOf I.c .guess, S.card ≤ 2 →
      ¬ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₁ = false := by
    intro S hS hSc H
    rcases hα₁_spec with ⟨i₁, h1⟩ | h1
    · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert b S) i₁
        ((Finset.card_insert_le b S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hb, fun p hp => (hpin S hS p hp).1⟩)
      have hd := H w fun p hp => hw p (Finset.mem_insert_of_mem hp)
      rw [h1 w, hw b (Finset.mem_insert_self b S), hi] at hd
      exact Bool.noConfusion hd
    · have hd := H (pinSeed (insert a S)) fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp)
      rw [h1, pinSeed_mem (Finset.mem_insert_self a S), pinSeed_not_mem (by
        rw [Finset.mem_insert, not_or]
        exact ⟨Ne.symm hab, fun hbS => (hpin S hS b hbS).2.2.1 rfl⟩)] at hd
      exact Bool.noConfusion hd
  have hforce : ∀ γ ∉ guessInIndices I.c, γ ≠ α₀ → γ ≠ α₁ → ∃ S ⊆ outputsOf I.c .guess,
      S.card ≤ 2 ∧ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false := by
    intro γ hγ hγ₀ hγ₁
    obtain ⟨S, hS, hSc, e, he, hF⟩ :=
      I.three_forcing hle hα₀ hα₁ hγ hα₁₀.symm (Ne.symm hγ₀) (Ne.symm hγ₁)
    rcases he with rfl | rfl | rfl
    · exact (hα₀_free S hS hSc hF).elim
    · exact (hα₁_free S hS hSc hF).elim
    · exact ⟨S, hS, hSc, hF⟩
  have hkill_fresh : ∀ (u : Wire (64 + digitWidth I.rs) I.c.size) (α₂ : Fin (digitWidth I.rs)),
      (∀ k, u = .gate k → k < r₂) → α₂ ∉ guessInIndices I.c → α₂ ≠ α₀ → α₂ ≠ α₁ →
      (∀ w, w.getLsbD c.val = boolBin G₂.isXor (I.tr w u) (I.digit w α₂)) → False := by
    intro u α₂ hult hα₂ hα₂₀ hα₂₁ heq
    obtain ⟨S, hS, hSc, hF⟩ := hforce α₂ hα₂ hα₂₀ hα₂₁
    have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => (hpin S hS p hp).1
    have hcS : c ∉ S := fun hcS => (hpin S hS c hcS).2.2.2 rfl
    have hpins : ∀ T : Finset (Fin 64), ∀ p ∈ S, (pinSeed (T ∪ S)).getLsbD p.val = true :=
      fun T p hp => pinSeed_mem (Finset.mem_union_right T hp)
    let wc : u64 := pinSeed ({c} ∪ S)
    have hwc_c : wc.getLsbD c.val = true := pinSeed_mem (by simp)
    have hwc_off : ∀ x : Fin 64, x ≠ c → x ∉ S → wc.getLsbD x.val = false := fun x hxc hxS =>
      pinSeed_not_mem (by simp [hxc, hxS])
    have hcopy := forcedDigit_copy G₂.isXor hF heq
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨w, hw, hp⟩ := I.hobs.highBits_one_obs_false (insert c S) p
        ((Finset.card_insert_le c S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hc, hSh⟩)
      have h' := hcopy w fun x hx => hw x (Finset.mem_insert_of_mem hx)
      rw [I.tr_obs, hw c (Finset.mem_insert_self c S), hp] at h'
      exact Bool.noConfusion h'
    · simp only [I.tr_guess] at hcopy
      by_cases hj : j ∈ guessInIndices I.c
      · obtain ⟨m, _, _, _, _, hmc, hm⟩ := hJw j hj
        have h' := hcopy (pinSeed ({m} ∪ S)) (hpins {m})
        rw [hm, pinSeed_mem (p := m) (by simp), pinSeed_not_mem (p := c) (by simp [hmc.symm, hcS])] at h'
        exact Bool.noConfusion h'
      by_cases hj0 : j = α₀
      · subst hj0
        obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_true (insert c (insert a S)) i₀
          (by have := Finset.card_insert_le c (insert a S); have := Finset.card_insert_le a S; omega)
          ((Finset.forall_mem_insert _ _ _).mpr ⟨hc, (Finset.forall_mem_insert _ _ _).mpr ⟨ha, hSh⟩⟩)
        have h' := hcopy w fun x hx => hw x (by simp [hx])
        rw [h0 w, hw c (by simp), hw a (by simp), hi] at h'
        exact Bool.noConfusion h'
      by_cases hj1 : j = α₁
      · subst hj1
        rcases hα₁_spec with ⟨i₁, h1⟩ | h1
        · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_true (insert c (insert b S)) i₁
            (by have := Finset.card_insert_le c (insert b S); have := Finset.card_insert_le b S; omega)
            ((Finset.forall_mem_insert _ _ _).mpr ⟨hc, (Finset.forall_mem_insert _ _ _).mpr ⟨hb, hSh⟩⟩)
          have h' := hcopy w fun x hx => hw x (by simp [hx])
          rw [h1 w, hw c (by simp), hw b (by simp), hi] at h'
          exact Bool.noConfusion h'
        · have h' := hcopy wc (hpins {c})
          rw [h1, hwc_c, hwc_off a hac fun h' => (hpin S hS a h').2.1 rfl,
            hwc_off b hbc fun h' => (hpin S hS b h').2.2.1 rfl] at h'
          exact Bool.noConfusion h'
      · obtain ⟨S', -, -, hF'⟩ := hforce j hj hj0 hj1
        have h' := hcopy (pinSeed ({c} ∪ (S ∪ S'))) fun x hx => pinSeed_mem (by simp [hx])
        rw [hF' _ fun x hx => pinSeed_mem (by simp [hx]), pinSeed_mem (by simp)] at h'
        exact Bool.noConfusion h'
    · have h' := hcopy wc (hpins {c})
      have hqlt : q.val < 2 := hult q rfl
      rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
      · rw [show q = r₀ from Fin.ext hq0, I.tr_gate_of_output hoa, hwc_c,
          hwc_off a hac fun h' => (hpin S hS a h').2.1 rfl] at h'
        exact Bool.noConfusion h'
      · rw [show q = r₁ from Fin.ext hq1, I.tr_gate_of_output hob, hwc_c,
          hwc_off b hbc fun h' => (hpin S hS b h').2.2.1 rfl] at h'
        exact Bool.noConfusion h'
  by_cases hL : ∀ j : Fin (digitWidth I.rs), G₂.lhs = .input (Fin.natAdd 64 j) →
      j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁
  · by_cases hR : ∀ j : Fin (digitWidth I.rs), G₂.rhs = .input (Fin.natAdd 64 j) →
        j ∈ guessInIndices I.c ∨ j = α₀ ∨ j = α₁
    · exact linTerm_bin_ne_highBit I.hobs hc G₂.isXor
        (hLin_of_known G₂.lhs G₂.lhs_lt hL) (hLin_of_known G₂.rhs G₂.rhs_lt hR) hval2
    · push Not at hR
      obtain ⟨α₂, hRα₂, hα₂, hα₂₀, hα₂₁⟩ := hR
      exact hkill_fresh G₂.lhs α₂ G₂.lhs_lt hα₂ hα₂₀ hα₂₁ fun w => by
        simpa [hRα₂, I.tr_guess] using hval2 w
  · push Not at hL
    obtain ⟨α₂, hLα₂, hα₂, hα₂₀, hα₂₁⟩ := hL
    exact hkill_fresh G₂.rhs α₂ G₂.rhs_lt hα₂ hα₂₀ hα₂₁ fun w => by
      simpa [hLα₂, I.tr_guess, boolBin_comm] using hval2 w

/-! ### 1-Slack, 4 Observation Outputs -/

private def LateInput (I : InvCircuit) (c : Fin 64) (f : u64 → Bool) : Prop :=
  (∃ p : Fin 64, ∀ w, f w = (I.obs w).getLsbD p.val) ∨
  (∃ y : Fin 64, 5 ≤ y.val ∧ y ≠ c ∧ y ∉ outputsOf I.c .guess ∧ ∀ w, f w = w.getLsbD y.val) ∨
  (∃ j, ∀ w, f w = I.digit w j)

/-- In a 1-slack circuit where one non-covered digit `α` already equals `w[x] ^^ obs[i]`,
any late gate whose inputs come from `LateInput` cannot compute a high output bit `c`. -/
private lemma lateGate_one_free_digit_impossible (I : EvenParityInv)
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
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hGhigh m hmS, fun h => hcG (h ▸ hmS), hmS, I.digit_of_output hmo⟩
  have hLin : ∀ {f : u64 → Bool}, LateInput I.toInvCircuit c f →
      (¬ ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, f w = I.digit w γ) → LinTerm I.obs c f := by
    intro f hf hnf
    rcases hf with ⟨p, hp⟩ | ⟨y, hy5, hyc, -, hy⟩ | ⟨j, hj⟩
    · exact .obsBit p hp
    · exact .seed hy5 hyc hy
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m, hm5, hmc, -, hm⟩ := hJw j hjJ
        exact .seed hm5 hmc fun w => by rw [hj w, hm w]
      · by_cases hjα : j = α
        · subst hjα; exact .seed1XorObs x i hx5 hxc fun w => by rw [hj w, hαv w]
        · exact (hnf ⟨j, hjJ, hjα, hj⟩).elim
  have hforce : ∀ γ ∉ guessInIndices I.c, γ ≠ α → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
      ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false := by
    intro γ hγ hγα
    obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle hα hγ (Ne.symm hγα)
    rcases he with rfl | rfl
    · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert x S) i
        ((Finset.card_insert_le x S).trans (by omega))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hx5, fun p hp => hGhigh p (hS hp)⟩)
      have hd := hF w fun p hp => hw p (Finset.mem_insert_of_mem hp)
      rw [hαv w, hw x (Finset.mem_insert_self x S), hi] at hd
      exact Bool.noConfusion hd
    · exact ⟨S, hS, hSc, hF⟩
  have hfresh : ∀ {f : u64 → Bool} (γ : Fin (digitWidth I.rs)), LateInput I.toInvCircuit c f →
      γ ∉ guessInIndices I.c → γ ≠ α →
      (∀ w, w.getLsbD c.val = boolBin isX (f w) (I.digit w γ)) → False := by
    intro f γ hf hγ hγα heq
    obtain ⟨S, hS, hSc, hF⟩ := hforce γ hγ hγα
    have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => hGhigh p (hS hp)
    have hcS : c ∉ S := fun h => hcG (hS h)
    have hcopy := forcedDigit_copy isX hF heq
    rcases hf with ⟨p, hp⟩ | ⟨y, -, hyc, hyG, hy⟩ | ⟨j, hj⟩
    · obtain ⟨w, hw, hp0⟩ := I.hobs.highBits_one_obs_false (insert c S) p
        ((Finset.card_insert_le c S).trans (by omega)) ((Finset.forall_mem_insert _ _ _).mpr ⟨hc5, hSh⟩)
      have h' := hcopy w fun q hq => hw q (Finset.mem_insert_of_mem hq)
      rw [hp w, hw c (Finset.mem_insert_self c S), hp0] at h'
      exact Bool.noConfusion h'
    · have h' := hcopy (pinSeed (insert c S)) fun q hq => pinSeed_mem (Finset.mem_insert_of_mem hq)
      rw [hy, pinSeed_mem (p := c) (Finset.mem_insert_self c S), pinSeed_not_mem (p := y) (by
        rw [Finset.mem_insert, not_or]; exact ⟨hyc, fun h => hyG (hS h)⟩)] at h'
      exact Bool.noConfusion h'
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m, -, hmc, -, hm⟩ := hJw j hjJ
        have h' := hcopy (pinSeed (insert m S)) fun q hq => pinSeed_mem (Finset.mem_insert_of_mem hq)
        rw [hj, hm, pinSeed_mem (p := m) (Finset.mem_insert_self m S), pinSeed_not_mem (p := c) (by
          rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hmc, hcS⟩)] at h'
        exact Bool.noConfusion h'
      by_cases hjα : j = α
      · subst hjα
        obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_true (insert c (insert x S)) i
          (by have := Finset.card_insert_le c (insert x S); have := Finset.card_insert_le x S; omega)
          ((Finset.forall_mem_insert _ _ _).mpr
            ⟨hc5, (Finset.forall_mem_insert _ _ _).mpr ⟨hx5, hSh⟩⟩)
        have h' := hcopy w fun q hq => hw q (by simp [hq])
        rw [hj w, hαv w, hw c (by simp), hw x (by simp), hi] at h'
        exact Bool.noConfusion h'
      · obtain ⟨S', -, -, hF'⟩ := hforce j hjJ hjα
        have h' := hcopy (pinSeed (insert c (S ∪ S'))) fun q hq => pinSeed_mem (by simp [hq])
        rw [hj, hF' _ fun q hq => pinSeed_mem (by simp [hq]), pinSeed_mem (p := c) (by simp)] at h'
        exact Bool.noConfusion h'
  by_cases hfn : ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, f w = I.digit w γ
  · obtain ⟨γ, hγ, hγα, hfγ⟩ := hfn
    exact hfresh γ hg hγ hγα fun w => by rw [heq w, hfγ w, boolBin_comm]
  by_cases hgn : ∃ γ ∉ guessInIndices I.c, γ ≠ α ∧ ∀ w, g w = I.digit w γ
  · obtain ⟨γ, hγ, hγα, hgγ⟩ := hgn
    exact hfresh γ hf hγ hγα fun w => by rw [heq w, hgγ w]
  exact linTerm_bin_ne_highBit I.hobs hc5 isX (hLin hf hfn) (hLin hg hgn) heq

private lemma oneSlack_obs4_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hSo4 : (outputsOf I.c .obs).card = 4) : False := by
  have hprod := h.prod_le
  have hobsSub5 := h.obs_sub
  have hcount := h.obs_add_mix
  have hsize := I.hsize
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have h5card := card_lowBits (n := 5) (by decide)
  have hmixCard : (outputsOf I.c .mix).card = 3 := by omega
  have hsize3 : I.c.size = 3 := by omega
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hGmix : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  have hJcard : (guessInIndices I.c).card = 57 := by
    rw [card_guessInIndices I.c hinj hGguess, hM57]
  have hnotBothLow : ∀ x y : Fin 64, x ≠ y →
      x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → 5 ≤ x.val ∨ 5 ≤ y.val :=
    fun x y hxy hxO hyO => by
      by_contra hcon; push Not at hcon
      have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_lowBits.mpr hcon.1
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact mem_lowBits.mpr hcon.2
        · exact hobsSub5 hk
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
        Finset.card_insert_of_notMem hyO, h5card] at hcard
      omega
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  let r₂ : Fin I.c.size := ⟨2, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r =>
    exists_output_of_mix_gate I.c hinj (by omega) (hGmix ▸ Finset.mem_univ r)
  obtain ⟨a, hoa⟩ := honto r₀
  obtain ⟨b, hob⟩ := honto r₁
  obtain ⟨c, hoc⟩ := honto r₂
  have hab : a ≠ b := fun h' => by
    subst h'; rw [hoa] at hob; have := congrArg Fin.val (Wire.gate.inj hob); simp [r₀, r₁] at this
  have hac : a ≠ c := fun h' => by
    subst h'; rw [hoa] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₀, r₂] at this
  have hbc : b ≠ c := fun h' => by
    subst h'; rw [hob] at hoc; have := congrArg Fin.val (Wire.gate.inj hoc); simp [r₁, r₂] at this
  have haO : a ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)] at this; simp at this
  have hbO : b ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at this; simp at this
  have hcO : c ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)] at this; simp at this
  have haG : a ∉ outputsOf I.c .guess := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoa, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀)] at this; simp at this
  have hbG : b ∉ outputsOf I.c .guess := fun h' => by
    have := mem_outputsOf.mp h'; rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at this; simp at this
  have hcG : c ∉ outputsOf I.c .guess := fun h' => by
    have := mem_outputsOf.mp h'; rw [hoc, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)] at this; simp at this
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo),
      (fun h' => by rw [h', hoc] at hmo; cases hmo), I.digit_of_output hmo⟩
  have hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
    rw [hJcard]; rw [hM57] at hprod; exact hprod.trans (by norm_num)
  obtain ⟨isXor₀, i₀, α₀, htr₀⟩ :=
    gate0_mixed_shape I.c (r := r₀) rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg0 : ∀ w : u64,
      w.getLsbD a.val = boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w α₀) := fun w => by
    rw [← I.tr_gate_of_output hoa w, InvCircuit.tr, htr₀, InvCircuit.env,
      inputWires_obs_bit, inputWires_natAdd]
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hg1 : ∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (htr₁ (I.env w))
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₂)])
  have hg2 : ∀ w : u64, w.getLsbD c.val =
      boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
    (I.tr_gate_of_output hoc w).symm.trans (G₂.trace_eq (I.env w))
  by_cases ha5 : 5 ≤ a.val
  · have h_isXor₀ : isXor₀ = true := by
      cases isXor₀
      · exact (I.hobs.obs_and_ne_highBit i₀ a ha5 (fun w => I.digit w α₀) fun w => (hg0 w).symm).elim
      · rfl
    subst h_isXor₀
    have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
      obtain ⟨m, _, hma, _, _, hm⟩ := hJw α₀ hmem
      exact obs_ne_xor_seedBits_even I.hobs i₀ a m hma.symm fun w => by
        have hw := hg0 w; rw [boolBin_true, hm w] at hw
        rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
    have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
      have hw := hg0 w; rw [boolBin_true] at hw
      rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
    by_cases hb5 : 5 ≤ b.val
    · have hforce : ∀ j ∉ guessInIndices I.c, j ≠ α₀ → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
          ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false := by
        intro j hj hjα
        obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle hα₀ hj (Ne.symm hjα)
        rcases he with rfl | rfl
        · obtain ⟨w, hw, h1⟩ := I.hobs.exists_pins_xor_obs hSc ha5 (fun h' => haG (hS h')) i₀
          rw [← h0 w, hF w hw] at h1; exact Bool.noConfusion h1
        · exact ⟨S, hS, hSc, hF⟩
      cases hshape₁ with
      | gateGate =>
        exact highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
          rw [hg1 w, I.tr_gate_of_output hoa]
      | gateObs i =>
        exact I.hobs.obs_bin_seedBit_impossible hb5 ha5 isXor₁ fun w => by
          rw [hg1 w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]
      | gateGuess j =>
        have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) :=
          fun w => by rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
          exact highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hm w]
        cases isXor₁
        · exact highBit_ne_bit_and hab (fun w => I.digit w j) hv
        by_cases hj0 : j = α₀
        · subst hj0
          exact affine1_ne_highBit I.hobs i₀ b false hb5 fun w => by
            have hw := hv w; rw [boolBin_true, h0 w] at hw
            rw [hw, Bool.xor_false]; exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y)) = y) _ _
        obtain ⟨S, hS, -, hF⟩ := hforce j hj hj0
        have hw := hv (pinSeed (insert a S))
        rw [boolBin_true, pinSeed_mem (p := a) (Finset.mem_insert_self a S),
          hF _ fun p hp => pinSeed_mem (Finset.mem_insert_of_mem hp),
          pinSeed_not_mem (p := b) (by
            rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hab, fun h' => hbG (hS h')⟩)] at hw
        exact Bool.noConfusion hw
      | obsGuess i j =>
        cases isXor₁
        · exact I.hobs.obs_and_ne_highBit i b hb5 (fun w => I.digit w j) fun w => by
            simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm
        have hj_eq : ∀ w, I.digit w j = (w.getLsbD b.val ^^ (I.obs w).getLsbD i.val) := fun w => by
          have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess] at hw
          rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
          exact obs_ne_xor_seedBits_even I.hobs i b m hmb.symm fun w => by
            rw [← hm w, hj_eq w]; exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _
        by_cases hj0 : j = α₀
        · subst hj0
          exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha5 hb5 hab fun w => by
            have hw := (h0 w).symm.trans (hj_eq w)
            exact (by decide : ∀ x y z t : Bool, (x ^^ y) = (z ^^ t) → (y ^^ t) = (x ^^ z)) _ _ _ _ hw
        obtain ⟨S, hS, hSc, hF⟩ := hforce j hj hj0
        obtain ⟨w, hw, h1⟩ := I.hobs.exists_pins_xor_obs hSc hb5 (fun h' => hbG (hS h')) i
        rw [← hj_eq w, hF w hw] at h1
        exact Bool.noConfusion h1
    · have hc5 : 5 ≤ c.val := (hnotBothLow b c hbc hbO hcO).resolve_left hb5
      have hGhigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hmS => by
        have hmO : m ∉ outputsOf I.c .obs := fun h' => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this
        exact (hnotBothLow b m (fun h' => hbG (h' ▸ hmS)) hbO hmO).resolve_left hb5
      have hin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₂) →
          LateInput I.toInvCircuit c (fun w => I.tr w u) := fun u hult => by
        rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
        · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
        · exact Or.inr (Or.inr ⟨j, fun w => I.tr_guess w j⟩)
        · have hqlt : q.val < 2 := hult q rfl
          rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
          · rw [show q = r₀ from Fin.ext hq0]
            exact Or.inr (Or.inl ⟨a, ha5, hac, haG, fun w => I.tr_gate_of_output hoa w⟩)
          · rw [show q = r₁ from Fin.ext hq1]
            exact Or.inl ⟨b, fun w =>
              (I.tr_gate_of_output hob w).trans (I.hobs.low_lt5 w b.val (by omega)).symm⟩
      exact lateGate_one_free_digit_impossible I hle hGhigh hc5 hcG ha5 hac hα₀ h0 G₂.isXor
        (hin G₂.lhs G₂.lhs_lt) (hin G₂.rhs G₂.rhs_lt) hg2
  · have hb5 : 5 ≤ b.val := (hnotBothLow a b hab haO hbO).resolve_left ha5
    have hc5 : 5 ≤ c.val := (hnotBothLow a c hac haO hcO).resolve_left ha5
    have hAllGHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm => by
      have hmO : m ∉ outputsOf I.c .obs := fun h' => by
        have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h'); simp at this
      have hma : m ≠ a := fun h' => by
        have := (mem_outputsOf.mp hm).symm.trans (h' ▸ hoa ▸ mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₀))
        simp at this
      exact (hnotBothLow a m hma.symm haO hmO).resolve_left ha5
    have hα₁_ex : ∃ (α₁ : Fin (digitWidth I.rs)) (p₁ : Fin 64), α₁ ∉ guessInIndices I.c ∧
        ∀ w : u64, I.digit w α₁ = (w.getLsbD b.val ^^ (I.obs w).getLsbD p₁.val) := by
      cases hshape₁ with
      | gateGate =>
        exact (highBit_ne_boolBin_bits hab hab isXor₁ fun w => by
          rw [hg1 w, I.tr_gate_of_output hoa]).elim
      | gateObs i =>
        cases isXor₁
        · exact (I.hobs.obs_and_ne_highBit i b hb5 (fun w => w.getLsbD a.val) fun w => by
            simpa [boolBin_false, I.tr_gate_of_output hoa, I.tr_obs, Bool.and_comm] using (hg1 w).symm).elim
        · exact (affine2_ne_highBit I.hobs a i b false hb5 fun w => by
            rw [hg1 w, boolBin_true, I.tr_gate_of_output hoa, I.tr_obs,
              I.hobs.low_lt5 w a.val (by omega), Bool.xor_false]).elim
      | gateGuess j =>
        have hv : ∀ w, w.getLsbD b.val = boolBin isXor₁ (w.getLsbD a.val) (I.digit w j) :=
          fun w => by rw [hg1 w, I.tr_gate_of_output hoa, I.tr_guess]
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
          exact (highBit_ne_boolBin_bits hab hmb isXor₁ fun w => by rw [hv w, hm w]).elim
        cases isXor₁
        · exact (highBit_ne_bit_and hab (fun w => I.digit w j) hv).elim
        · exact ⟨j, a, hj, fun w => by
            have hw := hv w; rw [boolBin_true, ← I.hobs.low_lt5 w a.val (by omega)] at hw
            rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _⟩
      | obsGuess i j =>
        cases isXor₁
        · exact (I.hobs.obs_and_ne_highBit i b hb5 (fun w => I.digit w j) fun w => by
            simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hg1 w).symm).elim
        · by_cases hj : j ∈ guessInIndices I.c
          · obtain ⟨m, _, _, hmb, _, hm⟩ := hJw j hj
            exact (obs_ne_xor_seedBits_even I.hobs i b m hmb.symm fun w => by
              have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess, hm w] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _).elim
          · exact ⟨j, i, hj, fun w => by
              have hw := hg1 w; rw [boolBin_true, I.tr_obs, I.tr_guess] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _⟩
    obtain ⟨α₁, p₁, hα₁, h1⟩ := hα₁_ex
    have hin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₂) →
        LateInput I.toInvCircuit c (fun w => I.tr w u) := fun u hult => by
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
      · exact Or.inr (Or.inr ⟨j, fun w => I.tr_guess w j⟩)
      · have hqlt : q.val < 2 := hult q rfl
        rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
        · rw [show q = r₀ from Fin.ext hq0]
          exact Or.inl ⟨a, fun w =>
            (I.tr_gate_of_output hoa w).trans (I.hobs.low_lt5 w a.val (by omega)).symm⟩
        · rw [show q = r₁ from Fin.ext hq1]
          exact Or.inr (Or.inl ⟨b, hb5, hbc, hbG, fun w => I.tr_gate_of_output hob w⟩)
    exact lateGate_one_free_digit_impossible I hle hAllGHigh hc5 hcG hb5 hbc hα₁ h1 G₂.isXor
      (hin G₂.lhs G₂.lhs_lt) (hin G₂.rhs G₂.rhs_lt) hg2

/-! ### 1-Slack, 1 Guess Gate (`outputsOf .obs = lowBits 5`, 2 Mixed Gates) -/

private lemma oneSlack_guessGate_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
    (hM57 : (outputsOf I.c .guess).card = 57) (hGg1 : (gatesOf I.c .guess).card = 1) : False := by
  have hprod := h.prod_le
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
      rw [hw]; exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
  obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
  have hg1 : ∀ w : u64, w.getLsbD b.val =
      boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (G₁.trace_eq (I.env w))
  have hJw : ∀ j ∈ guessInIndices I.c, ∃ m ∈ outputsOf I.c .guess,
      5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨m, hmS, hge5 m (by rw [mem_outputsOf.mp hmS]),
      (fun h' => by rw [h', hoa] at hmo; cases hmo),
      (fun h' => by rw [h', hob] at hmo; cases hmo), I.digit_of_output hmo⟩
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
  by_cases hrg_out : ∃ m_g ∈ outputsOf I.c .guess, I.c.outputs m_g = .gate r_g
  · -- Subcase A: `r_g` is wired to a guess output `m_g`.
    obtain ⟨m_g, hm_gS, hmg⟩ := hrg_out
    have hmg5 : 5 ≤ m_g.val := hge5 m_g (by rw [mem_outputsOf.mp hm_gS])
    have hmga : m_g ≠ a := fun h' => by
      have := (mem_outputsOf.mp hm_gS).symm.trans (h' ▸ hoa ▸ mem_gatesOf.mp hmin.1); simp at this
    have hmgb : m_g ≠ b := fun h' => by
      have := (mem_outputsOf.mp hm_gS).symm.trans (h' ▸ hob ▸ mem_gatesOf.mp hr₁M); simp at this
    have hmg_eq : ∀ w : u64, w.getLsbD m_g.val = boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) :=
      fun w => (I.tr_gate_of_output hmg w).symm.trans (hrg_val w)
    have hJmg : ∀ j ∈ guessInIndices I.c, ∀ m : Fin 64, (∀ w, I.digit w j = w.getLsbD m.val) →
        m ≠ m_g := fun j hj m hm h' => by
      have := I.output_of_digit_eq hj hm; rw [h', hmg] at this; cases this
    have hJcard : (guessInIndices I.c).card = 56 := by
      rw [card_guessInIndices_erase_gate I.c hinj hr_g_uniq hm_gS hmg, hM57]
    obtain ⟨α₀, hα₀in⟩ : ∃ α₀ : Fin (digitWidth I.rs), uGuess₀ = .input (Fin.natAdd 64 α₀) := by
      rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀⟩ | ⟨q, hq⟩
      · exfalso; have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
        rw [hp, wireClass_castAdd] at hwc; simp at hwc
      · exact ⟨α₀, hα₀⟩
      · exfalso
        have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
        exact I.hobs.obs_bin_seedBit_impossible ha5 hmg5 true fun w => by
          have hw := hg0 w; rwa [hq, hqeq, I.tr_gate_of_output hmg w] at hw
    have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
      have hw := huG0_eq w; rwa [hα₀in, I.tr_guess] at hw
    have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
      obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hmem
      exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
        have hw := h0 w; rw [hm w] at hw
        rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = (y ^^ (x ^^ y))) _ _
    have hle : I.rs.prod ≤ 4 * 2 ^ (guessInIndices I.c).card := by
      rw [hJcard]; rw [hM57] at hprod; exact hprod.trans (by norm_num)
    have hcopies : CopiesSeeds I.toInvCircuit (guessInIndices I.c)
        (fun m => 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ m ≠ m_g) := fun j hj => by
      obtain ⟨m, _, hm5, hma, hmb, hm⟩ := hJw j hj
      exact ⟨m, ⟨hm5, hma, hmb, hJmg j hj m hm⟩, hm⟩
    have hforce3 : ∀ e₁ e₂ : Fin (digitWidth I.rs), e₁ ∉ guessInIndices I.c →
        e₂ ∉ guessInIndices I.c → e₁ ≠ e₂ → e₁ ≠ α₀ → e₂ ≠ α₀ →
        ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ a ∧ p ≠ b ∧ p ≠ m_g) ∧
          ∃ e, (e = e₁ ∨ e = e₂) ∧
            ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w e = false := by
      intro e₁ e₂ h₁ h₂ h12 h₁0 h₂0
      obtain ⟨S, hSc, hSP, e, he, hF⟩ :=
        hcopies.three_forcing hle hα₀ h₁ h₂ (Ne.symm h₁0) (Ne.symm h₂0) h12
      rcases he with rfl | he
      · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a S) i₀
          ((Finset.card_insert_le a S).trans (by omega))
          ((Finset.forall_mem_insert _ _ _).mpr ⟨ha5, fun p hp => (hSP p hp).1⟩)
        have hd := hF w fun p hp => hw p (Finset.mem_insert_of_mem hp)
        rw [h0 w, hw a (Finset.mem_insert_self a S), hi] at hd
        exact Bool.noConfusion hd
      · exact ⟨S, hSc, hSP, e, he, hF⟩
    have hvanish : ∀ (γ : Fin (digitWidth I.rs)) (S : Finset (Fin 64)), S.card ≤ 2 →
        (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ a ∧ p ≠ b ∧ p ≠ m_g) →
        (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w γ = false) →
        SmallPinnedAtom I.obs b (fun w => I.digit w γ) := fun γ S hSc hSP hF =>
      ⟨S, hSc, fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2.1⟩, PinnedAtom.zero hF⟩
    have hr1 : (∀ j ∉ guessInIndices I.c, j ≠ α₀ →
        SmallPinnedAtom I.obs b (fun w => I.digit w j)) → False := by
      intro hcl
      have hin : ∀ x : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, x = .gate k → k < r₁) →
          SmallPinnedAtom I.obs b (fun w => I.tr w x) := fun x hult => by
        rcases hwire1 x hult with ⟨p, rfl⟩ | ⟨j, rfl⟩ | rfl | rfl
        · exact (PinnedAtom.obsBit p fun w => I.tr_obs w p).small
        · rw [show (fun w => I.tr w (.input (Fin.natAdd 64 j))) = fun w => I.digit w j from
            funext fun w => I.tr_guess w j]
          by_cases hj : j ∈ guessInIndices I.c
          · obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw j hj
            exact (PinnedAtom.seed hm5 hmb false 0 fun w => by
              rw [hm w, Bool.false_and, Bool.xor_false]).small
          by_cases hj0 : j = α₀
          · subst hj0
            exact (PinnedAtom.seed ha5 hab true i₀ fun w => by rw [h0 w, Bool.true_and]).small
          · exact hcl j hj hj0
        · exact (PinnedAtom.seed ha5 hab false 0 fun w => by
            rw [I.tr_gate_of_output hoa w, Bool.false_and, Bool.xor_false]).small
        · exact (PinnedAtom.seed hmg5 hmgb false 0 fun w => by
            rw [I.tr_gate_of_output hmg w, Bool.false_and, Bool.xor_false]).small
      exact pinnedGate_ne_highBit I.hobs hb5 (hin G₁.lhs G₁.lhs_lt) (hin G₁.rhs G₁.rhs_lt)
        G₁.isXor hg1
    have hnotBothJ : j₁ ∉ guessInIndices I.c ∨ j₂ ∉ guessInIndices I.c := by
      by_contra hcon; push Not at hcon
      obtain ⟨m₁, _, _, _, _, hm₁⟩ := hJw j₁ hcon.1
      obtain ⟨m₂, _, _, _, _, hm₂⟩ := hJw j₂ hcon.2
      exact highBit_ne_boolBin_bits (hJmg _ hcon.1 m₁ hm₁) (hJmg _ hcon.2 m₂ hm₂) Gg.isXor fun w => by
        rw [hmg_eq w, hm₁ w, hm₂ w]
    have hkill_rg : ∀ (u v : Fin (digitWidth I.rs)), u ∉ guessInIndices I.c → (u = α₀ ∨ v ≠ α₀) →
        (∀ w, w.getLsbD m_g.val = boolBin Gg.isXor (I.digit w u) (I.digit w v)) → False := by
      intro u v hu hvα huv
      by_cases hu0 : u = α₀
      · subst hu0
        by_cases hvJ : v ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, _, _, hm⟩ := hJw v hvJ
          exact linTerm_bin_ne_highBit I.hobs hmg5 Gg.isXor
            (.seed1XorObs a i₀ ha5 hmga.symm h0) (.seed hm5 (hJmg _ hvJ m hm) hm) huv
        · by_cases hvu : v = u
          · subst v
            exact linTerm_bin_ne_highBit I.hobs hmg5 Gg.isXor
              (.seed1XorObs a i₀ ha5 hmga.symm h0) (.seed1XorObs a i₀ ha5 hmga.symm h0) huv
          · cases his : Gg.isXor
            · obtain ⟨w, hhigh, hi₀1⟩ := I.hobs.highBits_one_obs_true {m_g, a} i₀
                (Finset.card_le_two.trans (by norm_num)) (highPair_ge hmg5 ha5)
              have hw := huv w
              rw [his, boolBin_false, h0 w, hhigh m_g (Finset.mem_insert_self m_g _),
                hhigh a (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)),
                hi₀1, Bool.xor_self, Bool.false_and] at hw
              exact Bool.noConfusion hw
            · have hv_eq : ∀ w : u64,
                  I.digit w v = (w.getLsbD m_g.val ^^ w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
                fun w => by
                  have hw := huv w; rw [his, boolBin_true, h0 w] at hw
                  rw [hw]; exact (by decide : ∀ x y z : Bool, z = (((x ^^ y) ^^ z) ^^ x ^^ y)) _ _ _
              refine hr1 fun j hj hj0 => ?_
              by_cases hjv : j = v
              · subst hjv
                exact (PinnedAtom.seed2 hmg5 hmgb ha5 hab true true i₀ fun w => by
                  rw [hv_eq w, boolBin_true, Bool.true_and]).small
              obtain ⟨S, hSc, hSP, e, he, hF⟩ := hforce3 v j hvJ hj (Ne.symm hjv) hvu hj0
              rcases he with rfl | rfl
              · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_true (insert m_g (insert a S)) i₀
                  (by have := Finset.card_insert_le m_g (insert a S)
                      have := Finset.card_insert_le a S; omega)
                  ((Finset.forall_mem_insert _ _ _).mpr ⟨hmg5, (Finset.forall_mem_insert _ _ _).mpr
                    ⟨ha5, fun p hp => (hSP p hp).1⟩⟩)
                have hd := hF w fun p hp => hw p (by simp [hp])
                rw [hv_eq w, hw m_g (by simp), hw a (by simp), hi] at hd
                exact Bool.noConfusion hd
              · exact hvanish _ S hSc hSP hF
      · by_cases hvJ : v ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, hma, hmb, hm⟩ := hJw v hvJ
          have hmmg : m ≠ m_g := hJmg _ hvJ m hm
          cases his : Gg.isXor
          · exact highBit_ne_bit_and hmmg (fun w => I.digit w u) fun w => by
              simpa [his, boolBin_false, hm w, Bool.and_comm] using huv w
          · have hu_eq : ∀ w : u64, I.digit w u = (w.getLsbD m_g.val ^^ w.getLsbD m.val) := fun w => by
              have hw := huv w; rw [his, boolBin_true, hm w] at hw
              rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
            refine hr1 fun j hj hj0 => ?_
            by_cases hju : j = u
            · subst hju
              exact (PinnedAtom.seed2 hmg5 hmgb hm5 hmb true false 0 fun w => by
                rw [hu_eq w, boolBin_true, Bool.false_and, Bool.xor_false]).small
            obtain ⟨S, hSc, hSP, e, he, hF⟩ := hforce3 u j hu hj (Ne.symm hju) hu0 hj0
            rcases he with rfl | rfl
            · have hd := hF (pinSeed (insert m S)) fun p hp =>
                pinSeed_mem (Finset.mem_insert_of_mem hp)
              rw [hu_eq, pinSeed_mem (p := m) (Finset.mem_insert_self m S),
                pinSeed_not_mem (p := m_g) (by
                  rw [Finset.mem_insert, not_or]
                  exact ⟨Ne.symm hmmg, fun h' => (hSP m_g h').2.2.2 rfl⟩)] at hd
              exact Bool.noConfusion hd
            · exact hvanish _ S hSc hSP hF
        · by_cases hvu : v = u
          · subst v
            cases his : Gg.isXor
            · have hmg_u : ∀ w : u64, I.digit w u = w.getLsbD m_g.val := fun w => by
                have hw := huv w; rw [his, boolBin_false, Bool.and_self] at hw; exact hw.symm
              have hcopies' : CopiesSeeds I.toInvCircuit (insert u (guessInIndices I.c))
                  (fun m => 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b) := fun j hj => by
                rcases Finset.mem_insert.mp hj with rfl | hj
                · exact ⟨m_g, ⟨hmg5, hmga, hmgb⟩, hmg_u⟩
                · obtain ⟨m, _, hm5, hma, hmb, hm⟩ := hJw j hj
                  exact ⟨m, ⟨hm5, hma, hmb⟩, hm⟩
              have hle' : I.rs.prod ≤ 2 * 2 ^ (insert u (guessInIndices I.c)).card := by
                rw [Finset.card_insert_of_notMem hu, hJcard]; rw [hM57] at hprod
                exact hprod.trans (by norm_num)
              refine hr1 fun j hj hj0 => ?_
              by_cases hju : j = u
              · subst hju
                exact (PinnedAtom.seed hmg5 hmgb false 0 fun w => by
                  rw [hmg_u w, Bool.false_and, Bool.xor_false]).small
              obtain ⟨S, hSc, hSP, e, he, hF⟩ := hcopies'.pair_forcing hle' (e₀ := α₀) (e₁ := j)
                (by simp [Ne.symm hu0, hα₀]) (by simp [hju, hj]) (Ne.symm hj0)
              rcases he with rfl | rfl
              · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a S) i₀
                  ((Finset.card_insert_le a S).trans (by omega))
                  ((Finset.forall_mem_insert _ _ _).mpr ⟨ha5, fun p hp => (hSP p hp).1⟩)
                have hd := hF w fun p hp => hw p (Finset.mem_insert_of_mem hp)
                rw [h0 w, hw a (Finset.mem_insert_self a S), hi] at hd
                exact Bool.noConfusion hd
              · exact ⟨S, hSc.trans (by norm_num), fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2⟩,
                  PinnedAtom.zero hF⟩
            · exact not_const_highBit m_g false fun w => by
                simpa [his, boolBin_true, Bool.xor_self] using huv w
          · by_cases hv0 : v = α₀
            · exact hvα.resolve_left hu0 hv0
            cases his : Gg.isXor
            · obtain ⟨S, -, -, e, he, hF⟩ := hforce3 u v hu hvJ (Ne.symm hvu) hu0 hv0
              have hw := huv (pinSeed (insert m_g S))
              have hpins : ∀ p ∈ S, (pinSeed (insert m_g S)).getLsbD p.val = true := fun p hp =>
                pinSeed_mem (Finset.mem_insert_of_mem hp)
              rw [his, boolBin_false, pinSeed_mem (p := m_g) (Finset.mem_insert_self m_g S)] at hw
              rcases he with rfl | rfl
              · rw [hF _ hpins, Bool.false_and] at hw; exact Bool.noConfusion hw
              · rw [hF _ hpins, Bool.and_false] at hw; exact Bool.noConfusion hw
            · have hfinish : ∀ e₁ o : Fin (digitWidth I.rs), o ∉ guessInIndices I.c → o ≠ α₀ →
                  ∀ S₁ : Finset (Fin 64), S₁.card ≤ 2 →
                  (∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ a ∧ p ≠ b ∧ p ≠ m_g) →
                  (∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) → I.digit w e₁ = false) →
                  (∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) →
                    I.digit w o = w.getLsbD m_g.val) → False := by
                intro e₁ o ho ho0 S₁ hS₁c hS₁P hF₁ ho_eq
                have hS₁b : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ b := fun p hp =>
                  ⟨(hS₁P p hp).1, (hS₁P p hp).2.2.1⟩
                refine hr1 fun j hj hj0 => ?_
                by_cases hje : j = e₁
                · subst hje; exact ⟨S₁, hS₁c, hS₁b, PinnedAtom.zero hF₁⟩
                by_cases hjo : j = o
                · subst hjo
                  exact ⟨S₁, hS₁c, hS₁b, {m_g}, true, false, 0, by simp, by simpa using ⟨hmg5, hmgb⟩,
                    fun w hw hY => by
                      show I.digit w _ = _
                      rw [ho_eq w hw, hY m_g (Finset.mem_singleton_self m_g)]; rfl⟩
                obtain ⟨S, hSc, hSP, e, he, hF⟩ := hforce3 o j ho hj (Ne.symm hjo) ho0 hj0
                rcases he with rfl | rfl
                · have h1 := ho_eq (pinSeed (insert m_g (S₁ ∪ S))) fun p hp => pinSeed_mem (by simp [hp])
                  rw [hF _ fun p hp => pinSeed_mem (by simp [hp]), pinSeed_mem (p := m_g) (by simp)] at h1
                  exact Bool.noConfusion h1
                · exact hvanish _ S hSc hSP hF
              obtain ⟨S₁, hS₁c, hS₁P, e₁, he₁, hF₁⟩ := hforce3 u v hu hvJ (Ne.symm hvu) hu0 hv0
              rcases he₁ with rfl | rfl
              · exact hfinish _ v hvJ hv0 S₁ hS₁c hS₁P hF₁ fun w hw => by
                  have h' := huv w; rw [his, boolBin_true, hF₁ w hw, Bool.false_xor] at h'; exact h'.symm
              · exact hfinish _ u hu hu0 S₁ hS₁c hS₁P hF₁ fun w hw => by
                  have h' := huv w; rw [his, boolBin_true, hF₁ w hw, Bool.xor_false] at h'; exact h'.symm
    by_cases hj₁0 : j₁ = α₀
    · exact hkill_rg j₁ j₂ (hj₁0 ▸ hα₀) (Or.inl hj₁0) hmg_eq
    · by_cases hj₂0 : j₂ = α₀
      · exact hkill_rg j₂ j₁ (hj₂0 ▸ hα₀) (Or.inl hj₂0) fun w => by rw [hmg_eq w, boolBin_comm]
      · rcases hnotBothJ with hj₁' | hj₂'
        · exact hkill_rg j₁ j₂ hj₁' (Or.inr hj₂0) hmg_eq
        · exact hkill_rg j₂ j₁ hj₂' (Or.inr hj₁0) fun w => by rw [hmg_eq w, boolBin_comm]
  · -- Subcase B: `r_g` is internal (all 57 guess outputs are input wires).
    push Not at hrg_out
    have hJcard : (guessInIndices I.c).card = 57 := by
      rw [card_guessInIndices_of_no_gate_out I.c hinj hr_g_uniq hrg_out, hM57]
    have hle : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
      rw [hJcard]; rw [hM57] at hprod; exact hprod.trans (by norm_num)
    have hcopies : CopiesSeeds I.toInvCircuit (guessInIndices I.c)
        (fun m => 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b) := fun j hj => by
      obtain ⟨m, _, hm5, hma, hmb, hm⟩ := hJw j hj
      exact ⟨m, ⟨hm5, hma, hmb⟩, hm⟩
    have hpair : ∀ o j : Fin (digitWidth I.rs), o ∉ guessInIndices I.c → j ∉ guessInIndices I.c →
        o ≠ j → (∀ S : Finset (Fin 64), S.card ≤ 1 → (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ a ∧ p ≠ b) →
          (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w o = false) → False) →
        ∃ S : Finset (Fin 64), S.card ≤ 1 ∧ (∀ p ∈ S, 5 ≤ p.val ∧ p ≠ b) ∧
          ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false := by
      intro o j ho hj hoj hno
      obtain ⟨S, hSc, hSP, e, he, hF⟩ := hcopies.pair_forcing hle ho hj hoj
      rcases he with rfl | rfl
      · exact (hno S hSc hSP hF).elim
      · exact ⟨S, hSc, fun p hp => ⟨(hSP p hp).1, (hSP p hp).2.2⟩, hF⟩
    have hr1 : SmallPinnedAtom I.obs b (fun w => I.tr w (.gate r_g)) →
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
            exact (PinnedAtom.seed hm5 hmb false 0 fun w => by
              rw [hm w, Bool.false_and, Bool.xor_false]).small
          · exact hcl j hj
        · exact (PinnedAtom.seed ha5 hab false 0 fun w => by
            rw [I.tr_gate_of_output hoa w, Bool.false_and, Bool.xor_false]).small
        · exact hrg
      exact pinnedGate_ne_highBit I.hobs hb5 (hin G₁.lhs G₁.lhs_lt) (hin G₁.rhs G₁.rhs_lt)
        G₁.isXor hg1
    have hfree_a : ∀ α₀ : Fin (digitWidth I.rs), α₀ ∉ guessInIndices I.c →
        (∀ w, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) → False := by
      intro α₀ hα₀ h0
      have hkind : ∀ j, DigitKind I.obs b a i₀ (fun w => I.digit w j) := fun j => by
        by_cases hj : j ∈ guessInIndices I.c
        · obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw j hj
          exact Or.inl ⟨m, hm5, hmb, hm⟩
        by_cases hj0 : j = α₀
        · subst hj0; exact Or.inr (Or.inl h0)
        refine Or.inr (Or.inr (hpair α₀ j hα₀ hj (Ne.symm hj0) fun S hSc hSP hF => ?_))
        obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a S) i₀
          ((Finset.card_insert_le a S).trans (by omega))
          ((Finset.forall_mem_insert _ _ _).mpr ⟨ha5, fun p hp => (hSP p hp).1⟩)
        have hd := hF w fun p hp => hw p (Finset.mem_insert_of_mem hp)
        rw [h0 w, hw a (Finset.mem_insert_self a S), hi] at hd
        exact Bool.noConfusion hd
      have hsmall : ∀ j, SmallPinnedAtom I.obs b (fun w => I.digit w j) := fun j => by
        rcases hkind j with ⟨m, hm5, hmb, hm⟩ | hxv | ⟨S, hSc, hSP, hF⟩
        · exact (PinnedAtom.seed hm5 hmb false 0 fun w =>
            (hm w).trans (by rw [Bool.false_and, Bool.xor_false])).small
        · exact (PinnedAtom.seed ha5 hab true i₀ fun w =>
            (hxv w).trans (by rw [Bool.true_and])).small
        · exact ⟨S, hSc.trans (by norm_num), hSP, PinnedAtom.zero hF⟩
      refine hr1 ?_ fun j _ => hsmall j
      rw [show (fun w => I.tr w (.gate r_g)) = fun w => boolBin Gg.isXor (I.digit w j₁)
        (I.digit w j₂) from funext hrg_val]
      exact DigitKind.boolBin_small ha5 hab (hkind j₁) (hkind j₂) Gg.isXor
    rcases wire_cases uGuess₀ with ⟨p, hp⟩ | ⟨α₀, hα₀in⟩ | ⟨q, hq⟩
    · have hwc : wireClass I.c uGuess₀ = .guess := huGuess₀
      rw [hp, wireClass_castAdd] at hwc; simp at hwc
    · have h0 : ∀ w : u64, I.digit w α₀ = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by
        have hw := huG0_eq w; rwa [hα₀in, I.tr_guess] at hw
      have hα₀ : α₀ ∉ guessInIndices I.c := fun hmem => by
        obtain ⟨m, _, hm5, _, _, hm⟩ := hJw α₀ hmem
        exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
          have hw := h0 w; rw [hm w] at hw
          rw [boolBin_true, hw]; exact (by decide : ∀ x y : Bool, x = (y ^^ (x ^^ y))) _ _
      exact hfree_a α₀ hα₀ h0
    have hqeq : q = r_g := hr_g_uniq q (mem_gatesOf.mpr (hq ▸ huGuess₀))
    have hrg_a : ∀ w : u64, I.tr w (.gate r_g) = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) :=
      fun w => by rw [← hqeq, ← hq, huG0_eq w]
    have hrg0 : ∀ w : u64, boolBin Gg.isXor (I.digit w j₁) (I.digit w j₂) =
        (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val) := fun w => by rw [← hrg_val w, hrg_a w]
    have hr1' := hr1 (PinnedAtom.seed ha5 hab true i₀ fun w => by rw [hrg_a w, Bool.true_and]).small
    -- Symmetric helper for when exactly one input of `r_g` is covered (`u ∈ J`, `v ∉ J`).
    have hOneInJ : ∀ (u v : Fin (digitWidth I.rs)), u ∈ guessInIndices I.c → v ∉ guessInIndices I.c →
        (∀ w, boolBin Gg.isXor (I.digit w u) (I.digit w v) =
          (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) → False := by
      intro u v hu hv huv
      obtain ⟨m, _, hm5, _, hmb, hm⟩ := hJw u hu
      cases his : Gg.isXor
      · obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m} i₀
          (Finset.card_le_two.trans (by decide)) (highPair_ge ha5 hm5)
        have hw := huv w
        rw [his, boolBin_false, hm w, hlow a (by simp), hlow m (by simp), hi₀1,
          Bool.false_and] at hw
        exact Bool.noConfusion hw
      · have hv_eq : ∀ w : u64, I.digit w v =
            (boolBin true (w.getLsbD m.val) (w.getLsbD a.val) ^^ (true && (I.obs w).getLsbD i₀.val)) :=
          fun w => by
            have hw := huv w; rw [his, boolBin_true, hm w] at hw
            rw [boolBin_true, Bool.true_and, Bool.xor_assoc, ← hw]
            exact (by decide : ∀ x y : Bool, y = (x ^^ (x ^^ y))) _ _
        refine hr1' fun j hj => ?_
        by_cases hjv : j = v
        · subst hjv; exact (PinnedAtom.seed2 hm5 hmb ha5 hab true true i₀ hv_eq).small
        obtain ⟨S, hSc, hSP, hF⟩ := hpair v j hv hj (Ne.symm hjv) fun S hSc hSP hF => by
          obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_true (insert m (insert a S)) i₀
            (by have := Finset.card_insert_le m (insert a S); have := Finset.card_insert_le a S; omega)
            ((Finset.forall_mem_insert _ _ _).mpr ⟨hm5, (Finset.forall_mem_insert _ _ _).mpr
              ⟨ha5, fun p hp => (hSP p hp).1⟩⟩)
          have hd := hF w fun p hp => hw p (by simp [hp])
          rw [hv_eq w, hw m (by simp), hw a (by simp), hi] at hd
          exact Bool.noConfusion hd
        exact ⟨S, hSc.trans (by norm_num), hSP, PinnedAtom.zero hF⟩
    by_cases h1 : j₁ ∈ guessInIndices I.c <;> by_cases h2 : j₂ ∈ guessInIndices I.c
    · obtain ⟨m₁, _, hm₁5, _, _, hm₁⟩ := hJw j₁ h1
      obtain ⟨m₂, _, hm₂5, _, _, hm₂⟩ := hJw j₂ h2
      obtain ⟨w, hlow, hi₀1⟩ := I.hobs.highBits_zero_obs_true {a, m₁, m₂} i₀
        (by have := Finset.card_insert_le a {m₁, m₂}; have := Finset.card_le_two (a := m₁) (b := m₂); omega)
        ((Finset.forall_mem_insert _ _ _).mpr ⟨ha5, highPair_ge hm₁5 hm₂5⟩)
      have hw := hrg0 w
      rw [hm₁ w, hm₂ w, hlow a (by simp), hlow m₁ (by simp), hlow m₂ (by simp), hi₀1] at hw
      revert hw; cases Gg.isXor <;> decide
    · exact hOneInJ j₁ j₂ h1 h2 hrg0
    · exact hOneInJ j₂ j₁ h2 h1 fun w => by rw [boolBin_comm, hrg0 w]
    · by_cases hj12 : j₁ = j₂
      · subst hj12
        cases his : Gg.isXor
        · exact hfree_a j₁ h1 fun w => by
            have hw := hrg0 w; rwa [his, boolBin_false, Bool.and_self] at hw
        · exact affine1_ne_highBit I.hobs i₀ a false ha5 fun w => by
            have hw := hrg0 w; rw [his, boolBin_true, Bool.xor_self] at hw
            rw [Bool.xor_false]
            exact (by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw
      obtain ⟨S₁, hS₁c, hS₁P, e₁, he₁, hF₁⟩ := hcopies.pair_forcing hle h1 h2 hj12
      cases his : Gg.isXor
      · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a S₁) i₀
          ((Finset.card_insert_le a S₁).trans (by omega))
          ((Finset.forall_mem_insert _ _ _).mpr ⟨ha5, fun p hp => (hS₁P p hp).1⟩)
        have hd := hF₁ w fun p hp => hw p (Finset.mem_insert_of_mem hp)
        have h' := hrg0 w
        rw [his, boolBin_false, hw a (Finset.mem_insert_self a S₁), hi] at h'
        rcases he₁ with rfl | rfl
        · rw [hd, Bool.false_and] at h'; exact Bool.noConfusion h'
        · rw [hd, Bool.and_false] at h'; exact Bool.noConfusion h'
      · have hfinish : ∀ e₁ o : Fin (digitWidth I.rs), o ∉ guessInIndices I.c →
            (∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) → I.digit w e₁ = false) →
            (∀ w : u64, (∀ p ∈ S₁, w.getLsbD p.val = true) →
              I.digit w o = (w.getLsbD a.val ^^ (I.obs w).getLsbD i₀.val)) → False := by
          intro e₁ o ho hF₁ ho_eq
          have hS₁b : ∀ p ∈ S₁, 5 ≤ p.val ∧ p ≠ b := fun p hp => ⟨(hS₁P p hp).1, (hS₁P p hp).2.2⟩
          refine hr1' fun j hj => ?_
          by_cases hje : j = e₁
          · subst hje; exact ⟨S₁, hS₁c.trans (by norm_num), hS₁b, PinnedAtom.zero hF₁⟩
          by_cases hjo : j = o
          · subst hjo
            exact ⟨S₁, hS₁c.trans (by norm_num), hS₁b, {a}, true, true, i₀, by simp,
              by simpa using ⟨ha5, hab⟩, fun w hw hY => by
                show I.digit w _ = _
                rw [ho_eq w hw, hY a (Finset.mem_singleton_self a), Bool.true_and]⟩
          obtain ⟨S, hSc, hSP, hF⟩ := hpair o j ho hj (Ne.symm hjo) fun S hSc hSP hF => by
            obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a (S₁ ∪ S)) i₀
              (by have := Finset.card_insert_le a (S₁ ∪ S); have := Finset.card_union_le S₁ S; omega)
              ((Finset.forall_mem_insert _ _ _).mpr ⟨ha5, fun p hp => by
                rcases Finset.mem_union.mp hp with hp | hp
                exacts [(hS₁P p hp).1, (hSP p hp).1]⟩)
            have h' := ho_eq w fun p hp => hw p (by simp [hp])
            rw [hF w fun p hp => hw p (by simp [hp]), hw a (by simp), hi] at h'
            exact Bool.noConfusion h'
          exact ⟨S, hSc.trans (by norm_num), hSP, PinnedAtom.zero hF⟩
        rcases he₁ with rfl | rfl
        · exact hfinish _ j₂ h2 hF₁ fun w hw => by
            have h' := hrg0 w; rwa [his, boolBin_true, hF₁ w hw, Bool.false_xor] at h'
        · exact hfinish _ j₁ h1 hF₁ fun w hw => by
            have h' := hrg0 w; rwa [his, boolBin_true, hF₁ w hw, Bool.xor_false] at h'

/-! ### 1-Slack, 5 Observation Outputs, 0 Guess Gates -/

private def missingDigit (I : InvCircuit) (d : u64 → Bool) : Prop :=
  ∃ j ∉ guessInIndices I.c, ∀ w, d w = I.digit w j

private def forcedDigit (I : InvCircuit) (d : u64 → Bool) : Prop :=
  ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
    ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → d w = false

private lemma missingDigit_pair (I : InvCircuit) (hle : I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1))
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

/-- Shared context for the 1-slack, 5-obs, 0-guess-gate regime with two mixed outputs `rP < rQ`. -/
private structure Obs5Ctx (I : EvenParityInv) where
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

private lemma Obs5Ctx.hge5 {I : EvenParityInv} (ctx : Obs5Ctx I) :
    ∀ k : Fin 64, (wireClass I.c (I.c.outputs k)).hasGuess = true → 5 ≤ k.val :=
  le_of_hasGuess I.c
    (Finset.eq_of_subset_of_card_le ctx.h.obs_sub (by rw [ctx.hSo5, card_lowBits (n := 5) (by decide)]))

private lemma Obs5Ctx.hP5 {I : EvenParityInv} (ctx : Obs5Ctx I) : 5 ≤ ctx.P.val :=
  ctx.hge5 ctx.P (by rw [ctx.hoP, ctx.hPmix])

private lemma Obs5Ctx.hQ5 {I : EvenParityInv} (ctx : Obs5Ctx I) : 5 ≤ ctx.Q.val :=
  ctx.hge5 ctx.Q (by rw [ctx.hoQ, ctx.hQmix])

private lemma Obs5Ctx.hle {I : EvenParityInv} (ctx : Obs5Ctx I) :
    I.rs.prod ≤ 2 ^ ((guessInIndices I.c).card + 1) := by
  rw [card_guessInIndices I.c I.outputs_injective ctx.hGg0]; exact ctx.h.prod_le

private lemma Obs5Ctx.hJw {I : EvenParityInv} (ctx : Obs5Ctx I) :
    ∀ j ∈ guessInIndices I.c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ ctx.P ∧ m ≠ ctx.Q ∧
      ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j hj => by
  obtain ⟨m, hmS, hmo⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨m, ctx.hge5 m (by rw [mem_outputsOf.mp hmS]),
    (fun h' => by rw [h', ctx.hoP] at hmo; cases hmo),
    (fun h' => by rw [h', ctx.hoQ] at hmo; cases hmo), I.digit_of_output hmo⟩

private lemma Obs5Ctx.hwire {I : EvenParityInv} (ctx : Obs5Ctx I)
    (u : Wire (64 + digitWidth I.rs) I.c.size) :
    BaseAtom I.obs ctx.P ctx.Q (fun w => I.tr w u) ∨ missingDigit I.toInvCircuit (fun w => I.tr w u) ∨
      u = .gate ctx.rP ∨ u = .gate ctx.rQ ∨ ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ u = .gate k := by
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl (.obsBit p fun w => I.tr_obs w p)
  · by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, hm5, hmP, hmQ, hm⟩ := ctx.hJw j hj
      exact Or.inl (.seed m hm5 hmP hmQ fun w => by rw [I.tr_guess, hm w])
    · exact Or.inr (Or.inl ⟨j, hj, fun w => I.tr_guess w j⟩)
  · by_cases hkP : k = ctx.rP
    · exact Or.inr (Or.inr (Or.inl (congrArg Wire.gate hkP)))
    by_cases hkQ : k = ctx.rQ
    · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Wire.gate hkQ))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hkP, hkQ, rfl⟩)))

private lemma Obs5Ctx.hextra {I : EvenParityInv} (ctx : Obs5Ctx I) :
    ∀ k k' : Fin I.c.size, k ≠ ctx.rP → k ≠ ctx.rQ → k' ≠ ctx.rP → k' ≠ ctx.rQ → k = k' := by
  intro k k' hkP hkQ hk'P hk'Q
  by_contra hkk
  have hP3 : ctx.rP ∉ ({ctx.rQ, k, k'} : Finset (Fin I.c.size)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ctx.hrPQ.ne, Ne.symm hkP, Ne.symm hk'P⟩
  have hQ2 : ctx.rQ ∉ ({k, k'} : Finset (Fin I.c.size)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hkQ, Ne.symm hk'Q⟩
  have h4 : ({ctx.rP, ctx.rQ, k, k'} : Finset (Fin I.c.size)).card = 4 := by
    rw [Finset.card_insert_of_notMem hP3, Finset.card_insert_of_notMem hQ2, Finset.card_pair hkk]
  have hle4 := Finset.card_le_univ ({ctx.rP, ctx.rQ, k, k'} : Finset (Fin I.c.size))
  have := I.hsize
  rw [h4, Fintype.card_fin] at hle4
  omega

private lemma Obs5Ctx.hobsGate {I : EvenParityInv} (ctx : Obs5Ctx I)
    (k : Fin I.c.size) (hkobs : wireClass I.c (.gate k) = .obs) :
    ∃ (isX : Bool) (p q : Fin 64), ∀ w, I.tr w (.gate k) =
      boolBin isX ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val) := by
  have hPmix := ctx.hPmix
  have hQmix := ctx.hQmix
  have hkP : k ≠ ctx.rP := fun h' => by rw [h', hPmix] at hkobs; cases hkobs
  have hkQ : k ≠ ctx.rQ := fun h' => by rw [h', hQmix] at hkobs; cases hkobs
  obtain ⟨Gk⟩ := binGate_of_nonconst I.c k (by simp [hkobs])
  have ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp
    ((congrArg WireClass.hasGuess Gk.wireClass_eq.symm).trans (by rw [hkobs]))
  have hleaf : ∀ v : Wire (64 + digitWidth I.rs) I.c.size, (∀ j, v = .gate j → j < k) →
      (wireClass I.c v).hasGuess = false → ∃ i : Fin 64, v = .input (Fin.castAdd _ i) :=
    fun v hvlt hv => (wire_cases_guessFree hv).resolve_right fun ⟨j, hj, hjG⟩ => by
      have hjP : j ≠ ctx.rP := fun h' => by
        rw [h'] at hjG
        rcases Finset.mem_union.mp hjG with h'' | h'' <;> rw [mem_gatesOf.mp h''] at hPmix <;>
          cases hPmix
      have hjQ : j ≠ ctx.rQ := fun h' => by
        rw [h'] at hjG
        rcases Finset.mem_union.mp hjG with h'' | h'' <;> rw [mem_gatesOf.mp h''] at hQmix <;>
          cases hQmix
      exact lt_irrefl _ (ctx.hextra j k hjP hjQ hkP hkQ ▸ hvlt j hj)
  obtain ⟨i₁, hi₁⟩ := hleaf Gk.lhs Gk.lhs_lt hl
  obtain ⟨i₂, hi₂⟩ := hleaf Gk.rhs Gk.rhs_lt hr
  refine ⟨Gk.isXor, i₁, i₂, fun w => (Gk.trace_eq (I.env w)).trans ?_⟩
  rw [hi₁, hi₂]
  exact congrArg₂ (boolBin Gk.isXor) (I.tr_obs w i₁) (I.tr_obs w i₂)

private lemma Obs5Ctx.hpins {I : EvenParityInv} (ctx : Obs5Ctx I)
    {b c : Fin 64} (hbc : b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) :
    5 ≤ b.val ∧ ∀ x ∈ insert c (outputsOf I.c .guess), 5 ≤ x.val ∧ x ≠ b := by
  have hsub : ∀ x ∈ outputsOf I.c .guess, 5 ≤ x.val ∧ x ≠ ctx.P ∧ x ≠ ctx.Q := fun x hx => by
    have hxg := mem_outputsOf.mp hx
    refine ⟨ctx.hge5 x (by rw [hxg]), fun h' => ?_, fun h' => ?_⟩
    · rw [h', ctx.hoP, ctx.hPmix] at hxg; cases hxg
    · rw [h', ctx.hoQ, ctx.hQmix] at hxg; cases hxg
  rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨ctx.hP5, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [⟨ctx.hQ5, ctx.hPQ.symm⟩, ⟨(hsub x hx).1, (hsub x hx).2.1⟩]
  · refine ⟨ctx.hQ5, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    exacts [⟨ctx.hP5, ctx.hPQ⟩, ⟨(hsub x hx).1, (hsub x hx).2.2⟩]

private lemma Obs5Ctx.hforced {I : EvenParityInv} (ctx : Obs5Ctx I)
    {b c : Fin 64} {d : u64 → Bool} (hbc : b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P)
    (hd : forcedDigit I.toInvCircuit d) : PinnedAtom I.obs ∅ b d := by
  obtain ⟨S, hS, hSc, hS0⟩ := hd
  exact ⟨S, false, false, 0, by omega,
    fun x hx => (ctx.hpins hbc).2 x (Finset.mem_insert_of_mem (hS hx)),
    fun w _ hw => by rw [hS0 w hw]; rfl⟩

/-- Subcase 1 of `oneSlack_obs5_ordered_impossible`: the earliest mixed gate `r₀` is output `rP`. -/
private lemma oneSlack_obs5_outputFirst {I : EvenParityInv} (ctx : Obs5Ctx I)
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
    ⟨_, hTc, fun x hx => (ctx.hpins (Or.inr ⟨rfl, rfl⟩)).2 x (hT hx), hu⟩
  have hkillObs : ∀ {b c : Fin 64} {T : Finset (Fin 64)},
      (b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) →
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
      (fun h' => ((ctx.hpins (Or.inr ⟨rfl, rfl⟩)).2 _ (hT h')).2 rfl)
      (fun x hx => ((ctx.hpins (Or.inr ⟨rfl, rfl⟩)).2 x (hT hx)).1) hTc hf hg isX heq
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
    exact hkillObs (Or.inl ⟨rfl, rfl⟩) (hS.trans (Finset.subset_insert _ _)) (by omega) p q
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
      BaseAtom I.obs ctx.P ctx.Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
        (∀ w, I.tr w u = w.getLsbD ctx.P.val) ∨ forcedDigit I.toInvCircuit (fun w => I.tr w u) ∨
        ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ k < ctx.rQ ∧ u = .gate k := by
    intro u hult
    rcases ctx.hwire u with hu | hu | rfl | rfl | ⟨k, hkP, hkQ, rfl⟩
    · exact Or.inl hu
    · rcases hmiss _ hu with hu | hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
    · exact Or.inr (Or.inr (Or.inl (I.tr_gate_of_output ctx.hoP)))
    · exact absurd (hult ctx.rQ rfl) (lt_irrefl _)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hkP, hkQ, hult k rfl, rfl⟩)))
  obtain ⟨X, hX, hin⟩ : ∃ X : u64 → Bool,
      ((∀ w, X w = boolBin isXL ((I.obs w).getLsbD p.val) ((I.obs w).getLsbD q.val)) ∨
        (p = q ∧ isXL = false ∧ ((∃ c : Bool, ∀ w, X w = c) ∨
          (∃ (isX : Bool) (p' q' : Fin 64), ∀ w, X w =
            boolBin isX ((I.obs w).getLsbD p'.val) ((I.obs w).getLsbD q'.val)) ∨
          ∃ (isXN : Bool) (a b : u64 → Bool),
            (BaseAtom I.obs ctx.P ctx.Q a ∨ (∀ w, a w = α w) ∨ (∀ w, a w = w.getLsbD ctx.P.val) ∨
              forcedDigit I.toInvCircuit a) ∧
            (BaseAtom I.obs ctx.P ctx.Q b ∨ (∀ w, b w = α w) ∨ (∀ w, b w = w.getLsbD ctx.P.val) ∨
              forcedDigit I.toInvCircuit b) ∧
            ∀ w, X w = boolBin isXN (a w) (b w)))) ∧
      ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rQ) →
        BaseAtom I.obs ctx.P ctx.Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
          (∀ w, I.tr w u = w.getLsbD ctx.P.val) ∨ forcedDigit I.toInvCircuit (fun w => I.tr w u) ∨
          ∀ w, I.tr w u = X w := by
    by_cases hex : ∃ k, k ≠ ctx.rP ∧ k ≠ ctx.rQ ∧ k < ctx.rQ
    swap
    · refine ⟨_, Or.inl fun _ => rfl, fun u hult => ?_⟩
      rcases hcls u hult with hu | hu | hu | hu | ⟨k, hkP, hkQ, hklt, _⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inl hu))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
      · exact absurd ⟨k, hkP, hkQ, hklt⟩ hex
    obtain ⟨kX, hkXP, hkXQ, hkXlt⟩ := hex
    refine ⟨fun w => I.tr w (.gate kX), ?_, fun u hult => ?_⟩
    · rcases hLX with ⟨rfl, rfl⟩ | ⟨k, hkP, hkQ, hk⟩
      swap
      · exact Or.inl fun w => by rw [← hLe w, hk, ctx.hextra k kX hkP hkQ hkXP hkXQ]
      refine Or.inr ⟨rfl, rfl, ?_⟩
      cases hc : wireClass I.c (.gate kX) with
      | mk ho hg =>
        cases ho <;> cases hg
        · exact Or.inl ⟨I.tr 0#64 (.gate kX), fun w =>
            trace_const_of_empty_support I.c _ hc (I.env w) (I.env 0#64)⟩
        · exact absurd (Finset.card_eq_zero.mp ctx.hGg0 ▸ mem_gatesOf.mpr hc) (Finset.notMem_empty kX)
        · exact Or.inr (Or.inl (ctx.hobsGate kX hc))
        · obtain ⟨GN⟩ := binGate_of_nonconst I.c kX (by rw [hc]; intro h'; cases h')
          have hinN : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < kX) →
              BaseAtom I.obs ctx.P ctx.Q (fun w => I.tr w u) ∨ (∀ w, I.tr w u = α w) ∨
                (∀ w, I.tr w u = w.getLsbD ctx.P.val) ∨
                forcedDigit I.toInvCircuit (fun w => I.tr w u) := by
            intro u hult
            rcases hcls u fun k hk => lt_trans (hult k hk) hkXlt with
              hu | hu | hu | hu | ⟨k, hkP, hkQ, -, rfl⟩
            · exact Or.inl hu
            · exact Or.inr (Or.inl hu)
            · exact Or.inr (Or.inr (Or.inl hu))
            · exact Or.inr (Or.inr (Or.inr hu))
            · exact absurd (ctx.hextra k kX hkP hkQ hkXP hkXQ ▸ hult k rfl) (lt_irrefl _)
          exact Or.inr (Or.inr ⟨GN.isXor, _, _, hinN _ GN.lhs_lt, hinN _ GN.rhs_lt,
            fun w => GN.trace_eq (I.env w)⟩)
    · rcases hcls u hult with hu | hu | hu | hu | ⟨k, hkP, hkQ, _, rfl⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inl hu))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr fun w => by rw [ctx.hextra k kX hkP hkQ hkXP hkXQ])))
  have hunit : p = q → isXL = false → ∀ {a : u64 → Bool},
      (BaseAtom I.obs ctx.P ctx.Q a ∨ (∀ w, a w = α w) ∨ (∀ w, a w = w.getLsbD ctx.P.val) ∨
        forcedDigit I.toInvCircuit a) →
      ∃ T ⊆ outputsOf I.c .guess, T.card ≤ 1 ∧ PinnedAtom I.obs T ctx.Q a := by
    rintro rfl rfl a (ha | ha | ha | ⟨S, hS, hSc, hS0⟩)
    · exact ⟨∅, Finset.empty_subset _, by simp, ha.pinned (Or.inr rfl) ∅⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, .seed ctx.hP5 ctx.hPQ true p fun w => ?_⟩
      rw [ha w, hPeq w, boolBin_false, Bool.and_self, Bool.true_and]
      exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
    · exact ⟨∅, Finset.empty_subset _, by simp, .seed ctx.hP5 ctx.hPQ false 0 fun w => by
        rw [ha w, Bool.false_and, Bool.xor_false]⟩
    · exact ⟨S, hS, hSc, .zero hS0⟩
  have hPsmall : SmallPinnedAtom I.obs ctx.Q (fun w => w.getLsbD ctx.P.val) :=
    PinnedAtom.small (.seed ctx.hP5 ctx.hPQ false 0 fun w => by rw [Bool.false_and, Bool.xor_false])
  have hforcedQ : ∀ {d g : u64 → Bool}, forcedDigit I.toInvCircuit d →
      (BaseAtom I.obs ctx.P ctx.Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = w.getLsbD ctx.P.val) ∨
        forcedDigit I.toInvCircuit g ∨ ∀ w, g w = X w) → ∀ isX : Bool,
      (∀ w, w.getLsbD ctx.Q.val = boolBin isX (d w) (g w)) → False := by
    intro d g hd hg isX heq
    have hdS := (ctx.hforced (Or.inr ⟨rfl, rfl⟩) hd).small
    obtain ⟨S, hS, hSc, hS0⟩ := hd
    have hS' : S ⊆ insert ctx.P (outputsOf I.c .guess) := hS.trans (Finset.subset_insert _ _)
    have hQg := forcedGate_eq hS0 isX heq
    rcases hg with hg | hg | hg | hg | hg
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (hg.pinned (Or.inr rfl) ∅).small isX heq
    · refine hkillObs (Or.inr ⟨rfl, rfl⟩) (Finset.insert_subset_insert ctx.P hS)
        ((Finset.card_insert_le _ _).trans (by omega)) p q (fun x y => !boolBin isXL x y)
        fun w hw => ?_
      have h' := hPeq w
      rw [hw ctx.P (Finset.mem_insert_self ctx.P S)] at h'
      rw [hQg w fun x hx => hw x (Finset.mem_insert_of_mem hx), hg w]
      exact (by decide : ∀ a l : Bool, true = (l ^^ a) → a = !l) _ _ h'
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (pred_of_pointwise hPsmall hg) isX heq
    · exact pinnedGate_ne_highBit hobs ctx.hQ5 hdS (ctx.hforced (Or.inr ⟨rfl, rfl⟩) hg).small isX heq
    rcases hX with hXL | ⟨rfl, rfl, ⟨c, hc⟩ | ⟨isX', p', q', hXo⟩ | ⟨isXN, a, b, ha, hb, hXe⟩⟩
    · exact hkillObs (Or.inr ⟨rfl, rfl⟩) hS' (by omega) p q (boolBin isXL) fun w hw => by
        rw [hQg w hw, hg w, hXL w]
    · exact hkillObs (Or.inr ⟨rfl, rfl⟩) hS' (by omega) p p (fun _ _ => c) fun w hw => by
        rw [hQg w hw, hg w, hc w]
    · exact hkillObs (Or.inr ⟨rfl, rfl⟩) hS' (by omega) p' q' (boolBin isX') fun w hw => by
        rw [hQg w hw, hg w, hXo w]
    · obtain ⟨Ta, hTa, hTac, hua⟩ := hunit rfl rfl ha
      obtain ⟨Tb, hTb, hTbc, hub⟩ := hunit rfl rfl hb
      have hsubT : ∀ {x}, x ∈ S ∨ x ∈ Ta ∨ x ∈ Tb → x ∈ S ∪ Ta ∪ Tb := fun {x} hx => by
        rcases hx with h' | h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h')
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
        · exact Finset.mem_union_right _ h'
      refine hkillT
        ((Finset.union_subset (Finset.union_subset hS hTa) hTb).trans (Finset.subset_insert _ _))
        (by have := Finset.card_union_le (S ∪ Ta) Tb; have := Finset.card_union_le S Ta; omega)
        (hua.mono fun x hx => hsubT (Or.inr (Or.inl hx)))
        (hub.mono fun x hx => hsubT (Or.inr (Or.inr hx))) isXN fun w hw => ?_
      rw [hQg w fun x hx => hw x (hsubT (Or.inl hx)), hg w, hXe w]
  have hnf : ∀ {u : u64 → Bool}, (BaseAtom I.obs ctx.P ctx.Q u ∨ (∀ w, u w = α w) ∨
      (∀ w, u w = w.getLsbD ctx.P.val) ∨ forcedDigit I.toInvCircuit u ∨ ∀ w, u w = X w) →
      ¬forcedDigit I.toInvCircuit u → BaseAtom I.obs ctx.P ctx.Q u ∨ (∀ w, u w = α w) ∨
        (∀ w, u w = w.getLsbD ctx.P.val) ∨ ∀ w, u w = X w := fun hu hnu => by
    rcases hu with hu | hu | hu | hu | hu
    exacts [Or.inl hu, Or.inr (Or.inl hu), Or.inr (Or.inr (Or.inl hu)), absurd hu hnu,
      Or.inr (Or.inr (Or.inr hu))]
  have hf := hin _ GQ.lhs_lt
  have hg := hin _ GQ.rhs_lt
  by_cases hfF : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.lhs)
  · exact hforcedQ (g := fun w => I.tr w GQ.rhs) hfF hg GQ.isXor hgQ
  by_cases hgF : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.rhs)
  · exact hforcedQ (g := fun w => I.tr w GQ.lhs) hgF hf GQ.isXor fun w => by rw [hgQ w, boolBin_comm]
  refine outputFirst_narrow_impossible hobs ctx.hP5 ctx.hQ5 ctx.hPQ isXL GQ.isXor hPeq ?_
    (hnf hf hfF) (hnf hg hgF) hgQ
  rcases hX with hXL | ⟨rfl, rfl, ⟨c, hc⟩ | ⟨isX', p', q', hXo⟩ | ⟨isXN, a, b, ha, hb, hXe⟩⟩
  · exact Or.inl hXL
  · exact Or.inr ⟨rfl, rfl, Or.inl (.const c hc)⟩
  · exact Or.inr ⟨rfl, rfl, Or.inl (pred_of_pointwise (.obs1 (Obs1.of_boolBin isX' p' q')) hXo)⟩
  have hXkill : ∀ {a' b' : u64 → Bool} (isX' : Bool), forcedDigit I.toInvCircuit a' →
      (BaseAtom I.obs ctx.P ctx.Q b' ∨ (∀ w, b' w = α w) ∨ (∀ w, b' w = w.getLsbD ctx.P.val) ∨
        forcedDigit I.toInvCircuit b') → (∀ w, X w = boolBin isX' (b' w) (a' w)) → False := by
    rintro a' b' isX' ⟨Sa, hSa, hSac, hSa0⟩ hb' hXe'
    obtain ⟨Tb, hTb, hTbc, hub⟩ := hunit rfl rfl hb'
    have hXs : SmallPinnedAtom I.obs ctx.Q X := hsmall
      ((Finset.union_subset hSa hTb).trans (Finset.subset_insert _ _))
      ((Finset.card_union_le _ _).trans (by omega))
      (.bin_zero (fun w hw => hSa0 w fun x hx => hw x (Finset.subset_union_left hx))
        (hub.mono Finset.subset_union_right) isX' hXe')
    have hu : ∀ {u : u64 → Bool}, (BaseAtom I.obs ctx.P ctx.Q u ∨ (∀ w, u w = α w) ∨
        (∀ w, u w = w.getLsbD ctx.P.val) ∨ ∀ w, u w = X w) → SmallPinnedAtom I.obs ctx.Q u := by
      intro u hu
      rcases hu with hu | hu | hu | hu
      · exact (hu.pinned (Or.inr rfl) ∅).small
      · obtain ⟨T', hT', hT'c, hT⟩ := hunit rfl rfl (Or.inr (Or.inl hu))
        exact hsmall (hT'.trans (Finset.subset_insert _ _)) (by omega) hT
      · exact pred_of_pointwise hPsmall hu
      · exact pred_of_pointwise hXs hu
    exact pinnedGate_ne_highBit hobs ctx.hQ5 (hu (hnf hf hfF)) (hu (hnf hg hgF)) GQ.isXor hgQ
  have hnfN : ∀ {u : u64 → Bool}, (BaseAtom I.obs ctx.P ctx.Q u ∨ (∀ w, u w = α w) ∨
      (∀ w, u w = w.getLsbD ctx.P.val) ∨ forcedDigit I.toInvCircuit u) →
      ¬forcedDigit I.toInvCircuit u → BaseAtom I.obs ctx.P ctx.Q u ∨ (∀ w, u w = α w) ∨
        ∀ w, u w = w.getLsbD ctx.P.val := fun hu hnu => by
    rcases hu with hu | hu | hu | hu
    exacts [Or.inl hu, Or.inr (Or.inl hu), Or.inr (Or.inr hu), absurd hu hnu]
  by_cases haF : forcedDigit I.toInvCircuit a
  · exact (hXkill isXN haF hb fun w => by rw [hXe w, boolBin_comm]).elim
  by_cases hbF : forcedDigit I.toInvCircuit b
  · exact (hXkill isXN hbF ha hXe).elim
  exact Or.inr ⟨rfl, rfl, Or.inr ⟨isXN, a, b, hnfN ha haF, hnfN hb hbF, hXe⟩⟩

/-- Subcase 2 of `oneSlack_obs5_ordered_impossible`: the earliest mixed gate `r₀ < rP` is internal. -/
private lemma oneSlack_obs5_mixFirst {I : EvenParityInv} (ctx : Obs5Ctx I)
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
      (b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) →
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
      ∀ {b c : Fin 64}, (b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) → PinnedAtom I.obs ∅ b x := by
    rintro x (hx | hx) b c hbc
    · exact hx.pinned (hbc.imp And.left And.left) ∅
    · exact ctx.hforced hbc hx
  have hclass : ∀ {b c : Fin 64} {T : Finset (Fin 64)} {x : u64 → Bool},
      (b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) → PinnedAtom I.obs T b α →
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
      exact .seed hc.1 hc.2 false 0 fun w => by rw [hx w, Bool.false_and, Bool.xor_false]
  have hliftP : ∀ {x : u64 → Bool}, (BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨
      (∀ w, x w = I.tr w (.gate r₀)) ∨ forcedDigit I.toInvCircuit x) →
      BaseAtom I.obs ctx.P ctx.Q x ∨ (∀ w, x w = α w) ∨ (∀ w, x w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit x ∨ ∀ w, x w = w.getLsbD ctx.Q.val :=
    fun hx => hx.imp_right (Or.imp_right (Or.imp_right Or.inl))
  by_cases hNα : ∀ w, I.digit w j₀ = α w
  swap
  · have hNU : ∀ {b c : Fin 64}, (b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) →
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
        rcases hbc with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> assumption
    have hinPU : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < ctx.rP) →
        (∀ {b c : Fin 64}, (b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) →
          PinnedAtom I.obs ∅ b (fun w => I.tr w u)) ∨ ∀ w, I.tr w u = α w := by
      intro u hult
      rcases hinP' u hult with hu | hu | hu | hu
      · exact Or.inl fun hbc => hU (Or.inl hu) hbc
      · exact Or.inr hu
      · exact Or.inl fun hbc => pred_of_pointwise (hNU hbc) hu
      · exact Or.inl fun hbc => hU (Or.inr hu) hbc
    have hαQ : PinnedAtom I.obs (insert ctx.P ∅) ctx.Q α := by
      rcases hinPU _ GP.lhs_lt with hu | hu <;> rcases hinPU _ GP.rhs_lt with hv | hv
      · exact (pinnedGate_ne_highBit hobs ctx.hP5 (hu (Or.inl ⟨rfl, rfl⟩)).small
          (hv (Or.inl ⟨rfl, rfl⟩)).small GP.isXor hgP).elim
      · exact pinnedAtom_solve hobs ctx.hP5 (by simp) (by simp) (hu (Or.inr ⟨rfl, rfl⟩)) GP.isXor
          fun w _ => by rw [hgP w, hv w, boolBin_comm]
      · exact pinnedAtom_solve hobs ctx.hP5 (by simp) (by simp) (hv (Or.inr ⟨rfl, rfl⟩)) GP.isXor
          fun w _ => by rw [hgP w, hu w]
      · cases hX : GP.isXor
        · exact .seed ctx.hP5 ctx.hPQ false 0 fun w => by
            have h' := hgP w
            rw [hX, hu w, hv w, boolBin_false, Bool.and_self] at h'
            rw [h', Bool.false_and, Bool.xor_false]
        · exact (not_const_highBit ctx.P false fun w => by
            rw [hgP w, hX, hu w, hv w, boolBin_true, Bool.xor_self]).elim
    have hQin := fun u (hult : ∀ k, u = .gate k → k < ctx.rQ) => hclass (Or.inr ⟨rfl, rfl⟩) hαQ
      ((hNU (Or.inr ⟨rfl, rfl⟩)).mono (Finset.empty_subset _)) (hinQ' u hult)
    exact hkillT (Or.inr ⟨rfl, rfl⟩) (Finset.insert_subset_insert ctx.P (Finset.empty_subset _))
      (by simp) (hQin _ GQ.lhs_lt) (hQin _ GQ.rhs_lt) GQ.isXor fun w _ => hgQ w
  have hNα' : ∀ w, I.tr w (.gate r₀) = boolBin G₀.isXor ((I.obs w).getLsbD i.val) (α w) :=
    fun w => by rw [hN w, hNα w]
  have hsolve : ∀ {b c : Fin 64} {S : Finset (Fin 64)} {v : u64 → Bool},
      (b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) → S ⊆ outputsOf I.c .guess → S.card ≤ 1 →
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
        exact (by decide : ∀ x : Bool, (x ^^ !x) = true) _⟩
  have hforcedIn : ∀ {b c : Fin 64} {d e : u64 → Bool},
      (b = ctx.P ∧ c = ctx.Q ∨ b = ctx.Q ∧ c = ctx.P) → forcedDigit I.toInvCircuit d →
      (BaseAtom I.obs ctx.P ctx.Q e ∨ (∀ w, e w = α w) ∨ (∀ w, e w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit e ∨ ∀ w, e w = w.getLsbD b.val) → ∀ isX : Bool,
      (∀ w, w.getLsbD c.val = boolBin isX (d w) (e w)) → ∀ {f g : u64 → Bool},
      (BaseAtom I.obs ctx.P ctx.Q f ∨ (∀ w, f w = α w) ∨ (∀ w, f w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit f ∨ ∀ w, f w = w.getLsbD c.val) →
      (BaseAtom I.obs ctx.P ctx.Q g ∨ (∀ w, g w = α w) ∨ (∀ w, g w = I.tr w (.gate r₀)) ∨
        forcedDigit I.toInvCircuit g ∨ ∀ w, g w = w.getLsbD c.val) → ∀ isX' : Bool,
      (∀ w, w.getLsbD b.val = boolBin isX' (f w) (g w)) → False := by
    intro b c d e hbc hd he isX heq f g hf hg isX' heq'
    have hcb : c = ctx.P ∧ b = ctx.Q ∨ c = ctx.Q ∧ b = ctx.P :=
      hbc.elim (fun h' => Or.inr ⟨h'.2, h'.1⟩) (fun h' => Or.inl ⟨h'.2, h'.1⟩)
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
        (PinnedAtom.seed hb.1 hb.2 false 0 fun w => by
          rw [he w, Bool.false_and, Bool.xor_false]).small isX heq
  have hP1 := hinP' _ GP.lhs_lt
  have hP2 := hinP' _ GP.rhs_lt
  have hQ1 := hinQ' _ GQ.lhs_lt
  have hQ2 := hinQ' _ GQ.rhs_lt
  by_cases h1 : forcedDigit I.toInvCircuit (fun w => I.tr w GP.lhs)
  · exact hforcedIn (Or.inr ⟨rfl, rfl⟩) h1 (hliftP hP2) GP.isXor hgP hQ1 hQ2 GQ.isXor hgQ
  by_cases h2 : forcedDigit I.toInvCircuit (fun w => I.tr w GP.rhs)
  · exact hforcedIn (Or.inr ⟨rfl, rfl⟩) h2 (hliftP hP1) GP.isXor
      (fun w => by rw [hgP w, boolBin_comm]) hQ1 hQ2 GQ.isXor hgQ
  by_cases h3 : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.lhs)
  · exact hforcedIn (Or.inl ⟨rfl, rfl⟩) h3 hQ2 GQ.isXor hgQ (hliftP hP1) (hliftP hP2) GP.isXor hgP
  by_cases h4 : forcedDigit I.toInvCircuit (fun w => I.tr w GQ.rhs)
  · exact hforcedIn (Or.inl ⟨rfl, rfl⟩) h4 hQ1 GQ.isXor (fun w => by rw [hgQ w, boolBin_comm])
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

private lemma oneSlack_obs5_ordered_impossible {I : EvenParityInv} (ctx : Obs5Ctx I) : False := by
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

private lemma oneSlack_obs5_impossible (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit)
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

private lemma oneSlack_impossible_even (I : EvenParityInv) (h : EvenOneSlack I.toInvCircuit) :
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

/-! ### Main Even-Parity Theorem -/

/-- No 3-gate GF(2) inverter with at most `2 ^ 58` guesses exists for any observation function
satisfying `EvenParityObsProps`. -/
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
