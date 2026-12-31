module

public import Minecraft.Decoration.Definition
public import Minecraft.Decoration.DontHave3Gates.ObsCerts
import Minecraft.Decoration.DontHave3Gates.CircuitModel
import Minecraft.Decoration.DontHave3Gates.RadixForcing
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

open Cslib.Circuits

/-!
# Odd-Parity 3-Gate Impossibility (`chunkX + chunkZ` odd)

When `chunkX + chunkZ` is odd, `decorationObs chunkX chunkZ w` copies bits `0..3` verbatim and
flips bit `4` (`obs[4] = !w[4]`). Recovering bit `4` without guessing consumes a `const 1` gate
and an `obs` XOR gate, leaving only one gate for the remaining bits.

Thus any hypothetical 3-gate `2 ^ 58`-guess decoder falls into one of two regimes
(`classify_circuit_odd`):
1. `OddCovered`: 58 guess outputs with `rs.prod = 2 ^ 58` (0 slack).
2. `OddOneSlack`: 57 guess outputs, `outputsOf .obs = lowBits 4`, and 3 mixed outputs (1 slack).

Both regimes contradict `OddParityObsProps`, yielding `oddParity_3_2pow58_impossible` and
`example_1_0`.
-/

structure OddParityInv extends InvCircuit where
  hobs : OddParityObsProps obs
  hsize : c.size ≤ 3
  hle : rs.prod ≤ 2 ^ 58

/-! ### Odd-Parity Observation Barriers -/

lemma obs_not_ne_hiBit {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i k : Fin 64) (hk5 : 5 ≤ k.val) :
    ¬ ∀ w : u64, (!(obs w).getLsbD i.val) = w.getLsbD k.val := by
  intro h
  obtain ⟨w, hk, hi⟩ := hobs.hiBit_zero_obs_false k i hk5
  have hw := h w
  rw [hi, Bool.not_false, hk] at hw
  exact Bool.noConfusion hw

lemma obs_and_ne_xor_highBits_odd {obs : u64 → u64} (hobs : OddParityObsProps obs)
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

lemma obs_ne_xor_seedBits_odd {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (i a m : Fin 64) (hpos : 4 ≤ a.val ∨ 4 ≤ m.val)
    (h : ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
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
    · exact hobs.obs_ne_xor_lowHighBits hobs.low_lt4 i m a (by omega) ha4 fun w => by rw [h w, Bool.xor_comm]
  · exact hobs.obs_ne_xor_lowHighBits hobs.low_lt4 i a m (by omega) (by omega) h

lemma obs_xor_and_ne_highBit_odd {obs : u64 → u64} (hobs : OddParityObsProps obs)
    (l i x : Fin 64) (hx : 4 ≤ x.val) (Y : u64 → Bool) :
    ¬ ∀ w : u64, ((obs w).getLsbD l.val ^^ ((obs w).getLsbD i.val && Y w)) = w.getLsbD x.val := by
  intro h
  obtain ⟨w, hne, hi⟩ := hobs.highBit_ne_and_zero l i x hx
  have hw := h w
  rw [hi, Bool.false_and, Bool.xor_false] at hw
  exact hne hw

/-! ### Obs-Only Output Classification -/

lemma high_obs_output_is_gate (I : OddParityInv) :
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

lemma obsGate_high_output_eq_four_or_tripleXor (I : OddParityInv) {k : Fin 64} {r : Fin I.c.size}
    (hk : 4 ≤ k.val) (hout : I.c.outputs k = .gate r) (hr : r ∈ gatesOf I.c .obs)
    (hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < r)).card ≤ 1) :
    (k.val = 4 ∧ ∃ s ∈ gatesOf I.c .const, s < r) ∨
    (∃ s ∈ gatesOf I.c .obs, s < r ∧
      ∃ l i j : Fin 64,
        (∀ w : u64, I.tr w (.gate s) = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∧
        (∀ w : u64, w.getLsbD k.val =
          ((I.obs w).getLsbD l.val ^^ ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)))) := by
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
    · exact (I.hobs.obs_and_ne_highBit l k hk _ fun w => by
        rw [hlu w, hisXor, boolBin_false]).elim
    rcases hLeaf u hu with ⟨i, hf⟩ | ⟨s, hsC, hsr, b, hf⟩ | ⟨i, j, hf⟩ |
        ⟨s, hsO, hsr, i, j, hsVal, hf⟩
    · exact (I.hobs.obs_xor_obs_ne_highBit l i k hk fun w => by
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
    · exact (obs_xor_and_ne_highBit_odd I.hobs l i k hk _ fun w => by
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
    · exact (not_const_highBit k b fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (I.hobs.obs_and_ne_highBit i k hk (fun w => (I.obs w).getLsbD j.val) fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
    · exact (I.hobs.obs_xor_obs_ne_highBit i j k hk fun w => by
        rw [hval w, hisXor, hsEq, hs'Eq, boolBin_false, Bool.and_self, hf w]).elim
  · exact (not_const_highBit k false fun w => by
      rw [hval w, hisXor, hsEq, hs'Eq, boolBin_true, Bool.xor_self]).elim

lemma obs_high_output_pair_impossible (I : OddParityInv) {ka kb : Fin 64} {ra rb : Fin I.c.size}
    (hka : 4 ≤ ka.val) (hkb : 4 ≤ kb.val) (hkab : ka ≠ kb)
    (houta : I.c.outputs ka = .gate ra) (houtb : I.c.outputs kb = .gate rb)
    (hra : ra ∈ gatesOf I.c .obs) (hrb : rb ∈ gatesOf I.c .obs) (hlt : ra < rb) : False := by
  have hlt' : ra.val < rb.val := hlt
  have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt I.hsize
  have hsmall : ((gatesOf I.c .const ∪ gatesOf I.c .obs).filter (fun s => s < ra)).card ≤ 1 :=
    Finset.card_le_one.mpr fun s hs s' hs' => by
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)
  rcases obsGate_high_output_eq_four_or_tripleXor I hka houta hra hsmall with
      ⟨hka4, κ, hκ, hκlt⟩ | ⟨s, -, hslt, l, i, j, hsval, hraVal⟩
  · have hκlt' : κ.val < ra.val := hκlt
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
        · exact I.hobs.obs_xor_obs_ne_highBit p q kb hkb fun w => by rw [heq w, I.tr_obs]
        · cases hb0 : b₀
          · obtain ⟨w, hlow, hp⟩ := I.hobs.highBit_zero_obs_true hkb p
            have hw := heq w
            rw [hκval w, hb0, Bool.xor_false, hp, hlow] at hw
            exact Bool.noConfusion hw
          · exact obs_not_ne_hiBit I.hobs p kb hkb5 fun w => by
              rw [heq w, hκval w, hb0, Bool.xor_true]
        · exact I.hobs.obs_bin_seedBit_impossible hkb (by decide : 4 ≤ (4 : Fin 64).val) true
            fun w => by rw [heq w, hraval w]; rfl
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact hObsOther p v' hv'W fun w => by rw [htrB w, boolBin_true, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact hObsOther p v (.inr hv) fun w => by rw [htrB w, boolBin_true, I.tr_obs, Bool.xor_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD_self kb] at h0
      exact Bool.noConfusion h0
    | false =>
      rcases hvW with ⟨p, rfl⟩ | hv
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w v') fun w => by
          rw [htrB, boolBin_false, I.tr_obs]
      rcases hv'W with ⟨p, rfl⟩ | hv'
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w v) fun w => by
          rw [htrB, boolBin_false, I.tr_obs, Bool.and_comm]
      have h0 := htrB 0#64
      rw [hsame v hv, hsame v' hv', ← htrB, BitVec.getLsbD_zero, twoPow_getLsbD_self kb] at h0
      exact Bool.noConfusion h0
  · have hslt' : s.val < ra.val := hslt
    obtain ⟨G⟩ := binGate_of_nonconst I.c rb (by simp [mem_gatesOf.mp hrb])
    have ⟨hl, hr'⟩ := Bool.or_eq_false_iff.mp
      ((congrArg WireClass.hasGuess G.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hrb]))
    obtain ⟨isXor, v, v', hvlt, hv'lt, _, htr⟩ := G
    dsimp only at hl hr'
    have htrB : ∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w v) (I.tr w v') :=
      fun w => (I.tr_gate_of_output houtb w).symm.trans (htr (I.env w))
    have hinput : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ g : Fin I.c.size, u = .gate g → g < rb) → (wireClass I.c u).hasGuess = false →
        (∃ p : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD p.val) ∨
          (∀ w : u64, I.tr w u = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∨
          ∀ w : u64, I.tr w u = w.getLsbD ka.val := by
      intro u hult hu
      rcases wire_cases_guessFree hu with ⟨p, rfl⟩ | ⟨g, rfl, _⟩
      · exact Or.inl ⟨p, fun w => I.tr_obs w p⟩
      · have hglt : g.val < rb.val := hult g rfl
        by_cases hg0 : g.val = 0
        · rw [show g = s from Fin.ext (by omega)]
          exact Or.inr (Or.inl hsval)
        · rw [show g = ra from Fin.ext (by omega)]
          exact Or.inr (Or.inr (I.tr_gate_of_output houta))
    have hobsIn : ∀ {u u' : Wire (64 + digitWidth I.rs) I.c.size},
        (∃ p : Fin 64, ∀ w : u64, I.tr w u = (I.obs w).getLsbD p.val) →
        ((∃ p : Fin 64, ∀ w : u64, I.tr w u' = (I.obs w).getLsbD p.val) ∨
          (∀ w : u64, I.tr w u' = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) ∨
          ∀ w : u64, I.tr w u' = w.getLsbD ka.val) →
        (∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w u) (I.tr w u')) → False := by
      rintro u u' ⟨p, hp⟩ hu' heq
      cases isXor
      · exact I.hobs.obs_and_ne_highBit p kb hkb (fun w => I.tr w u') fun w => by
          rw [heq w, boolBin_false, hp w]
      rcases hu' with ⟨q, hq⟩ | hX | hK
      · exact I.hobs.obs_xor_obs_ne_highBit p q kb hkb fun w => by
          rw [heq w, boolBin_true, hp w, hq w]
      · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p l kb ka hkb hka hkab.symm fun w => by
          rw [heq w, hraVal w, boolBin_true, hp w, hX w]
          exact (by decide : ∀ a b c : Bool, (a ^^ b) = ((a ^^ c) ^^ (b ^^ c))) _ _ _
      · exact I.hobs.obs_bin_seedBit_impossible hkb hka true fun w => by
          rw [heq w, hp w, hK w]
    have hxorIn : ∀ {u u' : Wire (64 + digitWidth I.rs) I.c.size},
        (∀ w : u64, I.tr w u = ((I.obs w).getLsbD i.val ^^ (I.obs w).getLsbD j.val)) →
        (∀ w : u64, I.tr w u' = w.getLsbD ka.val) →
        (∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w u) (I.tr w u')) → False := by
      intro u u' hX hK heq
      cases isXor
      · exact highBit_ne_bit_and hkab (fun w => I.tr w u) fun w => by
          rw [heq w, hK w, boolBin_false, Bool.and_comm]
      · obtain ⟨w, hk0, hl1⟩ := I.hobs.highBit_zero_obs_true hkb l
        have h := heq w
        rw [hX w, hK w, hraVal w, boolBin_true, hk0, hl1] at h
        exact (by decide : ∀ a : Bool, false ≠ (a ^^ (true ^^ a))) _ h
    have hcomm : ∀ w : u64, w.getLsbD kb.val = boolBin isXor (I.tr w v') (I.tr w v) := fun w => by
      rw [htrB w, boolBin_comm]
    rcases hinput v hvlt hl with hv | hv | hv
    · exact hobsIn hv (hinput v' hv'lt hr') htrB
    all_goals rcases hinput v' hv'lt hr' with hv' | hv' | hv'
    · exact hobsIn hv' (Or.inr (Or.inl hv)) hcomm
    · cases isXor
      · exact I.hobs.obs_xor_obs_ne_highBit i j kb hkb fun w => by
          rw [htrB w, hv w, hv' w, boolBin_false, Bool.and_self]
      · exact not_const_highBit kb false fun w => by
          rw [htrB w, hv w, hv' w, boolBin_true, Bool.xor_self]
    · exact hxorIn hv hv' htrB
    · exact hobsIn hv' (Or.inr (Or.inr hv)) hcomm
    · exact hxorIn hv' hv hcomm
    · exact highBit_ne_boolBin_bits hkab hkab isXor fun w => by rw [htrB w, hv w, hv' w]

lemma obsGate_size1_ne_xor_highSeedBits (I : OddParityInv)
    {r' : Fin I.c.size} (hr'O : r' ∈ gatesOf I.c .obs)
    (hGo : (gatesOf I.c .obs).card = 1) {a m : Fin 64} (ha : 4 ≤ a.val) (hm : 4 ≤ m.val)
    (ham : a ≠ m)
    (hval : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val)) : False := by
  have hnotConst := const_ne_xor_bits ham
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
    · exact obs_and_ne_xor_highBits_odd I.hobs p q a m ham ha hm fun w => by
        simpa [hp w, hq w, boolBin_false] using hbin w
    · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits p q a m ha hm ham fun w => by
        simpa [hp w, hq w, boolBin_true] using hbin w
  · exact hobsConst isXor p b₂ fun w => by simpa [hp w, hb₂ w] using hbin w
  · exact hobsConst isXor q b₁ fun w => by
      rw [boolBin_comm]; simpa [hb₁ w, hq w] using hbin w
  · exact hnotConst (boolBin isXor b₁ b₂) fun w => by simpa [hb₁ w, hb₂ w] using hbin w

/-! ### Circuit Classification and Regime Elimination -/

lemma classify_circuit_odd (I : OddParityInv) :
    OddCovered I.toInvCircuit ∨ OddOneSlack I.toInvCircuit := by
  have hsize := I.hsize
  have hle := I.hle
  have hinj := I.outputs_injective
  have hcap : 2 ^ (outputsOf I.c .guess).card ≤ I.rs.prod := I.toInvCircuit.two_pow_outputsOf_guess_le
  have hsum := I.toInvCircuit.card_outputs_classes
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
  by_cases hT2 : 2 ≤ T.card
  · obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨r₁, hr₁, ho₁⟩ := high_obs_output_is_gate I k₁ hk₁
    obtain ⟨r₂, hr₂, ho₂⟩ := high_obs_output_is_gate I k₂ hk₂
    have h4₁ := (Finset.mem_filter.mp hk₁).2
    have h4₂ := (Finset.mem_filter.mp hk₂).2
    rcases lt_trichotomy r₁ r₂ with h | rfl | h
    · exact (obs_high_output_pair_impossible I h4₁ h4₂ hne ho₁ ho₂ hr₁ hr₂ h).elim
    · exact (hne (I.outputs_injective (ho₁.trans ho₂.symm))).elim
    · exact (obs_high_output_pair_impossible I h4₂ h4₁ (Ne.symm hne) ho₂ ho₁ hr₂ hr₁ h).elim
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
        · exact I.hobs.obs_bin_seedBit_impossible ha4 hm4 G.isXor fun w => by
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
            · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i j a m ha4 hm4 ham fun w => by
                have hw := hvalM w
                rw [hisXor, hq, boolBin_true, hsVal w] at hw
                rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · rw [Finset.mem_singleton.mp hqr] at hq
            exact highBit_ne_boolBin_bits hka ham.symm G.isXor fun w => by
              rw [hvalM w, hq, I.tr_gate_of_output hout w]
    by_cases h58 : (outputsOf I.c .guess).card = 58
    · exact Or.inl ⟨by rw [h58] at hcap ⊢; omega, by omega, hC1⟩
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
      exact Or.inr ⟨by rw [h57]; exact hle,
        Finset.eq_of_subset_of_card_le hsub (by omega), hSmix3⟩

lemma covered_impossible_odd (I : OddParityInv) (h : OddCovered I.toInvCircuit) : False := by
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
      · rw [hobsEq5 h4, mem_lowBits] at hk; omega
      · have h_obs_ge_four : 4 ≤ (outputsOf I.c .obs).card := by omega
        rw [Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega), mem_lowBits] at hk; omega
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
            omega
        have hval : ∀ w : u64,
            w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (w.getLsbD m.val) :=
          fun w => by
            rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr,
              I.tr_obs, hmw w]
        cases isXor
        · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) (fun w => by
            simpa [boolBin_false, Bool.and_comm] using hval w)
        · exact obs_ne_xor_seedBits_odd I.hobs i a m hPairHigh fun w => by
            rw [hval w, boolBin_true, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · have h4 := hNotObsHigh (by omega)
        have h_no_const : (gatesOf I.c .const).card = 0 := by omega
        have hGg_le1 : (gatesOf I.c .guess).card ≤ 1 := by omega
        obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
          h.prod_eq (Finset.card_eq_zero.mp h_no_const) 1 hGg_le1 le_rfl uGuess huGuess
        have hGuessHigh : ∀ k ∈ S, 4 ≤ k.val := fun k hk =>
          h4 k (fun h => by
            have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h); simp at this)
        exact I.hobs.obs_bin_zeroOnLow_ne_highBit (h4 a haO) isXor (fun w => I.tr w uGuess)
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
      omega
    have hobsSet : outputsOf I.c .obs = lowBits 4 :=
      Finset.eq_of_subset_of_card_le (hobsSub4 h4) (by omega)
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
      le_of_hasGuess I.c hobsSet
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
        exact I.hobs.obs_bin_seedBit_impossible ha4 hm₀4 isXor₀ fun w => by
          rw [hval w, boolBin_false, Bool.and_self, hg0, hm₀]
      | gateObs i =>
        exact I.hobs.obs_and_ne_highBit i a ha4 (fun w => I.tr w (.gate r₀)) (fun w => by
          simpa [boolBin_false, I.tr_obs, Bool.and_comm] using (hval w).symm)
      | gateGuess j =>
        obtain ⟨m, _, hma, hmw⟩ := hU j
        exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) (fun w => by
          simpa [boolBin_false, I.tr_guess, hmw, Bool.and_comm] using hval w)
      | obsGuess i j =>
        exact I.hobs.obs_and_ne_highBit i a ha4 (fun w => I.digit w j) (fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hval w).symm)
    | true =>
      cases hshape with
      | gateGate =>
        exact not_const_highBit a false fun w => by rw [hval w, boolBin_true, Bool.xor_self]
      | gateObs i =>
        cases isXor₀
        · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha4 hm₀4 i
          have hw := hval w
          simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hwa, hwm, hi,
            Bool.not_false, Bool.and_false, Bool.false_xor] at hw
          exact Bool.noConfusion hw
        · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a m₀ ha4 hm₀4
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
        exact I.hobs.obs_bin_seedBit_impossible ha4 hm'4 true fun w => by
          rw [hval w, I.tr_obs, I.tr_guess, hm']

lemma oneSlack_impossible_odd (I : OddParityInv) (h : OddOneSlack I.toInvCircuit) : False := by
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
    le_of_hasGuess I.c hobsSet
  let r₀ : Fin I.c.size := ⟨0, by omega⟩
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  have honto : ∀ r : Fin I.c.size, ∃ x, I.c.outputs x = .gate r := fun r =>
    exists_output_of_mix_gate I.c hinj (by omega) (hGmix ▸ Finset.mem_univ r)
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
    · exact (I.hobs.obs_and_ne_highBit i₀ a ha (fun w => I.digit w α₀) (fun w => (hg0 w).symm)).elim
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
    exact I.hobs.obs_bin_seedBit_impossible hx (hge4 m (by rw [mem_outputsOf.mp hmS])) true
      fun w => by rw [hval w, I.digit_of_output hmo]; rfl
  subst h_gate0_isXor
  obtain ⟨hα₀, h0⟩ := hObsXorGuess ha hg0
  have hJcard : (guessInIndices I.c).card = (outputsOf I.c .guess).card :=
    card_guessInIndices I.c hinj hGguess
  have hle1 : I.rs.prod ≤ 2 * 2 ^ (guessInIndices I.c).card := by
    rw [hJcard, ← pow_succ']; exact hprod
  have hpos : ∀ x : Fin 64, 4 ≤ x.val → ∀ S ⊆ outputsOf I.c .guess, ∀ p ∈ insert x S, 4 ≤ p.val :=
    fun x hx S hS p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hx
      · exact hge4 p (by rw [mem_outputsOf.mp (hS hp)])
  have hSb : ∀ S ⊆ outputsOf I.c .guess, b ∉ S := fun S hS hbS => by
    have := mem_outputsOf.mp (hS hbS)
    rw [hob, mem_gatesOf.mp (hGmix ▸ Finset.mem_univ r₁)] at this
    simp at this
  have hPair : ∀ j ∉ guessInIndices I.c, j ≠ α₀ → ∃ S ⊆ outputsOf I.c .guess, S.card ≤ 1 ∧
      ((∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₀ = false) ∨
        (∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w j = false)) := by
    intro j hj hjα
    obtain ⟨S, hS, hSc, e, he, hF⟩ := I.pair_forcing hle1 hα₀ hj (Ne.symm hjα)
    refine ⟨S, hS, hSc, ?_⟩
    rcases he with rfl | rfl
    · exact Or.inl hF
    · exact Or.inr hF
  have hα₀_free : ∀ S ⊆ outputsOf I.c .guess, S.card ≤ 1 →
      ¬ ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = true) → I.digit w α₀ = false := by
    intro S hS hSc H
    obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert a S) i₀
      ((Finset.card_insert_le a S).trans (by omega)) (hpos a ha S hS)
    have hd := H w fun p hp => hw p (Finset.mem_insert_of_mem hp)
    rw [h0 w, hw a (Finset.mem_insert_self a S), hi] at hd
    exact Bool.noConfusion hd
  obtain ⟨⟨isXor, u, u', _, _, _, htr⟩, hshape⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) rfl rfl (by rw [hGmix]; exact Finset.mem_univ _)
  have hval : ∀ w : u64, w.getLsbD b.val = boolBin isXor (I.tr w u) (I.tr w u') := fun w =>
    (I.tr_gate_of_output hob w).symm.trans (htr (I.env w))
  cases hshape with
  | gateGate =>
    exact highBit_ne_boolBin_bits hab hab isXor fun w => by
      rw [hval w, I.tr_gate_of_output hoa]
  | gateObs i =>
    exact I.hobs.obs_bin_seedBit_impossible hb ha isXor fun w => by
      rw [hval w, I.tr_gate_of_output hoa, I.tr_obs, boolBin_comm]
  | gateGuess j =>
    have hv : ∀ w, w.getLsbD b.val = boolBin isXor (w.getLsbD a.val) (I.digit w j) :=
      fun w => by rw [hval w, I.tr_gate_of_output hoa, I.tr_guess]
    by_cases hj : j ∈ guessInIndices I.c
    · obtain ⟨m, _, hmb, hmw⟩ := hJw j hj
      exact highBit_ne_boolBin_bits hab hmb isXor fun w => by rw [hv w, hmw]
    cases isXor
    · exact highBit_ne_bit_and hab (fun w => I.digit w j) hv
    by_cases hjα : j = α₀
    · subst hjα
      obtain ⟨w, hlow, hi'⟩ := I.hobs.highBit_zero_obs_true hb i₀
      have hw := hv w
      rw [boolBin_true, h0, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hi', hlow] at hw
      simp at hw
    obtain ⟨S, hS, hSc, hF | hF⟩ := hPair j hj hjα
    · exact hα₀_free S hS hSc hF
    · let w : u64 := pinSeed (insert a S)
      have hw := hv w
      rw [boolBin_true, pinSeed_getLsbD, pinSeed_getLsbD,
        decide_eq_true (Finset.mem_insert_self a S),
        decide_eq_false (by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hab, hSb S hS⟩),
        hF w fun p hp => by
          rw [pinSeed_getLsbD, decide_eq_true (Finset.mem_insert_of_mem hp)]] at hw
      exact Bool.noConfusion hw
  | obsGuess i j =>
    cases isXor
    · exact I.hobs.obs_and_ne_highBit i b hb (fun w => I.digit w j) fun w => by
        simpa [boolBin_false, I.tr_obs, I.tr_guess] using (hval w).symm
    obtain ⟨hj, h1⟩ := hObsXorGuess hb fun w => by
      simpa [boolBin_true, I.tr_obs, I.tr_guess] using hval w
    by_cases hjα : j = α₀
    · subst hjα
      have hxor : ∀ p q x y : Bool, (x ^^ p) = (y ^^ q) → (p ^^ q) = (x ^^ y) := by decide
      exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a b ha hb hab fun w =>
        hxor _ _ _ _ ((h0 w).symm.trans (h1 w))
    obtain ⟨S, hS, hSc, hF | hF⟩ := hPair j hj hjα
    · exact hα₀_free S hS hSc hF
    · obtain ⟨w, hw, hi⟩ := I.hobs.highBits_one_obs_false (insert b S) i
        ((Finset.card_insert_le b S).trans (by omega)) (hpos b hb S hS)
      have hd := hF w fun p hp => hw p (Finset.mem_insert_of_mem hp)
      rw [h1 w, hw b (Finset.mem_insert_self b S), hi] at hd
      exact Bool.noConfusion hd

public theorem oddParity_3_2pow58_impossible
    (obs : u64 → u64) (hobs : OddParityObsProps obs) :
    ¬ DecorationSeedTheoremFor obs 3 (2 ^ 58) := by
  intro hdec
  obtain ⟨I₀, rfl, hsize, hle⟩ := InvCircuit.exists_of_decoder hdec
  let I : OddParityInv := ⟨I₀, hobs, hsize, hle⟩
  rcases classify_circuit_odd I with h | h
  · exact covered_impossible_odd I h
  · exact oneSlack_impossible_odd I h

public theorem example_1_0 :
    ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
  oddParity_3_2pow58_impossible (decorationObs 1 0) decorationSeed_empirical_props
