module

public import Minecraft.Decoration.DontHave3Gates.EvenBarriers
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

open Cslib.Circuits

/-!
# Even-Parity 0-Slack (`EvenCovered`) Impossibility

A 3-gate inverter in the even-parity 0-slack regime has `rs.prod = 2 ^ 58`, `outputsOf .obs ⊆ lowBits 5`,
and `(outputsOf .obs).card + (outputsOf .mix).card = 6`.

We analyze the earliest mixed gate `r₀` in topological order by splitting into four structural cases:
1. `covered_even_r0_out_obsInput`: `r₀` is an output and its observation input is an input bit `obs[i]`.
2. `covered_even_r0_out_obsGate`: `r₀` is an output and its observation input is an observation gate `r'`.
3. `covered_even_r0_internal_3mix`: `r₀` is internal and all 3 gates are mixed.
4. `covered_even_r0_internal_2mix`: `r₀` is internal and there are exactly 2 mixed gates.

Using the unified `Obs1` / `LinTerm` barrier algebra from `EvenBarriers`, each case collapses to a
short structural reduction without repetitive case matrices.
-/

/-! ### Shared Helpers for 0-Slack Even-Parity Circuits -/

private lemma covered_guess_surj (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hGg : (gatesOf I.c .guess).card = 0) :
    ∀ j : Fin (digitWidth I.rs),
      ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun j => by
  have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
    (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card h.prod_eq).symm
  have huniv : guessInIndices I.c = Finset.univ :=
    Finset.eq_univ_of_card _
      (by rw [card_guessInIndices I.c I.outputs_injective hGg, hguessD, Fintype.card_fin])
  have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

private lemma notObs_high_of_obs5 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (h5 : (outputsOf I.c .obs).card = 5) :
    ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 5 ≤ k.val := fun k hk => by
  have h5card := card_lowBits (n := 5) (by decide)
  have heq : outputsOf I.c .obs = lowBits 5 := Finset.eq_of_subset_of_card_le h.obs_sub (by omega)
  rw [heq, mem_lowBits] at hk
  omega

private lemma notBothLow_of_obs4 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (h4 : 4 ≤ (outputsOf I.c .obs).card) :
    ∀ x y : Fin 64, x ≠ y → x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs →
      5 ≤ x.val ∨ 5 ≤ y.val := fun x y hxy hxO hyO => by
  by_contra hcon
  push Not at hcon
  have h5card := card_lowBits (n := 5) (by decide)
  have hsub : insert x (insert y (outputsOf I.c .obs)) ⊆ lowBits 5 := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact mem_lowBits.mpr hcon.1
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact mem_lowBits.mpr hcon.2
    · exact h.obs_sub hk
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hxy, hxO⟩),
    Finset.card_insert_of_notMem hyO, h5card] at hcard
  omega

private lemma uniqLow_of_obs4 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (h4 : 4 ≤ (outputsOf I.c .obs).card) :
    ∀ x y : Fin 64, x.val < 5 → y.val < 5 →
      x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → x = y := fun x y hx hy hxO hyO => by
  by_contra hxy
  rcases notBothLow_of_obs4 I h h4 x y hxy hxO hyO with h1 | h2 <;> omega

/-- In a 0-slack circuit, no guess input digit is identically `false`, so an identically `false`
guess-only wire must come from a gate. -/
private lemma guessWire_constFalse_is_gate (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {u : Wire (64 + digitWidth I.rs) I.c.size} (hu : wireClass I.c u = .guess)
    (h0 : ∀ w : u64, I.tr w u = false) : ∃ r_g, u = .gate r_g := by
  have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
    (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card h.prod_eq).symm
  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j_g, rfl⟩ | ⟨r_g, rfl⟩
  · rw [wireClass_castAdd] at hu; simp at hu
  · exfalso
    let F : Fin I.rs.prod → (outputsOf I.c .guess → Bool) := fun g k =>
      I.c.program.trace gf2Interp (inputWires I.rs 0#64 g) (I.c.outputs k.val)
    have hFbij : Function.Bijective F :=
      (Fintype.bijective_iff_surjective_and_card F).mpr ⟨I.guess_eval_surjective, by
        rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h.prod_eq]⟩
    have hGsurj : Function.Surjective I.guess := fun g => by
      let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
        if hk : k ∈ outputsOf I.c .guess then F g ⟨k, hk⟩ else false
      refine ⟨w, hFbij.1 (funext fun ⟨k, hk⟩ => ?_)⟩
      have hnobs : (wireClass I.c (I.c.outputs k)).hasObs = false := by rw [mem_outputsOf.mp hk]
      have htr' := trace_indep_obs I.rs I.c (I.c.outputs k) hnobs (I.obs w) 0#64 (I.guess w)
      change I.c.program.trace gf2Interp (inputWires I.rs 0#64 (I.guess w)) (I.c.outputs k) = _
      rw [← htr']
      have hout := I.tr_output w k
      dsimp only [InvCircuit.tr, InvCircuit.env] at hout
      rw [hout, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]
    have hzero : ∀ g : Fin I.rs.prod, digitBits I.rs g j_g = false := fun g => by
      obtain ⟨w, rfl⟩ := hGsurj g
      simpa [I.tr_guess] using h0 w
    have hdigInj : Function.Injective (digitBits I.rs) := fun g₁ g₂ hdig =>
      hFbij.1 (funext fun k => by simp only [F, inputWires, hdig])
    have hdigBij : Function.Bijective (digitBits I.rs) :=
      (Fintype.bijective_iff_injective_and_card (digitBits I.rs)).mpr ⟨hdigInj, by
        rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact h.prod_eq.trans (congrArg (2 ^ ·) hguessD)⟩
    obtain ⟨g, hg⟩ := hdigBij.2 (fun _ => true)
    have h1 := congrFun hg j_g
    rw [hzero g] at h1
    exact Bool.noConfusion h1
  · exact ⟨r_g, rfl⟩

/-- When `gatesOf .guess = 0` in a 0-slack circuit, any guess-only wire copies some guess output bit
distinct from any mixed output `a`. -/
private lemma guessWire_seed_of_no_guessGates (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hGg : (gatesOf I.c .guess).card = 0) {r₀ : Fin I.c.size} {a : Fin 64}
    (ha : I.c.outputs a = .gate r₀) {uGuess : Wire (64 + digitWidth I.rs) I.c.size}
    (huGuess : wireClass I.c uGuess = .guess) :
    ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val := by
  have hGg0 : gatesOf I.c .guess = ∅ := Finset.card_eq_zero.mp hGg
  obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth I.rs), uGuess = .input (Fin.natAdd 64 j) := by
    rcases wire_cases uGuess with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [wireClass_castAdd] at huGuess; simp at huGuess
    · exact ⟨j, rfl⟩
    · exact absurd (hGg0 ▸ mem_gatesOf.mpr huGuess) (Finset.notMem_empty k)
  obtain ⟨m, hmS, hm⟩ := covered_guess_surj I h hGg j
  exact ⟨m, hmS, (fun h' => by rw [h', hm] at ha; cases ha),
    fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩

/-! ### Case 1: Earliest Mix Gate Is an Output with Observation Input `obs[i]` -/

private lemma covered_even_r0_out_obsInput (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀) {a i : Fin 64}
    (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess)) :
    False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub
  have hguessD : (outputsOf I.c .guess).card = digitWidth I.rs :=
    (digitWidth_of_prod_eq_two_pow I.rs (outputsOf I.c .guess).card h.prod_eq).symm
  have haO : a ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [ha, mem_gatesOf.mp hmin.1] at this; simp at this
  by_cases hGg : (gatesOf I.c .guess).card = 0
  · obtain ⟨m, _, ham, hmw⟩ := guessWire_seed_of_no_guessGates I h hGg ha huGuess
    cases isXor
    · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) fun w => by
        simpa [boolBin_false, hmw w, Bool.and_comm] using hval w
    · exact obs_ne_xor_seedBits_even I.hobs i a m ham fun w => by
        rw [hval w, boolBin_true, hmw w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  by_cases hGc : (gatesOf I.c .const).card = 0
  · obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
      h.prod_eq (Finset.card_eq_zero.mp hGc) 2 (by omega) (by omega) uGuess huGuess
    by_cases hAllHigh : 5 ≤ a.val ∧ ∀ k ∈ S, 5 ≤ k.val
    · exact I.hobs.obs_bin_zeroOnLow_ne_highBit hAllHigh.1 isXor (fun w => I.tr w uGuess)
        S hScard hAllHigh.2 hZ hval
    have hobs_lt5 : (outputsOf I.c .obs).card < 5 := by
      by_contra hge5
      have h5 := notObs_high_of_obs5 I h (by omega)
      exact hAllHigh ⟨h5 a haO, fun k hk => h5 k (fun h' => by
        have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h'); simp at this)⟩
    have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
    have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
    have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
    have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
    have huniqLow := uniqLow_of_obs4 I h (by omega)
    have haNotS : a ∉ S := fun haS => by
      have := (mem_outputsOf.mp (hSsub haS)).symm.trans (ha ▸ mem_gatesOf.mp hmin.1); simp at this
    by_cases ha5 : 5 ≤ a.val
    · obtain ⟨b₀, hb₀S, hb₀5⟩ : ∃ b₀ ∈ S, b₀.val < 5 := by
        by_contra hno; push Not at hno; exact hAllHigh ⟨ha5, hno⟩
      have hrestHigh : ∀ p ∈ insert a (S.erase b₀), 5 ≤ p.val := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ha5
        · obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
          by_contra hlt
          exact hpne (huniqLow p b₀ (by omega) hb₀5
            (fun h' => by have := (mem_outputsOf.mp (hSsub hpS)).symm.trans (mem_outputsOf.mp h'); simp at this)
            (fun h' => by have := (mem_outputsOf.mp (hSsub hb₀S)).symm.trans (mem_outputsOf.mp h'); simp at this))
      cases isXor
      · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
      · by_cases hi5 : i.val < 5
        · by_cases hib : i = b₀
          · subst hib
            have hw := hval (BitVec.twoPow 64 a.val)
            have hZ0 : I.tr (BitVec.twoPow 64 a.val) uGuess = false := hZ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun heq => by subst heq; exact haNotS hk)]
            rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
              twoPow_getLsbD_self a, twoPow_getLsbD a i,
              decide_eq_false (fun heq => by subst heq; omega)] at hw
            exact Bool.noConfusion hw
          · have hw := hval (BitVec.twoPow 64 i.val)
            have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false]
              intro heq; subst heq
              exact hib (huniqLow k b₀ hi5 hb₀5
                (fun h' => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h'); simp at this)
                (fun h' => by have := (mem_outputsOf.mp (hSsub hb₀S)).symm.trans (mem_outputsOf.mp h'); simp at this))
            rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
              twoPow_getLsbD_self i, twoPow_getLsbD i a,
              decide_eq_false (fun heq => by subst heq; omega)] at hw
            exact Bool.noConfusion hw
        · have hcard' : (insert a (S.erase b₀)).card ≤ 4 := by
            have h1 := Finset.card_insert_le a (S.erase b₀)
            have h2 := Finset.card_erase_lt_of_mem hb₀S
            omega
          obtain ⟨w, hwb₀, hwhi, hiT⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true b₀ i
            (insert a (S.erase b₀)) hb₀5 (by omega) hcard' hrestHigh
          have hZ0 : I.tr w uGuess = false := hZ w fun k hk => by
            by_cases hkb : k = b₀
            · exact hkb ▸ hwb₀
            · exact hwhi k (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkb, hk⟩))
          have hw := hval w
          rw [boolBin_true, hZ0, hiT, hwhi a (Finset.mem_insert_self a _)] at hw
          exact Bool.noConfusion hw
    · have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk => by
        by_contra hlt
        exact haNotS (huniqLow a k (by omega) (by omega) haO
          (fun h' => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h'); simp at this) ▸ hk)
      cases isXor
      · by_cases hia : i = a
        · subst hia
          have hw := hval (BitVec.twoPow 64 i.val)
          have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
            rw [twoPow_getLsbD, decide_eq_false (fun heq => by subst heq; exact haNotS hk)]
          rw [boolBin_false, hZ0, Bool.and_false, twoPow_getLsbD_self i] at hw
          exact Bool.noConfusion hw
        · by_cases hi5 : i.val < 5
          · exact highBit_ne_bit_and hia (fun w => I.tr w uGuess) fun w => by
              have hw := hval w; rwa [boolBin_false, I.hobs.low_lt5 w i.val hi5] at hw
          · obtain ⟨w, hwa, _, hi0⟩ := I.hobs.lowBit_one_hiObs_false a ⟨5, by decide⟩ i
              (by omega) le_rfl (by omega)
            have hw := hval w
            rw [boolBin_false, hwa, hi0, Bool.false_and] at hw
            exact Bool.noConfusion hw
      · by_cases hia : i = a
        · have huG0 : ∀ w : u64, I.tr w uGuess = false := fun w => by
            have hw := hval w
            rw [hia, boolBin_true, I.hobs.low_lt5 _ _ (by omega : a.val < 5)] at hw
            exact (by decide : ∀ x y : Bool, x = (x ^^ y) → y = false) _ _ hw
          obtain ⟨r_g, hr_g⟩ := guessWire_constFalse_is_gate I h huGuess huG0
          have hr_g_mem : r_g ∈ gatesOf I.c .guess := mem_gatesOf.mpr (hr_g ▸ huGuess)
          have hr_g_not_out : ∀ k ∈ outputsOf I.c .guess, I.c.outputs k ≠ .gate r_g := fun k _ hk =>
            not_const_highBit k false fun w => by rw [← I.tr_gate_of_output hk w, ← hr_g, huG0 w]
          have hcov' : ∀ j : Fin (digitWidth I.rs),
              ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun j => by
            have hJeq := card_guessInIndices_of_no_gate_out I.c hinj
              (fun q hq => Finset.card_le_one.mp (le_of_eq hGg1) q hq r_g hr_g_mem) hr_g_not_out
            have huniv : guessInIndices I.c = Finset.univ :=
              Finset.eq_univ_of_card _ (by rw [hJeq, hguessD, Fintype.card_fin])
            have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
            exact (Finset.mem_filter.mp hj).2
          obtain ⟨b₁, hb₁S, hb₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
          obtain ⟨r₁, hr₁M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
          have hb₁5 : 5 ≤ b₁.val := by
            by_contra hlt
            exact hb₁ne (huniqLow b₁ a (by omega) (by omega)
              (fun h' => by have := (mem_outputsOf.mp hb₁S).symm.trans (mem_outputsOf.mp h'); simp at this) haO)
          obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
          have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
              (∀ k, u = .gate k → k < r₁) → LinTerm I.obs b₁ (fun w => I.tr w u) := by
            intro u hult
            rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
            · exact .obsBit p fun w => I.tr_obs w p
            · obtain ⟨m, hmS, hmo⟩ := hcov' j
              have hm5 : 5 ≤ m.val := by
                by_contra hlt
                have hma : m = a := huniqLow m a (by omega) (by omega)
                  (fun h' => by have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this) haO
                rw [hma, ha] at hmo; cases hmo
              exact .seed hm5 (fun h' => by rw [h', hb₁] at hmo; cases hmo) fun w => by
                rw [I.tr_guess, I.digit_of_output hmo w]
            · cases hqc : wireClass I.c (.gate q) with
              | mk ho hg =>
                cases ho <;> cases hg
                · exact absurd (Finset.card_eq_zero.mp hGc ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
                · have hqeq : q = r_g :=
                    Finset.card_le_one.mp (le_of_eq hGg1) q (mem_gatesOf.mpr hqc) r_g hr_g_mem
                  exact .const false fun w => by rw [hqeq, ← hr_g, huG0 w]
                · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hqc) (Finset.notMem_empty q)
                · have hr01 : r₀ ≠ r₁ := fun h' => hb₁ne (hinj (hb₁.trans (h'.symm ▸ ha.symm)))
                  have hpair : gatesOf I.c .mix = {r₀, r₁} :=
                    (Finset.eq_of_subset_of_card_le
                      (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
                      (by rw [Finset.card_pair hr01, hGm2])).symm
                  have hqeq : q = r₀ := by
                    rcases Finset.mem_insert.mp (hpair ▸ mem_gatesOf.mpr hqc) with rfl | hq1
                    · rfl
                    · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
                  exact .obsBit a fun w => by
                    rw [hqeq, I.tr_gate_of_output ha w, I.hobs.low_lt5 _ _ (by omega : a.val < 5)]
          exact linTerm_bin_ne_highBit I.hobs hb₁5 G₁.isXor (hLin G₁.lhs G₁.lhs_lt)
            (hLin G₁.rhs G₁.rhs_lt) fun w =>
              (I.tr_gate_of_output hb₁ w).symm.trans (G₁.trace_eq (I.env w))
        · by_cases hi5 : i.val < 5
          · have hw := hval (BitVec.twoPow 64 i.val)
            have hZ0 : I.tr (BitVec.twoPow 64 i.val) uGuess = false := hZ _ fun k hk => by
              rw [twoPow_getLsbD, decide_eq_false (fun heq => by have := hShigh k hk; subst heq; omega)]
            rw [boolBin_true, I.hobs.low_lt5 _ _ hi5, hZ0, Bool.xor_false,
              twoPow_getLsbD_self i, twoPow_getLsbD i a, decide_eq_false (Ne.symm hia)] at hw
            exact Bool.noConfusion hw
          · obtain ⟨w, hwa, hwhi, hiT⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i S
              (by omega) (by omega) hScard hShigh
            have hw := hval w
            rw [boolBin_true, hZ w hwhi, hwa, hiT, Bool.xor_false] at hw
            exact Bool.noConfusion hw
  · -- Remaining subcase: `gatesOf .const = 1, gatesOf .guess = 1, gatesOf .mix = 1, outputsOf .obs = 5`.
    have hGc1 : (gatesOf I.c .const).card = 1 := by omega
    have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
    have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
    have h5 := notObs_high_of_obs5 I h hSo5
    have ha5 : 5 ≤ a.val := h5 a haO
    have hGuessHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm =>
      h5 m (fun h' => by have := (mem_outputsOf.mp hm).symm.trans (mem_outputsOf.mp h'); simp at this)
    obtain ⟨r_c, hr_c⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .const).card)
    obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
    have hrc_val : ∀ w : u64, I.tr w (.gate r_c) = I.tr 0#64 (.gate r_c) := fun w =>
      trace_const_of_empty_support I.c _ (mem_gatesOf.mp hr_c) (I.env w) (I.env 0#64)
    cases isXor
    · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
    by_cases hrg_out : ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .gate r_g
    · obtain ⟨m, hmS, hmg⟩ := hrg_out
      have hm5 : 5 ≤ m.val := hGuessHigh m hmS
      have ham : a ≠ m := fun h' => by
        have := (mem_outputsOf.mp hmS).symm.trans (h' ▸ ha ▸ mem_gatesOf.mp hmin.1); simp at this
      rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
      · by_cases hjJ : j ∈ guessInIndices I.c
        · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hjJ).2
          exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m' hm'S) true fun w => by
            rw [hval w, I.tr_guess, I.digit_of_output hm' w]
        · obtain ⟨Gg⟩ := binGate_of_nonconst I.c r_g (by simp [mem_gatesOf.mp hr_g])
          have hJcard : (guessInIndices I.c).card = digitWidth I.rs - 1 := by
            rw [card_guessInIndices_erase_gate I.c hinj
              (fun q hq => Finset.card_le_one.mp (le_of_eq hGg1) q hq r_g hr_g) hmS hmg, hguessD]
          have hJ_compl : ∀ j' : Fin (digitWidth I.rs), j' ∉ guessInIndices I.c → j' = j :=
            fun j' hj' => eq_of_notMem_of_card_le (by omega) hj' hjJ
          have ⟨hlO, hrO⟩ := Bool.or_eq_false_iff.mp
            ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
          have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
              (∀ q, u = .gate q → q < r_g) → (wireClass I.c u).hasObs = false →
              LinTerm I.obs m (fun w => I.tr w u) := fun u hult huO => by
            rcases wire_cases u with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨q, rfl⟩
            · rw [wireClass_castAdd] at huO; cases huO
            · by_cases hj'J : j' ∈ guessInIndices I.c
              · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hj'J).2
                exact .seed (hGuessHigh m' hm'S) (fun h' => by rw [h', hmg] at hm'; cases hm')
                  fun w => by rw [I.tr_guess, I.digit_of_output hm' w]
              · exact .seed1XorObs a i ha5 ham fun w => by
                  have hw := hval w
                  rw [boolBin_true] at hw
                  rw [hJ_compl j' hj'J, hw]
                  exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
            · cases hqg : (wireClass I.c (.gate q)).hasGuess
              · have hqeq : q = r_c :=
                  Finset.card_le_one.mp (le_of_eq hGc1) q (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_c hr_c
                exact .const (I.tr 0#64 (.gate r_c)) fun w => by rw [hqeq, hrc_val w]
              · have hqeq : q = r_g :=
                  Finset.card_le_one.mp (le_of_eq hGg1) q (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_g hr_g
                exact absurd (hqeq ▸ hult q rfl) (lt_irrefl _)
          exact linTerm_bin_ne_highBit I.hobs hm5 Gg.isXor (hLin Gg.lhs Gg.lhs_lt hlO)
            (hLin Gg.rhs Gg.rhs_lt hrO) fun w =>
              (I.tr_gate_of_output hmg w).symm.trans (Gg.trace_eq (I.env w))
      · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q (mem_gatesOf.mpr huGuess) r_g hr_g
        exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
          rw [hval w, hqeq, I.tr_gate_of_output hmg w]
    · push Not at hrg_out
      have hcov' : ∀ j : Fin (digitWidth I.rs),
          ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun j => by
        have hJeq := card_guessInIndices_of_no_gate_out I.c hinj
          (fun q hq => Finset.card_le_one.mp (le_of_eq hGg1) q hq r_g hr_g) hrg_out
        have huniv : guessInIndices I.c = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hJeq, hguessD, Fintype.card_fin])
        have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
        exact (Finset.mem_filter.mp hj).2
      rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
      · obtain ⟨m, hmS, hmo⟩ := hcov' j
        exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m hmS) true fun w => by
          rw [hval w, I.tr_guess, I.digit_of_output hmo w]
      · have hqeq : q = r_g := Finset.card_le_one.mp (le_of_eq hGg1) q (mem_gatesOf.mpr huGuess) r_g hr_g
        subst hqeq
        obtain ⟨Gg⟩ := binGate_of_nonconst I.c q (by simp [mem_gatesOf.mp hr_g])
        have ⟨hlO, hrO⟩ := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
        have hchild_g : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ k, u = .gate k → k < q) → (wireClass I.c u).hasObs = false →
            ∃ (S : Finset (Fin 64)) (b : Bool), S.card ≤ 1 ∧ (∀ p ∈ S, 5 ≤ p.val) ∧
              ∀ w : u64, (∀ p ∈ S, w.getLsbD p.val = false) → I.tr w u = b := fun u hult huO => by
          rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at huO; cases huO
          · obtain ⟨m, hmS, hmo⟩ := hcov' j
            exact ⟨{m}, false, by simp, by simpa using hGuessHigh m hmS, fun w hw => by
              rw [I.tr_guess, I.digit_of_output hmo w, hw m (Finset.mem_singleton_self m)]⟩
          · cases hkg : (wireClass I.c (.gate k)).hasGuess
            · have hkeq : k = r_c :=
                Finset.card_le_one.mp (le_of_eq hGc1) k (mem_gatesOf.mpr (WireClass.ext huO hkg)) r_c hr_c
              exact ⟨∅, I.tr 0#64 (.gate r_c), by simp, by simp, fun w _ => by rw [hkeq, hrc_val w]⟩
            · have hkeq : k = q :=
                Finset.card_le_one.mp (le_of_eq hGg1) k (mem_gatesOf.mpr (WireClass.ext huO hkg)) q hr_g
              exact absurd (hkeq ▸ hult k rfl) (lt_irrefl _)
        obtain ⟨S₁, b₁, hS₁c, hS₁h, hS₁⟩ := hchild_g Gg.lhs Gg.lhs_lt hlO
        obtain ⟨S₂, b₂, hS₂c, hS₂h, hS₂⟩ := hchild_g Gg.rhs Gg.rhs_lt hrO
        let S := insert a (S₁ ∪ S₂)
        have hSc : S.card ≤ 3 := by
          show (insert a (S₁ ∪ S₂)).card ≤ 3
          have h1 := Finset.card_insert_le a (S₁ ∪ S₂)
          have h2 := Finset.card_union_le S₁ S₂
          omega
        have hSh : ∀ p ∈ S, 5 ≤ p.val := fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact ha5
          rcases Finset.mem_union.mp hp with hp | hp
          exacts [hS₁h p hp, hS₂h p hp]
        cases hb : boolBin Gg.isXor b₁ b₂
        · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_true S i (by omega) hSh
          have hw := hval w
          rw [boolBin_true, hlow a (Finset.mem_insert_self a _), hi,
            InvCircuit.tr, Gg.trace_eq, ← InvCircuit.tr, ← InvCircuit.tr,
            hS₁ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))),
            hS₂ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))),
            hb] at hw
          exact Bool.noConfusion hw
        · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_false S i hSc hSh
          have hw := hval w
          rw [boolBin_true, hlow a (Finset.mem_insert_self a _), hi,
            InvCircuit.tr, Gg.trace_eq, ← InvCircuit.tr, ← InvCircuit.tr,
            hS₁ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))),
            hS₂ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))),
            hb] at hw
          exact Bool.noConfusion hw

/-! ### Case 2: Earliest Mix Gate Is an Output with Observation Gate `r'` -/

private lemma covered_even_r0_out_obsGate (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ r' : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    (hr'O : r' ∈ gatesOf I.c .obs) {a : Fin 64} (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (I.tr w (.gate r')) (I.tr w uGuess)) :
    False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub
  have hGo_pos : 1 ≤ (gatesOf I.c .obs).card := Finset.card_pos.mpr ⟨r', hr'O⟩
  have hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2 := by omega
  have haO : a ∉ outputsOf I.c .obs := fun h' => by
    have := mem_outputsOf.mp h'; rw [ha, mem_gatesOf.mp hmin.1] at this; simp at this
  have hobs1_of_unique : (gatesOf I.c .obs).card = 1 → (gatesOf I.c .const).card = 0 →
      Obs1 I.obs (fun w => I.tr w (.gate r')) := fun hGo1 hGc0 =>
    obs1_of_guessFree_prev_le1 I (by rw [mem_gatesOf.mp hr'O]) fun s hs => by
      obtain rfl := Wire.gate.inj hs
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk hlt
      rcases Finset.mem_union.mp hk with hkC | hkO
      · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ hkC) (Finset.notMem_empty k)
      · exact lt_irrefl _ ((Finset.card_le_one.mp (le_of_eq hGo1) k hkO r' hr'O) ▸ hlt)
  by_cases hGg : (gatesOf I.c .guess).card = 0
  · obtain ⟨m, hmS, ham, hmw⟩ := guessWire_seed_of_no_guessGates I h hGg ha huGuess
    cases isXor
    · exact highBit_ne_bit_and ham.symm (fun w => I.tr w (.gate r')) fun w => by
        simpa [boolBin_false, hmw w, Bool.and_comm] using hval w
    have hxor_eq : ∀ w : u64, I.tr w (.gate r') = (w.getLsbD a.val ^^ w.getLsbD m.val) := fun w => by
      have hw := hval w; rw [boolBin_true, hmw w] at hw
      rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    by_cases hboth5 : 5 ≤ a.val ∧ 5 ≤ m.val
    · exact obsGate_le2_ne_xor_highSeedBits I hr'O hSmall hboth5.1 hboth5.2 ham hxor_eq
    have hSo_lt5 : (outputsOf I.c .obs).card < 5 := by
      by_contra hge5
      have h5 := notObs_high_of_obs5 I h (by omega)
      exact hboth5 ⟨h5 a haO, h5 m (fun h' => by
        have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this)⟩
    have hr'1 := hobs1_of_unique (by omega) (by omega)
    have hmO : m ∉ outputsOf I.c .obs := fun h' => by
      have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this
    have hkill_lo_hi : ∀ (lo hi : Fin 64), lo.val < 5 → 5 ≤ hi.val →
        (∀ w : u64, I.tr w (.gate r') = (w.getLsbD lo.val ^^ w.getLsbD hi.val)) → False :=
      fun lo hi hlo hhi heq =>
        obs1_bin_ne_highBit I.hobs hhi true hr'1 (.bit lo fun _ => rfl) fun w => by
          rw [boolBin_true, heq w, I.hobs.low_lt5 _ _ hlo]
          exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
    rcases notBothLow_of_obs4 I h (by omega) a m ham haO hmO with ha5 | hm5
    · exact hkill_lo_hi m a (by omega) ha5 fun w => by rw [hxor_eq w, Bool.xor_comm]
    · exact hkill_lo_hi a m (by omega) hm5 hxor_eq
  · have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
    have hGo1 : (gatesOf I.c .obs).card = 1 := by omega
    have hGc0 : (gatesOf I.c .const).card = 0 := by omega
    have h5 := notObs_high_of_obs5 I h (by omega)
    have ha5 : 5 ≤ a.val := h5 a haO
    obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
      h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl uGuess huGuess
    have haNotS : a ∉ S := fun haS => by
      have := (mem_outputsOf.mp (hSsub haS)).symm.trans (ha ▸ mem_gatesOf.mp hmin.1); simp at this
    have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk =>
      h5 k (fun h' => by have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h'); simp at this)
    exact linTerm_bin_ne_highBit I.hobs ha5 isXor (.obs1 (hobs1_of_unique hGo1 hGc0))
      (.seedZero S hScard haNotS hShigh hZ) hval

/-! ### Case 3: Earliest Mix Gate Is Internal, All 3 Gates Mixed -/

private lemma covered_even_r0_internal_3mix (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀)
    (hGm3 : (gatesOf I.c .mix).card = 3) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub
  have hsize3 : I.c.size = 3 := by omega
  have huniv : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hGm3, Fintype.card_fin, hsize3])
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hcov := covered_guess_surj I h hGguess
  have hr₀0 : r₀.val = 0 := by
    have hle : r₀.val ≤ 0 := hmin.2 (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin I.c.size))
    omega
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  have hne01 : r₀ ≠ r₁ := fun h' => by have := congrArg Fin.val h'; simp only [r₁] at this; omega
  have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
  obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
  obtain ⟨⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩, hshape₁⟩ :=
    gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
  have h1 := S_mix_card_add_unused_le I.c hinj {r₀}
    (Finset.singleton_subset_iff.mpr hmin.1)
    (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact hr₀_notOut k)
  rw [Finset.card_singleton] at h1
  by_cases hr₁out : ∃ a, I.c.outputs a = .gate r₁
  · -- Subcase 3a: `r₁` is an output `a`.
    obtain ⟨a, ha⟩ := hr₁out
    have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
      rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
    have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
      (I.tr_gate_of_output ha w).symm.trans (htr₁ (I.env w))
    obtain ⟨m₀, hm₀S, hm₀o⟩ := hcov j₀
    have hm₀a : m₀ ≠ a := fun h' => by rw [h', ha] at hm₀o; cases hm₀o
    have hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val := I.digit_of_output hm₀o
    have hnotBothLow := notBothLow_of_obs4 I h (by omega)
    have haO : a ∉ outputsOf I.c .obs := fun h' => by
      have := mem_outputsOf.mp h'; rw [ha, mem_gatesOf.mp hr₁mix] at this; simp at this
    have hm₀O : m₀ ∉ outputsOf I.c .obs := fun h' => by
      have := (mem_outputsOf.mp hm₀S).symm.trans (mem_outputsOf.mp h'); simp at this
    cases isXor₁ with
    | false =>
      cases hshape₁ with
      | gateGate =>
        cases isXor₀
        · exact highBit_ne_bit_and hm₀a (fun w => (I.obs w).getLsbD i₀.val) fun w => by
            simpa [boolBin_false, Bool.and_self, hg0, hm₀, Bool.and_comm] using hval w
        · exact obs_ne_xor_seedBits_even I.hobs i₀ a m₀ hm₀a.symm fun w => by
            have hw := hval w
            rw [boolBin_false, Bool.and_self, hg0, boolBin_true, hm₀] at hw
            rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      | gateObs i =>
        by_cases ha5 : 5 ≤ a.val
        · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w (.gate r₀)) fun w => by
            simpa [boolBin_false, I.tr_obs, Bool.and_comm] using (hval w).symm
        · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
          by_cases hi5 : i.val < 5
          · by_cases hia : i = a
            · subst hia
              cases isXor₀
              · exact highBit_ne_bit_and hm₀a
                  (fun w => (I.obs w).getLsbD i₀.val && (I.obs w).getLsbD i.val) fun w => by
                    have hw := hval w
                    simp only [boolBin_false, hg0, hm₀, I.tr_obs] at hw
                    rw [hw]; exact (by decide : ∀ x y z : Bool, ((x && y) && z) = (y && (x && z))) _ _ _
              · by_cases hi₀5 : i₀.val < 5
                · by_cases hi₀a : i₀ = i
                  · subst i₀
                    have hw := hval (BitVec.twoPow 64 i.val ||| BitVec.twoPow 64 m₀.val)
                    simp only [boolBin_false, boolBin_true, hg0, hm₀, I.tr_obs,
                      I.hobs.low_lt5 _ _ hi5, BitVec.getLsbD_or, twoPow_getLsbD, decide_true,
                      decide_eq_false hm₀a.symm, Bool.or_false, Bool.or_true,
                      Bool.xor_self, Bool.false_and] at hw
                    exact Bool.noConfusion hw
                  · have hw := hval (BitVec.twoPow 64 i.val)
                    simp only [boolBin_false, boolBin_true, hg0, hm₀, I.tr_obs,
                      I.hobs.low_lt5 _ _ hi5, I.hobs.low_lt5 _ _ hi₀5, twoPow_getLsbD,
                      decide_true, decide_eq_false hi₀a, decide_eq_false hm₀a,
                      Bool.xor_false, Bool.false_and] at hw
                    exact Bool.noConfusion hw
                · obtain ⟨w, hwa, hwm, hi₀0⟩ :=
                    I.hobs.lowBit_one_hiObs_false i m₀ i₀ hi5 hm₀5 (by omega)
                  have hw := hval w
                  rw [boolBin_false, hg0, boolBin_true, hm₀, I.tr_obs, hwa, hwm, hi₀0] at hw
                  exact Bool.noConfusion hw
            · exact highBit_ne_bit_and hia (fun w => I.tr w (.gate r₀)) fun w => by
                have hw := hval w
                rwa [boolBin_false, I.tr_obs, I.hobs.low_lt5 w i.val hi5, Bool.and_comm] at hw
          · obtain ⟨w, hwa, _, hi0⟩ :=
              I.hobs.lowBit_one_hiObs_false a ⟨5, by decide⟩ i (by omega) le_rfl (by omega)
            have hw := hval w
            rw [boolBin_false, I.tr_obs, hwa, hi0, Bool.and_false] at hw
            exact Bool.noConfusion hw
      | gateGuess j =>
        obtain ⟨m, _, hmo⟩ := hcov j
        have hma : m ≠ a := fun h' => by rw [h', ha] at hmo; cases hmo
        exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
          simpa [boolBin_false, I.tr_guess, I.digit_of_output hmo, Bool.and_comm] using hval w
      | obsGuess i j =>
        obtain ⟨m, _, hmo⟩ := hcov j
        have hma : m ≠ a := fun h' => by rw [h', ha] at hmo; cases hmo
        exact highBit_ne_bit_and hma (fun w => (I.obs w).getLsbD i.val) fun w => by
          simpa [boolBin_false, I.tr_obs, I.tr_guess, I.digit_of_output hmo, Bool.and_comm] using hval w
    | true =>
      cases hshape₁ with
      | gateGate =>
        exact not_const_highBit a false fun w => by
          simpa [boolBin_true, Bool.xor_self] using hval w
      | gateObs i =>
        cases isXor₀
        · by_cases ha5 : 5 ≤ a.val
          · by_cases hm₀5 : 5 ≤ m₀.val
            · obtain ⟨w, hwa, hwm, hi⟩ := I.hobs.highPair_flip false ha5 hm₀5 i
              have hw := hval w
              simp only [hg0, I.tr_obs, boolBin_true, boolBin_false, hm₀, hwa, hwm, hi,
                Bool.and_false, Bool.false_xor] at hw
              exact Bool.noConfusion hw
            · exact obs_xor_and_ne_highBit_even I.hobs false i i₀ a ha5 (fun w => w.getLsbD m₀.val) fun w => by
                rw [hval w, boolBin_true, hg0, boolBin_false, hm₀, I.tr_obs, Bool.xor_false, Bool.xor_comm]
          · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
            by_cases hi5 : i.val < 5
            · by_cases hia : i = a
              · subst hia
                obtain ⟨w, hwm, hi₀1⟩ := I.hobs.highBit_one_obs_true hm₀5 i₀
                have hw := hval w
                simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs,
                  I.hobs.low_lt5 _ _ hi5, hwm, hi₀1, Bool.and_true] at hw
                exact (by decide : ∀ x : Bool, x = (true ^^ x) → False) _ hw
              · have hw := hval (BitVec.twoPow 64 i.val)
                have hne_m0i : m₀ ≠ i := fun h' => by subst h'; omega
                simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs,
                  I.hobs.low_lt5 _ _ hi5, twoPow_getLsbD, decide_true,
                  decide_eq_false (Ne.symm hia), decide_eq_false hne_m0i,
                  Bool.and_false, Bool.false_xor] at hw
                exact Bool.noConfusion hw
            · obtain ⟨w, hwa, hwhi, hi1⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i {m₀}
                (by omega) (by omega) (by simp) (by simpa using hm₀5)
              have hw := hval w
              simp only [boolBin_true, boolBin_false, hg0, hm₀, I.tr_obs, hwa,
                hwhi m₀ (Finset.mem_singleton_self m₀), hi1, Bool.and_false, Bool.false_xor] at hw
              exact Bool.noConfusion hw
        · by_cases ha5 : 5 ≤ a.val
          · by_cases hm₀5 : 5 ≤ m₀.val
            · exact I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ i a m₀ ha5 hm₀5 hm₀a.symm fun w => by
                have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
                rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ z) = (((x ^^ y) ^^ z) ^^ y)) _ _ _
            · exact affine3_ne_highBit I.hobs i₀ i m₀ a false ha5 fun w => by
                have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
                rw [hw, Bool.xor_false, I.hobs.low_lt5 _ _ (by omega : m₀.val < 5)]
                exact (by decide : ∀ x y z : Bool, ((x ^^ y) ^^ z) = (x ^^ z ^^ y)) _ _ _
          · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
            exact affine3_ne_highBit I.hobs i₀ i a m₀ false hm₀5 fun w => by
              have hw := hval w; simp only [hg0, I.tr_obs, boolBin_true, hm₀] at hw
              rw [Bool.xor_false, I.hobs.low_lt5 _ _ (by omega : a.val < 5), hw]
              exact (by decide : ∀ x y z : Bool, y = (x ^^ z ^^ ((x ^^ y) ^^ z))) _ _ _
      | gateGuess j =>
        obtain ⟨m', hm'S, hm'o⟩ := hcov j
        have hm'a : m' ≠ a := fun h' => by rw [h', ha] at hm'o; cases hm'o
        have hm' : ∀ w : u64, I.digit w j = w.getLsbD m'.val := I.digit_of_output hm'o
        cases isXor₀
        · have hw := hval (BitVec.twoPow 64 a.val)
          simp only [hg0, I.tr_guess, boolBin_true, boolBin_false, hm₀, hm', twoPow_getLsbD,
            decide_true, decide_eq_false hm₀a, decide_eq_false hm'a, Bool.and_false,
            Bool.xor_false] at hw
          exact Bool.noConfusion hw
        · by_cases hm₀m' : m₀ = m'
          · subst hm₀m'
            have hwa_obs : ∀ w : u64, w.getLsbD a.val = (I.obs w).getLsbD i₀.val := fun w => by
              have hw := hval w
              simpa [hg0, I.tr_guess, boolBin_true, hm₀, hm', Bool.xor_assoc, Bool.xor_self,
                Bool.xor_false] using hw
            by_cases ha5 : 5 ≤ a.val
            · exact affine1_ne_highBit I.hobs i₀ a false ha5 fun w => by
                rw [hwa_obs w, Bool.xor_false]
            · by_cases hi₀a : i₀ = a
              · subst i₀
                have hSo4 : (outputsOf I.c .obs).card = 4 := by
                  by_contra hne4; exact ha5 (notObs_high_of_obs5 I h (by omega) a haO)
                obtain ⟨b₁, hb₁S, hb₁a⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
                obtain ⟨r₂, hr₂M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
                have hb₁O : b₁ ∉ outputsOf I.c .obs := fun h' => by
                  have := (mem_outputsOf.mp hb₁S).symm.trans (mem_outputsOf.mp h'); simp at this
                have hb₁5 : 5 ≤ b₁.val := (hnotBothLow a b₁ hb₁a.symm haO hb₁O).resolve_left ha5
                have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                have hm₀b₁ : m₀ ≠ b₁ := fun h' => by rw [h', hb₁] at hm₀o; cases hm₀o
                obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp hr₂M])
                have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                    (∀ k, u = .gate k → k < r₂) → LinTerm I.obs b₁ (fun w => I.tr w u) := by
                  intro u hult
                  rcases wire_cases u with ⟨p, rfl⟩ | ⟨j₂, rfl⟩ | ⟨q, rfl⟩
                  · exact .obsBit p fun w => I.tr_obs w p
                  · obtain ⟨m, hmS, hmo⟩ := hcov j₂
                    have hmO : m ∉ outputsOf I.c .obs := fun h' => by
                      have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this
                    have hm5 : 5 ≤ m.val :=
                      (hnotBothLow a m (fun h' => by rw [h'.symm, ha] at hmo; cases hmo) haO hmO).resolve_left ha5
                    exact .seed hm5 (fun h' => by rw [h', hb₁] at hmo; cases hmo) fun w => by
                      rw [I.tr_guess, I.digit_of_output hmo w]
                  · have hr₂2 : r₂.val = 2 := by
                      have hne0 : r₂ ≠ r₀ := fun h' => hr₀_notOut b₁ (h' ▸ hb₁)
                      have hne1 : r₂ ≠ r₁ := fun h' => hb₁a (hinj (hb₁.trans (h' ▸ ha.symm)))
                      have : r₂.val < 3 := by omega
                      have : r₁.val = 1 := rfl
                      omega
                    have hqlt : q.val < r₂.val := hult q rfl
                    rcases (show q.val = 0 ∨ q.val = 1 by omega) with h0 | h1'
                    · have hq0 : q = r₀ := Fin.ext (by omega)
                      exact .seed1XorObs m₀ a hm₀5 hm₀b₁ fun w => by
                        rw [hq0, hg0, boolBin_true, hm₀, Bool.xor_comm]
                    · have hq1 : q = r₁ := Fin.ext (by simp [r₁, h1'])
                      exact .obsBit a fun w => by rw [hq1, I.tr_gate_of_output ha w, hwa_obs w]
                exact linTerm_bin_ne_highBit I.hobs hb₁5 G₂.isXor (hLin G₂.lhs G₂.lhs_lt)
                  (hLin G₂.rhs G₂.rhs_lt) fun w =>
                    (I.tr_gate_of_output hb₁ w).symm.trans (G₂.trace_eq (I.env w))
              · by_cases hi₀5 : i₀.val < 5
                · have hw := hwa_obs (BitVec.twoPow 64 a.val)
                  simp only [I.hobs.low_lt5 _ _ hi₀5, twoPow_getLsbD, decide_true,
                    decide_eq_false hi₀a] at hw
                  exact Bool.noConfusion hw
                · obtain ⟨w, hwa, _, hi₀T⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i₀ ∅
                    (by omega) (by omega) (by simp) (by simp)
                  have hw := hwa_obs w; rw [hwa, hi₀T] at hw; exact Bool.noConfusion hw
          · have hm'O : m' ∉ outputsOf I.c .obs := fun h' => by
              have := (mem_outputsOf.mp hm'S).symm.trans (mem_outputsOf.mp h'); simp at this
            have hrew : ∀ w, (I.obs w).getLsbD i₀.val =
                (w.getLsbD a.val ^^ w.getLsbD m₀.val ^^ w.getLsbD m'.val) := fun w => by
              have hw := hval w; simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm'] at hw
              rw [hw]; exact (by decide : ∀ x y z : Bool, x = ((x ^^ y ^^ z) ^^ y ^^ z)) _ _ _
            by_cases h3high : 5 ≤ a.val ∧ 5 ≤ m₀.val ∧ 5 ≤ m'.val
            · exact zeroPinned_obsBit_ne_highBit I.hobs h3high.1 (Finset.card_le_two.trans (by decide))
                (highPair_ge h3high.2.1 h3high.2.2) i₀ fun w hw => by
                  rw [hrew w, hw m₀ (Finset.mem_insert_self _ _),
                    hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                    Bool.xor_false, Bool.xor_false]
            · have hkill_1lo_2hi : ∀ (lo hi₁ hi₂ : Fin 64), lo.val < 5 → 5 ≤ hi₁.val →
                  5 ≤ hi₂.val → hi₁ ≠ hi₂ →
                  (∀ w, (I.obs w).getLsbD i₀.val =
                    (w.getLsbD lo.val ^^ w.getLsbD hi₁.val ^^ w.getLsbD hi₂.val)) → False :=
                fun lo hi₁ hi₂ hlo h1' h2' h12 heq =>
                  I.hobs.obs_xor_obs_ne_xor_highSeedBits i₀ lo hi₁ hi₂ h1' h2' h12 fun w => by
                    rw [heq w, I.hobs.low_lt5 _ _ hlo]
                    exact (by decide : ∀ x y z : Bool, ((x ^^ y ^^ z) ^^ x) = (y ^^ z)) _ _ _
              by_cases ha5 : 5 ≤ a.val
              · by_cases hm₀5 : 5 ≤ m₀.val
                · exact hkill_1lo_2hi m' a m₀ (by omega) ha5 hm₀5 hm₀a.symm fun w => by
                    rw [hrew w]; exact (by decide : ∀ x y z : Bool, (x ^^ y ^^ z) = (z ^^ x ^^ y)) _ _ _
                · have hm'5 : 5 ≤ m'.val := (hnotBothLow m₀ m' hm₀m' hm₀O hm'O).resolve_left hm₀5
                  exact hkill_1lo_2hi m₀ a m' (by omega) ha5 hm'5 hm'a.symm fun w => by
                    rw [hrew w]; exact (by decide : ∀ x y z : Bool, (x ^^ y ^^ z) = (y ^^ x ^^ z)) _ _ _
              · have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
                have hm'5 : 5 ≤ m'.val := (hnotBothLow a m' hm'a.symm haO hm'O).resolve_left ha5
                exact hkill_1lo_2hi a m₀ m' (by omega) hm₀5 hm'5 hm₀m' hrew
      | obsGuess i j =>
        obtain ⟨m', _, hm'o⟩ := hcov j
        have hm'a : m' ≠ a := fun h' => by rw [h', ha] at hm'o; cases hm'o
        exact obs_ne_xor_seedBits_even I.hobs i a m' hm'a.symm fun w => by
          have hw := hval w
          rw [boolBin_true, I.tr_obs, I.tr_guess, I.digit_of_output hm'o] at hw
          rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · -- Subcase 3b: Both `r₀` and `r₁` are internal, so `r₂` is the unique mixed output `a`.
    push Not at hr₁out
    have h2 := S_mix_card_add_unused_le I.c hinj {r₀, r₁}
      (by rw [huniv]; exact Finset.subset_univ _)
      (fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact hr₀_notOut
        · rw [Finset.mem_singleton.mp hr]; exact hr₁out)
    rw [Finset.card_pair hne01] at h2
    have h5 := notObs_high_of_obs5 I h (by omega)
    let r₂ : Fin I.c.size := ⟨2, by omega⟩
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
    obtain ⟨r_a, _, hra⟩ := S_mix_output_is_gate I.c a haS
    have hr₂ : r_a = r₂ := Fin.ext (by
      have hne0 : r_a ≠ r₀ := fun h' => hr₀_notOut a (h' ▸ hra)
      have hne1 : r_a ≠ r₁ := fun h' => hr₁out a (h' ▸ hra)
      have : r_a.val < 3 := by omega
      have : r₁.val = 1 := rfl
      have : r_a.val ≠ 0 := fun h' => hne0 (Fin.ext (by omega))
      have : r_a.val ≠ 1 := fun h' => hne1 (Fin.ext (by omega))
      show r_a.val = 2; omega)
    subst hr₂
    have ha5 : 5 ≤ a.val := h5 a (fun h' => by
      have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h'); simp at this)
    have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧
        ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
      obtain ⟨m, hmS, hmo⟩ := hcov j
      exact ⟨m, h5 m (fun h' => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this),
        (fun h' => by rw [h', hra] at hmo; cases hmo), I.digit_of_output hmo⟩
    obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
    have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (w.getLsbD m₀.val) := fun w => by
      rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
      exact congrArg _ (hm₀ w)
    have hg1 : ∀ w : u64, I.tr w (.gate r₁) = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) :=
      fun w => htr₁ (I.env w)
    have hzero_r0 : ∀ w : u64, w.getLsbD m₀.val = false →
        I.tr w (.gate r₀) = if isXor₀ then (I.obs w).getLsbD i₀.val else false := fun w hm0 => by
      rw [hg0, hm0]; cases isXor₀ <;> simp [boolBin]
    obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (huniv ▸ Finset.mem_univ r₂)])
    have hval2 : ∀ w : u64, w.getLsbD a.val =
        boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
      (I.tr_gate_of_output hra w).symm.trans (G₂.trace_eq (I.env w))
    -- Every wire strictly earlier than `r₁` (or `< r₂` and `≠ r₁`) is a `LinTerm I.obs a`.
    have hLin_r0 : LinTerm I.obs a (fun w => I.tr w (.gate r₀)) := by
      cases isXor₀
      · exact .seedZero {m₀} (by simp) (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
          rw [hg0, hw m₀ (Finset.mem_singleton_self m₀), boolBin_false, Bool.and_false]
      · exact .seed1XorObs m₀ i₀ hm₀5 hm₀a fun w => by rw [hg0, boolBin_true, Bool.xor_comm]
    have hLin_nonR1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₂) → u ≠ .gate r₁ → LinTerm I.obs a (fun w => I.tr w u) := by
      intro u hult hne1
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · exact .obsBit p fun w => I.tr_obs w p
      · obtain ⟨m, hm5, hma, hm⟩ := hU j
        exact .seed hm5 hma fun w => by rw [I.tr_guess, hm w]
      · have hq0 : q = r₀ := Fin.ext (by
          have : q.val < 2 := hult q rfl
          have : q.val ≠ 1 := fun h' => hne1 (congrArg Wire.gate (Fin.ext h'))
          omega)
        exact hq0 ▸ hLin_r0
    have hkill_eq_r1 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₁)) → False := fun heq => by
      have hL1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (u = .gate r₀ ∨ (∃ p, u = .input (Fin.castAdd _ p)) ∨ ∃ j, u = .input (Fin.natAdd 64 j)) →
          LinTerm I.obs a (fun w => I.tr w u) := fun u hu => by
        rcases hu with rfl | ⟨p, rfl⟩ | ⟨j, rfl⟩
        · exact hLin_r0
        · exact .obsBit p fun w => I.tr_obs w p
        · obtain ⟨m, hm5, hma, hm⟩ := hU j
          exact .seed hm5 hma fun w => by rw [I.tr_guess, hm w]
      have hsub1 : (u₁ = .gate r₀ ∨ (∃ p, u₁ = .input (Fin.castAdd _ p)) ∨ ∃ j, u₁ = .input (Fin.natAdd 64 j)) ∧
          (v₁ = .gate r₀ ∨ (∃ p, v₁ = .input (Fin.castAdd _ p)) ∨ ∃ j, v₁ = .input (Fin.natAdd 64 j)) := by
        cases hshape₁ with
        | gateGate => exact ⟨Or.inl rfl, Or.inl rfl⟩
        | gateObs i => exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨i, rfl⟩)⟩
        | gateGuess j => exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨j, rfl⟩)⟩
        | obsGuess i j => exact ⟨Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)⟩
      exact linTerm_bin_ne_highBit I.hobs ha5 isXor₁ (hL1 u₁ hsub1.1) (hL1 v₁ hsub1.2) fun w =>
        (heq w).trans (hg1 w)
    -- Kill `w[a] = boolBin G₂.isXor (I.tr w u) (I.tr w (.gate r₁))` for any `u ≠ .gate r₁`.
    have hkill_r1_with : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₂) → u ≠ .gate r₁ →
        (∀ w, w.getLsbD a.val = boolBin G₂.isXor (I.tr w u) (I.tr w (.gate r₁))) → False := by
      intro u hult hne1 heq
      cases his2 : G₂.isXor
      · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
        · exact I.hobs.obs_and_ne_highBit p a ha5 (fun w => I.tr w (.gate r₁)) fun w => by
            simpa [his2, boolBin_false, I.tr_obs] using (heq w).symm
        · obtain ⟨m, _, hma, hm⟩ := hU j
          exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₁)) fun w => by
            simpa [his2, boolBin_false, I.tr_guess, hm] using heq w
        · have hq0 : q = r₀ := Fin.ext (by
            have : q.val < 2 := hult q rfl
            have : q.val ≠ 1 := fun h' => hne1 (congrArg Wire.gate (Fin.ext h'))
            omega)
          subst hq0
          cases isXor₀
          · exact highBit_ne_bit_and hm₀a
              (fun w => (I.obs w).getLsbD i₀.val && I.tr w (.gate r₁)) fun w => by
                have hw := heq w; rw [his2, boolBin_false, hg0, boolBin_false] at hw
                rw [hw]; exact (by decide : ∀ x y z : Bool, ((x && y) && z) = (y && (x && z))) _ _ _
          · obtain ⟨w, hhigh, hi₀1⟩ := I.hobs.highBits_one_obs_true {a, m₀} i₀
              (Finset.card_le_two.trans (by norm_num)) (highPair_ge ha5 hm₀5)
            have hw := heq w
            rw [his2, boolBin_false, hg0, boolBin_true, hi₀1, hhigh a (Finset.mem_insert_self a _),
              hhigh m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
              Bool.xor_self, Bool.false_and] at hw
            exact Bool.noConfusion hw
      · have heq' : ∀ w, w.getLsbD a.val = (I.tr w (.gate r₁) ^^ I.tr w u) := fun w => by
          simpa [his2, boolBin_true, Bool.xor_comm] using heq w
        rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
        · -- `r₁ ^^ obs[p]`
          cases hshape₁ with
          | gateGate =>
            cases isXor₁
            · cases isXor₀
              · exact (Obs1.bit p fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m₀}) (by simp)
                  (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_false, Bool.and_self,
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀)), I.tr_obs] at this
                    simpa using this
              · exact (Obs1.xor2 i₀ p fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m₀}) (by simp)
                  (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_false, Bool.and_self,
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀)), I.tr_obs] at this
                    simpa using this
            · exact affine1_ne_highBit I.hobs p a false ha5 fun w => by
                simpa [hg1, boolBin_true, Bool.xor_self, Bool.false_xor, Bool.xor_false, I.tr_obs] using heq' w
          | gateObs i =>
            cases isXor₁
            · cases isXor₀
              · exact (Obs1.bit p fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m₀}) (by simp)
                  (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_false, I.tr_obs,
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                    simpa [I.tr_obs] using this
              · by_cases hpi₀ : p = i₀
                · subst hpi₀
                  by_cases hpi : p = i
                  · subst hpi
                    exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m₀}) (by simp)
                      (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
                        have := heq' w
                        rw [hg1, boolBin_false, I.tr_obs,
                          hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                        simpa [Bool.and_self, Bool.xor_self] using this
                  · obtain ⟨w, hlow, hp1, hi0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p i
                      Finset.card_le_two (highPair_ge ha5 hm₀5) hpi
                    have hw := heq' w
                    rw [hg1, boolBin_false, I.tr_obs,
                      hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                      hlow a (Finset.mem_insert_self a _)] at hw
                    simp only [↓reduceIte, I.tr_obs] at hw
                    rw [hp1, hi0] at hw
                    exact Bool.noConfusion hw
                · obtain ⟨w, hlow, hp1, hi₀0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} p i₀
                    Finset.card_le_two (highPair_ge ha5 hm₀5) hpi₀
                  have hw := heq' w
                  rw [hg1, boolBin_false, I.tr_obs,
                    hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                    hlow a (Finset.mem_insert_self a _)] at hw
                  simp only [↓reduceIte, I.tr_obs] at hw
                  rw [hp1, hi₀0] at hw
                  exact Bool.noConfusion hw
            · cases isXor₀
              · exact (Obs1.xor2 i p fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m₀}) (by simp)
                  (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_true, I.tr_obs,
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                    simpa [I.tr_obs] using this
              · exact (Obs1.xor2 i p fun _ => rfl).xor_bit_ne_xor_highSeedBits I.hobs ha5 hm₀5
                  hm₀a.symm i₀ fun w => by
                    have hw := heq' w; simp only [hg1, hg0, I.tr_obs, boolBin_true] at hw
                    rw [hw]
                    exact (by decide : ∀ x y z t : Bool, (x ^^ (z ^^ t)) = ((((x ^^ y) ^^ z) ^^ t) ^^ y))
                      _ _ _ _
          | gateGuess j' =>
            obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            cases isXor₁
            · exact zeroPinned_obsBit_ne_highBit I.hobs ha5 (S := {m'}) (by simp) (by simpa using hm'5) p
                fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_false, I.tr_guess, I.tr_obs, hm',
                    hw m' (Finset.mem_singleton_self m')] at this
                  simpa using this
            · cases isXor₀
              · exact zeroPinned_obsBit_ne_highBit I.hobs ha5 (Finset.card_le_two.trans (by omega))
                  (highPair_ge hm₀5 hm'5) p fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_true, I.tr_guess, I.tr_obs, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
              · exact (Obs1.xor2 i₀ p fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                  Finset.card_le_two (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5)
                  fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_true, I.tr_guess, I.tr_obs, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
          | obsGuess i j' =>
            obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            cases isXor₁
            · exact zeroPinned_obsBit_ne_highBit I.hobs ha5 (S := {m'}) (by simp) (by simpa using hm'5) p
                fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                    hw m' (Finset.mem_singleton_self m')] at this
                  simpa [I.tr_obs] using this
            · exact (Obs1.xor2 i p fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m'}) (by simp)
                (by simpa using hm'a.symm) (by simpa using hm'5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                    hw m' (Finset.mem_singleton_self m')] at this
                  simpa [I.tr_obs] using this
        · -- `r₁ ^^ w[m]`
          obtain ⟨m, hm5, hma, hm⟩ := hU j
          cases hshape₁ with
          | gateGate =>
            cases isXor₁
            · cases isXor₀
              · exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                  Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_false, Bool.and_self, I.tr_guess, hm,
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                    simpa using this
              · exact zeroPinned_obsBit_ne_highBit I.hobs ha5 (Finset.card_le_two.trans (by omega))
                  (highPair_ge hm₀5 hm5) i₀ fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_false, Bool.and_self, I.tr_guess, hm,
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                    simpa using this
            · exact highBit_ne_boolBin_bits hma hma false fun w => by
                simpa [hg1, boolBin_true, Bool.xor_self, Bool.false_xor, I.tr_guess, hm,
                  boolBin_false, Bool.and_self] using heq' w
          | gateObs i =>
            cases isXor₁ <;> cases isXor₀
            · exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm,
                    hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
            · exact (Obs1.and2 i₀ i fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm,
                    hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
            · exact (Obs1.bit i fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm,
                    hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
            · exact (Obs1.xor2 i₀ i fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm,
                    hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
          | gateGuess j' =>
            obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            cases isXor₁
            · exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm'a hma) (highPair_ge hm'5 hm5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_false, I.tr_guess, I.tr_guess, hm', hm,
                    hw m' (Finset.mem_insert_self m' _),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
            · cases isXor₀
              · have hw := heq' (BitVec.twoPow 64 a.val)
                simp only [hg1, hg0, I.tr_guess, boolBin_true, boolBin_false, hm', hm,
                  twoPow_getLsbD, decide_true, decide_eq_false hm₀a, decide_eq_false hm'a,
                  decide_eq_false hma, Bool.and_false, Bool.xor_false] at hw
                exact Bool.noConfusion hw
              · exact zeroPinned_obsBit_ne_highBit I.hobs ha5
                  ((Finset.card_insert_le m₀ {m', m}).trans (by have := Finset.card_le_two (a := m') (b := m); omega))
                  ((Finset.forall_mem_insert _ _ _).mpr ⟨hm₀5, highPair_ge hm'5 hm5⟩) i₀ fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_true, I.tr_guess, I.tr_guess, hm', hm,
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_insert_self m' _)),
                      hw m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m)))] at this
                    simpa using this
          | obsGuess i j' =>
            obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            cases isXor₁
            · exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm'a hma) (highPair_ge hm'5 hm5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, I.tr_guess, hm', hm,
                    hw m' (Finset.mem_insert_self m' _),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
            · exact (Obs1.bit i fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm'a hma) (highPair_ge hm'5 hm5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, I.tr_guess, hm', hm,
                    hw m' (Finset.mem_insert_self m' _),
                    hw m (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))] at this
                  simpa using this
        · -- `r₁ ^^ r₀`
          have hq0 : q = r₀ := Fin.ext (by
            have : q.val < 2 := hult q rfl
            have : q.val ≠ 1 := fun h' => hne1 (congrArg Wire.gate (Fin.ext h'))
            omega)
          subst hq0
          cases hshape₁ with
          | gateGate =>
            cases isXor₁
            · exact not_const_highBit a false fun w => by
                simpa [hg1, boolBin_false, Bool.and_self, Bool.xor_self] using heq' w
            · exact linTerm_ne_highBit I.hobs ha5 hLin_r0 fun w => by
                simpa [hg1, boolBin_true, Bool.xor_self, Bool.false_xor] using heq' w
          | gateObs i =>
            cases isXor₁
            · cases isXor₀
              · exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m₀}) (by simp)
                  (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_false, I.tr_obs,
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                    simpa using this
              · by_cases hi : i₀ = i
                · subst hi
                  exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m₀}) (by simp)
                    (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
                      have := heq' w
                      rw [hg1, boolBin_false, I.tr_obs,
                        hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                      simpa [Bool.and_self, Bool.xor_self] using this
                · obtain ⟨w, hlow, hi₀1, hi0⟩ := I.hobs.highBits_zero_obs_true_false {a, m₀} i₀ i
                    Finset.card_le_two (highPair_ge ha5 hm₀5) hi
                  have hw := heq' w
                  rw [hg1, boolBin_false, I.tr_obs,
                    hzero_r0 w (hlow m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀))),
                    hlow a (Finset.mem_insert_self a _), hi₀1, hi0] at hw
                  exact Bool.noConfusion hw
            · exact affine1_ne_highBit I.hobs i a false ha5 fun w => by
                have hw := heq' w; rw [hg1, boolBin_true, I.tr_obs] at hw
                rw [hw, Bool.xor_false]
                exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ x) = y) _ _
          | gateGuess j' =>
            obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            cases isXor₁
            · cases isXor₀
              · exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 (S := {m₀}) (by simp)
                  (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_false, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))] at this
                    simpa using this
              · exact zeroPinned_obsBit_ne_highBit I.hobs ha5 (Finset.card_le_two.trans (by omega))
                  (highPair_ge hm₀5 hm'5) i₀ fun w hw => by
                    have := heq' w
                    rw [hg1, boolBin_false, I.tr_guess, hm',
                      hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                      hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                    simpa using this
            · exact highBit_ne_boolBin_bits hm'a hm'a false fun w => by
                have hw := heq' w; rw [hg1, boolBin_true, I.tr_guess, hm'] at hw
                rw [hw, boolBin_false, Bool.and_self]
                exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ x) = y) _ _
          | obsGuess i j' =>
            obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
            cases isXor₁ <;> cases isXor₀
            · exact (Obs1.const false fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                    hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                  simpa using this
            · exact (Obs1.bit i₀ fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_false, I.tr_obs, I.tr_guess, hm',
                    hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                  simpa using this
            · exact (Obs1.bit i fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                    hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                  simpa using this
            · exact (Obs1.xor2 i i₀ fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5
                Finset.card_le_two (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5) fun w hw => by
                  have := heq' w
                  rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm',
                    hzero_r0 w (hw m₀ (Finset.mem_insert_self m₀ _)),
                    hw m' (Finset.mem_insert_of_mem (Finset.mem_singleton_self m'))] at this
                  simpa using this
    by_cases hL1 : G₂.lhs = .gate r₁
    · by_cases hR1 : G₂.rhs = .gate r₁
      · cases his2 : G₂.isXor
        · exact hkill_eq_r1 fun w => by
            simpa [his2, hL1, hR1, boolBin_false, Bool.and_self] using hval2 w
        · exact not_const_highBit a false fun w => by
            simpa [his2, hL1, hR1, boolBin_true, Bool.xor_self] using hval2 w
      · exact hkill_r1_with G₂.rhs G₂.rhs_lt hR1 fun w => by rw [hval2 w, hL1, boolBin_comm]
    · by_cases hR1 : G₂.rhs = .gate r₁
      · exact hkill_r1_with G₂.lhs G₂.lhs_lt hL1 fun w => by rw [hval2 w, hR1]
      · exact linTerm_bin_ne_highBit I.hobs ha5 G₂.isXor
          (hLin_nonR1 G₂.lhs G₂.lhs_lt hL1) (hLin_nonR1 G₂.rhs G₂.rhs_lt hR1) hval2

/-! ### Case 4: Earliest Mix Gate Is Internal, Exactly 2 Mixed Gates -/

private lemma covered_even_r0_internal_2mix (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀)
    (hGm2 : (gatesOf I.c .mix).card = 2) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub
  have h1 := S_mix_card_add_unused_le I.c hinj {r₀}
    (Finset.singleton_subset_iff.mpr hmin.1)
    (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact hr₀_notOut k)
  rw [Finset.card_singleton] at h1
  have h5 := notObs_high_of_obs5 I h (by omega)
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
  obtain ⟨r₁, hr₁M, ha⟩ := S_mix_output_is_gate I.c a haS
  have ha5 : 5 ≤ a.val := h5 a (fun h' => by
    have := (mem_outputsOf.mp haS).symm.trans (mem_outputsOf.mp h'); simp at this)
  have hne01 : r₀ ≠ r₁ := fun h' => hr₀_notOut a (h' ▸ ha)
  have hGmix_pair : gatesOf I.c .mix = {r₀, r₁} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hmin.1 (Finset.singleton_subset_iff.mpr hr₁M))
      (by rw [Finset.card_pair hne01, hGm2])).symm
  obtain ⟨⟨isXor₀, uObs₀, uGuess₀, _, _, _, htr₀⟩, huObs₀, huGuess₀⟩ :=
    earliestMixGate_inputs I.c hmin
  have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ (I.tr w uObs₀) (I.tr w uGuess₀) := fun w => htr₀ (I.env w)
  obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
  have hval1 : ∀ w : u64, w.getLsbD a.val =
      boolBin G₁.isXor (I.tr w G₁.lhs) (I.tr w G₁.rhs) := fun w =>
    (I.tr_gate_of_output ha w).symm.trans (G₁.trace_eq (I.env w))
  by_cases hGg : (gatesOf I.c .guess).card = 0
  · -- Subcase 4a: no guess gates, at most 1 `const ∪ obs` gate.
    have hcov := covered_guess_surj I h hGg
    have hU : ∀ j : Fin (digitWidth I.rs), ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧
        ∀ w : u64, I.digit w j = w.getLsbD m.val := fun j => by
      obtain ⟨m, hmS, hmo⟩ := hcov j
      exact ⟨m, h5 m (fun h' => by
          have := (mem_outputsOf.mp hmS).symm.trans (mem_outputsOf.mp h'); simp at this),
        (fun h' => by rw [h', ha] at hmo; cases hmo), I.digit_of_output hmo⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (digitWidth I.rs), uGuess₀ = .input (Fin.natAdd 64 j₀) := by
      rcases wire_cases uGuess₀ with ⟨p, rfl⟩ | ⟨j₀, rfl⟩ | ⟨k, rfl⟩
      · rw [wireClass_castAdd] at huGuess₀; simp at huGuess₀
      · exact ⟨j₀, rfl⟩
      · exact absurd (Finset.card_eq_zero.mp hGg ▸ mem_gatesOf.mpr huGuess₀) (Finset.notMem_empty k)
    obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
    have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ (I.tr w uObs₀) (w.getLsbD m₀.val) := fun w => by
      rw [hg0, hj₀, I.tr_guess, hm₀]
    have hSmall : (gatesOf I.c .const ∪ gatesOf I.c .obs).card ≤ 1 := by
      have hdisj : Disjoint (gatesOf I.c .const) (gatesOf I.c .obs) :=
        Finset.disjoint_left.mpr fun x h1' h2' => by
          have := (mem_gatesOf.mp h1').symm.trans (mem_gatesOf.mp h2'); simp at this
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hgf_obs1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (wireClass I.c u).hasGuess = false → Obs1 I.obs (fun w => I.tr w u) := fun u hu =>
      obs1_of_guessFree_prev_le1 I hu fun s hs => by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk hlt
        have hsG : s ∈ gatesOf I.c .const ∪ gatesOf I.c .obs := by
          rcases wire_cases_guessFree (hs ▸ hu) with ⟨p, hp⟩ | ⟨s', hs', hs'G⟩
          · cases hp
          · exact (Wire.gate.inj hs') ▸ hs'G
        exact lt_irrefl _ ((Finset.card_le_one.mp hSmall k hk s hsG) ▸ hlt)
    have huObs₀_1 : Obs1 I.obs (fun w => I.tr w uObs₀) := hgf_obs1 uObs₀ (by rw [huObs₀])
    have hLin_nonR0 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → LinTerm I.obs a (fun w => I.tr w u) := by
      intro u hult hne0
      cases hgu : (wireClass I.c u).hasGuess
      · exact .obs1 (hgf_obs1 u hgu)
      · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
        · rw [wireClass_castAdd] at hgu; cases hgu
        · obtain ⟨m, hm5, hma, hm⟩ := hU j
          exact .seed hm5 hma fun w => by rw [I.tr_guess, hm w]
        · cases hqo : (wireClass I.c (.gate q)).hasObs
          · exact absurd (Finset.card_eq_zero.mp hGg ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu))
              (Finset.notMem_empty q)
          · rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu)) with rfl | hq1
            · exact absurd rfl hne0
            · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
    cases isXor₀
    · -- When `isXor₀ = false`, `r₀` itself is `LinTerm.seedZero {m₀}`!
      have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ k, u = .gate k → k < r₁) → LinTerm I.obs a (fun w => I.tr w u) := fun u hult => by
        by_cases h0 : u = .gate r₀
        · subst h0
          exact .seedZero {m₀} (by simp) (by simpa using hm₀a.symm) (by simpa using hm₀5) fun w hw => by
            rw [hg0', hw m₀ (Finset.mem_singleton_self m₀), boolBin_false, Bool.and_false]
        · exact hLin_nonR0 u hult h0
      exact linTerm_bin_ne_highBit I.hobs ha5 G₁.isXor (hLin G₁.lhs G₁.lhs_lt)
        (hLin G₁.rhs G₁.rhs_lt) hval1
    · -- When `isXor₀ = true`, `r₀` is `uObs₀ ^^ w[m₀]`.
      have hkill_eq_r0 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False := fun heq =>
        huObs₀_1.ne_xor_highSeedBits I.hobs ha5 hm₀5 hm₀a.symm fun w => by
          have hw := heq w; rw [hg0', boolBin_true] at hw
          rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
      have hkill_with_r0 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ →
          (∀ w, w.getLsbD a.val = boolBin G₁.isXor (I.tr w u) (I.tr w (.gate r₀))) → False := by
        intro u hult hne0 heq
        cases his1 : G₁.isXor
        · cases hgu : (wireClass I.c u).hasGuess
          · have hu1 := (hgf_obs1 u hgu).and_eq_highBit_imp_true I.hobs ha5
              fun w => by simpa [his1, boolBin_false] using heq w
            exact hkill_eq_r0 fun w => by rw [heq w, his1, boolBin_false, hu1 w, Bool.true_and]
          · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
            · rw [wireClass_castAdd] at hgu; cases hgu
            · obtain ⟨m, _, hma, hm⟩ := hU j
              exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
                simpa [his1, boolBin_false, I.tr_guess, hm] using heq w
            · cases hqo : (wireClass I.c (.gate q)).hasObs
              · exact absurd (Finset.card_eq_zero.mp hGg ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu))
                  (Finset.notMem_empty q)
              · rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu)) with rfl | hq1
                · exact absurd rfl hne0
                · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
        · cases hgu : (wireClass I.c u).hasGuess
          · -- `u` is guess-free and `uObs₀` is guess-free, with `≤ 1` `const ∪ obs` gate total.
            have hxor : ∀ w, (I.tr w u ^^ I.tr w uObs₀) = (w.getLsbD a.val ^^ w.getLsbD m₀.val) :=
              fun w => by
                have hw := heq w; rw [his1, boolBin_true, hg0', boolBin_true] at hw
                rw [hw]; exact (by decide : ∀ x y z : Bool, (x ^^ y) = ((x ^^ (y ^^ z)) ^^ z)) _ _ _
            rcases wire_cases_guessFree hgu with ⟨p, rfl⟩ | ⟨s, rfl, hsG⟩
            · exact huObs₀_1.xor_bit_ne_xor_highSeedBits I.hobs ha5 hm₀5 hm₀a.symm p fun w => by
                simpa [I.tr_obs] using hxor w
            · rcases wire_cases_guessFree (by rw [huObs₀] : (wireClass I.c uObs₀).hasGuess = false) with
                ⟨p, hp⟩ | ⟨s', hs', hs'G⟩
              · exact (hgf_obs1 (.gate s) hgu).xor_bit_ne_xor_highSeedBits I.hobs ha5 hm₀5 hm₀a.symm p
                  fun w => by simpa [hp, I.tr_obs, Bool.xor_comm] using hxor w
              · have hss : s = s' := Finset.card_le_one.mp hSmall s hsG s' hs'G
                exact const_ne_xor_bits hm₀a.symm false fun w => by
                  simpa [hs', hss, Bool.xor_self] using (hxor w).symm
          · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
            · rw [wireClass_castAdd] at hgu; cases hgu
            · obtain ⟨m, hm5, hma, hm⟩ := hU j
              exact huObs₀_1.zeroPinned_ne_highBit I.hobs ha5 Finset.card_le_two
                (highPair_notMem hma hm₀a) (highPair_ge hm5 hm₀5) fun w hw => by
                  have h' := heq w
                  rw [his1, boolBin_true, I.tr_guess, hm, hg0', boolBin_true,
                    hw m (Finset.mem_insert_self m _),
                    hw m₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀)),
                    Bool.false_xor, Bool.xor_false] at h'
                  exact h'
            · cases hqo : (wireClass I.c (.gate q)).hasObs
              · exact absurd (Finset.card_eq_zero.mp hGg ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu))
                  (Finset.notMem_empty q)
              · rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr (WireClass.ext hqo hgu)) with rfl | hq1
                · exact absurd rfl hne0
                · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
      by_cases hL0 : G₁.lhs = .gate r₀
      · by_cases hR0 : G₁.rhs = .gate r₀
        · cases his1 : G₁.isXor
          · exact hkill_eq_r0 fun w => by
              simpa [his1, hL0, hR0, boolBin_false, Bool.and_self] using hval1 w
          · exact not_const_highBit a false fun w => by
              simpa [his1, hL0, hR0, boolBin_true, Bool.xor_self] using hval1 w
        · exact hkill_with_r0 G₁.rhs G₁.rhs_lt hR0 fun w => by
            rw [hval1 w, hL0, boolBin_comm]
      · by_cases hR0 : G₁.rhs = .gate r₀
        · exact hkill_with_r0 G₁.lhs G₁.lhs_lt hL0 fun w => by rw [hval1 w, hR0]
        · exact linTerm_bin_ne_highBit I.hobs ha5 G₁.isXor
            (hLin_nonR0 G₁.lhs G₁.lhs_lt hL0) (hLin_nonR0 G₁.rhs G₁.rhs_lt hR0) hval1
  · -- Subcase 4b: `gatesOf .guess = 1, gatesOf .const = 0, gatesOf .obs = 0`.
    have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
    have hGc0 : (gatesOf I.c .const).card = 0 := by omega
    have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
    have hObs_in : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        wireClass I.c u = .obs → ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hu => by
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨p, rfl⟩
      · rw [wireClass_natAdd] at hu; simp at hu
      · exact absurd (Finset.card_eq_zero.mp hGo0 ▸ mem_gatesOf.mpr hu) (Finset.notMem_empty k)
    obtain ⟨i₀, hi₀⟩ := hObs_in uObs₀ huObs₀
    have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.tr w uGuess₀) := fun w => by
      rw [hg0, hi₀, I.tr_obs]
    have hclear : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, wireClass I.c u = .guess →
        ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ a ∉ S ∧ (∀ k ∈ S, 5 ≤ k.val) ∧
          ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w u = false := fun u hu => by
      obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
        h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl u hu
      refine ⟨S, by omega, fun haS' => ?_, fun k hk => h5 k (fun h' => by
        have := (mem_outputsOf.mp (hSsub hk)).symm.trans (mem_outputsOf.mp h'); simp at this), hZ⟩
      have := (mem_outputsOf.mp (hSsub haS')).symm.trans (mem_outputsOf.mp haS); simp at this
    obtain ⟨S₀, hS₀c, haS₀, hS₀h, hZ₀⟩ := hclear uGuess₀ huGuess₀
    have hLin_nonR0 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → LinTerm I.obs a (fun w => I.tr w u) := by
      intro u hult hne0
      cases hcu : wireClass I.c u with
      | mk ho hg =>
        cases ho <;> cases hg
        · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
          · rw [wireClass_castAdd] at hcu; simp at hcu
          · rw [wireClass_natAdd] at hcu; simp at hcu
          · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr hcu) (Finset.notMem_empty k)
        · obtain ⟨S, hSc, haS', hSh, hZ⟩ := hclear u hcu
          exact .seedZero S hSc haS' hSh hZ
        · obtain ⟨p, hp⟩ := hObs_in u hcu
          exact .obsBit p fun w => by rw [hp, I.tr_obs]
        · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
          · rw [wireClass_castAdd] at hcu; simp at hcu
          · rw [wireClass_natAdd] at hcu; simp at hcu
          · rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr hcu) with rfl | hq1
            · exact absurd rfl hne0
            · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
    cases isXor₀
    · -- `isXor₀ = false`: `r₀` itself is `LinTerm.seedZero S₀`.
      have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ k, u = .gate k → k < r₁) → LinTerm I.obs a (fun w => I.tr w u) := fun u hult => by
        by_cases h0 : u = .gate r₀
        · subst h0
          exact .seedZero S₀ hS₀c haS₀ hS₀h fun w hw => by
            rw [hg0', boolBin_false, hZ₀ w hw, Bool.and_false]
        · exact hLin_nonR0 u hult h0
      exact linTerm_bin_ne_highBit I.hobs ha5 G₁.isXor (hLin G₁.lhs G₁.lhs_lt)
        (hLin G₁.rhs G₁.rhs_lt) hval1
    · -- `isXor₀ = true`: `r₀` is `obs[i₀] ^^ uGuess₀`.
      have hkill_with_r0 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ →
          (∀ w, w.getLsbD a.val = boolBin G₁.isXor (I.tr w u) (I.tr w (.gate r₀))) → False := by
        intro u hult hne0 heq
        cases hcu : wireClass I.c u with
        | mk ho hg =>
          cases ho <;> cases hg
          · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
            · rw [wireClass_castAdd] at hcu; simp at hcu
            · rw [wireClass_natAdd] at hcu; simp at hcu
            · exact absurd (Finset.card_eq_zero.mp hGc0 ▸ mem_gatesOf.mpr hcu) (Finset.notMem_empty k)
          · obtain ⟨S₁, hS₁c, haS₁, hS₁h, hZ₁⟩ := hclear u hcu
            cases his1 : G₁.isXor
            · have hw := heq (BitVec.twoPow 64 a.val)
              rw [his1, boolBin_false, hZ₁ _ (fun k hk => by
                rw [twoPow_getLsbD, decide_eq_false (fun h' => by subst h'; exact haS₁ hk)]),
                Bool.false_and, twoPow_getLsbD_self] at hw
              exact Bool.noConfusion hw
            · exact zeroPinned_obsBit_ne_highBit I.hobs ha5
                ((Finset.card_union_le S₀ S₁).trans (by omega))
                (fun k hk => (Finset.mem_union.mp hk).elim (hS₀h k) (hS₁h k)) i₀ fun w hw => by
                  have h' := heq w
                  rw [his1, boolBin_true, hg0', boolBin_true,
                    hZ₀ w (fun k hk => hw k (Finset.mem_union_left _ hk)),
                    hZ₁ w (fun k hk => hw k (Finset.mem_union_right _ hk)),
                    Bool.false_xor, Bool.xor_false] at h'
                  exact h'
          · obtain ⟨p, hp⟩ := hObs_in u hcu
            cases his1 : G₁.isXor
            · exact I.hobs.obs_and_ne_highBit p a ha5 (fun w => I.tr w (.gate r₀)) fun w => by
                simpa [his1, boolBin_false, hp, I.tr_obs] using (heq w).symm
            · exact (Obs1.xor2 p i₀ fun _ => rfl).zeroPinned_ne_highBit I.hobs ha5 hS₀c haS₀ hS₀h
                fun w hw => by
                  have h' := heq w
                  rw [his1, boolBin_true, hp, I.tr_obs, hg0', boolBin_true, hZ₀ w hw,
                    Bool.xor_false] at h'
                  exact h'
          · rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
            · rw [wireClass_castAdd] at hcu; simp at hcu
            · rw [wireClass_natAdd] at hcu; simp at hcu
            · rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr hcu) with rfl | hq1
              · exact absurd rfl hne0
              · exact absurd (Finset.mem_singleton.mp hq1) (hult q rfl).ne
      by_cases hL0 : G₁.lhs = .gate r₀
      · by_cases hR0 : G₁.rhs = .gate r₀
        · cases his1 : G₁.isXor
          · exact zeroPinned_obsBit_ne_highBit I.hobs ha5 (by omega) hS₀h i₀ fun w hw => by
              have h' := hval1 w
              rw [his1, hL0, hR0, boolBin_false, Bool.and_self, hg0', boolBin_true, hZ₀ w hw,
                Bool.xor_false] at h'
              exact h'
          · exact not_const_highBit a false fun w => by
              simpa [his1, hL0, hR0, boolBin_true, Bool.xor_self] using hval1 w
        · exact hkill_with_r0 G₁.rhs G₁.rhs_lt hR0 fun w => by rw [hval1 w, hL0, boolBin_comm]
      · by_cases hR0 : G₁.rhs = .gate r₀
        · exact hkill_with_r0 G₁.lhs G₁.lhs_lt hL0 fun w => by rw [hval1 w, hR0]
        · exact linTerm_bin_ne_highBit I.hobs ha5 G₁.isXor
            (hLin_nonR0 G₁.lhs G₁.lhs_lt hL0) (hLin_nonR0 G₁.rhs G₁.rhs_lt hR0) hval1

/-! ### Main 0-Slack Impossibility Theorem -/

/-- No 3-gate even-parity inverter exists in the 0-slack (`EvenCovered`) regime. -/
public lemma covered_impossible_even (I : EvenParityInv) (h : EvenCovered I.toInvCircuit) :
    False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 : (outputsOf I.c .obs).card ≤ 5 :=
    card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub
  have hne : (gatesOf I.c .mix).Nonempty := Finset.card_pos.mp (by omega)
  let r₀ := (gatesOf I.c .mix).min' hne
  have hmin := (gatesOf I.c .mix).isLeast_min' hne
  by_cases hr₀_out : ∃ a, I.c.outputs a = .gate r₀
  · obtain ⟨a, ha⟩ := hr₀_out
    obtain ⟨⟨isXor, uObs, uGuess, _, _, _, htr⟩, huObs, huGuess⟩ :=
      earliestMixGate_inputs I.c hmin
    dsimp only at huObs huGuess
    rcases wire_cases uObs with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨r', rfl⟩
    · exact covered_even_r0_out_obsInput I h hmin ha isXor huGuess fun w => by
        rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, I.tr_obs]
    · rw [wireClass_natAdd] at huObs; simp at huObs
    · exact covered_even_r0_out_obsGate I h hmin (mem_gatesOf.mpr huObs) ha isXor huGuess fun w => by
        rw [← I.tr_gate_of_output ha w, InvCircuit.tr, htr, ← InvCircuit.tr, ← InvCircuit.tr]
  · push Not at hr₀_out
    have h1 := S_mix_card_add_unused_le I.c hinj {r₀}
      (Finset.singleton_subset_iff.mpr hmin.1)
      (fun r hr k => by rw [Finset.mem_singleton] at hr; subst hr; exact hr₀_out k)
    rw [Finset.card_singleton] at h1
    by_cases hGm3 : (gatesOf I.c .mix).card = 3
    · exact covered_even_r0_internal_3mix I h hmin hr₀_out hGm3
    · exact covered_even_r0_internal_2mix I h hmin hr₀_out (by omega)
