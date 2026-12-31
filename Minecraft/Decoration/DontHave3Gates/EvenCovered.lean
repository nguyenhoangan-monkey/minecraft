module

public import Minecraft.Decoration.DontHave3Gates.EvenBarriers
import Batteries.Data.BitVec.Lemmas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

open Cslib.Circuits

lemma notMem_outputsOf_of_mem {D : ℕ} {c : Gf2Circuit (64 + D) 64} {x y : WireClass}
    {k : Fin 64} (hk : k ∈ outputsOf c x) (hxy : x ≠ y := by simp) : k ∉ outputsOf c y :=
  fun h' => hxy ((mem_outputsOf.mp hk).symm.trans (mem_outputsOf.mp h'))

lemma mem_outputsOf_of_gate {D : ℕ} {c : Gf2Circuit (64 + D) 64} {x : WireClass} {a : Fin 64}
    {r : Fin c.size} (ha : c.outputs a = .gate r) (hr : r ∈ gatesOf c x) : a ∈ outputsOf c x :=
  mem_outputsOf.mpr (ha ▸ mem_gatesOf.mp hr)

lemma gatesOf_card_zero_absurd {D : ℕ} {c : Gf2Circuit (64 + D) 64} {x : WireClass}
    (h0 : (gatesOf c x).card = 0) {q : Fin c.size} (hq : wireClass c (.gate q) = x) : False :=
  Finset.notMem_empty q (Finset.card_eq_zero.mp h0 ▸ mem_gatesOf.mpr hq)

lemma guessInput_of_no_guessGates {D : ℕ} {c : Gf2Circuit (64 + D) 64}
    (hGg : (gatesOf c .guess).card = 0) {u : Wire (64 + D) c.size} (hu : wireClass c u = .guess) :
    ∃ j : Fin D, u = .input (Fin.natAdd 64 j) := by
  rcases wire_cases u with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · rw [wireClass_castAdd] at hu; simp at hu
  · exact ⟨j, rfl⟩
  · exact (gatesOf_card_zero_absurd hGg hu).elim

lemma twoPow_bits_false_of_notMem {a : Fin 64} {S : Finset (Fin 64)} (haS : a ∉ S) :
    ∀ k ∈ S, (BitVec.twoPow 64 a.val).getLsbD k.val = false := fun k hk => by
  rw [twoPow_getLsbD, decide_eq_false (fun h' => by subst h'; exact haS hk)]

lemma twoPow_getLsbD_ne {a k : Fin 64} (h : k ≠ a) :
    (BitVec.twoPow 64 k.val).getLsbD a.val = false := by
  rw [twoPow_getLsbD, decide_eq_false (Ne.symm h)]

lemma obs_low_twoPow_self {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {i : Fin 64} (hi5 : i.val < 5) :
    (obs (BitVec.twoPow 64 i.val)).getLsbD i.val = true := by
  rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD_self]

lemma obs_low_twoPow_ne {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {i k : Fin 64} (hi5 : i.val < 5) (hki : k ≠ i) :
    (obs (BitVec.twoPow 64 k.val)).getLsbD i.val = false := by
  rw [hobs.low_lt5 _ _ hi5, twoPow_getLsbD_ne hki]

lemma xor_cleared_at_twoPow {a k : Fin 64} {x g : u64 → Bool} (hka : k ≠ a)
    (hx : x (BitVec.twoPow 64 k.val) = true) (hg : g (BitVec.twoPow 64 k.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = (x w ^^ g w)) : False := by
  have hw := hval (BitVec.twoPow 64 k.val)
  rw [twoPow_getLsbD_ne hka, hx, hg, Bool.xor_false] at hw
  exact Bool.noConfusion hw

lemma xor_cleared_self_at_twoPow {a : Fin 64} {x g : u64 → Bool}
    (hx : x (BitVec.twoPow 64 a.val) = false) (hg : g (BitVec.twoPow 64 a.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = (x w ^^ g w)) : False := by
  have hw := hval (BitVec.twoPow 64 a.val)
  rw [twoPow_getLsbD_self, hx, hg, Bool.xor_false] at hw
  exact Bool.noConfusion hw

lemma and_cleared_self_at_twoPow {a : Fin 64} {x g : u64 → Bool}
    (hx : x (BitVec.twoPow 64 a.val) = true) (hg : g (BitVec.twoPow 64 a.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = (x w && g w)) : False := by
  have hw := hval (BitVec.twoPow 64 a.val)
  rw [twoPow_getLsbD_self, hx, hg, Bool.and_false] at hw
  exact Bool.noConfusion hw

lemma xor_lowObs_cleared_ne_seed {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {a i : Fin 64} (hi5 : i.val < 5) (hia : i ≠ a) {g : u64 → Bool}
    (hg : g (BitVec.twoPow 64 i.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = ((obs w).getLsbD i.val ^^ g w)) : False :=
  xor_cleared_at_twoPow hia (obs_low_twoPow_self hobs hi5) hg hval

lemma and_lowObs_cleared_self_ne_seed {obs : u64 → u64} (hobs : EvenParityObsProps obs)
    {a : Fin 64} (ha5 : a.val < 5) {g : u64 → Bool}
    (hg : g (BitVec.twoPow 64 a.val) = false)
    (hval : ∀ w : u64, w.getLsbD a.val = ((obs w).getLsbD a.val && g w)) : False :=
  and_cleared_self_at_twoPow (obs_low_twoPow_self hobs ha5) hg hval

lemma mix_card_add_one_le_of_unused {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs) {r : Fin c.size} (hr : r ∈ gatesOf c .mix)
    (hout : ∀ k, c.outputs k ≠ .gate r) : (outputsOf c .mix).card + 1 ≤ (gatesOf c .mix).card := by
  simpa using S_mix_card_add_unused_le c hinj {r} (Finset.singleton_subset_iff.mpr hr)
    fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact hout

lemma covered_card_guess (I : EvenParityInv) (h : EvenCovered I.toInvCircuit) :
    (outputsOf I.c .guess).card = digitWidth I.rs :=
  (digitWidth_of_prod_eq_two_pow I.rs _ h.prod_eq).symm

lemma covered_card_obs_le5 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit) :
    (outputsOf I.c .obs).card ≤ 5 :=
  card_lowBits (n := 5) (by decide) ▸ Finset.card_le_card h.obs_sub

lemma covered_guess_surj_of_card (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hJ : (guessInIndices I.c).card = (outputsOf I.c .guess).card) :
    ∀ j : Fin (digitWidth I.rs),
      ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) := fun j => by
  have huniv : guessInIndices I.c = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hJ, covered_card_guess I h, Fintype.card_fin])
  have hj : j ∈ guessInIndices I.c := huniv ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

lemma covered_guess_surj (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hGg : (gatesOf I.c .guess).card = 0) :
    ∀ j : Fin (digitWidth I.rs),
      ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .input (Fin.natAdd 64 j) :=
  covered_guess_surj_of_card I h (card_guessInIndices I.c I.outputs_injective hGg)

lemma covered_guess_highSeed (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hGg : (gatesOf I.c .guess).card = 0) (h5 : ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 5 ≤ k.val)
    {a : Fin 64} {r : Fin I.c.size} (ha : I.c.outputs a = .gate r) (j : Fin (digitWidth I.rs)) :
    ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, I.digit w j = w.getLsbD m.val := by
  obtain ⟨m, hmS, hmo⟩ := covered_guess_surj I h hGg j
  exact ⟨m, h5 m (notMem_outputsOf_of_mem hmS), (fun h' => by rw [h', ha] at hmo; cases hmo),
    I.digit_of_output hmo⟩

lemma notObs_high_of_obs5 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (h5 : (outputsOf I.c .obs).card = 5) :
    ∀ k : Fin 64, k ∉ outputsOf I.c .obs → 5 ≤ k.val := fun k hk => by
  have h5card := card_lowBits (n := 5) (by decide)
  have heq : outputsOf I.c .obs = lowBits 5 := Finset.eq_of_subset_of_card_le h.obs_sub (by omega)
  rw [heq, mem_lowBits] at hk
  omega

lemma notBothLow_of_obs4 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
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

lemma uniqLow_of_obs4 (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (h4 : 4 ≤ (outputsOf I.c .obs).card) :
    ∀ x y : Fin 64, x.val < 5 → y.val < 5 →
      x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → x = y := fun x y hx hy hxO hyO => by
  by_contra hxy
  rcases notBothLow_of_obs4 I h h4 x y hxy hxO hyO with h1 | h2 <;> omega

lemma guessWire_constFalse_is_gate (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {u : Wire (64 + digitWidth I.rs) I.c.size} (hu : wireClass I.c u = .guess)
    (h0 : ∀ w : u64, I.tr w u = false) : ∃ r_g, u = .gate r_g := by
  have hguessD := covered_card_guess I h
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

lemma guessWire_seed_of_no_guessGates (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    (hGg : (gatesOf I.c .guess).card = 0) {r₀ : Fin I.c.size} {a : Fin 64}
    (ha : I.c.outputs a = .gate r₀) {uGuess : Wire (64 + digitWidth I.rs) I.c.size}
    (huGuess : wireClass I.c uGuess = .guess) :
    ∃ m ∈ outputsOf I.c .guess, a ≠ m ∧ ∀ w : u64, I.tr w uGuess = w.getLsbD m.val := by
  obtain ⟨j, rfl⟩ := guessInput_of_no_guessGates hGg huGuess
  obtain ⟨m, hmS, hm⟩ := covered_guess_surj I h hGg j
  exact ⟨m, hmS, (fun h' => by rw [h', hm] at ha; cases ha),
    fun w => by rw [I.tr_guess, I.digit_of_output hm w]⟩

lemma covered_r0_out_obsInput_noGuess (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} {a i : Fin 64} (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess))
    (hGg : (gatesOf I.c .guess).card = 0) : False := by
  obtain ⟨m, _, ham, hmw⟩ := guessWire_seed_of_no_guessGates I h hGg ha huGuess
  cases isXor
  · exact highBit_ne_bit_and ham.symm (fun w => (I.obs w).getLsbD i.val) fun w => by
      simpa [boolBin_false, hmw w, Bool.and_comm] using hval w
  · exact obs_ne_xor_seedBits_even I.hobs i a m ham fun w => by
      rw [hval w, boolBin_true, hmw w, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma covered_r0_out_obsInput_guessClear_high (I : EvenParityInv)
    {a i : Fin 64} (ha5 : 5 ≤ a.val) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size}
    {S : Finset (Fin 64)} {b₀ : Fin 64} (hb₀S : b₀ ∈ S) (hb₀5 : b₀.val < 5)
    (hSsub : S ⊆ outputsOf I.c .guess) (hScard : S.card ≤ 4)
    (hZ : ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w uGuess = false)
    (huniqLow : ∀ x y : Fin 64, x.val < 5 → y.val < 5 →
      x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → x = y)
    (haNotS : a ∉ S)
    (hrestHigh : ∀ p ∈ insert a (S.erase b₀), 5 ≤ p.val)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess)) :
    False := by
  cases isXor
  · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
  · by_cases hi5 : i.val < 5
    · by_cases hib : i = b₀
      · subst hib
        have hai : a ≠ i := fun heq => by rw [heq] at ha5; omega
        exact xor_cleared_self_at_twoPow (obs_low_twoPow_ne I.hobs hi5 hai)
          (hZ _ (twoPow_bits_false_of_notMem haNotS)) fun w => by
            simpa [boolBin_true] using hval w
      · have hia : i ≠ a := fun heq => by rw [heq] at hi5; omega
        exact xor_lowObs_cleared_ne_seed I.hobs hi5 hia
          (hZ _ (twoPow_bits_false_of_notMem fun hiS => hib (huniqLow i b₀ hi5 hb₀5
            (notMem_outputsOf_of_mem (hSsub hiS)) (notMem_outputsOf_of_mem (hSsub hb₀S)))))
          fun w => by simpa [boolBin_true] using hval w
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
      rw [boolBin_true, hZ0, hiT, hwhi a (by simp)] at hw
      exact Bool.noConfusion hw

lemma covered_r0_out_obsInput_guessClear_low (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀) {a i : Fin 64}
    (ha : I.c.outputs a = .gate r₀) (ha5 : ¬ 5 ≤ a.val) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    {S : Finset (Fin 64)} (hSsub : S ⊆ outputsOf I.c .guess) (hScard : S.card ≤ 4)
    (hZ : ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w uGuess = false)
    (hGc : (gatesOf I.c .const).card = 0) (hGg1 : (gatesOf I.c .guess).card = 1)
    (hGm2 : (gatesOf I.c .mix).card = 2) (hSm2 : (outputsOf I.c .mix).card = 2)
    (hGo0 : (gatesOf I.c .obs).card = 0)
    (huniqLow : ∀ x y : Fin 64, x.val < 5 → y.val < 5 →
      x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs → x = y)
    (haO : a ∉ outputsOf I.c .obs) (haNotS : a ∉ S)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess)) :
    False := by
  have hinj := I.outputs_injective
  have haM : a ∈ outputsOf I.c .mix := mem_outputsOf_of_gate ha hmin.1
  have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk => by
    by_contra hlt
    exact haNotS (huniqLow a k (by omega) (by omega) haO
      (notMem_outputsOf_of_mem (hSsub hk)) ▸ hk)
  cases isXor
  · by_cases hia : i = a
    · subst hia
      exact and_lowObs_cleared_self_ne_seed I.hobs (Nat.lt_of_not_ge ha5)
        (hZ _ (twoPow_bits_false_of_notMem haNotS)) fun w => by
          simpa [boolBin_false] using hval w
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
      have hcov' := covered_guess_surj_of_card I h (card_guessInIndices_of_no_gate_out I.c hinj
        (fun q hq => Finset.card_le_one.mp hGg1.le q hq r_g hr_g_mem) hr_g_not_out)
      obtain ⟨b₁, hb₁S, hb₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < (outputsOf I.c .mix).card) a
      obtain ⟨r₁, hr₁M, hb₁⟩ := S_mix_output_is_gate I.c b₁ hb₁S
      have hb₁5 : 5 ≤ b₁.val := by
        by_contra hlt
        exact hb₁ne (huniqLow b₁ a (by omega) (by omega)
          (notMem_outputsOf_of_mem hb₁S) haO)
      obtain ⟨G₁⟩ := binGate_of_nonconst I.c r₁ (by simp [mem_gatesOf.mp hr₁M])
      have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
          (∀ k, u = .gate k → k < r₁) → EvenShape I.obs b₁ (fun w => I.tr w u) := by
        intro u hult
        rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
        · exact .obsBit p fun w => I.tr_obs w p
        · obtain ⟨m, hmS, hmo⟩ := hcov' j
          have hm5 : 5 ≤ m.val := by
            by_contra hlt
            have hma : m = a := huniqLow m a (by omega) (by omega)
              (notMem_outputsOf_of_mem hmS) haO
            rw [hma, ha] at hmo; cases hmo
          exact .seed hm5 (fun h' => by rw [h', hb₁] at hmo; cases hmo) fun w => by
            rw [I.tr_guess, I.digit_of_output hmo w]
        · cases hqc : wireClass I.c (.gate q) with
          | mk ho hg =>
            cases ho <;> cases hg
            · exact (gatesOf_card_zero_absurd hGc hqc).elim
            · have hqeq : q = r_g :=
                Finset.card_le_one.mp hGg1.le q (mem_gatesOf.mpr hqc) r_g hr_g_mem
              exact .const false fun w => by rw [hqeq, ← hr_g, huG0 w]
            · exact (gatesOf_card_zero_absurd hGo0 hqc).elim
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
      exact evenShape_bin_ne_highBit I.hobs hb₁5 G₁.isXor (hLin G₁.lhs G₁.lhs_lt)
        (hLin G₁.rhs G₁.rhs_lt) fun w =>
          (I.tr_gate_of_output hb₁ w).symm.trans (G₁.trace_eq (I.env w))
    · by_cases hi5 : i.val < 5
      · exact xor_lowObs_cleared_ne_seed I.hobs hi5 hia
          (hZ _ (twoPow_bits_false_of_notMem fun hiS => by have := hShigh i hiS; omega))
          fun w => by simpa [boolBin_true] using hval w
      · obtain ⟨w, hwa, hwhi, hiT⟩ := I.hobs.lowBit_zero_highBits_zero_obs_true a i S
          (by omega) (by omega) hScard hShigh
        have hw := hval w
        rw [boolBin_true, hZ w hwhi, hwa, hiT, Bool.xor_false] at hw
        exact Bool.noConfusion hw

lemma covered_r0_out_obsInput_guessClear (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀) {a i : Fin 64}
    (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess))
    (hGg : (gatesOf I.c .guess).card ≠ 0) (hGc : (gatesOf I.c .const).card = 0) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 := covered_card_obs_le5 I h
  have haM : a ∈ outputsOf I.c .mix := mem_outputsOf_of_gate ha hmin.1
  have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem haM
  obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
    h.prod_eq (Finset.card_eq_zero.mp hGc) 2 (by omega) (by omega) uGuess huGuess
  by_cases hAllHigh : 5 ≤ a.val ∧ ∀ k ∈ S, 5 ≤ k.val
  · exact I.hobs.obs_bin_zeroOnLow_ne_highBit hAllHigh.1 isXor (fun w => I.tr w uGuess)
      S hScard hAllHigh.2 hZ hval
  have hobs_lt5 : (outputsOf I.c .obs).card < 5 := by
    by_contra hge5
    have h5 := notObs_high_of_obs5 I h (by omega)
    exact hAllHigh ⟨h5 a haO, fun k hk => h5 k (notMem_outputsOf_of_mem (hSsub hk))⟩
  have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
  have hGm2 : (gatesOf I.c .mix).card = 2 := by omega
  have hSm2 : (outputsOf I.c .mix).card = 2 := by omega
  have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
  have huniqLow := uniqLow_of_obs4 I h (by omega)
  have haNotS : a ∉ S := fun haS => (notMem_outputsOf_of_mem haM : a ∉ outputsOf I.c .guess) (hSsub haS)
  by_cases ha5 : 5 ≤ a.val
  · obtain ⟨b₀, hb₀S, hb₀5⟩ : ∃ b₀ ∈ S, b₀.val < 5 := by
      by_contra hno; push Not at hno; exact hAllHigh ⟨ha5, hno⟩
    have hrestHigh : ∀ p ∈ insert a (S.erase b₀), 5 ≤ p.val := fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ha5
      · obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
        by_contra hlt
        exact hpne (huniqLow p b₀ (by omega) hb₀5
          (notMem_outputsOf_of_mem (hSsub hpS))
          (notMem_outputsOf_of_mem (hSsub hb₀S)))
    exact covered_r0_out_obsInput_guessClear_high I ha5 isXor hb₀S hb₀5 hSsub hScard hZ
      huniqLow haNotS hrestHigh hval
  · exact covered_r0_out_obsInput_guessClear_low I h hmin ha ha5 isXor huGuess hSsub hScard hZ
      hGc hGg1 hGm2 hSm2 hGo0 huniqLow haO haNotS hval

lemma covered_r0_out_obsInput_constGuess (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {a i : Fin 64} (haM : a ∈ outputsOf I.c .mix) (haO : a ∉ outputsOf I.c .obs) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess))
    (hGg : (gatesOf I.c .guess).card ≠ 0) (hGc : (gatesOf I.c .const).card ≠ 0) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 := covered_card_obs_le5 I h
  have hguessD := covered_card_guess I h
  have hGc1 : (gatesOf I.c .const).card = 1 := by omega
  have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
  have hSo5 : (outputsOf I.c .obs).card = 5 := by omega
  have h5 := notObs_high_of_obs5 I h hSo5
  have ha5 : 5 ≤ a.val := h5 a haO
  have hGuessHigh : ∀ m ∈ outputsOf I.c .guess, 5 ≤ m.val := fun m hm =>
    h5 m (notMem_outputsOf_of_mem hm)
  obtain ⟨r_c, hr_c⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .const).card)
  obtain ⟨r_g, hr_g⟩ := Finset.card_pos.mp (by omega : 0 < (gatesOf I.c .guess).card)
  have hrc_val : ∀ w : u64, I.tr w (.gate r_c) = I.tr 0#64 (.gate r_c) := fun w =>
    trace_const_of_empty_support I.c _ (mem_gatesOf.mp hr_c) (I.env w) (I.env 0#64)
  cases isXor
  · exact I.hobs.obs_and_ne_highBit i a ha5 (fun w => I.tr w uGuess) fun w => (hval w).symm
  by_cases hrg_out : ∃ m ∈ outputsOf I.c .guess, I.c.outputs m = .gate r_g
  · obtain ⟨m, hmS, hmg⟩ := hrg_out
    have hm5 : 5 ≤ m.val := hGuessHigh m hmS
    have ham : a ≠ m := fun h' =>
      (notMem_outputsOf_of_mem haM : a ∉ outputsOf I.c .guess) (h' ▸ hmS)
    rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
    · by_cases hjJ : j ∈ guessInIndices I.c
      · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hjJ).2
        exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m' hm'S) true fun w => by
          rw [hval w, I.tr_guess, I.digit_of_output hm' w]
      · obtain ⟨Gg⟩ := binGate_of_nonconst I.c r_g (by simp [mem_gatesOf.mp hr_g])
        have hJcard : (guessInIndices I.c).card = digitWidth I.rs - 1 := by
          rw [card_guessInIndices_erase_gate I.c hinj
            (fun q hq => Finset.card_le_one.mp hGg1.le q hq r_g hr_g) hmS hmg, hguessD]
        have hJ_compl : ∀ j' : Fin (digitWidth I.rs), j' ∉ guessInIndices I.c → j' = j :=
          fun j' hj' => eq_of_notMem_of_card_le (by omega) hj' hjJ
        have ⟨hlO, hrO⟩ := Bool.or_eq_false_iff.mp
          ((congrArg WireClass.hasObs Gg.wireClass_eq.symm).trans (by rw [mem_gatesOf.mp hr_g]))
        have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
            (∀ q, u = .gate q → q < r_g) → (wireClass I.c u).hasObs = false →
            EvenShape I.obs m (fun w => I.tr w u) := fun u hult huO => by
          rcases wire_cases u with ⟨p, rfl⟩ | ⟨j', rfl⟩ | ⟨q, rfl⟩
          · rw [wireClass_castAdd] at huO; cases huO
          · by_cases hj'J : j' ∈ guessInIndices I.c
            · obtain ⟨m', hm'S, hm'⟩ := (Finset.mem_filter.mp hj'J).2
              exact .seed (hGuessHigh m' hm'S) (fun h' => by rw [h', hmg] at hm'; cases hm')
                fun w => by rw [I.tr_guess, I.digit_of_output hm' w]
            · exact .seedXorObs a i ha5 ham fun w => by
                have hw := hval w
                rw [boolBin_true] at hw
                rw [hJ_compl j' hj'J, hw]
                exact (by decide : ∀ x y : Bool, y = ((x ^^ y) ^^ x)) _ _
          · cases hqg : (wireClass I.c (.gate q)).hasGuess
            · have hqeq : q = r_c :=
                Finset.card_le_one.mp hGc1.le q (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_c hr_c
              exact .const (I.tr 0#64 (.gate r_c)) fun w => by rw [hqeq, hrc_val w]
            · have hqeq : q = r_g :=
                Finset.card_le_one.mp hGg1.le q (mem_gatesOf.mpr (WireClass.ext huO hqg)) r_g hr_g
              exact absurd (hqeq ▸ hult q rfl) (lt_irrefl _)
        exact evenShape_bin_ne_highBit I.hobs hm5 Gg.isXor (hLin Gg.lhs Gg.lhs_lt hlO)
          (hLin Gg.rhs Gg.rhs_lt hrO) fun w =>
            (I.tr_gate_of_output hmg w).symm.trans (Gg.trace_eq (I.env w))
    · have hqeq : q = r_g := Finset.card_le_one.mp hGg1.le q (mem_gatesOf.mpr huGuess) r_g hr_g
      exact I.hobs.obs_bin_seedBit_impossible ha5 hm5 true fun w => by
        rw [hval w, hqeq, I.tr_gate_of_output hmg w]
  · push Not at hrg_out
    have hcov' := covered_guess_surj_of_card I h (card_guessInIndices_of_no_gate_out I.c hinj
      (fun q hq => Finset.card_le_one.mp hGg1.le q hq r_g hr_g) hrg_out)
    rcases wire_cases uGuess with ⟨p, hp⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · rw [hp, wireClass_castAdd] at huGuess; simp at huGuess
    · obtain ⟨m, hmS, hmo⟩ := hcov' j
      exact I.hobs.obs_bin_seedBit_impossible ha5 (hGuessHigh m hmS) true fun w => by
        rw [hval w, I.tr_guess, I.digit_of_output hmo w]
    · have hqeq : q = r_g := Finset.card_le_one.mp hGg1.le q (mem_gatesOf.mpr huGuess) r_g hr_g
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
              Finset.card_le_one.mp hGc1.le k (mem_gatesOf.mpr (WireClass.ext huO hkg)) r_c hr_c
            exact ⟨∅, I.tr 0#64 (.gate r_c), by simp, by simp, fun w _ => by rw [hkeq, hrc_val w]⟩
          · have hkeq : k = q :=
              Finset.card_le_one.mp hGg1.le k (mem_gatesOf.mpr (WireClass.ext huO hkg)) q hr_g
            exact absurd (hkeq ▸ hult k rfl) (lt_irrefl _)
      obtain ⟨S₁, b₁, hS₁c, hS₁h, hS₁⟩ := hchild_g Gg.lhs Gg.lhs_lt hlO
      obtain ⟨S₂, b₂, hS₂c, hS₂h, hS₂⟩ := hchild_g Gg.rhs Gg.rhs_lt hrO
      have hSc : (insert a (S₁ ∪ S₂)).card ≤ 3 := by
        have h1 := Finset.card_insert_le a (S₁ ∪ S₂)
        have h2 := Finset.card_union_le S₁ S₂
        omega
      have hSh : ∀ p ∈ insert a (S₁ ∪ S₂), 5 ≤ p.val := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ha5
        rcases Finset.mem_union.mp hp with hp | hp
        exacts [hS₁h p hp, hS₂h p hp]
      have hobs_eq : ∀ w : u64, (∀ p ∈ insert a (S₁ ∪ S₂), w.getLsbD p.val = false) →
          (I.obs w).getLsbD i.val = boolBin Gg.isXor b₁ b₂ := fun w hlow => by
        have hw := hval w
        rw [boolBin_true, hlow a (Finset.mem_insert_self a _),
          InvCircuit.tr, Gg.trace_eq, ← InvCircuit.tr, ← InvCircuit.tr,
          hS₁ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))),
          hS₂ w (fun p hp => hlow p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)))] at hw
        exact (by decide : ∀ x y : Bool, false = (x ^^ y) → x = y) _ _ hw
      cases hb : boolBin Gg.isXor b₁ b₂
      · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_true _ i (by omega) hSh
        exact Bool.noConfusion (hi.symm.trans ((hobs_eq w hlow).trans hb))
      · obtain ⟨w, hlow, hi⟩ := I.hobs.highBits_zero_obs_false _ i hSc hSh
        exact Bool.noConfusion (hi.symm.trans ((hobs_eq w hlow).trans hb))

lemma covered_even_r0_out_obsInput (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀) {a i : Fin 64}
    (ha : I.c.outputs a = .gate r₀) (isXor : Bool)
    {uGuess : Wire (64 + digitWidth I.rs) I.c.size} (huGuess : wireClass I.c uGuess = .guess)
    (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor ((I.obs w).getLsbD i.val) (I.tr w uGuess)) :
    False := by
  have haM : a ∈ outputsOf I.c .mix := mem_outputsOf_of_gate ha hmin.1
  have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem haM
  by_cases hGg : (gatesOf I.c .guess).card = 0
  · exact covered_r0_out_obsInput_noGuess I h ha isXor huGuess hval hGg
  by_cases hGc : (gatesOf I.c .const).card = 0
  · exact covered_r0_out_obsInput_guessClear I h hmin ha isXor huGuess hval hGg hGc
  · exact covered_r0_out_obsInput_constGuess I h haM haO isXor huGuess hval hGg hGc

lemma covered_even_r0_out_obsGate (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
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
  have hobsLe5 := covered_card_obs_le5 I h
  have hGo_pos : 1 ≤ (gatesOf I.c .obs).card := Finset.card_pos.mpr ⟨r', hr'O⟩
  have hSmall : (gatesOf I.c .const).card + (gatesOf I.c .obs).card ≤ 2 := by omega
  have haM : a ∈ outputsOf I.c .mix := mem_outputsOf_of_gate ha hmin.1
  have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem haM
  have hobs1_of_unique : (gatesOf I.c .obs).card = 1 → (gatesOf I.c .const).card = 0 →
      Obs1 I.obs (fun w => I.tr w (.gate r')) := fun hGo1 hGc0 =>
    obs1_of_guessFree_prev_le1 I (by rw [mem_gatesOf.mp hr'O]) fun s hs => by
      obtain rfl := Wire.gate.inj hs
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk hlt
      rcases Finset.mem_union.mp hk with hkC | hkO
      · exact (gatesOf_card_zero_absurd hGc0 (mem_gatesOf.mp hkC)).elim
      · exact lt_irrefl _ ((Finset.card_le_one.mp hGo1.le k hkO r' hr'O) ▸ hlt)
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
      exact hboth5 ⟨h5 a haO, h5 m (notMem_outputsOf_of_mem hmS)⟩
    have hr'1 := hobs1_of_unique (by omega) (by omega)
    have hmO : m ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hmS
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
    have haNotS : a ∉ S := fun haS => (notMem_outputsOf_of_mem haM : a ∉ outputsOf I.c .guess) (hSsub haS)
    have hShigh : ∀ k ∈ S, 5 ≤ k.val := fun k hk =>
      h5 k (notMem_outputsOf_of_mem (hSsub hk))
    exact evenShape_bin_ne_highBit I.hobs ha5 isXor (.obs1 (hobs1_of_unique hGo1 hGc0))
      (.zeroOnFalse S hScard haNotS hShigh hZ) hval

lemma covered_3mix_r1_and_gateObs (I : EvenParityInv)
    {r₀ : Fin I.c.size} {a i i₀ m₀ : Fin 64} {isXor₀ : Bool}
    {j₀ : Fin (digitWidth I.rs)}
    (hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀))
    (hval : ∀ w : u64, w.getLsbD a.val =
      boolBin false (I.tr w (.gate r₀)) (I.tr w (.input (Fin.castAdd (digitWidth I.rs) i))))
    (hm₀a : m₀ ≠ a) (hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val)
    (hnotBothLow : ∀ x y : Fin 64, x ≠ y → x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs →
      5 ≤ x.val ∨ 5 ≤ y.val)
    (haO : a ∉ outputsOf I.c .obs) (hm₀O : m₀ ∉ outputsOf I.c .obs) : False := by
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

lemma covered_3mix_r1_xor_gateObs (I : EvenParityInv)
    {r₀ : Fin I.c.size} {a i i₀ m₀ : Fin 64} {isXor₀ : Bool}
    {j₀ : Fin (digitWidth I.rs)}
    (hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀))
    (hval : ∀ w : u64, w.getLsbD a.val =
      boolBin true (I.tr w (.gate r₀)) (I.tr w (.input (Fin.castAdd (digitWidth I.rs) i))))
    (hm₀a : m₀ ≠ a) (hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val)
    (hnotBothLow : ∀ x y : Fin 64, x ≠ y → x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs →
      5 ≤ x.val ∨ 5 ≤ y.val)
    (haO : a ∉ outputsOf I.c .obs) (hm₀O : m₀ ∉ outputsOf I.c .obs) : False := by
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

lemma covered_3mix_r1_xor_gateGuess (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ r₁ : Fin I.c.size} (hsize3 : I.c.size = 3) (hr₀0 : r₀.val = 0) (hr₁1 : r₁.val = 1)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀)
    {a i₀ m₀ : Fin 64} {isXor₀ : Bool} {j₀ j : Fin (digitWidth I.rs)}
    (hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀))
    (hval : ∀ w : u64, w.getLsbD a.val =
      boolBin true (I.tr w (.gate r₀)) (I.tr w (.input (Fin.natAdd 64 j))))
    (ha : I.c.outputs a = .gate r₁)
    (hcov : ∀ j : Fin (digitWidth I.rs), ∃ m ∈ outputsOf I.c .guess,
      I.c.outputs m = .input (Fin.natAdd 64 j))
    (hm₀o : I.c.outputs m₀ = .input (Fin.natAdd 64 j₀))
    (hm₀a : m₀ ≠ a) (hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val)
    (hnotBothLow : ∀ x y : Fin 64, x ≠ y → x ∉ outputsOf I.c .obs → y ∉ outputsOf I.c .obs →
      5 ≤ x.val ∨ 5 ≤ y.val)
    (haO : a ∉ outputsOf I.c .obs) (hm₀O : m₀ ∉ outputsOf I.c .obs)
    (hinj : Function.Injective I.c.outputs) (hmixLe2 : (outputsOf I.c .mix).card ≤ 2) :
    False := by
    have hcount := h.obs_add_mix
    have hobsLe5 := covered_card_obs_le5 I h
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
            have hb₁O : b₁ ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hb₁S
            have hb₁5 : 5 ≤ b₁.val := (hnotBothLow a b₁ hb₁a.symm haO hb₁O).resolve_left ha5
            have hm₀5 : 5 ≤ m₀.val := (hnotBothLow a m₀ hm₀a.symm haO hm₀O).resolve_left ha5
            have hm₀b₁ : m₀ ≠ b₁ := fun h' => by rw [h', hb₁] at hm₀o; cases hm₀o
            obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp hr₂M])
            have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
                (∀ k, u = .gate k → k < r₂) → EvenShape I.obs b₁ (fun w => I.tr w u) := by
              intro u hult
              rcases wire_cases u with ⟨p, rfl⟩ | ⟨j₂, rfl⟩ | ⟨q, rfl⟩
              · exact .obsBit p fun w => I.tr_obs w p
              · obtain ⟨m, hmS, hmo⟩ := hcov j₂
                have hmO : m ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hmS
                have hm5 : 5 ≤ m.val :=
                  (hnotBothLow a m (fun h' => by rw [h'.symm, ha] at hmo; cases hmo) haO hmO).resolve_left ha5
                exact .seed hm5 (fun h' => by rw [h', hb₁] at hmo; cases hmo) fun w => by
                  rw [I.tr_guess, I.digit_of_output hmo w]
              · have hr₂2 : r₂.val = 2 := by
                  have hne0 : r₂ ≠ r₀ := fun h' => hr₀_notOut b₁ (h' ▸ hb₁)
                  have hne1 : r₂ ≠ r₁ := fun h' => hb₁a (hinj (hb₁.trans (h' ▸ ha.symm)))
                  have : r₂.val < 3 := by omega
                  omega
                have hqlt : q.val < r₂.val := hult q rfl
                rcases (show q.val = 0 ∨ q.val = 1 by omega) with h0 | h1'
                · have hq0 : q = r₀ := Fin.ext (by omega)
                  exact .seedXorObs m₀ a hm₀5 hm₀b₁ fun w => by
                    rw [hq0, hg0, boolBin_true, hm₀, Bool.xor_comm]
                · have hq1 : q = r₁ := Fin.ext (by omega)
                  exact .obsBit a fun w => by rw [hq1, I.tr_gate_of_output ha w, hwa_obs w]
            exact evenShape_bin_ne_highBit I.hobs hb₁5 G₂.isXor (hLin G₂.lhs G₂.lhs_lt)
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
      · have hm'O : m' ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hm'S
        have hrew : ∀ w, (I.obs w).getLsbD i₀.val =
            (w.getLsbD a.val ^^ w.getLsbD m₀.val ^^ w.getLsbD m'.val) := fun w => by
          have hw := hval w; simp only [hg0, I.tr_guess, boolBin_true, hm₀, hm'] at hw
          rw [hw]; exact (by decide : ∀ x y z : Bool, x = ((x ^^ y ^^ z) ^^ y ^^ z)) _ _ _
        by_cases h3high : 5 ≤ a.val ∧ 5 ≤ m₀.val ∧ 5 ≤ m'.val
        · exact zeroPinned_obsBit_ne_highBit I.hobs h3high.1 (Finset.card_le_two.trans (by decide))
            (highPair_ge h3high.2.1 h3high.2.2) i₀ fun w hw => by
              rw [hrew w, hw m₀ (by simp), hw m' (by simp),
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

lemma covered_even_3mix_r1_out (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ r₁ : Fin I.c.size} (hsize3 : I.c.size = 3) (hr₀0 : r₀.val = 0) (hr₁1 : r₁.val = 1)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀)
    (hGm3 : (gatesOf I.c .mix).card = 3) (hr₁mix : r₁ ∈ gatesOf I.c .mix)
    (hGguess : (gatesOf I.c .guess).card = 0)
    (h1 : (outputsOf I.c .mix).card + 1 ≤ (gatesOf I.c .mix).card)
    {isXor₀ : Bool} {i₀ : Fin 64} {j₀ : Fin (digitWidth I.rs)}
    (htr₀ : ∀ x : Fin (64 + digitWidth I.rs) → Bool,
      I.c.program.trace gf2Interp x (.gate r₀) =
        boolBin isXor₀ (x (Fin.castAdd _ i₀)) (x (Fin.natAdd 64 j₀)))
    (G₁ : BinGate I.c.program r₁) (hshape₁ : Gate1MixedShape r₀ G₁.lhs G₁.rhs)
    {a : Fin 64} (ha : I.c.outputs a = .gate r₁) : False := by
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hobsLe5 := covered_card_obs_le5 I h
  have hcov := covered_guess_surj I h hGguess
  obtain ⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩ := G₁
  have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.digit w j₀) := fun w => by
    rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
  have hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) := fun w =>
    (I.tr_gate_of_output ha w).symm.trans (htr₁ (I.env w))
  obtain ⟨m₀, hm₀S, hm₀o⟩ := hcov j₀
  have hm₀a : m₀ ≠ a := fun h' => by rw [h', ha] at hm₀o; cases hm₀o
  have hm₀ : ∀ w : u64, I.digit w j₀ = w.getLsbD m₀.val := I.digit_of_output hm₀o
  have hnotBothLow := notBothLow_of_obs4 I h (by omega)
  have haO : a ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem (mem_outputsOf_of_gate ha hr₁mix)
  have hm₀O : m₀ ∉ outputsOf I.c .obs := notMem_outputsOf_of_mem hm₀S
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
      exact covered_3mix_r1_and_gateObs I hg0 hval hm₀a hm₀ hnotBothLow haO hm₀O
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
      exact covered_3mix_r1_xor_gateObs I hg0 hval hm₀a hm₀ hnotBothLow haO hm₀O
    | gateGuess j =>
      exact covered_3mix_r1_xor_gateGuess I h hsize3 hr₀0 hr₁1 hr₀_notOut hg0 hval ha hcov
        hm₀o hm₀a hm₀ hnotBothLow haO hm₀O hinj (by omega)
    | obsGuess i j =>
      obtain ⟨m', _, hm'o⟩ := hcov j
      have hm'a : m' ≠ a := fun h' => by rw [h', ha] at hm'o; cases hm'o
      exact obs_ne_xor_seedBits_even I.hobs i a m' hm'a.symm fun w => by
        have hw := hval w
        rw [boolBin_true, I.tr_obs, I.tr_guess, I.digit_of_output hm'o] at hw
        rw [hw, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma highBit_not_zeroPinned (a : Fin 64) (S : Finset (Fin 64)) (haS : a ∉ S)
    (hZ : ∀ w : u64, (∀ x ∈ S, w.getLsbD x.val = false) → w.getLsbD a.val = false) : False := by
  have h1 := hZ (BitVec.twoPow 64 a.val) (twoPow_bits_false_of_notMem haS)
  rw [twoPow_getLsbD, decide_eq_true rfl] at h1
  exact Bool.noConfusion h1

inductive R1ZeroForm (obs : u64 → u64) (a m₀ : Fin 64) (isXor₀ : Bool) (i₀ : Fin 64)
    (g0 f : u64 → Bool) : Prop
  | zero (S₁ : Finset (Fin 64)) : S₁.card ≤ 2 → (insert m₀ S₁).card ≤ 2 → a ∉ S₁ →
      (∀ x ∈ S₁, 5 ≤ x.val) → (∀ w : u64, (∀ x ∈ S₁, w.getLsbD x.val = false) → f w = false) →
      R1ZeroForm obs a m₀ isXor₀ i₀ g0 f
  | obsBit (S₁ : Finset (Fin 64)) (k : Fin 64) : S₁.card ≤ 2 → (insert m₀ S₁).card ≤ 2 →
      a ∉ S₁ → (∀ x ∈ S₁, 5 ≤ x.val) →
      (∀ w : u64, (∀ x ∈ S₁, w.getLsbD x.val = false) → f w = (obs w).getLsbD k.val) →
      R1ZeroForm obs a m₀ isXor₀ i₀ g0 f
  | andObs (i : Fin 64) : isXor₀ = true → (∀ w : u64, w.getLsbD m₀.val = false →
      f w = ((obs w).getLsbD i₀.val && (obs w).getLsbD i.val)) →
      R1ZeroForm obs a m₀ isXor₀ i₀ g0 f
  | xorObs (i : Fin 64) : isXor₀ = true → (∀ w : u64, f w = (g0 w ^^ (obs w).getLsbD i.val)) →
      R1ZeroForm obs a m₀ isXor₀ i₀ g0 f

inductive R1Partner (obs : u64 → u64) (a : Fin 64) (g0 u : u64 → Bool) : Prop
  | obsBit (p : Fin 64) : (∀ w, u w = (obs w).getLsbD p.val) → R1Partner obs a g0 u
  | seed (m : Fin 64) : 5 ≤ m.val → m ≠ a → (∀ w : u64, u w = w.getLsbD m.val) →
      R1Partner obs a g0 u
  | gate0 : (∀ w, u w = g0 w) → R1Partner obs a g0 u

lemma R1ZeroForm.kill {obs : u64 → u64} (hobs : EvenParityObsProps obs) {a m₀ i₀ : Fin 64}
    {isXor₀ : Bool} {g0 f u : u64 → Bool} (ha5 : 5 ≤ a.val) (hm₀5 : 5 ≤ m₀.val) (hm₀a : m₀ ≠ a)
    (hg0 : ∀ w, g0 w = boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD m₀.val))
    (hf : R1ZeroForm obs a m₀ isXor₀ i₀ g0 f) (hu : R1Partner obs a g0 u) (isX : Bool)
    (heq : ∀ w, w.getLsbD a.val = boolBin isX (u w) (f w)) : False := by
  have hzero_r0 : ∀ w : u64, w.getLsbD m₀.val = false →
      g0 w = if isXor₀ then (obs w).getLsbD i₀.val else false := fun w hm0 => by
    rw [hg0, hm0]; cases isXor₀ <;> simp [boolBin]
  have haS₀ : a ∉ ({m₀} : Finset (Fin 64)) := by simpa using hm₀a.symm
  cases isX
  · rcases hu with ⟨p, hu⟩ | ⟨m, -, hma, hu⟩ | hu
    · exact hobs.obs_and_ne_highBit p a ha5 f fun w => by
        simpa [boolBin_false, hu w] using (heq w).symm
    · exact highBit_ne_bit_and hma f fun w => by simpa [boolBin_false, hu w] using heq w
    · cases isXor₀
      · exact highBit_ne_bit_and hm₀a (fun w => (obs w).getLsbD i₀.val && f w) fun w => by
          have hw := heq w; rw [boolBin_false, hu w, hg0, boolBin_false] at hw
          rw [hw]; exact (by decide : ∀ x y z : Bool, ((x && y) && z) = (y && (x && z))) _ _ _
      · obtain ⟨w, hhigh, hi₀1⟩ := hobs.highBits_one_obs_true {a, m₀} i₀
          (Finset.card_le_two.trans (by norm_num)) (highPair_ge ha5 hm₀5)
        have hw := heq w
        rw [boolBin_false, hu w, hg0, boolBin_true, hi₀1, hhigh a (by simp),
          hhigh m₀ (by simp), Bool.xor_self, Bool.false_and] at hw
        exact Bool.noConfusion hw
  have heq' : ∀ w, w.getLsbD a.val = (f w ^^ u w) := fun w => by
    simpa [boolBin_true, Bool.xor_comm] using heq w
  cases hu <;> cases hf
  case obsBit.zero p hu S₁ hSc _ _ hSh hr1Z =>
    exact zeroPinned_obsBit_ne_highBit hobs ha5 (hSc.trans (by decide)) hSh p fun w hw => by
      rw [heq' w, hr1Z w hw, hu w, Bool.false_xor]
  case obsBit.obsBit p hu S₁ k hSc _ haS₁ hSh hr1B =>
    exact (Obs1.xor2 k p fun _ => rfl).zeroPinned_ne_highBit hobs ha5 hSc haS₁ hSh
      fun w hw => by rw [heq' w, hr1B w hw, hu w]
  case obsBit.andObs p hu i hX hr1A =>
    subst hX
    by_cases hpi₀ : p = i₀
    · subst hpi₀
      by_cases hpi : p = i
      · subst hpi
        exact highBit_not_zeroPinned a {m₀} haS₀ fun w hw => by
          rw [heq' w, hr1A w (hw m₀ (Finset.mem_singleton_self m₀)), hu w,
            Bool.and_self, Bool.xor_self]
      · obtain ⟨w, hlow, hp1, hi0⟩ := hobs.highBits_zero_obs_true_false {a, m₀} p i
          Finset.card_le_two (highPair_ge ha5 hm₀5) hpi
        have hw := heq' w
        rw [hr1A w (hlow m₀ (by simp)), hlow a (by simp), hu w, hp1, hi0] at hw
        exact Bool.noConfusion hw
    · obtain ⟨w, hlow, hp1, hi₀0⟩ := hobs.highBits_zero_obs_true_false {a, m₀} p i₀
        Finset.card_le_two (highPair_ge ha5 hm₀5) hpi₀
      have hw := heq' w
      rw [hr1A w (hlow m₀ (by simp)), hlow a (by simp), hu w, hp1, hi₀0] at hw
      exact Bool.noConfusion hw
  case obsBit.xorObs p hu i hX hr1X =>
    subst hX
    exact (Obs1.xor2 i p fun _ => rfl).xor_bit_ne_xor_highSeedBits hobs ha5 hm₀5
      hm₀a.symm i₀ fun w => by
        have hw := heq' w; rw [hr1X w, hg0 w, boolBin_true, hu w] at hw
        rw [hw]
        exact (by decide : ∀ x y z t : Bool, (x ^^ (z ^^ t)) = ((((x ^^ y) ^^ z) ^^ t) ^^ y))
          _ _ _ _
  case seed.zero m _ hma hm S₁ _ _ haS₁ _ hr1Z =>
    exact highBit_not_zeroPinned a (insert m S₁) (by simp [hma.symm, haS₁]) fun w hw => by
      rw [heq' w, hr1Z w fun x hx => hw x (by simp [hx]), hm w, hw m (by simp), Bool.xor_false]
  case seed.obsBit m hm5 _ hm S₁ k hSc _ _ hSh hr1B =>
    exact zeroPinned_obsBit_ne_highBit hobs ha5
      ((Finset.card_insert_le m S₁).trans (by omega))
      ((Finset.forall_mem_insert _ _ _).mpr ⟨hm5, hSh⟩) k fun w hw => by
        rw [heq' w, hr1B w fun x hx => hw x (by simp [hx]), hm w, hw m (by simp),
          Bool.xor_false]
  case seed.andObs m hm5 hma hm i _ hr1A =>
    exact (Obs1.and2 i₀ i fun _ => rfl).zeroPinned_ne_highBit hobs ha5
      Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
        rw [heq' w, hr1A w (hw m₀ (by simp)), hm w, hw m (by simp), Bool.xor_false]
  case seed.xorObs m hm5 hma hm i hX hr1X =>
    subst hX
    exact (Obs1.xor2 i₀ i fun _ => rfl).zeroPinned_ne_highBit hobs ha5
      Finset.card_le_two (highPair_notMem hm₀a hma) (highPair_ge hm₀5 hm5) fun w hw => by
        rw [heq' w, hr1X w, hzero_r0 w (hw m₀ (by simp)), hm w, hw m (by simp)]
        simp only [↓reduceIte, Bool.xor_false]
  case gate0.zero hu S₁ _ hS0c haS₁ hSh hr1Z =>
    cases isXor₀
    · exact highBit_not_zeroPinned a (insert m₀ S₁) (by simp [hm₀a.symm, haS₁]) fun w hw => by
        rw [heq' w, hr1Z w fun x hx => hw x (by simp [hx]), hu w, hzero_r0 w (hw m₀ (by simp))]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    · exact zeroPinned_obsBit_ne_highBit hobs ha5 (hS0c.trans (by decide))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hm₀5, hSh⟩) i₀ fun w hw => by
          rw [heq' w, hr1Z w fun x hx => hw x (by simp [hx]), hu w,
            hzero_r0 w (hw m₀ (by simp))]
          simp only [↓reduceIte, Bool.false_xor]
  case gate0.obsBit hu S₁ k _ hS0c haS₁ hSh hr1B =>
    cases isXor₀
    · exact zeroPinned_obsBit_ne_highBit hobs ha5 (hS0c.trans (by decide))
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hm₀5, hSh⟩) k fun w hw => by
          rw [heq' w, hr1B w fun x hx => hw x (by simp [hx]), hu w,
            hzero_r0 w (hw m₀ (by simp))]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    · exact (Obs1.xor2 k i₀ fun _ => rfl).zeroPinned_ne_highBit hobs ha5 hS0c
        (by simp [hm₀a.symm, haS₁])
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hm₀5, hSh⟩) fun w hw => by
          rw [heq' w, hr1B w fun x hx => hw x (by simp [hx]), hu w,
            hzero_r0 w (hw m₀ (by simp))]
          simp only [↓reduceIte]
  case gate0.andObs hu i hX hr1A =>
    subst hX
    by_cases hi : i₀ = i
    · subst hi
      exact highBit_not_zeroPinned a {m₀} haS₀ fun w hw => by
        rw [heq' w, hr1A w (hw m₀ (Finset.mem_singleton_self m₀)), hu w,
          hzero_r0 w (hw m₀ (Finset.mem_singleton_self m₀))]
        simp only [↓reduceIte, Bool.and_self, Bool.xor_self]
    · obtain ⟨w, hlow, hi₀1, hi0⟩ := hobs.highBits_zero_obs_true_false {a, m₀} i₀ i
        Finset.card_le_two (highPair_ge ha5 hm₀5) hi
      have hw := heq' w
      rw [hr1A w (hlow m₀ (by simp)), hu w, hzero_r0 w (hlow m₀ (by simp)),
        hlow a (by simp)] at hw
      simp only [↓reduceIte] at hw
      rw [hi₀1, hi0] at hw
      exact Bool.noConfusion hw
  case gate0.xorObs hu i _ hr1X =>
    exact affine1_ne_highBit hobs i a false ha5 fun w => by
      rw [heq' w, hr1X w, hu w, Bool.xor_false]
      exact (by decide : ∀ x y : Bool, ((x ^^ y) ^^ x) = y) _ _

lemma covered_even_3mix_r1_internal (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ r₁ : Fin I.c.size} (hsize3 : I.c.size = 3) (hr₀0 : r₀.val = 0) (hr₁1 : r₁.val = 1)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀) (hr₁_notOut : ∀ k, I.c.outputs k ≠ .gate r₁)
    (huniv : gatesOf I.c .mix = Finset.univ) (hGm3 : (gatesOf I.c .mix).card = 3)
    (hGguess : (gatesOf I.c .guess).card = 0)
    {isXor₀ : Bool} {i₀ : Fin 64} {j₀ : Fin (digitWidth I.rs)}
    (htr₀ : ∀ x : Fin (64 + digitWidth I.rs) → Bool,
      I.c.program.trace gf2Interp x (.gate r₀) =
        boolBin isXor₀ (x (Fin.castAdd _ i₀)) (x (Fin.natAdd 64 j₀)))
    (G₁ : BinGate I.c.program r₁) (hshape₁ : Gate1MixedShape r₀ G₁.lhs G₁.rhs) : False := by
  have hcount := h.obs_add_mix
  have hobsLe5 := covered_card_obs_le5 I h
  have hne01 : r₀ ≠ r₁ := fun h' => by have := congrArg Fin.val h'; omega
  have h2 := S_mix_card_add_unused_le I.c I.outputs_injective {r₀, r₁}
    (by rw [huniv]; exact Finset.subset_univ _)
    (fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hr₀_notOut
      · rw [Finset.mem_singleton.mp hr]; exact hr₁_notOut)
  rw [Finset.card_pair hne01] at h2
  have h5 := notObs_high_of_obs5 I h (by omega)
  let r₂ : Fin I.c.size := ⟨2, by omega⟩
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
  obtain ⟨r_a, _, hra⟩ := S_mix_output_is_gate I.c a haS
  have hr₂ : r_a = r₂ := Fin.ext (by
    have hne0 : r_a ≠ r₀ := fun h' => hr₀_notOut a (h' ▸ hra)
    have hne1 : r_a ≠ r₁ := fun h' => hr₁_notOut a (h' ▸ hra)
    have : r_a.val < 3 := by omega
    show r_a.val = 2; omega)
  subst hr₂
  have ha5 : 5 ≤ a.val := h5 a (notMem_outputsOf_of_mem haS)
  have hU := covered_guess_highSeed I h hGguess h5 hra
  obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
  obtain ⟨isXor₁, u₁, v₁, _, _, _, htr₁⟩ := G₁
  have hg0 : ∀ w : u64, I.tr w (.gate r₀) =
      boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (w.getLsbD m₀.val) := fun w => by
    rw [InvCircuit.tr, htr₀, InvCircuit.env, inputWires_obs_bit, inputWires_natAdd]
    exact congrArg _ (hm₀ w)
  have hg1 : ∀ w : u64, I.tr w (.gate r₁) = boolBin isXor₁ (I.tr w u₁) (I.tr w v₁) :=
    fun w => htr₁ (I.env w)
  have hzero_r0 : ∀ w : u64, w.getLsbD m₀.val = false →
      I.tr w (.gate r₀) = if isXor₀ then (I.obs w).getLsbD i₀.val else false := fun w hm0 => by
    rw [hg0, hm0]; cases isXor₀ <;> simp [boolBin]
  have hS₀c : ({m₀} : Finset (Fin 64)).card ≤ 2 := by simp
  have haS₀ : a ∉ ({m₀} : Finset (Fin 64)) := by simpa using hm₀a.symm
  have hS₀h : ∀ x ∈ ({m₀} : Finset (Fin 64)), 5 ≤ x.val := by simpa using hm₀5
  obtain ⟨G₂⟩ := binGate_of_nonconst I.c r₂ (by simp [mem_gatesOf.mp (huniv ▸ Finset.mem_univ r₂)])
  have hval2 : ∀ w : u64, w.getLsbD a.val =
      boolBin G₂.isXor (I.tr w G₂.lhs) (I.tr w G₂.rhs) := fun w =>
    (I.tr_gate_of_output hra w).symm.trans (G₂.trace_eq (I.env w))
  have hLin_r0 : EvenShape I.obs a (fun w => I.tr w (.gate r₀)) := by
    cases isXor₀
    · exact .zeroOnFalse {m₀} hS₀c haS₀ hS₀h fun w hw => by
        rw [hg0, hw m₀ (Finset.mem_singleton_self m₀), boolBin_false, Bool.and_false]
    · exact .seedXorObs m₀ i₀ hm₀5 hm₀a fun w => by rw [hg0, boolBin_true, Bool.xor_comm]
  have hL1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (u = .gate r₀ ∨ (∃ p, u = .input (Fin.castAdd _ p)) ∨ ∃ j, u = .input (Fin.natAdd 64 j)) →
      EvenShape I.obs a (fun w => I.tr w u) := fun u hu => by
    rcases hu with rfl | ⟨p, rfl⟩ | ⟨j, rfl⟩
    · exact hLin_r0
    · exact .obsBit p fun w => I.tr_obs w p
    · obtain ⟨m, hm5, hma, hm⟩ := hU j
      exact .seed hm5 hma fun w => by rw [I.tr_guess, hm w]
  have hq_r0 : ∀ q : Fin I.c.size, q < r₂ →
      (Wire.gate q : Wire (64 + digitWidth I.rs) I.c.size) ≠ .gate r₁ → q = r₀ :=
    fun q hlt hne1 => Fin.ext (by
      have : q.val < 2 := hlt
      have : q.val ≠ 1 := fun h' => hne1 (congrArg Wire.gate (Fin.ext (by omega)))
      omega)
  have hLin_nonR1 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
      (∀ k, u = .gate k → k < r₂) → u ≠ .gate r₁ → EvenShape I.obs a (fun w => I.tr w u) := by
    intro u hult hne1
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact hL1 _ (.inr (.inl ⟨p, rfl⟩))
    · exact hL1 _ (.inr (.inr ⟨j, rfl⟩))
    · exact hL1 _ (.inl (congrArg Wire.gate (hq_r0 q (hult q rfl) hne1)))
  have hkill_eq_r1 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₁)) → False := fun heq => by
    have hsub1 : (u₁ = .gate r₀ ∨ (∃ p, u₁ = .input (Fin.castAdd _ p)) ∨ ∃ j, u₁ = .input (Fin.natAdd 64 j)) ∧
        (v₁ = .gate r₀ ∨ (∃ p, v₁ = .input (Fin.castAdd _ p)) ∨ ∃ j, v₁ = .input (Fin.natAdd 64 j)) := by
      cases hshape₁ with
      | gateGate => exact ⟨Or.inl rfl, Or.inl rfl⟩
      | gateObs i => exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨i, rfl⟩)⟩
      | gateGuess j => exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨j, rfl⟩)⟩
      | obsGuess i j => exact ⟨Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)⟩
    exact evenShape_bin_ne_highBit I.hobs ha5 isXor₁ (hL1 u₁ hsub1.1) (hL1 v₁ hsub1.2) fun w =>
      (heq w).trans (hg1 w)
  have hr1_forms : R1ZeroForm I.obs a m₀ isXor₀ i₀ (fun w => I.tr w (.gate r₀))
      (fun w => I.tr w (.gate r₁)) := by
    cases hshape₁ with
    | gateGate =>
      cases isXor₁
      · cases isXor₀
        · exact .zero {m₀} hS₀c (by simp) haS₀ hS₀h fun w hw => by
            rw [hg1, boolBin_false, Bool.and_self, hzero_r0 w (hw m₀ (by simp))]; rfl
        · exact .obsBit {m₀} i₀ hS₀c (by simp) haS₀ hS₀h fun w hw => by
            rw [hg1, boolBin_false, Bool.and_self, hzero_r0 w (hw m₀ (by simp))]; rfl
      · exact .zero ∅ (by simp) (by simp) (by simp) (by simp) fun w _ => by
          rw [hg1, boolBin_true, Bool.xor_self]
    | gateObs i =>
      cases isXor₁ <;> cases isXor₀
      · exact .zero {m₀} hS₀c (by simp) haS₀ hS₀h fun w hw => by
          rw [hg1, boolBin_false, hzero_r0 w (hw m₀ (by simp))]; rfl
      · exact .andObs i rfl fun w hm0 => by
          rw [hg1, boolBin_false, hzero_r0 w hm0, I.tr_obs]; rfl
      · exact .obsBit {m₀} i hS₀c (by simp) haS₀ hS₀h fun w hw => by
          rw [hg1, boolBin_true, hzero_r0 w (hw m₀ (by simp)), I.tr_obs]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      · exact .xorObs i rfl fun w => by rw [hg1, boolBin_true, I.tr_obs]
    | gateGuess j' =>
      obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
      cases isXor₁
      · exact .zero {m'} (by simp) Finset.card_le_two (by simpa using hm'a.symm)
          (by simpa using hm'5) fun w hw => by
            rw [hg1, boolBin_false, I.tr_guess, hm', hw m' (by simp), Bool.and_false]
      · cases isXor₀
        · exact .zero {m₀, m'} Finset.card_le_two
            (by simpa using (Finset.card_le_two (a := m₀) (b := m')))
            (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5) fun w hw => by
              rw [hg1, boolBin_true, I.tr_guess, hm', hzero_r0 w (hw m₀ (by simp)), hw m' (by simp)]
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        · exact .obsBit {m₀, m'} i₀ Finset.card_le_two
            (by simpa using (Finset.card_le_two (a := m₀) (b := m')))
            (highPair_notMem hm₀a hm'a) (highPair_ge hm₀5 hm'5) fun w hw => by
              rw [hg1, boolBin_true, I.tr_guess, hm', hzero_r0 w (hw m₀ (by simp)), hw m' (by simp)]
              simp only [↓reduceIte, Bool.xor_false]
    | obsGuess i j' =>
      obtain ⟨m', hm'5, hm'a, hm'⟩ := hU j'
      cases isXor₁
      · exact .zero {m'} (by simp) Finset.card_le_two (by simpa using hm'a.symm)
          (by simpa using hm'5) fun w hw => by
            rw [hg1, boolBin_false, I.tr_guess, hm', hw m' (by simp), Bool.and_false]
      · exact .obsBit {m'} i (by simp) Finset.card_le_two (by simpa using hm'a.symm)
          (by simpa using hm'5) fun w hw => by
            rw [hg1, boolBin_true, I.tr_obs, I.tr_guess, hm', hw m' (by simp), Bool.xor_false]

  have hpartner : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₂) →
      u ≠ .gate r₁ → R1Partner I.obs a (fun w => I.tr w (.gate r₀)) (fun w => I.tr w u) := by
    intro u hult hne1
    rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
    · exact .obsBit p fun w => I.tr_obs w p
    · obtain ⟨m, hm5, hma, hm⟩ := hU j
      exact .seed m hm5 hma fun w => by rw [I.tr_guess, hm w]
    · obtain rfl := hq_r0 q (hult q rfl) hne1
      exact .gate0 fun _ => rfl
  by_cases hL1 : G₂.lhs = .gate r₁
  · by_cases hR1 : G₂.rhs = .gate r₁
    · cases his2 : G₂.isXor
      · exact hkill_eq_r1 fun w => by
          simpa [his2, hL1, hR1, boolBin_false, Bool.and_self] using hval2 w
      · exact not_const_highBit a false fun w => by
          simpa [his2, hL1, hR1, boolBin_true, Bool.xor_self] using hval2 w
    · exact hr1_forms.kill I.hobs ha5 hm₀5 hm₀a hg0 (hpartner G₂.rhs G₂.rhs_lt hR1) G₂.isXor
        fun w => by rw [hval2 w, hL1, boolBin_comm]
  · by_cases hR1 : G₂.rhs = .gate r₁
    · exact hr1_forms.kill I.hobs ha5 hm₀5 hm₀a hg0 (hpartner G₂.lhs G₂.lhs_lt hL1) G₂.isXor
        fun w => by rw [hval2 w, hR1]
    · exact evenShape_bin_ne_highBit I.hobs ha5 G₂.isXor
        (hLin_nonR1 G₂.lhs G₂.lhs_lt hL1) (hLin_nonR1 G₂.rhs G₂.rhs_lt hR1) hval2

lemma covered_even_r0_internal_3mix (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀)
    (hGm3 : (gatesOf I.c .mix).card = 3) : False := by
  have hsize := I.hsize
  have hsum := gate_classes_card I.c
  have hsize3 : I.c.size = 3 := by omega
  have huniv : gatesOf I.c .mix = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hGm3, Fintype.card_fin, hsize3])
  have hGguess : (gatesOf I.c .guess).card = 0 := by omega
  have hr₀0 : r₀.val = 0 := by
    have hle : r₀.val ≤ 0 := hmin.2 (by rw [huniv]; exact Finset.mem_univ (⟨0, by omega⟩ : Fin I.c.size))
    omega
  let r₁ : Fin I.c.size := ⟨1, by omega⟩
  have hr₁mix : r₁ ∈ gatesOf I.c .mix := by rw [huniv]; exact Finset.mem_univ _
  obtain ⟨isXor₀, i₀, j₀, htr₀⟩ := gate0_mixed_shape I.c hr₀0 hmin.1
  obtain ⟨G₁, hshape₁⟩ := gate1_mixed_decomp I.c (r₀ := r₀) (r₁ := r₁) hr₀0 rfl hr₁mix
  have h1 := mix_card_add_one_le_of_unused I.c I.outputs_injective hmin.1 hr₀_notOut
  by_cases hr₁out : ∃ a, I.c.outputs a = .gate r₁
  · obtain ⟨a, ha⟩ := hr₁out
    exact covered_even_3mix_r1_out I h hsize3 hr₀0 rfl hr₀_notOut hGm3 hr₁mix hGguess h1
      htr₀ G₁ hshape₁ ha
  · push Not at hr₁out
    exact covered_even_3mix_r1_internal I h hsize3 hr₀0 rfl hr₀_notOut hr₁out huniv hGm3 hGguess
      htr₀ G₁ hshape₁

lemma covered_even_r0_internal_2mix (I : EvenParityInv) (h : EvenCovered I.toInvCircuit)
    {r₀ : Fin I.c.size} (hmin : IsLeast ↑(gatesOf I.c .mix) r₀)
    (hr₀_notOut : ∀ k, I.c.outputs k ≠ .gate r₀)
    (hGm2 : (gatesOf I.c .mix).card = 2) : False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hobsLe5 := covered_card_obs_le5 I h
  have h1 := mix_card_add_one_le_of_unused I.c hinj hmin.1 hr₀_notOut
  have h5 := notObs_high_of_obs5 I h (by omega)
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < (outputsOf I.c .mix).card)
  obtain ⟨r₁, hr₁M, ha⟩ := S_mix_output_is_gate I.c a haS
  have ha5 : 5 ≤ a.val := h5 a (notMem_outputsOf_of_mem haS)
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
  have hmix_lt : ∀ q : Fin I.c.size, wireClass I.c (.gate q) = .mix → q < r₁ → q = r₀ :=
    fun q hq hlt => by
      rcases Finset.mem_insert.mp (hGmix_pair ▸ mem_gatesOf.mpr hq) with hq0 | hq1
      · exact hq0
      · exact absurd (Finset.mem_singleton.mp hq1) hlt.ne
  have hlin_r0 : (∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → EvenShape I.obs a (fun w => I.tr w u)) →
      EvenShape I.obs a (fun w => I.tr w (.gate r₀)) → False := fun hLin_nonR0 hr₀ => by
    have hLin : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → EvenShape I.obs a (fun w => I.tr w u) := fun u hult => by
      by_cases h0 : u = .gate r₀
      · subst h0; exact hr₀
      · exact hLin_nonR0 u hult h0
    exact evenShape_bin_ne_highBit I.hobs ha5 G₁.isXor (hLin G₁.lhs G₁.lhs_lt)
      (hLin G₁.rhs G₁.rhs_lt) hval1
  have hsplit_r0 : (∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → EvenShape I.obs a (fun w => I.tr w u)) →
      ((∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False) →
      (∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ →
        (∀ w, w.getLsbD a.val = boolBin G₁.isXor (I.tr w u) (I.tr w (.gate r₀))) → False) →
      False := fun hLin_nonR0 hkill_eq_r0 hkill_with_r0 => by
    by_cases hL0 : G₁.lhs = .gate r₀
    · by_cases hR0 : G₁.rhs = .gate r₀
      · cases his1 : G₁.isXor
        · exact hkill_eq_r0 fun w => by
            simpa [his1, hL0, hR0, boolBin_false, Bool.and_self] using hval1 w
        · exact not_const_highBit a false fun w => by
            simpa [his1, hL0, hR0, boolBin_true, Bool.xor_self] using hval1 w
      · exact hkill_with_r0 G₁.rhs G₁.rhs_lt hR0 fun w => by rw [hval1 w, hL0, boolBin_comm]
    · by_cases hR0 : G₁.rhs = .gate r₀
      · exact hkill_with_r0 G₁.lhs G₁.lhs_lt hL0 fun w => by rw [hval1 w, hR0]
      · exact evenShape_bin_ne_highBit I.hobs ha5 G₁.isXor
          (hLin_nonR0 G₁.lhs G₁.lhs_lt hL0) (hLin_nonR0 G₁.rhs G₁.rhs_lt hR0) hval1
  by_cases hGg : (gatesOf I.c .guess).card = 0
  ·
    have hU := covered_guess_highSeed I h hGg h5 ha
    obtain ⟨j₀, hj₀⟩ := guessInput_of_no_guessGates hGg (u := uGuess₀) huGuess₀
    obtain ⟨m₀, hm₀5, hm₀a, hm₀⟩ := hU j₀
    have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ (I.tr w uObs₀) (w.getLsbD m₀.val) := fun w => by
      rw [hg0, hj₀, I.tr_guess, hm₀]
    have hSmall : (gatesOf I.c .const ∪ gatesOf I.c .obs).card ≤ 1 := by
      have hdisj : Disjoint (gatesOf I.c .const) (gatesOf I.c .obs) :=
        Finset.disjoint_left.mpr fun x h1' h2' => by
          simpa using (mem_gatesOf.mp h1').symm.trans (mem_gatesOf.mp h2')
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
    have hguess_in : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → (wireClass I.c u).hasGuess = true →
        ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, I.tr w u = w.getLsbD m.val := by
      intro u hult hne0 hgu
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · rw [wireClass_castAdd] at hgu; cases hgu
      · obtain ⟨m, hm5, hma, hm⟩ := hU j
        exact ⟨m, hm5, hma, fun w => by rw [I.tr_guess, hm w]⟩
      · cases hqo : (wireClass I.c (.gate q)).hasObs
        · exact (gatesOf_card_zero_absurd hGg (WireClass.ext hqo hgu)).elim
        · exact absurd (congrArg Wire.gate (hmix_lt q (WireClass.ext hqo hgu) (hult q rfl))) hne0
    have hLin_nonR0 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → EvenShape I.obs a (fun w => I.tr w u) := by
      intro u hult hne0
      cases hgu : (wireClass I.c u).hasGuess
      · exact .obs1 (hgf_obs1 u hgu)
      · obtain ⟨m, hm5, hma, hm⟩ := hguess_in u hult hne0 hgu
        exact .seed hm5 hma hm
    cases isXor₀
    · exact hlin_r0 hLin_nonR0 (.zeroOnFalse {m₀} (by simp) (by simpa using hm₀a.symm)
        (by simpa using hm₀5) fun w hw => by
          rw [hg0', hw m₀ (Finset.mem_singleton_self m₀), boolBin_false, Bool.and_false])
    ·
      have hkill_eq_r0 : (∀ w, w.getLsbD a.val = I.tr w (.gate r₀)) → False := fun heq =>
        huObs₀_1.ne_xor_highSeedBits I.hobs ha5 hm₀5 hm₀a.symm fun w => by
          have hw := heq w; rw [hg0', boolBin_true] at hw
          rw [hw]; exact (by decide : ∀ x y : Bool, x = ((x ^^ y) ^^ y)) _ _
      refine hsplit_r0 hLin_nonR0 hkill_eq_r0 ?_
      intro u hult hne0 heq
      cases his1 : G₁.isXor
      · cases hgu : (wireClass I.c u).hasGuess
        · have hu1 := (hgf_obs1 u hgu).and_eq_highBit_imp_true I.hobs ha5
            fun w => by simpa [his1, boolBin_false] using heq w
          exact hkill_eq_r0 fun w => by rw [heq w, his1, boolBin_false, hu1 w, Bool.true_and]
        · obtain ⟨m, _, hma, hm⟩ := hguess_in u hult hne0 hgu
          exact highBit_ne_bit_and hma (fun w => I.tr w (.gate r₀)) fun w => by
            simpa [his1, boolBin_false, hm] using heq w
      · cases hgu : (wireClass I.c u).hasGuess
        ·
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
        · obtain ⟨m, hm5, hma, hm⟩ := hguess_in u hult hne0 hgu
          exact huObs₀_1.zeroPinned_ne_highBit I.hobs ha5 Finset.card_le_two
            (highPair_notMem hma hm₀a) (highPair_ge hm5 hm₀5) fun w hw => by
              have h' := heq w
              rw [his1, boolBin_true, hm, hg0', boolBin_true, hw m (by simp), hw m₀ (by simp),
                Bool.false_xor, Bool.xor_false] at h'
              exact h'
  ·
    have hGg1 : (gatesOf I.c .guess).card = 1 := by omega
    have hGc0 : (gatesOf I.c .const).card = 0 := by omega
    have hGo0 : (gatesOf I.c .obs).card = 0 := by omega
    have hObs_in : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        wireClass I.c u = .obs → ∃ p : Fin 64, u = .input (Fin.castAdd _ p) := fun u hu => by
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨p, rfl⟩
      · rw [wireClass_natAdd] at hu; simp at hu
      · exact (gatesOf_card_zero_absurd hGo0 hu).elim
    obtain ⟨i₀, hi₀⟩ := hObs_in uObs₀ huObs₀
    have hg0' : ∀ w : u64, I.tr w (.gate r₀) =
        boolBin isXor₀ ((I.obs w).getLsbD i₀.val) (I.tr w uGuess₀) := fun w => by
      rw [hg0, hi₀, I.tr_obs]
    have hclear : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, wireClass I.c u = .guess →
        ∃ S : Finset (Fin 64), S.card ≤ 2 ∧ a ∉ S ∧ (∀ k ∈ S, 5 ≤ k.val) ∧
          ∀ w : u64, (∀ k ∈ S, w.getLsbD k.val = false) → I.tr w u = false := fun u hu => by
      obtain ⟨S, hSsub, hScard, hZ⟩ := S_guess_local_clear_forces_guess_zero I.toInvCircuit
        h.prod_eq (Finset.card_eq_zero.mp hGc0) 1 (le_of_eq hGg1) le_rfl u hu
      exact ⟨S, by omega, fun haS' => (notMem_outputsOf_of_mem haS : a ∉ outputsOf I.c .guess) (hSsub haS'),
        fun k hk => h5 k (notMem_outputsOf_of_mem (hSsub hk)), hZ⟩
    obtain ⟨S₀, hS₀c, haS₀, hS₀h, hZ₀⟩ := hclear uGuess₀ huGuess₀
    have hcls : ∀ u : Wire (64 + digitWidth I.rs) I.c.size, (∀ k, u = .gate k → k < r₁) →
        u ≠ .gate r₀ → wireClass I.c u = .guess ∨ wireClass I.c u = .obs := by
      intro u hult hne0
      rcases wire_cases u with ⟨p, rfl⟩ | ⟨j, rfl⟩ | ⟨q, rfl⟩
      · exact .inr (wireClass_castAdd _ _)
      · exact .inl (wireClass_natAdd _ _)
      · cases hcu : wireClass I.c (.gate q) with
        | mk ho hg =>
          cases ho <;> cases hg
          · exact (gatesOf_card_zero_absurd hGc0 hcu).elim
          · exact .inl rfl
          · exact .inr rfl
          · exact absurd (congrArg Wire.gate (hmix_lt q hcu (hult q rfl))) hne0
    have hLin_nonR0 : ∀ u : Wire (64 + digitWidth I.rs) I.c.size,
        (∀ k, u = .gate k → k < r₁) → u ≠ .gate r₀ → EvenShape I.obs a (fun w => I.tr w u) := by
      intro u hult hne0
      rcases hcls u hult hne0 with hcu | hcu
      · obtain ⟨S, hSc, haS', hSh, hZ⟩ := hclear u hcu
        exact .zeroOnFalse S hSc haS' hSh hZ
      · obtain ⟨p, hp⟩ := hObs_in u hcu
        exact .obsBit p fun w => by rw [hp, I.tr_obs]
    cases isXor₀
    · exact hlin_r0 hLin_nonR0 (.zeroOnFalse S₀ hS₀c haS₀ hS₀h fun w hw => by
        rw [hg0', boolBin_false, hZ₀ w hw, Bool.and_false])
    ·
      refine hsplit_r0 hLin_nonR0 (fun heq =>
        zeroPinned_obsBit_ne_highBit I.hobs ha5 (by omega) hS₀h i₀ fun w hw => by
          rw [heq w, hg0', boolBin_true, hZ₀ w hw, Bool.xor_false]) ?_
      intro u hult hne0 heq
      rcases hcls u hult hne0 with hcu | hcu
      · obtain ⟨S₁, hS₁c, haS₁, hS₁h, hZ₁⟩ := hclear u hcu
        cases his1 : G₁.isXor
        · have hw := heq (BitVec.twoPow 64 a.val)
          rw [his1, boolBin_false, hZ₁ _ (twoPow_bits_false_of_notMem haS₁), Bool.false_and,
            twoPow_getLsbD_self] at hw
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

public lemma covered_impossible_even (I : EvenParityInv) (h : EvenCovered I.toInvCircuit) :
    False := by
  have hsize := I.hsize
  have hcount := h.obs_add_mix
  have hinj := I.outputs_injective
  have hsum := gate_classes_card I.c
  have hmixle := card_le_of_outputs_are_gates I.c hinj _ _ (S_mix_output_is_gate I.c)
  have hobsLe5 := covered_card_obs_le5 I h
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
    have h1 := mix_card_add_one_le_of_unused I.c hinj hmin.1 hr₀_out
    by_cases hGm3 : (gatesOf I.c .mix).card = 3
    · exact covered_even_r0_internal_3mix I h hmin hr₀_out hGm3
    · exact covered_even_r0_internal_2mix I h hmin hr₀_out (by omega)
