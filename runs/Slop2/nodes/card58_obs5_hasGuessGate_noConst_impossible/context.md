# Mathematical Context Briefing for Subgoal: `card58_obs5_hasGuessGate_noConst_impossible`

You are the **lemma_informal_prover** and this node is in phase **`informal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `card58_obs5_hasGuessGate_noConst_impossible`
- **Target Lean Declaration**:
```lean
theorem card58_obs5_hasGuessGate_noConst_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 1)
    (hGg : 1 ≤ (G_guess c).card)
    (hGc0 : G_const c = ∅)
    (hzero : ∀ (w : u64) (g : Fin rs.prod),
        BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w →
        (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
        (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
        (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          ¬ wireUsesObs c v →
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)) : False
```

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem card58_obs5_hasGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 1)
    (hGg : 1 ≤ (G_guess c).card)
    (hzero : G_const c = ∅ →
      ∀ (w : u64) (g : Fin rs.prod),
        BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w →
        (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
        (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
        (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          ¬ wireUsesObs c v →
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)) : False`
- **Parent Blueprint**: If `nodes/card58_obs5_hasGuessGate_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
by
  rintro ⟨N, hNle, R, hdec⟩
  obtain ⟨rs, hrs, c, hsize, heval⟩ :=
    concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 1) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by
      ext
      rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps11 (decorationObs 1 1) := decorationObs_1_1_props
  obtain ⟨hmr_pow, hsupp⟩ := mixed_radix_bounds rs
  obtain ⟨hinj, hne, hcap, hsum, hmixle, hobsSub⟩ :=
    circuit_basic_and_obs_lt_five hobs hsize hinv
  have hobs_le : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hmix_le : (S_mix c).card ≤ 3 :=
    hmixle.trans ((Finset.card_le_univ (G_mix c)).trans (by rw [Fintype.card_fin]; exact hsize))
  have hguess_le : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hcap.trans hprod_le)
  have hcases : (S_guess c).card = 56 ∨ (S_guess c).card = 57 ∨ (S_guess c).card = 58 := by
    omega
  rcases hcases with h56 | h57 | h58
  · exact regime_card56_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h56
  · exact regime_card57_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h57
  · have hw58 : digitWidth rs = 58 := hmr_pow 58 (by rw [h58] at hcap; omega)
    exact regime_card58_impossible hobs hw58 hsize hinv hinj hne hsum hmixle hobsSub h58

theorem regime_card58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard58 : (S_guess c).card = 58) : False :=
by
  have hgate_card : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
    have hd1 : Disjoint (G_const c) (G_obs c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [G_const, G_obs, Finset.mem_filter] at h1 h2
      exact h1.2.1 h2.2.1
    have hd2 : Disjoint (G_guess c) (G_mix c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [G_guess, G_mix, Finset.mem_filter] at h1 h2
      exact h1.2.1 h2.2.1
    have hd12 : Disjoint (G_const c ∪ G_obs c) (G_guess c ∪ G_mix c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_union, G_const, G_obs, G_guess, G_mix, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _, hng⟩ | ⟨_, _, hng⟩ <;> rcases h2 with ⟨_, _, hg⟩ | ⟨_, _, hg⟩ <;> exact hng hg
    have huniv : (G_const c ∪ G_obs c) ∪ (G_guess c ∪ G_mix c) = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, G_const, G_obs, G_guess, G_mix,
        Finset.mem_filter, true_and]
      by_cases ho : wireUsesObs c (Cslib.Circuits.Wire.gate r) <;>
        by_cases hg : wireUsesGuess c (Cslib.Circuits.Wire.gate r) <;> simp [ho, hg]
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hobs_le : (S_obs c).card ≤ 5 :=
    (Finset.card_le_card hobsSub).trans (by decide)
  have hobsMix : (S_obs c).card + (S_mix c).card = 6 := by omega
  have hzero : G_const c = ∅ →
      ∀ (w : u64) (g : Fin rs.prod),
        BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w →
        (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
        (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
        (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          ¬ wireUsesObs c v →
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false) :=
    fun hGc w g hg hwz =>
      card58_guessOnly_zero_on_S_guess hinv (by rw [hcard58, hw]) hGc w g hg hwz
  by_cases hobs5 : (S_obs c).card = 5
  · have hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) :=
      Finset.eq_of_subset_of_card_le hobsSub (by rw [hobs5]; decide)
    have hmix1 : (S_mix c).card = 1 := by omega
    by_cases hGg0 : (G_guess c).card = 0
    · exact card58_obs5_noGuessGate_impossible hobs hw hsize hinv hinj hcard58 hobsEq hmix1 hGg0
    · exact card58_obs5_hasGuessGate_impossible hobs hw hsize hinv hinj hcard58 hobsEq hmix1
        (by omega) hzero
  · have hmixGe2 : 2 ≤ (S_mix c).card := by omega
    by_cases hGg0 : (G_guess c).card = 0
    · exact card58_obsLt5_noGuessGate_impossible hobs hw hsize hinv hinj hcard58 hobsSub hobsMix
        hmixGe2 hmixle hGg0
    · have hobs4 : (S_obs c).card = 4 := by omega
      have hmix2 : (S_mix c).card = 2 := by omega
      exact card58_obsLt5_hasGuessGate_impossible hobs hw hsize hinv hinj hcard58 hobsSub hobs4
        hmix2 (by omega) hzero

theorem card58_obs5_hasGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 1)
    (hGg : 1 ≤ (G_guess c).card)
    (hzero : G_const c = ∅ →
      ∀ (w : u64) (g : Fin rs.prod),
        BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w →
        (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
        (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
        (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          ¬ wireUsesObs c v →
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)) : False :=
by
  
  have hgate_card :
      (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
    have hd1 : Disjoint (G_const c) (G_obs c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [G_const, G_obs, Finset.mem_filter] at h1 h2
      exact h1.2.1 h2.2.1
    have hd2 : Disjoint (G_guess c) (G_mix c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [G_guess, G_mix, Finset.mem_filter] at h1 h2
      exact h1.2.1 h2.2.1
    have hd12 : Disjoint (G_const c ∪ G_obs c) (G_guess c ∪ G_mix c) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_union, G_const, G_obs, G_guess, G_mix, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _, hng⟩ | ⟨_, _, hng⟩ <;> rcases h2 with ⟨_, _, hg⟩ | ⟨_, _, hg⟩ <;>
        exact hng hg
    have huniv : (G_const c ∪ G_obs c) ∪ (G_guess c ∪ G_mix c) = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, G_const, G_obs, G_guess, G_mix,
        Finset.mem_filter, true_and]
      by_cases ho : wireUsesObs c (Cslib.Circuits.Wire.gate r) <;>
        by_cases hg : wireUsesGuess c (Cslib.Circuits.Wire.gate r) <;> simp [ho, hg]
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  
  
  have hmixGate : 1 ≤ (G_mix c).card := by
    obtain ⟨b, hb⟩ : (S_mix c).Nonempty := Finset.card_pos.mp (by omega)
    simp only [S_mix, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    cases hout : c.outputs b with
    | input i =>
      rw [hout] at hb
      obtain ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hb
      simp [Cslib.Circuits.Program.wireSupport] at hx hy
      subst hx hy
      omega
    | gate r =>
      rw [hout] at hb
      have hr : r ∈ G_mix c := by
        simp only [G_mix, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hb
      exact Finset.card_pos.mpr ⟨r, hr⟩
  
  have hconst_le : (G_const c).card ≤ 1 := by omega
  
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hconst_le with h0 | h1
  · have hGc0 : G_const c = ∅ := Finset.card_eq_zero.mp h0
    exact card58_obs5_hasGuessGate_noConst_impossible hobs hw hsize hinv hinj hcard58 hobsEq
      hmixCard hGg hGc0 (hzero hGc0)
  · exact card58_obs5_hasGuessGate_hasConst_impossible hobs hw hsize hinv hinj hcard58 hobsEq
      hmixCard hGg h1
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

## 7. Established Findings
- **Your own**: `nodes/card58_obs5_hasGuessGate_noConst_impossible/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- Write your plan to `nodes/card58_obs5_hasGuessGate_noConst_impossible/scratch/blueprint.md`. Everything downstream of you reads it there, and nothing else you produce is kept.

## 9. Subtree Ledger

*No live decomposition.*

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem circuit_basic_and_obs_lt_five {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧
    (S_mix c).card ≤ (G_mix c).card ∧
    S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64))
theorem decorationObs_1_1_props : DecObsProps11 (decorationObs 1 1)
theorem mixed_radix_bounds (rs : List ℕ) :
    (∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧
    (∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) : False
theorem card56_final_count {obs : u64 → u64} (hobs : DecObsProps11 obs) {rs : List ℕ}
    (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (G : u64 → Fin rs.prod) (Sg : Finset (Fin 64)) (hSgcard : Sg.card = 56)
    (hSg5 : ∀ k ∈ Sg, 5 ≤ k.val)
    (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 56)
    (hJ : ∀ j ∈ J, ∃ k ∈ Sg, ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val)
    (hcov : ∀ k ∈ Sg, ∃ j : Fin (digitWidth rs), ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val)
    (a b e : Fin 64) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (he : 5 ≤ e.val)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (haS : a ∉ Sg) (hbS : b ∉ Sg) (heS : e ∉ Sg)
    (α0 α1 α2 : Fin (digitWidth rs)) (hα0 : α0 ∉ J) (hα1 : α1 ∉ insert α0 J)
    (hα2 : α2 ∉ insert α1 (insert α0 J)) (i0 : Fin 64)
    (h0 : ∀ w : u64, digitBits rs (G w) α0 = (w.getLsbD a.val ^^ (obs w).getLsbD i0.val))
    (h1 : (∃ i1 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α1 = (w.getLsbD b.val ^^ (obs w).getLsbD i1.val)) ∨
      (∀ w : u64, digitBits rs (G w) α1 = (w.getLsbD b.val ^^ w.getLsbD a.val)))
    (h2 : (∃ i2 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α2 = (w.getLsbD e.val ^^ (obs w).getLsbD i2.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD a.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD b.val))) :
    False
theorem card56_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) :
    c.size = 3 ∧ G_mix c = Finset.univ ∧ S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
    (∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    ∃ J : Finset (Fin D), J.card = 56 ∧
      (∀ j ∈ J, ∃ k ∈ S_guess c, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
      (∀ k ∈ S_guess c, ∃ j ∈ J, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))
theorem gate_step_extra_wire {obs : u64 → u64} (hobs : DecObsProps11 obs) {D : ℕ}
    (U : u64 → Fin D → Bool) (K : Finset (Fin D)) (Gs : Finset (Fin 64)) (t : Fin 64)
    (ht : 5 ≤ t.val) (hGs : ∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ t)
    (hK : ∀ j ∈ K, ∃ s : u64 → Bool,
      (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
      s (BitVec.twoPow 64 t.val) = false ∧
      (∃ ε : Bool, ∀ r : Fin 32,
        s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
      ((∀ w : u64, U w j = s w) ∨
        ∃ i : Fin 64, ∀ w : u64, U w j = (s w ^^ (obs w).getLsbD i.val)))
    (isXor : Bool) (f f' : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f w = U w j))
    (hf' : (∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f' w = U w j))
    (hobsUse : ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val)) ∨
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val)))
    (hval : ∀ w : u64, w.getLsbD t.val = boolBin isXor (f w) (f' w)) :
    ∃ α : Fin D, α ∉ K ∧
      ((∃ i : Fin 64, ∀ w : u64, U w α = (w.getLsbD t.val ^^ (obs w).getLsbD i.val)) ∨
       (∃ g ∈ Gs, ∀ w : u64, U w α = (w.getLsbD t.val ^^ w.getLsbD g.val)))
theorem mixed_gate_semantics {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (G : u64 → Fin rs.prod)
    (hG : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (G w))) = w)
    (out : Fin c.size → Fin 64)
    (hout : ∀ r : Fin c.size, c.outputs (out r) = Cslib.Circuits.Wire.gate r)
    (r : Fin c.size) (hr : r ∈ G_mix c) :
    ∃ (isXor : Bool) (f f' : u64 → Bool),
      (∀ w : u64, w.getLsbD (out r).val = boolBin isXor (f w) (f' w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f w = digitBits rs (G w) j)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f' w = digitBits rs (G w) j)) ∧
      (((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val)) ∨
       ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val)))
theorem obsTable11_cert_triple_and_sep6 : ∀ i p : Fin 64,
    orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
      0 sep6Obs11.toList &&&
    ~~~(orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
      0 obsTable11.toList) = 0#64
theorem obsTable11_cert_triple_and_xor : ∀ p q : Fin 64, p ≠ q →
    orMaskList11 (fun _ x => x.getLsbD p.val != x.getLsbD q.val) (fun _ x => x)
      0 obsTable11.toList = BitVec.allOnes 64
theorem obsTable11_cert_triple_not_imp_hi : ∀ c d : Fin 64,
    orMaskList11 (fun r x => x.getLsbD c.val ^^ x.getLsbD d.val ^^ decide (32 ≤ r))
      (fun _ x => ~~~x) 0 obsTable11.toList = BitVec.allOnes 64
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=planned`** — You have written a complete, rigorous plan to `scratch/blueprint.md` — every case discharged, nothing hand-waved. The node moves to formalization and a prover works from that file.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=planned --node_id=card58_obs5_hasGuessGate_noConst_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=refute`** — You have concrete evidence the target is FALSE — a specific witness, not a suspicion. Name the witness in `--reason`. The node moves to disproof, where the next agent must derive `False` from the target taken as an axiom.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=refute --node_id=card58_obs5_hasGuessGate_noConst_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=failed`** — The route you planned is closed: you established that this particular approach cannot reach the target. This does NOT kill the node and it is NOT a verdict on the target — the target may well still be true, and saying so is the point. The node comes straight back to planning with your reason attached, so `--reason` must say what you ruled out and what it leaves open, in enough detail that the next planner does not walk the same route. Nothing you can do ends a node except `refute`, which needs a witness and a kernel-checked derivation of `False`.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=failed --node_id=card58_obs5_hasGuessGate_noConst_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

