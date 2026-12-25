# Mathematical Context Briefing for Subgoal: `obsGate_after_w4_not_high`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_3_2pow58_impossible :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `obsGate_after_w4_not_high`
- **Target Lean Declaration**:
```lean
theorem obsGate_after_w4_not_high (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 5 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Cslib.Circuits.Wire.gate r)
    (hr : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Cslib.Circuits.Wire.gate j →
      c.outputs 4 = Cslib.Circuits.Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b) :
    False
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem obsGates_three_high_card_le_one (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4)
    (h3 : 3 ≤ (G_const c).card + (G_obs c).card) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1`
- **Parent Blueprint**: If `nodes/obsGates_three_high_card_le_one/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

**Upstream Ancestor Sketches (Integration Weaving)**:
```lean
theorem decoration_seed_3_2pow58_impossible :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58) :=
by
  rintro ⟨N, hNle, R, hdec⟩
  have hufast : ConcreteUFast u64 3 N 64 R.reconstruct :=
    circuitDecoder_bitVec_iff.mp hdec
  have hgf2 : Gf2Fast u64 3 N 64 R.reconstruct :=
    concreteUFast_to_gf2Fast 3 N 64 R.reconstruct hufast
  obtain ⟨rs, hrs, c, hsize, heval⟩ := hgf2
  have hpos : 0 < rs.prod := by
    have hlt := (R.witness 0).isLt
    omega
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 0) rs c := by
    intro w
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by
      ext; rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps (decorationObs 1 0) := decorationSeed_empirical_props
  obtain ⟨hinj, hnonconst, hcap, hsplit⟩ :=
    obsOnly_gate_bounds (decorationObs 1 0) hobs rs hpos hprod_le c hsize hinv
  rcases hsplit with ⟨hcard58, hreg⟩ | ⟨hobsSet, hguessCard, hmixCard, hGmix, hGconst, hGobs, hGguess⟩
  · have hrs58 : rs.prod = 2 ^ 58 := by
      rw [hcard58] at hcap
      omega
    obtain ⟨hw58, hbij⟩ := digitBits_pow_two_bijective rs 58 hrs58
    exact mixed_regime_card58_impossible (decorationObs 1 0) hobs rs hrs58 hw58 hbij
      c hsize hinv hinj hnonconst hcard58 hreg
  · have hsize3 : c.size = 3 := by
      have hle_univ : (G_mix c).card ≤ (Finset.univ : Finset (Fin c.size)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [hGmix, Finset.card_univ, Fintype.card_fin] at hle_univ
      omega
    have hSguess_input : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
        c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
      intro k hk
      have hmem := (Finset.mem_filter.mp hk).2
      cases hok : c.outputs k with
      | gate r =>
        exfalso
        have hr : r ∈ G_guess c := by
          rw [G_guess, Finset.mem_filter]
          rw [hok] at hmem
          exact ⟨Finset.mem_univ r, hmem⟩
        have hempty : G_guess c = ∅ := Finset.card_eq_zero.mp hGguess
        rw [hempty] at hr
        exact Finset.notMem_empty r hr
      | input idx =>
        have hwg : wireUsesGuess c (Cslib.Circuits.Wire.input idx) := by
          rw [← hok]; exact hmem.2
        obtain ⟨i, hi, hge⟩ := hwg
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi
        subst hi
        refine ⟨⟨i.val - 64, by omega⟩, ?_⟩
        congr 1
        apply Fin.ext
        simp [Fin.natAdd]
        omega
    have hJcard : (guessInIndices c).card = 57 := by
      rw [← hguessCard]
      symm
      refine Finset.card_bij
        (fun k hk => (hSguess_input k hk).choose) ?_ ?_ ?_
      · intro k hk
        rw [guessInIndices, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, k, (hSguess_input k hk).choose_spec⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (hSguess_input k₁ hk₁).choose_spec
        have h2 := (hSguess_input k₂ hk₂).choose_spec
        apply hinj
        rw [h1, h2, heq]
      · intro j hj
        rw [guessInIndices, Finset.mem_filter] at hj
        obtain ⟨_, k, hk⟩ := hj
        have hkS : k ∈ S_guess c := by
          rw [S_guess, Finset.mem_filter]
          refine ⟨Finset.mem_univ k, ?_, ?_⟩
          · rintro ⟨i, hi, hlt⟩
            rw [hk, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi
            subst hi
            simp [Fin.natAdd] at hlt
          · refine ⟨Fin.natAdd 64 j, ?_, ?_⟩
            · rw [hk, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton]
            · simp [Fin.natAdd]
        refine ⟨k, hkS, ?_⟩
        have hspec := (hSguess_input k hkS).choose_spec
        have heq := hk.symm.trans hspec
        have hval := congrArg Fin.val (Cslib.Circuits.Wire.input.inj heq)
        simp [Fin.natAdd] at hval
        exact Fin.ext hval.symm
    have hsurj : Function.Surjective
        (fun g : Fin rs.prod => fun j : guessInIndices c => digitBits rs g j.val) := by
      intro f
      let w : u64 := BitVec.ofFnLE fun k : Fin 64 =>
        match c.outputs k with
        | Cslib.Circuits.Wire.input idx =>
            if hge : 64 ≤ idx.val then
              let j : Fin (digitWidth rs) := ⟨idx.val - 64, by omega⟩
              if hj : j ∈ guessInIndices c then f ⟨j, hj⟩ else false
            else false
        | Cslib.Circuits.Wire.gate _ => false
      obtain ⟨g, hg⟩ := hinv w
      refine ⟨g, funext fun ⟨j, hj⟩ => ?_⟩
      have hj' := hj
      rw [guessInIndices, Finset.mem_filter] at hj'
      obtain ⟨_, k, hk⟩ := hj'
      have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) hg
      simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
      have hlhs : c.eval gf2Interp (inputWires rs (decorationObs 1 0 w) g) k =
          digitBits rs g j := by
        simp only [Cslib.Circuits.Circuit.eval, Function.comp_apply, hk,
          Cslib.Circuits.Program.trace_input, inputWires_natAdd]
      have hrhs : w.getLsbD k.val = f ⟨j, hj⟩ := by
        simp only [w, BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte, hk]
        simp [Fin.natAdd, hj]
      rw [hlhs, hrhs] at hbit
      exact hbit
    have hforce := digitBits_allOnes_forcing rs 57 (guessInIndices c) hpos
      (by simpa using hprod_le) hJcard hsurj
    exact mixed_regime_card57_impossible (decorationObs 1 0) hobs rs hpos hprod_le c
      hsize3 hinv hinj hobsSet hguessCard hmixCard hGmix hGconst hGobs hGguess hforce

theorem obsOnly_gate_bounds (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (((S_guess c).card = 58 ∧
      ((S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
       (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card))) ∨
     (S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) ∧
      (S_guess c).card = 57 ∧ (S_mix c).card = 3 ∧ (G_mix c).card = 3 ∧
      (G_const c).card = 0 ∧ (G_obs c).card = 0 ∧ (G_guess c).card = 0)) :=
by
  obtain ⟨hinj, hne, hcap⟩ := circuitInverts_basic obs rs c hinv
  have hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4 :=
    fun k i hk hi => obsInput_output_lt_four obs hobs rs c hinv k i hk hi
  obtain ⟨hsum, hmix, hT, hobsT, hTgate, hG⟩ := output_class_card_bounds c hinj hne hlow
  
  have hS58 : (S_guess c).card ≤ 58 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hcap.trans hle)
  refine ⟨hinj, hne, hcap, ?_⟩
  set T := (S_obs c).filter (fun k => 4 ≤ k.val) with hTdef
  
  have hlowObs : ∀ k ∈ S_obs c, k ∉ T → k.val < 4 := by
    intro k hk hkT
    by_contra h
    exact hkT (Finset.mem_filter.mpr ⟨hk, by omega⟩)
  by_cases hA : 3 ≤ (G_const c).card + (G_obs c).card
  · 
    exfalso
    have hT1 : T.card ≤ 1 :=
      obsGates_three_high_card_le_one obs hobs rs c hsize hinv hinj hlow hA
    omega
  · 
    
    have hC1 : ∀ k ∈ T, k.val = 4 ∧ 1 ≤ (G_const c).card := by
      intro k hk
      obtain ⟨r, hr, hout⟩ := hTgate k hk
      have hk4 : 4 ≤ k.val := (Finset.mem_filter.mp hk).2
      have hsub : (G_const c ∪ G_obs c).filter (fun s => s < r) ⊆
          (G_const c ∪ G_obs c).erase r := by
        intro s hs
        rw [Finset.mem_filter] at hs
        exact Finset.mem_erase.mpr ⟨ne_of_lt hs.2, hs.1⟩
      have hrmem : r ∈ G_const c ∪ G_obs c := Finset.mem_union_right _ hr
      have hcard1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hrmem] at hcard1
      have hunion := Finset.card_union_le (G_const c) (G_obs c)
      have hpos' := Finset.card_pos.mpr ⟨r, hrmem⟩
      obtain ⟨hk4', s, hs, _⟩ :=
        obsGate_cone_output_four obs hobs rs c hinv k hk4 r hout hr (by omega)
      exact ⟨hk4', Finset.card_pos.mpr ⟨s, hs⟩⟩
    by_cases hTne : T.Nonempty
    · 
      obtain ⟨k₀, hk₀⟩ := hTne
      have hnc : 1 ≤ (G_const c).card := (hC1 k₀ hk₀).2
      have hT1 : T.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact Fin.ext (by rw [(hC1 a ha).1, (hC1 b hb).1])
      have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
      have hsub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) := by
        intro k hk
        by_cases hkT : k ∈ T
        · have h4 := (hC1 k hkT).1
          have : k = 4 := Fin.ext h4
          simp [this]
        · have h4 := hlowObs k hk hkT
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
      have hcard5 : ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5 := by decide
      have hSobs5 : (S_obs c).card = 5 := by
        have := Finset.card_le_card hsub
        omega
      left
      refine ⟨by omega, Or.inl ⟨?_, by omega, by omega, by omega, by omega, by omega⟩⟩
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · 
      rw [Finset.not_nonempty_iff_eq_empty] at hTne
      have hTcard : T.card = 0 := by rw [hTne]; rfl
      have hsub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) := by
        intro k hk
        have hkT : k ∉ T := by rw [hTne]; exact Finset.notMem_empty k
        have h4 := hlowObs k hk hkT
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      have hcard4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
      by_cases h58 : (S_guess c).card = 58
      · left
        exact ⟨h58, Or.inr ⟨hsub, by omega⟩⟩
      · right
        have hSobs4 : (S_obs c).card = 4 := by
          have := Finset.card_le_card hsub
          omega
        refine ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega, by omega, by omega,
          by omega, by omega, by omega⟩

theorem obsGates_three_high_card_le_one (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4)
    (h3 : 3 ≤ (G_const c).card + (G_obs c).card) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1 :=
by
  set T := (S_obs c).filter (fun k => 4 ≤ k.val) with hT
  
  
  have hTgate : ∀ k ∈ T, ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
    have hmem := (Finset.mem_filter.mp hkS).2
    cases hok : c.outputs k with
    | input i =>
      exfalso
      rw [hok] at hmem
      obtain ⟨⟨i', hi', hlt⟩, _⟩ := hmem
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi'
      subst hi'
      have := hlow k i' hok hlt
      omega
    | gate r =>
      rw [hok] at hmem
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩
  
  have hsupp : ∀ r : Fin c.size, c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
    intro r
    show c.program.eval _ _ r = _
    rw [← Cslib.Circuits.Program.lines_eval]
    rfl
  
  have hord : ∀ {g : ℕ} (p : Cslib.Circuits.Program gf2Sig (64 + digitWidth rs) g)
      (r : Fin g) a (j : Fin g), (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r := by
    intro g p
    induction p with
    | empty => intro r; exact r.elim0
    | @gate g q line ih =>
      intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig (64 + digitWidth rs) (g + 1),
            l = line.mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < Fin.last g := by
          intro l hl
          subst hl
          intro a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply (line.wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : line.wires a with
          | input i => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h
            simp [Cslib.Circuits.Wire.castSucc] at h
            subst h
            exact Fin.castSucc_lt_last j'
        exact key _ (Cslib.Circuits.Program.lines_gate_last q line)
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig (64 + digitWidth rs) (g + 1),
            l = (q.lines r').mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < r'.castSucc := by
          intro l hl
          subst hl
          intro a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : (q.lines r').wires a with
          | input i => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h
            simp [Cslib.Circuits.Wire.castSucc] at h
            subst h
            exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
        exact key _ (Cslib.Circuits.Program.lines_gate_castSucc q line r')
  
  have key : ∀ (ka kb : Fin 64) (ra rb : Fin c.size), ka ∈ T → kb ∈ T → ka ≠ kb →
      c.outputs ka = Cslib.Circuits.Wire.gate ra → c.outputs kb = Cslib.Circuits.Wire.gate rb →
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
    
    obtain ⟨hka4, κ, hκ, hκlt⟩ := obsGate_cone_output_four obs hobs rs c hinv ka
      (Finset.mem_filter.mp hka).2 ra houta hra hsmall
    have hκlt' : κ.val < ra.val := hκlt
    
    have hκ0 : κ.val = 0 := by omega
    have hra1 : ra.val = 1 := by omega
    have hrb2 : rb.val = 2 := by omega
    
    have hkb5 : 5 ≤ kb.val := by
      have h4 : 4 ≤ kb.val := (Finset.mem_filter.mp hkb).2
      by_contra hcon
      exact hkab (Fin.ext (by omega))
    
    have hκconst : ∃ b, (c.program.lines κ).op = Gf2Op.const b := by
      have hκmem := (Finset.mem_filter.mp hκ).2
      have hall : ∀ a : Fin (gf2Sig.Arity (c.program.lines κ).op), False := by
        intro a
        cases hw : (c.program.lines κ).wires a with
        | input i =>
          have hi : i ∈ c.program.wireSupport (Cslib.Circuits.Wire.gate κ) := by
            rw [hsupp κ, Finset.mem_biUnion]
            refine ⟨a, Finset.mem_univ a, ?_⟩
            rw [hw, Cslib.Circuits.Program.wireSupport_input]
            exact Finset.mem_singleton_self i
          by_cases hi64 : i.val < 64
          · exact hκmem.1 ⟨i, hi, hi64⟩
          · exact hκmem.2 ⟨i, hi, by omega⟩
        | gate j =>
          have hj : j.val < κ.val := hord c.program κ a j hw
          omega
      revert hall
      generalize (c.program.lines κ).op = op
      intro hall
      cases op with
      | const b => exact ⟨b, rfl⟩
      | xor => exact (hall ⟨0, Nat.zero_lt_two⟩).elim
      | and => exact (hall ⟨0, Nat.zero_lt_two⟩).elim
    
    have hargs : ∀ a (j : Fin c.size), (c.program.lines rb).wires a = Cslib.Circuits.Wire.gate j →
        c.outputs 4 = Cslib.Circuits.Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b := by
      intro a j hj
      have hjlt : j.val < rb.val := hord c.program rb a j hj
      by_cases hj1 : j.val = 1
      · left
        have hjra : j = ra := Fin.ext (by omega)
        have hka' : ka = 4 := Fin.ext (by rw [hka4]; rfl)
        rw [← hka', houta, hjra]
      · right
        have hjκ : j = κ := Fin.ext (by omega)
        rw [hjκ]
        exact hκconst
    
    exact obsGate_after_w4_not_high obs hobs rs c hinv kb hkb5 rb houtb
      (Finset.mem_filter.mp hrb).2.2 hargs
  
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  by_contra hne12
  obtain ⟨r₁, hr₁, ho₁⟩ := hTgate k₁ hk₁
  obtain ⟨r₂, hr₂, ho₂⟩ := hTgate k₂ hk₂
  rcases lt_trichotomy r₁ r₂ with h | h | h
  · exact key k₁ k₂ r₁ r₂ hk₁ hk₂ hne12 ho₁ ho₂ hr₁ hr₂ h
  · subst h
    exact hne12 (hinj (ho₁.trans ho₂.symm))
  · exact key k₂ k₁ r₂ r₁ hk₂ hk₁ (Ne.symm hne12) ho₂ ho₁ hr₂ hr₁ h
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/obsGate_after_w4_not_high/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/obsGate_after_w4_not_high/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
> [!CAUTION]
> **STRICT LOCAL SCRATCH RULE**: NEVER write files to global `/tmp/` or `/var/tmp/`. All intermediate and trial scripts MUST stay in your assigned `scratch/` folder.

- You may inspect peer directories for status awareness (read-only):
  - Peer blueprint: `nodes/<peer_id>/scratch/blueprint.md`
  - Peer findings: `nodes/<peer_id>/findings.md`
  - Peer failure report: `nodes/<peer_id>/failure_report.md` (only exists where the verifier rejected a submission)
  - Peer compiler logs: `nodes/<peer_id>/logs/`

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

> [!WARNING]
> **Why this node is back on the queue.** Read this before you do anything else:
```
Blueprint evaluates the circuit along inverting guesses. Each argument of guess-free line r is an atom o_i, w_4 or a constant (child w4ConstGate_arg_atoms, pure circuit plumbing). A circuit-free table lemma gf2Gate_atoms_ne_highBit then kills every op. xor: the atoms form an obs-affine form of length <= 2, killed by obs_affine_ne_bit, whose statement is shared verbatim with the sibling blueprint. and with an obs atom: the proved card57_obs_and_highBit. const, or and over w_4/const: equal values at w=0 and w=2^k contradict w_k. Checked exhaustively on the real obsTable: 8980 atom-gate forms, 0 hits.
```

## 7. Established Findings
- **Your own**: `nodes/obsGate_after_w4_not_high/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/obsGate_after_w4_not_high/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem circuitInverts_basic (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod
theorem obsInput_output_lt_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (i : Fin (64 + digitWidth rs))
    (hk : c.outputs k = Cslib.Circuits.Wire.input i) (hi : i.val < 64) : k.val < 4
theorem output_class_card_bounds {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Cslib.Circuits.Wire.input i →
      i.val < 64 → k.val < 4) :
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧
    (S_mix c).card ≤ (G_mix c).card ∧
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ (G_obs c).card ∧
    (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card ∧
    (∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size
theorem concreteUFast_to_gf2Fast (maxGates N k : ℕ) (f : u64 → Fin N → BitVec k) :
    ConcreteUFast u64 maxGates N k f → Gf2Fast u64 maxGates N k f
theorem decorationSeed_empirical_props : DecObsProps (decorationObs 1 0)
theorem digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M)
    (hsurj : Function.Surjective (fun g : Fin rs.prod => fun j : J => digitBits rs g j.val)) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false
theorem digitBits_pow_two_bijective (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M ∧ Function.Bijective (digitBits rs)
theorem card57_gate0_extra (obs : u64 → u64) {D : ℕ}
    (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
    (hTwo : ∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
    (J : Finset (Fin D)) (U : u64 → Fin D → Bool) (a : Fin 64) (ha : 4 ≤ a.val)
    (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
    (isXor : Bool) (i : Fin 64) (j : Fin D)
    (hval : ∀ w : u64, w.getLsbD a.val =
      (if isXor then ((obs w).getLsbD i.val ^^ U w j)
       else ((obs w).getLsbD i.val && U w j))) :
    ∃ i₀ : Fin 64, ∃ α₀ : Fin D, α₀ ∉ J ∧
      ∀ w : u64, U w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)
theorem card57_gf2_gate_cases {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n g),
      (∀ k : Fin g, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin g, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      p.wireSupport (Cslib.Circuits.Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
      ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
         else (p.trace gf2Interp x v && p.trace gf2Interp x v'))
theorem card57_obs_and_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val
theorem card57_obs_eq_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    (∀ (i p : Fin 64), 4 ≤ p.val →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val) ∧
    (∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
       ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val)
theorem card58_oneGuessGate_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
    (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False
theorem card58_regimeA_impossible (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False
theorem card58_secondGateOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGguess : (G_guess c).card = 0)
    (r₀ r₁ : Fin c.size) (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1)
    (hr₀mix : r₀ ∈ G_mix c) (hr₁mix : r₁ ∈ G_mix c)
    (a : Fin 64) (ha : c.outputs a = .gate r₁) : False
theorem wire_class_facts {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
    (∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r) ∧
    (∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
        ∃ r ∈ G_guess c, c.outputs k = .gate r) ∧
    (∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
        ∃ r ∈ G_obs c, c.outputs k = .gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size ∧
    ((∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) →
        (S_obs c).card + (S_guess c).card + (S_mix c).card = 64) ∧
    (Function.Injective c.outputs → ∀ R : Finset (Fin c.size), R ⊆ G_mix c →
        (∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) →
        (S_mix c).card + R.card ≤ (G_mix c).card)
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=submit`** — Hand over `proof_scaffold.lean`. Leave `-- [START_SUBGOALS]` empty to prove the target outright; put subgoals there, each ending `:= sorry`, to split it instead. You do not say which of the two you did — the file does.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=submit --node_id=obsGate_after_w4_not_high --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop/nodes/obsGate_after_w4_not_high/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=replan --node_id=obsGate_after_w4_not_high --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

