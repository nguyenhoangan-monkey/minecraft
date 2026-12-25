# Mathematical Context Briefing for Subgoal: `card57_output_structure`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_3_2pow58_impossible :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `card57_output_structure`
- **Target Lean Declaration**:
```lean
theorem card57_output_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64) (hsize : c.size = 3)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGguess : (G_guess c).card = 0) :
    (∀ r : Fin c.size, ∃ x : Fin 64, 4 ≤ x.val ∧
        c.outputs x = Cslib.Circuits.Wire.gate r ∧
        wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
        wireUsesGuess c (Cslib.Circuits.Wire.gate r)) ∧
    (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧
        c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
    57 ≤ (guessInIndices c).card
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem mixed_regime_card57_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size = 3)
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGmix : (G_mix c).card = 3)
    (hGconst : (G_const c).card = 0)
    (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 0)
    (hforce : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False`
- **Parent Blueprint**: If `nodes/mixed_regime_card57_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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

theorem mixed_regime_card57_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size = 3)
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGmix : (G_mix c).card = 3)
    (hGconst : (G_const c).card = 0)
    (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 0)
    (hforce : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False :=
by
  classical
  
  choose g hg using hinv
  
  have hbit : ∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) =
        w.getLsbD k.val := by
    intro w k
    have h := congrArg (fun bv : u64 => bv.getLsbD k.val) (hg w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at h
    exact h
  
  have hobsIn : ∀ (w : u64) (i : Fin 64),
      inputWires rs (obs w) (g w) (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val := by
    intro w i
    rw [inputWires_castAdd]
    rfl
  have hguessIn : ∀ (w : u64) (j : Fin (digitWidth rs)),
      inputWires rs (obs w) (g w) (Fin.natAdd 64 j) = digitBits rs (g w) j :=
    fun w j => inputWires_natAdd _ _ _ _
  have hsupp_in : ∀ ι : Fin (64 + digitWidth rs),
      c.program.wireSupport (Cslib.Circuits.Wire.input ι) = {ι} :=
    fun ι => Cslib.Circuits.Program.wireSupport_input _ _
  
  have hsplit : ∀ ι : Fin (64 + digitWidth rs),
      (∃ i : Fin 64, ι = Fin.castAdd (digitWidth rs) i) ∨
        ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j := by
    intro ι
    by_cases h : ι.val < 64
    · exact Or.inl ⟨⟨ι.val, h⟩, Fin.ext (by simp)⟩
    · exact Or.inr ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp; omega)⟩
  
  obtain ⟨hgates, hJm, hJcard⟩ :=
    card57_output_structure c hsize hinj hobsSet hguessCard hmixCard hGguess
  have h0lt : 0 < c.size := by omega
  have h1lt : 1 < c.size := by omega
  obtain ⟨a, ha, hoa, hO₀, hG₀⟩ := hgates ⟨0, h0lt⟩
  obtain ⟨b, hb, hob, hO₁, hG₁⟩ := hgates ⟨1, h1lt⟩
  have hab : a ≠ b := by
    intro h
    subst h
    rw [hoa] at hob
    have := congrArg Fin.val (Cslib.Circuits.Wire.gate.inj hob)
    simp at this
  
  have hgv0 : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Cslib.Circuits.Wire.gate ⟨0, h0lt⟩) = w.getLsbD a.val := by
    intro w
    rw [← hoa]
    exact hbit w a
  have hgv1 : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Cslib.Circuits.Wire.gate ⟨1, h1lt⟩) = w.getLsbD b.val := by
    intro w
    rw [← hob]
    exact hbit w b
  
  have hJw : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, hmo⟩ := hJm j hj
    refine ⟨m, hm4, ?_, ?_, ?_⟩
    · rintro rfl
      rw [hoa] at hmo
      cases hmo
    · rintro rfl
      rw [hob] at hmo
      cases hmo
    · intro w
      rw [← hbit w m, hmo, Cslib.Circuits.Program.trace_input, hguessIn]
  
  have hAnd := card57_obs_and_highBit obs hobs
  obtain ⟨hOne, hTwo⟩ := card57_obs_eq_highBits obs hobs
  have hPair := card57_obs_pair_highBits obs hobs
  
  obtain ⟨i₀, α₀, hα₀, h0⟩ : ∃ i₀ : Fin 64, ∃ α₀ : Fin (digitWidth rs),
      α₀ ∉ guessInIndices c ∧
      ∀ w : u64, digitBits rs (g w) α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) := by
    rcases card57_gf2_gate_cases c.program ⟨0, h0lt⟩ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hO₀
      rw [hemp] at ht
      simp at ht
    · obtain ⟨ι, rfl⟩ : ∃ ι, v = Cslib.Circuits.Wire.input ι := by
        cases v with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hvlt k rfl) (by simp)
      obtain ⟨ι', rfl⟩ : ∃ ι', v' = Cslib.Circuits.Wire.input ι' := by
        cases v' with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hv'lt k rfl) (by simp)
      simp only [wireUsesObs, wireUsesGuess, hsupp, hsupp_in] at hO₀ hG₀
      have hval : ∀ w : u64, w.getLsbD a.val =
          (if isXor then (inputWires rs (obs w) (g w) ι ^^ inputWires rs (obs w) (g w) ι')
           else (inputWires rs (obs w) (g w) ι && inputWires rs (obs w) (g w) ι')) := by
        intro w
        rw [← hgv0 w, htr]
        simp only [Cslib.Circuits.Program.trace_input]
      have hJa : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
          ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
        intro j hj
        obtain ⟨m, hm4, hma, _, hmw⟩ := hJw j hj
        exact ⟨m, hm4, hma, hmw⟩
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases hsplit ι' with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · 
        exfalso
        obtain ⟨t, ht, hge⟩ := hG₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hge <;> omega
      · exact card57_gate0_extra obs hAnd hTwo (guessInIndices c)
          (fun w j => digitBits rs (g w) j) a ha hJa isXor i j' (fun w => by
            rw [hval w, hobsIn, hguessIn])
      · exact card57_gate0_extra obs hAnd hTwo (guessInIndices c)
          (fun w j => digitBits rs (g w) j) a ha hJa isXor i' j (fun w => by
            rw [hval w, hobsIn, hguessIn]
            cases isXor <;> simp [Bool.xor_comm, Bool.and_comm])
      · 
        exfalso
        obtain ⟨t, ht, hlt⟩ := hO₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hlt
  
  let V : u64 → Option (Fin 64 ⊕ Fin (digitWidth rs)) → Bool := fun w e =>
    e.elim (w.getLsbD a.val)
      (Sum.elim (fun i => (obs w).getLsbD i.val) (fun j => digitBits rs (g w) j))
  have desc : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < 1) →
      ∃ e : Option (Fin 64 ⊕ Fin (digitWidth rs)),
        (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v = V w e) ∧
        ((∃ t ∈ c.program.wireSupport v, t.val < 64) → e = none ∨ ∃ i, e = some (Sum.inl i)) ∧
        ((∃ t ∈ c.program.wireSupport v, 64 ≤ t.val) → e = none ∨ ∃ j, e = some (Sum.inr j)) := by
    intro v hv
    cases v with
    | gate k =>
      have hk : k = ⟨0, h0lt⟩ := Fin.ext (by have := hv k rfl; simp; omega)
      subst hk
      exact ⟨none, fun w => hgv0 w, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | input ι =>
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨some (Sum.inl i), fun w => ?_, fun _ => Or.inr ⟨i, rfl⟩, fun h => ?_⟩
        · show c.program.trace gf2Interp _ _ = (obs w).getLsbD i.val
          rw [Cslib.Circuits.Program.trace_input, hobsIn]
        · exfalso
          obtain ⟨t, ht, hge⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hge
          omega
      · refine ⟨some (Sum.inr j), fun w => ?_, fun h => ?_, fun _ => Or.inr ⟨j, rfl⟩⟩
        · show c.program.trace gf2Interp _ _ = digitBits rs (g w) j
          rw [Cslib.Circuits.Program.trace_input, hguessIn]
        · exfalso
          obtain ⟨t, ht, hlt⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hlt
  have hJb : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, _, hmb, hmw⟩ := hJw j hj
    exact ⟨m, hm4, hmb, hmw⟩
  obtain ⟨α₁, hα₁, h1⟩ : ∃ α₁ : Fin (digitWidth rs), α₁ ∉ guessInIndices c ∧
      ((∃ i₁ : Fin 64, ∀ w : u64,
          digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∀ w : u64, digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val))) := by
    rcases card57_gf2_gate_cases c.program ⟨1, h1lt⟩ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hO₁
      rw [hemp] at ht
      simp at ht
    · obtain ⟨d, hd1, hd2, hd3⟩ := desc v hvlt
      obtain ⟨d', hd1', hd2', hd3'⟩ := desc v' hv'lt
      have hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨
          (∃ i, d' = some (Sum.inl i)) := by
        obtain ⟨t, ht, hlt⟩ := hO₁
        rw [hsupp, Finset.mem_union] at ht
        rcases ht with ht | ht
        · rcases hd2 ⟨t, ht, hlt⟩ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hd2' ⟨t, ht, hlt⟩ with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
      have hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨
          (∃ j, d' = some (Sum.inr j)) := by
        obtain ⟨t, ht, hge⟩ := hG₁
        rw [hsupp, Finset.mem_union] at ht
        rcases ht with ht | ht
        · rcases hd3 ⟨t, ht, hge⟩ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hd3' ⟨t, ht, hge⟩ with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
      have hval : ∀ w : u64, w.getLsbD b.val =
          (if isXor then (V w d ^^ V w d') else (V w d && V w d')) := by
        intro w
        rw [← hgv1 w, htr, hd1, hd1']
      exact card57_gate1_extra obs hAnd hTwo (guessInIndices c)
        (fun w j => digitBits rs (g w) j) a b ha hb hab hJb V (fun _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) isXor d d' hobsUse hguessUse hval
  
  have hJ8 : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j hj
    obtain ⟨m, hm4, _, _, hmw⟩ := hJw j hj
    exact ⟨m, hm4, hmw⟩
  have hforce' : digitWidth rs ≤ 58 ∨
      ∀ w : u64, (∀ j ∈ guessInIndices c, digitBits rs (g w) j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs (g w) e = false :=
    hforce.imp id (fun h w => h (g w))
  exact card57_close obs hOne hPair hobs.not_one_B1_16 (guessInIndices c) hJcard
    (fun w j => digitBits rs (g w) j) hJ8 a b ha hb hab i₀ α₀ α₁ hα₀ hα₁ h0 h1 hforce'
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/card57_output_structure/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/card57_output_structure/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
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
Blueprint written: Part 1 is a pigeonhole (mixed outputs are gate wires since input wires have singleton support; image of S_mix under injective outputs equals the 3-gate image, child card57_mix_outputs_onto_gates), Part 2 uses that guess-using outputs lie outside S_obs={0,1,2,3}, and Part 3 is a choice-free image-cardinality chain (child card57_guess_outputs_card_le) with the guess-output classification inlined from the parent's compiling hSguess_input.
```

## 7. Established Findings
- **Your own**: `nodes/card57_output_structure/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/card57_output_structure/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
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
theorem card58_firstMixedOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hcount : (S_obs c).card + (S_mix c).card = 6)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)))
    (hsum3 : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card ≤ 3)
    (hGguess : (G_guess c).card = 0) (hGmix2 : 2 ≤ (G_mix c).card)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (r₀ : Fin c.size) (hr₀ : r₀ ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r₀ ≤ r)
    (a : Fin 64) (ha : c.outputs a = .gate r₀) : False
theorem card58_oneGuessGate_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
    (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False
theorem card58_secondGateOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGguess : (G_guess c).card = 0)
    (r₀ r₁ : Fin c.size) (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1)
    (hr₀mix : r₀ ∈ G_mix c) (hr₁mix : r₁ ∈ G_mix c)
    (a : Fin 64) (ha : c.outputs a = .gate r₁) : False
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
theorem mixed_regime_card58_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hrs : rs.prod = 2 ^ 58) (hw : digitWidth rs = 58)
    (hbij : Function.Bijective (digitBits rs))
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hguess : (S_guess c).card = 58)
    (hreg :
      (S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
        (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧
        (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨
      (S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) ∧ 2 ≤ (G_mix c).card)) :
    False
theorem card58_regimeA_impossible (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False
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
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=submit --node_id=card57_output_structure --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop/nodes/card57_output_structure/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=replan --node_id=card57_output_structure --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

