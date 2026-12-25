# Mathematical Context Briefing for Subgoal: `mixed_regime_card58_impossible`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `mixed_regime_card58_impossible`
- **Target Lean Declaration**:
```lean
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
```

> [!IMPORTANT]
> **Why you were called: a prover just submitted this decomposition.** Nothing has been built on it — the children are held and none of them has run. Retiring it costs one planning pass and nothing else, so be demanding.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem decoration_seed_3_2pow58_impossible :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)`
- **Parent Blueprint**: If `nodes/decoration_seed_3_2pow58_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

## 8. Plan of Record
- `nodes/mixed_regime_card58_impossible/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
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
theorem card58_regimeA_impossible (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False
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
```

Combined into the target by this sketch:

```lean
by
  obtain ⟨-, -, -, hsum, hout, hcnt⟩ := wire_class_facts c
  have hcount64 := hout hnonconst
  have hguessD : (S_guess c).card = digitWidth rs := by rw [hguess, hw]
  have hcount : (S_obs c).card + (S_mix c).card = 6 := by omega
  
  have hmixle : (S_mix c).card ≤ (G_mix c).card := by
    have h0 := hcnt hinj ∅ (Finset.empty_subset _) (by simp)
    simpa using h0
  rcases hreg with ⟨hobsSet, -, hGobs, hGguess, hGmix, hSmix⟩ | ⟨hobsSub, hGmix2⟩
  · exact card58_regimeA_impossible obs hobs rs c hinv hinj hguessD hobsSet hGobs hGguess
      hGmix hSmix
  · have h4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
    have hobs4 : (S_obs c).card ≤ 4 := by
      have := Finset.card_le_card hobsSub
      omega
    
    have hobsEq : (S_obs c).card = 4 → S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) := by
      intro h
      exact Finset.eq_of_subset_of_card_le hobsSub (by omega)
    by_cases hG : (G_guess c).card = 0
    · have hne : (G_mix c).Nonempty := Finset.card_pos.mp (by omega)
      have hr₀ : (G_mix c).min' hne ∈ G_mix c := Finset.min'_mem _ _
      have hmin : ∀ r ∈ G_mix c, (G_mix c).min' hne ≤ r := fun r hr => Finset.min'_le _ r hr
      by_cases hout0 : ∃ a, c.outputs a = .gate ((G_mix c).min' hne)
      · 
        obtain ⟨a, ha⟩ := hout0
        exact card58_firstMixedOutput_impossible obs hobs rs c hinv hinj hguessD hcount hobsSub
          (by omega) hG hGmix2 hmixle _ hr₀ hmin a ha
      · 
        push_neg at hout0
        have h1 := hcnt hinj {(G_mix c).min' hne} (by simpa using hr₀) (by simpa using hout0)
        rw [Finset.card_singleton] at h1
        have hGmix3 : (G_mix c).card = 3 := by omega
        have hsize3 : c.size = 3 := by omega
        have hobsSet := hobsEq (by omega)
        have huniv : G_mix c = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hGmix3, Fintype.card_fin, hsize3])
        have hr₀val : ((G_mix c).min' hne).val = 0 := by
          have hle := hmin ⟨0, by omega⟩ (by rw [huniv]; exact Finset.mem_univ _)
          have hle' : ((G_mix c).min' hne).val ≤ 0 := hle
          omega
        have hz1 : (⟨1, by omega⟩ : Fin c.size) ∈ G_mix c := by
          rw [huniv]; exact Finset.mem_univ _
        have hz1out : ∃ a, c.outputs a = .gate (⟨1, by omega⟩ : Fin c.size) := by
          by_contra hno
          push_neg at hno
          have hne01 : (G_mix c).min' hne ≠ (⟨1, by omega⟩ : Fin c.size) := by
            intro h
            have := congrArg Fin.val h
            simp only at this
            omega
          have h2 := hcnt hinj {(G_mix c).min' hne, (⟨1, by omega⟩ : Fin c.size)}
            (by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr
              · exact hr₀
              · rw [Finset.mem_singleton.mp hr]; exact hz1)
            (by
              intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hr
              · exact hout0
              · rw [Finset.mem_singleton.mp hr]; exact hno)
          rw [Finset.card_pair hne01] at h2
          omega
        obtain ⟨a, ha⟩ := hz1out
        exact card58_secondGateOutput_impossible obs hobs rs c hinv hinj hguessD hobsSet hG
          _ _ hr₀val rfl hr₀ hz1 a ha
    · 
      have hGg1 : (G_guess c).card = 1 := by omega
      have hGm2 : (G_mix c).card = 2 := by omega
      have hGc0 : (G_const c).card = 0 := by omega
      have hGo0 : (G_obs c).card = 0 := by omega
      have hSobs4 : (S_obs c).card = 4 := by omega
      have hobsSet := hobsEq hSobs4
      have hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r := by
        intro r hr
        by_contra hno
        push_neg at hno
        have h1 := hcnt hinj {r} (by simpa using hr) (by simpa using hno)
        rw [Finset.card_singleton] at h1
        omega
      exact card58_oneGuessGate_impossible obs hobs rs c hinv hinj hguessD hobsSet hGc0 hGo0
        hGg1 hGm2 hhit
```

| Child | Status | Findings |
|---|---|---|
| `wire_class_facts` | formal_statement | `nodes/wire_class_facts/findings.md` |
| `card58_regimeA_impossible` | formal_statement | `nodes/card58_regimeA_impossible/findings.md` |
| `card58_firstMixedOutput_impossible` | formal_statement | `nodes/card58_firstMixedOutput_impossible/findings.md` |
| `card58_oneGuessGate_impossible` | formal_statement | `nodes/card58_oneGuessGate_impossible/findings.md` |
| `card58_secondGateOutput_impossible` | formal_statement | `nodes/card58_secondGateOutput_impossible/findings.md` |

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem concreteUFast_to_gf2Fast (maxGates N k : ℕ) (f : u64 → Fin N → BitVec k) :
    ConcreteUFast u64 maxGates N k f → Gf2Fast u64 maxGates N k f
theorem digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M)
    (hsurj : Function.Surjective (fun g : Fin rs.prod => fun j : J => digitBits rs g j.val)) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false
theorem digitBits_pow_two_bijective (rs : List ℕ) (M : ℕ) (h : rs.prod = 2 ^ M) :
    digitWidth rs = M ∧ Function.Bijective (digitBits rs)
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=approved --node_id=mixed_regime_card58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=replan --node_id=mixed_regime_card58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

