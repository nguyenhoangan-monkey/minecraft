# Mathematical Context Briefing for Subgoal: `output_class_card_bounds`

You are the **lemma_proof_worker** and this node is in phase **`formal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_3_2pow58_impossible :
  ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `output_class_card_bounds`
- **Target Lean Declaration**:
```lean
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
```

> [!CAUTION]
> **Two hard rejections to avoid — both cost a full verification round trip:**
> 1. **The signature is immutable.** Your `-- [START_PROOF]` block MUST begin with the exact declaration above, character for character, followed by `:=`. Do not rename it, reorder binders, or restyle the spacing (`(n : Nat)` and `(n: Nat)` are NOT interchangeable here).
> 2. **Only these axioms are permitted:** `Classical.choice`, `Quot.sound`, `propext`. Tactics that discharge a goal by trusting the compiler instead of the kernel — `native_decide` above all — introduce other axioms and are rejected, even though they compile. So is any `axiom` you declare yourself, and any leftover `sorry`.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem obsOnly_gate_bounds (obs : u64 → u64) (hobs : DecObsProps obs)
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
      (G_const c).card = 0 ∧ (G_obs c).card = 0 ∧ (G_guess c).card = 0))`
- **Parent Blueprint**: If `nodes/obsOnly_gate_bounds/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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
```

## 4. Dynamic Peer Discovery & Role Guidelines
> [!IMPORTANT]
> **Follow the Plan of Record.** Section 8 points at the informal proof this node was planned around. Formalize that; if it is wrong, say so with `--action=replan` rather than quietly proving something else.
> **Prove directly, or decompose in the same file.** Leave `-- [START_SUBGOALS]` empty to prove the target outright. To decompose, declare intermediate subgoals there ending in `:= sorry` and link them in `-- [START_PROOF]` with no `sorry` in the glue. Before you do, write the split down in `scratch/blueprint.md` — peers and your parent read it there. Strictly avoid local helper lemma suites in `-- [START_DEFINITIONS]`.
> **DO NOT Blindly Copy Peer Implementations**: Sibling subgoals often have different mathematical properties. Do NOT copy peer tactic scripts or case structures.

**Filesystem Peeking & Workspace Isolation**:
- You own `nodes/output_class_card_bounds/` (write exclusively to your folder).
- **Scratch Directory**: `nodes/output_class_card_bounds/scratch/` (Save all temporary tests, draft scripts, and verifier inputs here).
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
Pure Finset bookkeeping plan: conjuncts 1, 2 (R = empty) and 6 come from the existing live node wire_class_facts taken verbatim as [LEMMA] s1 (DAG edge); conjunct 5 is its obs-shape clause plus hlow on Fin.castAdd D i; conjunct 3 is conjunct 5 plus the generic image-injection lemma card_le_card_of_forall_exists_eq (s2); conjunct 4 is card_filter_add_card_filter_not at threshold 4 with Fin.card_filter_val_lt. All names #check-verified, random model check of 11,909 circuits passes; blueprint at scratch/blueprint.md.
```

## 7. Established Findings
- **Your own**: `nodes/output_class_card_bounds/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- `nodes/output_class_card_bounds/scratch/blueprint.md` holds the informal proof this node is being worked against.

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
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=submit --node_id=output_class_card_bounds --code_file=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop/nodes/output_class_card_bounds/proof_scaffold.lean
```

Fill in `proof_scaffold.lean` first. You do not say what it turned out to be -- the file and the Lean kernel decide that.

**`--action=replan`** — You cannot get there from the plan of record: it is wrong, or unprovable as written, or the statement itself is defective. The node goes back to planning with your reason attached, so name the offending step or the missing hypothesis. If you believe the target is actually FALSE, say that here too — the planner routes it to disproof.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=replan --node_id=output_class_card_bounds --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

