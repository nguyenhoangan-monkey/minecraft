# Mathematical Context Briefing for Subgoal: `regime_card58_impossible`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `regime_card58_impossible`
- **Target Lean Declaration**:
```lean
theorem regime_card58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard58 : (S_guess c).card = 58) : False
```

> [!IMPORTANT]
> **Why you were called: this decomposition was approved before, and the branch under it has been re-planning itself since without closing anything — 4.0 planning attempts on its worst child branch, where a healthy branch is 1.** Work already exists below it. Retiring it now orphans that work, so default to `--action=approved` unless the split is actually wrong. Slowness is not wrongness; a hard problem taking a long time is the system working.

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)`
- **Parent Blueprint**: If `nodes/decoration_seed_1_1_3_2pow58_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

> [!WARNING]
> **Why this node is back on the queue.** Read this before you do anything else:
```
Approved: exact 1-to-1 realization of scratch/blueprint.md with thorough supporting calculations and adversarial checks (Sections 4-5). All five children are mathematically sound, well-typed without missing hypotheses, strictly easier than the parent, well-balanced, and genuinely consumed by the glue sketch (the shared zero-preservation bijection feeds both |G_guess|>=1 regimes via hzero while the four disjoint (|S_obs|=5 vs <=4) x (|G_guess|=0 vs >=1) subregimes cleanly isolate the crux in card58_obs5_noGuessGate_impossible).
```

## 8. Plan of Record
- `nodes/regime_card58_impossible/scratch/blueprint.md` holds the informal proof this node is being worked against.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem card58_guessOnly_zero_on_S_guess {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hinv : CircuitInverts obs rs c)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hGc : G_const c = ∅)
    (w : u64) (g : Fin rs.prod)
    (hg : BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w)
    (hwz : ∀ k ∈ S_guess c, w.getLsbD k.val = false) :
    (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
    (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      ¬ wireUsesObs c v →
      c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)
theorem card58_obs5_noGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 1)
    (hGg : (G_guess c).card = 0) : False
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
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)) : False
theorem card58_obsLt5_hasGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobsCard : (S_obs c).card = 4)
    (hmixCard : (S_mix c).card = 2)
    (hGg : 1 ≤ (G_guess c).card)
    (hzero : G_const c = ∅ →
      ∀ (w : u64) (g : Fin rs.prod),
        BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w →
        (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
        (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
        (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          ¬ wireUsesObs c v →
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)) : False
theorem card58_obsLt5_noGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobsMix : (S_obs c).card + (S_mix c).card = 6)
    (hmixGe2 : 2 ≤ (S_mix c).card)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hGg : (G_guess c).card = 0) : False
```

Combined into the target by this sketch:

```lean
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
```

| Child | Status | Findings |
|---|---|---|
| `card58_guessOnly_zero_on_S_guess` | processing | `nodes/card58_guessOnly_zero_on_S_guess/findings.md` |
| `card58_obs5_noGuessGate_impossible` | processing | `nodes/card58_obs5_noGuessGate_impossible/findings.md` |
| `card58_obs5_hasGuessGate_impossible` | formal_statement | `nodes/card58_obs5_hasGuessGate_impossible/findings.md` |
| `card58_obsLt5_hasGuessGate_impossible` | formal_statement | `nodes/card58_obsLt5_hasGuessGate_impossible/findings.md` |
| `card58_obsLt5_noGuessGate_impossible` | formal_statement | `nodes/card58_obsLt5_noGuessGate_impossible/findings.md` |

## 10. Reusable Proved Lemmas

Already proved and callable as black-box signatures. Use them rather than re-proving or re-deriving:

```lean
theorem mixed_radix_bounds (rs : List ℕ) :
    (∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧
    (∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
```

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=approved --node_id=regime_card58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=replan --node_id=regime_card58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

