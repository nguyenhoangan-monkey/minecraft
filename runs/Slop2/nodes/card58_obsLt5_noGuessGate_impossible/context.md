# Mathematical Context Briefing for Subgoal: `card58_obsLt5_noGuessGate_impossible`

You are the **lemma_informal_prover** and this node is in phase **`informal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `card58_obsLt5_noGuessGate_impossible`
- **Target Lean Declaration**:
```lean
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

## 3. Parent Plan & Upstream Ancestry
- **Parent Goal**: `theorem regime_card58_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard58 : (S_guess c).card = 58) : False`
- **Parent Blueprint**: If `nodes/regime_card58_impossible/scratch/blueprint.md` exists, read it for the parent's informal strategy and walkthrough.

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
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

## 7. Established Findings
- **Your own**: `nodes/card58_obsLt5_noGuessGate_impossible/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- Write your plan to `nodes/card58_obsLt5_noGuessGate_impossible/scratch/blueprint.md`. Everything downstream of you reads it there, and nothing else you produce is kept.

## 9. Subtree Ledger

*No live decomposition.*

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

**`--action=planned`** — You have written a complete, rigorous plan to `scratch/blueprint.md` — every case discharged, nothing hand-waved. The node moves to formalization and a prover works from that file.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=planned --node_id=card58_obsLt5_noGuessGate_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=refute`** — You have concrete evidence the target is FALSE — a specific witness, not a suspicion. Name the witness in `--reason`. The node moves to disproof, where the next agent must derive `False` from the target taken as an axiom.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=refute --node_id=card58_obsLt5_noGuessGate_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=failed`** — The route you planned is closed: you established that this particular approach cannot reach the target. This does NOT kill the node and it is NOT a verdict on the target — the target may well still be true, and saying so is the point. The node comes straight back to planning with your reason attached, so `--reason` must say what you ruled out and what it leaves open, in enough detail that the next planner does not walk the same route. Nothing you can do ends a node except `refute`, which needs a witness and a kernel-checked derivation of `False`.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=failed --node_id=card58_obsLt5_noGuessGate_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

