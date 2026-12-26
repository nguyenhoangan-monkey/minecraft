# Mathematical Context Briefing for Subgoal: `regime_card56_impossible`

You are the **lemma_informal_prover** and this node is in phase **`informal`**.

## 1. Global Problem Specification
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `regime_card56_impossible`
- **Target Lean Declaration**:
```lean
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h56 : (S_guess c).card = 56) : False
```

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
  obtain ⟨rs, hrs, c, hsize, heval⟩ := concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  have hprod_le : rs.prod ≤ 2 ^ 58 := by omega
  have hinv : CircuitInverts (decorationObs 1 1) rs c := fun w => by
    refine ⟨(R.witness w).cast hrs.symm, ?_⟩
    rw [heval]
    have hcast : ((R.witness w).cast hrs.symm).cast hrs = R.witness w := by ext; rfl
    rw [hcast]
    exact R.complete w
  have hobs : DecObsProps11 (decorationObs 1 1) := decorationSeed_1_1_empirical_props
  obtain ⟨hinj, hnonconst, hcap, hobsSub, hcase⟩ :=
    obs_only_regime_bounds hobs hprod_le hsize hinv
  rcases hcase with h58 | h57 | h56
  · exact regime_card58_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h58
  · exact regime_card57_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h57
  · exact regime_card56_impossible hobs hprod_le hsize hinv hinj hnonconst hcap hobsSub h56
```

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

## 7. Established Findings
- **Your own**: `nodes/regime_card56_impossible/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- Write your plan to `nodes/regime_card56_impossible/scratch/blueprint.md`. Everything downstream of you reads it there, and nothing else you produce is kept.

## 9. Subtree Ledger

*No live decomposition.*

## 10. Reusable Proved Lemmas

*Nothing proved elsewhere is in scope for this node yet.*

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=planned`** — You have written a complete, rigorous plan to `scratch/blueprint.md` — every case discharged, nothing hand-waved. The node moves to formalization and a prover works from that file.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=planned --node_id=regime_card56_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=refute`** — You have concrete evidence the target is FALSE — a specific witness, not a suspicion. Name the witness in `--reason`. The node moves to disproof, where the next agent must derive `False` from the target taken as an axiom.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=refute --node_id=regime_card56_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=failed`** — The route you planned is closed: you established that this particular approach cannot reach the target. This does NOT kill the node and it is NOT a verdict on the target — the target may well still be true, and saying so is the point. The node comes straight back to planning with your reason attached, so `--reason` must say what you ruled out and what it leaves open, in enough detail that the next planner does not walk the same route. Nothing you can do ends a node except `refute`, which needs a witness and a kernel-checked derivation of `False`.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2 --action=failed --node_id=regime_card56_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

