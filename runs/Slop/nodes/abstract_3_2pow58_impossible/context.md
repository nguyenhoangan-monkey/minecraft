# Mathematical Context Briefing for Subgoal: `abstract_3_2pow58_impossible`

You are the **lemma_informal_prover** and this node is in phase **`informal`**.

## 1. Global Problem Specification
```lean
theorem abstract_3_2pow58_impossible
    (F : u64 → u64) (parity : Bool)
    (hshell : TwoAdicShell F parity)
    (hobs : CircuitObstruction F) :
    ¬ DecorationSeedTheoremFor F 3 (2 ^ 58)
```

## 2. Active Target Goal
- **Node ID**: `abstract_3_2pow58_impossible`
- **Target Lean Declaration**:
```lean
theorem abstract_3_2pow58_impossible
    (F : u64 → u64) (parity : Bool)
    (hshell : TwoAdicShell F parity)
    (hobs : CircuitObstruction F) :
    ¬ DecorationSeedTheoremFor F 3 (2 ^ 58)
```

> [!CAUTION]
> **This node is the root of the whole problem, and `--action=failed` here ends the entire run.**
>
> On any other node `failed` is cheap: the parent backtracks, tries a different split, and your findings survive to inform it. The root has no parent. Running `failed` here marks the problem itself defective, the orchestrator stops, and no proof is produced. Nothing retries after it.
>
> `failed` on the root means one thing only: **the problem statement is ill-posed or defective** -- malformed, or contradicted by its own hypotheses. None of the following is that, and none of them is a reason to use it:
> - The problem is famous, hard, or open-flavoured.
> - You searched and found no published proof, or none that a human can check by hand.
> - The known proof needs a library, solver, or tactic this environment does not have.
> - You cannot see a full decomposition yet.
> - Every previous attempt on this node failed.
>
> **Not seeing the whole proof is the normal state at the root.** It is the hardest node in the graph by construction, and there is no attempt budget in this system and no clock -- a hard root is *supposed* to be re-planned many times. So split it further instead of ruling it out: the parts you can state precisely become subgoals, and the part carrying the difficulty becomes the `[CRUX] [LEMMA]`, whose sketch is allowed to say the argument is not yet known. A crux strictly smaller than the goal is progress even while it is still hard. Write what you established and what you ruled out into `findings.md` -- every later revision of this node reads it, so a round that ends without a finished plan still moves the problem forward.

## 3. Parent Plan & Upstream Ancestry
*This is a top-level root goal.*

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 0

## 7. Established Findings
- **Your own**: `nodes/abstract_3_2pow58_impossible/findings.md` — every fact established or refuted on this node so far. Read it before you start; append to it as you learn things. It is the only thing that survives to the next attempt.
- **Others'**: `nodes/<other_id>/findings.md`, same format. Read freely; write to no directory but your own.

## 8. Plan of Record
- Write your plan to `nodes/abstract_3_2pow58_impossible/scratch/blueprint.md`. Everything downstream of you reads it there, and nothing else you produce is kept.

## 9. Subtree Ledger

*No live decomposition.*

## 10. Reusable Proved Lemmas

*Nothing proved elsewhere is in scope for this node yet.*

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=planned`** — You have written a complete, rigorous plan to `scratch/blueprint.md` — every case discharged, nothing hand-waved. The node moves to formalization and a prover works from that file.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=planned --node_id=abstract_3_2pow58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=refute`** — You have concrete evidence the target is FALSE — a specific witness, not a suspicion. Name the witness in `--reason`. The node moves to disproof, where the next agent must derive `False` from the target taken as an axiom.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=refute --node_id=abstract_3_2pow58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=failed`** — The route you planned is closed: you established that this particular approach cannot reach the target. This does NOT kill the node and it is NOT a verdict on the target — the target may well still be true, and saying so is the point. The node comes straight back to planning with your reason attached, so `--reason` must say what you ruled out and what it leaves open, in enough detail that the next planner does not walk the same route. Nothing you can do ends a node except `refute`, which needs a witness and a kernel-checked derivation of `False`.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop --action=failed --node_id=abstract_3_2pow58_impossible --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.

