# Mathematical Context Briefing for Subgoal: `decoration_seed_odd_chunk_proof`

You are the **lemma_decomposition_reviewer** and this node is in phase **`review`**.

## 2. Active Target Goal
- **Node ID**: `decoration_seed_odd_chunk_proof`
- **Target Lean Declaration**:
```lean
theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ))
```

> [!IMPORTANT]
> **Why you were called: a prover just submitted this decomposition.** Nothing has been built on it — the children are held and none of them has run. Retiring it costs one planning pass and nothing else, so be demanding.

## 3. Parent Plan & Upstream Ancestry
*This is a top-level root goal.*

## 5. Prior Attempt Diagnostics & History
- **Proof Attempts**: 0
- **Decomposition Attempts**: 1

## 8. Plan of Record
- `nodes/decoration_seed_odd_chunk_proof/scratch/blueprint.md` is the current plan: parent reductions closed, two remaining children.
- `nodes/decoration_seed_odd_chunk_proof/findings.md` is the short research brief.
- `nodes/decoration_seed_odd_chunk_proof/proof_scaffold.lean` is the live Lean glue.

## 9. Subtree Ledger

The live decomposition of this node: these statements were accepted as sufficient to close the target above.

```lean
theorem mixed_parity_high59_unranker (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    High59Unranker chunkX chunkZ 4094
theorem odd_odd_high59_unranker (chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    High59Unranker chunkX chunkZ 4096
```

The parent proof is already written in `proof_scaffold.lean`. After the mask, lifting, and even-even lemmas, it splits on the two low bits:

```lean
  intro chunkX chunkZ
  obtain ⟨hmask, hbit4, hdivX, hdivZ⟩ := hmask_spec chunkX chunkZ
  cases hx0 : chunkX.getLsbD 0 <;> cases hz0 : chunkZ.getLsbD 0
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact heven_even chunkX chunkZ (hdivX hx0) (hdivZ hz0)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact mixed_parity_high59_unranker chunkX chunkZ (by rw [hx0, hz0]; rfl)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact mixed_parity_high59_unranker chunkX chunkZ (by rw [hx0, hz0]; rfl)
  · apply hlift chunkX chunkZ hmask
    rw [hbit4, hx0, hz0]
    exact odd_odd_high59_unranker chunkX chunkZ hx0 hz0
```

| Child | Status | Findings |
|---|---|---|
| `mixed_parity_high59_unranker` | formal_statement | parent `findings.md` until a child brief exists |
| `odd_odd_high59_unranker` | formal_statement | parent `findings.md` until a child brief exists |

## 10. Reusable Proved Lemmas

*Nothing proved elsewhere is in scope for this node yet.*

## How To Submit

Exactly one of these ends your turn. Every path below is absolute, so it does not matter what directory you run from. Anything else you do here is not recorded.

**`--action=approved`** — The decomposition is sound: the children close the target, none of them restates an ancestor, and each is a genuinely easier problem. They are dispatched.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop4096 --action=approved --node_id=decoration_seed_odd_chunk_proof --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

**`--action=replan`** — The decomposition is unsound, circular, or has drifted from the plan. The branch is retired and the node re-plans from scratch. This throws away work its author believed in, so say exactly what is wrong.

```
timeout 900s state_manager_bin --root_dir=/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop4096 --action=replan --node_id=decoration_seed_odd_chunk_proof --reason="<one or two full sentences>"
```

No file is read, so the reason is the only thing the next agent inherits. A one-word reason is treated as no reason and the command is refused.

There is no default and no other action: pick the one that describes what happened. You are done when a command answers `succeeded` -- that, and only that, releases your claim. If it answers `failed`, nothing was recorded, you still hold the node, and the message says what to fix. **Do not end your turn while you still hold the node:** a claim never expires on its own, and only the orchestrator can free it.
