# Findings: `decoration_seed_whitebox_proof`

## lemma_proof_worker — subagent `dd916284-0af8-4a7e-a8bb-af8971cb2d0e`, recorded `submit` (3 children)

**Mathematical Strategy.** Split on the parity of the chunk coordinates.
- **Both even.** `decorationSeed_xor_mask_toNat_mod` at `k = 1` recovers the low 6 bits of `w`. So `cand6` with `N = 2^58` inverts `decorationSeed` using wiring plus at most one constant-XOR gate.
- **At least one odd.** At `k = 0` the low 5 bits are recovered, with bit 4 flipped by `flip4 = chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0`. The other 59 bits are split into 4-element cosets `{a, a ⊕ D1, a ⊕ D2, a ⊕ D1 ⊕ D2}`. A decoder that evaluates the forward circuit twice per guess recovers every seed, provided no coset holds three seeds with the same output.
- **Pigeonhole.** Bits 5–6 of `0, D1, D2, D1 ⊕ D2` are `00, 10, 01, 11`, so any 3 elements of a coset determine `D1` and `D2`. Bits 7–63 then determine `(u1, u2)`. Each colliding triple therefore rules out at most one of the `2^114` pairs. If there are fewer than `2^114` colliding triples, some pair survives.
- **Finset of all words.** `Fintype (BitVec n)` is not available from `Minecraft.Decoration.Definition`, so `bvUniv n` is defined as the image of `BitVec.ofFin`. It comes with `mem_bvUniv` and `card_bvUniv`.

**Proposed Lemmas.**
```lean
lemma decorationSeed_forward_circuit (chunkX chunkZ : u64) :
    ∃ c : LUTCircuit 64 64,
      c.program.cost affineLUTCost ≤ 31000 ∧
      ∀ w : u64,
        bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) =
          decorationSeed w chunkX chunkZ

lemma johnSeedTheorem_of_low5_forward_coset (f : u64 → u64) (flip4 : Bool)
    (hf_low : ∀ w : u64, ∀ j : Nat, j < 5 →
      ((f w).getLsbD j ^^ (decide (j = 4) && flip4)) = w.getLsbD j)
    (hc : ∃ c : LUTCircuit 64 64,
      c.program.cost affineLUTCost ≤ 31000 ∧
      ∀ w : u64,
        bvOfFn (c.eval affineLUTInterp (fun i => w.getLsbD i.val)) = f w)
    (hu : ∃ u1 u2 : BitVec 57,
      ∀ a o : u64,
        ((rrefCoset a u1 u2).filter (fun x => f x = o)).card ≤ 2) :
    JohnSeedTheorem u64 u64 f DecorationCostClass 65536 ((2 : ℝ) ^ (58 : ℕ))

lemma decorationSeed_triple_collision_bound (chunkX chunkZ : u64)
    (hodd : chunkX.getLsbD 0 = true ∨ chunkZ.getLsbD 0 = true) :
    ∑ o ∈ bvUniv 64,
      ((bvUniv 64).filter (fun w : u64 => decorationSeed w chunkX chunkZ = o)).card.choose 3 <
      2 ^ 114
```

**Integration Plan.** The even-even branch is closed inline. In the odd branch, apply `johnSeedTheorem_of_low5_forward_coset` with `f = (decorationSeed · chunkX chunkZ)`. The hypotheses come from:
- `hf_low`: the 2-adic fact at `k = 0`;
- `hc`: `decorationSeed_forward_circuit`;
- `hu`: `decorationSeed_triple_collision_bound`, combined with the inline pigeonhole.

**Divergence.** Blueprint step `[s1]` (even-even) and the RREF pigeonhole are proved inline in `-- [START_PROOF]`. `[s2]`, `[s3]` and `[s5]` became the three children. The `[CRUX]`, `[s5]`, is carried by `decorationSeed_triple_collision_bound`.

Evidence: the inline proofs compiled when the decomposition was submitted. The Python models in `scratch/` are sampled, not exhaustive. They check the 2-evaluation coset decoder on reduced widths `n = 4–7` (10 trials each), and a full 64-bit decoder recovering 30 of 30 random seeds. Gate counts on sampled coordinates stay below 65,536.

## lemma_decomposition_reviewer — subagent `e31e5380-5c08-4563-b72e-bc68eb321c57`, recorded `approved`
- The glue uses all three children, and the inline even-even and pigeonhole proofs are sound.
- `decorationSeed_forward_circuit` and `johnSeedTheorem_of_low5_forward_coset` are sound and fit their gate budgets.
- `decorationSeed_triple_collision_bound` holds by a 52.6-bit margin under a random-map model. It isolates the white-box crux of this route, and no proof path is known for it.

## Out-of-band notes (not written by a LEAP agent)
- This file was rewritten by hand on 2026-12-23. The sections above are reconstructed from `scratch/prover_notes.md`, the scaffold and the reviewer's reason recorded in `proof_graph.json`, not from the agents' original text. The informal prover's original entry (subagent `19df252b-…`, `planned`) is not recoverable.
- The root `proof_scaffold.lean` was edited by hand and not resubmitted:
  - it imports `Minecraft.Decoration.SeedSpace` in `START_IMMUTABLE_CONTEXT`, which the graph's header does not;
  - `decorationSeed_xor_mask_mod` now calls `decorationSeed_xor_mask_toNat_mod`;
  - `notInto` became `xorConstInto true`;
  - its definitions block adds `rrefTag`, `cand6`, `recoverLow5`, `cosetBase` and `cosetDecode`. The graph records only `bvUniv`, `rrefD1`, `rrefD2` and `rrefCoset`.
- The edited scaffold compiles under `lean_verifier_tool_bin` (run without `--target_name`, so no axiom audit), with `sorry` only in the three children.
- `scratch/blueprint.md` was rewritten by hand as Revision 2, "research orientation for the current decomposed graph".
- Gate figures drifted as the children were planned. At decomposition time: forward circuit 29,812, decoder 62,685 (the reviewer cites 62,626). Child plans now: 29,932 and 63,400. Every figure is within its interface bound.
- `Minecraft/Slop.lean` now holds `decoration_seed_odd_chunk_proof`, while `problem.lean` still targets `decoration_seed_whitebox_proof`.
