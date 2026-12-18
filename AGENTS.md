# AGENTS.md

Read [README.md](README.md) first, then [Minecraft.Decoration.SeedSpace](Minecraft/Decoration/SeedSpace.lean). Active proof work lives in [Minecraft.Decoration](Minecraft/Decoration) (including [Minecraft/Decoration/Conjectures.lean](Minecraft/Decoration/Conjectures.lean) and single-`sorry` problem files), separate from `Minecraft.Xoroshiro`. For repository proof style, read [Minecraft.Xoroshiro.StateRecovery.LinearCarry](Minecraft/Xoroshiro/StateRecovery/LinearCarry.lean).

Shorter or faster code is not an improvement if it makes the proof harder to follow.

The decoration rectangle-bound run is [runs/SplitStateApproxRankBarrier](runs/SplitStateApproxRankBarrier): `problem.lean` is the working statement, `orchestrator_log.md` is the dispatch log, and each `nodes/<id>/context.md` is that node's briefing. `higherBit_rowEnergy` and `bottomBit_rowEnergy` stay idle until explicitly resumed. Provers use [.claude/skills/lemma-mathlib-search](.claude/skills/lemma-mathlib-search/SKILL.md) and [.claude/skills/lemma-mathlib-tactics](.claude/skills/lemma-mathlib-tactics/SKILL.md). A stalled rectangle bound is checked with [.claude/skills/decoration-rectangle-counterexample](.claude/skills/decoration-rectangle-counterexample/SKILL.md) before any Lean disproof. Role prompts are in [.claude/agents](.claude/agents) (`orchestrator-lemma`, `lemma-informal-prover`, `lemma-proof-worker`, `lemma-decomposition-reviewer`, `lemma-proof-verifier`).

## Proof Style

- **Reuse library results.** Check whether Mathlib or CSLib already has the result (including hypotheses) and delete duplicated proofs. If the library signature differs, keep a short wrapper instead of converting at every call site.
- **Keep mathematical steps visible.** Give repeated arguments one named lemma and reuse it. Split long proofs into named, documented lemmas and move explanatory comments with them. Do not inline a lemma just because it has one caller, and do not fold named `have` steps into a monolithic proof.
- **Simplify without losing results.** Remove unused declarations. Generalize a lemma when the proof is equally simple, update callers, and delete the old version. Never drop conclusions or weaken an `iff` to one direction just because current callers only use half of it.
- **Merge redundant inductions and wrappers.** Combine sequential inductions over the same list or trace (e.g. step spec + rank/codimension corollary) into one induction. Prefer direct structural recursion over tuple-returning helpers or `foldl`+accumulator plumbing, and prefer explicit `List`-indexed trace predicates (`ValidCarryTrace`) over `Prop`-only reachability plus reification.
- **Avoid fragile or verbose tactics.** End with `simp` only when nothing downstream depends on its output; otherwise pin rewrites with `simp only`. Do not expand clean tactics into long manual rewrite chains for marginal speed or line-count gains. Add or widen `seal` only when profiling shows it is needed.
- **Reduce 64-bit arithmetic before `bv_decide`.** Never bit-blast raw 64-bit multiplications (e.g. `mix64`) directly into `bv_decide`. Cancel constants and xorshift inverses algebraically first, then call `bv_decide` on the simplified bitvector goal.
- **Keep `public` surfaces minimal and avoid unnecessary `Decidable`.** Mark declarations `public` only when required by external callers or `@[expose]` signatures; avoid blanket `@[expose] public section` over internal plumbing. Prefer `Bool` / `BEq` (or local `classical` in `noncomputable` / `Prop` contexts) over manual `Decidable` instances or `[DecidableEq]` parameters.
- **Lean `v4.37.0-rc2` gotchas.**
  - Mark `Module.finrank` helpers `noncomputable`.
  - `dsimp only` dimension abbreviations before `Submodule.finrank_*` rewrites, and bind `have hstep : f (x :: xs) = ...` before rewriting inside `Module.finrank ↥(...)`.
  - Use `simp [..., hx]` instead of deprecated `if_pos` / `if_neg`.
  - Keep `private` definitions out of `public` signatures under `module`.
  
## Documentation

- Explain the mathematics in plain language: what a construction does, why a hypothesis matters, or the idea behind a non-obvious step. Document both directions of an `iff`. Do not restate the Lean signature or add "used by X" lists. Omit docstrings when there is nothing useful to add.
- Verify literature references against the source before adding or editing them, citing the edition and theorem number.

## Verification & Commits

- Keep each commit focused on one logical step (one proved conjecture or helper lemma; fixing linter warnings or stale docstrings in touched files is fine).
- Use `LEAP-CLI` (`state_manager_bin`) on single-`sorry`, non-`module` problem files while iterating, then integrate proved results back into the repo and run `lake build` to confirm zero errors and no unintended `sorry`s.
- Summarize changes in two or three plain sentences explaining what was proved or changed and why it helps the reader. Include timings or heartbeats only for performance work, with exact before/after numbers per declaration.