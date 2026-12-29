# AGENTS.md

Read [README.md](README.md) first, then read [Minecraft.Decoration.SeedSpace](Minecraft/Decoration/SeedSpace.lean) before making changes. Active proof work is focused on [Minecraft.Decoration](Minecraft/Decoration). Shorter or faster code is not an improvement if it makes the proof harder to follow.

For style reference on how human- and AI-authored proofs are written in this repository, read [Minecraft.Xoroshiro.LinearAlgebra](Minecraft/Xoroshiro/LinearAlgebra.lean).

## Proof changes
- **Reuse library results.** Check that the Mathlib or CSLib result matches, including its
  hypotheses. Delete the duplicated proof. If the library states it differently, keep a short
  wrapper rather than converting the result at each call site.
- **Keep the mathematical steps visible.** Give repeated arguments one named lemma and use it
  throughout. Split long proofs into named, documented lemmas and move explanatory comments with the steps they describe. Don't inline a lemma just because it has one caller, or fold named
  `have` steps into a longer proof.
- **Simplify without losing results.** Remove unused declarations. Generalize a lemma when the
  proof is about as easy; update the callers and remove the old lemma. Before merging or inlining,
  grep all callers: don't generalize two lemmas if it forces most call sites to pass dummy arguments
  for a single outlier (keep the common lemma and inline the outlier), and don't inline multi-caller
  helpers. Don't drop conclusions or cut an `iff` to one direction just because current callers don't need the rest.
- **Merge redundant sequential inductions and wrappers.** When two lemmas induct over the same list or trace (such as `some`-vs-`inBounds` pairs or a step spec and its rank/codimension corollary), merge them into one induction. Avoid tuple-returning helper `def`s or `foldl`+accumulator lemmas when direct structural recursion produces a cleaner proof without `.1` projections or glue rewrites, and prefer explicit `List`-indexed trace predicates (`ValidCarryTrace`) over `Prop`-only reachability plus reification.
- **Avoid fragile or verbose tactics.** End with `simp` or another flexible tactic when later
  steps would depend on its exact output, or use `simp only` to pin the rewrites. Don't expand
  tactics into long rewrite lists or manual steps for a small speed or line-count gain. Prefer
  `simp only`/`rw` over bare `simp` when matching `BitVec.getLsbD` lemmas or hypotheses (since
  `BitVec.getLsbD_eq_getElem` / `BitVec.getLsbD_twoPow` fire first). For Boolean tautologies over
  open terms, bind a closed local `have h : ∀ ... : Bool, ... := by decide` instead of calling
  `decide` directly. Add or widen a `seal` only when timing shows it is needed.
- **Algebraic reduction before `bv_decide` on 64-bit arithmetic.** Never bit-blast raw 64-bit multiplications (e.g. `mix64`) directly into `bv_decide`; cancel constants and xorshift inverses algebraically first, then call `bv_decide` on the simplified bitvector goal.
- **Keep `public` surfaces minimal and avoid unnecessary `Decidable`.** Only mark declarations `public` when required by external callers or `@[expose]` signatures, avoid blanket `@[expose] public section` over internal proof plumbing, and prefer `Bool` / `BEq` (or local `classical` in `noncomputable` / `Prop` contexts) over manual `Decidable` instances or `[DecidableEq]` parameters.
- **Lean `v4.37.0-rc2` gotchas.** Mark any `Module.finrank` helper `noncomputable`; `dsimp only` dimension abbreviations before `Submodule.finrank_*` rewrites; bind `have hstep : f (x :: xs) = ...` before rewriting inside `Module.finrank ↥(...)`; bind `have hx : x ∈ S := h ▸ Finset.mem_univ x` before calling `Finset.mem_filter.mp hx`; use `simp [..., hx]` instead of deprecated `if_pos`/`if_neg`; and keep `private` definitions out of `public` signatures under `module`.

## Documentation

- Explain the mathematics in plain language: what a construction does, why a hypothesis matters, or the idea behind a non-obvious step. Explain both directions when documenting an `iff`. Don't just restate the Lean declaration or add a “used by X and Y” list. If there's nothing useful to explain, don't add a docstring.
- Check literature references against the source before adding or changing them. Give the edition you checked and the theorem number.

## Verification & Commits

- Keep each commit or change focused on one logical step (for example, proving one conjecture or adding one helper lemma). Fixing linter warnings or stale docstrings in files you already touch is fine.
- While iterating, probe tactic states with `LEAP-CLI` (`state_manager_bin`) when available, and before finishing a task run `lake build` to confirm there are zero errors and no unintended remaining `sorry`s.
- Summarize changes in two or three plain sentences explaining what was proved or changed and why it helps the reader. Include timings or heartbeats only when optimizing build performance, with exact before/after numbers per declaration.
