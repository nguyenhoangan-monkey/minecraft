# AGENTS.md

Read [README.md](README.md) first. [Minecraft.Xoroshiro.StateRecovery](https://github.com/nguyenhoangan-monkey/minecraft/tree/main/Minecraft/Xoroshiro/StateRecovery) is the readable edition of the proof you will be working on. Shorter or faster code is not an improvement if it makes the proof harder to follow.

Looking for work? Look at [Minecraft.Xoroshiro.StateRecovery.Statements](Minecraft/Xoroshiro/StateRecovery/Statements.lean) for the conjectures that you could proof. I suggest to work on 1a (pruned), 1b, 1d, 2b, 3a, 3b and 3c in that order. Do not work on conjectures 4 and grand conjecture yet since the boundary is unclear. Avoid 2a, because this requires an UNSAT proof. I will do it.

For 3b (finding exposed tetrahedra/triangles in xoroshiroSystem), write and run a Python script over the 768-bit rows rather than computing GF(2) spans manually.

I highly recommend reading [Minecraft.Xoroshiro.StateRecovery.LinearCarry](Minecraft/Xoroshiro/StateRecovery/LinearCarry.lean) for reference because this is written with combination of human and AI.

## Proof changes
- **Reuse library results.** Check that the Mathlib or CSLib result matches, including its
  hypotheses. Delete the duplicated proof. If the library states it differently, keep a short
  wrapper rather than converting the result at each call site.
- **Keep the mathematical steps visible.** Give repeated arguments one named lemma and use it
  throughout. Split long proofs into named, documented lemmas and move explanatory comments with the steps they describe. Don't inline a lemma just because it has one caller, or fold named
  `have` steps into a longer proof.
- **Simplify without losing results.** Remove unused declarations. Generalize a lemma when the
  proof is about as easy; update the callers and remove the old lemma. Don't drop conclusions or cut an `iff` to one direction just because current callers don't need the rest.
- **Avoid fragile or verbose tactics.** End with `simp` or another flexible tactic when later
  steps would depend on its exact output, or use `simp only` to pin the rewrites. Don't expand
  tactics into long rewrite lists or manual steps for a small speed or line-count gain. Add or
  widen a `seal` only when timing shows it is needed.

## Documentation

- Explain the mathematics in plain language: what a construction does, why a hypothesis matters, or the idea behind a non-obvious step. Explain both directions when documenting an `iff`. Don't just restate the Lean declaration or add a “used by X and Y” list. If there's nothing useful to explain, don't add a docstring.
- Check literature references against the source before adding or changing them. Give the edition you checked and the theorem number.

## Verification & Commits

- Keep each commit or change focused on one logical step (for example, proving one conjecture or adding one helper lemma). Fixing linter warnings or stale docstrings in files you already touch is fine.
- While iterating, check individual files with `lake env lean <path/to/file.lean>`. Before finishing a task, run `lake build Minecraft.Xoroshiro.StateRecovery` and confirm there are zero errors and no remaining `sorry`s.
- Summarize changes in two or three plain sentences explaining what was proved or changed and why it helps the reader. Include timings or heartbeats only when optimizing build performance, with exact before/after numbers per declaration.
