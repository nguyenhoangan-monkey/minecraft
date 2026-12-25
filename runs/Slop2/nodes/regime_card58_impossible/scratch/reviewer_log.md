# Reviewer Log: regime_card58_impossible

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] Read "Why you were called" in §2 — commit gate
- [x] [PHASE 2: READ] Read §2 target, §3 ancestry, §8 blueprint pointer (and `scratch/blueprint.md` + `findings.md` + parent blueprint), §9 child signatures + glue + statuses, §10 proved lemmas
- [x] [PHASE 3: LEMMAS] Wrote one verdict line per child under review
- [x] [PHASE 4: CHECKS] Worked every check in Section 3 (Checks 0, 0B, 1, 1B, 2, 2C, 3, 4, 5, 5B, 6, 7, 8, 9, 10)
- [x] [PHASE 5: VERDICT] state_manager_bin answered `success: true` for approved or replan

## 2. Findings
- [TRIGGER] commit gate (first decomposition attempt; §6 absent).
- [LEMMA] `card58_guessOnly_zero_on_S_guess` — well-formed, mathematically true (surjective map between finite sets of equal size $2^D$ is bijective; $G_{\mathrm{const}} = \emptyset$ forces all gates to be binary `and`/`xor`, hence zero-preserving on all obs-free wires), strictly and massively easier than the parent (completely decoupled from `DecObsProps11`, `c.size ≤ 3`, `hinj`, and mixed-gate case splits).
- [LEMMA] `card58_obs5_noGuessGate_impossible` — well-formed (all omitted parent hypotheses `hne`, `hsum`, `hmixle` are immediately derivable from `hinv`, `hinj`, and the cardinality equalities $5 + 58 + 1 = 64$), mathematically true (all 3 blocks B1–B3 checked step-by-step against `DecObsProps11`), strictly easier than the parent (eliminates $|G_{\mathrm{guess}}| \ge 1$ and low-bit $< 5$ hiding; properly carries the `[CRUX]`).
- [LEMMA] `card58_obs5_hasGuessGate_impossible` — well-formed, mathematically true (Case 3A $|G_{\mathrm{const}}| = 1$ and Case 3B $G_{\mathrm{const}} = \emptyset$ via `hzero` cover all profiles $(0,1),(1,1),(0,2)$ cleanly), strictly easier than the parent (no `sep6` / `(G_obs, G_obs)`, no `(G_mix, G_mix)`, no low-bit $< 5$ hiding, no bijection proof).
- [LEMMA] `card58_obsLt5_hasGuessGate_impossible` — well-formed, mathematically true (rigidly forces $c.\mathrm{size} = 3, |G_{\mathrm{mix}}| = 2, |G_{\mathrm{guess}}| = 1, G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, both mixed gates outputs, and discharges both $u \in S_{\mathrm{guess}}$ and $u \notin S_{\mathrm{guess}}$ via `hzero`), strictly easier than the parent.
- [LEMMA] `card58_obsLt5_noGuessGate_impossible` — well-formed, mathematically true (handles $|S_{\mathrm{obs}}| \in \{3, 4\}$, odd-weight `lin_indep` for both bits $< 5$, and the Subcase 5B syntactic-vs-semantic $(o_i, r_1)$ exception cleanly), strictly easier than the parent.
- [CHECK] Check 0 & 0B: Exact 1-to-1 fidelity to `scratch/blueprint.md` (`[s1]`–`[s6]`), `[CRUX]` explicitly carried by `card58_obs5_noGuessGate_impossible`, Section 4 has exhaustive finite verification tables and concrete checks, Section 5 documents 6 substantive adversarial attacks including a genuine counterexample when dropping `G_const c = ∅`.
- [CHECK] Check 1 & 1B: Glue sketch closes the goal cleanly via the exhaustive $2 \times 2$ partition on $(|S_{\mathrm{obs}}| = 5 \text{ vs } \le 4) \times (|G_{\mathrm{guess}}| = 0 \text{ vs } \ge 1)$. Every child is genuinely consumed; `card58_guessOnly_zero_on_S_guess` is factored out and passed as `hzero` to two distinct parallel consumers (`obs5_hasGuessGate` and `obsLt5_hasGuessGate`), avoiding duplicate proofs rather than forming a flattened chain.
- [CHECK] Check 2, 2C, 4, 5, 5B, 6, 7, 8, 9, 10: Well-balanced 5-way parallel split, no miracle lemmas, no overlap with §10 (`mixed_radix_bounds`), no recycling or unproved sibling citations, no missing hypotheses or false subgoals, no ancestor restatement, no parameter-value explosion, all constants derived, zero unnecessary abstraction.
- [VERDICT] approved — Faithful 5-child orthogonal split realizing the blueprint with complete supporting/falsification evidence and five mathematically sound, well-balanced, genuinely simpler subgoals.
