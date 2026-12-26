# Findings: card57_oneGuess_nonOutput_impossible

## Established Facts (Revision 1)
1. **Minimal `DecObsProps11` footprint (strict simplification over parent sketch)**:
   - `card57_oneGuess_nonOutput_impossible` does NOT need `lin_indep`, `low_lt5`, `obsMask`, `seed64`, `obs_xor_ne_bits`, or `hnonconst`.
   - It requires **only 4 fields** of `DecObsProps11`: `pair_00_B1`, `pair_11_B1`, `pair_11_B0`, and `pair_01_B0`.
   - In particular, in the $D \le 58$ branch, $Y = \mathrm{guess}\ j_0$ ($j_0 \in J$) is killed directly on $B_0$ via `pair_11_B0 i₀ i₀` (since $w_a = w_m = 0$ on $B_0 \implies o_{i_0} = 0$ on $B_0$), avoiding `obs_xor_ne_bits` entirely.
2. **Tightness verified via adversarial toy model (`scratch/verify_oneGuess_nonOutput.py`)**:
   - Dropping ONLY `pair_01_B0` admits an explicit 3-gate inverting circuit on $D = M + 1$ with 1 non-output guess gate $\gamma = g_0 \land g_1$, $r_0 = o_5 \oplus \alpha$, $r_1 = o_6 \oplus \alpha$ (verified exhaustively on all 128 7-bit seeds).
   - Each of `pair_00_B1`, `pair_11_B1`, and `pair_11_B0` is likewise strictly necessary.
3. **Clean 3-way orthogonal decomposition**:
   - `oneGuess_nonOutput_circuit_decomp` (`s1`): pure `Gf2Circuit` structural extraction eliminating `Wire` and `Fin c.size` completely across all 3 orderings $(\gamma, r_0, r_1) \in \{(0,1,2), (1,0,2), (2,0,1)\}$.
   - `oneGuess_nonOutput_allOnes_impossible` (`s2`): pure $B_1$ forcing refutation (~45 lines, uses `pair_00_B1` and `pair_11_B1`).
   - `oneGuess_nonOutput_smallD_impossible` (`s3`): pure $D \le 58$ refutation on $T_b = B_0 \cup \{2^b\}$ (~90 lines, handles $D = 57$ and $D = 58$ uniformly across all 28 $(D, \mathrm{isXor}_\gamma, p, q, Y)$ cases and all 198 $(isXor_1, A, B)$ combinations, uses `pair_00_B1`, `pair_11_B0`, `pair_01_B0`).
4. **Source attribution**: Structural circuit decomposition pattern adapted from `Minecraft/Decoration/Example_1_0.lean` and parent blueprint `nodes/regime_card57_impossible/scratch/blueprint.md`.

## Proved directly (prover turn, no decomposition)
- Proof is in `proof_scaffold.lean`, subgoal block empty. Verified VALID, standard axioms only.
- **Divergence from blueprint**: s1/s2/s3 were not split into children; all three are realized inline.
  There was no `[CRUX]` tag; the hardest part (blueprint s3, the D <= 58 case) is discharged inline by
  two closure classes on T = B0 ∪ {2^b}: `CV` (every guess-side value is `0` or one common `V` on T,
  closed under `boolBin`) and `Atom` (`0` or some `o_i` on T). This replaces the blueprint's 28-case
  table with one closure lemma plus a 4-case final refutation (`finalA`).
- r0 reduction (AND, or both args obs) is done once via `pair_00_B1` before the regime split.
- DecObsProps11 fields used: pair_00_B1, pair_11_B1, pair_11_B0, pair_01_B0 (as predicted).
