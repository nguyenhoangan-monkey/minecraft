# Informal Proof Notes: `card58_obs5_hasGuessGate_impossible`

## Core Mathematical Idea
Partition the gates of $c$ into the four disjoint classes $G_{\mathrm{const}}(c)$, $G_{\mathrm{obs}}(c)$, $G_{\mathrm{guess}}(c)$, and $G_{\mathrm{mix}}(c)$ according to whether each gate's wire support uses observation inputs ($< 64$) and/or guess inputs ($\ge 64$). Because $|S_{\mathrm{mix}}(c)| = 1$ and no input wire can have support containing both an index $< 64$ and an index $\ge 64$, the unique output in $S_{\mathrm{mix}}(c)$ must be driven by a gate in $G_{\mathrm{mix}}(c)$, so $|G_{\mathrm{mix}}(c)| \ge 1$. Combined with $|G_{\mathrm{guess}}(c)| \ge 1$ and $c.\mathrm{size} \le 3$, the 4-way gate count sum forces $|G_{\mathrm{const}}(c)| \le 1$, splitting the theorem cleanly into two completely independent regimes:

1. **Constant-gate regime (`|G_const c| = 1`, subgoal `card58_obs5_hasGuessGate_hasConst_impossible`)**:
   Forces $c.\mathrm{size} = 3$, $G_{\mathrm{obs}} = \emptyset$, and $|G_{\mathrm{const}}| = |G_{\mathrm{guess}}| = |G_{\mathrm{mix}}| = 1$. The mixed gate cannot read the constant gate (empty support would force the other input to be an earlier mixed gate), so $w_b = \mathrm{boolBin}\;\mathrm{isXor}_m\;o_i\;u$ for a guess-only wire $u$. Splitting on whether the unique guess gate $\gamma$ is an output of $S_{\mathrm{guess}}(c)$ reduces $u$ either to a wire vanishing on $2^b$ and $0..31$ (via `oneGuessGate_zero_of_output`) or to $w_m$ or $\neg w_m$ ($m \in S_{\mathrm{guess}}(c)$, so $m \ge 5, m \neq b$), all refuted by $2^b$, $\mathrm{allOnes}_{64}$, and `hobs.pair_pattern_lo`.

2. **Constant-free regime (`G_const c = ∅`, subgoal `card58_obs5_hasGuessGate_noConst_impossible`)**:
   Instantiating `hzero` with `G_const c = ∅` forces every obs-free wire to evaluate to `false` on $w = 2^b$ and on $w = \mathrm{ofNat}_{64}\;r$ ($r < 32$). The gate partition leaves $(|G_{\mathrm{obs}}|, |G_{\mathrm{mix}}|) \in \{(0,1), (1,1), (0,2)\}$, each discharged directly by evaluating at $2^b$, `hobs.pair_pattern_lo`, and `hobs.pair_pattern_hi`.

## Closed Proof of the Top-Level Reduction (`[s1]` + `[s4]`)
1. **4-way gate partition**:
   Define the four subsets of `Finset.univ : Finset (Fin c.size)`:
   - $G_{\mathrm{const}}(c) = \{r \mid \neg \mathrm{usesObs}(r) \wedge \neg \mathrm{usesGuess}(r)\}$
   - $G_{\mathrm{obs}}(c) = \{r \mid \mathrm{usesObs}(r) \wedge \neg \mathrm{usesGuess}(r)\}$
   - $G_{\mathrm{guess}}(c) = \{r \mid \neg \mathrm{usesObs}(r) \wedge \mathrm{usesGuess}(r)\}$
   - $G_{\mathrm{mix}}(c) = \{r \mid \mathrm{usesObs}(r) \wedge \mathrm{usesGuess}(r)\}$
   Pairwise disjointness follows immediately by contradiction on `usesObs` / `usesGuess`. Their union is `Finset.univ` by classical case analysis on `usesObs` and `usesGuess`. Taking cardinalities gives:
   $$|G_{\mathrm{const}}(c)| + |G_{\mathrm{obs}}(c)| + |G_{\mathrm{guess}}(c)| + |G_{\mathrm{mix}}(c)| = c.\mathrm{size}.$$

2. **Lower bound $|G_{\mathrm{mix}}(c)| \ge 1$**:
   Since $|S_{\mathrm{mix}}(c)| = 1 > 0$, there exists $b \in S_{\mathrm{mix}}(c)$. Then $c.\mathrm{outputs}\;b$ satisfies both `wireUsesObs` and `wireUsesGuess`.
   - If $c.\mathrm{outputs}\;b = \mathrm{Wire.input}\;\iota$, then $\mathrm{wireSupport}(\mathrm{Wire.input}\;\iota) = \{\iota\}$, so `wireUsesObs` implies $\iota.\mathrm{val} < 64$ while `wireUsesGuess` implies $64 \le \iota.\mathrm{val}$, a contradiction.
   - Hence $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r$ for some $r : \mathrm{Fin}\;c.\mathrm{size}$. Then $r \in G_{\mathrm{mix}}(c)$, so $|G_{\mathrm{mix}}(c)| \ge 1$.

3. **Dispatch**:
   From $|G_{\mathrm{const}}(c)| + |G_{\mathrm{obs}}(c)| + |G_{\mathrm{guess}}(c)| + |G_{\mathrm{mix}}(c)| = c.\mathrm{size} \le 3$, $|G_{\mathrm{guess}}(c)| \ge 1$, and $|G_{\mathrm{mix}}(c)| \ge 1$, integer arithmetic gives $|G_{\mathrm{const}}(c)| = 1 \vee |G_{\mathrm{const}}(c)| = 0$.
   - If $|G_{\mathrm{const}}(c)| = 1$, apply `card58_obs5_hasGuessGate_hasConst_impossible`.
   - If $|G_{\mathrm{const}}(c)| = 0$, then $G_{\mathrm{const}}(c) = \emptyset$; apply `card58_obs5_hasGuessGate_noConst_impossible` with `hGc : G_const c = ∅` and `hzero hGc`.
