# Findings: card58_obsLt5_hasGuessGate_impossible

## Verified Mathematical Findings (Informal Phase, Revision 1)

Independent verification script: `nodes/card58_obsLt5_hasGuessGate_impossible/scratch/verify_obsLt5_hasGuessGate.py`.

1. **Direct Elementary Proof (Zero Subgoals Needed):**
   The hypotheses rigidly force $c.\mathrm{size} = 3$, $G_{\mathrm{const}}\;c = G_{\mathrm{obs}}\;c = \emptyset$, $|G_{\mathrm{guess}}\;c| = 1$, and $G_{\mathrm{mix}}\;c = \{r_0, r_1\}$ ($r_0 < r_1$) with both mixed gates being distinct outputs $a, b \in S_{\mathrm{mix}}\;c$. Note that $(S_{\mathrm{mix}}\;c).\mathrm{card} \le (G_{\mathrm{mix}}\;c).\mathrm{card}$ is proved directly from `hinj` (an input wire has singleton `wireSupport`, so it cannot use both obs and guess).

2. **Order-Independent Refutation via `hzero` and Unique Missing Low Bit $u$:**
   Isolating the unique $u \in \{0,1,2,3,4\} \setminus S_{\mathrm{obs}}\;c$ splits into $u \in S_{\mathrm{guess}}\;c$ (refuted at $r_0$ via $2^a$, `low5`, and `pair_pattern_lo`) and $u \notin S_{\mathrm{guess}}\;c$ (refuted at $r_0$ if $a \ge 5$, or at $r_1$ outputting $w_b$ with $b \ge 5$ if $a = u < 5$, using `low5` to rewrite $\mathrm{Wire.gate}\;r_0$ semantically to $o_u$ and discharging all wire pairs by $2^b$, `pair_pattern_lo`, and `pair_pattern_hi`). Works uniformly for all 3 orderings of $(\gamma, r_0, r_1)$.
