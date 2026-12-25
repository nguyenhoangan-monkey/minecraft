# Blueprint: card58_obs5_hasGuessGate_impossible
Revision: 1

## 1. Statement

**Target Lean declaration:**
```lean
theorem card58_obs5_hasGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hmixCard : (S_mix c).card = 1)
    (hGg : 1 ≤ (G_guess c).card)
    (hzero : G_const c = ∅ →
      ∀ (w : u64) (g : Fin rs.prod),
        BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w →
        (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
        (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
        (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          ¬ wireUsesObs c v →
          c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)) : False
```

**Plain mathematical statement:**
Let $\mathrm{obs} : \{0,1\}^{64} \to \{0,1\}^{64}$ satisfy `DecObsProps11 obs` (in fact, only `pair_pattern_lo` and `pair_pattern_hi` are needed here), $rs$ be a mixed-radix base list with $\mathrm{digitWidth}\;rs = 58$, and $c$ be a GF(2) circuit of size $\le 3$ inverting $\mathrm{obs}$ over $rs$ with injective outputs, $|S_{\mathrm{guess}}\;c| = 58$, $S_{\mathrm{obs}}\;c = \{0,1,2,3,4\}$, $|S_{\mathrm{mix}}\;c| = 1$, and $|G_{\mathrm{guess}}\;c| \ge 1$. Assume also the equal-cardinality zero-preservation property `hzero`: whenever $G_{\mathrm{const}}\;c = \emptyset$, clearing all bits of $S_{\mathrm{guess}}\;c$ in a seed $w$ forces every guess digit and every obs-free wire to evaluate to `false`. Then we derive a contradiction (`False`). This matches §2 verbatim.

**Calibration:**
This is a self-contained concrete GF(2) circuit elimination subregime, comparable to a single branch of `mixed_regime_card58_impossible` in `Minecraft/Decoration/Example_1_0.lean` and strictly easier than its sibling `card58_obs5_noGuessGate_impossible` (no `lin_indep`, no `sep6`, no `(G_obs, G_obs)` or `(G_mix, G_mix)` cones). Because $|G_{\mathrm{const}}| + |G_{\mathrm{obs}}| + |G_{\mathrm{guess}}| + |G_{\mathrm{mix}}| = c.\mathrm{size} \le 3$ with $|G_{\mathrm{guess}}| \ge 1$ and $|G_{\mathrm{mix}}| \ge 1$, the gate count forces $|G_{\mathrm{const}}| \in \{0, 1\}$, splitting the proof cleanly into **two mutually independent `[LEMMA]` subgoals** (one for $|G_{\mathrm{const}}| = 1$, one for $G_{\mathrm{const}} = \emptyset$) plus a short `[ELEM]` gate-partition dispatcher.

## 2. Strategy

From $|S_{\mathrm{mix}}\;c| = 1$ we obtain a unique mixed output bit $b \ge 5$ driven by a mixed gate $r_{\mathrm{out}} \in G_{\mathrm{mix}}\;c$, so $|G_{\mathrm{mix}}\;c| \ge 1$. Together with $|G_{\mathrm{guess}}\;c| \ge 1$ and the 4-way gate partition $|G_{\mathrm{const}}| + |G_{\mathrm{obs}}| + |G_{\mathrm{guess}}| + |G_{\mathrm{mix}}| = c.\mathrm{size} \le 3$, we have $|G_{\mathrm{const}}\;c| \le 1$, which cleanly separates two completely different mechanisms (the difficulty is distributed across the two cases, so neither carries `[CRUX]`):
1. **Constant-gate case (`|G_const c| = 1`, `[s2]`):** Forces $c.\mathrm{size} = 3$, $G_{\mathrm{const}} = \{\kappa\}$, $G_{\mathrm{guess}} = \{\gamma\}$, $G_{\mathrm{mix}} = \{r_{\mathrm{out}}\}$, and $G_{\mathrm{obs}} = \emptyset$. Gate $r_{\mathrm{out}}$ cannot read $\kappa$, so $w_b = \mathrm{boolBin}\;\mathrm{isXor}_m\;o_i\;u(w)$ for a guess-only wire $u$. Splitting on whether $\gamma$ is an output of $S_{\mathrm{guess}}\;c$ reduces $u(w)$ either to a wire vanishing on $2^b$ and $0..31$ (via `oneGuessGate_zero_of_output` from `Minecraft/Decoration/Example_1_0.lean:2914`) or to $w_m$ or $\neg w_m$ ($m \ge 5, m \neq b$), all refuted by testing $2^b$, $\mathrm{allOnes}_{64}$, and `pair_pattern_lo`.
2. **Constant-free case (`G_const c = ∅`, `[s3]`):** Applying `hzero rfl` immediately forces every obs-free wire to evaluate to `false` on $w = 2^b$ and on all $w = \mathrm{ofNat}_{64}\;r$ ($r < 32$). The remaining gate profiles $(|G_{\mathrm{obs}}|, |G_{\mathrm{mix}}|) \in \{(0,1), (1,1), (0,2)\}$ are each discharged directly by testing $2^b$, `pair_pattern_lo`, and `pair_pattern_hi`.

Adapted from parent blueprint `nodes/regime_card58_impossible/scratch/blueprint.md` (Revision 1, `[s3]`) and `Minecraft/Decoration/Example_1_0.lean` (`oneGuessGate_zero_of_output`, line 2914).

## 3. Proof

### Shared Local Observation Helpers (used inside `[s2]` and `[s3]`)

From `hobs : DecObsProps11 obs`, we use only `hobs.pair_pattern_lo` and `hobs.pair_pattern_hi`:
- **(H0-lo) `obs_single_ne_const_lo`:** For any $i \in \mathrm{Fin}\,64$ and $v \in \mathrm{Bool}$, let $j := \text{if } i = 0 \text{ then } 1 \text{ else } 0$ ($j \neq i$). Then `hobs.pair_pattern_lo i j (!v) false` gives $r \in \mathrm{Fin}\,32$ with $(\mathrm{obs}(\mathrm{ofNat}_{64}\;r))_i = \neg v$, while $(\mathrm{ofNat}_{64}\;r)_k = \mathrm{false}$ for all $k \ge 5$.
- **(H0-hi) `obs_single_ne_const_hi`:** With the same $j \neq i$, `hobs.pair_pattern_hi i j (!v) false` gives $r \in \mathrm{Fin}\,32$ with $(\mathrm{obs}(\mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r))_i = \neg v$, while $(\mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r)_k = \mathrm{true}$ for all $k \ge 5$.
- **(H5-alg) `obs_bin_zeroOnLow_ne_highBit`:** For any $b, i \in \mathrm{Fin}\,64$ with $b \ge 5$, $\mathrm{isXor} : \mathrm{Bool}$, and $U : \mathrm{u64} \to \mathrm{Bool}$ such that $U(2^b) = \mathrm{false}$ and $\forall r : \mathrm{Fin}\,32,\; U(\mathrm{ofNat}_{64}\;r) = \mathrm{false}$, we have $\neg \forall w,\; w_b = \mathrm{boolBin}\;\mathrm{isXor}\;(\mathrm{obs}\;w)_i\;U(w)$.
  *Proof:* If $\mathrm{isXor} = \mathrm{false}$ (`and`), evaluate at $w = 2^b$: $1 = o_i \wedge 0 = 0$. If $\mathrm{isXor} = \mathrm{true}$ (`xor`), evaluate at $w = \mathrm{ofNat}_{64}\;r$ ($r < 32$): $0 = o_i \oplus 0 = o_i$, contradicting (H0-lo) with $v = \mathrm{false}$.

---

### Step-by-Step Proof Plan

1. [s1] [ELEM] Establish the 4-way gate partition `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size` and deduce `1 ≤ (G_mix c).card`, hence `(G_const c).card = 1 ∨ G_const c = ∅`.

   From `hmixCard : (S_mix c).card = 1`, obtain $b \in S_{\mathrm{mix}}\;c$. By definition of $S_{\mathrm{mix}}\;c$, $c.\mathrm{outputs}\;b$ uses both obs and guess. An input wire `.input ι` has singleton support $\{\iota\}$, which cannot contain both an index $< 64$ and an index $\ge 64$. Thus $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_{\mathrm{out}}$ for some $r_{\mathrm{out}} \in G_{\mathrm{mix}}\;c$, giving $1 \le |G_{\mathrm{mix}}\;c|$.
   The four sets $G_{\mathrm{const}}\;c, G_{\mathrm{obs}}\;c, G_{\mathrm{guess}}\;c, G_{\mathrm{mix}}\;c$ are pairwise disjoint and cover $\mathrm{Finset.univ} : \mathrm{Finset}\;(\mathrm{Fin}\;c.\mathrm{size})$ (by case-splitting on `wireUsesObs` and `wireUsesGuess`), so their cardinalities sum to $c.\mathrm{size} \le 3$. Together with `hGg : 1 ≤ (G_guess c).card` and `1 ≤ (G_mix c).card`, `omega` yields `(G_const c).card ≤ 1`, i.e., `(G_const c).card = 1` or `(G_const c).card = 0` (which is `G_const c = ∅` by `Finset.card_eq_zero`).

2. [s2] [LEMMA] card58_obs5_hasGuessGate_hasConst_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `digitWidth rs = 58`, `c.size ≤ 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `(S_guess c).card = 58`, `S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64))`, `(S_mix c).card = 1`, `1 ≤ (G_guess c).card`, and `(G_const c).card = 1`, then `False`.

   **Massive simplification & validity evidence:** Completely eliminates `hzero` and all `G_const = ∅` profiles (`(0,1), (1,1), (0,2)`), pinning the circuit to a single rigid gate count ($c.\mathrm{size} = 3$, $|G_{\mathrm{const}}| = |G_{\mathrm{guess}}| = |G_{\mathrm{mix}}| = 1$, $G_{\mathrm{obs}} = \emptyset$). Every subcase is verified by explicit truth-table checks in Section 4.

   **Complete Bedrock Proof:**
   Let $W$ be the inverting witness from `hinv`. From `hmixCard`, write $S_{\mathrm{mix}}\;c = \{b\}$ with $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_{\mathrm{out}}$, $r_{\mathrm{out}} \in G_{\mathrm{mix}}\;c$. Since $S_{\mathrm{obs}}\;c = \{0,1,2,3,4\}$ is disjoint from $S_{\mathrm{mix}}\;c$ and $S_{\mathrm{guess}}\;c$, we have $b \ge 5$ and $\forall m \in S_{\mathrm{guess}}\;c,\; m \ge 5 \wedge m \neq b$.
   From the 4-way gate partition with $|G_{\mathrm{const}}| = 1$, $|G_{\mathrm{guess}}| \ge 1$, $|G_{\mathrm{mix}}| \ge 1$, and $c.\mathrm{size} \le 3$, we get $c.\mathrm{size} = 3$, $G_{\mathrm{obs}}\;c = \emptyset$, $G_{\mathrm{const}}\;c = \{\kappa\}$, $G_{\mathrm{guess}}\;c = \{\gamma\}$, and $G_{\mathrm{mix}}\;c = \{r_{\mathrm{out}}\}$.
   Since $\kappa \in G_{\mathrm{const}}\;c$ has empty wire support, `trace_const_of_empty_support` gives a constant $b_0 : \mathrm{Bool}$ with $\forall w,\; W.\mathrm{tr}\;w\;(\mathrm{Wire.gate}\;\kappa) = b_0$.
   By `gf2_gate_nonempty_cases` on $r_{\mathrm{out}} \in G_{\mathrm{mix}}\;c$, write $w_b = \mathrm{boolBin}\;\mathrm{isXor}_m\;(W.\mathrm{tr}\;w\;v)\;(W.\mathrm{tr}\;w\;v')$ with $\mathrm{wireSupport}\;(\mathrm{Wire.gate}\;r_{\mathrm{out}}) = \mathrm{wireSupport}\;v \cup \mathrm{wireSupport}\;v'$ and gate indices strictly $< r_{\mathrm{out}}$.
   Neither $v$ nor $v'$ can be $\mathrm{Wire.gate}\;\kappa$ (empty support would force the other argument to use both obs and guess, hence be a gate in $G_{\mathrm{mix}}\;c$ with index $< r_{\mathrm{out}}$, contradicting $G_{\mathrm{mix}}\;c = \{r_{\mathrm{out}}\}$), nor a gate in $G_{\mathrm{obs}}\;c = \emptyset$, nor a gate in $G_{\mathrm{mix}}\;c = \{r_{\mathrm{out}}\}$. Thus each of $v, v'$ is either an obs input $o_i$ or a guess-only wire (guess input or $\mathrm{Wire.gate}\;\gamma$). Since $r_{\mathrm{out}}$ uses both obs and guess, by commutativity of `boolBin`, WLOG
   $$\forall w,\; w_b = \mathrm{boolBin}\;\mathrm{isXor}_m\;(\mathrm{obs}\;w)_i\;(W.\mathrm{tr}\;w\;u)$$
   where $u$ is either a guess input $\mathrm{Wire.input}\;(\mathrm{Fin.natAdd}\;64\;j_0)$ or $\mathrm{Wire.gate}\;\gamma$.

   First note a **reusable negation/bit killer** for any $m \in \mathrm{Fin}\,64$ with $m \ge 5 \wedge m \neq b$:
   - If $\forall w,\; W.\mathrm{tr}\;w\;u = w_m$: `isXor_m = false` fails at $w = 2^b$ ($1 = o_i \wedge 0 = 0$); `isXor_m = true` gives $o_i = 0$ on all $0..31$, contradicting (H0-lo).
   - If $\forall w,\; W.\mathrm{tr}\;w\;u = \neg w_m$: `isXor_m = false` fails at $w = \mathrm{allOnes}_{64}$ ($1 = o_i \wedge 0 = 0$); `isXor_m = true` gives $o_i = 1$ on all $0..31$, contradicting (H0-lo).

   Now split on whether $\gamma$ is an output of $S_{\mathrm{guess}}\;c$:
   - **Subcase 2A ($\forall k \in S_{\mathrm{guess}}\;c,\; c.\mathrm{outputs}\;k \neq \mathrm{Wire.gate}\;\gamma$):**
     Every $k \in S_{\mathrm{guess}}\;c$ has $c.\mathrm{outputs}\;k = \mathrm{Wire.input}\;(\mathrm{Fin.natAdd}\;64\;j)$. Since $|S_{\mathrm{guess}}\;c| = 58 = \mathrm{digitWidth}\;rs$ and `hinj`, every guess input $j : \mathrm{Fin}\,58$ is covered by some $m \in S_{\mathrm{guess}}\;c$ ($m \ge 5, m \neq b$) with $\forall w,\; W.\mathrm{digit}\;w\;j = w_m$.
     - If $u$ is a guess input: $W.\mathrm{tr}\;w\;u = w_m$, killed by the bit killer above.
     - If $u = \mathrm{Wire.gate}\;\gamma$: by `gf2_gate_nonempty_cases` on $\gamma \in G_{\mathrm{guess}}\;c$, write $\gamma = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;a_1\;a_2$ where each $a_1, a_2$ cannot use obs and has gate index $< \gamma$, so each is either a guess input (evaluating to $w_m$) or $\mathrm{Wire.gate}\;\kappa$ (evaluating to $b_0$), with at least one guess input.
       - Both guess inputs $w_m, w_n$: $W.\mathrm{tr}\;w\;u = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;w_m\;w_n$ vanishes at $w = 2^b$ and on all $0..31$, refuted by (H5-alg).
       - WLOG $a_1 = \mathrm{Wire.gate}\;\kappa$ ($b_0$) and $a_2$ is a guess input ($w_m$):
         - $(\mathrm{isXor}_\gamma = \mathrm{false}, b_0 = \mathrm{false})$: $u \equiv \mathrm{false}$, refuted by (H5-alg).
         - $(\mathrm{isXor}_\gamma = \mathrm{false}, b_0 = \mathrm{true})$ or $(\mathrm{isXor}_\gamma = \mathrm{true}, b_0 = \mathrm{false})$: $u = w_m$, killed by the bit killer.
         - $(\mathrm{isXor}_\gamma = \mathrm{true}, b_0 = \mathrm{true})$: $u = \neg w_m$, killed by the negation killer.
   - **Subcase 2B ($\exists k_0 \in S_{\mathrm{guess}}\;c,\; c.\mathrm{outputs}\;k_0 = \mathrm{Wire.gate}\;\gamma$):**
     Again write $\gamma = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;a_1\;a_2$ with each of $a_1, a_2$ a guess input or $\mathrm{Wire.gate}\;\kappa$ (at least one guess input).
     - Both $a_1, a_2$ are guess inputs $p, q$: apply `oneGuessGate_zero_of_output` (`Minecraft/Decoration/Example_1_0.lean:2914`)! For every $w$ with $\forall k \in S_{\mathrm{guess}}\;c,\; w_k = \mathrm{false}$ (in particular $w = 2^b$ and all $w = \mathrm{ofNat}_{64}\;r$ for $r < 32$), every guess digit and $\gamma$ evaluate to `false`. Thus $W.\mathrm{tr}\;w\;u$ vanishes at $2^b$ and on $0..31$, refuted by (H5-alg).
     - WLOG $a_1 = \mathrm{Wire.gate}\;\kappa$ ($b_0$) and $a_2$ is a guess input $j$: then $\forall w,\; w_{k_0} = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;b_0\;(W.\mathrm{digit}\;w\;j)$.
       - $(\mathrm{isXor}_\gamma = \mathrm{false}, b_0 = \mathrm{false})$: $w_{k_0} = \mathrm{false}$ identically, contradicted at $w = 2^{k_0}$ ($1 = 0$).
       - Otherwise $\forall w,\; w_{k_0} = (W.\mathrm{digit}\;w\;j) \oplus c'$ where $c' := \mathrm{isXor}_\gamma \wedge b_0$, hence $\forall w,\; W.\mathrm{digit}\;w\;j = w_{k_0} \oplus c'$.
         Let $\mathrm{Cov}$ be the set of guess inputs covered by $(S_{\mathrm{guess}}\;c).\mathrm{erase}\;k_0$. By `guessInput_cover_card_le`, $|\mathrm{Cov}| \ge 57$, so $|\mathrm{Finset.univ} \setminus \mathrm{Cov}| \le 1$. If $j \in \mathrm{Cov}$, then $W.\mathrm{digit}\;w\;j = w_m$ for some $m \in S_{\mathrm{guess}}\;c$ with $m \neq k_0$, giving $w_{k_0} = w_m \oplus c'$ for all $w$ — contradicted at $w = 0$ (if $c' = \mathrm{true}$) or $w = 2^{k_0}$ (if $c' = \mathrm{false}$). Thus $j \notin \mathrm{Cov}$, so every $j' \neq j$ lies in $\mathrm{Cov}$ (evaluating to $w_m$ for some $m \in S_{\mathrm{guess}}\;c$), while $j$ evaluates to $w_{k_0} \oplus c'$ and $\gamma$ evaluates to $w_{k_0}$. In every case, $W.\mathrm{tr}\;w\;u$ equals $w_m$ or $\neg w_{k_0}$ ($m, k_0 \in S_{\mathrm{guess}}\;c$, so $\ge 5$ and $\neq b$), killed by the bit/negation killer above.

3. [s3] [LEMMA] card58_obs5_hasGuessGate_noConst_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `digitWidth rs = 58`, `c.size ≤ 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `(S_guess c).card = 58`, `S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64))`, `(S_mix c).card = 1`, `1 ≤ (G_guess c).card`, `G_const c = ∅`, and `(∀ (w : u64) (g : Fin rs.prod), BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w → (∀ k ∈ S_guess c, w.getLsbD k.val = false) → (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧ (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size, ¬ wireUsesObs c v → c.program.trace gf2Interp (inputWires rs (obs w) g) v = false))`, then `False`.

   **Massive simplification & validity evidence:** Completely eliminates constant gates, `oneGuessGate_zero_of_output`, and guess-input covering arguments; uses the already-instantiated `hzero` directly to collapse every obs-free wire to `false` on $2^b$ and $0..31$, leaving three tiny profiles $(|G_{\mathrm{obs}}|, |G_{\mathrm{mix}}|) \in \{(0,1), (1,1), (0,2)\}$.

   **Complete Bedrock Proof:**
   Let $W$ be the inverting witness from `hinv`. Write $S_{\mathrm{mix}}\;c = \{b\}$ with $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_{\mathrm{out}}$, $r_{\mathrm{out}} \in G_{\mathrm{mix}}\;c$, $b \ge 5$, and $\forall k \in S_{\mathrm{guess}}\;c,\; k \ge 5 \wedge k \neq b$.
   By `hzero`, for $w = 2^b$ and for every $w = \mathrm{ofNat}_{64}\;r$ ($r < 32$), every obs-free wire $u$ ($\neg \mathrm{wireUsesObs}\;c\;u$) satisfies $W.\mathrm{tr}\;w\;u = \mathrm{false}$.
   From the 4-way gate partition with $G_{\mathrm{const}}\;c = \emptyset$, $|G_{\mathrm{guess}}\;c| \ge 1$, $|G_{\mathrm{mix}}\;c| \ge 1$, and $c.\mathrm{size} \le 3$, we have $|G_{\mathrm{obs}}\;c| + |G_{\mathrm{mix}}\;c| \le 2$, so $(|G_{\mathrm{obs}}\;c|, |G_{\mathrm{mix}}\;c|) \in \{(0, 1), (1, 1), (0, 2)\}$:
   - **Profile $(0, 1)$ ($G_{\mathrm{obs}}\;c = \emptyset$, $G_{\mathrm{mix}}\;c = \{r_{\mathrm{out}}\}$):**
     Any wire strictly before $r_{\mathrm{out}}$ is either an obs input $o_i$ or an obs-free wire $u$. Since $r_{\mathrm{out}}$ uses both obs and guess, WLOG $w_b = \mathrm{boolBin}\;\mathrm{isXor}\;o_i\;u$ ($u$ obs-free), refuted directly by (H5-alg).
   - **Profile $(1, 1)$ ($G_{\mathrm{obs}}\;c = \{r_o\}$, $G_{\mathrm{mix}}\;c = \{r_{\mathrm{out}}\}$):**
     Since $G_{\mathrm{const}}\;c = \emptyset$ and $G_{\mathrm{obs}}\;c = \{r_o\}$, gate $r_o$ can only read obs inputs, so $r_o = \mathrm{boolBin}\;\mathrm{isXor}_o\;o_p\;o_q$. Gate $r_{\mathrm{out}}$ reads one obs-only wire $Y \in \{o_i, \mathrm{Wire.gate}\;r_o\}$ and one obs-free wire $u$: $w_b = \mathrm{boolBin}\;\mathrm{isXor}\;Y\;u$.
     - $\mathrm{isXor} = \mathrm{false}$: at $w = 2^b$, $u(2^b) = 0 \implies 1 = Y \wedge 0 = 0$.
     - $\mathrm{isXor} = \mathrm{true}$: on $0..31$, $w_b = u = 0 \implies Y = 0$ on all $0..31$.
       - $Y = o_i$: contradicts (H0-lo).
       - $Y = o_p \wedge o_q$: if $p \neq q$, `hobs.pair_pattern_lo p q true true` gives $Y = 1$; if $p = q$, (H0-lo) gives $o_p = 1$, so $Y = 1$.
       - $Y = o_p \oplus o_q$: if $p \neq q$, `hobs.pair_pattern_lo p q true false` gives $Y = 1$; if $p = q$, $Y \equiv \mathrm{false}$, so $w_b = u$, failing at $w = 2^b$ ($1 = 0$).
   - **Profile $(0, 2)$ ($G_{\mathrm{obs}}\;c = \emptyset$, $G_{\mathrm{mix}}\;c = \{r_0, r_1\}$ with $r_0 < r_1$):**
     Any wire strictly before $r_0$ is an obs input or obs-free, so $r_0 = \mathrm{boolBin}\;\mathrm{isXor}_0\;o_{i_0}\;u_0$ ($u_0$ obs-free).
     - If $r_{\mathrm{out}} = r_0$: refuted directly by (H5-alg).
     - If $r_{\mathrm{out}} = r_1$: write $r_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;x\;y$ with $x, y \in \{o_i, \text{obs-free } u, \mathrm{Wire.gate}\;r_0\}$.
       - Neither $x$ nor $y$ is $\mathrm{Wire.gate}\;r_0$: one is $o_i$ and one is obs-free $u$, refuted by (H5-alg).
       - $x = y = \mathrm{Wire.gate}\;r_0$: `isXor₁ = true` gives $w_b = 0$ (fails at $2^b$); `isXor₁ = false` gives $w_b = r_0$ (refuted by (H5-alg)).
       - WLOG $x = \mathrm{Wire.gate}\;r_0$ and $y \in \{o_l, \text{obs-free } u_1\}$:
         - $\mathrm{isXor}_1 = \mathrm{false}$ ($w_b = r_0 \wedge y$):
           - $y = u_1$: fails at $w = 2^b$ ($u_1(2^b) = 0 \implies 1 = 0$).
           - $y = o_l$: on $32..63$ ($\mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$), $w_b = 1 \implies o_l = 1$ on all $32..63$, contradicting (H0-hi).
         - $\mathrm{isXor}_1 = \mathrm{true}$ ($w_b = r_0 \oplus y$):
           - $\mathrm{isXor}_0 = \mathrm{false}$ ($r_0 = o_{i_0} \wedge u_0$): $r_0$ vanishes at $2^b$ and on $0..31$. Thus $y = u_1$ fails at $2^b$ ($1 = 0 \oplus 0$), and $y = o_l$ gives $o_l = 0$ on $0..31$, contradicting (H0-lo).
           - $\mathrm{isXor}_0 = \mathrm{true}$ ($r_0 = o_{i_0} \oplus u_0$):
             - $y = u_1$: on $0..31$, $0 = o_{i_0} \oplus 0 \oplus 0 = o_{i_0}$, contradicting (H0-lo).
             - $y = o_l$: $w_b = (o_{i_0} \oplus o_l) \oplus u_0$. If $i_0 = l$, $w_b = u_0$, failing at $2^b$ ($1 = 0$). If $i_0 \neq l$, on $0..31$ we get $o_{i_0} = o_l$, contradicting `hobs.pair_pattern_lo i_0 l true false`.

4. [s4] [ELEM] Dispatch `[s1]` into `[s2]` (when `(G_const c).card = 1`) and `[s3]` (when `G_const c = ∅`, passing `hzero rfl`) to close `False`.

## 4. Supporting Evidence & Positive Test Cases

### Truth-Table Verification of Constant-Gate `boolBin` Reductions (`[s2]`)
For $b_0, w_m \in \mathrm{Bool}$ and $\mathrm{isXor}_\gamma \in \mathrm{Bool}$:

| `isXor_γ` | `b_0` | `boolBin isXor_γ b_0 w_m` | Equivalent form | Refutation witness for `w_b = boolBin isXor_m o_i u` |
|---|---|---|---|---|
| `false` (`and`) | `false` | `false` | `false` | `isXor_m=false`: $w = 2^b$; `isXor_m=true`: (H0-lo) |
| `false` (`and`) | `true` | `w_m` | $w_m$ | `isXor_m=false`: $w = 2^b$; `isXor_m=true`: (H0-lo) |
| `true` (`xor`) | `false` | `w_m` | $w_m$ | `isXor_m=false`: $w = 2^b$; `isXor_m=true`: (H0-lo) |
| `true` (`xor`) | `true` | `!w_m` | $\neg w_m$ | `isXor_m=false`: $w = \mathrm{allOnes}_{64}$; `isXor_m=true`: (H0-lo) |

### Concrete Boundary Check ($b = 5$, $m = 6$, $k_0 = 7$)
- At $w = 2^5 = 32$: $w_5 = 1$, $w_6 = 0$, $w_7 = 0$, and $w_k = 0$ for all $k \in S_{\mathrm{guess}}\;c$ (since $5 \notin S_{\mathrm{guess}}\;c$).
- At $w = \mathrm{ofNat}_{64}\;r$ ($0 \le r < 32$): $w_k = 0$ for all $k \ge 5$, so $w_5 = 0$ and $\forall k \in S_{\mathrm{guess}}\;c,\; w_k = 0$.
- At $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($0 \le r < 32$): $w_k = 1$ for all $k \ge 5$, so $w_5 = 1$ and $w_6 = 1$.
- At $w = \mathrm{allOnes}_{64}$: $w_5 = 1$ and $w_6 = 1$, so $\neg w_6 = 0$, giving $1 = o_i \wedge 0 = 0$.

## 5. Adversarial Refutation & Falsification Attempts

1. **Attempt 1 (Could $r_{\mathrm{out}}$ read $\kappa \in G_{\mathrm{const}}$ in `[s2]`?):**
   If $r_{\mathrm{out}} = \mathrm{boolBin}\;\mathrm{isXor}_m\;(\mathrm{Wire.gate}\;\kappa)\;v$, then $\mathrm{wireSupport}\;(\mathrm{Wire.gate}\;\kappa) = \emptyset$, so $\mathrm{wireSupport}\;v = \mathrm{wireSupport}\;(\mathrm{Wire.gate}\;r_{\mathrm{out}})$, forcing $v$ to use both obs and guess. Since $v$ is strictly before $r_{\mathrm{out}}$, $v$ would be a second gate in $G_{\mathrm{mix}}\;c$, contradicting $|G_{\mathrm{mix}}\;c| = 1$. **Avoided.**
2. **Attempt 2 (Could $j = j^*$ in Subcase 2B of `[s2]` be covered by $\mathrm{Cov}$?):**
   If $j \in \mathrm{Cov}$, then $W.\mathrm{digit}\;w\;j = w_m$ for some $m \in (S_{\mathrm{guess}}\;c).\mathrm{erase}\;k_0$, so $m \neq k_0$. Then $w_{k_0} = w_m \oplus c'$ for all $w$. Evaluating at $w = 0$ gives $0 = 0 \oplus c' \implies c' = \mathrm{false}$; evaluating at $w = 2^{k_0}$ gives $1 = 0 \oplus \mathrm{false} = 0$, contradiction. **Avoided.**
3. **Attempt 3 (In Profile $(1,1)$ of `[s3]`, could $p = q$ in $r_o = o_p \oplus o_q$?):**
   If $p = q$, then $r_o = o_p \oplus o_p \equiv \mathrm{false}$, so `pair_pattern_lo p q true false` does NOT apply (requires $p \neq q$). We explicitly handle $p = q$ separately: then $w_b = \mathrm{false} \oplus u = u$, which fails at $w = 2^b$ since $u(2^b) = \mathrm{false}$ by `hzero`. **Avoided.**
4. **Attempt 4 (In Profile $(0,2)$ of `[s3]`, could $i_0 = l$ in $w_b = (o_{i_0} \oplus o_l) \oplus u_0$?):**
   If $i_0 = l$, then `pair_pattern_lo i_0 l true false` does NOT apply. We explicitly handle $i_0 = l$ separately: then $w_b = u_0$, which fails at $w = 2^b$ since $u_0(2^b) = \mathrm{false}$ by `hzero`. **Avoided.**
5. **Attempt 5 (Could $r_{\mathrm{out}} = r_0$ in Profile $(0,2)$ of `[s3]`?):**
   Yes — $r_1$ could be an unused mixed gate while $r_0$ is the output for $b$. We explicitly handle $r_{\mathrm{out}} = r_0$ as its own branch (discharged immediately by (H5-alg)). **Avoided.**

## 6. Freshness & Anti-Recycling Audit

- No prior failed or retired subgoals exist in §6 of `context.md` (0 prior attempts).
- No step cites any unproved sibling node; the only external lemma referenced in prose (`oneGuessGate_zero_of_output`, `guessInput_cover_card_le`, `trace_const_of_empty_support`, `gf2_gate_nonempty_cases`) are already proved in `Minecraft/Decoration/Example_1_0.lean` (part of the repository imports).
- Both proposed `[LEMMA]` subgoals (`card58_obs5_hasGuessGate_hasConst_impossible` and `card58_obs5_hasGuessGate_noConst_impossible`) are fresh, mutually independent, and strictly smaller than the target goal.

## 7. Open Risks

- Low risk: the formalizer should confirm whether `oneGuessGate_zero_of_output` and `guessInput_cover_card_le` are already imported into the run's shared definitions or need a short local copy (both are ~25 lines in `Minecraft/Decoration/Example_1_0.lean`). Everything else uses only `DecObsProps11.pair_pattern_lo`, `DecObsProps11.pair_pattern_hi`, `BitVec.twoPow`, and `BitVec.allOnes`.
