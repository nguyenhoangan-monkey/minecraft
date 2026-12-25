# Blueprint: regime_card57_impossible
Revision: 1

## 1. Statement

**Target Lean declaration:**
```lean
theorem regime_card57_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard57 : (S_guess c).card = 57) : False
```

**Plain mathematical statement:**
There is no GF(2) circuit $c$ of size at most $3$ over $64 + D$ Boolean inputs (where $D = \mathrm{digitWidth}(rs)$ for a mixed-radix base list $rs$ with $\prod rs \le 2^{58}$ satisfying the one-bit support bound `hsupp`) that inverts an observation function $\mathrm{obs} : \{0,1\}^{64} \to \{0,1\}^{64}$ satisfying `DecObsProps11 obs`, with injective non-constant outputs, $S_{\mathrm{obs}}(c) \subseteq \{0, 1, 2, 3, 4\}$, $|S_{\mathrm{obs}}(c)| + |S_{\mathrm{guess}}(c)| + |S_{\mathrm{mix}}(c)| = 64$, $|S_{\mathrm{mix}}(c)| \le |G_{\mathrm{mix}}(c)|$, and $|S_{\mathrm{guess}}(c)| = 57$. This matches the formal signature in §2 verbatim.

**Calibration:**
This is the richest structural circuit-impossibility theorem inside `decoration_seed_1_1_3_2pow58_impossible` — strictly harder than the card-57 regime of `Minecraft/Decoration/Example_1_0.lean` (`mixed_allThree_impossible`, which only had to handle `S_obs = {0,1,2,3}, |S_mix| = 3`), because having all 5 low bits free (`S_obs ⊆ {0..4}`) opens up two disjoint output-cardinality regimes (`|S_obs| = 4, |S_mix| = 3` and `|S_obs| = 5, |S_mix| = 2`) spanning five distinct gate topologies (`G_mix = univ` with `|S_mix| = 3`, `|G_mix| = 2` with `G_guess = ∅`, `|G_mix| = 2` with `|G_guess| = 1`, and `|G_mix| = 3` with `|S_mix| = 2` and gate 0 either output or unused). It naturally decomposes into **five mutually independent, well-balanced `[LEMMA]` subgoals** (each fixing one rigid circuit topology and discharging it in ~200–280 lines) plus a short `[ELEM]` top-level cardinality dispatcher.

## 2. Strategy

The difficulty of `regime_card57_impossible` is **distributed** cleanly across five disjoint, mutually independent circuit topologies forced by $|S_{\mathrm{obs}}| + |S_{\mathrm{mix}}| = 7$, $|S_{\mathrm{obs}}| \le 5$, and $|S_{\mathrm{mix}}| \le |G_{\mathrm{mix}}| \le c.\mathrm{size} \le 3$ (so no single step carries a `[CRUX]` tag). Across all five topologies, we combine four unified mathematical mechanisms:
1. **All-ones forcing ($+1$)** derived from `hsupp`: for any covered guess-input set $J \subseteq \mathrm{Fin}\,D$ of size $57$, since $\prod rs \le 2^{58}$, either $D \le 58$ (at most one extra guess wire exists outside $J$) or $D \ge 59$ and every guess setting all $57$ bits of $J$ to `true` forces **every** bit outside $J$ to `false`.
2. **Upgraded unified linear/AND exclusion (`unified_final_gate_impossible`, $\mathrm{wt}(\mathrm{mask}_O) \le 2$)**: representing wire values as GF(2) inner products $\langle \mathrm{mask}_O, \mathrm{obs}(w)\rangle \oplus \langle \mathrm{mask}_W, w\rangle$ (using `gf2InnerProduct` from `Minecraft/Computability/CircuitIR.lean`) with $\mathrm{wt}(\mathrm{mask}_O) \le 2$ and $\mathrm{mask}_W$ supported on $\{5,\dots,63\} \setminus \{b\}$, no binary gate over such wires can compute $w_b$ ($b \ge 5$) — `and` fails because every such wire vanishes on $2^b$ or on an upper seed `seed64 (32 + r)` via `pair_pattern_hi`, and `xor` yields a linear relation of observation weight $\le 4 \le 5$ against a nonzero high-bit seed mask, killed by `lin_indep` or $w = 2^b$.
3. **Explicit pigeonhole injection (`pigeonhole_58_plus_1`)**: when $|G_{\mathrm{guess}}| = 1$ outputs $k_0 \in S_{\mathrm{guess}}$ and forces two pure-seed extra coordinates alongside $\alpha_0 = w_a \oplus o_{i_0}$, an explicit injection $\Phi : \mathrm{Option}\;((S' \to \mathrm{Bool}) \times \mathrm{Bool} \times \mathrm{Bool}) \hookrightarrow \mathrm{Fin}\,rs.\mathrm{prod}$ yields $2^{58} + 1 \le \prod rs \le 2^{58}$.
4. **Low-bit & nonlinear edge-case refutation**: explicit handling of the unique missing low bit $u \in \{0..4\} \setminus S_{\mathrm{obs}}$ (both $u \in S_{\mathrm{guess}}$ using $w = \mathrm{allOnes}_{64} \oplus 2^a$ when $i_0 = u$, and $u \in S_{\mathrm{mix}}$ treating $w_u = o_u$), the $27$-triple nonlinear classification in Choice $(0, 2)$, the vanishing-on-$0..31$-and-$2^b$ refutation when $r_0 = o_{i_0} \wedge w_{m_0}$ feeds $\alpha_1$ in Choice $(1, 2)$, and the 4-state elimination (using $w = 2^a \oplus 2^b$ for State 4) when $j_0 \notin J, D \le 58$.

## 3. Proof

### Shared Local Toolkit (Available to Each Child Independently)

Every child subgoal below uses only the shared definitions already hoisted by the root scaffold (`boolBin`, `seed64`, `DecObsProps11`, `trueBits`, `wireUsesObs`, `wireUsesGuess`, `G_const`, `G_obs`, `G_guess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`, `CircuitInverts`) together with public repository declarations (`gf2InnerProduct`, `gf2Dot_xor`, `gf2Dot_unit`, `gf2Dot_unit_right`, `inputWires_castAdd`, `inputWires_natAdd`, `Program.trace_input`, `Program.lines_eval`). Each child is self-contained and reuses the following short, standard mathematical building blocks (all verified in `scratch/verify_card57.py`):

- **(T1) `allOnes_forcing_plus1`:** Given `hprod : rs.prod ≤ 2 ^ 58`, `hsupp`, and $J \subseteq \mathrm{Fin}\,D$ with $|J| = 57$:
  $$D \le 58 \;\vee\; \bigl(\forall g : \mathrm{Fin}\,rs.\mathrm{prod},\; (\forall j \in J,\; \mathrm{digitBits}\;rs\;g\;j = \mathrm{true}) \to \forall e \notin J,\; \mathrm{digitBits}\;rs\;g\;e = \mathrm{false}\bigr).$$
  *Proof:* If $D \le 58$, left. Otherwise $59 \le D$. Suppose $\forall j \in J,\; \mathrm{digitBits}\;rs\;g\;j = \mathrm{true}$ and $\mathrm{digitBits}\;rs\;g\;e = \mathrm{true}$ for some $e \notin J$. Then $\mathrm{insert}\;e\;J \subseteq \mathrm{trueBits}\;rs\;g$, so $58 = |J| + 1 \le |\mathrm{trueBits}\;rs\;g|$. If $|\mathrm{trueBits}\;rs\;g| = 58$, then $|\mathrm{trueBits}\;rs\;g| < 59 \le D$, so `(hsupp g).2` yields $2^{58} < rs.\mathrm{prod} \le 2^{58}$, contradiction. If $|\mathrm{trueBits}\;rs\;g| \ge 59$, `(hsupp g).1` yields $2^{59} \le 2^{|\mathrm{trueBits}\;rs\;g|} \le rs.\mathrm{prod} \le 2^{58}$, contradiction. $\square$

- **(T2) `obs_single_lo` & `obs_single_hi`:** For every $i \in \mathrm{Fin}\,64$ and $b \in \mathrm{Bool}$, picking $j \neq i$ (e.g. $j = \text{if }i = 0\text{ then }1\text{ else }0$):
  - `hobs.pair_pattern_lo i j b false` yields $r \in \mathrm{Fin}\,32$ with $w = \mathrm{ofNat}_{64}\;r$ (all bits $\ge 5$ are `false`) and $(\mathrm{obs}\;w)_i = b$.
  - `hobs.pair_pattern_hi i j b false` yields $r \in \mathrm{Fin}\,32$ with $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ (all bits $\ge 5$ are `true`) and $(\mathrm{obs}\;w)_i = b$.
  - Immediate corollaries:
    - `obs_ne_highBit`: for $k \ge 5$, $\neg \forall w,\; o_i(w) = w_k$ (take `obs_single_lo i true`).
    - `obs_and_ne_highBit`: for $k \ge 5$, $\neg \forall w,\; o_i(w) \wedge Y(w) = w_k$ (take `obs_single_hi i false`).

- **(T3) `obs_xor_ne_any_distinct_bits`:** For **any** $i, a, m \in \mathrm{Fin}\,64$ with $a \neq m$, $\neg \forall w,\; o_i(w) = w_a \oplus w_m$.
  *Proof:*
  - $a \ge 5, m \ge 5$: on `obs_single_lo i true`, $w_a = w_m = 0$ while $o_i = 1$, contradiction.
  - $a < 5, m \ge 5$ (symmetric if $m < 5, a \ge 5$): by `hobs.low5`, $w_a = o_a(w)$, so $o_i \oplus o_a = w_m$. Set $\mathrm{mask} = 2^i \oplus 2^a$ ($\mathrm{wt}(\mathrm{mask}) \le 2$). On `seed64 r`, $\langle \mathrm{mask}, \mathrm{obs}(\mathrm{seed64}\;r)\rangle \oplus 0 \oplus (1 \wedge [32 \le r]) = 0$, with $\mathrm{wt}(\mathrm{mask}) + 0 + 1 \le 3 \le 6$. By `hobs.lin_indep`, $\mathrm{true} = \mathrm{false}$, contradiction.
  - $a < 5, m < 5$ ($a \neq m$): by `hobs.low5`, $o_i \oplus o_a \oplus o_m = 0$ for all $w$. Set $\mathrm{mask} = 2^i \oplus 2^a \oplus 2^m$ ($\mathrm{wt}(\mathrm{mask}) \le 3 \le 6$). Since $a \neq m$, $\mathrm{mask} \neq 0$ (if $i = a$ then $\mathrm{mask} = 2^m$; if $i = m$ then $\mathrm{mask} = 2^a$; if $i \notin \{a, m\}$ then $\mathrm{mask}_i = \mathrm{true}$). On `seed64 r`, $\langle \mathrm{mask}, \mathrm{obs}(\mathrm{seed64}\;r)\rangle = 0$, contradicting `hobs.lin_indep` ($c_1 = \chi = \mathrm{false}$). $\square$

- **(T4) `obs_mask_ne_high_seed_mask` & `unified_final_gate_impossible` ($\mathrm{wt}(\mathrm{mask}_O) \le 2$):**
  1. *Linear exclusion:* Let $\mathrm{mask}_O, \mathrm{mask}_W : \mathrm{u64}$ satisfy $\mathrm{wt}(\mathrm{mask}_O) \le 5$, $\mathrm{mask}_W \neq 0$, and $\forall l < 5,\; (\mathrm{mask}_W)_l = \mathrm{false}$. Then $\neg \forall w : \mathrm{u64},\; \langle \mathrm{mask}_O, \mathrm{obs}(w)\rangle = \langle \mathrm{mask}_W, w\rangle$.
     *Proof:*
     - If $\mathrm{mask}_O = 0$: pick $k \in \mathrm{Fin}\,64$ with $(\mathrm{mask}_W)_k = \mathrm{true}$. At $w = 2^k$, LHS $= 0$ while RHS $= \langle \mathrm{mask}_W, 2^k\rangle = (\mathrm{mask}_W)_k = 1$ (`gf2Dot_unit_right`), contradiction.
     - If $\mathrm{mask}_O \neq 0$: let $\chi := \langle \mathrm{mask}_W, \mathrm{allOnes}_{64}\rangle \in \mathrm{Bool}$. For every $r \in \mathrm{Fin}\,64$: if $r < 32$, $\mathrm{seed64}\;r$ only has bits $< 5$ set where $\mathrm{mask}_W$ is $0$, so $\langle \mathrm{mask}_W, \mathrm{seed64}\;r\rangle = \mathrm{false}$; if $r \ge 32$, $\mathrm{seed64}\;r$ agrees with $\mathrm{allOnes}_{64}$ on all bits $\ge 5$ (and $\mathrm{mask}_W$ is $0$ on bits $< 5$), so $\langle \mathrm{mask}_W, \mathrm{seed64}\;r\rangle = \chi$. Thus $\langle \mathrm{mask}_O, \mathrm{obs}(\mathrm{seed64}\;r)\rangle \oplus \mathrm{false} \oplus (\chi \wedge [32 \le r]) = \mathrm{false}$ for all $r$, with $\mathrm{wt}(\mathrm{mask}_O) + 0 + \chi.\mathrm{toNat} \le 5 + 1 = 6$. By `hobs.lin_indep`, $\mathrm{mask}_O = 0$, contradiction. $\square$
  2. *Unified final gate exclusion:* Fix $b \in \mathrm{Fin}\,64$ with $b \ge 5$. Call a function $f : \mathrm{u64} \to \mathrm{Bool}$ **`LinWire2 obs b`** if there exist $\mathrm{mask}_O, \mathrm{mask}_W : \mathrm{u64}$ with $\mathrm{wt}(\mathrm{mask}_O) \le 2$, $(\mathrm{mask}_W)_b = \mathrm{false}$, $\forall l < 5,\; (\mathrm{mask}_W)_l = \mathrm{false}$, and $\forall w,\; f(w) = \langle \mathrm{mask}_O, \mathrm{obs}(w)\rangle \oplus \langle \mathrm{mask}_W, w\rangle$. Then for any two `LinWire2 obs b` functions $f, g$ and any $\mathrm{isXor} : \mathrm{Bool}$, $\neg \forall w,\; w_b = \mathrm{boolBin}\;\mathrm{isXor}\;(f\;w)\;(g\;w)$.
     *Proof:*
     - `isXor = false` (`and`): It suffices to exhibit $w : \mathrm{u64}$ with $w_b = \mathrm{true}$ and $f(w) = \mathrm{false}$.
       - If $\mathrm{wt}(\mathrm{mask}_O) = 0$: take $w = 2^b$; $w_b = 1$, $\mathrm{mask}_O = 0$, and $\langle \mathrm{mask}_W, 2^b\rangle = (\mathrm{mask}_W)_b = 0$.
       - If $\mathrm{wt}(\mathrm{mask}_O) = 1$, say $\mathrm{mask}_O = 2^i$: let $c_W = \langle \mathrm{mask}_W, \mathrm{allOnes}_{64}\rangle$. Take `obs_single_hi i c_W`, giving $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($r < 32$) where $w_b = 1$, $\langle \mathrm{mask}_W, w\rangle = c_W$, and $o_i(w) = c_W$, so $f(w) = c_W \oplus c_W = 0$.
       - If $\mathrm{wt}(\mathrm{mask}_O) = 2$, say $\mathrm{mask}_O = 2^i \oplus 2^j$ ($i \neq j$): let $c_W = \langle \mathrm{mask}_W, \mathrm{allOnes}_{64}\rangle$. Apply `hobs.pair_pattern_hi i j c_W false` to get $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($r < 32$) with $w_b = 1$, $\langle \mathrm{mask}_W, w\rangle = c_W$, $o_i(w) = c_W$, $o_j(w) = 0$, so $f(w) = (c_W \oplus 0) \oplus c_W = 0$.
     - `isXor = true` (`xor`): By `gf2Dot_xor`, $w_b = f(w) \oplus g(w)$ rearranges to $\langle \mathrm{mask}_{O,f} \oplus \mathrm{mask}_{O,g}, \mathrm{obs}(w)\rangle = \langle 2^b \oplus \mathrm{mask}_{W,f} \oplus \mathrm{mask}_{W,g}, w\rangle$. Here $\mathrm{wt}(\mathrm{mask}_{O,f} \oplus \mathrm{mask}_{O,g}) \le 2 + 2 = 4 \le 5$; bit $b$ of the seed mask is $1 \oplus 0 \oplus 0 = 1$ (so the seed mask is nonzero); and all bits $< 5$ of the seed mask are $0$. Contradicts (T4.1). $\square$

- **(T5) `obs_pair_and_ne_obs`:** For any $p, q, l \in \mathrm{Fin}\,64$ and $a, b \in \mathrm{Fin}\,64$ with $a, b \ge 5, a \neq b$, $\neg \forall w,\; (o_p(w) \wedge o_q(w)) \oplus o_l(w) = w_a \oplus w_b$.
  *Proof:* On `seed64 r`, $w_a = w_b$, so $o_p \wedge o_q = o_l$ on all 64 rows. If $p = q$: $o_p \oplus o_l = 0$ on `seed64` forces $p = l$ (else `hobs.lin_indep` on $2^p \oplus 2^l$ of weight $2 \le 6$), whence $0 = (o_p \wedge o_p) \oplus o_p = w_a \oplus w_b$, contradicted at $w = 2^a$. If $p \neq q$: if $l = p$, `hobs.pair_pattern_lo p q true false` gives $1 \wedge 0 = 1$; if $l = q$, `hobs.pair_pattern_lo p q false true` gives $0 \wedge 1 = 1$; if $l \notin \{p, q\}$, `hobs.pair_pattern_lo l p true false` gives $0 \wedge o_q = 1$. All contradictions. $\square$

- **(T6) `pigeonhole_58_plus_1`:** Let $T$ be a `Fintype` with $|T| = 2^{58}$ (specifically $T = (S' \to \mathrm{Bool}) \times \mathrm{Bool} \times \mathrm{Bool}$ where $|S'| = 56$). Suppose $\hat P : \mathrm{Fin}\,rs.\mathrm{prod} \to T$, $\hat q : \mathrm{Fin}\,rs.\mathrm{prod} \to \mathrm{Bool}$, $W_g : \mathrm{u64} \to \mathrm{Fin}\,rs.\mathrm{prod}$ satisfy:
  1. $P := \hat P \circ W_g$ is surjective onto $T$, and
  2. $\exists t_0 \in T,\; \exists w_0, w_1 : \mathrm{u64},\; P(w_0) = t_0 \wedge P(w_1) = t_0 \wedge \hat q(W_g(w_0)) = \mathrm{false} \wedge \hat q(W_g(w_1)) = \mathrm{true}$.
  Then $2^{58} + 1 \le rs.\mathrm{prod}$ (contradicting `hprod : rs.prod ≤ 2 ^ 58`).
  *Proof:* Define $\Phi : \mathrm{Option}\,T \to \mathrm{Fin}\,rs.\mathrm{prod}$ by $\Phi(\mathrm{none}) := W_g(w_1)$, $\Phi(\mathrm{some}\;t_0) := W_g(w_0)$, and for $t \neq t_0$, $\Phi(\mathrm{some}\;t) := W_g(\mathrm{preimage}(t))$ where $P(\mathrm{preimage}(t)) = t$. Then $(\hat P, \hat q) \circ \Phi$ sends $\mathrm{none} \mapsto (t_0, \mathrm{true})$, $\mathrm{some}\;t_0 \mapsto (t_0, \mathrm{false})$, and $\mathrm{some}\;t \mapsto (t, \cdot)$ ($t \neq t_0$), so $(\hat P, \hat q) \circ \Phi$ — and hence $\Phi$ — is injective. By `Fintype.card_le_of_injective Φ hΦ`, $2^{58} + 1 = |\mathrm{Option}\,T| \le |\mathrm{Fin}\,rs.\mathrm{prod}| = rs.\mathrm{prod}$. $\square$

---

### Step-by-Step Proof Plan

1. [s1] [ELEM] Partition the gates and outputs of $c$ into the five exhaustive, mutually exclusive structural regimes.

   First prove `gate_classes_card : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size` by three applications of `Finset.card_filter_add_card_filter_not` on `(Finset.univ : Finset (Fin c.size))` with predicates `wireUsesObs c (Wire.gate r)` and `wireUsesGuess c (Wire.gate r)` (using `Finset.card_univ` and `Fintype.card_fin`).
   Next combine the hypotheses:
   - `hobsSub : S_obs c ⊆ {0, 1, 2, 3, 4}` yields `(S_obs c).card ≤ 5` via `Finset.card_le_card hobsSub`.
   - `hmixle`, `gate_classes_card`, and `hsize : c.size ≤ 3` yield `(S_mix c).card ≤ (G_mix c).card ≤ 3`.
   - `hsum` and `hcard57` give `(S_obs c).card + (S_mix c).card = 7`.
   By linear integer arithmetic (`omega`), exactly one of two cases holds:
   - **Branch A:** `(S_obs c).card = 4` and `(S_mix c).card = 3`. Then `(G_mix c).card = 3`, `c.size = 3`, and `G_mix c = Finset.univ` (`Finset.eq_univ_of_card`, using `Fintype.card_fin`).
   - **Branch B:** `(S_obs c).card = 5` and `(S_mix c).card = 2`. Then `S_obs c = {0, 1, 2, 3, 4}` (`Finset.eq_of_subset_of_card_le hobsSub`), and `(G_mix c).card ∈ {2, 3}`:
     - **B1:** `(G_mix c).card = 2` and `(G_guess c).card = 0`, so `G_guess c = ∅` (`Finset.card_eq_zero.mp`).
     - **B2:** `(G_mix c).card = 2` and `(G_guess c).card = 1`, so `c.size = 3` (`omega`).
     - **B3:** `(G_mix c).card = 3`, so `c.size = 3` and `G_mix c = Finset.univ`. Split on `∃ a : Fin 64, c.outputs a = Wire.gate ⟨0, by omega⟩`:
       - **B3a:** gate `0` is an output.
       - **B3b:** gate `0` is unused (`∀ k : Fin 64, c.outputs k ≠ Wire.gate ⟨0, by omega⟩`).

2. [s2] [LEMMA] regime57_obs4_allMix_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `rs.prod ≤ 2 ^ 58`, `∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod)`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty`, `S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64))`, `(S_obs c).card = 4`, `(S_guess c).card = 57`, `(S_mix c).card = 3`, `c.size = 3`, and `G_mix c = Finset.univ`, then `False`.

   **Massive simplification & validity evidence:** Completely eliminates `G_const`, `G_obs`, `G_guess`, unused mixed gates, and pigeonhole arguments — every gate in `Fin 3` is a mixed output (`a, b, c_out`), and `|J| = 57` directly. Verified on all subcases ($u \in S_{\mathrm{guess}}$ with $i_0 = u$ vs $i_0 \neq u$, and $u \in \{a, b, c_{\mathrm{out}}\}$ including syntactic $(r_1, o_i)$ and $(r_1, r_1)$ pairs) in Section 4 and `scratch/verify_card57.py`.

   **Complete Bedrock Proof:**
   1. From `G_mix c = Finset.univ`, `G_guess c = ∅`, so every $k \in S_{\mathrm{guess}}\;c$ is a direct guess input wire. Thus $J := \mathrm{guessInIndices}\;c$ has $|J| = 57$, and every $j \in J$ equals $w_m$ for a unique $m \in S_{\mathrm{guess}}\;c$.
   2. From `c.size = 3`, `|S_mix c| = 3`, and `hinj`, all three gates $r_0 = 0, r_1 = 1, r_2 = 2$ are outputs of pairwise distinct bits $a, b, c_{\mathrm{out}} \in S_{\mathrm{mix}}\;c$.
   3. Since `S_obs c ⊆ {0,1,2,3,4}` and `|S_obs c| = 4`, `{0,1,2,3,4} \ S_obs c` has cardinality $1$, giving a unique low bit $u < 5$ outside $S_{\mathrm{obs}}\;c$. Every bit $k \notin S_{\mathrm{obs}}\;c$ with $k \neq u$ satisfies $k \ge 5$. By `hne`, $S_{\mathrm{obs}}\;c, S_{\mathrm{guess}}\;c, S_{\mathrm{mix}}\;c$ partition $\mathrm{Fin}\,64$, so either $u \in S_{\mathrm{guess}}\;c$ or $u \in \{a, b, c_{\mathrm{out}}\}$.
   4. Prove the clean semantic helper **`gate_extra_wire_over_obs_and_bit`**: given $x \ge 5$, a covered set $J$ (each $j \in J$ equals $w_m$ for some $m \neq x$), an optional earlier known bit $y \neq x$, and $w_x = \mathrm{boolBin}\;\mathrm{isXor}\;v_1\;v_2$ where $v_1, v_2$ are NOT both guess inputs and each evaluates to either some $o_i$, or $w_y$ (if present), or $W.\mathrm{digit}\;\cdot\;j$: then $\exists \alpha \notin J$ with $W.\mathrm{digit}\;\cdot\;\alpha = w_x \oplus o_i$ (or $w_x \oplus w_y$ if $y$ is present).
      *Proof of helper:*
      - `(o_i, o_{i'})`: `and` killed by (T2) `obs_and_ne_highBit`; `xor` killed by (T4.1) ($\mathrm{mask}_O = 2^i \oplus 2^{i'}$, $\mathrm{mask}_W = 2^x$).
      - `(o_i, w_y)`: `and` killed by (T2); `xor` gives $o_i = w_x \oplus w_y$, killed by (T3) ($x \neq y$).
      - `(w_y, w_y)`: `boolBin` is `false` or $w_y$, fails at $w = 2^x$ ($y \neq x$).
      - `(o_i, digit j)`: `and` killed by (T2); `xor` gives $W.\mathrm{digit}\;\cdot\;j = w_x \oplus o_i$, and $j \notin J$ by (T3) (since $m \neq x$).
      - `(w_y, digit j)`: `and` fails at $w = 2^x$; `xor` gives $W.\mathrm{digit}\;\cdot\;j = w_x \oplus w_y$, and $j \notin J$ because if $j \in J$ ($w_m$ with $m \neq x, m \neq y$, wait: if $y \in S_{\mathrm{mix}}$ and $m \in S_{\mathrm{guess}}$, $m \neq y$ automatically!), evaluating at $w = 2^x$ gives $0 = 1 \oplus 0 = 1$, contradiction.
   5. **Case 2A ($u \in S_{\mathrm{guess}}\;c$):** Then $a, b, c_{\mathrm{out}} \ge 5$ are pairwise distinct and disjoint from $S_{\mathrm{guess}}\;c$.
      - Gate $r_0$ (mixed, inputs only) gives $\alpha_0 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_0 = w_a \oplus o_{i_0}$ (by the helper with no $y$).
      - Gate $r_1$ (mixed, reads $\{o_i, \mathrm{digit}\;j, r_0 = w_a\}$, not two guess inputs) gives $\alpha_1 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$ (by the helper with $y = a$).
      - Apply (T1) `allOnes_forcing_plus1` to $J$ ($|J| = 57$):
        - If $D \le 58$: $\alpha_0 = \alpha_1$, contradicting (T4.1) on $o_{i_0} \oplus o_{i_1} = w_a \oplus w_b$ (or (T2) `obs_ne_highBit` on $o_{i_0} = w_b$).
        - If $D \ge 59$:
          - If $i_0 = u$: test at $w = \mathrm{allOnes}_{64} \oplus 2^a$. Every $m \in S_{\mathrm{guess}}\;c$ (including $u$, since $u \neq a$) has $w_m = 1$, so all 57 bits of $J$ are `true`, forcing $W.\mathrm{digit}\;w\;\alpha_0 = \mathrm{false}$. Meanwhile $w_a = \mathrm{false}$ and $o_u(w) = w_u = \mathrm{true}$ (`hobs.low5`), so $W.\mathrm{digit}\;w\;\alpha_0 = \mathrm{false} \oplus \mathrm{true} = \mathrm{true}$, contradiction!
          - If $i_0 \neq u$: apply `hobs.pair_pattern_hi u i_0 true false` to get $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($r < 32$) with $o_u(w) = \mathrm{true}$ and $o_{i_0}(w) = \mathrm{false}$. Every $m \in S_{\mathrm{guess}}\;c$ has $w_m = 1$ (for $m \ge 5$ since $r < 32$; for $m = u$ since $w_u = o_u(w) = 1$ by `hobs.low5`), forcing $W.\mathrm{digit}\;w\;\alpha_0 = \mathrm{false}$, while $w_a \oplus o_{i_0}(w) = 1 \oplus 0 = 1$, contradiction!
   6. **Case 2B ($u \in \{a, b, c_{\mathrm{out}}\}$):** Now EVERY $m \in S_{\mathrm{guess}}\;c$ satisfies $m \ge 5$, and by `hobs.low5` the gate outputting $u$ evaluates semantically to $o_u(w)$!
      - If $u = c_{\mathrm{out}}$: $a, b \ge 5$; apply the helper to $r_0$ (no $y$) and $r_1$ ($y = a$) to get $\alpha_0, \alpha_1 \notin J$.
      - If $u = b$: $a, c_{\mathrm{out}} \ge 5$ and $r_1$ evaluates to $o_u$; apply the helper to $r_0$ (no $y$) and $r_2$ ($y = a$, with both $o_i$ and $r_1 = o_u$ as obs-like wires; note $r_2 \in G_{\mathrm{mix}}\;c$ cannot read two guess inputs!) to get $\alpha_0, \alpha_2 \notin J$ (with $\alpha_0 = w_a \oplus o_{i_0}$ and $\alpha_2 = w_{c_{\mathrm{out}}} \oplus o_{i_2}$ or $w_{c_{\mathrm{out}}} \oplus w_a$).
      - If $u = a$: $b, c_{\mathrm{out}} \ge 5$ and $r_0$ evaluates to $o_u$; apply the helper to $r_1$ (no $y$, with $o_i$ and $r_0 = o_u$ as obs-like wires) and $r_2$ ($y = b$, with $o_i$ and $r_0 = o_u$ as obs-like wires) to get $\alpha_1, \alpha_2 \notin J$ (with $\alpha_1 = w_b \oplus o_{i_1}$ and $\alpha_2 = w_{c_{\mathrm{out}}} \oplus o_{i_2}$ or $w_{c_{\mathrm{out}}} \oplus w_b$).
      In all three subcases, apply (T1) `allOnes_forcing_plus1` to $J$: $D \le 58$ forces equality of the two extra wires (contradicting (T4.1)/(T2)), and $D \ge 59$ is refuted at `obs_single_hi i_first false` (where all 57 high bits of $J$ are `true`, forcing the first extra wire to `false`, contradicting $1 \oplus 0 = 1$).

3. [s3] [LEMMA] regime57_obs5_twoMix_noGuess_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `rs.prod ≤ 2 ^ 58`, `∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod)`, `c.size ≤ 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64))`, `(S_guess c).card = 57`, `(S_mix c).card = 2`, `(G_mix c).card = 2`, and `G_guess c = ∅`, then `False`.

   **Massive simplification & validity evidence:** Fixed $S_{\mathrm{obs}} = \{0..4\}$ (every bit in $S_{\mathrm{guess}} \cup S_{\mathrm{mix}}$ is $\ge 5$), $|J| = 57$, both mixed gates $r_0 < r_1$ are outputs $a, b \ge 5$, and at most one auxiliary gate exists (either constant or obs-only). No `G_guess`, no unused mixed gates, no low-bit $u < 5$ edge cases, and no pigeonhole injection. Verified in `scratch/verify_card57.py` (including all $64^3$ triples for `obs_pair_and_ne_obs`).

   **Complete Bedrock Proof:**
   1. Since `G_guess c = ∅`, $J := \mathrm{guessInIndices}\;c$ has $|J| = 57$, and every $j \in J$ equals $w_m$ for a unique $m \in S_{\mathrm{guess}}\;c$ ($m \ge 5$).
   2. Since $|S_{\mathrm{mix}}\;c| = |G_{\mathrm{mix}}\;c| = 2$ and `hinj`, $G_{\mathrm{mix}}\;c = \{r_0, r_1\}$ with $r_0 < r_1$, and $c.\mathrm{outputs}\;a = \mathrm{Wire.gate}\;r_0$, $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_1$ for distinct $a, b \in S_{\mathrm{mix}}\;c$ ($a, b \ge 5, a \neq b$).
   3. From `gate_classes_card`, $|G_{\mathrm{const}}\;c| + |G_{\mathrm{obs}}\;c| \le 1$. Split into two cases:
   4. **Case 3A ($G_{\mathrm{obs}}\;c = \emptyset$, so $|G_{\mathrm{const}}\;c| \le 1$):**
      - Gate $r_0$ (earliest in $G_{\mathrm{mix}}\;c$): any gate $< r_0$ must lie in $G_{\mathrm{const}}\;c$ (empty support). Because `wireSupport (gate κ) = ∅`, if $r_0$ read a constant gate $\kappa$, its other argument would have to carry BOTH obs and guess support — impossible for inputs or constant gates! Hence $r_0 = \mathrm{boolBin}\;\mathrm{isXor}_0\;o_{i_0}\;(\mathrm{digit}\;\alpha_0)$, which by (T2) and (T3) forces $\mathrm{isXor}_0 = \mathrm{true}$, $\alpha_0 \notin J$, and $W.\mathrm{digit}\;w\;\alpha_0 = w_a \oplus o_{i_0}$.
      - Gate $r_1$ reads two wires $u, v$ from $\{o_i, \mathrm{digit}\;j, r_0 (= w_a), \kappa (= b_0)\}$:
        - If one of $u, v$ is a constant gate $\kappa$ ($= b_0$, empty support), the other MUST use both obs and guess, so it is $r_0 (= w_a)$. Then $w_b = \mathrm{boolBin}\;\mathrm{isXor}_1\;w_a\;b_0 \in \{\mathrm{false}, w_a, \neg w_a\}$: $\neg w_a$ fails at $w = 0$ ($0 = 1$), while $\mathrm{false}$ and $w_a$ fail at $w = 2^b$ ($1 = 0$).
        - If neither $u$ nor $v$ is in $G_{\mathrm{const}}\;c$, then $r_1$ reads $\{o_i, \mathrm{digit}\;j, r_0 (= w_a)\}$ (not two obs inputs, not two guess inputs), so by the helper in `[s2]` we get $\alpha_1 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$.
      - Apply (T1) `allOnes_forcing_plus1` to $J$: $D \le 58$ forces $\alpha_0 = \alpha_1$ (killed by (T4.1)/(T2)), and $D \ge 59$ is refuted at `obs_single_hi i_0 false`.
   5. **Case 3B ($G_{\mathrm{const}}\;c = \emptyset$ and $|G_{\mathrm{obs}}\;c| = 1$, say $G_{\mathrm{obs}}\;c = \{r_o\}$):**
      - Regardless of the index of $r_o \in \mathrm{Fin}\,3$, $r_o$ cannot read any mixed gate (else $r_o$ would use guess), and there are no other gates in $G_{\mathrm{const}} \cup G_{\mathrm{obs}} \cup G_{\mathrm{guess}}$. Hence $r_o$ reads two obs inputs: $W.\mathrm{tr}\;w\;(.gate\;r_o) = \mathrm{boolBin}\;\mathrm{isXor}_o\;o_p\;o_q$.
      - Note that for ANY $Y \in \{o_i, o_p \wedge o_q, o_p \oplus o_q\}$:
        - **(P-zero-hi):** $\exists r \in \mathrm{Fin}\,32,\; Y(\mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r) = \mathrm{false}$ (for $o_i$ and $o_p \wedge o_q$, use `obs_single_hi i/p false`; for $o_p \oplus o_q$, if $p = q$ take $r = 0$, else `hobs.pair_pattern_hi p q false false`).
        - **(P-ne-xor):** for any distinct $x, y \ge 5$, $\neg \forall w,\; Y(w) = w_x \oplus w_y$ (for $o_i$ by (T3); for $o_p \oplus o_q$ by (T4.1); for $o_p \wedge o_q$, on `0..31` $w_x = w_y = 0$ contradicting `hobs.pair_pattern_lo p q true true` or `obs_single_lo p true`).
      - Gate $r_0$ (earliest in $G_{\mathrm{mix}}\;c$) combines a guess input $\alpha_0$ with $Y_0 \in \{o_{i_0}, r_o\}$. `and` is killed by (P-zero-hi) (gives $w_a = 1$ while $Y_0 = 0$); `xor` gives $W.\mathrm{digit}\;w\;\alpha_0 = w_a \oplus Y_0(w)$, and $\alpha_0 \notin J$ by (P-ne-xor).
      - Gate $r_1$ combines $u, v \in \{o_i, r_o, r_0 (= w_a), \mathrm{digit}\;j\}$:
        - If neither $u$ nor $v$ is $r_o$, we get $\alpha_1 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$.
        - If WLOG $u = r_o$, then since $r_o$ does not use guess and $r_1 \in G_{\mathrm{mix}}\;c$, $v \in \{r_0 (= w_a), \mathrm{digit}\;\alpha_1\}$. If $v = w_a$: `and` fails at $w = 2^b$, `xor` gives $r_o = w_b \oplus w_a$, killed by (P-ne-xor). If $v = \mathrm{digit}\;\alpha_1$: `and` killed by (P-zero-hi), `xor` gives $\alpha_1 \notin J$ (by (P-ne-xor)) and $W.\mathrm{digit}\;w\;\alpha_1 = w_b \oplus r_o$.
      - Apply (T1) `allOnes_forcing_plus1` to $J$:
        - If $D \ge 59$: pick $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($r < 32$) with $Y_0(w) = \mathrm{false}$ by (P-zero-hi). All 57 bits of $J$ are `true`, forcing $W.\mathrm{digit}\;w\;\alpha_0 = \mathrm{false}$, contradicting $w_a \oplus Y_0 = 1 \oplus 0 = 1$.
        - If $D \le 58$: $\alpha_0 = \alpha_1$. Check every pair of formulas for $\alpha_0 = \alpha_1$:
          - $(w_a \oplus o_{i_0})$ vs $(w_b \oplus o_{i_1})$ or $(w_b \oplus w_a)$: killed by (T4.1)/(T2).
          - $(w_a \oplus r_o)$ vs $(w_b \oplus r_o)$: cancels $r_o$ to $w_a = w_b$, fails at $w = 2^a$.
          - $(w_a \oplus r_o)$ vs $(w_b \oplus w_a)$: cancels $w_a$ to $r_o = w_b$, killed by (T4.1) (if `xor`) or (T2) (if `and`).
          - $(w_a \oplus o_i)$ vs $(w_b \oplus r_o)$ (or symmetric): rearranges to $r_o \oplus o_i = w_a \oplus w_b$. If $r_o = o_p \oplus o_q$, killed by (T4.1) ($\mathrm{wt}(2^p \oplus 2^q \oplus 2^i) \le 3 \le 5$); if $r_o = o_p \wedge o_q$, killed by (T5) `obs_pair_and_ne_obs`.

4. [s4] [LEMMA] regime57_obs5_twoMix_oneGuess_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `rs.prod ≤ 2 ^ 58`, `∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod)`, `c.size = 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64))`, `(S_guess c).card = 57`, `(S_mix c).card = 2`, `(G_mix c).card = 2`, and `(G_guess c).card = 1`, then `False`.

   **Massive simplification & validity evidence:** Fixed $S_{\mathrm{obs}} = \{0..4\}$, $c.\mathrm{size} = 3$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, $G_{\mathrm{guess}} = \{\gamma\}$, and $G_{\mathrm{mix}} = \{r_0, r_1\}$ (both outputs $a, b \ge 5$). Cleanly splits on whether $\gamma$ is an output (Subcase 4A vs Subcase 4B), handling all 3 gate-index orderings of $\gamma$ uniformly without case-splitting on $\gamma.\mathrm{val}$. Verified on scaled models ($n = 1..4$ pigeonhole, Shape (ii)/(iii.1) surjectivity) in `scratch/verify_card57.py`.

   **Complete Bedrock Proof:**
   1. From `gate_classes_card`, $G_{\mathrm{const}}\;c = G_{\mathrm{obs}}\;c = \emptyset$, $G_{\mathrm{guess}}\;c = \{\gamma\}$, and $G_{\mathrm{mix}}\;c = \{r_0, r_1\}$ with $r_0 < r_1$ outputting distinct $a, b \in S_{\mathrm{mix}}\;c$ ($a, b \ge 5, a \neq b$). Every $k \in S_{\mathrm{guess}}\;c$ satisfies $k \ge 5$.
   2. Because $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, $G_{\mathrm{guess}} = \{\gamma\}$, and $\gamma$ cannot read a mixed gate (else $\gamma$ would use obs), $\gamma$ reads two guess inputs: $W.\mathrm{tr}\;w\;(.gate\;\gamma) = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;(W.\mathrm{digit}\;w\;p)\;(W.\mathrm{digit}\;w\;q)$ for some $p, q : \mathrm{Fin}\,D$.
   3. Because $r_0$ is minimal in $G_{\mathrm{mix}}\;c$ and $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, $r_0$ combines an obs input $o_{i_0}$ with an obs-free wire $u \in \{\mathrm{digit}\;\alpha_0, \mathrm{gate}\;\gamma\}$. By (T2) `obs_and_ne_highBit`, $r_0$ must be `xor`, giving $W.\mathrm{tr}\;w\;u = w_a \oplus o_{i_0}$.
   4. **Subcase 4A ($\gamma$ is NOT an output: $\forall k,\; c.\mathrm{outputs}\;k \neq \mathrm{Wire.gate}\;\gamma$):**
      Every $k \in S_{\mathrm{guess}}\;c$ is a direct guess input, so $J := \mathrm{guessInIndices}\;c$ has $|J| = 57$ (each $j \in J$ equals $w_m$ for $m \in S_{\mathrm{guess}}\;c$, $m \ge 5$).
      - **Branch 4A.1 ($u = \mathrm{digit}\;\alpha_0$):** By (T3), $\alpha_0 \notin J$ and $W.\mathrm{digit}\;w\;\alpha_0 = w_a \oplus o_{i_0}$. Apply (T1) `allOnes_forcing_plus1` to $J$:
        - $D \ge 59$: `obs_single_hi i_0 false` gives $W.\mathrm{digit}\;w\;\alpha_0 = 0 \neq 1 \oplus 0$.
        - $D \le 58$: $\mathrm{Fin}\,D = J \cup \{\alpha_0\}$ ($D = 58$). Inspect $\gamma = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;(\mathrm{digit}\;p)\;(\mathrm{digit}\;q)$:
          - If $\mathrm{isXor}_\gamma = \mathrm{true}$ or $p = q$: then $\gamma$ is a `LinWire2 obs b` wire (in fact $\mathrm{wt}(\mathrm{mask}_O) \le 1$, since $p, q \in J \cup \{\alpha_0\}$). All other wires before $r_1$ ($o_i$, $J$, $\alpha_0$, $r_0 = w_a$) are also `LinWire2 obs b`. By (T4.2) `unified_final_gate_impossible`, $r_1 = w_b$ is impossible!
          - If $\mathrm{isXor}_\gamma = \mathrm{false}$ and $p \neq q$: since $\mathrm{Fin}\,D = J \cup \{\alpha_0\}$ has only one element outside $J$, at least one of $p, q$ belongs to $J$ ($= w_m$, $m \ge 5, m \neq b$). Hence $\gamma$ vanishes on ALL $0..31$ AND at $w = 2^b$! Now check $r_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;x\;y$:
            - If neither $x$ nor $y$ is $\gamma$: (T4.2) kills $r_1$.
            - If both $x, y$ are $\gamma$: impossible syntactically ($\gamma$ does not use obs, contradicting $r_1 \in G_{\mathrm{mix}}\;c$).
            - If WLOG $x = \gamma$: since $r_1 \in G_{\mathrm{mix}}\;c$ and $\gamma$ does not use obs, $y$ MUST use obs, so $y \in \{o_l, r_0 (= w_a)\}$. `and` fails at $w = 2^b$ ($\gamma(2^b) = 0$); `xor` with $r_0 = w_a$ fails at $w = 2^b$ ($0 \oplus 0 \neq 1$); `xor` with $o_l$ fails at `obs_single_lo l true` ($0 \oplus 1 \neq 0$).
      - **Branch 4A.2 ($u = \mathrm{gate}\;\gamma$):** So $\mathrm{boolBin}\;\mathrm{isXor}_\gamma\;(\mathrm{digit}\;p)\;(\mathrm{digit}\;q) = w_a \oplus o_{i_0}$. Cannot have both $p, q \in J$ (else on `obs_single_lo i_0 true`, $0 = 0 \oplus 1$). So at least one of $p, q$ is outside $J$. Apply (T1) `allOnes_forcing_plus1` to $J$:
        - $D \ge 59$: on ALL 32 upper seeds $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($r < 32$), every $j \in J$ is `true` and every $e \notin J$ is `false`, so $\mathrm{digit}\;p$ and $\mathrm{digit}\;q$ — hence $\gamma(w)$ — are CONSTANT on $32..63$, contradicting that $w_a \oplus o_{i_0} = \neg o_{i_0}$ takes both `true` and `false` on $32..63$ (`obs_single_hi`).
        - $D \le 58$: $\mathrm{Fin}\,D = J \cup \{\alpha\}$ for a unique $\alpha \notin J$.
          - If $p = q = \alpha$: `isXor_γ = true` gives $0 = w_a \oplus o_{i_0}$ (fails at `obs_single_lo i_0 true`); `isXor_γ = false` gives $\mathrm{digit}\;\alpha = \gamma = w_a \oplus o_{i_0}$, so every wire before $r_1$ is `LinWire2 obs b`, killed by (T4.2).
          - If WLOG $p = \alpha$ and $q \in J$ ($= w_m$): `isXor_γ = false` gives $\mathrm{digit}\;\alpha \wedge w_m = w_a \oplus o_{i_0}$ (fails at `obs_single_lo i_0 true`, $0 = 1$); `isXor_γ = true` gives $\mathrm{digit}\;\alpha = w_a \oplus w_m \oplus o_{i_0}$ and $\gamma = w_a \oplus o_{i_0}$, so every wire before $r_1$ is `LinWire2 obs b`, killed by (T4.2).
   5. **Subcase 4B ($\gamma$ IS an output $k_0 \in S_{\mathrm{guess}}\;c$, so $k_0 \ge 5, k_0 \neq a, k_0 \neq b$):**
      Let $S' := (S_{\mathrm{guess}}\;c).\mathrm{erase}\;k_0$ ($|S'| = 56$). Every $k \in S'$ is a direct guess input, so $J := \mathrm{guessInIndices}\;c$ has $|J| = 56$ (in bijection with $S'$). We have $w_{k_0} = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;(\mathrm{digit}\;p)\;(\mathrm{digit}\;q)$.
      - **If $\mathrm{isXor}_\gamma = \mathrm{false}$ ($w_{k_0} = \mathrm{digit}\;p \wedge \mathrm{digit}\;q$):**
        Neither $p$ nor $q$ can lie in $J$ (if $p \in J$ gives $w_m$, $m \neq k_0$, test at $w = 2^{k_0}$: $1 = 0 \wedge \cdot$).
        - *Shape (i) ($p = q = \beta \notin J$):* $\mathrm{digit}\;\beta = w_{k_0}$. Set $J' := \mathrm{insert}\;\beta\;J$ ($|J'| = 57$, covering all of $S_{\mathrm{guess}}\;c$), and $\gamma$ evaluates identically to $w_{k_0}$. Then $r_0$ cannot have $u = \gamma$ or $u \in J'$ (by (T3)), so $r_0$ gives $\alpha_0 \notin J'$ with $\mathrm{digit}\;\alpha_0 = w_a \oplus o_{i_0}$. Likewise $r_1$ cannot read two obs-free wires (syntactically $r_1 \in G_{\mathrm{mix}}\;c$) and cannot combine $o_i$ or $r_0 = w_a$ with $J' \cup \{\gamma\}$ (killed by (T2), (T3), and $w = 2^b$), so $r_1$ gives $\alpha_1 \notin J'$ with $\mathrm{digit}\;\alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$. Apply (T1) `allOnes_forcing_plus1` to $J'$ ($|J'| = 57$): $D \le 58$ forces $\alpha_0 = \alpha_1$ (killed by (T4.1)/(T2)); $D \ge 59$ refuted at `obs_single_hi i_0 false`.
        - *Shape (i') ($p \neq q$, both $\notin J$):*
          - If $D \ge 59$: at $w = \mathrm{allOnes}_{64}$, all 56 bits of $J$ are `true` and $w_{k_0} = 1$ forces $\mathrm{digit}\;p = \mathrm{digit}\;q = \mathrm{true}$, so $J \cup \{p, q\} \subseteq \mathrm{trueBits}\;rs\;(W.\mathrm{guess}\;\mathrm{allOnes}_{64})$ has size $58$. Since $D \ge 59$, either $|\mathrm{trueBits}| = 58 < D$ (`hsupp` gives $2^{58} < rs.\mathrm{prod} \le 2^{58}$) or $|\mathrm{trueBits}| \ge 59$ (`hsupp` gives $2^{59} \le rs.\mathrm{prod} \le 2^{58}$), contradiction!
          - If $D \le 58$: $\mathrm{Fin}\,D = J \cup \{p, q\}$ ($D = 58$). In $r_0$ ($u = w_a \oplus o_{i_0}$), $u$ cannot be in $J$ or $\gamma = w_{k_0}$ (by (T3)), so WLOG $u = \mathrm{digit}\;p$, giving $\mathrm{digit}\;p = w_a \oplus o_{i_0}$. At `obs_single_hi i_0 true`, $w_a = w_{k_0} = o_{i_0} = 1$, so $\mathrm{digit}\;p = 1 \oplus 1 = 0$, contradicting $1 = w_{k_0} = \mathrm{digit}\;p \wedge \mathrm{digit}\;q = 0$!
      - **If $\mathrm{isXor}_\gamma = \mathrm{true}$ ($w_{k_0} = \mathrm{digit}\;p \oplus \mathrm{digit}\;q$):**
        Cannot have $p = q$ (gives $w_{k_0} = 0$, fails at $2^{k_0}$) or both $p, q \in J$ (fails at $2^{k_0}$: $1 = 0 \oplus 0$).
        - *Shape (ii) (one outside $J$, say $\beta := p \notin J$, and $q \in J$ with $\mathrm{digit}\;q = w_m$, $m \in S'$):*
          $\mathrm{digit}\;\beta = w_{k_0} \oplus w_m$.
          - In $r_0$ ($u = w_a \oplus o_{i_0}$): every wire in $J \cup \{\gamma, \beta\}$ is a pure-seed XOR of high bits in $S_{\mathrm{guess}}\;c$ (not containing $a$), so $u \in J \cup \{\gamma, \beta\}$ is killed by (T4.1). Thus $u = \mathrm{digit}\;\alpha_0$ with $\alpha_0 \notin J \cup \{\beta\}$ and $\mathrm{digit}\;\alpha_0 = w_a \oplus o_{i_0}$.
          - In $r_1$ ($w_b = \mathrm{boolBin}\;\mathrm{isXor}_1\;x\;y$): every wire in $\{o_i, J, \gamma, \beta, r_0 = w_a, \alpha_0\}$ is `LinWire2 obs b`, so by (T4.2) at least one of $x, y$ is a new guess input $\alpha_1 \notin J \cup \{\beta, \alpha_0\}$. Because $r_1 \in G_{\mathrm{mix}}\;c$ must use obs syntactically and guess inputs/$\gamma$ do NOT use obs, the other argument lies in $\{o_{i_1}, r_0 (= w_a)\}$. `and` fails ((T2) or $2^b$); `xor` gives $\mathrm{digit}\;\alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$.
          - Now $J \cup \{\beta, \alpha_0, \alpha_1\}$ has size $56 + 3 = 59$, so $D \ge 59$!
            - If $\mathrm{digit}\;\alpha_1 = w_b \oplus o_{i_1}$: pick $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($r < 32$) with $o_{i_0}(w) = o_{i_1}(w) = \mathrm{false}$ (`hobs.pair_pattern_hi` if $i_0 \neq i_1$, `obs_single_hi` if $i_0 = i_1$). Then $J \cup \{\alpha_0, \alpha_1\} \subseteq \mathrm{trueBits}\;rs\;(W.\mathrm{guess}\;w)$ has size $58 < 59 \le D$, contradicting `hsupp`!
            - If $\mathrm{digit}\;\alpha_1 = w_b \oplus w_a$: apply (T6) `pigeonhole_58_plus_1` with $T = (S' \to \mathrm{Bool}) \times \mathrm{Bool} \times \mathrm{Bool}$ ($|T| = 2^{56} \cdot 4 = 2^{58}$), $\hat P(g) := (\lambda k \Rightarrow \mathrm{digitBits}\;rs\;g\;j_k,\; \mathrm{digitBits}\;rs\;g\;\beta,\; \mathrm{digitBits}\;rs\;g\;\alpha_1)$ (so $P(w) = (\lambda k \Rightarrow w_k,\; w_{k_0} \oplus w_m,\; w_b \oplus w_a)$), and $\hat q(g) := \mathrm{digitBits}\;rs\;g\;\alpha_0$ (so $\hat q(W.\mathrm{guess}\;w) = w_a \oplus o_{i_0}(w)$).
              *Surjectivity of $P$:* given $(f, d_1, d_2) \in T$, note $m \in S'$ and $k_0, a, b \notin S'$ are pairwise distinct; set $w = \mathrm{BitVec.ofFnLE}$ with $w_k = f(k)$ ($k \in S'$), $w_{k_0} = d_1 \oplus f(m)$, $w_a = \mathrm{false}$, $w_b = d_2$, and $\mathrm{false}$ elsewhere; then $P(w) = (f, d_1, d_2)$.
              *Separating witnesses on $t_0 = (0, \mathrm{false}, \mathrm{false})$:* take $w_0$ from `obs_single_lo i_0 false` and $w_1$ from `obs_single_lo i_0 true` (on $0..31$, all bits $\ge 5$ vanish, so $P(w_0) = P(w_1) = t_0$, while $\hat q(W.\mathrm{guess}\;w_0) = o_{i_0}(w_0) = \mathrm{false}$ and $\hat q(W.\mathrm{guess}\;w_1) = o_{i_0}(w_1) = \mathrm{true}$). By (T6), $2^{58} + 1 \le rs.\mathrm{prod} \le 2^{58}$, contradiction!
        - *Shape (iii) (both $p, q \notin J$, $p \neq q$):*
          In $r_0$ ($u = w_a \oplus o_{i_0}$), $u$ cannot be in $J$ or $\gamma = w_{k_0}$ (by (T3)), so $u = \mathrm{digit}\;u'$ for some $u' \notin J$ with $\mathrm{digit}\;u' = w_a \oplus o_{i_0}$.
          - *Subcase (iii.2) ($u' \notin \{p, q\}$):* $D \ge |J \cup \{p, q, u'\}| = 59$. At `obs_single_hi i_0 false`, all $56$ bits of $J$ are `true`, $\mathrm{digit}\;u' = 1 \oplus 0 = 1$, and $\mathrm{digit}\;p \oplus \mathrm{digit}\;q = w_{k_0} = 1$ forces at least one of $\mathrm{digit}\;p, \mathrm{digit}\;q$ to be `true`, giving $|\mathrm{trueBits}| \ge 58$ with $D \ge 59$, contradicting `hsupp`!
          - *Subcase (iii.1) ($u' \in \{p, q\}$, WLOG $u' = p$):* Then $\mathrm{digit}\;p = w_a \oplus o_{i_0}$ and $\mathrm{digit}\;q = w_{k_0} \oplus w_a \oplus o_{i_0}$. Every wire in $\{o_i, J, \gamma, r_0 = w_a, p, q\}$ is `LinWire2 obs b`, so by (T4.2) $r_1$ must read a new guess input $\alpha_1 \notin J \cup \{p, q\}$ ($D \ge 59$) paired with $v \in \{o_{i_1}, r_0 (= w_a)\}$ (syntactic `wireUsesObs` forbids pairing with $p, q, \gamma, J$). `and` fails ((T2) or $2^b$); `xor` gives $\mathrm{digit}\;\alpha_1 = w_b \oplus o_{i_1}$ (killed on $32..63$ with $o_{i_0} = o_{i_1} = 0$ via `hsupp` on $J \cup \{p, \alpha_1\}$) or $\mathrm{digit}\;\alpha_1 = w_b \oplus w_a$ (killed by (T6) `pigeonhole_58_plus_1` on $\hat P(g) := (\lambda k \Rightarrow \mathrm{digitBits}\;rs\;g\;j_k,\; \mathrm{digitBits}\;rs\;g\;p \oplus \mathrm{digitBits}\;rs\;g\;q,\; \mathrm{digitBits}\;rs\;g\;\alpha_1)$, giving $P(w) = (\lambda k \Rightarrow w_k,\; w_{k_0},\; w_b \oplus w_a)$ — surjective via $w_{k_0} = d_1, w_a = 0, w_b = d_2$ — and $\hat q(g) := \mathrm{digitBits}\;rs\;g\;p$ separated by `obs_single_lo i_0 false`/`true`).

5. [s5] [LEMMA] regime57_obs5_threeMix_gate0Out_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `rs.prod ≤ 2 ^ 58`, `∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod)`, `c.size = 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64))`, `(S_guess c).card = 57`, `(S_mix c).card = 2`, `G_mix c = Finset.univ`, and `∃ a : Fin 64, c.outputs a = Wire.gate ⟨0, by omega⟩`, then `False`.

   **Massive simplification & validity evidence:** Fixes $G_{\mathrm{mix}} = \mathrm{univ}$, $|J| = 57$, $S_{\mathrm{obs}} = \{0..4\}$, and gate `0` already pinned as output $a \ge 5$, so gate `0` immediately yields $\alpha_0 \notin J$ with $\mathrm{digit}\;\alpha_0 = w_a \oplus o_{i_0}$ and reduces $D \ge 59$ in 3 lines, leaving only Choice `(0, 1)` and the concrete $D = 58$ 27-triple classification for Choice `(0, 2)` (verified exhaustively in `scratch/verify_card57.py`).

   **Complete Bedrock Proof:**
   1. From `G_mix c = Finset.univ`, `G_guess c = ∅`, so $J := \mathrm{guessInIndices}\;c$ has $|J| = 57$ covering $S_{\mathrm{guess}}\;c$ (all $\ge 5$). Let $r_0 = \langle 0, \_\rangle$, $r_1 = \langle 1, \_\rangle$, $r_2 = \langle 2, \_\rangle$.
   2. Let $a$ satisfy $c.\mathrm{outputs}\;a = \mathrm{Wire.gate}\;r_0$ (so $a \in S_{\mathrm{mix}}\;c$, $a \ge 5$). Since $|S_{\mathrm{mix}}\;c| = 2$ and `hinj`, there is a unique $b \in S_{\mathrm{mix}}\;c$ with $b \neq a$ ($b \ge 5$), and $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_1$ or $\mathrm{Wire.gate}\;r_2$.
   3. Gate $r_0$ reads one obs input and one guess input, giving $\alpha_0 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_0 = w_a \oplus o_{i_0}$ (by (T2) and (T3)).
   4. Apply (T1) `allOnes_forcing_plus1` to $J$:
      - If $D \ge 59$: `obs_single_hi i_0 false` gives $w$ where all 57 bits of $J$ are `true`, forcing $\mathrm{digit}\;\alpha_0 = \mathrm{false}$, contradicting $w_a \oplus o_{i_0} = 1 \oplus 0 = 1$.
      - Thus $D \le 58$, so $D = 58$ and $\mathrm{Fin}\,D = J \cup \{\alpha_0\}$!
   5. **Case 5A ($c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_1$, Choice `(0, 1)`):**
      Every wire available to $r_1$ ($\{o_i, J, \alpha_0 = w_a \oplus o_{i_0}, r_0 = w_a\}$) is `LinWire2 obs b`! By (T4.2) `unified_final_gate_impossible`, $r_1 = w_b$ is immediately impossible!
   6. **Case 5B ($c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_2$, Choice `(0, 2)`):**
      Let $L_0 = \{o_i,\; w_m\;(m \in S_{\mathrm{guess}}\;c \cup \{a\}),\; \alpha_0 = w_a \oplus o_{i_0}\}$ be the wires available to $r_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;x\;y$ ($x, y \in L_0$), and $r_2 = \mathrm{boolBin}\;\mathrm{isXor}_2\;u_2\;v_2$ ($u_2, v_2 \in L_0 \cup \{r_1\}$). Notice every wire in $L_0$ is `LinWire2 obs b` (with $\mathrm{wt}(\mathrm{mask}_O) \le 1$).
      - **If $\mathrm{isXor}_1 = \mathrm{true}$ ($r_1 = x \oplus y$):** Then $r_1$ is ALSO `LinWire2 obs b` (since $\mathrm{wt}(\mathrm{mask}_{O,x} \oplus \mathrm{mask}_{O,y}) \le 1 + 1 = 2$)! By (T4.2) `unified_final_gate_impossible`, $r_2 = w_b$ is immediately impossible!
      - **If $\mathrm{isXor}_1 = \mathrm{false}$ ($r_1 = x \wedge y$, $x, y \in L_0$):**
        - If $\mathrm{isXor}_2 = \mathrm{false}$ ($w_b = u_2 \wedge v_2$): if $u_2 \in L_0$ or $v_2 \in L_0$, that wire is `LinWire2 obs b`, so as in (T4.2) it vanishes on some seed where $w_b = 1$; if $u_2 = v_2 = r_1$, then $w_b = x \wedge y$ and $x \in L_0$ vanishes on some seed where $w_b = 1$. Contradiction!
        - If $\mathrm{isXor}_2 = \mathrm{true}$ ($w_b = u_2 \oplus v_2$): if $u_2, v_2 \in L_0$ or $u_2 = v_2 = r_1$, then $w_b$ is a linear XOR of $\le 2$ wires in $L_0$, killed by (T4.2). Otherwise WLOG $u_2 = r_1 = x \wedge y$ and $v_2 = z \in L_0$, so $w_b = (x \wedge y) \oplus z$ with $x, y, z \in L_0$. Classify each wire in $L_0$ as **P** ($w_m$, $m \in S_{\mathrm{guess}} \cup \{a\}$, vanishes on $0..31$ and at $2^b$), **O** ($o_q$), or **A** ($\alpha_0 = w_a \oplus o_{i_0}$):
          1. *At least one of $x, y$ is P:* Then $x \wedge y = 0$ on $0..31$ and at $2^b$. If $z$ is P, test at $2^b$ ($1 = 0 \oplus 0$). If $z$ is O ($o_l$), test at `obs_single_lo l true` ($0 = 0 \oplus 1$). If $z$ is A ($\alpha_0$), test at `obs_single_lo i_0 true` ($0 = 0 \oplus 1$).
          2. *Both $x, y$ are A:* $x \wedge y = \alpha_0 \wedge \alpha_0 = \alpha_0 \in L_0$, so $w_b = \alpha_0 \oplus z$ is killed by (T4.2).
          3. *Both $x, y$ are O ($o_p, o_q$):* $w_b = (o_p \wedge o_q) \oplus z$.
             - $z$ is P ($w_m$): on $0..31$, $o_p \wedge o_q = 0$, contradicting `hobs.pair_pattern_lo p q true true` (or `obs_single_lo p true` if $p = q$).
             - $z$ is O ($o_l$): `hobs.pair_not_imp_hi_b false l p` gives $r \in \mathrm{Fin}\,64$ with $o_p(\mathrm{seed64}\;r) = \mathrm{false}$ and $(o_l \oplus [32 \le r]) = \mathrm{true}$, contradicting $(0 \wedge o_q) \oplus o_l = [32 \le r] = w_b$.
             - $z$ is A ($\alpha_0 = w_a \oplus o_{i_0}$): rearranges to $(o_p \wedge o_q) \oplus o_{i_0} = w_b \oplus w_a$, killed by (T5) `obs_pair_and_ne_obs`.
          4. *One of $x, y$ is A ($\alpha_0 = w_a \oplus o_{i_0}$) and the other is O ($o_q$):* $w_b = ((w_a \oplus o_{i_0}) \wedge o_q) \oplus z$.
             - $z$ is P ($w_m$): on $0..31$, $w_a = w_b = w_m = 0$, so $o_{i_0} \wedge o_q = 0$ on $0..31$, contradicting `hobs.pair_pattern_lo` / `obs_single_lo`.
             - $z$ is O ($o_l$): `hobs.pair_not_imp_hi_b false l q` gives $r \in \mathrm{Fin}\,64$ with $o_q(\mathrm{seed64}\;r) = \mathrm{false}$ and $(o_l \oplus [32 \le r]) = \mathrm{true}$, contradicting $(\cdot \wedge 0) \oplus o_l = [32 \le r] = w_b$.
             - $z$ is A ($\alpha_0$): $w_b = (\alpha_0 \wedge o_q) \oplus \alpha_0 = \alpha_0 \wedge \neg o_q = (w_a \oplus o_{i_0}) \wedge \neg o_q$. At `obs_single_hi i_0 true`, $w_b = w_a = o_{i_0} = 1$, giving $1 = (1 \oplus 1) \wedge \neg o_q = 0$, contradiction!

6. [s6] [LEMMA] regime57_obs5_threeMix_gate0Unused_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `rs.prod ≤ 2 ^ 58`, `∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod)`, `c.size = 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64))`, `(S_guess c).card = 57`, `(S_mix c).card = 2`, `G_mix c = Finset.univ`, and `∀ k : Fin 64, c.outputs k ≠ Wire.gate ⟨0, by omega⟩`, then `False`.

   **Massive simplification & validity evidence:** Fixes $G_{\mathrm{mix}} = \mathrm{univ}$, $|J| = 57$, $S_{\mathrm{obs}} = \{0..4\}$, and pins gates `1` and `2` as the two mixed outputs $a, b \ge 5$ with gate `0` unused (`r_0 = boolBin isXor_0 o_{i_0} (digit j_0)`). Splits cleanly on $j_0 \in J$ vs $j_0 \notin J$. Includes our tightened, fully rigorous refutation of the nonlinear $j_0 \in J, \mathrm{isXor}_0 = \mathrm{false}, u = r_0$ case (where $\alpha_1 = w_a \oplus (o_{i_0} \wedge w_{m_0})$ is NOT linear, refuted via joint vanishing on $0..31$ and $2^b$) and the 4-state elimination for $j_0 \notin J, D \le 58$. Verified in `scratch/verify_card57.py`.

   **Complete Bedrock Proof:**
   1. From `G_mix c = Finset.univ`, `G_guess c = ∅`, so $J := \mathrm{guessInIndices}\;c$ has $|J| = 57$ covering $S_{\mathrm{guess}}\;c$ (all $\ge 5$). Let $r_0 = \langle 0, \_\rangle$, $r_1 = \langle 1, \_\rangle$, $r_2 = \langle 2, \_\rangle$.
   2. Since $|S_{\mathrm{mix}}\;c| = 2$, `hinj`, and `r_0` is not an output, BOTH $r_1$ and $r_2$ MUST be outputs of distinct $a, b \in S_{\mathrm{mix}}\;c$ ($a, b \ge 5, a \neq b$): $c.\mathrm{outputs}\;a = \mathrm{Wire.gate}\;r_1$ and $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_2$.
   3. Gate $r_0$ is mixed and reads only inputs: $W.\mathrm{tr}\;w\;(.gate\;r_0) = \mathrm{boolBin}\;\mathrm{isXor}_0\;o_{i_0}\;(W.\mathrm{digit}\;w\;j_0)$ for some $i_0 \in \mathrm{Fin}\,64$, $j_0 \in \mathrm{Fin}\,D$. Split on $j_0 \in J$ vs $j_0 \notin J$:

   4. **Case 6A ($j_0 \in J$, so $W.\mathrm{digit}\;w\;j_0 = w_{m_0}$ for $m_0 \in S_{\mathrm{guess}}\;c$, $m_0 \ge 5, m_0 \neq a, m_0 \neq b$):**
      - First check that $r_1$ ($w_a = \mathrm{boolBin}\;\mathrm{isXor}_1\;u\;v$) CANNOT have both $u, v \in \{o_i, J, r_0\}$:
        - If $\mathrm{isXor}_0 = \mathrm{true}$: every wire in $\{o_i, J, r_0 = o_{i_0} \oplus w_{m_0}\}$ is `LinWire2 obs a`, killed immediately by (T4.2)!
        - If $\mathrm{isXor}_0 = \mathrm{false}$ ($r_0 = o_{i_0} \wedge w_{m_0}$, which vanishes on $0..31$ and at $2^a$): `and` fails (every $o_i$ vanishes on some $32..63$, every $w_m$ and $r_0$ vanish at $2^a$); `xor` fails because $(o_i, o_{i'})$ is impossible syntactically, $(w_m/r_0, w_{m'}/r_0)$ vanishes at $2^a$, and $(o_i, w_m/r_0)$ forces $o_i = 0$ on $0..31$ (`obs_single_lo i true`)!
      - Therefore $r_1$ MUST read an extra guess input $\alpha_1 \notin J$ paired with an obs-using wire $u \in \{o_i, r_0\}$.
        - `isXor_1 = false` (`and`): fails for $u = o_i$ by (T2); for $u = o_{i_0} \wedge w_{m_0}$ at $w = 2^a$; for $u = o_{i_0} \oplus w_{m_0}$ at `obs_single_hi i_0 true` ($1 \oplus 1 = 0 \neq 1$).
        - Thus `isXor_1 = true` (`xor`), giving $W.\mathrm{digit}\;w\;\alpha_1 = w_a \oplus u(w)$.
      - Apply (T1) `allOnes_forcing_plus1` to $J$:
        - **If $D \ge 59$:** Pick $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($r < 32$) with $u(w) = \mathrm{false}$ (`obs_single_hi i false` if $u = o_i$; `obs_single_hi i_0 false` if $u = o_{i_0} \wedge w_{m_0}$; `obs_single_hi i_0 true` if $u = o_{i_0} \oplus w_{m_0}$). All 57 bits of $J$ are `true`, forcing $\mathrm{digit}\;\alpha_1 = \mathrm{false}$, contradicting $w_a \oplus u = 1 \oplus 0 = 1$.
        - **If $D \le 58$:** $\mathrm{Fin}\,D = J \cup \{\alpha_1\}$ ($D = 58$). Refute $r_2$ ($w_b = \mathrm{boolBin}\;\mathrm{isXor}_2\;x\;y$, $x, y \in \{o_l, J, r_0, r_1 (= w_a), \alpha_1\}$):
          - *If $\mathrm{isXor}_0 = \mathrm{true}$:* $r_0 = o_{i_0} \oplus w_{m_0}$ and $\alpha_1 = w_a \oplus u$ are BOTH `LinWire2 obs b` ($\mathrm{wt}(\mathrm{mask}_O) = 1$), so every wire before $r_2$ is `LinWire2 obs b`, killed by (T4.2)!
          - *If $\mathrm{isXor}_0 = \mathrm{false}$ ($r_0 = o_{i_0} \wedge w_{m_0}$) and $u = r_0$:* Then $\alpha_1 = w_a \oplus (o_{i_0} \wedge w_{m_0})$! Notice that EVERY wire in $Z := \{w_m\;(m \in S_{\mathrm{guess}}\;c),\; r_1 (= w_a),\; r_0 (= o_{i_0} \wedge w_{m_0}),\; \alpha_1 (= w_a \oplus (o_{i_0} \wedge w_{m_0}))\}$ evaluates to `false` BOTH on ALL $0..31$ AND at $w = 2^b$!
            - `isXor_2 = false` (`and`): every $o_l$ vanishes on some $32..63$ (`obs_single_hi`), and every wire in $Z$ vanishes at $2^b$.
            - `isXor_2 = true` (`xor`): $(o_l, o_{l'})$ is impossible syntactically ($r_2 \in G_{\mathrm{mix}}\;c$); $(Z, Z)$ gives $0 \oplus 0 \neq 1$ at $w = 2^b$; $(o_l, Z)$ gives $o_l \oplus 0 = 0$ on $0..31$, contradicting `obs_single_lo l true`!
          - *If $\mathrm{isXor}_0 = \mathrm{false}$ ($r_0 = o_{i_0} \wedge w_{m_0}$) and $u = o_i$:* Then $\alpha_1 = w_a \oplus o_i$ IS `LinWire2 obs b`!
            - `isXor_2 = false` (`and`): $r_0$ vanishes at $2^b$, and every wire in $\{o_l, J, w_a, \alpha_1\}$ is `LinWire2 obs b` hence vanishes on some seed with $w_b = 1$.
            - `isXor_2 = true` (`xor`): if neither $x$ nor $y$ is $r_0$ (or both are $r_0$), $r_0$ cancels and (T4.2) kills $r_2$. If WLOG $x = r_0$ and $y \in \{o_l, J, w_a, \alpha_1\}$: $y \in J \cup \{w_a\}$ fails at $2^b$ ($0 \oplus 0 \neq 1$); $y = o_l$ fails at `obs_single_lo l true` ($0 \oplus 1 \neq 0$); $y = \alpha_1 = w_a \oplus o_i$ fails at `obs_single_lo i true` ($0 \oplus (0 \oplus 1) \neq 0$).

   5. **Case 6B ($j_0 \notin J$):** Apply (T1) `allOnes_forcing_plus1` to $J$:
      - **Subcase 6B.1 ($D \ge 59$):** Whenever all 57 bits of $J$ are `true`, EVERY $e \notin J$ (including $j_0$) is `false`! In particular, this holds for $w_0 := \mathrm{allOnes}_{64} \oplus 2^a$, $w_1 := \mathrm{allOnes}_{64}$, and every upper seed $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ ($r < 32$). Write $r_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;u\;v$ ($w_a$).
        - *If $\mathrm{isXor}_0 = \mathrm{false}$ ($r_0 = o_{i_0} \wedge \mathrm{digit}\;j_0$):* On both $w_0$ and $w_1$, every $j \in J$ is `true`, every $e \notin J$ is `false`, and $r_0 = o_{i_0} \wedge \mathrm{false} = \mathrm{false}$. Hence if neither $u$ nor $v$ is an obs input $o_i$, $r_1(w_0) = r_1(w_1)$, contradicting $w_a(w_0) = 0 \neq 1 = w_a(w_1)$! Thus WLOG $u = o_i$. Now on $32..63$, $w_a = \mathrm{true}$ and $v$ evaluates to `true` ($v \in J$), `false` ($v \notin J$ or $v = r_0$), or $o_j$: in every case $\mathrm{boolBin}\;\mathrm{isXor}_1\;o_i\;v$ fails to be identically `true` on $32..63$ (`obs_single_hi` / `hobs.pair_pattern_hi`).
        - *If $\mathrm{isXor}_0 = \mathrm{true}$ ($r_0 = o_{i_0} \oplus \mathrm{digit}\;j_0$):* On $32..63$, $\mathrm{digit}\;j_0 = \mathrm{false}$, so $r_0 = o_{i_0}$. Since $r_1 \in G_{\mathrm{mix}}\;c$ uses obs, WLOG $u \in \{o_i, r_0\}$ evaluates to some $o_p$ on $32..63$, while $v$ evaluates to `true`, `false`, or some $o_q$. Again $\mathrm{boolBin}\;\mathrm{isXor}_1\;o_p\;v$ cannot be identically `true` on $32..63$, contradiction!
      - **Subcase 6B.2 ($D \le 58$):** $\mathrm{Fin}\,D = J \cup \{j_0\}$ ($D = 58$). Analyze $r_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;u\;v$ ($w_a$) over $\{o_i, J, \mathrm{digit}\;j_0, r_0\}$ (since $r_1 \in G_{\mathrm{mix}}\;c$, $\{u, v\}$ cannot be $\{o_i, o_{i'}\}$ or a pair from $J \cup \{\mathrm{digit}\;j_0\}$):
        1. $\{o_i, w_k\}$ ($k \in S_{\mathrm{guess}}$): `and` by (T2); `xor` by (T3).
        2. $\{o_i, \mathrm{digit}\;j_0\}$: `and` by (T2); `xor` gives **State (1):** $\mathrm{digit}\;j_0 = w_a \oplus o_i$.
        3. $\{r_0, o_i\}$: `and` by (T2); `xor` with $\mathrm{isXor}_0 = \mathrm{false}$ gives $w_a = (o_{i_0} \wedge \mathrm{digit}\;j_0) \oplus o_i$, killed by `hobs.pair_not_imp_hi_b false i i_0`; `xor` with $\mathrm{isXor}_0 = \mathrm{true}$ gives **State (2):** $\mathrm{digit}\;j_0 = w_a \oplus o_i \oplus o_{i_0}$ and $r_0 = w_a \oplus o_i$.
        4. $\{r_0, w_k\}$ ($k \in S_{\mathrm{guess}}$): `and` fails at $w = 2^a$; `xor` with $\mathrm{isXor}_0 = \mathrm{true}$ gives **State (3):** $\mathrm{digit}\;j_0 = w_a \oplus w_k \oplus o_{i_0}$ and $r_0 = w_a \oplus w_k$; `xor` with $\mathrm{isXor}_0 = \mathrm{false}$ gives **State (4):** $o_{i_0} \wedge \mathrm{digit}\;j_0 = w_a \oplus w_k$ and $r_0 = w_a \oplus w_k$.
        5. $\{r_0, \mathrm{digit}\;j_0\}$: all 4 pairs $(\mathrm{isXor}_0, \mathrm{isXor}_1)$ simplify to $o_{i_0} \wedge \mathrm{digit}\;j_0$ (killed by (T2)), $\neg o_{i_0} \wedge \mathrm{digit}\;j_0$ (killed at `obs_single_hi i_0 true`), or $o_{i_0}$ (killed by (T2) `obs_ne_highBit`).
        6. $\{r_0, r_0\}$: `xor` gives $0$ (fails at $2^a$); `and` gives $r_0 = w_a$, where $\mathrm{isXor}_0 = \mathrm{false}$ fails by (T2) and $\mathrm{isXor}_0 = \mathrm{true}$ gives $\mathrm{digit}\;j_0 = w_a \oplus o_{i_0}$ and $r_0 = w_a$ (special case of State (1) with $\mathrm{isXor}_0 = \mathrm{true}$, or directly killed since every wire before $r_2$ is `LinWire2 obs b`!).
        Now refute $r_2 = \mathrm{boolBin}\;\mathrm{isXor}_2\;x\;y$ ($w_b$, $b \ge 5, b \neq a, b \notin S_{\mathrm{guess}}\;c$) in each surviving state:
        - **State (1) with $\mathrm{isXor}_0 = \mathrm{true}$, State (2), and State (3):** Every wire in $\{o_l, J, r_0, r_1 (= w_a), \mathrm{digit}\;j_0\}$ is `LinWire2 obs b` (with $\mathrm{wt}(\mathrm{mask}_O) \le 2$)! Killed immediately in ONE stroke by (T4.2) `unified_final_gate_impossible`!
        - **State (1) with $\mathrm{isXor}_0 = \mathrm{false}$** ($\mathrm{digit}\;j_0 = w_a \oplus o_i$, $r_0 = o_{i_0} \wedge (w_a \oplus o_i)$, $r_1 = w_a$):
          - `isXor_2 = false` (`and`): $r_0$ vanishes at `obs_single_hi i_0 false`, and every wire in $\{o_l, J, w_a, \mathrm{digit}\;j_0\}$ is `LinWire2 obs b` hence vanishes on some seed with $w_b = 1$.
          - `isXor_2 = true` (`xor`): if neither $x$ nor $y$ is $r_0$ (or both are $r_0$), (T4.2) kills $r_2$. If WLOG $x = r_0$ and $y = z \in \{o_l, J, w_a, \mathrm{digit}\;j_0\}$:
            - $z = o_l$: `hobs.pair_not_imp_hi_b false l i_0` gives $r \in \mathrm{Fin}\,64$ with $o_{i_0}(\mathrm{seed64}\;r) = 0$ and $(o_l \oplus [32 \le r]) = 1$, contradicting $0 \oplus o_l = w_b$.
            - $z \in J \cup \{w_a\}$: on $0..31$, $w_a = w_b = z = 0$, forcing $o_{i_0} \wedge o_i = 0$ on $0..31$, contradicting `hobs.pair_pattern_lo` / `obs_single_lo`.
            - $z = \mathrm{digit}\;j_0 = w_a \oplus o_i$: $w_b = (o_{i_0} \wedge (w_a \oplus o_i)) \oplus (w_a \oplus o_i) = \neg o_{i_0} \wedge (w_a \oplus o_i)$; at `obs_single_hi i true`, $w_b = w_a = o_i = 1$, giving $1 = \neg o_{i_0} \wedge 0 = 0$, contradiction!
        - **State (4)** ($o_{i_0} \wedge \mathrm{digit}\;j_0 = w_a \oplus w_k$, $r_0 = w_a \oplus w_k$, $r_1 = w_a$, with $a, b, k \ge 5$ pairwise distinct):
          - If neither $x$ nor $y$ is $\mathrm{digit}\;j_0$: every wire in $\{o_l, J, r_0, r_1\}$ is `LinWire2 obs b` ($\mathrm{wt}(\mathrm{mask}_O) \le 1$), killed by (T4.2)!
          - So WLOG $x = \mathrm{digit}\;j_0$. Because $r_2 \in G_{\mathrm{mix}}\;c$ uses obs syntactically and $\mathrm{digit}\;j_0$ does not, $y \in \{o_l, r_0 (= w_a \oplus w_k), r_1 (= w_a)\}$.
          - `isXor_2 = false` (`and`): $y = o_l$ killed by (T2); $y = r_1$ and $y = r_0$ fail at $w = 2^b$ ($w_a(2^b) = w_k(2^b) = 0$).
          - `isXor_2 = true` (`xor`):
            - $y = r_1 (= w_a)$: $\mathrm{digit}\;j_0 = w_b \oplus w_a$, so $o_{i_0} \wedge (w_b \oplus w_a) = w_a \oplus w_k$. Test at $w = 2^a \oplus 2^b$ ($w_a = 1, w_b = 1, w_k = 0$): $o_{i_0} \wedge 0 = 1$, contradiction!
            - $y = r_0 (= w_a \oplus w_k)$: $\mathrm{digit}\;j_0 = w_b \oplus w_a \oplus w_k$, so $o_{i_0} \wedge (w_b \oplus w_a \oplus w_k) = w_a \oplus w_k$. Test at $w = 2^a \oplus 2^b$ ($w_a = 1, w_b = 1, w_k = 0$): $o_{i_0} \wedge 0 = 1$, contradiction!
            - $y = o_l$: $\mathrm{digit}\;j_0 = w_b \oplus o_l$, so $o_{i_0} \wedge (w_b \oplus o_l) = w_a \oplus w_k$. Pick $r \in \mathrm{Fin}\,32$ with $o_{i_0}(\mathrm{ofNat}_{64}\;r) = o_l(\mathrm{ofNat}_{64}\;r) = \mathrm{true}$ (`hobs.pair_pattern_lo` if $i_0 \neq l$, `obs_single_lo` if $i_0 = l$). Since $w_a = w_b = w_k = 0$ on $0..31$, $1 \wedge (0 \oplus 1) = 0 \oplus 0$, contradiction!

7. [s7] [ELEM] Combine s1–s6 to discharge `regime_card57_impossible`.

   From `[s1]`, dispatch Branch A to `[s2]`, Branch B1 to `[s3]`, Branch B2 to `[s4]`, Branch B3a to `[s5]`, and Branch B3b to `[s6]`. Every branch derives `False`. QED.

## 4. Supporting Evidence & Positive Test Cases

All lemmas, mixed-radix bounds, scaled pigeonhole models, and finite case tables were verified independently in `scratch/verify_card57.py` against the actual 64-seed table `obsTable11` of `decorationObs 1 1`:

### 4.1 Observation-Table Exclusion Checks on `obsTable11`
- `low5`: verified $(o(w))_j = w_j$ for all $j < 5$ across all 64 rows of `seed64`.
- `obs_xor_ne_any_distinct_bits` (T3): verified across all $64$ obs bits $i$ and all distinct pairs $(a, m)$ drawn from $\{0,1,2,3,4,5,6\}$ (covering low-low, low-high, and high-high pairs): **0 counterexamples**.
- `obs_pair_and_ne_obs` (T5): exhaustively checked all $64 \times 64 \times 64 = 262{,}144$ triples $(p, q, l)$ on `obsTable11`: $(o_p \wedge o_q) \oplus o_l \equiv 0$ on `seed64` holds **if and only if** $p = q = l$ (exactly $64$ diagonal triples, each refuted by $w = 2^a$).
- `unified_final_gate_impossible` (T4.2) for $\mathrm{wt}(\mathrm{mask}_O) \le 2$: exhaustively verified across all $64$ singletons $\{i\}$, all $\binom{64}{2} = 2016$ pairs $\{i, j\}$, and both parities $c_W \in \{0, 1\}$ that $\langle \mathrm{mask}_O, \mathrm{obs}(\mathrm{seed64}\;r)\rangle = c_W$ is achieved for some $r \in \{32,\dots,63\}$: **0 misses**.

### 4.2 Mixed-Radix `hsupp` and All-Ones Forcing ($+1$) Small-Case Table
Exhaustive verification across all guesses $g \in \mathrm{Fin}\,rs.\mathrm{prod}$ and all subsets $J \subseteq \mathrm{Fin}\,D$ of size $M$ (`rs.prod ≤ 2^(M+1)`):

| `rs` | $\prod rs$ | $D = \mathrm{digitWidth}(rs)$ | $M$ | Branch of (T1) | Violations |
|---|---:|---:|---:|---|---:|
| `[2]` | 2 | 1 | 0 | $D \le M + 1$ | 0 |
| `[3]` | 3 | 2 | 1 | $D \le M + 1$ | 0 |
| `[2, 2]` | 4 | 2 | 1 | $D \le M + 1$ | 0 |
| `[3, 2]` | 6 | 3 | 2 | $D \le M + 1$ | 0 |
| `[5]` | 5 | 3 | 2 | $D \le M + 1$ | 0 |
| `[3, 3]` | 9 | 4 | 3 | $D \le M + 1$ | 0 |
| `[3, 5]` | 15 | 5 | 3 | $D > M + 1$ (all-ones forcing: every $e \notin J$ is $0$) | 0 |
| `[1, 3, 5, 1]` | 15 | 5 | 3 | $D > M + 1$ (1-padded, all-ones forcing) | 0 |
| `[3, 2, 2]` | 12 | 4 | 3 | $D \le M + 1$ | 0 |
| `[7, 2]` | 14 | 4 | 3 | $D \le M + 1$ | 0 |
| `[5, 3, 2]` | 30 | 6 | 4 | $D > M + 1$ (all-ones forcing) | 0 |
| `[3, 3, 3]` | 27 | 6 | 4 | $D > M + 1$ (all-ones forcing) | 0 |

### 4.3 Scaled Pigeonhole Injection & Surjectivity Checks (T6)
- Verified injectivity of $\Phi : \mathrm{Option}\,(\mathrm{Fin}\,2^n) \to \mathrm{Fin}\,(2^n + 1)$ via $(\hat P, \hat q) \circ \Phi$ for $n = 1, 2, 3, 4$ (cardinalities $3, 5, 9, 17$).
- Verified surjectivity of the explicit witness map $(f, d_1, d_2) \mapsto w$ for both **Shape (ii)** ($w_{k_0} = d_1 \oplus f(m), w_a = 0, w_b = d_2$) and **Shape (iii.1)** ($w_{k_0} = d_1, w_a = 0, w_b = d_2$) on a scaled $3$-bit model $S' = \{5, 6, 7\}, k_0 = 8, a = 9, b = 10, m = 5$: all $2^5 = 32$ outputs hit bijectively.

### 4.4 Exhaustive Truth-Table Verification of Choice `(0, 2)` and Choice `(1, 2)`
- **Choice `(0, 2)` ($\mathrm{isXor}_1 = \mathrm{false}, \mathrm{isXor}_2 = \mathrm{true}$):** All $3^3 = 27$ semantic triples $(x, y, z) \in \{\mathrm{P}, \mathrm{O}, \mathrm{A}\}^3$ verified, including the Boolean identity $((A \wedge q) \oplus A) = (A \wedge \neg q)$.
- **Choice `(1, 2)` ($\{r_0, j_0\}$):** All $4$ combinations of $(\mathrm{isXor}_0, \mathrm{isXor}_1)$ verified:
  - `(false, false)` $\mapsto A \wedge B$ (killed by $o_{i_0} = 0$ on $32..63$);
  - `(false, true)` and `(true, false)` $\mapsto (\neg A) \wedge B$ (killed by $o_{i_0} = 1$ on $32..63$);
  - `(true, true)` $\mapsto A = o_{i_0}$ (killed by `obs_ne_highBit`).
- **Choice `(1, 2)` State (4) at $w = 2^a \oplus 2^b$:** Verified $o_{i_0} \wedge (1 \oplus 1) = 0 \neq 1 = 1 \oplus 0$ and $o_{i_0} \wedge (1 \oplus 1 \oplus 0) = 0 \neq 1$ for both $o_{i_0} \in \{0, 1\}$.

## 5. Adversarial Refutation & Falsification Attempts

1. **Attack 1 — Discovered and fixed a real imprecision in the parent blueprint for `R57b.4` Choice `(1, 2)` ($j_0 \in J, \mathrm{isXor}_0 = \mathrm{false}, u = r_0$):**
   The parent blueprint claimed that when $r_0 = o_{i_0} \wedge w_{m_0}$ and $r_2$ is an `xor` where $r_0$ cancels, `unified_final_gate_impossible` kills $r_2$. **Counterexample to that reasoning:** when $r_1$ reads $u = r_0$, we get $\mathrm{digit}\;\alpha_1 = w_a \oplus r_0 = w_a \oplus (o_{i_0} \wedge w_{m_0})$, which is **nonlinear**! If $r_2 = \alpha_1 \oplus w_m$, then $r_0$ does not appear syntactically as an argument of $r_2$, yet $\alpha_1$ is NOT a `LinWire2` wire!
   *Resolution (verified in `scratch/verify_card57.py`):* Split `isXor_0 = false` on $u = r_0$ vs $u = o_i$. When $u = r_0$, every wire in $Z = \{J, w_a, r_0, \alpha_1\}$ evaluates to `false` BOTH on all $0..31$ AND at $w = 2^b$; thus $(Z, Z)$ fails at $2^b$, $(o_l, Z)$ fails at `obs_single_lo l true`, and $(o_l, o_{l'})$ is syntactically forbidden ($r_2 \in G_{\mathrm{mix}}\;c$). When $u = o_i$, $\alpha_1 = w_a \oplus o_i$ genuinely IS linear, so the cancellation argument holds cleanly.

2. **Attack 2 — Syntactic vs. semantic obs-mixing in `[s2]` (`u ∈ {a, b}`):**
   When $u = b < 5$, gate $r_1$ evaluates semantically to $o_u$, yet syntactically $r_1 \in G_{\mathrm{mix}}\;c$ uses BOTH obs and guess! Thus gate $r_2$ CAN syntactically pair $(r_1, o_i)$ or $(r_1, r_1)$ while still lying in $G_{\mathrm{mix}}\;c$.
   *Resolution:* Explicitly allowed `(o_i, o_{i'})` in the semantic helper `gate_extra_wire_over_obs_and_bit` and discharged it directly by (T2) (`and`) and (T4.1) (`xor`), requiring only that $r_2$ does not read two guess inputs (which IS guaranteed syntactically by $r_2 \in G_{\mathrm{mix}}\;c$).

3. **Attack 3 — Degenerate digit width $D \in \{56, 57\}$ and gate-index ordering of $\gamma$ / $r_o$:**
   - Checked whether any subgoal implicitly assumes $D \ge 58$: whenever $G_{\mathrm{guess}} = \emptyset$ (or $\gamma$ is not an output), $|J| = 57$ and finding $\alpha_0 \notin J$ automatically forces $D \ge 58$; in Shape (i'), (ii), (iii), exhibiting $2$ or $3$ distinct indices outside the $56$-element set $J$ automatically forces $D \ge 58$ or $D \ge 59$.
   - Checked whether $r_o$ in `[s3]` or $\gamma$ in `[s4]` could sit at index $1$ or $2$ (after $r_0$ or $r_1$): proved `r_o = boolBin o_p o_q` and `γ = boolBin (digit p) (digit q)` using only `G_const = ∅` and `¬ wireUsesGuess r_o` / `¬ wireUsesObs γ` (independent of index), and every subsequent argument classification for $r_0, r_1$ is monotone under omitting $r_o$ or $\gamma$.

4. **Attack 4 — Syntactic `wireUsesObs` when pairing $\alpha_1$ with $\alpha_0, p, q$ in `[s4]` Shape (ii) and (iii.1):**
   Could $r_1$ in Shape (ii) combine $\alpha_1 \notin J \cup \{\beta, \alpha_0\}$ with $\alpha_0$ (which semantically equals $w_a \oplus o_{i_0}$), yielding $\alpha_1 = w_b \oplus w_a \oplus o_{i_0}$ instead of $w_b \oplus o_{i_1}$ or $w_b \oplus w_a$?
   *Resolution:* **No!** Syntactically $\alpha_0$ is a guess input wire (`Wire.input (Fin.natAdd 64 α_0)`), so `¬ wireUsesObs c (.input (Fin.natAdd 64 α_0))`! Because $r_1 \in G_{\mathrm{mix}}\;c$ must satisfy `wireUsesObs c (.gate r_1)`, the partner of $\alpha_1$ in $r_1$ MUST satisfy `wireUsesObs`, restricting it strictly to $\{o_{i_1}, r_0 (= w_a)\}$. The exact same syntactic check eliminates $(\alpha_1, p)$ and $(\alpha_1, q)$ in Shape (iii.1).

5. **Attack 5 — $D \ge 59$ evasion in `[s6]` Choice `(1, 2)` ($j_0 \notin J$) and `[s2]` ($u \in S_{\mathrm{guess}}, i_0 = u$):**
   - In `[s2]`, if $i_0 = u \in S_{\mathrm{guess}}$, every upper seed `seed64 (32 + r)` with $w_u = 1$ also has $o_u = 1$, giving $\alpha_0 = 1 \oplus 1 = 0$ and evading `seed64` all-ones forcing. Resolved by testing at $w = \mathrm{allOnes}_{64} \oplus 2^a$ ($w_u = o_u = 1$, $w_a = 0$, all $J$ bits $1 \implies \alpha_0 = 1$).
   - In `[s6]`, if $r_0 = o_{i_0} \wedge \mathrm{digit}\;j_0$ and $r_1 = w_m \oplus r_0$, then on all $32..63$, $r_1 = 1 \oplus 0 = 1 = w_a$. Resolved by comparing $w_0 = \mathrm{allOnes}_{64} \oplus 2^a$ vs $w_1 = \mathrm{allOnes}_{64}$, forcing $r_1$ to read some $o_i$ directly.

## 6. Freshness & Anti-Recycling Audit

- **Prior failed subgoals (§6 of `context.md`):** None (0 prior proof attempts, 0 prior decomposition attempts).
- **Unproved sibling citations:** None. `get_accessible_nodes` listed five `[IN_PROGRESS]` siblings (`decorationObs_1_1_props`, `mixed_radix_bounds`, `circuit_basic_and_obs_lt_five`, `regime_card58_impossible`, `regime_card56_impossible`); none is cited or duplicated by any step of this blueprint.
- **Anti-procrastination & massive simplification:** Each of the five `[LEMMA]` children (`[s2]`–`[s6]`) fixes a disjoint, concrete circuit topology and strictly reduces the case space to ~200–280 lines of targeted reasoning; all five run in parallel.

## 7. Open Risks

1. **Moderate shared boilerplate across the 5 parallel children:** Because `[s2]`–`[s6]` are mutually independent (maximizing 5-way parallelism), each child will locally define the short `InvWitness`, `allOnes_forcing_plus1`, and `LinWire2` (`gf2InnerProduct`-based) helpers (~60–90 lines each). The formalizer of `regime_card57_impossible` may optionally hoist `InvWitness`, `allOnes_forcing_plus1`, or `LinWire2` into `-- [START_DEFINITIONS]` only if it keeps the subgoal signatures clean, or keep the 5 subgoal signatures strictly in terms of the existing root definitions (recommended, since every signature in `[s2]`–`[s6]` uses only already-defined root symbols and Mathlib/repo types!).
2. **Offline Lean verifier / Mathlib search:** Both `lean_search_tool_bin` and `lean_verifier_tool_bin` were unavailable in this sandbox (`[TOOL-UNAVAILABLE]`). Every cited Mathlib and repository lemma name (`Finset.card_filter_add_card_filter_not`, `Finset.eq_of_subset_of_card_le`, `Finset.eq_univ_of_card`, `Finset.card_le_card`, `Fintype.card_fin`, `Fintype.card_le_of_injective`, `gf2Dot_xor`, `gf2Dot_unit`, `gf2Dot_unit_right`, `inputWires_castAdd`, `inputWires_natAdd`, `Program.trace_input`, `Program.lines_eval`) was verified verbatim against the compiling files `Minecraft/Decoration/Example_1_0.lean`, `Minecraft/Computability/CircuitIR.lean`, and `Minecraft/Computability/Unranker.lean`.
