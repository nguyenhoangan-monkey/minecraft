# Blueprint: regime57_obs4_allMix_impossible
Revision: 1

## 1. Statement

**Target Lean declaration:**
```lean
theorem regime57_obs4_allMix_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobs4 : (S_obs c).card = 4)
    (hguess57 : (S_guess c).card = 57)
    (hmix3 : (S_mix c).card = 3)
    (hsize3 : c.size = 3)
    (hgmix : G_mix c = Finset.univ) : False
```

**Plain mathematical statement:**
There is no GF(2) circuit $c$ of size exactly $3$ over $64 + D$ Boolean inputs ($D = \mathrm{digitWidth}(rs)$, $\prod rs \le 2^{58}$, with the one-bit support bound `hsupp`) that inverts `obs` satisfying `DecObsProps11 obs`, with injective non-constant outputs, $S_{\mathrm{obs}}(c) \subseteq \{0, 1, 2, 3, 4\}$ of size $4$, $|S_{\mathrm{guess}}(c)| = 57$, $|S_{\mathrm{mix}}(c)| = 3$, and all three gates in $G_{\mathrm{mix}}(c)$. This matches the formal signature in §2 verbatim.

**Calibration:**
This is a single, self-contained leaf-level topology lemma (~150–200 lines of Lean), strictly simpler than the parent `regime_card57_impossible` (which split into five topologies) and comparable to `mixed_allThree_impossible` in `Minecraft/Decoration/Example_1_0.lean` with one extra low-bit case split ($u \in S_{\mathrm{guess}}$ vs $u \in S_{\mathrm{mix}}$). Because `G_mix c = Finset.univ` eliminates `G_const`, `G_obs`, `G_guess`, unused mixed gates, nonlinear gates, and pigeonhole arguments, the entire proof is direct and elementary — it should be formalized inline in one dispatch (all `[ELEM]` steps, zero `[LEMMA]` children).

## 2. Strategy

Since `G_mix c = Finset.univ`, every gate in `Fin 3` is a mixed output (giving pairwise distinct $a, b, c_{\mathrm{out}} \in S_{\mathrm{mix}}(c)$) and every $k \in S_{\mathrm{guess}}(c)$ is a direct guess input wire, forming a covered set $J \subseteq \mathrm{Fin}\,D$ of size $57$. Since $S_{\mathrm{obs}}(c) \subseteq \{0, 1, 2, 3, 4\}$ has size $4$, there is a unique missing low bit $u < 5$ outside $S_{\mathrm{obs}}(c)$, which lies either in $S_{\mathrm{guess}}(c)$ or in $\{a, b, c_{\mathrm{out}}\}$. In both cases, two high-bit mixed output gates yield two extra guess wires $\alpha_{\mathrm{first}}, \alpha_{\mathrm{second}} \notin J$ of the form $w_x \oplus o_i$ (or $w_y \oplus w_x$); applying all-ones forcing (`hsupp`) to $J$ ($|J| = 57$) kills $D \le 58$ by forcing $\alpha_{\mathrm{first}} = \alpha_{\mathrm{second}}$ (contradicting `DecObsProps11.lin_indep` or `obs_single_lo`) and kills $D \ge 59$ by evaluating at an explicit seed where all $57$ bits of $J$ are `true` while $\alpha_{\mathrm{first}}$ evaluates to `true`.

## 3. Proof

1. [s1] [ELEM] Extract the inversion witness $W_g$, the covered guess-input set $J$ ($|J| = 57$), the three mixed output bits $a, b, c_{\mathrm{out}}$, and the unique missing low bit $u < 5$.

   - From `hinv`, choose $W_g : \mathrm{u64} \to \mathrm{Fin}\,rs.\mathrm{prod}$ such that for all $w : \mathrm{u64}$ and $k : \mathrm{Fin}\,64$,
     $$c.\mathrm{program}.\mathrm{trace}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;(\mathrm{obs}\;w)\;(W_g\;w))\;(c.\mathrm{outputs}\;k) = w.\mathrm{getLsbD}\;k.\mathrm{val}.$$
   - From `hgmix : G_mix c = Finset.univ`, every gate $r : \mathrm{Fin}\,c.\mathrm{size}$ satisfies `wireUsesObs c (Wire.gate r)` and `wireUsesGuess c (Wire.gate r)`.
   - For every $k \in S_{\mathrm{guess}}\;c$: by definition `¬ wireUsesObs c (c.outputs k)` and `wireUsesGuess c (c.outputs k)`. Thus `c.outputs k` cannot be a gate (since every gate uses obs) and cannot be an obs input `Wire.input (Fin.castAdd _ i)` (since that uses obs). Hence `c.outputs k = Wire.input (Fin.natAdd 64 j_k)` for a unique $j_k : \mathrm{Fin}\,D$. Let $J := \{j_k \mid k \in S_{\mathrm{guess}}\;c\} \subseteq \mathrm{Fin}\,D$. By `hinj`, $|J| = |S_{\mathrm{guess}}\;c| = 57$, and for every $j \in J$ there is a unique $m \in S_{\mathrm{guess}}\;c$ such that $\forall w,\; \mathrm{digitBits}\;rs\;(W_g\;w)\;j = w_m$.
   - For every $k \in S_{\mathrm{mix}}\;c$: `c.outputs k` uses both obs and guess, so it cannot be an input wire; hence `c.outputs k = Wire.gate r_k`. Since `hsize3 : c.size = 3`, `hmix3 : (S_mix c).card = 3`, and `hinj`, the map $k \mapsto r_k$ is a bijection $S_{\mathrm{mix}}\;c \xrightarrow{\sim} \mathrm{Fin}\,3$. Let $a, b, c_{\mathrm{out}} \in S_{\mathrm{mix}}\;c$ be the unique (pairwise distinct) preimages of gates $r_0 = \langle 0, \_\rangle$, $r_1 = \langle 1, \_\rangle$, $r_2 = \langle 2, \_\rangle$.
   - Since `hobsSub : S_obs c ⊆ {0,1,2,3,4}` and `hobs4 : (S_obs c).card = 4`, `({0,1,2,3,4} \ S_obs c).card = 1`, yielding a unique $u \in \{0, 1, 2, 3, 4\}$ with $u \notin S_{\mathrm{obs}}\;c$. By `hne`, every $k \in \mathrm{Fin}\,64$ uses obs or guess, so $S_{\mathrm{obs}}\;c$, $S_{\mathrm{guess}}\;c$, $S_{\mathrm{mix}}\;c$ partition $\mathrm{Fin}\,64$. Hence $u \in S_{\mathrm{guess}}\;c \;\vee\; u \in \{a, b, c_{\mathrm{out}}\}$, and every $k \notin S_{\mathrm{obs}}\;c$ with $k \neq u$ satisfies $k.\mathrm{val} \ge 5$.

2. [s2] [ELEM] Establish the five local arithmetic/Boolean helpers from `hobs`, `hprod`, and `hsupp`.

   - **`allOnes_forcing_plus1`:** Since $|J| = 57$ and $rs.\mathrm{prod} \le 2^{58}$, either $D \le 58$ or for every $g : \mathrm{Fin}\,rs.\mathrm{prod}$ with $\forall j \in J,\; \mathrm{digitBits}\;rs\;g\;j = \mathrm{true}$, we have $\forall e \notin J,\; \mathrm{digitBits}\;rs\;g\;e = \mathrm{false}$.
     *Proof:* If $D \ge 59$ and $\mathrm{digitBits}\;rs\;g\;e = \mathrm{true}$ for some $e \notin J$, then $\mathrm{insert}\;e\;J \subseteq \mathrm{trueBits}\;rs\;g$ has size $58$. If $|\mathrm{trueBits}\;rs\;g| = 58 < 59 \le D$, `(hsupp g).2` gives $2^{58} < rs.\mathrm{prod} \le 2^{58}$; if $|\mathrm{trueBits}\;rs\;g| \ge 59$, `(hsupp g).1` gives $2^{59} \le rs.\mathrm{prod} \le 2^{58}$. Both contradict `hprod`.
   - **`obs_single_lo` & `obs_single_hi`:** For any $i \in \mathrm{Fin}\,64$ and $v \in \mathrm{Bool}$, picking $j = \text{if }i = 0\text{ then }1\text{ else }0$ ($j \neq i$):
     - `hobs.pair_pattern_lo i j v false` gives $r \in \mathrm{Fin}\,32$ with $w = \mathrm{ofNat}_{64}\;r$ (all bits $\ge 5$ are `false`) and $o_i(w) = v$.
     - `hobs.pair_pattern_hi i j v false` gives $r \in \mathrm{Fin}\,32$ with $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ (all bits $\ge 5$ are `true`) and $o_i(w) = v$.
     - Immediate corollaries for $x \ge 5$: `obs_ne_highBit` ($\neg \forall w,\; o_i(w) = w_x$, via `obs_single_lo i true`) and `obs_and_ne_highBit` ($\neg \forall w,\; o_i(w) \wedge Y(w) = w_x$, via `obs_single_hi i false`).
   - **`obs_xor_ne_any_distinct_bits`:** For any $i, x, y \in \mathrm{Fin}\,64$ with $x \neq y$, $\neg \forall w,\; o_i(w) = w_x \oplus w_y$.
     *Proof:*
     - $x \ge 5, y \ge 5$: `obs_single_lo i true` gives $1 = 0 \oplus 0$.
     - $x < 5, y \ge 5$ (symmetric for $y < 5, x \ge 5$): by `hobs.low5`, $w_x = o_x(w)$, so $o_i \oplus o_x = w_y$. On `seed64 r`, $\langle 2^i \oplus 2^x, \mathrm{obs}(\mathrm{seed64}\;r)\rangle \oplus \mathrm{false} \oplus (\mathrm{true} \wedge [32 \le r]) = \mathrm{false}$ with weight $\le 2 + 1 = 3 \le 6$, contradicting `hobs.lin_indep`.
     - $x < 5, y < 5$ ($x \neq y$): by `hobs.low5`, $o_i \oplus o_x \oplus o_y = 0$. Since $x \neq y$, $\mathrm{mask} = 2^i \oplus 2^x \oplus 2^y \neq 0$ has weight $\le 3 \le 6$ and vanishes against $\mathrm{obs}(\mathrm{seed64}\;r)$ for all $r$, contradicting `hobs.lin_indep`.
   - **`obs_pair_xor_ne_high_bits`:** For any $i_0, i_1 \in \mathrm{Fin}\,64$ and any nonzero $\mathrm{mask}_W : \mathrm{u64}$ with $\forall l < 5,\; (\mathrm{mask}_W)_l = \mathrm{false}$ (specifically $\mathrm{mask}_W = 2^x$ or $\mathrm{mask}_W = 2^x \oplus 2^y$ for distinct $x, y \ge 5$), $\neg \forall w,\; o_{i_0}(w) \oplus o_{i_1}(w) = \langle \mathrm{mask}_W, w\rangle$.
     *Proof:* Let $\mathrm{mask}_O = 2^{i_0} \oplus 2^{i_1}$ ($\mathrm{wt}(\mathrm{mask}_O) \le 2$). If $\mathrm{mask}_O = 0$ (i.e. $i_0 = i_1$), evaluate at $w = 2^x$ where $(\mathrm{mask}_W)_x = \mathrm{true}$: $0 = 1$, contradiction. If $\mathrm{mask}_O \neq 0$, let $\chi = \langle \mathrm{mask}_W, \mathrm{allOnes}_{64}\rangle$; on `seed64 r`, $\langle \mathrm{mask}_O, \mathrm{obs}(\mathrm{seed64}\;r)\rangle \oplus \mathrm{false} \oplus (\chi \wedge [32 \le r]) = \mathrm{false}$ with weight $\le 2 + 1 = 3 \le 6$, contradicting `hobs.lin_indep`.

3. [s3] [ELEM] Prove the semantic gate-extraction helper `gate_extra_wire_over_obs_and_bit`.

   Fix $x \in \mathrm{Fin}\,64$ with $x \ge 5$ and $x \notin S_{\mathrm{guess}}\;c$, and an optional earlier bit $y : \mathrm{Option}\;(\mathrm{Fin}\,64)$ (if $y = \mathrm{some}\;y_0$, then $y_0 \neq x$ and $y_0 \notin S_{\mathrm{guess}}\;c$). Suppose $\forall w,\; w_x = \mathrm{boolBin}\;\mathrm{isXor}\;(v_1\;w)\;(v_2\;w)$ where $v_1, v_2$ are NOT both guess inputs, and each of $v_1, v_2$ evaluates for all $w$ to either:
   - `Obs i`: $o_i(w)$ for some $i \in \mathrm{Fin}\,64$,
   - `BitY y₀`: $w_{y_0}$ (when $y = \mathrm{some}\;y_0$), or
   - `Guess j`: $\mathrm{digitBits}\;rs\;(W_g\;w)\;j$ for some $j \in \mathrm{Fin}\,D$.

   Then there exists $\alpha \notin J$ such that either:
   - $\exists i \in \mathrm{Fin}\,64,\; \forall w,\; \mathrm{digitBits}\;rs\;(W_g\;w)\;\alpha = w_x \oplus o_i(w)$, or
   - $\exists y_0,\; y = \mathrm{some}\;y_0 \;\wedge\; \forall w,\; \mathrm{digitBits}\;rs\;(W_g\;w)\;\alpha = w_x \oplus w_{y_0}$.

   *Proof:* By commutativity of `boolBin isXor`, check the 5 unordered pairs excluding `(Guess, Guess)`:
   1. `(Obs i, Obs i')`: `isXor = false` contradicts `obs_and_ne_highBit`; `isXor = true` contradicts `obs_pair_xor_ne_high_bits` with $\mathrm{mask}_W = 2^x$.
   2. `(Obs i, BitY y₀)`: `isXor = false` contradicts `obs_and_ne_highBit`; `isXor = true` gives $o_i = w_x \oplus w_{y_0}$, contradicting `obs_xor_ne_any_distinct_bits` ($x \neq y_0$).
   3. `(BitY y₀, BitY y₀)`: evaluates to `false` or $w_{y_0}$; both contradict $w_x = \mathrm{true}$ at $w = 2^x$ ($y_0 \neq x$).
   4. `(Obs i, Guess j)`: `isXor = false` contradicts `obs_and_ne_highBit`; `isXor = true` gives $\mathrm{digit}\;j = w_x \oplus o_i$. If $j \in J$, then $\mathrm{digit}\;j = w_m$ for some $m \in S_{\mathrm{guess}}\;c$ ($m \neq x$ since $x \notin S_{\mathrm{guess}}\;c$), giving $o_i = w_x \oplus w_m$, contradicting `obs_xor_ne_any_distinct_bits`. Thus $j \notin J$.
   5. `(BitY y₀, Guess j)`: `isXor = false` fails at $w = 2^x$ ($1 = 0 \wedge \cdot$); `isXor = true` gives $\mathrm{digit}\;j = w_x \oplus w_{y_0}$. If $j \in J$, then $\mathrm{digit}\;j = w_m$ for some $m \in S_{\mathrm{guess}}\;c$ ($m \neq x, m \neq y_0$ since $x, y_0 \notin S_{\mathrm{guess}}\;c$); evaluating at $w = 2^x$ gives $0 = 1 \oplus 0 = 1$, contradiction. Thus $j \notin J$.

4. [s4] [ELEM] Discharge Case A ($u \in S_{\mathrm{guess}}\;c$).

   Here $a, b, c_{\mathrm{out}} \in S_{\mathrm{mix}}\;c$ are pairwise distinct, all $\ge 5$, and all $\notin S_{\mathrm{guess}}\;c$.
   - Gate $r_0$ (outputs $a$, reads only input wires, and uses obs since $r_0 \in G_{\mathrm{mix}}\;c$, so its two inputs cannot both be guess inputs): apply `[s3]` with $x = a$, $y = \mathrm{none}$ to get $\alpha_0 \notin J$ and $i_0 \in \mathrm{Fin}\,64$ with $\mathrm{digit}\;\alpha_0 = w_a \oplus o_{i_0}$.
   - Gate $r_1$ (outputs $b$, reads input wires or $r_0 = w_a$, and uses obs since $r_1 \in G_{\mathrm{mix}}\;c$, so its two inputs cannot both be guess inputs): apply `[s3]` with $x = b$, $y = \mathrm{some}\;a$ to get $\alpha_1 \notin J$ with $\mathrm{digit}\;\alpha_1 = w_b \oplus o_{i_1}$ or $\mathrm{digit}\;\alpha_1 = w_b \oplus w_a$.
   - Apply `allOnes_forcing_plus1` to $J$ ($|J| = 57$):
     - **If $D \le 58$:** Since $|J| = 57$ and $\alpha_0, \alpha_1 \notin J$, we must have $\alpha_0 = \alpha_1$ (else $|\mathrm{insert}\;\alpha_0\;(\mathrm{insert}\;\alpha_1\;J)| = 59 \le D \le 58$).
       - If $\mathrm{digit}\;\alpha_1 = w_b \oplus o_{i_1}$: $o_{i_0} \oplus o_{i_1} = w_a \oplus w_b$, contradicting `obs_pair_xor_ne_high_bits` ($\mathrm{mask}_W = 2^a \oplus 2^b \neq 0$).
       - If $\mathrm{digit}\;\alpha_1 = w_b \oplus w_a$: $w_a \oplus o_{i_0} = w_b \oplus w_a \implies o_{i_0} = w_b$, contradicting `obs_ne_highBit`.
     - **If $D \ge 59$:**
       - *If $i_0 = u$:* Test at $w = \mathrm{allOnes}_{64} \oplus 2^a$. For every $m \in S_{\mathrm{guess}}\;c$, $m \neq a$, so $w_m = \mathrm{true}$. Hence all 57 bits of $J$ are `true`, forcing $\mathrm{digit}\;\alpha_0 = \mathrm{false}$. Meanwhile $w_a = \mathrm{false}$ and $o_u(w) = w_u = \mathrm{true}$ (`hobs.low5`, since $u < 5$ and $u \neq a$), so $\mathrm{digit}\;\alpha_0 = \mathrm{false} \oplus \mathrm{true} = \mathrm{true}$, contradiction.
       - *If $i_0 \neq u$:* Apply `hobs.pair_pattern_hi u i_0 true false` to obtain $r \in \mathrm{Fin}\,32$ with $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ satisfying $o_u(w) = \mathrm{true}$ and $o_{i_0}(w) = \mathrm{false}$. For every $m \in S_{\mathrm{guess}}\;c$: if $m \ge 5$ then $w_m = \mathrm{true}$; if $m < 5$ then $m = u$ (since $u$ is the unique bit $< 5$ outside $S_{\mathrm{obs}}\;c$) so $w_m = w_u = o_u(w) = \mathrm{true}$ by `hobs.low5`. Hence all 57 bits of $J$ are `true`, forcing $\mathrm{digit}\;\alpha_0 = \mathrm{false}$. Meanwhile $w_a = \mathrm{true}$ ($a \ge 5$) and $o_{i_0}(w) = \mathrm{false}$, so $\mathrm{digit}\;\alpha_0 = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$, contradiction.

5. [s5] [ELEM] Discharge Case B ($u \in \{a, b, c_{\mathrm{out}}\}$).

   Here every $m \in S_{\mathrm{guess}}\;c$ satisfies $m \ge 5$, and the gate outputting $u$ evaluates semantically to $w_u = o_u(w)$ (`hobs.low5`), so it is an `Obs u` wire.
   - **If $u = c_{\mathrm{out}}$:** $a, b \ge 5$ are distinct and $\notin S_{\mathrm{guess}}\;c$. Apply `[s3]` to $r_0$ ($x = a, y = \mathrm{none}$) and $r_1$ ($x = b, y = \mathrm{some}\;a$) to get $\alpha_{\mathrm{first}}, \alpha_{\mathrm{second}} \notin J$ with $\mathrm{digit}\;\alpha_{\mathrm{first}} = w_a \oplus o_{i_{\mathrm{first}}}$ and $\mathrm{digit}\;\alpha_{\mathrm{second}} = w_b \oplus o_{i_{\mathrm{second}}}$ or $w_b \oplus w_a$.
   - **If $u = b$:** $a, c_{\mathrm{out}} \ge 5$ are distinct and $\notin S_{\mathrm{guess}}\;c$, and $r_1$ is `Obs u`. Apply `[s3]` to $r_0$ ($x = a, y = \mathrm{none}$) and $r_2$ ($x = c_{\mathrm{out}}, y = \mathrm{some}\;a$; note $r_2 \in G_{\mathrm{mix}}\;c$ cannot read two guess inputs) to get $\alpha_{\mathrm{first}}, \alpha_{\mathrm{second}} \notin J$ with $\mathrm{digit}\;\alpha_{\mathrm{first}} = w_a \oplus o_{i_{\mathrm{first}}}$ and $\mathrm{digit}\;\alpha_{\mathrm{second}} = w_{c_{\mathrm{out}}} \oplus o_{i_{\mathrm{second}}}$ or $w_{c_{\mathrm{out}}} \oplus w_a$.
   - **If $u = a$:** $b, c_{\mathrm{out}} \ge 5$ are distinct and $\notin S_{\mathrm{guess}}\;c$, and $r_0$ is `Obs u`. Apply `[s3]` to $r_1$ ($x = b, y = \mathrm{none}$) and $r_2$ ($x = c_{\mathrm{out}}, y = \mathrm{some}\;b$) to get $\alpha_{\mathrm{first}}, \alpha_{\mathrm{second}} \notin J$ with $\mathrm{digit}\;\alpha_{\mathrm{first}} = w_b \oplus o_{i_{\mathrm{first}}}$ and $\mathrm{digit}\;\alpha_{\mathrm{second}} = w_{c_{\mathrm{out}}} \oplus o_{i_{\mathrm{second}}}$ or $w_{c_{\mathrm{out}}} \oplus w_b$.

   In all three subcases, we have distinct high bits $x_{\mathrm{first}}, x_{\mathrm{second}} \ge 5$ and $\alpha_{\mathrm{first}}, \alpha_{\mathrm{second}} \notin J$ with $\mathrm{digit}\;\alpha_{\mathrm{first}} = w_{x_{\mathrm{first}}} \oplus o_{i_{\mathrm{first}}}$ and $\mathrm{digit}\;\alpha_{\mathrm{second}} = w_{x_{\mathrm{second}}} \oplus o_{i_{\mathrm{second}}}$ or $w_{x_{\mathrm{second}}} \oplus w_{x_{\mathrm{first}}}$. Apply `allOnes_forcing_plus1` to $J$:
   - **If $D \le 58$:** $\alpha_{\mathrm{first}} = \alpha_{\mathrm{second}}$, contradicting `obs_pair_xor_ne_high_bits` or `obs_ne_highBit`.
   - **If $D \ge 59$:** Take $w = \mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r$ from `obs_single_hi i_first false`. Since every $m \in S_{\mathrm{guess}}\;c$ has $m \ge 5$, all 57 bits of $J$ are `true`, forcing $\mathrm{digit}\;\alpha_{\mathrm{first}} = \mathrm{false}$, contradicting $w_{x_{\mathrm{first}}} \oplus o_{i_{\mathrm{first}}}(w) = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$.

## 4. Supporting Evidence & Positive Test Cases

Independent verification script `scratch/verify_obs4_allMix.py` executed with `ALL CHECKS PASSED`:
1. **`allOnes_forcing_plus1` on small parameters ($|J| = 3, \prod rs \le 2^4 = 16, D \in \{3..7\}$):** Verified exhaustively that whenever $D \ge 5$, no $g$ can have $|\mathrm{trueBits}| \ge 4$ while satisfying both $2^t \le \prod rs$ and $(t < D \to 2^t < \prod rs)$.
2. **`gate_extra_wire_over_obs_and_bit`:** Verified all 5 unordered wire-pair categories excluding `(Guess, Guess)` — specifically confirming that `(BitY, BitY)`, `(BitY, Guess)` with `AND`, and `(BitY, Guess)` with `XOR` and $j \in J$ all fail at $w = 2^x$ because $y_0 \neq x$ and $x, y_0 \notin S_{\mathrm{guess}}\;c$.
3. **Case A ($u \in S_{\mathrm{guess}}\;c, D \ge 59$):** Verified both $i_0 = u$ (at $w = \mathrm{allOnes}_{64} \oplus 2^a$: $w_a = 0, o_u = w_u = 1 \implies w_a \oplus o_u = 1 \neq 0$) and $i_0 \neq u$ (at `pair_pattern_hi u i_0 true false`: $w_a = 1, o_{i_0} = 0, w_u = o_u = 1 \implies w_a \oplus o_{i_0} = 1 \neq 0$).
4. **Case B ($u \in \{a, b, c_{\mathrm{out}}\}, D \ge 59$):** Verified that all $m \in S_{\mathrm{guess}}\;c$ have $m \ge 5$, so `obs_single_hi i_first false` sets all 57 bits of $J$ to `true` while $w_{x_{\mathrm{first}}} \oplus o_{i_{\mathrm{first}}} = 1 \oplus 0 = 1 \neq 0$.

## 5. Adversarial Refutation & Falsification Attempts

1. **Probe 1 — Syntactic `(r_1, o_i)` and `(r_1, r_1)` in Case B ($u = b$):**
   When $u = b$, gate $r_1$ outputs $u < 5$ and semantically equals $o_u(w)$, yet syntactically $r_1 \in G_{\mathrm{mix}}\;c$ (uses both obs and guess). Could $r_2 \in G_{\mathrm{mix}}\;c$ read `(r_1, o_i)` or `(r_1, r_1)`? Yes, syntactically! However, our helper `[s3]` classifies $r_1$ as `Obs u` and explicitly handles `(Obs i, Obs i')` (including $i = i'$), ruling out both `AND` (via `obs_and_ne_highBit`) and `XOR` (via `obs_pair_xor_ne_high_bits`, including $i = i'$ at $w = 2^x$). Avoided.
2. **Probe 2 — Could `i_0 = u` break `pair_pattern_hi u i_0 true false` in Case A ($u \in S_{\mathrm{guess}}\;c, D \ge 59$)?**
   Yes! `DecObsProps11.pair_pattern_hi` requires its two bit indices to be distinct (`i ≠ j`), so calling it with `u = i_0` would fail. We explicitly split on `i_0 = u` vs `i_0 ≠ u`: when `i_0 = u`, we use the concrete seed $w = \mathrm{allOnes}_{64} \oplus 2^a$ instead of `pair_pattern_hi`. Avoided.
3. **Probe 3 — Could $y_0 \in S_{\mathrm{guess}}\;c$ break `(BitY y₀, Guess j)` when $j \in J$?**
   If $y_0$ could equal $m \in S_{\mathrm{guess}}\;c$, then $\mathrm{digit}\;j = w_x \oplus w_{y_0}$ would become $w_{y_0} = w_x \oplus w_{y_0} \implies w_x = 0$, which STILL fails at $w = 2^x$! Even better, in every call to `[s3]`, $y_0 \in S_{\mathrm{mix}}\;c$, so $y_0 \notin S_{\mathrm{guess}}\;c$ holds automatically. Avoided.

## 6. Freshness & Anti-Recycling Audit

- No prior decomposition attempts or failed subgoals exist for `regime57_obs4_allMix_impossible`.
- No `[LEMMA]` subgoals are proposed (all steps are `[ELEM]` to be proved inline).
- No unproved sibling nodes are cited.

## 7. Open Risks

None. Every case, boundary condition ($i_0 = u$, $i = i'$, $u \in \{a, b, c_{\mathrm{out}}\}$), and syntactic edge case (`r_1 = o_u` in $G_{\mathrm{mix}}\;c$) is explicitly discharged down to `DecObsProps11` and `hsupp`.
