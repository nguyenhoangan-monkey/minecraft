# Blueprint: card58_obsLt5_hasGuessGate_impossible
Revision: 1

## 1. Statement

**Target Lean declaration:**
```lean
theorem card58_obsLt5_hasGuessGate_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hw : digitWidth rs = 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hcard58 : (S_guess c).card = 58)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobsCard : (S_obs c).card = 4)
    (hmixCard : (S_mix c).card = 2)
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
Let $\mathrm{obs} : \{0,1\}^{64} \to \{0,1\}^{64}$ satisfy `DecObsProps11 obs` (in particular, `low5`, `pair_pattern_lo`, and `pair_pattern_hi`). Suppose $c$ is a GF(2) circuit of size $\le 3$ inverting $\mathrm{obs}$ over a mixed-radix base list $rs$ of width $58$, with injective outputs, $|S_{\mathrm{guess}}\;c| = 58$, $S_{\mathrm{obs}}\;c \subseteq \{0,1,2,3,4\}$ of cardinality $4$, $|S_{\mathrm{mix}}\;c| = 2$, at least one guess-only gate ($1 \le |G_{\mathrm{guess}}\;c|$), and the zero-preservation property `hzero` on obs-free wires whenever $G_{\mathrm{const}}\;c = \emptyset$. Then we derive `False`. This matches the formal signature in §2 verbatim.

**Calibration:**
This is a single, self-contained leaf lemma — comparable to a short, clean combinatorics/circuit-analysis exercise (~150–200 lines of direct Lean). Because the hypotheses rigidly force a unique gate-class profile ($c.\mathrm{size} = 3$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, $|G_{\mathrm{guess}}| = 1$, $|G_{\mathrm{mix}}| = |S_{\mathrm{mix}}| = 2$) and `hzero` is supplied directly as a hypothesis, the entire proof closes inline via elementary steps (`[ELEM]`) with **zero `[LEMMA]` subgoals** needed.

## 2. Strategy

The cardinality constraints $|S_{\mathrm{mix}}\;c| = 2 \le |G_{\mathrm{mix}}\;c|$ (via injectivity of `c.outputs`), $|G_{\mathrm{guess}}\;c| \ge 1$, and $|G_{\mathrm{const}}| + |G_{\mathrm{obs}}| + |G_{\mathrm{guess}}| + |G_{\mathrm{mix}}| = c.\mathrm{size} \le 3$ force $c.\mathrm{size} = 3$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, $|G_{\mathrm{guess}}| = 1$, and $G_{\mathrm{mix}} = \{r_0, r_1\}$ ($r_0 < r_1$) with both mixed gates being distinct outputs $a, b \in S_{\mathrm{mix}}\;c$. By `hzero rfl`, any seed $w$ clearing all bits of $S_{\mathrm{guess}}\;c$ forces every obs-free wire (every guess input and the unique gate $\gamma \in G_{\mathrm{guess}}$) to evaluate to `false`, regardless of where $\gamma$ sits relative to $r_0, r_1$. Isolating the unique missing low bit $u \in \{0,1,2,3,4\} \setminus S_{\mathrm{obs}}\;c$ splits cleanly into two cases ($u \in S_{\mathrm{guess}}\;c$ vs. $u \notin S_{\mathrm{guess}}\;c$): the earliest mixed gate $r_0$ combines one obs input $o_i$ with one obs-free wire $v_0$, which is refuted directly by `2^a`, `low5`, and `pair_pattern_lo` unless $u \notin S_{\mathrm{guess}}\;c$ and $a = u < 5$; in that sole surviving case, `low5` forces $\mathrm{Wire.gate}\;r_0$ to semantically equal $o_u$, and then gate $r_1$ (outputting $w_b$ with $b \ge 5$) is refuted by `2^b`, `pair_pattern_lo`, and `pair_pattern_hi`.

Adapted from the parent blueprint `nodes/regime_card58_impossible/scratch/blueprint.md` (Revision 1, `[s4]`).

## 3. Proof

1. [s1] [ELEM] Establish the rigid gate-class profile: $c.\mathrm{size} = 3$, $|G_{\mathrm{mix}}\;c| = 2$, $|G_{\mathrm{guess}}\;c| = 1$, $G_{\mathrm{const}}\;c = \emptyset$, and $G_{\mathrm{obs}}\;c = \emptyset$.

   - For every $k \in S_{\mathrm{mix}}\;c$, `c.outputs k` satisfies both `wireUsesObs c` and `wireUsesGuess c`. An input wire `Wire.input ι` has singleton `wireSupport {ι}`, so it cannot satisfy both `ι < 64` and `64 ≤ ι`. Hence `c.outputs k = Wire.gate r` for a unique $r \in G_{\mathrm{mix}}\;c$.
   - Since `hinj : Function.Injective c.outputs`, this gives an injection $S_{\mathrm{mix}}\;c \hookrightarrow G_{\mathrm{mix}}\;c$, so $2 = |S_{\mathrm{mix}}\;c| \le |G_{\mathrm{mix}}\;c|$.
   - The four gate classes $G_{\mathrm{const}}\;c, G_{\mathrm{obs}}\;c, G_{\mathrm{guess}}\;c, G_{\mathrm{mix}}\;c$ are pairwise disjoint and partition `Finset.univ : Finset (Fin c.size)`, so
     $$|G_{\mathrm{const}}\;c| + |G_{\mathrm{obs}}\;c| + |G_{\mathrm{guess}}\;c| + |G_{\mathrm{mix}}\;c| = c.\mathrm{size} \le 3.$$
   - Combining with $|G_{\mathrm{mix}}\;c| \ge 2$ and $|G_{\mathrm{guess}}\;c| \ge 1$ (`hGg`) yields $c.\mathrm{size} = 3$, $|G_{\mathrm{mix}}\;c| = 2$, $|G_{\mathrm{guess}}\;c| = 1$, $|G_{\mathrm{const}}\;c| = 0$ (so $G_{\mathrm{const}}\;c = \emptyset$), and $|G_{\mathrm{obs}}\;c| = 0$ (so $G_{\mathrm{obs}}\;c = \emptyset$).

2. [s2] [ELEM] Extract the two mixed output gates $r_0 < r_1$ with outputs $a \neq b \in S_{\mathrm{mix}}\;c$, and specialize `hzero` via `hinv`.

   - Since $|G_{\mathrm{mix}}\;c| = 2$, write $r_0 := (G_{\mathrm{mix}}\;c).\mathrm{min'}$ and $r_1 := (G_{\mathrm{mix}}\;c).\mathrm{max'}$, so $G_{\mathrm{mix}}\;c = \{r_0, r_1\}$ with $r_0 < r_1$.
   - Since the injection $S_{\mathrm{mix}}\;c \hookrightarrow G_{\mathrm{mix}}\;c$ maps between finite sets of equal cardinality $2$, it is surjective. Thus there exist $a, b \in S_{\mathrm{mix}}\;c$ with $c.\mathrm{outputs}\;a = \mathrm{Wire.gate}\;r_0$ and $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_1$. Since $r_0 \neq r_1$, $a \neq b$. Since $S_{\mathrm{obs}}\;c, S_{\mathrm{guess}}\;c, S_{\mathrm{mix}}\;c$ are pairwise disjoint, $a, b \notin S_{\mathrm{obs}}\;c$ and $a, b \notin S_{\mathrm{guess}}\;c$.
   - For any $w : \mathrm{u64}$, use `hinv w` to pick $g_w : \mathrm{Fin}\;rs.\mathrm{prod}$ with `BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g_w)) = w`, and abbreviate $\mathrm{tr}\;w\;v := c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;(\mathrm{obs}\;w)\;g_w)\;v$. Then $\mathrm{tr}\;w\;(\mathrm{Wire.gate}\;r_0) = w_a$ and $\mathrm{tr}\;w\;(\mathrm{Wire.gate}\;r_1) = w_b$ for all $w$.
   - By `hzero` applied to $G_{\mathrm{const}}\;c = \emptyset$: whenever $\forall k \in S_{\mathrm{guess}}\;c,\; w_k = \mathrm{false}$, every wire $v$ with $\neg \mathrm{wireUsesObs}\;c\;v$ satisfies $\mathrm{tr}\;w\;v = \mathrm{false}$.

3. [s3] [ELEM] Isolate the unique missing low bit $u \in \{0, 1, 2, 3, 4\} \setminus S_{\mathrm{obs}}\;c$.

   - Since `hobsSub : S_obs c ⊆ {0, 1, 2, 3, 4}`, `hobsCard : (S_obs c).card = 4`, and `({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5`, the difference `{0, 1, 2, 3, 4} \ S_obs c` has cardinality $1$.
   - Let $u : \mathrm{Fin}\,64$ be its unique element. Then $u.\mathrm{val} < 5$, $u \notin S_{\mathrm{obs}}\;c$, and for every $k : \mathrm{Fin}\,64$, if $k \notin S_{\mathrm{obs}}\;c$ and $k \neq u$, then $k.\mathrm{val} \ge 5$.

4. [s4] [ELEM] Determine the gate equation for the earliest mixed gate $r_0$.

   - Since $r_0 \in G_{\mathrm{mix}}\;c$, its `wireSupport` is nonempty, so gate $r_0$ cannot be `Gf2Op.const`; it is a binary gate `boolBin isXor₀ x₀ y₀` of two wires $x_0, y_0$ whose gate indices (if gates) are strictly $< r_0$.
   - Any gate $r' < r_0$ cannot lie in $G_{\mathrm{const}}\;c = \emptyset$, $G_{\mathrm{obs}}\;c = \emptyset$, or $G_{\mathrm{mix}}\;c$ (since $r_0 = \min G_{\mathrm{mix}}\;c$). Thus $r' \in G_{\mathrm{guess}}\;c$, which satisfies $\neg\mathrm{wireUsesObs}\;c\;(\mathrm{Wire.gate}\;r')$.
   - Therefore each of $x_0, y_0$ is either an obs input `Wire.input i` ($i < 64$) or an obs-free wire (`¬ wireUsesObs c`). Since $r_0$ uses both obs and guess, one of $x_0, y_0$ is an obs input $o_i$ ($i \in \mathrm{Fin}\,64$) and the other is an obs-free wire $v_0$. By commutativity of `boolBin`, for all $w : \mathrm{u64}$:
     $$w_a = \mathrm{boolBin}\;\mathrm{isXor}_0\;(\mathrm{obs}\;w)_i\;(\mathrm{tr}\;w\;v_0).$$

5. [s5] [ELEM] Refute Case A ($u \in S_{\mathrm{guess}}\;c$).

   - Since $a \in S_{\mathrm{mix}}\;c$ is disjoint from $S_{\mathrm{obs}}\;c$ and $S_{\mathrm{guess}}\;c$, we have $a \neq u$, so $a.\mathrm{val} \ge 5$. Also every $k \in S_{\mathrm{guess}}\;c \setminus \{u\}$ satisfies $k \notin S_{\mathrm{obs}}\;c$ and $k \neq u$, hence $k.\mathrm{val} \ge 5$.
   - **Subcase A1 ($\mathrm{isXor}_0 = \mathrm{false}$, i.e. $w_a = (\mathrm{obs}\;w)_i \wedge \mathrm{tr}\;w\;v_0$):** Evaluate at $w = 1\#64 \ll a.\mathrm{val}$. Since $a \notin S_{\mathrm{guess}}\;c$, every $k \in S_{\mathrm{guess}}\;c$ has $w_k = \mathrm{false}$, so `hzero` gives $\mathrm{tr}\;w\;v_0 = \mathrm{false}$. Meanwhile $w_a = \mathrm{true}$, yielding $\mathrm{true} = \mathrm{false}$.
   - **Subcase A2 ($\mathrm{isXor}_0 = \mathrm{true}$, i.e. $w_a = (\mathrm{obs}\;w)_i \oplus \mathrm{tr}\;w\;v_0$):**
     - If $i = u$: evaluate at $w = 1\#64 \ll a.\mathrm{val}$. As in A1, $\mathrm{tr}\;w\;v_0 = \mathrm{false}$. By `hobs.low5` (since $u.\mathrm{val} < 5$), $(\mathrm{obs}\;w)_u = w_u = \mathrm{false}$ (as $u \neq a$). Meanwhile $w_a = \mathrm{true}$, yielding $\mathrm{true} = \mathrm{false} \oplus \mathrm{false} = \mathrm{false}$.
     - If $i \neq u$: apply `hobs.pair_pattern_lo u i false true` to obtain $r \in \mathrm{Fin}\,32$ such that for $w := \mathrm{BitVec.ofNat}\;64\;r.\mathrm{val}$, $(\mathrm{obs}\;w)_u = \mathrm{false}$ and $(\mathrm{obs}\;w)_i = \mathrm{true}$. By `hobs.low5`, $w_u = (\mathrm{obs}\;w)_u = \mathrm{false}$; for every $k \in S_{\mathrm{guess}}\;c \setminus \{u\}$, $k.\mathrm{val} \ge 5$ and $r.\mathrm{val} < 32$ imply $w_k = \mathrm{false}$. Thus `hzero` gives $\mathrm{tr}\;w\;v_0 = \mathrm{false}$. Since $a.\mathrm{val} \ge 5$, $w_a = \mathrm{false}$, yielding $\mathrm{false} = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$.

6. [s6] [ELEM] Refute Case B ($u \notin S_{\mathrm{guess}}\;c$).

   - Every $k \in S_{\mathrm{guess}}\;c$ satisfies $k \notin S_{\mathrm{obs}}\;c$ and $k \neq u$, hence $k.\mathrm{val} \ge 5$. Consequently, for any $w = \mathrm{BitVec.ofNat}\;64\;r.\mathrm{val}$ ($r < 32$) and for any $w = 1\#64 \ll d.\mathrm{val}$ with $d \notin S_{\mathrm{guess}}\;c$, `hzero` forces every obs-free wire to evaluate to `false`.
   - **Helper (inline):** For any $d, p \in \mathrm{Fin}\,64$ with $d.\mathrm{val} \ge 5$ and $d \notin S_{\mathrm{guess}}\;c$, any $\mathrm{isXor} : \mathrm{Bool}$, and any obs-free wire $v$, the identity $\forall w,\; w_d = \mathrm{boolBin}\;\mathrm{isXor}\;(\mathrm{obs}\;w)_p\;(\mathrm{tr}\;w\;v)$ is impossible:
     - If $\mathrm{isXor} = \mathrm{false}$: test at $w = 1\#64 \ll d.\mathrm{val}$, where $w_d = \mathrm{true}$ and $\mathrm{tr}\;w\;v = \mathrm{false}$.
     - If $\mathrm{isXor} = \mathrm{true}$: pick $j \neq p$ (e.g. `if p = 0 then 1 else 0`) and apply `hobs.pair_pattern_lo p j true false` to get $r \in \mathrm{Fin}\,32$ with $w = \mathrm{BitVec.ofNat}\;64\;r.\mathrm{val}$ and $(\mathrm{obs}\;w)_p = \mathrm{true}$; then $w_d = \mathrm{false}$ ($d \ge 5$) and $\mathrm{tr}\;w\;v = \mathrm{false}$, giving $\mathrm{false} = \mathrm{true}$.
   - **Subcase B1 ($a.\mathrm{val} \ge 5$):** Refuted immediately by the inline helper with $d = a, p = i, v = v_0$.
   - **Subcase B2 ($a.\mathrm{val} < 5$):** Since $a \notin S_{\mathrm{obs}}\;c$ and $a.\mathrm{val} < 5$, we have $a = u$. Hence $b \neq u$ and $b \notin S_{\mathrm{obs}}\;c$, so $b.\mathrm{val} \ge 5$ (and $b \notin S_{\mathrm{guess}}\;c$). By `hobs.low5`, for all $w$:
     $$\mathrm{tr}\;w\;(\mathrm{Wire.gate}\;r_0) = w_u = (\mathrm{obs}\;w)_u.$$
     Now expand gate $r_1 \in G_{\mathrm{mix}}\;c$ (outputting $w_b$) as `boolBin isXor₁ x₁ y₁` with gate indices $< r_1$. Since $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$ and $G_{\mathrm{mix}} = \{r_0, r_1\}$, each of $x_1, y_1$ is either an obs input `Wire.input i₁` (trace $(\mathrm{obs}\;w)_{i_1}$), `Wire.gate r₀` (trace $(\mathrm{obs}\;w)_u$), or an obs-free wire (`¬ wireUsesObs c`).
     - *Both $x_1, y_1$ obs-free:* Impossible because $r_1 \in G_{\mathrm{mix}}\;c$ uses obs.
     - *One in $\{\text{obs input}, r_0\}$ and one obs-free $v_1$:* Then $w_b = \mathrm{boolBin}\;\mathrm{isXor}_1\;(\mathrm{obs}\;w)_p\;(\mathrm{tr}\;w\;v_1)$ for $p \in \{i_1, u\}$, refuted immediately by the inline helper with $d = b$.
     - *Both in $\{\text{obs input}, r_0\}$:* Then $w_b = \mathrm{boolBin}\;\mathrm{isXor}_1\;(\mathrm{obs}\;w)_p\;(\mathrm{obs}\;w)_q$ for some $p, q \in \mathrm{Fin}\,64$.
       - If $\mathrm{isXor}_1 = \mathrm{false}$ (`and`): pick $j \neq p$ and apply `hobs.pair_pattern_hi p j false false` to get $r \in \mathrm{Fin}\,32$ with $w := \mathrm{allOnes}_{64} \oplus \mathrm{BitVec.ofNat}\;64\;r.\mathrm{val}$ and $(\mathrm{obs}\;w)_p = \mathrm{false}$. Since $b.\mathrm{val} \ge 5$ and $r.\mathrm{val} < 32$, $w_b = \mathrm{true}$, giving $\mathrm{true} = \mathrm{false} \wedge (\mathrm{obs}\;w)_q = \mathrm{false}$.
       - If $\mathrm{isXor}_1 = \mathrm{true}$ (`xor`): if $p = q$, then $w_b = \mathrm{false}$ everywhere, contradicted at $w = 1\#64 \ll b.\mathrm{val}$. If $p \neq q$, apply `hobs.pair_pattern_lo p q true false` to get $r \in \mathrm{Fin}\,32$ with $w := \mathrm{BitVec.ofNat}\;64\;r.\mathrm{val}$, $(\mathrm{obs}\;w)_p = \mathrm{true}$, $(\mathrm{obs}\;w)_q = \mathrm{false}$, while $w_b = \mathrm{false}$ ($b \ge 5$), giving $\mathrm{false} = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$.

## 4. Supporting Evidence & Positive Test Cases

Verified via `scratch/verify_obsLt5_hasGuessGate.py` (all checks passed):
1. **Gate-class cardinality forcing:** Exhaustive enumeration over all $(size, |G_{\mathrm{const}}|, |G_{\mathrm{obs}}|, |G_{\mathrm{guess}}|, |G_{\mathrm{mix}}|)$ with $size \le 3$, $|G_{\mathrm{mix}}| \ge 2$, $|G_{\mathrm{guess}}| \ge 1$ yields the unique solution $(3, 0, 0, 1, 2)$.
2. **Order-independence of $\gamma \in G_{\mathrm{guess}}$:** All 3 possible topological orderings of $(\gamma, r_0, r_1)$ with $r_0 < r_1$ — namely $(0, 1, 2)$, $(1, 0, 2)$, and $(2, 0, 1)$ — satisfy:
   - every gate $< r_0$ is in $G_{\mathrm{guess}}\;c$ (hence obs-free), and
   - every gate $< r_1$ is either $r_0$ or in $G_{\mathrm{guess}}\;c$.
3. **Bit-level witness checks:** Verified for all $a \in \{5, \dots, 63\}$ and all $r \in \{0, \dots, 31\}$:
   - $(1\#64 \ll a)_a = \mathrm{true}$ and $(1\#64 \ll a)_k = \mathrm{false}$ for all $k \neq a$;
   - $(\mathrm{BitVec.ofNat}\;64\;r)_k = \mathrm{false}$ for all $k \ge 5$;
   - $(\mathrm{allOnes}_{64} \oplus \mathrm{BitVec.ofNat}\;64\;r)_k = \mathrm{true}$ for all $k \ge 5$.

## 5. Adversarial Refutation & Falsification Attempts

1. **Can `c.outputs k` for $k \in S_{\mathrm{mix}}\;c$ be an input wire?**
   No: `wireSupport (Wire.input ι) = {ι}` is a singleton, so it cannot contain both an index $< 64$ (`wireUsesObs`) and an index $\ge 64$ (`wireUsesGuess`). Thus every $k \in S_{\mathrm{mix}}\;c$ maps to a gate in $G_{\mathrm{mix}}\;c$, so `hmixle : (S_mix c).card ≤ (G_mix c).card` is provable directly from `hinj` even though it is not an explicit hypothesis of this theorem.
2. **What if $\gamma \in G_{\mathrm{guess}}\;c$ precedes $r_0$ (i.e. $\gamma = 0, r_0 = 1, r_1 = 2$)?**
   Gate $r_0$ may read $\mathrm{Wire.gate}\;\gamma$ as its obs-free wire $v_0$. Because `hzero` applies to **every** wire $v$ with `¬ wireUsesObs c v` (not just guess inputs), $\mathrm{tr}\;w\;(\mathrm{Wire.gate}\;\gamma) = \mathrm{false}$ whenever $w$ clears $S_{\mathrm{guess}}\;c$. So the proof works uniformly for all 3 gate orderings.
3. **In Subcase B2 ($a = u < 5$), could $r_0$ be semantically equal to $o_u$ while syntactically in $G_{\mathrm{mix}}\;c$?**
   Yes — e.g. $r_0 = o_u \oplus v_0$ where $v_0$ is identically $0$ on the inverting witness. That is precisely why Subcase B2 does NOT try to refute $r_0$ directly, and instead uses `low5` to rewrite $\mathrm{tr}\;w\;(\mathrm{Wire.gate}\;r_0) = w_u = (\mathrm{obs}\;w)_u$ and refutes $r_1$ (outputting $w_b$ with $b \ge 5$), explicitly handling the syntactic-vs-semantic case where $r_1$ reads $(o_{i_1}, r_0)$ or $(r_0, r_0)$!
4. **In Case A2 ($i = u$ vs. $i \neq u$), why can't we apply `pair_pattern_lo u i false true` when $i = u$?**
   Because `pair_pattern_lo` requires distinct indices $u \neq i$ (and $o_u$ cannot simultaneously be `false` and `true`). Splitting on $i = u$ (where `w = 1#64 <<< a.val` gives $o_u(w) = w_u = 0$ by `low5` while $w_a = 1$) vs. $i \neq u$ (where `pair_pattern_lo u i false true` applies cleanly) completely avoids this pitfall.

## 6. Freshness & Anti-Recycling Audit

- **Prior failed/retired subgoals:** None (0 prior attempts).
- **Proposed `[LEMMA]` subgoals:** None (all 6 steps are `[ELEM]`).
- **Unproved sibling citations:** None. The zero-preservation property is received as the explicit hypothesis `hzero`.

## 7. Open Risks

- Low risk: all 6 steps are elementary and self-contained. The formalizer only needs to match the exact field names of `DecObsProps11` (`low5`, `pair_pattern_lo`, `pair_pattern_hi`) and the `BitVec.getLsbD` lemmas for `1#64 <<< a.val`, `BitVec.ofNat 64 r.val`, and `BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`.
