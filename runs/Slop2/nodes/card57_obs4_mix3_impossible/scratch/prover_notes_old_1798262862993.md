# Prover Notes: card57_obs4_mix3_impossible

## Core Mathematical Idea
We follow the exact mathematical argument of `scratch/blueprint.md` (rigid 3-gate topology + unified predecessor invariant + single-gate extra-wire extraction + pigeonhole/all-ones forcing refutation), proving the target **directly** in `-- [START_PROOF]` to avoid spawning 5 subgoals and duplicating shared local helpers (`gf2_gate_nonempty_cases`, `obs_xor2_ne_highBit`, `obs_xor_ne_highBit_bit`).

## Closed Informal Proof

Let $D := \mathrm{digitWidth}\ rs$, $w_k := w.\mathrm{getLsbD}\ k.\mathrm{val}$, $o_i(w) := (\mathrm{obs}\ w).\mathrm{getLsbD}\ i.\mathrm{val}$, and let $W : \mathrm{InvWitness}\ \mathrm{obs}\ rs\ c$ be obtained via `Classical.choice` from `hinv`.

### Step 1: Witness Accessors
For all $w : u64$ and $k : \mathrm{Fin}\ 64$, extracting bit $k.\mathrm{val}$ from $W.\mathrm{eval\_eq}\ w$ gives $W.\mathrm{tr}\ w\ (c.\mathrm{outputs}\ k) = w_k$. By `Program.trace_input`, `inputWires_castAdd`, and `inputWires_natAdd`, $W.\mathrm{tr}\ w\ (\mathrm{.input}\ (\mathrm{Fin.castAdd}\ D\ i)) = o_i(w)$ and $W.\mathrm{tr}\ w\ (\mathrm{.input}\ (\mathrm{Fin.natAdd}\ 64\ j)) = W.\mathrm{digit}\ w\ j$.

### Step 2: Rigid 3-Gate Topology & Unified Predecessor Invariant
1. Partitioning $\mathrm{Fin}\ c.\mathrm{size}$ by `wireUsesObs` and `wireUsesGuess` gives $|G_{\mathrm{const}}| + |G_{\mathrm{obs}}| + |G_{\mathrm{guess}}| + |G_{\mathrm{mix}}| = c.\mathrm{size}$.
2. Every $k \in S_{\mathrm{mix}}$ satisfies `c.outputs k = .gate r` with $r \in G_{\mathrm{mix}}$ (an input wire cannot have both an index $< 64$ and $\ge 64$ in its singleton support). By injectivity of `c.outputs` and `Wire.gate`, $3 = |S_{\mathrm{mix}}| \le |G_{\mathrm{mix}}| \le c.\mathrm{size} \le 3$.
3. Hence $c.\mathrm{size} = 3$, $|G_{\mathrm{mix}}| = 3$, $G_{\mathrm{mix}} = \mathrm{Finset.univ}$, $G_{\mathrm{guess}} = \emptyset$, and $(S_{\mathrm{mix}}).\mathrm{image}\ c.\mathrm{outputs} = \mathrm{Finset.univ}.\mathrm{image}\ \mathrm{Wire.gate}$, so every gate $r : \mathrm{Fin}\ c.\mathrm{size}$ is `c.outputs x` for some $x \in S_{\mathrm{mix}}$.
4. Let $L_5 := \{0,1,2,3,4\} \subseteq \mathrm{Fin}\ 64$. Since $S_{\mathrm{obs}} \subseteq L_5$ and $|S_{\mathrm{obs}}| = 4$, $|L_5 \setminus S_{\mathrm{obs}}| = 1$, giving a unique $l_0 \in L_5 \setminus S_{\mathrm{obs}}$. Then $l_0.\mathrm{val} < 5$ and every $k \notin S_{\mathrm{obs}}$ satisfies $k = l_0 \lor 5 \le k.\mathrm{val}$.
5. Let $J := \mathrm{guessInIndices}\ c$. Because $G_{\mathrm{guess}} = \emptyset$, every $k \in S_{\mathrm{guess}}$ maps under `c.outputs` to `.input (Fin.natAdd 64 j)` for a unique $j \in J$, and conversely every $j \in J$ comes from a unique $m \in S_{\mathrm{guess}}$ with $m \notin S_{\mathrm{obs}}$, $m \notin S_{\mathrm{mix}}$, and $W.\mathrm{digit}\ w\ j = w_m$. By bijection, $|J| = |S_{\mathrm{guess}}| = 57$.
6. Choose distinct gates $(r_a, r_b)$:
   - If $l_0 \notin S_{\mathrm{mix}}$: take $r_a = 0, r_b = 1$. Any gate $k < r_a$ is vacuous; any gate $k < r_b$ is $r_a$ (evaluating to $w_a$).
   - If $l_0 \in S_{\mathrm{mix}}$ with `c.outputs l₀ = .gate r_l`: take $(r_a, r_b) = (1, 2)$ if $r_l = 0$, $(0, 2)$ if $r_l = 1$, $(0, 1)$ if $r_l = 2$. In all three cases, $r_a, r_b, r_l$ are distinct, $k < r_a \implies k = r_l$, and $k < r_b \implies k = r_l \lor k = r_a$. Moreover $W.\mathrm{tr}\ w\ (\mathrm{.gate}\ r_l) = w_{l_0} = o_{l_0}(w)$ by `hobs.low_lt5`.
   Let $a, b \in S_{\mathrm{mix}}$ be the outputs at $r_a, r_b$. Then $a \neq b$, $5 \le a.\mathrm{val}$, $5 \le b.\mathrm{val}$, every $j \in J$ evaluates to $w_m$ for some $m \notin \{a, b\}$ with $m = l_0 \lor 5 \le m.\mathrm{val}$, every gate $k < r_a$ evaluates to some $o_i(w)$, and every gate $k < r_b$ evaluates to some $o_i(w)$ or to $w_a$.

### Step 3: Shared `DecObsProps11` Barriers
For any $k : \mathrm{Fin}\ 64$ with $5 \le k.\mathrm{val}$:
- `obs_and_ne_highBit`: $\forall w,\ w_k = (o_i(w) \land Y(w))$ is refuted by `hobs.pair_00_B1 i i`, giving $w \in B_1$ with $o_i(w) = \mathrm{false}$ and $w_k = \mathrm{true}$.
- `obs_xor2_ne_highBit`: $\forall w,\ w_k = (o_{i_1}(w) \oplus o_{i_2}(w))$ is refuted by `hobs.lin_indep (twoPow i₁ ^^^ twoPow i₂) false true`, since the mask has weight $\le 2$ (support $\subseteq \{i_1, i_2\}$) and on `seed64 r` we have $w_k = \mathrm{decide}(32 \le r.\mathrm{val})$.
- `obs_xor_ne_highBit_bit`: $\forall w,\ o_i(w) = (w_k \oplus w_m)$ with $m \neq k$: if $5 \le m.\mathrm{val}$, refute via `hobs.pair_11_B0 i i` ($o_i = \mathrm{true}, w_k = w_m = \mathrm{false}$); if $m.\mathrm{val} < 5$, rewrite $w_m = o_m(w)$ by `hobs.low_lt5` and apply `obs_xor2_ne_highBit`.
- `highBit_ne_bit_and` and `highBit_ne_xor_other_bits`: for $m \neq k$ (and $m_1, m_2 \neq k$), evaluating at `BitVec.twoPow 64 k.val` refutes $w_k = (w_m \land Y(w))$ and $w_k = (w_{m_1} \oplus w_{m_2})$.

### Step 4: Gate Unpacking & Extra-Wire Extraction
Every gate $r \in G_{\mathrm{mix}}$ has nonempty support, so by `Program.lines_eval` and induction on `Program` (for `k < r`), it is a binary gate `boolBin isXor (tr v) (tr v')` of two earlier wires $v, v'$ with `wireSupport (.gate r) = wireSupport v ∪ wireSupport v'`.
- For $r_a$: each of $v, v'$ is either `Obs i` or `Guess j` (with `¬wireUsesObs`). `(Obs, Obs)` fails by `obs_and_ne_highBit`/`obs_xor2_ne_highBit`; `(Guess, Guess)` contradicts `wireUsesObs (.gate r_a)`; `(Obs i₀, Guess α₀)` (or symmetric) rules out `AND` via `obs_and_ne_highBit`, yielding `W.digit w α₀ = w_a ^^ o_{i₀}(w)`, and `α₀ ∉ J` by `obs_xor_ne_highBit_bit`.
- For $r_b$: each of $v, v'$ is `Obs i`, `BitA` ($w_a$), or `Guess j` (`¬wireUsesObs`).
  - `(Obs, Obs)`: fails as above.
  - `(Obs, BitA)` / `(BitA, Obs)`: `AND` fails at $2^b$; `XOR` fails by `obs_xor_ne_highBit_bit`.
  - `(BitA, BitA)`: fails at $2^b$ (`true = boolBin isXor false false`).
  - `(Guess, Guess)`: contradicts `wireUsesObs (.gate r_b)`.
  - `(Obs i₁, Guess α₁)` / `(Guess α₁, Obs i₁)`: `AND` fails by `obs_and_ne_highBit`; `XOR` gives `W.digit w α₁ = w_b ^^ o_{i₁}(w)`, and `α₁ ∉ J` by `obs_xor_ne_highBit_bit`.
  - `(BitA, Guess α₁)` / `(Guess α₁, BitA)`: `AND` fails at $2^b$; `XOR` gives `W.digit w α₁ = w_b ^^ w_a`, and `α₁ ∉ J` by `highBit_ne_xor_other_bits`.

### Step 5: Forcing Dichotomy Closure
Apply `hforce1 J hJcard`:
- **Case `D ≤ 58`**: If `α₀ ≠ α₁`, then `insert α₀ (insert α₁ J)` has cardinality `59 ≤ D ≤ 58`, contradiction. Thus `α₀ = α₁`.
  - If `W.digit w α₀ = w_b ^^ w_a`, then `o_{i₀}(w) = w_b`, refuted by `hobs.pair_11_B0 i₀ i₀`.
  - If `W.digit w α₀ = w_b ^^ o_{i₁}(w)`, then `o_{i₀}(w) ^^ o_{i₁}(w) = w_a ^^ w_b`. If `i₀ = i₁`, evaluate at $2^a$ (`true = false`). If `i₀ ≠ i₁`, apply `hobs.lin_indep (twoPow i₀ ^^^ twoPow i₁) false false` to get `twoPow i₀ ^^^ twoPow i₁ = 0#64`, contradicting bit `i₀.val`.
- **Case all-ones forcing on `J`**: Construct $w$ with $w_{l_0} = \mathrm{true}$, $\forall m \ge 5, m \neq a \to w_m = \mathrm{true}$, and $w_a \oplus o_{i_0}(w) = \mathrm{true}$:
  - If `i₀ = l₀`: take $w = \mathrm{allOnes} \oplus 2^a$ ($w_{l_0} = \mathrm{true}$ since $l_0 < 5 \le a$, $w_m = \mathrm{true}$ for $m \neq a$, $w_a = \mathrm{false}$, $o_{l_0}(w) = w_{l_0} = \mathrm{true}$).
  - If `i₀ ≠ l₀`: `hobs.pair_01_B1 i₀ l₀` gives $w \in B_1$ with $o_{i_0}(w) = \mathrm{false}$ and $o_{l_0}(w) = \mathrm{true}$ ($w_{l_0} = o_{l_0}(w) = \mathrm{true}$, $w_m = \mathrm{true}$ for all $m \ge 5$, including $w_a = \mathrm{true}$).
  Then every $j \in J$ has $W.\mathrm{digit}\ w\ j = \mathrm{true}$, so forcing gives $W.\mathrm{digit}\ w\ \alpha_0 = \mathrm{false}$, contradicting $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus o_{i_0}(w) = \mathrm{true}$.
