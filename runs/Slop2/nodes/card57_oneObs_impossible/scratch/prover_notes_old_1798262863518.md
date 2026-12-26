# Informal Proof: `card57_oneObs_impossible`

## Core Mathematical Idea
We combine **GF(2) circuit structural extraction** (wire-support partition + DAG topological ordering) with **Boolean observation barriers** on three concrete test sets:
- $B_0 = \{ \mathrm{ofNat}\ 64\ r \mid r \in \mathrm{Fin}\ 32 \}$ (high bits $k \ge 5$ are all `false`),
- $B_1 = \{ \mathrm{allOnes}\ 64 \oplus \mathrm{ofNat}\ 64\ r \mid r \in \mathrm{Fin}\ 32 \}$ (high bits $k \ge 5$ are all `true`),
- single-bit words $2^a, 2^b$ (`BitVec.twoPow 64`), and
- `seed64 : Fin 64 → u64` (combining $B_0$ and $B_1$, where high bits $k \ge 5$ equal `decide (32 ≤ r.val)`).

We prove the theorem directly in `-- [START_PROOF]`, discharging all seven steps (`s1`–`s7`) of the blueprint in-line.

---

## Step 1: Circuit Structural Extraction (`s1`)
Let $W : \mathrm{InvWitness}\ \mathrm{obs}\ rs\ c$ be obtained by Choice from `hinv : CircuitInverts obs rs c`, so for all $w : u64$,
$$\mathrm{BitVec.ofFnLE}(c.\mathrm{eval}\ \mathrm{gf2Interp}\ (\mathrm{inputWires}\ rs\ (\mathrm{obs}\ w)\ (W.\mathrm{guess}\ w))) = w,$$
which yields:
- $W.\mathrm{tr}\ w\ (c.\mathrm{outputs}\ k) = w.\mathrm{getLsbD}\ k.\mathrm{val}$,
- $W.\mathrm{tr}\ w\ (\mathrm{Wire.input}\ (\mathrm{Fin.castAdd}\ D\ i)) = (\mathrm{obs}\ w).\mathrm{getLsbD}\ i.\mathrm{val}$,
- $W.\mathrm{tr}\ w\ (\mathrm{Wire.input}\ (\mathrm{Fin.natAdd}\ 64\ j)) = W.\mathrm{digit}\ w\ j$,
where $D := \mathrm{digitWidth}\ rs$.

1. **Gate-class partition**: Partitioning `Fin c.size` by `wireUsesObs c (.gate r)` and `wireUsesGuess c (.gate r)` yields
   $$|G_{\mathrm{const}}(c)| + |G_{\mathrm{obs}}(c)| + |G_{\mathrm{guess}}(c)| + |G_{\mathrm{mix}}(c)| = c.\mathrm{size}.$$
2. **Mixed output injection**: Every $k \in S_{\mathrm{mix}}(c)$ has both an obs input ($< 64$) and a guess input ($\ge 64$) in `wireSupport (c.outputs k)`. An input wire `.input idx` has singleton support `{idx}`, impossible. Thus `c.outputs k = .gate r` with $r \in G_{\mathrm{mix}}(c)$. By `hinj` and injectivity of `Wire.gate`,
   $$2 = |S_{\mathrm{mix}}(c)| \le |G_{\mathrm{mix}}(c)|.$$
   Since $|G_{\mathrm{obs}}(c)| = 1$ and $c.\mathrm{size} \le 3$, we immediately get:
   $$c.\mathrm{size} = 3,\quad |G_{\mathrm{mix}}(c)| = 2,\quad G_{\mathrm{const}}(c) = \emptyset,\quad G_{\mathrm{guess}}(c) = \emptyset.$$
3. **Bijection $S_{\mathrm{guess}}(c) \cong \mathrm{guessInIndices}(c)$**:
   For $k \in S_{\mathrm{guess}}(c)$, `c.outputs k` cannot be `.gate r` (else $r \in G_{\mathrm{guess}}(c) = \emptyset$). Thus `c.outputs k = .input idx` with $\mathrm{idx}.\mathrm{val} \ge 64$, so `c.outputs k = .input (Fin.natAdd 64 j)` for a unique $j = \langle \mathrm{idx}.\mathrm{val} - 64, \dots \rangle \in \mathrm{Fin}\ D$. Sending $k \mapsto j$ is a bijection from $S_{\mathrm{guess}}(c)$ to $\mathrm{guessInIndices}(c)$ (injective by `hinj`; surjective because if `c.outputs k = .input (Fin.natAdd 64 j)` then `¬wireUsesObs ∧ wireUsesGuess`, so $k \in S_{\mathrm{guess}}(c)$). Hence
   $$|\mathrm{guessInIndices}(c)| = |S_{\mathrm{guess}}(c)| = 57.$$
4. **Naming gates and mixed outputs**:
   - $|G_{\mathrm{obs}}(c)| = 1$ gives $r_o$ with $G_{\mathrm{obs}}(c) = \{r_o\}$.
   - $|G_{\mathrm{mix}}(c)| = 2$ gives $r_0 < r_1$ with $G_{\mathrm{mix}}(c) = \{r_0, r_1\}$.
   - Since `(S_mix c).image c.outputs ⊆ (G_mix c).image .gate` and both have card 2, they are equal. Hence there exist $a, b \in S_{\mathrm{mix}}(c)$ with `c.outputs a = .gate r₀` and `c.outputs b = .gate r₁`.
   - $a \neq b$ since $r_0 < r_1 \implies r_0 \neq r_1$.
   - Since $a, b \in S_{\mathrm{mix}}(c)$ satisfy `wireUsesGuess`, neither belongs to $S_{\mathrm{obs}}(c) = \{0, 1, 2, 3, 4\}$, hence $5 \le a.\mathrm{val}$ and $5 \le b.\mathrm{val}$.
   - For every $j \in \mathrm{guessInIndices}(c)$, pick $m : \mathrm{Fin}\ 64$ with `c.outputs m = .input (Fin.natAdd 64 j)`. Then `wireUsesGuess c (c.outputs m)` implies $m \notin S_{\mathrm{obs}}(c) = \{0, 1, 2, 3, 4\}$ (so $5 \le m.\mathrm{val}$); `.input _ ≠ .gate _` implies $m \neq a$ and $m \neq b$; and $W.\mathrm{digit}\ w\ j = W.\mathrm{tr}\ w\ (c.\mathrm{outputs}\ m) = w.\mathrm{getLsbD}\ m.\mathrm{val}$.
5. **Binary gate decomposition** (`gf2_gate_nonempty_cases`):
   By induction on `Program`, any gate line $r$ only references gates $k < r$, `trace` evaluates `gf2Interp` on its arguments, and `wireSupport (.gate r)` is the union of supports of its argument wires. Any gate with nonempty support (i.e., `wireUsesObs ∨ wireUsesGuess`) cannot be `Gf2Op.const`, so it is `boolBin isXor u v` with `wireSupport (.gate r) = wireSupport u ∪ wireSupport v` and all gate arguments $< r$.
6. **Shape of $r_o$** (works for any position $r_o \in \mathrm{Fin}\ 3$):
   Decompose $r_o \in G_{\mathrm{obs}}(c)$ as `boolBin isXor_o u v`. Neither $u$ nor $v$ can use guess (since `¬wireUsesGuess c (.gate r_o)`). Neither can be `.gate k`: if $k < r_o$ and `¬wireUsesGuess c (.gate k)`, then $k \in G_{\mathrm{obs}}(c) \cup G_{\mathrm{const}}(c) = \{r_o\}$, contradicting $k < r_o$. Hence $u = \mathrm{.input}\ (\mathrm{castAdd}\ D\ p)$ and $v = \mathrm{.input}\ (\mathrm{castAdd}\ D\ q)$ for some $p, q : \mathrm{Fin}\ 64$, so
   $$\forall w,\quad W.\mathrm{tr}\ w\ (\mathrm{.gate}\ r_o) = \mathrm{boolBin}\ \mathrm{isXor}_o\ (o_p(w))\ (o_q(w)).$$
7. **Shape of earliest mixed gate $r_0$**:
   Decompose $r_0 \in G_{\mathrm{mix}}(c)$ as `boolBin isXor₀ u v`. Any gate $k < r_0$ cannot be in $G_{\mathrm{const}} = \emptyset$, $G_{\mathrm{guess}} = \emptyset$, or $G_{\mathrm{mix}} = \{r_0, r_1\}$ (since $r_0 < r_1$); so $k = r_o$, which does not use guess. Since `wireUsesGuess c (.gate r₀)`, at least one of $u, v$ uses guess; WLOG (by commutativity of `boolBin`) $u$ uses guess. Since no gate $< r_0$ uses guess, $u = \mathrm{.input}\ (\mathrm{natAdd}\ 64\ \alpha_0)$ for some $\alpha_0 : \mathrm{Fin}\ D$, which does not use obs. Since `wireUsesObs c (.gate r₀)`, $v$ must use obs. Thus $v$ is either `.input (castAdd D i₀)` ($Y_0(w) = o_{i_0}(w)$) or `.gate k` with $k < r_0$, forcing $k = r_o$ ($Y_0(w) = \mathrm{boolBin}\ \mathrm{isXor}_o\ o_p(w)\ o_q(w)$). Thus
   $$\forall w,\quad w_a = \mathrm{boolBin}\ \mathrm{isXor}_0\ (W.\mathrm{digit}\ w\ \alpha_0)\ (Y_0(w)).$$
8. **Shape of second mixed gate $r_1$**:
   Decompose $r_1 \in G_{\mathrm{mix}}(c)$ as `boolBin isXor₁ u v`, and set $f(w) = W.\mathrm{tr}\ w\ u$, $g(w) = W.\mathrm{tr}\ w\ v$, so $\forall w,\; w_b = \mathrm{boolBin}\ \mathrm{isXor}_1\ (f(w))\ (g(w))$. Each wire $z \in \{u, v\}$ satisfies:
   - `.input (castAdd D i)` $\implies z \mapsto o_i$,
   - `.input (natAdd 64 j)` with $j \in J$ $\implies z \mapsto w_m$ ($5 \le m.\mathrm{val}, m \neq b$),
   - `.input (natAdd 64 j)` with $j \notin J$ $\implies z \mapsto W.\mathrm{digit}\ \cdot\ j$,
   - `.gate k` ($k < r_1$): either $k = r_o$ ($z \mapsto \mathrm{boolBin}\ \mathrm{isXor}_o\ o_p\ o_q$) or $k = r_0$ ($z \mapsto w_a$, with $5 \le a.\mathrm{val}, a \neq b$).

---

## Step 2: Earliest Mixed Gate & Forcing (`s2`)
Let $J := \mathrm{guessInIndices}(c)$, $|J| = 57$.
1. **Bit lemmas**:
   - On $w \in B_0$: for $5 \le k.\mathrm{val}$, $w_k = \mathrm{false}$.
   - On $w \in B_1$: for $5 \le k.\mathrm{val}$, $w_k = \mathrm{true}$.
   - At $2^k$: $(2^k)_k = \mathrm{true}$, and for $m \neq k$, $(2^k)_m = \mathrm{false}$.
2. **$Y_0$ is not identically `true` on $B_1$**:
   - If $Y_0 = o_{i_0}$: `hobs.pair_00_B1 i₀ i₀` gives $w \in B_1$ with $Y_0(w) = \mathrm{false}$.
   - If $Y_0 = \mathrm{boolBin}\ \mathrm{isXor}_o\ o_p\ o_q$: `hobs.pair_00_B1 p q` gives $w \in B_1$ with $o_p(w) = o_q(w) = \mathrm{false}$, so $Y_0(w) = \mathrm{boolBin}\ \mathrm{isXor}_o\ \mathrm{false}\ \mathrm{false} = \mathrm{false}$ (for both `isXor_o` and even if $p = q$).
3. **`isXor₀ = true` and solving for $\alpha_0$**:
   If `isXor₀ = false`, at the $B_1$ witness $w$ where $Y_0(w) = \mathrm{false}$, $w_a = \mathrm{true}$ (since $5 \le a.\mathrm{val}$), contradicting $w_a = \alpha_0(w) \land \mathrm{false} = \mathrm{false}$. Thus `isXor₀ = true`, and
   $$\forall w,\quad W.\mathrm{digit}\ w\ \alpha_0 = (w_a \oplus Y_0(w)).$$
4. **$\alpha_0 \notin J$**:
   Suppose $\alpha_0 \in J$. Then $\exists m$ with $5 \le m.\mathrm{val}, m \neq a$ and $W.\mathrm{digit}\ w\ \alpha_0 = w_m$, so $\forall w,\; Y_0(w) = w_a \oplus w_m$.
   - On all $w \in B_0$: $Y_0(w) = \mathrm{false} \oplus \mathrm{false} = \mathrm{false}$.
   - At $w = 2^a$: $Y_0(2^a) = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$.
   - Cases on $Y_0$:
     - $Y_0 = o_{i_0}$: `hobs.pair_11_B0 i₀ i₀` gives $w \in B_0$ with $Y_0(w) = \mathrm{true}$, contradiction.
     - $Y_0 = o_p \land o_q$: `hobs.pair_11_B0 p q` gives $w \in B_0$ with $o_p = o_q = \mathrm{true}$, so $Y_0(w) = \mathrm{true}$, contradiction.
     - $Y_0 = o_p \oplus o_q$: if $p = q$, $Y_0(2^a) = \mathrm{false} \neq \mathrm{true}$; if $p \neq q$, `hobs.pair_01_B0 p q` gives $w \in B_0$ with $o_p = \mathrm{false}, o_q = \mathrm{true}$, so $Y_0(w) = \mathrm{true}$, contradiction.
5. **$\mathrm{digitWidth}\ rs \le 58$**:
   Apply `hforce1 J hJcard`. If the right branch `hF` holds, take the $B_1$ witness $w$ where $Y_0(w) = \mathrm{false}$. Every $j \in J$ has $W.\mathrm{digit}\ w\ j = w_m = \mathrm{true}$ (since $5 \le m.\mathrm{val}$ and $w \in B_1$). Thus `hF (W.guess w) _ α₀ hα₀` forces $W.\mathrm{digit}\ w\ \alpha_0 = \mathrm{false}$, contradicting $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus Y_0(w) = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$. Hence $\mathrm{digitWidth}\ rs \le 58$.

---

## Step 3: Unique Extra Wire Collapse (`s3`)
For any $j \notin J$, if $j \neq \alpha_0$ then $|\mathrm{insert}\ j\ (\mathrm{insert}\ \alpha_0\ J)| = 59 \le D \le 58$, impossible. Hence $j = \alpha_0$, so disjunct 4 of both $f$ and $g$ simplifies to $\forall w,\; h(w) = (w_a \oplus Y_0(w))$.

---

## Step 4: Refute `r₁ = AND` (`isXor₁ = false`) (`s4`)
From $w_b = f(w) \land g(w)$, we have $f(w) = \mathrm{true}$ whenever $w_b = \mathrm{true}$ (in particular on all $w \in B_1$ and at $2^b$).
Refute the 4 shapes of $f$:
1. $f = o_i$: `hobs.pair_00_B1 i i` gives $w \in B_1$ with $f(w) = \mathrm{false}$.
2. $f = \mathrm{boolBin}\ \mathrm{isXor}_o\ o_p\ o_q$: `hobs.pair_00_B1 p q` gives $w \in B_1$ with $f(w) = \mathrm{false}$.
3. $f = w_m$ ($m \neq b$): at $2^b$, $f(2^b) = (2^b)_m = \mathrm{false}$.
4. $f = w_a \oplus Y_0$: on all $w \in B_1$, $w_a = \mathrm{true}$, so $Y_0(w) = \mathrm{false}$.
   - $Y_0 = o_{i_0}$: `hobs.pair_11_B1 i₀ i₀` gives $w \in B_1$ with $Y_0(w) = \mathrm{true}$.
   - $Y_0 = o_p \land o_q$: `hobs.pair_11_B1 p q` gives $w \in B_1$ with $Y_0(w) = \mathrm{true}$.
   - $Y_0 = o_p \oplus o_q$: if $p = q$, $Y_0 \equiv \mathrm{false}$, so $f(2^b) = (2^b)_a = \mathrm{false}$ ($a \neq b$); if $p \neq q$, `hobs.pair_01_B1 p q` gives $w \in B_1$ with $Y_0(w) = \mathrm{true}$.

---

## Step 5: Refute `r₁ = XOR`, `r_o = XOR` (`isXor₁ = true, isXor_o = true`) (`s5`)
1. Every wire $h \in \{f, g\}$ has a linear normal form $(L_h, T_h)$ with $|L_h| \le 2$, $\forall m \in T_h,\; 5 \le m.\mathrm{val} \land m \neq b$, and
   $$h(w) = L_h.\mathrm{foldr}\ (\lambda i\, x \Rightarrow o_i(w) \oplus x)\ (T_h.\mathrm{foldr}\ (\lambda m\, x \Rightarrow w_m \oplus x)\ \mathrm{false}).$$
2. Setting $L := L_f \mathbin{++} L_g$ ($|L| \le 4$) and $T := T_f \mathbin{++} T_g$ ($\forall m \in T,\; 5 \le m.\mathrm{val} \land m \neq b$), for all $w : u64$:
   $$w_b = f(w) \oplus g(w) = \mathrm{gf2InnerProduct}\ (\mathrm{obsMask}\ L)\ (\mathrm{obs}\ w) \oplus T.\mathrm{foldr}\ (\lambda m\, x \Rightarrow w_m \oplus x)\ \mathrm{false}.$$
3. On $w = \mathrm{seed64}\ r$ ($r : \mathrm{Fin}\ 64$), every high bit $k$ ($5 \le k.\mathrm{val}$) satisfies $(\mathrm{seed64}\ r)_k = \mathrm{decide}(32 \le r.\mathrm{val})$. By induction on $T$,
   $$T.\mathrm{foldr}\ (\lambda m\, x \Rightarrow (\mathrm{seed64}\ r)_m \oplus x)\ \mathrm{false} = (\mathrm{decide}(|T| \bmod 2 = 1) \land \mathrm{decide}(32 \le r.\mathrm{val})).$$
   Let $\chi := \mathrm{decide}(|T| \bmod 2 = 0)$. Then for all $r : \mathrm{Fin}\ 64$,
   $$\mathrm{gf2InnerProduct}\ (\mathrm{obsMask}\ L)\ (\mathrm{obs}\ (\mathrm{seed64}\ r)) \oplus \mathrm{false} \oplus (\chi \land \mathrm{decide}(32 \le r.\mathrm{val})) = \mathrm{false}.$$
4. Since $\mathrm{wt}(\mathrm{obsMask}\ L) \le |L| \le 4$, we have $\mathrm{wt}(\mathrm{obsMask}\ L) + 0 + \chi.\mathrm{toNat} \le 5 \le 6$. Thus `hobs.lin_indep` yields $\mathrm{obsMask}\ L = 0\#64$.
5. Evaluating globally at $w = 2^b$: `gf2InnerProduct 0#64 (obs (2^b)) = false`, and every $m \in T$ satisfies $m \neq b$ so $(2^b)_m = \mathrm{false}$, hence $T.\mathrm{foldr} = \mathrm{false}$, contradicting $(2^b)_b = \mathrm{true}$.

---

## Step 6: Refute `r₁ = XOR`, `r_o = AND` (`isXor₁ = true, isXor_o = false`) (`s6`)
Define $\mathrm{InTest}(w) := (\exists r : \mathrm{Fin}\ 32,\; w = \mathrm{ofNat}\ 64\ r.\mathrm{val}) \lor w = 2^b$.
1. For any $m$ with $5 \le m.\mathrm{val} \land m \neq b$ and any $w$ with $\mathrm{InTest}(w)$, $w_m = \mathrm{false}$ (in particular $w_a = \mathrm{false}$).
2. Thus each $h \in \{f, g\}$ collapses on $\mathrm{InTest}$ to one of:
   - **(Z)**: $h(w) = \mathrm{false}$,
   - **(O $i$)**: $h(w) = o_i(w)$,
   - **(A)**: $h(w) = (o_p(w) \land o_q(w))$.
3. Meanwhile, $f(w) \oplus g(w) = \mathrm{false}$ for all $w \in B_0$, and $f(2^b) \oplus g(2^b) = \mathrm{true}$.
4. Exhaustive $3 \times 3$ case analysis on $(f, g)$:
   - (Z, Z) or (A, A): at $2^b$, $x \oplus x = \mathrm{false} \neq \mathrm{true}$.
   - (Z, O $i$) or (O $i$, Z): $o_i \equiv \mathrm{false}$ on $B_0$, contradicting `pair_11_B0 i i`.
   - (Z, A) or (A, Z): $o_p \land o_q \equiv \mathrm{false}$ on $B_0$, contradicting `pair_11_B0 p q`.
   - (O $i$, O $j$): if $i = j$, at $2^b$ gives $\mathrm{false} \neq \mathrm{true}$; if $i \neq j$, `pair_01_B0 i j` gives $w \in B_0$ with $o_i \oplus o_j = \mathrm{true}$.
   - (O $l$, A) or (A, O $l$): $(o_p \land o_q) \oplus o_l$ vanishes on $B_0$ and equals `true` at $2^b$.
     - If $p \neq l$: `pair_01_B0 p l` gives $w \in B_0$ with $o_p = \mathrm{false}, o_l = \mathrm{true}$, giving `true`.
     - If $p = l \land q \neq l$: `pair_01_B0 q l` gives $w \in B_0$ with $o_q = \mathrm{false}, o_l = \mathrm{true}$, giving `true`.
     - If $p = l \land q = l$: at $2^b$, $(o_l \land o_l) \oplus o_l = \mathrm{false} \neq \mathrm{true}$.

Every case yields `False`. QED.
