# Blueprint: card58_guessOnly_zero_on_S_guess
Revision: 1

## 1. Statement

**Target Lean declaration:**
```lean
theorem card58_guessOnly_zero_on_S_guess {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hinv : CircuitInverts obs rs c)
    (hguessD : (S_guess c).card = digitWidth rs)
    (hGc : G_const c = ∅)
    (w : u64) (g : Fin rs.prod)
    (hg : BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w)
    (hwz : ∀ k ∈ S_guess c, w.getLsbD k.val = false) :
    (∀ j : Fin (digitWidth rs), digitBits rs g j = false) ∧
    (∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      ¬ wireUsesObs c v →
      c.program.trace gf2Interp (inputWires rs (obs w) g) v = false)
```

**Plain mathematical statement:**
Let $\mathrm{obs} : \{0,1\}^{64} \to \{0,1\}^{64}$ be any function, $rs$ a list of radices with total bit-width $D := \mathrm{digitWidth}\;rs$, and $c$ a GF(2) circuit with $64 + D$ input wires (64 observation wires followed by $D$ guess wires) and 64 output wires. Assume:
1. $c$ inverts $\mathrm{obs}$ over $rs$ (`CircuitInverts obs rs c`),
2. the number of guess-only output bits $|S_{\mathrm{guess}}\;c|$ equals $D$,
3. $c$ has no constant-only gates ($G_{\mathrm{const}}\;c = \emptyset$).

Then for any seed $w \in \{0,1\}^{64}$ and witness $g \in \mathrm{Fin}\;rs.\mathrm{prod}$ such that $c$ evaluates on $(\mathrm{obs}\;w, g)$ to $w$ and every bit $k \in S_{\mathrm{guess}}\;c$ of $w$ is `false`, we have:
1. every guess digit bit $\mathrm{digitBits}\;rs\;g\;j$ ($j \in \mathrm{Fin}\;D$) is `false`, and
2. every obs-free wire $v$ ($\neg \mathrm{wireUsesObs}\;c\;v$) evaluates to `false` in the circuit trace on $(\mathrm{obs}\;w, g)$.

**Calibration:**
This is a single, self-contained, elementary finite-combinatorics lemma (comparable to a standard textbook exercise combining the pigeonhole principle for equal-cardinality finite sets with structural induction on a circuit DAG). It requires **zero** child `[LEMMA]` nodes: all five steps are direct `[ELEM]` steps that close cleanly inline in ~60–80 lines of Lean.

## 2. Strategy

Define the zero-observation evaluation map $\Phi : (\mathrm{Fin}\;D \to \mathrm{Bool}) \to (S_{\mathrm{guess}}\;c \to \mathrm{Bool})$ by setting all 64 observation inputs to `false` and evaluating the outputs in $S_{\mathrm{guess}}\;c$. Because wires with $\neg\mathrm{wireUsesObs}\;c\;v$ depend only on guess inputs, `CircuitInverts` implies $\Phi$ is surjective; since $|\mathrm{Fin}\;D \to \mathrm{Bool}| = 2^D = 2^{|S_{\mathrm{guess}}\;c|} = |S_{\mathrm{guess}}\;c \to \mathrm{Bool}|$, the pigeonhole principle forces $\Phi$ to be injective. Since $G_{\mathrm{const}}\;c = \emptyset$, every gate in $c$ has nonempty support and is therefore a binary `xor` or `and` gate, so strong induction on gate index shows every wire evaluates to `false` on the all-`false` input, whence $\Phi(0) = 0$. Given $(w, g)$ with $w_k = \mathrm{false}$ for all $k \in S_{\mathrm{guess}}\;c$, we have $\Phi(\mathrm{digitBits}\;rs\;g) = 0 = \Phi(0)$, so injectivity yields $\mathrm{digitBits}\;rs\;g = 0$, and obs-free wire agreement immediately forces every obs-free wire $v$ to evaluate to `false`.

## 3. Proof

Let $D := \mathrm{digitWidth}\;rs$. Define the zero-observation input environment $\mathrm{zeroObsEnv} : (\mathrm{Fin}\;D \to \mathrm{Bool}) \to (\mathrm{Fin}\;(64 + D) \to \mathrm{Bool})$ by
$$\mathrm{zeroObsEnv}(x)(\iota) := \text{if } h : \iota.\mathrm{val} < 64 \text{ then false else } x(\langle \iota.\mathrm{val} - 64, \text{by omega}\rangle),$$
and define $\Phi : (\mathrm{Fin}\;D \to \mathrm{Bool}) \to (S_{\mathrm{guess}}\;c \to \mathrm{Bool})$ by
$$\Phi(x)\;\langle k, hk\rangle := c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\mathrm{zeroObsEnv}\;x)\;(c.\mathrm{outputs}\;k).$$

1. [s1] [ELEM] Agreement of `inputWires` and `zeroObsEnv` on obs-free wires: for any $o : \mathrm{u64}$, $g' : \mathrm{Fin}\;rs.\mathrm{prod}$, and wire $v : \mathrm{Wire}\;(64 + D)\;c.\mathrm{size}$ with $\neg \mathrm{wireUsesObs}\;c\;v$,
   $$c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;o\;g')\;v = c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\mathrm{zeroObsEnv}\;(\mathrm{digitBits}\;rs\;g'))\;v.$$

   *Proof:* Apply `Program.trace_congr`. It suffices to show that for every $\iota \in c.\mathrm{program.wireSupport}\;v$,
   $$\mathrm{inputWires}\;rs\;o\;g'\;\iota = \mathrm{zeroObsEnv}\;(\mathrm{digitBits}\;rs\;g')\;\iota.$$
   By definition of `wireUsesObs`, $\neg\mathrm{wireUsesObs}\;c\;v$ means no $\iota \in c.\mathrm{program.wireSupport}\;v$ satisfies $\iota.\mathrm{val} < 64$. Thus $\neg(\iota.\mathrm{val} < 64)$, so $64 \le \iota.\mathrm{val}$. Letting $j := \langle \iota.\mathrm{val} - 64, \text{by omega}\rangle : \mathrm{Fin}\;D$, we have $\iota = \mathrm{Fin.natAdd}\;64\;j$. On $\mathrm{Fin.natAdd}\;64\;j$, `inputWires rs o g'` evaluates to `digitBits rs g' j` (by `inputWires_natAdd`), and `zeroObsEnv (digitBits rs g')` also evaluates to `digitBits rs g' j` since $\neg(\iota.\mathrm{val} < 64)$.

2. [s2] [ELEM] Surjectivity of $\Phi$: for every $f : S_{\mathrm{guess}}\;c \to \mathrm{Bool}$, there exists $x : \mathrm{Fin}\;D \to \mathrm{Bool}$ such that $\Phi(x) = f$.

   *Proof:* Define $w' : \mathrm{u64}$ by
   $$w' := \mathrm{BitVec.ofFnLE}\;(\lambda k : \mathrm{Fin}\,64 \Rightarrow \text{if } h : k \in S_{\mathrm{guess}}\;c \text{ then } f\;\langle k, h\rangle \text{ else false}).$$
   By `hinv w'`, there exists $g' : \mathrm{Fin}\;rs.\mathrm{prod}$ such that
   $$\mathrm{BitVec.ofFnLE}\;(c.\mathrm{eval}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;(\mathrm{obs}\;w')\;g')) = w'.$$
   Set $x := \mathrm{digitBits}\;rs\;g'$. For each $\langle k, hk\rangle : S_{\mathrm{guess}}\;c$, membership $hk : k \in S_{\mathrm{guess}}\;c$ implies $\neg\mathrm{wireUsesObs}\;c\;(c.\mathrm{outputs}\;k)$. Therefore, by `[s1]`, the definition of `c.eval`, `BitVec.getLsbD_ofFnLE`, and the definition of $w'$,
   $$\Phi(x)\;\langle k, hk\rangle = c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;(\mathrm{obs}\;w')\;g')\;(c.\mathrm{outputs}\;k) = w'.\mathrm{getLsbD}\;k.\mathrm{val} = f\;\langle k, hk\rangle.$$
   By function extensionality, $\Phi(x) = f$.

3. [s3] [ELEM] Injectivity of $\Phi$: $\mathrm{Function.Injective}\;\Phi$.

   *Proof:* Both $\mathrm{Fin}\;D \to \mathrm{Bool}$ and $S_{\mathrm{guess}}\;c \to \mathrm{Bool}$ are finite types with equal cardinality:
   $$|\mathrm{Fin}\;D \to \mathrm{Bool}| = 2^D = 2^{|S_{\mathrm{guess}}\;c|} = |S_{\mathrm{guess}}\;c \to \mathrm{Bool}|$$
   (by `Fintype.card_fun`, `Fintype.card_bool`, `Fintype.card_fin`, `Fintype.card_coe`, and `hguessD`).
   Suppose $\Phi(x_1) = \Phi(x_2)$ with $x_1 \neq x_2$. Then every $y : S_{\mathrm{guess}}\;c \to \mathrm{Bool}$ lies in $(\mathrm{Finset.univ.erase}\;x_1).\mathrm{image}\;\Phi$: by `[s2]`, pick $x$ with $\Phi(x) = y$; if $x = x_1$, use $x_2 \in \mathrm{Finset.univ.erase}\;x_1$ (since $x_2 \neq x_1$ and $\Phi(x_2) = \Phi(x_1) = y$), otherwise use $x \in \mathrm{Finset.univ.erase}\;x_1$. Hence `Finset.univ ⊆ (Finset.univ.erase x₁).image Φ`, so by `Finset.card_le_card`, `Finset.card_image_le`, and `Finset.card_erase_of_mem`,
   $$2^D = |\mathrm{Finset.univ}| \le |(\mathrm{Finset.univ.erase}\;x_1).\mathrm{image}\;\Phi| \le |\mathrm{Finset.univ.erase}\;x_1| = 2^D - 1,$$
   contradicting $1 \le 2^D$. Thus $x_1 = x_2$.

4. [s4] [ELEM] Zero-preservation on all wires under $G_{\mathrm{const}}\;c = \emptyset$: for every wire $v : \mathrm{Wire}\;(64 + D)\;c.\mathrm{size}$,
   $$c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\lambda\_\Rightarrow\mathrm{false})\;v = \mathrm{false},$$
   and consequently $\Phi(\lambda\_\Rightarrow\mathrm{false}) = (\lambda\_\Rightarrow\mathrm{false})$.

   *Proof:* First prove by strong induction on $n : \mathbb{N}$ that for every gate $r : \mathrm{Fin}\;c.\mathrm{size}$ with $r.\mathrm{val} < n$,
   $$c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\lambda\_\Rightarrow\mathrm{false})\;(\mathrm{Wire.gate}\;r) = \mathrm{false}.$$
   Fix $n$ and $r$ with $r.\mathrm{val} < n$. Since `hGc : G_const c = ∅`, we have $r \notin G_{\mathrm{const}}\;c$, so $\mathrm{wireUsesObs}\;c\;(\mathrm{Wire.gate}\;r) \vee \mathrm{wireUsesGuess}\;c\;(\mathrm{Wire.gate}\;r)$, which implies $(c.\mathrm{program.wireSupport}\;(\mathrm{Wire.gate}\;r)).\mathrm{Nonempty}$.
   Case-split on the GF(2) gate operation at line $r$ (`gf2_gate_cases` / `Program.lines_eval` + `program_wire_gate_lt`):
   - `Gf2Op.const b`: impossible, because a constant gate has empty `wireSupport`, contradicting nonemptiness.
   - `Gf2Op.xor` or `Gf2Op.and` on two wires $u_1, u_2$: any wire $u \in \{u_1, u_2\}$ is either `Wire.input ι` (evaluating to `false` by `Program.trace_input`) or `Wire.gate r'` with $r'.\mathrm{val} < r.\mathrm{val} < n$ (evaluating to `false` by the induction hypothesis). Since `false ^^ false = false` and `false && false = false`, gate $r$ evaluates to `false`.

   This proves the claim for all `Wire.gate r` (taking $n = r.\mathrm{val} + 1$), and `Wire.input ι` evaluates to `false` directly by `Program.trace_input`. Finally, since $\mathrm{zeroObsEnv}(\lambda\_\Rightarrow\mathrm{false}) = (\lambda\_\Rightarrow\mathrm{false})$ (both branches return `false`), we obtain $\Phi(\lambda\_\Rightarrow\mathrm{false})\;\langle k, hk\rangle = c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\lambda\_\Rightarrow\mathrm{false})\;(c.\mathrm{outputs}\;k) = \mathrm{false}$.

5. [s5] [ELEM] Combine `[s1]`, `[s3]`, and `[s4]` to discharge both conjuncts of the target goal.

   *Proof:* Given $w, g$ with `hg` and `hwz`, for every $\langle k, hk\rangle : S_{\mathrm{guess}}\;c$, we have $\neg\mathrm{wireUsesObs}\;c\;(c.\mathrm{outputs}\;k)$, so by `[s1]`, `hg` (`BitVec.getLsbD_ofFnLE`), `hwz k hk`, and `[s4]`:
   $$\Phi(\mathrm{digitBits}\;rs\;g)\;\langle k, hk\rangle = c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;(\mathrm{obs}\;w)\;g)\;(c.\mathrm{outputs}\;k) = w.\mathrm{getLsbD}\;k.\mathrm{val} = \mathrm{false} = \Phi(\lambda\_\Rightarrow\mathrm{false})\;\langle k, hk\rangle.$$
   By function extensionality and `[s3]` (injectivity of $\Phi$), $\mathrm{digitBits}\;rs\;g = (\lambda\_\Rightarrow\mathrm{false})$, which immediately gives the first conjunct $\forall j : \mathrm{Fin}\;D,\; \mathrm{digitBits}\;rs\;g\;j = \mathrm{false}$.
   For the second conjunct, let $v : \mathrm{Wire}\;(64 + D)\;c.\mathrm{size}$ satisfy $\neg\mathrm{wireUsesObs}\;c\;v$. By `[s1]`, substituting $\mathrm{digitBits}\;rs\;g = (\lambda\_\Rightarrow\mathrm{false})$, using $\mathrm{zeroObsEnv}(\lambda\_\Rightarrow\mathrm{false}) = (\lambda\_\Rightarrow\mathrm{false})$, and `[s4]`:
   $$c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;(\mathrm{obs}\;w)\;g)\;v = c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\lambda\_\Rightarrow\mathrm{false})\;v = \mathrm{false}.$$

## 4. Supporting Evidence & Positive Test Cases

Verified via `scratch/verify_zero.py`:

1. **$D = 2$, 1-gate linear circuit** ($g_0 = x_0 \oplus x_1$, outputs $[x_0, g_0]$, $G_{\mathrm{const}} = \emptyset$):
   | $(x_0, x_1)$ | Trace $(x_0, x_1, g_0)$ | Outputs $(x_0, g_0)$ |
   |---|---|---|
   | $(0, 0)$ | $(0, 0, 0)$ | $(0, 0)$ |
   | $(0, 1)$ | $(0, 1, 1)$ | $(0, 1)$ |
   | $(1, 0)$ | $(1, 0, 1)$ | $(1, 1)$ |
   | $(1, 1)$ | $(1, 1, 0)$ | $(1, 0)$ |
   The map $\Phi$ is bijective and $(0, 0)$ is the unique preimage of $(0, 0)$, with all trace wires `0`.

2. **$D = 3$, 2-gate nonlinear circuit** ($g_0 = x_0 \wedge x_1$, $g_1 = g_0 \oplus x_2$, outputs $[x_0, x_1, g_1]$, $G_{\mathrm{const}} = \emptyset$):
   All $8 = 2^3$ output triples are attained (image size $8/8$), and $(0, 0, 0)$ is the unique preimage of $(0, 0, 0)$, with all trace wires $(0, 0, 0, 0, 0)$.

## 5. Adversarial Refutation & Falsification Attempts

1. **Boundary case $D = 0$ (`digitWidth rs = 0`):** Both `Fin 0 → Bool` and `S_guess c → Bool` have cardinality $2^0 = 1$. `[s3]` still holds because $x_1 \neq x_2$ would yield $1 \le 0$ (contradiction). `[s4]` still holds for all gates $r$ since `G_const c = ∅` forces nonempty support. First conjunct is vacuously true; second conjunct holds by `[s1]` + `[s4]`.
2. **Boundary case $c.\mathrm{size} = 0$:** `G_const c = ∅` holds vacuously; all wires are `Wire.input ι`; `[s4]` closes immediately via `Program.trace_input`.
3. **Boundary case `rs` contains `0` (`rs.prod = 0`):** Then `g : Fin 0` is uninhabited, so the theorem is vacuously true (`g.elim0`).
4. **Necessity of `hGc : G_const c = ∅` (tested in `scratch/verify_zero.py`):** For $D = 1$ with $g_0 = \mathrm{const}\;1$, $g_1 = x_0 \oplus g_0 = \neg x_0$, and output $[g_1]$, $\Phi$ is bijective, yet $x_0 = 1$ produces output $0$ and trace $(1, 1, 0)$, violating both conjuncts. Hypothesis `hGc` is essential and used in `[s4]`.
5. **Necessity of `hguessD : (S_guess c).card = digitWidth rs` (tested in `scratch/verify_zero.py`):** For $D = 2$ with output $[x_0]$ ($|S_{\mathrm{guess}}| = 1 < 2$), $x = (0, 1)$ gives output $(0)$ while $x_1 = 1 \neq 0$. Hypothesis `hguessD` is essential and used in `[s3]`.

## 6. Freshness & Anti-Recycling Audit

- No `[LEMMA]` subgoals are proposed; all steps `[s1]`–`[s5]` are `[ELEM]`.
- Zero failed subgoals exist in §6 of `context.md`, and no unproved sibling nodes are cited.

## 7. Open Risks

- Low risk: the formalizer should check the exact names of helper lemmas in the repository for `Program.trace_congr`, `inputWires_natAdd`, `gf2_gate_cases` / `Program.lines_eval`, and `BitVec.getLsbD_ofFnLE`, and inline or adapt them if their signatures differ slightly. None of these affect the mathematical soundness of `[s1]`–`[s5]`.
