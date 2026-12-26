# Blueprint: card57_oneGuess_nonOutput_impossible
Revision: 1

## 1. Statement
We must prove:
```lean
theorem card57_oneGuess_nonOutput_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGg1 : (G_guess c).card = 1)
    (hnoOut : ∀ r ∈ G_guess c, ∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate r)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
```
In plain mathematics: let $\mathrm{obs} : \mathrm{u64} \to \mathrm{u64}$ satisfy `DecObsProps11`, let $rs : \mathrm{List}\ \mathbb{N}$ be a mixed-radix base list with bit-width $D := \mathrm{digitWidth}\ rs$, and let $c$ be a GF(2) circuit of size $\le 3$ inverting $\mathrm{obs}$ with injective outputs such that:
- $S_{\mathrm{obs}}(c) = \{0, 1, 2, 3, 4\}$, $|S_{\mathrm{guess}}(c)| = 57$, $|S_{\mathrm{mix}}(c)| = 2$;
- $|G_{\mathrm{guess}}(c)| = 1$, and the unique guess-only gate $\gamma$ is **not** wired to any output $c.\mathrm{outputs}\ k$;
- `hforce1` holds: for every 57-element subset $J \subseteq \mathrm{Fin}\ D$, either $D \le 58$, or every guess $g \in \mathrm{Fin}\ rs.\mathrm{prod}$ setting all bits in $J$ to `true` forces every bit $e \notin J$ to `false`.

Then no such circuit exists (`False`). Note that `hnonconst` is not required because $S_{\mathrm{obs}}(c) = \{0, 1, 2, 3, 4\}$ is already disjoint from both $S_{\mathrm{guess}}(c)$ and $S_{\mathrm{mix}}(c)$, immediately forcing $5 \le k.\mathrm{val}$ for every $k \in S_{\mathrm{guess}}(c) \cup S_{\mathrm{mix}}(c)$.

**Calibration**: This is a self-contained, medium-complexity rigid-topology circuit refutation comparable to `card58_oneGuessGate_impossible` + `mixed_allThree_impossible` combined in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) (lines 3405–3602). Because `Minecraft/Decoration/Example_1_0.lean` is a `module` whose helper lemmas are private, proving this goal requires both (a) pure `Cslib.Circuits.Program` DAG/support extraction for the 3-gate topology, and (b) two distinct Boolean/`BitVec` refutations against `DecObsProps11` (all-ones forcing on $B_1$ vs. $D \le 58$ collapse on $B_0 \cup \{2^b\}$). Accordingly, it naturally splits into **three orthogonal, mutually independent `[LEMMA]` subgoals** (`s1`, `s2`, `s3`) with zero duplicated circuit machinery and a ~30-line `[ELEM]` glue proof (`s4`).

## 2. Strategy
We decouple the circuit-DAG topology from the `BitVec`/`DecObsProps11` refutations along three clean mathematical boundaries (adapting the structural wire-decomposition pattern of `Minecraft/Decoration/Example_1_0.lean` and the parent blueprint [nodes/regime_card57_impossible/scratch/blueprint.md](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/regime_card57_impossible/scratch/blueprint.md), while simplifying the $D \le 58$ branch so it requires **only four** of the ten fields of `DecObsProps11` — `pair_00_B1`, `pair_11_B1`, `pair_11_B0`, `pair_01_B0` — and zero linear-independence machinery):
1. **Pure circuit structural extraction (`s1`)**: From `c.size ≤ 3`, `hinj`, `hobsEq`, `h57`, `hmix2`, `hGg1`, `hnoOut` alone (without `obs`, `rs`, `hinv`, or `hforce1`), force $c.\mathrm{size} = 3$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, $G_{\mathrm{guess}} = \{\gamma\}$, $G_{\mathrm{mix}} = \{r_0, r_1\}$ with $r_0 < r_1$ outputting distinct high bits $a, b \ge 5$, and $|J| = 57$ for $J := \mathrm{guessInIndices}\ c$. Regardless of which of the 3 orderings $(\gamma, r_0, r_1) \in \{(0,1,2), (1,0,2), (2,0,1)\}$ occurs, extract explicit trace formulas for $\gamma$ (`boolBin` of two guess inputs $p, q$), $r_0$ (`boolBin` of an obs input $i_0$ and $Y \in \{\gamma, \mathrm{guess}\ j_0\}$), and $r_1$ (`boolBin` of two wires $A, B \in \{\mathrm{obs}\ i, \mathrm{guess}\ j, r_0, \gamma\}$).
2. **All-ones forcing refutation on $B_1$ (`s2`)**: Whenever every guess setting $J$ to `true` forces all $e \notin J$ to `false`, every seed $w_r = \mathrm{allOnes} \oplus \mathrm{ofNat}\ 64\ r$ ($r < 32$) in $B_1$ fixes **every** guess bit $U\ w_r\ e = \mathrm{decide}(e \in J)$ independently of $r$. Thus $r_0$ cannot be `AND` (by `pair_00_B1 i₀ i₀`), and if $r_0$ is `XOR`, $Y(w_r)$ is constant $c_Y$ across all of $B_1$, forcing $o_{i_0}(w_r) = !c_Y$ on all of $B_1$ — contradicting `pair_00_B1 i₀ i₀` ($c_Y = \mathrm{false}$) or `pair_11_B1 i₀ i₀` ($c_Y = \mathrm{true}$).
3. **Small-width ($D \le 58$) collapse onto $T_b := B_0 \cup \{2^b\}$ (`s3`)**: First kill `isXor₀ = false` on $B_1$ via `pair_00_B1 i₀ i₀`. On $T_b = \{\mathrm{ofNat}\ 64\ r : r < 32\} \cup \{2^b\}$, every $m \in S_{\mathrm{guess}}$ and $a$ satisfy $m, a \ge 5$ and $m, a \neq b$, so every $j \in J$ and $r_0 (= w_a)$ vanish identically on $T_b$, forcing $Y(w) = o_{i_0}(w)$ on all of $T_b$. Since $|(\mathrm{Fin}\ D) \setminus J| \le 1$, any case with $Y = 0$ on $B_0$ (including all of $D = 57$, $Y = j_0 \in J$, and 5 of the 8 $(p, q, \mathrm{isXor}_\gamma)$ cases for $Y = \gamma$) immediately contradicts `pair_11_B0 i₀ i₀`; in every surviving case, there is a unique extra wire $\alpha \notin J$ with $U\ w\ \alpha = o_{i_0}(w)$ on $T_b$, which forces **every** wire before $r_1$ (all obs inputs, all guess inputs, $r_0$, and $\gamma$) to evaluate on $T_b$ to either constant `false` or $o_k(w)$. Thus $w_b = r_1$ evaluates on $T_b$ to one of `0`, $o_k$, $o_i \land o_j$, or $o_i \oplus o_j$, each refuted by evaluating at $2^b$ or on $B_0$ via `pair_11_B0` / `pair_01_B0`.

Difficulty is genuinely distributed across three independent, orthogonal lemmas (`s1`, `s2`, `s3`), so no single step is tagged `[CRUX]`.

## 3. Proof

### Shared Context Already in Scope
From the root scaffold (`decoration_seed_1_1_3_2pow58_impossible`), the following are already defined and in scope: `boolBin`, `DecObsProps11`, `wireUsesObs`, `wireUsesGuess`, `G_const`, `G_obs`, `G_guess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`, `guessInIndices`, `CircuitInverts`, `InvWitness`, `CircuitInverts.witness`, `InvWitness.env`, `InvWitness.tr`, `InvWitness.digit`, as well as `u64`, `Gf2Circuit`, `gf2Interp`, `gf2Sig`, `Gf2Op`, `digitWidth`, `digitBits`, `inputWires`, `inputWires_castAdd`, `inputWires_natAdd`.

---

### Proof Steps

1. `[s1]` `[LEMMA]` `oneGuess_nonOutput_circuit_decomp : ∀ {D : ℕ} (c : Gf2Circuit (64 + D) 64), c.size ≤ 3 → Function.Injective c.outputs → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_guess c).card = 1 → (∀ r ∈ G_guess c, ∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate r) → ∃ (a b : Fin 64) (isXor_γ isXor₀ isXor₁ : Bool) (p q : Fin D) (i₀ : Fin 64) (Y A B : (Fin (64 + D) → Bool) → Bool), a ≠ b ∧ 5 ≤ a.val ∧ 5 ≤ b.val ∧ (guessInIndices c).card = 57 ∧ (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧ ((∀ x, Y x = boolBin isXor_γ (x (Fin.natAdd 64 p)) (x (Fin.natAdd 64 q))) ∨ (∃ j₀ : Fin D, ∀ x, Y x = x (Fin.natAdd 64 j₀))) ∧ (∀ x, c.program.trace gf2Interp x (c.outputs a) = boolBin isXor₀ (x (Fin.castAdd D i₀)) (Y x)) ∧ ((∃ i : Fin 64, ∀ x, A x = x (Fin.castAdd D i)) ∨ (∃ j : Fin D, ∀ x, A x = x (Fin.natAdd 64 j)) ∨ (∀ x, A x = c.program.trace gf2Interp x (c.outputs a)) ∨ (∀ x, A x = boolBin isXor_γ (x (Fin.natAdd 64 p)) (x (Fin.natAdd 64 q)))) ∧ ((∃ i : Fin 64, ∀ x, B x = x (Fin.castAdd D i)) ∨ (∃ j : Fin D, ∀ x, B x = x (Fin.natAdd 64 j)) ∨ (∀ x, B x = c.program.trace gf2Interp x (c.outputs a)) ∨ (∀ x, B x = boolBin isXor_γ (x (Fin.natAdd 64 p)) (x (Fin.natAdd 64 q)))) ∧ (∀ x, c.program.trace gf2Interp x (c.outputs b) = boolBin isXor₁ (A x) (B x))`

   **Why massively simpler than the parent goal**: Pure structural GF(2) circuit/DAG theorem over an abstract width $D : \mathbb{N}$. Contains zero `obs`, zero `DecObsProps11`, zero `BitVec` arithmetic, zero `rs`/`digitWidth`/`digitBits`, zero `CircuitInverts`, and zero `hforce1`. Its conclusion completely eliminates `Wire` and `Fin c.size` indices so downstream refutations never touch `Cslib.Circuits`.

   **Complete Bedrock Proof**:
   1. **Low-level `Cslib.Circuits.Program` gate-line lemmas** (exact pattern of `Minecraft/Decoration/Example_1_0.lean` lines 2286–2387):
      - `program_wire_gate_lt`: by structural induction on `p : Program gf2Sig n g` (`empty` via `Fin.elim0`; `gate q line` via `Fin.lastCases`, `Program.lines_gate_last`, `Program.lines_gate_castSucc`, `Wire.Renaming.castSucc_apply`), any gate wire `j` read by line `r` satisfies `j < r`.
      - `program_trace_gate` and `program_wireSupport_gate`: immediate from `Program.lines_eval`.
      - `gf2_gate_nonempty_cases`: if `wireUsesObs c (.gate r) ∨ wireUsesGuess c (.gate r)`, then `(c.program.lines r).op` cannot be `Gf2Op.const b` (whose `wireSupport` is `∅`), so it is `Gf2Op.xor` (`isXor = true`) or `Gf2Op.and` (`isXor = false`), yielding `v, v' : Wire (64 + D) c.size` such that every gate index referenced by `v` or `v'` is strictly `< r`, `wireSupport (.gate r) = wireSupport v ∪ wireSupport v'`, and `∀ x, trace x (.gate r) = boolBin isXor (trace x v) (trace x v')`.
      - Basic input wire support facts: `wireUsesObs c (.input idx) ↔ idx.val < 64`, `wireUsesGuess c (.input idx) ↔ 64 ≤ idx.val` (from `Program.wireSupport_input`), and `inputIndex_obs_or_guess`: every `ι : Fin (64 + D)` is either `Fin.castAdd D i` (`i : Fin 64`) or `Fin.natAdd 64 j` (`j : Fin D`).
   2. **Exact gate-class and output-class cardinalities**:
      - Every $k \in S_{\mathrm{mix}}\ c$ satisfies $\exists r \in G_{\mathrm{mix}}\ c,\; c.\mathrm{outputs}\ k = \mathrm{.gate}\ r$: if $c.\mathrm{outputs}\ k = \mathrm{.input}\ \iota$, then $\iota.\mathrm{val} < 64$ and $64 \le \iota.\mathrm{val}$, impossible.
      - Thus $(S_{\mathrm{mix}}\ c).\mathrm{image}\ c.\mathrm{outputs} \subseteq (G_{\mathrm{mix}}\ c).\mathrm{image}\ \mathrm{Wire.gate}$. By `Finset.card_le_card`, `Finset.card_image_of_injective _ hinj`, and injectivity of `Wire.gate`, we get $2 = (S_{\mathrm{mix}}\ c).\mathrm{card} \le (G_{\mathrm{mix}}\ c).\mathrm{card}$.
      - By `Finset.card_filter_add_card_filter_not` applied twice on `Finset.univ : Finset (Fin c.size)`,
        $$(G_{\mathrm{const}}\ c).\mathrm{card} + (G_{\mathrm{obs}}\ c).\mathrm{card} + (G_{\mathrm{guess}}\ c).\mathrm{card} + (G_{\mathrm{mix}}\ c).\mathrm{card} = c.\mathrm{size}.$$
      - Combined with `hsize : c.size ≤ 3`, `hGg1 : (G_guess c).card = 1`, and $2 \le (G_{\mathrm{mix}}\ c).\mathrm{card}$, we obtain:
        $$c.\mathrm{size} = 3, \quad (G_{\mathrm{mix}}\ c).\mathrm{card} = 2, \quad G_{\mathrm{const}}\ c = \emptyset, \quad G_{\mathrm{obs}}\ c = \emptyset.$$
   3. **Extracting $\gamma$, $r_0 < r_1$, and mixed outputs $a, b \ge 5$**:
      - By `Finset.card_eq_one.mp hGg1`, obtain $\gamma : \mathrm{Fin}\ c.\mathrm{size}$ with $G_{\mathrm{guess}}\ c = \{\gamma\}$.
      - Since $(G_{\mathrm{mix}}\ c).\mathrm{card} = 2 > 0$, `G_mix c` is nonempty (`Finset.card_pos`). Set $r_0 := (G_{\mathrm{mix}}\ c).\mathrm{min}'\ h_{\mathrm{ne}}$, so $r_0 \in G_{\mathrm{mix}}\ c$ (`Finset.min'_mem`) and $\forall r \in G_{\mathrm{mix}}\ c,\; r_0 \le r$ (`Finset.min'_le`).
      - By `Finset.card_erase_of_mem`, $((G_{\mathrm{mix}}\ c).\mathrm{erase}\ r_0).\mathrm{card} = 1$, so `Finset.card_eq_one` gives $r_1$ with $(G_{\mathrm{mix}}\ c).\mathrm{erase}\ r_0 = \{r_1\}$. Then $r_1 \in G_{\mathrm{mix}}\ c$, $r_1 \neq r_0$, and since $r_0 \le r_1$ we have $r_0 < r_1$; moreover $\forall r \in G_{\mathrm{mix}}\ c,\; r = r_0 \lor r = r_1$.
      - Since $(S_{\mathrm{mix}}\ c).\mathrm{image}\ c.\mathrm{outputs} \subseteq (G_{\mathrm{mix}}\ c).\mathrm{image}\ \mathrm{Wire.gate}$ and both finsets have cardinality $2$, `Finset.eq_of_subset_of_card_le` gives equality. Hence there exist $a, b \in S_{\mathrm{mix}}\ c$ with $c.\mathrm{outputs}\ a = \mathrm{.gate}\ r_0$ and $c.\mathrm{outputs}\ b = \mathrm{.gate}\ r_1$.
      - $a \neq b$: if $a = b$, then $\mathrm{.gate}\ r_0 = \mathrm{.gate}\ r_1$, so $r_0 = r_1$, contradicting $r_0 < r_1$.
      - **High-bit helper**: for any $k : \mathrm{Fin}\ 64$ with $\mathrm{wireUsesGuess}\ c\ (c.\mathrm{outputs}\ k)$, we have $5 \le k.\mathrm{val}$: if $k.\mathrm{val} < 5$, then $k \in (\{0, 1, 2, 3, 4\} : \mathrm{Finset}\ (\mathrm{Fin}\ 64)) = S_{\mathrm{obs}}\ c$, whose definition gives $\neg \mathrm{wireUsesGuess}\ c\ (c.\mathrm{outputs}\ k)$, contradiction. Applying this yields $5 \le a.\mathrm{val}$ and $5 \le b.\mathrm{val}$.
   4. **Bijection $S_{\mathrm{guess}}\ c \leftrightarrow \mathrm{guessInIndices}\ c$ (`(guessInIndices c).card = 57`)**:
      - For every $k \in S_{\mathrm{guess}}\ c$: $c.\mathrm{outputs}\ k$ uses guess and not obs. It cannot be $\mathrm{.gate}\ r$ (else $r \in G_{\mathrm{guess}}\ c$, contradicting `hnoOut r hr k`), so it is $\mathrm{.input}\ \iota$ with $64 \le \iota.\mathrm{val}$, i.e., $\exists j : \mathrm{Fin}\ D,\; c.\mathrm{outputs}\ k = \mathrm{.input}\ (\mathrm{Fin.natAdd}\ 64\ j)$.
      - Conversely, for every $j \in \mathrm{guessInIndices}\ c$, by definition $\exists m : \mathrm{Fin}\ 64,\; c.\mathrm{outputs}\ m = \mathrm{.input}\ (\mathrm{Fin.natAdd}\ 64\ j)$. Such $m$ satisfies $\neg\mathrm{wireUsesObs}$ and $\mathrm{wireUsesGuess}$, so $m \in S_{\mathrm{guess}}\ c$, hence $5 \le m.\mathrm{val}$; and $m \neq a, m \neq b$ since $c.\mathrm{outputs}\ m$ is `.input _` while $c.\mathrm{outputs}\ a, c.\mathrm{outputs}\ b$ are `.gate _`.
      - By `Finset.card_bij` (using `hinj` and injectivity of `Fin.natAdd 64`), `(guessInIndices c).card = (S_guess c).card = 57`.
   5. **Shape of $\gamma$ (`unique_guessGate_shape`)**:
      - Since $\gamma \in G_{\mathrm{guess}}\ c$ uses guess, `gf2_gate_nonempty_cases` gives `isXor_γ`, `v, v'` with supports contained in `wireSupport (.gate γ)` and gate indices $< \gamma$.
      - For each $u \in \{v, v'\}$: $u$ cannot be `.gate k` (since `wireSupport (.gate k) ⊆ wireSupport (.gate γ)` gives `¬wireUsesObs c (.gate k)`; if `wireUsesGuess` then $k \in G_{\mathrm{guess}}\ c = \{\gamma\}$ contradicting $k < \gamma$, else $k \in G_{\mathrm{const}}\ c = \emptyset$). And $u$ cannot be `.input (Fin.castAdd D i)` (else $\gamma$ would use obs). Hence $v = \mathrm{.input}\ (\mathrm{Fin.natAdd}\ 64\ p)$ and $v' = \mathrm{.input}\ (\mathrm{Fin.natAdd}\ 64\ q)$ for some $p, q : \mathrm{Fin}\ D$, giving $\forall x,\; \mathrm{trace}\ x\ (\mathrm{.gate}\ \gamma) = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ (x(\mathrm{natAdd}\ 64\ p))\ (x(\mathrm{natAdd}\ 64\ q))$.
      - Note this holds uniformly for all 3 orderings $(\gamma, r_0, r_1) \in \{(0,1,2), (1,0,2), (2,0,1)\}$.
   6. **Shape of earliest mixed gate $r_0$ (`c.outputs a = .gate r₀`)**:
      - By `gf2_gate_nonempty_cases`, obtain `isXor₀`, `u₀, u₁` with gate indices $< r_0$ and `wireSupport (.gate r₀) = wireSupport u₀ ∪ wireSupport u₁`.
      - For any wire $u$ with gate indices $< r_0$: if $u = \mathrm{.input}\ \iota$, either $\iota = \mathrm{castAdd}\ D\ i$ (uses obs, not guess) or $\iota = \mathrm{natAdd}\ 64\ j$ (obs-free); if $u = \mathrm{.gate}\ k$, then $k < r_0$ rules out $k \in G_{\mathrm{mix}}\ c$ (by minimality of $r_0$), and $G_{\mathrm{obs}}\ c = G_{\mathrm{const}}\ c = \emptyset$ forces $k \in G_{\mathrm{guess}}\ c = \{\gamma\}$, so $u = \mathrm{.gate}\ \gamma$ (obs-free).
      - Since $r_0$ uses both obs and guess, the two arguments cannot both be obs inputs (no guess) and cannot both be obs-free (no obs). By `boolBin_comm`, WLOG one argument is `.input (Fin.castAdd D i₀)` and the other is $w_Y \in \{\mathrm{.gate}\ \gamma\} \cup \{\mathrm{.input}\ (\mathrm{Fin.natAdd}\ 64\ j_0)\}$. Setting $Y(x) := \mathrm{trace}\ x\ w_Y$ yields the exact clauses for $Y$ and $c.\mathrm{outputs}\ a$.
   7. **Shape of second mixed gate $r_1$ (`c.outputs b = .gate r₁`)**:
      - By `gf2_gate_nonempty_cases`, obtain `isXor₁`, `w₀, w₁` with gate indices $< r_1$ and $\forall x,\; \mathrm{trace}\ x\ (\mathrm{.gate}\ r_1) = \mathrm{boolBin}\ \mathrm{isXor}_1\ (\mathrm{trace}\ x\ w_0)\ (\mathrm{trace}\ x\ w_1)$.
      - For any wire $u$ with gate indices $< r_1$:
        - If $u = \mathrm{.input}\ \iota$: by `inputIndex_obs_or_guess`, either $\mathrm{trace}\ x\ u = x(\mathrm{castAdd}\ D\ i)$ or $\mathrm{trace}\ x\ u = x(\mathrm{natAdd}\ 64\ j)$.
        - If $u = \mathrm{.gate}\ k$: $k < r_1$ implies $k \neq r_1$. Case-splitting on `(wireUsesObs c (.gate k), wireUsesGuess c (.gate k))` against $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, $G_{\mathrm{guess}} = \{\gamma\}$, $G_{\mathrm{mix}} = \{r_0, r_1\}$ forces either $k = r_0$ (so $\mathrm{trace}\ x\ u = \mathrm{trace}\ x\ (c.\mathrm{outputs}\ a)$) or $k = \gamma$ (so $\mathrm{trace}\ x\ u = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ (x(\mathrm{natAdd}\ 64\ p))\ (x(\mathrm{natAdd}\ 64\ q))$).
      - Setting $A(x) := \mathrm{trace}\ x\ w_0$ and $B(x) := \mathrm{trace}\ x\ w_1$ closes all remaining clauses.

2. `[s2]` `[LEMMA]` `oneGuess_nonOutput_allOnes_impossible : ∀ {obs : u64 → u64} {D : ℕ}, DecObsProps11 obs → ∀ (U : u64 → Fin D → Bool) (J : Finset (Fin D)), (∀ j ∈ J, ∃ m : Fin 64, 5 ≤ m.val ∧ ∀ w : u64, U w j = w.getLsbD m.val) → (∀ w : u64, (∀ j ∈ J, U w j = true) → ∀ e : Fin D, e ∉ J → U w e = false) → ∀ {a i₀ : Fin 64}, 5 ≤ a.val → ∀ (isXor₀ isXor_γ : Bool) (p q : Fin D) (Y : u64 → Bool), ((∀ w : u64, Y w = boolBin isXor_γ (U w p) (U w q)) ∨ (∃ j₀ : Fin D, ∀ w : u64, Y w = U w j₀)) → (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (Y w)) → False`

   **Why massively simpler than the parent goal**: Pure ~45-line `BitVec`/`Bool` lemma over $B_1$. Completely eliminates circuits, `Cslib.Circuits.Program`, wire supports, $r_1$, $b$, $rs$, `digitBits`, and cardinality bounds. Uses only two fields of `DecObsProps11` (`pair_00_B1` and `pair_11_B1`).

   **Complete Bedrock Proof**:
   1. **High bits on $B_1$**: For every $r : \mathrm{Fin}\ 32$ and every $k : \mathrm{Fin}\ 64$ with $5 \le k.\mathrm{val}$, define $w_r := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$. Then $r.\mathrm{val} < 32 = 2^5 \le 2^{k.\mathrm{val}}$, so by `BitVec.getLsbD_ofNat` and `Nat.testBit_lt_two_pow`, $(\mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}).\mathrm{getLsbD}\ k.\mathrm{val} = \mathrm{false}$. By `BitVec.getLsbD_xor` and `BitVec.getLsbD_allOnes` (with $k.\mathrm{val} < 64$), we get $w_r.\mathrm{getLsbD}\ k.\mathrm{val} = \mathrm{true}$.
   2. **Case `isXor₀ = false` (`AND`)**: Apply `hobs.pair_00_B1 i₀ i₀` to obtain $r : \mathrm{Fin}\ 32$ with $(\mathrm{obs}\ w_r).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{false}$. Specializing `hr0 w_r` gives $\mathrm{true} = w_r.\mathrm{getLsbD}\ a.\mathrm{val} = \mathrm{false} \land Y\ w_r = \mathrm{false}$, contradiction.
   3. **Case `isXor₀ = true` (`XOR`)**:
      - For every $r : \mathrm{Fin}\ 32$ and every $j \in J$, `hJ j hj` provides $m$ with $5 \le m.\mathrm{val}$ and $U\ w_r\ j = w_r.\mathrm{getLsbD}\ m.\mathrm{val} = \mathrm{true}$.
      - Therefore `hF w_r` applies, yielding $\forall e \notin J,\; U\ w_r\ e = \mathrm{false}$.
      - Combining both cases, for ALL $r : \mathrm{Fin}\ 32$ and ALL $e : \mathrm{Fin}\ D$:
        $$U\ w_r\ e = \mathrm{decide}(e \in J).$$
      - Hence there is a single constant $c_Y : \mathrm{Bool}$ (independent of $r$) such that $\forall r : \mathrm{Fin}\ 32,\; Y\ w_r = c_Y$:
        - If `hY` is `Or.inl hγ`, set $c_Y := \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ (\mathrm{decide}(p \in J))\ (\mathrm{decide}(q \in J))$.
        - If `hY` is `Or.inr ⟨j₀, hj₀⟩`, set $c_Y := \mathrm{decide}(j_0 \in J)$.
      - Specializing `hr0 w_r` for any $r : \mathrm{Fin}\ 32$ yields $\mathrm{true} = ((\mathrm{obs}\ w_r).\mathrm{getLsbD}\ i_0.\mathrm{val} \oplus c_Y)$.
      - Case-split on $c_Y$:
        - If $c_Y = \mathrm{false}$: `hobs.pair_00_B1 i₀ i₀` gives $r : \mathrm{Fin}\ 32$ with $(\mathrm{obs}\ w_r).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{false}$, yielding $\mathrm{true} = \mathrm{false} \oplus \mathrm{false} = \mathrm{false}$, contradiction.
        - If $c_Y = \mathrm{true}$: `hobs.pair_11_B1 i₀ i₀` gives $r : \mathrm{Fin}\ 32$ with $(\mathrm{obs}\ w_r).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{true}$, yielding $\mathrm{true} = \mathrm{true} \oplus \mathrm{true} = \mathrm{false}$, contradiction.

3. `[s3]` `[LEMMA]` `oneGuess_nonOutput_smallD_impossible : ∀ {obs : u64 → u64} {D : ℕ}, DecObsProps11 obs → D ≤ 58 → ∀ (U : u64 → Fin D → Bool) (J : Finset (Fin D)), J.card = 57 → ∀ {a b i₀ : Fin 64}, a ≠ b → 5 ≤ a.val → 5 ≤ b.val → (∀ j ∈ J, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, U w j = w.getLsbD m.val) → ∀ (isXor_γ isXor₀ isXor₁ : Bool) (p q : Fin D) (Y A B : u64 → Bool), ((∀ w : u64, Y w = boolBin isXor_γ (U w p) (U w q)) ∨ (∃ j₀ : Fin D, ∀ w : u64, Y w = U w j₀)) → (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (Y w)) → ((∃ i : Fin 64, ∀ w : u64, A w = (obs w).getLsbD i.val) ∨ (∃ j : Fin D, ∀ w : u64, A w = U w j) ∨ (∀ w : u64, A w = w.getLsbD a.val) ∨ (∀ w : u64, A w = boolBin isXor_γ (U w p) (U w q))) → ((∃ i : Fin 64, ∀ w : u64, B w = (obs w).getLsbD i.val) ∨ (∃ j : Fin D, ∀ w : u64, B w = U w j) ∨ (∀ w : u64, B w = w.getLsbD a.val) ∨ (∀ w : u64, B w = boolBin isXor_γ (U w p) (U w q))) → (∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (A w) (B w)) → False`

   **Why massively simpler than the parent goal**: Pure ~90-line `BitVec`/`Bool` lemma over $T_b := B_0 \cup \{2^b\}$. Completely eliminates circuits, `Cslib.Circuits.Program`, wire supports, $rs$, `digitBits`, `CircuitInverts`, and `hforce1`. Uses only three fields of `DecObsProps11` (`pair_00_B1`, `pair_11_B0`, `pair_01_B0`).

   **Complete Bedrock Proof**:
   1. **Kill `isXor₀ = false`**: Identically to `s2`, if `isXor₀ = false`, `hobs.pair_00_B1 i₀ i₀` gives $r : \mathrm{Fin}\ 32$ with $(\mathrm{obs}\ w_r).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{false}$ and $w_r.\mathrm{getLsbD}\ a.\mathrm{val} = \mathrm{true}$ (since $5 \le a.\mathrm{val}$), contradicting `hr0 w_r`. Hence `isXor₀ = true`, so $\forall w : \mathrm{u64},\; Y\ w = (w.\mathrm{getLsbD}\ a.\mathrm{val} \oplus (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val})$.
   2. **Test set $T_b$ and vanishing of $J$ and $a$**:
      Define the predicate $P_b(w) :\equiv (\exists r : \mathrm{Fin}\ 32,\; w = \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}) \lor w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$.
      - For any $k : \mathrm{Fin}\ 64$ with $5 \le k.\mathrm{val}$ and $k \neq b$, and any $w$ with $P_b(w)$, we have $w.\mathrm{getLsbD}\ k.\mathrm{val} = \mathrm{false}$:
        - If $w = \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ ($r < 32 = 2^5 \le 2^{k.\mathrm{val}}$): `BitVec.getLsbD_ofNat` + `Nat.testBit_lt_two_pow`.
        - If $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$: `BitVec.getLsbD_twoPow` + $k.\mathrm{val} \neq b.\mathrm{val}$.
      - Hence for all $w$ with $P_b(w)$:
        - $w.\mathrm{getLsbD}\ a.\mathrm{val} = \mathrm{false}$ (since $5 \le a.\mathrm{val}$ and $a \neq b$);
        - $\forall j \in J,\; U\ w\ j = \mathrm{false}$ (by `hJ`);
        - $Y\ w = (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val}$ (from $\mathrm{false} \oplus (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val}$).
      - Also note $w.\mathrm{getLsbD}\ b.\mathrm{val} = \mathrm{false}$ for every $w = \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ ($r : \mathrm{Fin}\ 32$, since $5 \le b.\mathrm{val}$), while $(\mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}).\mathrm{getLsbD}\ b.\mathrm{val} = \mathrm{true}$.
   3. **Uniqueness outside $J$ and `not_zero_B0`**:
      - By `Finset.card_univ_sdiff` and `Fintype.card_fin`, $(\mathrm{Finset.univ} \setminus J).\mathrm{card} = D - 57 \le 1$. By `Finset.card_le_one`, for any $e_1, e_2 : \mathrm{Fin}\ D$, $e_1 \notin J \to e_2 \notin J \to e_1 = e_2$.
      - Helper `not_zero_B0`: for any $i : \mathrm{Fin}\ 64$, $\neg(\forall r : \mathrm{Fin}\ 32,\; (\mathrm{obs}\ (\mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val})).\mathrm{getLsbD}\ i.\mathrm{val} = \mathrm{false})$, directly from `hobs.pair_11_B0 i i`.
   4. **Extract unique extra wire $\alpha \notin J$ with $U\ w\ \alpha = (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val}$ on $T_b$**:
      We prove $\exists \alpha : \mathrm{Fin}\ D,\; \alpha \notin J \land (\forall w,\; P_b\ w \to U\ w\ \alpha = (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val})$ by exhaustive case split on `hY`:
      - **Subcase `hY = Or.inr ⟨j₀, hj₀⟩`**:
        - If $j_0 \in J$: for all $r : \mathrm{Fin}\ 32$, $(\mathrm{obs}\ (\mathrm{ofNat}\ 64\ r)).\mathrm{getLsbD}\ i_0.\mathrm{val} = Y(\mathrm{ofNat}\ 64\ r) = U(\mathrm{ofNat}\ 64\ r)\ j_0 = \mathrm{false}$, contradicting `not_zero_B0 i₀`. (This automatically kills all $D = 57$ cases with $Y = U\ \cdot\ j_0$.)
        - If $j_0 \notin J$: take $\alpha := j_0$; then $\forall w,\; P_b\ w \to U\ w\ \alpha = Y\ w = (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val}$.
      - **Subcase `hY = Or.inl hγ`** ($Y\ w = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ (U\ w\ p)\ (U\ w\ q)$):
        Case-split on $(p \in J, q \in J, \mathrm{isXor}_\gamma)$:
        - $(p \in J, q \in J)$: on $B_0$, $U\ w\ p = U\ w\ q = \mathrm{false} \implies (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ \mathrm{false}\ \mathrm{false} = \mathrm{false}$, contradicting `not_zero_B0 i₀`. (This automatically kills all $D = 57$ cases with $Y = \gamma$.)
        - $(p \notin J, q \in J)$: on $T_b$, $U\ w\ q = \mathrm{false}$, so $(\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ (U\ w\ p)\ \mathrm{false}$.
          - $\mathrm{isXor}_\gamma = \mathrm{false}$: equals $\mathrm{false}$ on $B_0$, contradicting `not_zero_B0 i₀`.
          - $\mathrm{isXor}_\gamma = \mathrm{true}$: equals $U\ w\ p$ on $T_b$; take $\alpha := p$.
        - $(p \in J, q \notin J)$: symmetric to above; $\mathrm{isXor}_\gamma = \mathrm{false}$ contradicts `not_zero_B0 i₀`; $\mathrm{isXor}_\gamma = \mathrm{true}$ yields $U\ w\ q = (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val}$ on $T_b$, take $\alpha := q$.
        - $(p \notin J, q \notin J)$: uniqueness outside $J$ gives $p = q$, so on $T_b$, $(\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ (U\ w\ p)\ (U\ w\ p)$.
          - $\mathrm{isXor}_\gamma = \mathrm{true}$: $x \oplus x = \mathrm{false}$ on $B_0$, contradicting `not_zero_B0 i₀`.
          - $\mathrm{isXor}_\gamma = \mathrm{false}$: $x \land x = x = U\ w\ p$ on $T_b$; take $\alpha := p$.
   5. **Every argument $A, B$ of $r_1$ is a $T_b$-atom**:
      Define $\mathrm{IsTbAtom}(F : \mathrm{u64} \to \mathrm{Bool}) :\equiv (\forall w,\; P_b\ w \to F\ w = \mathrm{false}) \lor (\exists i : \mathrm{Fin}\ 64,\; \forall w,\; P_b\ w \to F\ w = (\mathrm{obs}\ w).\mathrm{getLsbD}\ i.\mathrm{val})$.
      - For every $e : \mathrm{Fin}\ D$: if $e \in J$ then $U\ w\ e = \mathrm{false}$ on $T_b$; if $e \notin J$ then $e = \alpha$, so $U\ w\ e = (\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val}$ on $T_b$. Thus $\mathrm{IsTbAtom}(U\ \cdot\ e)$.
      - For $\gamma_{\mathrm{val}}(w) := \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ (U\ w\ p)\ (U\ w\ q)$: checking all 8 combinations of $(p \in J, q \in J, \mathrm{isXor}_\gamma)$:
        - `(true, true, _)`: `false` on $T_b$;
        - `(true, false, false)` / `(false, true, false)`: `false` on $T_b$;
        - `(true, false, true)` / `(false, true, true)`: $o_{i_0}$ on $T_b$;
        - `(false, false, true)`: $o_{i_0} \oplus o_{i_0} = \mathrm{false}$ on $T_b$;
        - `(false, false, false)`: $o_{i_0} \land o_{i_0} = o_{i_0}$ on $T_b$.
        Thus $\mathrm{IsTbAtom}(\gamma_{\mathrm{val}})$.
      - Since $w.\mathrm{getLsbD}\ a.\mathrm{val} = \mathrm{false}$ on $T_b$ and obs inputs satisfy $\mathrm{IsTbAtom}$ trivially, `hA` and `hB` immediately yield $\mathrm{IsTbAtom}(A)$ and $\mathrm{IsTbAtom}(B)$.
   6. **Refute `hr1` ($w.\mathrm{getLsbD}\ b.\mathrm{val} = \mathrm{boolBin}\ \mathrm{isXor}_1\ (A\ w)\ (B\ w)$) on $T_b$**:
      Case-split on $\mathrm{IsTbAtom}(A)$, $\mathrm{IsTbAtom}(B)$, and $\mathrm{isXor}_1$:
      - $A = \mathrm{false}, B = \mathrm{false}$ on $T_b$: evaluate `hr1` at $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$ ($\mathrm{true} = \mathrm{boolBin}\ \mathrm{isXor}_1\ \mathrm{false}\ \mathrm{false} = \mathrm{false}$), contradiction.
      - $A = \mathrm{false}, B = o_j$ on $T_b$ (and symmetrically $A = o_i, B = \mathrm{false}$):
        - $\mathrm{isXor}_1 = \mathrm{false}$: evaluate at $2^b$ ($\mathrm{true} = \mathrm{false}$), contradiction.
        - $\mathrm{isXor}_1 = \mathrm{true}$: for all $r : \mathrm{Fin}\ 32$, $\mathrm{false} = (\mathrm{ofNat}\ 64\ r).\mathrm{getLsbD}\ b.\mathrm{val} = (\mathrm{obs}\ (\mathrm{ofNat}\ 64\ r)).\mathrm{getLsbD}\ j.\mathrm{val}$, contradicting `not_zero_B0 j`.
      - $A = o_i, B = o_j$ on $T_b$:
        - $\mathrm{isXor}_1 = \mathrm{false}$: `hobs.pair_11_B0 i j` gives $r : \mathrm{Fin}\ 32$ with $o_i = \mathrm{true}$ and $o_j = \mathrm{true}$; evaluating `hr1` at $\mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ yields $\mathrm{false} = \mathrm{true} \land \mathrm{true} = \mathrm{true}$, contradiction.
        - $\mathrm{isXor}_1 = \mathrm{true}$:
          - If $i = j$: evaluate `hr1` at $2^b$ ($\mathrm{true} = o_i(2^b) \oplus o_i(2^b) = \mathrm{false}$), contradiction.
          - If $i \neq j$: `hobs.pair_01_B0 i j hne` gives $r : \mathrm{Fin}\ 32$ with $o_i = \mathrm{false}$ and $o_j = \mathrm{true}$; evaluating `hr1` at $\mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ yields $\mathrm{false} = \mathrm{false} \oplus \mathrm{true} = \mathrm{true}$, contradiction.

4. `[s4]` `[ELEM]` Combine `s1`, `s2`, and `s3` via `W := hinv.witness` and `hforce1` to discharge `card57_oneGuess_nonOutput_impossible`.

   Let `W := hinv.witness`. Invoke `oneGuess_nonOutput_circuit_decomp c hsize hinj hobsEq h57 hmix2 hGg1 hnoOut` to obtain `a, b, isXor_γ, isXor₀, isXor₁, p, q, i₀, Y, A, B` together with `hab`, `ha`, `hb`, `hJcard : (guessInIndices c).card = 57`, `hJout`, `hY_x`, `hr0_x`, `hA_x`, `hB_x`, `hr1_x`.
   Specialize along `W.env w = inputWires rs (obs w) (W.guess w)`:
   - For every `k : Fin 64`, `c.program.trace gf2Interp (W.env w) (c.outputs k) = w.getLsbD k.val` (taking bit `k` of `W.eval_eq w` via `BitVec.getLsbD_ofFnLE`).
   - `W.env w (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val` (`inputWires_castAdd`).
   - `W.env w (Fin.natAdd 64 j) = W.digit w j` (`inputWires_natAdd`).
   - Hence for every `j ∈ guessInIndices c`, `hJout j hj` yields `m : Fin 64` with `5 ≤ m.val`, `m ≠ b`, and `∀ w, W.digit w j = w.getLsbD m.val`.
   - Set `Y' w := Y (W.env w)`, `A' w := A (W.env w)`, `B' w := B (W.env w)`. Then `hY_x`, `hr0_x`, `hA_x`, `hB_x`, `hr1_x` transport directly to the hypotheses of `s2` and `s3`.
   Now split `hforce1 (guessInIndices c) hJcard`:
   - `Or.inl hD` (`digitWidth rs ≤ 58`): apply `oneGuess_nonOutput_smallD_impossible` (`s3`).
   - `Or.inr hF`: for any `w`, specializing `hF (W.guess w)` gives `(∀ j ∈ guessInIndices c, W.digit w j = true) → ∀ e ∉ guessInIndices c, W.digit w e = false`; apply `oneGuess_nonOutput_allOnes_impossible` (`s2`).

## 4. Supporting Evidence & Positive Test Cases
All supporting evidence was computed and checked mechanically using `scratch/verify_oneGuess_nonOutput.py` (exit code 0).

### 4.1 Exhaustive Gate-Ordering Check for `s1` (`c.size = 3`)
With `G_const = G_obs = ∅`, `G_guess = {γ}`, `G_mix = {r₀, r₁}` (`r₀ < r₁`), there are exactly 3 orderings in `Fin 3`:

| $(\gamma, r_0, r_1)$ | Gates $< \gamma$ | Allowed gates for $\gamma$ | Gates $< r_0$ | Gates $< r_1$ |
| :--- | :--- | :--- | :--- | :--- |
| `(0, 1, 2)` | $\emptyset$ | $\emptyset$ | $\{0\} = \{\gamma\}$ | $\{0, 1\} = \{\gamma, r_0\}$ |
| `(1, 0, 2)` | $\{0\} = \{r_0\} \subseteq G_{\mathrm{mix}}$ | $\emptyset$ (uses obs) | $\emptyset \subseteq \{\gamma\}$ | $\{0, 1\} = \{r_0, \gamma\}$ |
| `(2, 0, 1)` | $\{0, 1\} = \{r_0, r_1\} \subseteq G_{\mathrm{mix}}$ | $\emptyset$ (uses obs) | $\emptyset \subseteq \{\gamma\}$ | $\{0\} \subseteq \{r_0, \gamma\}$ |

In all 3 orderings, $\gamma$ reads only guess inputs (`p, q`), $r_0$ reads only obs/guess inputs and optionally $\gamma$, and $r_1$ reads only obs/guess inputs, $r_0$, and optionally $\gamma$.

### 4.2 Concrete Mixed-Radix Forcing Example for `s2`
Take $M = 3$, $k = 1$, $rs = [3, 5]$ ($\mathrm{prod} = 15 \le 16 = 2^{3+1}$, $D = \lceil \log_2 3 \rceil + \lceil \log_2 5 \rceil = 2 + 3 = 5 > 4$).
For $g \in \{0, \dots, 14\}$, $d_0 = g \bmod 3 \in \{0, 1, 2\}$ (bits $0, 1$) and $d_1 = \lfloor g / 3 \rfloor \in \{0, 1, 2, 3, 4\}$ (bits $2, 3, 4$).
Take $J = \{0, 2, 3\}$ ($|J| = 3$). Setting bits $0, 2, 3$ to `1` forces $d_0 = 1$ (bits `[1, 0]`) and $d_1 = 3$ (bits `[1, 1, 0]`), leaving the **unique** guess $g = 1 + 3 \cdot 3 = 10$ with bit vector `[1, 0, 1, 1, 0]`. Every extra wire $e \in \{1, 4\} = \mathrm{Fin}\ 5 \setminus J$ is forced to `0`, so **every** guess bit $U\ w_r\ e = \mathrm{decide}(e \in J)$ is constant across $B_1$, locking $Y(w_r)$ to a constant $c_Y \in \{\mathrm{false}, \mathrm{true}\}$.

### 4.3 Exhaustive 28-Case Table for `s3` ($D \in \{57, 58\}$)
Verified programmatically across all $4 + 24 = 28$ combinations of $(D, \mathrm{isXor}_\gamma, p, q, Y)$ and all $11 \times 18 = 198$ resulting $(isXor_1, A, B)$ combinations on $T_b = B_0 \cup \{2^b\}$:

| $D$ | `op_γ` | $(p, q)$ | $Y$ | Outcome at $r_0$ on $T_b$ | $\alpha$ on $T_b$ | $\gamma$ on $T_b$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 57 | AND/XOR | $(J, J)$ | $\gamma$ or $J$ | **Killed** (4/4 cases): $Y = 0$ on $B_0$ (`pair_11_B0`) | — | — |
| 58 | AND/XOR | any of 4 | $J$ | **Killed** (8/8 cases): $Y = 0$ on $B_0$ (`pair_11_B0`) | — | — |
| 58 | AND/XOR | $(J, J)$ | $\alpha$ | Survives (2 cases) | $o_{i_0}$ | `0` |
| 58 | AND | $(\alpha, J)$ or $(J, \alpha)$ | $\alpha$ | Survives (2 cases) | $o_{i_0}$ | `0` |
| 58 | XOR | $(\alpha, J)$ or $(J, \alpha)$ | $\alpha$ | Survives (2 cases) | $o_{i_0}$ | $o_{i_0}$ |
| 58 | AND | $(\alpha, \alpha)$ | $\alpha$ | Survives (1 case) | $o_{i_0}$ | $o_{i_0}$ |
| 58 | XOR | $(\alpha, \alpha)$ | $\alpha$ | Survives (1 case) | $o_{i_0}$ | `0` |
| 58 | AND/XOR | $(J, J)$ | $\gamma$ | **Killed** (2 cases): $\gamma = 0$ on $B_0$ (`pair_11_B0`) | — | — |
| 58 | AND | $(\alpha, J)$ or $(J, \alpha)$ | $\gamma$ | **Killed** (2 cases): $\alpha \land 0 = 0$ on $B_0$ (`pair_11_B0`) | — | — |
| 58 | XOR | $(\alpha, J)$ or $(J, \alpha)$ | $\gamma$ | Survives (2 cases) | $o_{i_0}$ | $o_{i_0}$ |
| 58 | XOR | $(\alpha, \alpha)$ | $\gamma$ | **Killed** (1 case): $\alpha \oplus \alpha = 0$ on $B_0$ (`pair_11_B0`) | — | — |
| 58 | AND | $(\alpha, \alpha)$ | $\gamma$ | Survives (1 case) | $o_{i_0}$ | $o_{i_0}$ |

Total: **17/28 killed at $r_0$**, **11/28 survive to $r_1$**; in all 11 surviving cases, every wire before $r_1$ is in $\{0, o_k\}$ on $T_b$, and every one of the 198 combinations of `(isXor₁, A, B)` is refuted at $2^b$ or on $B_0$ (`pair_11_B0`, `pair_01_B0`).

## 5. Adversarial Refutation & Falsification Attempts
We actively attempted to break both the main theorem and each subgoal `s1`–`s3` on degenerate inputs and weakened hypotheses (executed in `scratch/verify_oneGuess_nonOutput.py`):

1. **Tightness Probe A (Dropping `pair_01_B0` in `s3`)**:
   In a 7-bit toy model ($S_{\mathrm{obs}} = \{0, 1, 2\}$, $S_{\mathrm{guess}} = \{3, 4\}$ of size $M = 2$, $S_{\mathrm{mix}} = \{5, 6\}$, $rs = [8]$, $D = 3 = M + 1$, $J = \{0, 1\}$, $\alpha = 2$), modifying a valid random `obs` so that $o_6(w) = o_5(w) \oplus w_5 \oplus w_6$ preserves `pair_11_B0`, `pair_11_B1`, and `pair_00_B1` on all $7 \times 7$ pairs while breaking **only** `pair_01_B0` at $(5, 6)$. Then the explicit 3-gate circuit with non-output $\gamma = g_0 \land g_1$, $r_0 = o_5 \oplus g_2$ (outputting $w_5$), and $r_1 = o_6 \oplus g_2$ (outputting $w_6$) **inverts every seed $w \in \mathrm{Fin}\ 128$** (verified exhaustively across all 128 seeds).
   - *Conclusion*: `pair_01_B0` is strictly necessary for `s3`, and our proof uses it at the exact point (`r₁ = o_i ⊕ o_j` with $i \neq j$ on $B_0$) where the counterexample lives.
2. **Tightness Probes B, C, D (Dropping `pair_00_B1`, `pair_11_B1`, `pair_11_B0`)**:
   - Dropping `pair_00_B1`: if $o_{i_0} \equiv 1$ on $B_1$, then `r₀ = o_{i₀} ⊕ e` ($e \notin J$ forced to $0$ on $B_1$) gives $1 \oplus 0 = 1 = w_a$ on $B_1$, evading `s2`.
   - Dropping `pair_11_B1`: if $o_{i_0} \equiv 0$ on $B_1$, then `r₀ = o_{i₀} ⊕ (j₁ ∧ j₂)` ($j_1, j_2 \in J$ forced to $1$ on $B_1$) gives $0 \oplus 1 = 1 = w_a$ on $B_1$, evading `s2`.
   - Dropping `pair_11_B0`: if $o_{i_0} \equiv 0$ on $B_0$, then `Y = j₀ ∈ J` gives $o_{i_0} \oplus 0 = 0 = w_a$ on $B_0$, evading `s3`.
   - *Conclusion*: Every one of the 4 `DecObsProps11` fields used is genuinely necessary; zero redundant empirical dependencies remain.
3. **Boundary Case: $D = 57$ (`Finset.univ \ J = ∅`)**:
   Attempted to break `s3` by assuming $\alpha \notin J$ exists. Avoided: `s3` NEVER assumes $D = 58$ or $\exists \alpha \notin J$ up front. Instead, uniqueness `∀ e₁ e₂, e₁ ∉ J → e₂ ∉ J → e₁ = e₂` holds vacuously at $D = 57$, and Step 3.4's case split on `j₀ ∈ J` / `(p ∈ J, q ∈ J)` kills all $D = 57$ cases directly via `not_zero_B0 i₀` without ever needing $\alpha$.
4. **Boundary Case: $i_0 < 5$ or $i < 5$ or $i = j$**:
   Checked whether $i_0 \in \{0, 1, 2, 3, 4\}$ (where $o_{i_0} = w_{i_0}$) breaks `pair_00_B1`, `pair_11_B1`, `pair_11_B0`, or `pair_01_B0`. Avoided: in `DecObsProps11`, all four fields are universally quantified over all `Fin 64` (and on `decorationObs 1 1`, low bits $0..4$ range freely over all 32 values on both $B_0$ and $B_1$). In `s3` when $r_1 = o_i \oplus o_j$, the diagonal $i = j$ is explicitly split out and refuted at $2^b$ (`true = false`) before invoking `pair_01_B0 i j hne`.
5. **Boundary Case: Missing `hnonconst` hypothesis**:
   `card57_oneGuess_nonOutput_impossible` does NOT receive `hnonconst`. Checked whether any step of `s1`–`s4` needs `hnonconst`. Avoided: we never invoke `output_classes_card`; `hobsEq`, `h57`, `hmix2`, and `hGg1` are already given, and $5 \le k.\mathrm{val}$ for $k \in S_{\mathrm{guess}} \cup S_{\mathrm{mix}}$ follows directly from `hobsEq` and disjointness of `S_obs` from `S_guess`/`S_mix`.
6. **Boundary Case: `r₁ < γ` vs `r₀ < γ < r₁` vs `γ < r₀`**:
   Checked all 3 permutations in `Fin 3` in Section 4.1. In `s1`, `unique_guessGate_shape` uses only `wireSupport` subset inclusion (`¬wireUsesObs` for $\gamma$ forbids reading any mixed gate regardless of index), and `r₁`'s argument classification uses only $k < r_1 \implies k \neq r_1$, which holds uniformly across all 3 orderings.

## 6. Freshness & Anti-Recycling Audit
- **Prior decomposition history (§6)**: None (`Decomposition Attempts: 0`). No retired or failed subgoals exist to recycle.
- **Unproved sibling / accessible nodes check**: Queried `get_accessible_nodes`; all 10 live accessible nodes (`card57_allMix_impossible`, `card57_obs4_mix3_impossible`, `card57_oneConst_impossible`, `card57_oneGuess_output_impossible`, `card57_oneObs_impossible`, `digitBits_allOnes_forcing_k`, `decorationSeed_1_1_empirical_props`, `obs_only_regime_bounds`, `regime_card56_impossible`, `regime_card58_impossible`) are disjoint from `s1`, `s2`, `s3`. No step cites any unproved node.
- **Reusable proved lemmas (§10)**: None in scope yet. All Mathlib and `Cslib.Circuits` lemma names referenced in Section 3 (`Finset.card_eq_one`, `Finset.card_eq_zero`, `Finset.card_bij`, `Finset.card_filter_add_card_filter_not`, `Finset.card_univ_sdiff`, `Finset.card_le_one`, `Finset.card_image_of_injective`, `Finset.eq_of_subset_of_card_le`, `Finset.min'_mem`, `Finset.min'_le`, `Finset.card_erase_of_mem`, `BitVec.getLsbD_twoPow`, `BitVec.getLsbD_ofNat`, `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`, `Nat.testBit_lt_two_pow`, `Program.wireSupport_input`, `Program.trace_input`, `Program.lines_eval`, `Program.lines_gate_last`, `Program.lines_gate_castSucc`) are directly verified in `Minecraft/Decoration/Example_1_0.lean` in this repository.

## 7. Open Risks
- **Low risk — `s1` signature ergonomics**: `oneGuess_nonOutput_circuit_decomp` returns an 11-binder existential (`a, b, isXor_γ, isXor₀, isXor₁, p, q, i₀, Y, A, B`), which is completely flat and standard in Lean 4 (`obtain ⟨a, b, ..., hr1_x⟩ := ...`), with zero `Wire` or `Fin c.size` leakage. The prover should take care to keep `c.program.trace gf2Interp x` unfolded only at `s4` via `W.eval_eq` and `inputWires_castAdd`/`inputWires_natAdd`.
- **Low risk — `Fin 64` membership in `{0, 1, 2, 3, 4}`**: When proving `k.val < 5 → k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64))` in `s1`, use `have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by rcases k with ⟨v, hv⟩; interval_cases v <;> simp` or explicit `Fin.ext` disjunctions (`omega` + `Fin.ext`) to avoid any `decide` issues on symbolic `k`.
