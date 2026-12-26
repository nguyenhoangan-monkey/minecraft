# Blueprint: card57_oneObs_impossible
Revision: 1

## 1. Statement
We must prove:
```lean
theorem card57_oneObs_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGo1 : (G_obs c).card = 1)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
```
In plain mathematics: let `obs : u64 → u64` satisfy the 10-field empirical and 2-adic specification `DecObsProps11` (in particular, weight-$\le 6$ GF(2) linear independence on `seed64` and the pair non-degeneracy witnesses `pair_11_B0`, `pair_01_B0`, `pair_11_B1`, `pair_00_B1`, `pair_01_B1`). Suppose a mixed-radix base list `rs : List ℕ` satisfying the $k=1$ all-ones support forcing law `hforce1` at $|J| = 57$, and a GF(2) circuit `c` of size $\le 3$ over `64 + digitWidth rs` inputs invert `obs`, with injective outputs, exact obs-only output set `S_obs c = {0, 1, 2, 3, 4}`, `|S_guess c| = 57`, `|S_mix c| = 2`, and `|G_obs c| = 1`. Then `False`.

**Calibration**: This is a focused, medium-hard 3-gate circuit-complexity lower bound comparable in technical effort to `card58_firstMixedOutput_impossible` + `card58_secondGateOutput_impossible` combined in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean), and strictly easier than its parent `regime_card57_impossible` (which must also establish mixed-radix forcing and refute 5 other topological configurations). Because `Example_1_0.lean` is a `module` whose helper lemmas are private, the circuit-structure extraction and observation-barrier layers must be built cleanly from the root scaffold (`DecObsProps11`, `boolBin`, `obsMask`, `seed64`, `InvWitness`, `G_*`, `S_*`, `guessInIndices`) and `Minecraft.Computability.CircuitIR`. The problem decouples cleanly into **five genuinely independent, parallel subgoals**: (1) pure GF(2) circuit topology extraction (zero `DecObsProps11` or `hforce1`), (2) pure earliest-mixed-gate + `hforce1` elimination (zero circuits or `r₁`), and (3–5) three orthogonal pure-observation refutations of the second mixed gate `r₁` (`AND` on $B_1 \cup \{2^b\}$, `XOR` with $r_o = \mathrm{XOR}$ via `lin_indep` on `seed64`, and `XOR` with $r_o = \mathrm{AND}$ on $B_0 \cup \{2^b\}$).

## 2. Strategy
We cleanly decouple **circuit topology** from **Boolean observation barriers** so that every downstream subgoal works in a single mathematical domain with zero new shared definitions:
1. **Pure circuit extraction (`s1`)**: From `|S_mix| = 2 ≤ |G_mix|`, `|G_obs| = 1`, and `c.size ≤ 3`, we force `c.size = 3`, `G_const = G_guess = ∅`, `G_obs = {r_o}`, `G_mix = {r₀, r₁}` ($r_0 < r_1$), `|J| = |guessInIndices c| = 57`, and both mixed gates $r_0, r_1$ are distinct high-bit outputs $a, b \ge 5$ (`a ≠ b`). Regardless of the position $r_o \in \{0, 1, 2\}$, $r_o$ can read no earlier gate (`G_const = ∅, G_obs = {r_o}`), so $r_o = \mathrm{boolBin}\ \mathrm{isXor}_o\ o_p\ o_q$; the earliest mixed gate $r_0$ combines a guess digit $\alpha_0$ with $Y_0 \in \{o_{i_0}, r_o\}$; and both inputs $f, g$ of $r_1$ lie in $\{o_i, r_o, w_m\ (m \ge 5, m \neq b), W.\mathrm{digit}\ \cdot\ j\ (j \notin J)\}$.
2. **Earliest-mixed-gate & forcing elimination (`s2`)**: Because $Y_0 \in \{o_{i_0}, o_p \land o_q, o_p \oplus o_q\}$ fails to be constantly `true` on $B_1$ (by `pair_00_B1`, valid even when $p = q$), $r_0$ cannot be `AND` (`isXor₀ = true`), so $\alpha_0(w) = w_a \oplus Y_0(w)$. Moreover $\alpha_0 \notin J$ (if $\alpha_0 \in J$ then $Y_0 = w_a \oplus w_m$ vanishes on $B_0$ and equals `true` at $2^a$, contradicting `pair_11_B0` / `pair_01_B0` / $2^a$). Applying `hforce1` at $|J| = 57$ refutes the all-ones-forcing branch immediately on $B_1$ (via `pair_00_B1`), forcing $\mathrm{digitWidth}\ rs \le 58$.
3. **Unique extra wire collapse & three orthogonal `r₁` refutations (`s3`–`s6`)**: With $\alpha_0 \notin J$, $|J| = 57$, and $\mathrm{digitWidth}\ rs \le 58$, pigeonhole (`s3`, inline) forces every $j \notin J$ to equal $\alpha_0$, locking $f, g$ into four concrete Boolean formulas. Then:
   - `r₁ = AND` (`s4`) is refuted from the first factor $f$ alone on $B_1 \cup \{2^b\}$ (`pair_00_B1`, `pair_11_B1`, `pair_01_B1`, $2^b$).
   - `r₁ = XOR` with `r_o = o_p ⊕ o_q` (`s5`) makes $w_b = f \oplus g$ GF(2)-linear with $\le 4$ obs bits and high seed bits $T$ ($m \ge 5, m \neq b$), refuted by `hobs.lin_indep` on `seed64` (killing `obsMask L = 0` globally) followed by evaluation at $2^b$.
   - `r₁ = XOR` with `r_o = o_p ∧ o_q` (`s6`) collapses $w_a = w_m = 0$ on $B_0 \cup \{2^b\}$, reducing $w_b = f \oplus g$ on $B_0 \cup \{2^b\}$ to $\{0, o_i, o_i \oplus o_j, o_p \land o_q, (o_p \land o_q) \oplus o_l\}$, refuted by `pair_11_B0`, `pair_01_B0`, and $2^b$.

Difficulty is genuinely distributed across the five independent subgoals (`s1`, `s2`, `s4`, `s5`, `s6`), so no single step carries the `[CRUX]` tag. Proof structure and naming conventions are adapted from [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) and the parent blueprint [nodes/regime_card57_impossible/scratch/blueprint.md](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/regime_card57_impossible/scratch/blueprint.md).

## 3. Proof

1. `[s1]` `[LEMMA]` `card57_oneObs_circuit_extract : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c), c.size ≤ 3 → Function.Injective c.outputs → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_obs c).card = 1 → (guessInIndices c).card = 57 ∧ ∃ (a b : Fin 64) (isXor_o : Bool) (p q : Fin 64) (isXor₀ : Bool) (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool) (isXor₁ : Bool) (f g : u64 → Bool), 5 ≤ a.val ∧ 5 ≤ b.val ∧ a ≠ b ∧ (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) ∧ ((∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨ (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧ (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.digit w α₀) (Y₀ w)) ∧ (∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (f w) (g w)) ∧ ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨ (∀ w : u64, f w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨ (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨ (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, f w = W.digit w j)) ∧ ((∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨ (∀ w : u64, g w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨ (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨ (∃ j : Fin (digitWidth rs), j ∉ guessInIndices c ∧ ∀ w : u64, g w = W.digit w j))`

   **Why massively simpler than the parent goal**: Pure GF(2) circuit structural algebra over `Program` and `Wire`; contains **zero** `DecObsProps11`, zero `seed64`, zero `B_0`/`B_1` bitvector analysis, and zero mixed-radix forcing `hforce1`.

   **Complete Bedrock Proof**:
   - **Step 1.1 (Gate-class cardinalities)**:
     1. Partition `Fin c.size` by `wireUsesObs c (.gate r)` and `wireUsesGuess c (.gate r)` via `Finset.card_filter_add_card_filter_not` (identical to `gate_classes_card` in `Example_1_0.lean` lines 2032–2045) to get:
        $$|G_{\mathrm{const}}(c)| + |G_{\mathrm{obs}}(c)| + |G_{\mathrm{guess}}(c)| + |G_{\mathrm{mix}}(c)| = c.\mathrm{size}.$$
     2. Every $k \in S_{\mathrm{mix}}(c)$ satisfies `wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k)`, so `c.outputs k` cannot be `.input idx` (whose `wireSupport` is `{idx}`, impossible to contain both an index $< 64$ and an index $\ge 64$). Hence `c.outputs k = .gate r` with $r \in G_{\mathrm{mix}}(c)$. By `hinj` and `Cslib.Circuits.Wire.gate.inj`, `(S_mix c).image c.outputs ⊆ (G_mix c).image .gate` gives $2 = |S_{\mathrm{mix}}(c)| \le |G_{\mathrm{mix}}(c)|$.
     3. Combining with $|G_{\mathrm{obs}}(c)| = 1$ and $c.\mathrm{size} \le 3$ forces:
        $$c.\mathrm{size} = 3,\quad |G_{\mathrm{mix}}(c)| = 2,\quad |G_{\mathrm{const}}(c)| = 0\ (G_{\mathrm{const}}(c) = \emptyset),\quad |G_{\mathrm{guess}}(c)| = 0\ (G_{\mathrm{guess}}(c) = \emptyset).$$
   - **Step 1.2 (`guessInIndices c` cardinality and high-bit property)**:
     1. Every $k \in S_{\mathrm{guess}}(c)$ has `¬ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k)`. If `c.outputs k = .gate r`, then $r \in G_{\mathrm{guess}}(c) = \emptyset$, contradiction. Hence `c.outputs k = .input (Fin.natAdd 64 j)` for a unique $j \in \mathrm{Fin}(\mathrm{digitWidth}\ rs)$ (taking $j = \langle \mathrm{idx}.\mathrm{val} - 64, \dots \rangle$).
     2. By `Finset.card_bij` sending $k \in S_{\mathrm{guess}}(c)$ to its unique $j \in \mathrm{guessInIndices}(c)$ (injective by `hinj`; surjective because any $j \in \mathrm{guessInIndices}(c)$ witnesses $k$ with `c.outputs k = .input (Fin.natAdd 64 j)`, which satisfies `¬ wireUsesObs ∧ wireUsesGuess`, hence $k \in S_{\mathrm{guess}}(c)$), we obtain `|guessInIndices c| = |S_guess c| = 57`.
   - **Step 1.3 (Naming $r_o$, $r_0 < r_1$, and mixed outputs $a, b$)**:
     1. From $|G_{\mathrm{obs}}(c)| = 1$, `Finset.card_eq_one` yields $r_o : \mathrm{Fin}\ c.\mathrm{size}$ with $G_{\mathrm{obs}}(c) = \{r_o\}$.
     2. From $|G_{\mathrm{mix}}(c)| = 2$, `Finset.card_eq_two` yields $u \neq v$ with $G_{\mathrm{mix}}(c) = \{u, v\}$. By `lt_or_gt_of_ne`, swap if needed (`Finset.pair_comm`) to obtain $r_0 < r_1$ with $G_{\mathrm{mix}}(c) = \{r_0, r_1\}$.
     3. Since `(S_mix c).image c.outputs ⊆ (G_mix c).image .gate` and both finsets have cardinality 2, `Finset.eq_of_subset_of_card_le` gives equality. Thus there exist $a, b \in S_{\mathrm{mix}}(c)$ with `c.outputs a = .gate r₀` and `c.outputs b = .gate r₁`.
     4. $a \neq b$ (else `.gate r₀ = .gate r₁`, contradicting $r_0 < r_1$). Since $a, b \in S_{\mathrm{mix}}(c)$ satisfy `wireUsesGuess`, neither belongs to $S_{\mathrm{obs}}(c) = \{0, 1, 2, 3, 4\}$, so $5 \le a.\mathrm{val}$ and $5 \le b.\mathrm{val}$.
     5. For any $j \in \mathrm{guessInIndices}(c)$, pick $m : \mathrm{Fin}\ 64$ with `c.outputs m = .input (Fin.natAdd 64 j)`. Then `wireUsesGuess c (c.outputs m)` holds, so $m \notin S_{\mathrm{obs}}(c) = \{0, 1, 2, 3, 4\}$ (hence $5 \le m.\mathrm{val}$); `c.outputs m = .input _` differs from `.gate r₀` and `.gate r₁` (hence $m \neq a$ and $m \neq b$); and `W.digit w j = W.tr w (.input (Fin.natAdd 64 j)) = W.tr w (c.outputs m) = w.getLsbD m.val`.
   - **Step 1.4 (Basic `Program` lemmas, matching `Example_1_0.lean` lines 2286–2386)**:
     Prove by induction on `Program`:
     - `program_wire_gate_lt`: `(p.lines r).wires a = .gate k → k < r`.
     - `program_trace_gate`: `p.trace gf2Interp x (.gate r) = gf2Interp (p.lines r).op (fun a => p.trace gf2Interp x ((p.lines r).wires a))`.
     - `program_wireSupport_gate`: `p.wireSupport (.gate r) = Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a))`.
     - `gf2_gate_nonempty_cases`: any gate $r$ with `wireUsesObs c (.gate r) ∨ wireUsesGuess c (.gate r)` cannot be `.const b` (which has empty support), so it is `boolBin isXor v v'` with $v, v'$ referencing only gates $< r$ and `wireSupport (.gate r) = wireSupport v ∪ wireSupport v'`.
   - **Step 1.5 (Shape of $r_o$, independent of $r_o.\mathrm{val} \in \{0, 1, 2\}$)**:
     Apply `gf2_gate_nonempty_cases` to $r_o \in G_{\mathrm{obs}}(c)$ to get `isXor_o, v, v'` with `wireSupport (.gate r_o) = wireSupport v ∪ wireSupport v'`. Since `¬ wireUsesGuess c (.gate r_o)`, neither $v$ nor $v'$ uses guess. Neither $v$ nor $v'$ can be `.gate k`: if `v = .gate k`, then $k < r_o$ and `¬ wireUsesGuess c (.gate k)`, so either `wireUsesObs c (.gate k)` (forcing $k \in G_{\mathrm{obs}}(c) = \{r_o\}$, contradicting $k < r_o$) or `¬ wireUsesObs c (.gate k)` (forcing $k \in G_{\mathrm{const}}(c) = \emptyset$, contradiction). Hence $v = \mathrm{.input}\ (\mathrm{castAdd}\ D\ p)$ and $v' = \mathrm{.input}\ (\mathrm{castAdd}\ D\ q)$ for some $p, q : \mathrm{Fin}\ 64$, so $\forall w, W.\mathrm{tr}\ w\ (\mathrm{.gate}\ r_o) = \mathrm{boolBin}\ \mathrm{isXor}_o\ ((\mathrm{obs}\ w).\mathrm{getLsbD}\ p.\mathrm{val})\ ((\mathrm{obs}\ w).\mathrm{getLsbD}\ q.\mathrm{val})$.
   - **Step 1.6 (Shape of earliest mixed gate $r_0$)**:
     Apply `gf2_gate_nonempty_cases` to $r_0 \in G_{\mathrm{mix}}(c)$ to get `isXor₀, u, v` with `wireSupport (.gate r₀) = wireSupport u ∪ wireSupport v`. Any gate $k < r_0$ cannot be in $G_{\mathrm{const}} = \emptyset$, $G_{\mathrm{guess}} = \emptyset$, or $G_{\mathrm{mix}} = \{r_0, r_1\}$ (since $r_0 < r_1$ implies $r_0 \le r$ for all $r \in G_{\mathrm{mix}}$); hence $k \in G_{\mathrm{obs}} = \{r_o\}$, so $k = r_o$ and `¬ wireUsesGuess c (.gate k)`.
     Since `wireUsesGuess c (.gate r₀)`, at least one of $u, v$ uses guess; WLOG (via `boolBin_comm`) $u$ uses guess. Because no gate $< r_0$ uses guess, $u$ must be a guess input `.input (Fin.natAdd 64 α₀)`, which does not use obs. Since `wireUsesObs c (.gate r₀)`, $v$ must use obs; thus $v$ is either `.input (Fin.castAdd D i₀)` (giving $Y_0(w) = o_{i_0}(w)$) or `.gate k` with $k < r_0$, forcing $k = r_o$ (giving $Y_0(w) = \mathrm{boolBin}\ \mathrm{isXor}_o\ o_p(w)\ o_q(w)$). Since `c.outputs a = .gate r₀`, $\forall w, w.\mathrm{getLsbD}\ a.\mathrm{val} = \mathrm{boolBin}\ \mathrm{isXor}_0\ (W.\mathrm{digit}\ w\ \alpha_0)\ (Y_0\ w)$.
   - **Step 1.7 (Shape of second mixed gate $r_1$)**:
     Apply `gf2_gate_nonempty_cases` to $r_1 \in G_{\mathrm{mix}}(c)$ to get `isXor₁, u, v` with `c.outputs b = .gate r₁` giving $\forall w, w.\mathrm{getLsbD}\ b.\mathrm{val} = \mathrm{boolBin}\ \mathrm{isXor}_1\ (W.\mathrm{tr}\ w\ u)\ (W.\mathrm{tr}\ w\ v)$. Set $f(w) := W.\mathrm{tr}\ w\ u$ and $g(w) := W.\mathrm{tr}\ w\ v$. For any wire $z \in \{u, v\}$ referencing only gates $< r_1$:
     - If $z = \mathrm{.input}\ \iota$ with $\iota.\mathrm{val} < 64$: $W.\mathrm{tr}\ w\ z = (\mathrm{obs}\ w).\mathrm{getLsbD}\ \iota.\mathrm{val}$ (disjunct 1).
     - If $z = \mathrm{.input}\ (\mathrm{Fin.natAdd}\ 64\ j)$: if $j \in \mathrm{guessInIndices}(c)$, Step 1.3 gives $m$ with $5 \le m.\mathrm{val} \land m \neq b \land \forall w, W.\mathrm{tr}\ w\ z = w.\mathrm{getLsbD}\ m.\mathrm{val}$ (disjunct 3); if $j \notin \mathrm{guessInIndices}(c)$, $W.\mathrm{tr}\ w\ z = W.\mathrm{digit}\ w\ j$ (disjunct 4).
     - If $z = \mathrm{.gate}\ k$ ($k < r_1$): since $G_{\mathrm{const}} = G_{\mathrm{guess}} = \emptyset$, either $k \in G_{\mathrm{obs}} = \{r_o\}$ (disjunct 2, by Step 1.5) or $k \in G_{\mathrm{mix}} = \{r_0, r_1\}$ with $k < r_1$, forcing $k = r_0$, so $W.\mathrm{tr}\ w\ z = w.\mathrm{getLsbD}\ a.\mathrm{val}$ with $5 \le a.\mathrm{val} \land a \neq b$ (disjunct 3, taking $m := a$).

2. `[s2]` `[LEMMA]` `oneObs_r0_extra_wire_and_forcing : ∀ {obs : u64 → u64} {rs : List ℕ} (hobs : DecObsProps11 obs) (g_wit : u64 → Fin rs.prod) (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 57) {a : Fin 64} (ha : 5 ≤ a.val) (hJ : ∀ j ∈ J, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, digitBits rs (g_wit w) j = w.getLsbD m.val) (isXor_o : Bool) (p q : Fin 64) (isXor₀ : Bool) (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool) (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨ (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) (hval₀ : ∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (digitBits rs (g_wit w) α₀) (Y₀ w)) (hforce1 : ∀ J' : Finset (Fin (digitWidth rs)), J'.card = 57 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J', digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ J' → digitBits rs g e = false), α₀ ∉ J ∧ digitWidth rs ≤ 58 ∧ ∀ w : u64, digitBits rs (g_wit w) α₀ = (w.getLsbD a.val ^^ Y₀ w)`

   **Why massively simpler than the parent goal**: Zero circuits (`Gf2Circuit`, `Program`, `Wire`), zero second gate `r₁`, and zero GF(2) linear algebra (`lin_indep`); uses only three pair fields of `DecObsProps11` (`pair_00_B1`, `pair_11_B0`, `pair_01_B0`), `2^a`, and one application of `hforce1`.

   **Complete Bedrock Proof**:
   - **Step 2.1 (Helper: $Y_0$ is not identically `true` on $B_1$)**:
     We show $\exists r : \mathrm{Fin}\ 32,\; Y_0(\mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}) = \mathrm{false}$:
     - If $Y_0(w) = o_{i_0}(w)$: `hobs.pair_00_B1 i₀ i₀` yields $r : \mathrm{Fin}\ 32$ with $o_{i_0}(w) = \mathrm{false}$.
     - If $Y_0(w) = \mathrm{boolBin}\ \mathrm{isXor}_o\ o_p(w)\ o_q(w)$: `hobs.pair_00_B1 p q` yields $r : \mathrm{Fin}\ 32$ with $o_p(w) = \mathrm{false}$ and $o_q(w) = \mathrm{false}$ (valid for BOTH $p = q$ and $p \neq q$); then $\mathrm{boolBin}\ \mathrm{isXor}_o\ \mathrm{false}\ \mathrm{false} = \mathrm{false}$ for both $\mathrm{isXor}_o \in \{\mathrm{false}, \mathrm{true}\}$.
   - **Step 2.2 (Bit-level helper on $B_0$ and $B_1$)**:
     For any $r : \mathrm{Fin}\ 32$ and $k : \mathrm{Fin}\ 64$ with $5 \le k.\mathrm{val}$, since $r.\mathrm{val} < 32 = 2^5 \le 2^{k.\mathrm{val}}$, `Nat.testBit_lt_two_pow` and `BitVec.getLsbD_ofNat` give:
     $$(\mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}).\mathrm{getLsbD}\ k.\mathrm{val} = \mathrm{false}, \qquad (\mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}).\mathrm{getLsbD}\ k.\mathrm{val} = \mathrm{true}.$$
   - **Step 2.3 (Rule out `isXor₀ = false` and solve for $\alpha_0$)**:
     If `isXor₀ = false`, let $r : \mathrm{Fin}\ 32$ be the witness from Step 2.1 and $w := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$. Then $w.\mathrm{getLsbD}\ a.\mathrm{val} = \mathrm{true}$ (by Step 2.2 and $5 \le a.\mathrm{val}$), whereas `hval₀ w` gives $\mathrm{true} = \mathrm{digitBits}\ rs\ (g_{\mathrm{wit}}\ w)\ \alpha_0 \land \mathrm{false} = \mathrm{false}$, contradiction.
     Hence `isXor₀ = true`, so $\forall w,\; w.\mathrm{getLsbD}\ a.\mathrm{val} = (\mathrm{digitBits}\ rs\ (g_{\mathrm{wit}}\ w)\ \alpha_0 \oplus Y_0(w))$, which rearranges to:
     $$\forall w : u64,\quad \mathrm{digitBits}\ rs\ (g_{\mathrm{wit}}\ w)\ \alpha_0 = (w.\mathrm{getLsbD}\ a.\mathrm{val} \oplus Y_0(w)).$$
   - **Step 2.4 (Prove $\alpha_0 \notin J$)**:
     Suppose $\alpha_0 \in J$. By `hJ`, there exists $m : \mathrm{Fin}\ 64$ with $5 \le m.\mathrm{val}$, $m \neq a$, and $\forall w,\; \mathrm{digitBits}\ rs\ (g_{\mathrm{wit}}\ w)\ \alpha_0 = w.\mathrm{getLsbD}\ m.\mathrm{val}$. Thus $\forall w,\; Y_0(w) = w.\mathrm{getLsbD}\ a.\mathrm{val} \oplus w.\mathrm{getLsbD}\ m.\mathrm{val}$.
     - On every $w = \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ ($r : \mathrm{Fin}\ 32$), Step 2.2 gives $w_a = \mathrm{false}$ and $w_m = \mathrm{false}$, so $Y_0(w) = \mathrm{false}$.
     - At $w = \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val}$, `BitVec.getLsbD_twoPow` gives $w_a = \mathrm{true}$ and $w_m = \mathrm{false}$ (since $m \neq a$), so $Y_0(2^a) = \mathrm{true}$.
     - Refute each branch of `hY₀`:
       - $Y_0 = o_{i_0}$: `hobs.pair_11_B0 i₀ i₀` gives $r : \mathrm{Fin}\ 32$ with $Y_0(\mathrm{ofNat}\ 64\ r.\mathrm{val}) = \mathrm{true}$, contradiction.
       - $Y_0 = o_p \land o_q$ (`isXor_o = false`): `hobs.pair_11_B0 p q` gives $r : \mathrm{Fin}\ 32$ with $o_p = \mathrm{true} \land o_q = \mathrm{true}$, so $Y_0 = \mathrm{true}$, contradiction.
       - $Y_0 = o_p \oplus o_q$ (`isXor_o = true`): if $p = q$, $Y_0(2^a) = o_p(2^a) \oplus o_p(2^a) = \mathrm{false} \neq \mathrm{true}$; if $p \neq q$, `hobs.pair_01_B0 p q` gives $r : \mathrm{Fin}\ 32$ with $o_p = \mathrm{false} \land o_q = \mathrm{true}$, so $Y_0 = \mathrm{true}$, contradiction.
   - **Step 2.5 (Apply `hforce1` to prove $\mathrm{digitWidth}\ rs \le 58$)**:
     Apply `hforce1 J hJcard`:
     - Left branch: $\mathrm{digitWidth}\ rs \le 58$, done.
     - Right branch `hF`: take the witness $r : \mathrm{Fin}\ 32$ from Step 2.1 and $w := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$, so $Y_0(w) = \mathrm{false}$ and $w.\mathrm{getLsbD}\ a.\mathrm{val} = \mathrm{true}$. For every $j \in J$, `hJ j hj` gives $m$ with $5 \le m.\mathrm{val}$ and $\mathrm{digitBits}\ rs\ (g_{\mathrm{wit}}\ w)\ j = w.\mathrm{getLsbD}\ m.\mathrm{val} = \mathrm{true}$ (by Step 2.2). Hence `hF (g_wit w) ... α₀ hα₀` forces $\mathrm{digitBits}\ rs\ (g_{\mathrm{wit}}\ w)\ \alpha_0 = \mathrm{false}$. Yet Step 2.3 gives $\mathrm{digitBits}\ rs\ (g_{\mathrm{wit}}\ w)\ \alpha_0 = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$, contradiction.

3. `[s3]` `[ELEM]` Deduce uniqueness of the extra guess wire $\alpha_0$ when $\mathrm{digitWidth}\ rs \le 58$ and specialize the wire shapes of $f$ and $g$.

   Let `W := hinv.witness`. Invoke `s1` (`card57_oneObs_circuit_extract W hsize hinj hobsEq h57 hmix2 hGo1`) to obtain `hJcard`, `a, b, isXor_o, p, q, isXor₀, α₀, Y₀, isXor₁, f, g` and their properties. Invoke `s2` (`oneObs_r0_extra_wire_and_forcing`) with `g_wit := W.guess`, `J := guessInIndices c`, and `hJ` (dropping the unused `m ≠ b` conjunct) to obtain `hα₀ : α₀ ∉ guessInIndices c`, `hD : digitWidth rs ≤ 58`, and `hα₀val : ∀ w, W.digit w α₀ = (w.getLsbD a.val ^^ Y₀ w)`.
   For any $j : \mathrm{Fin}(\mathrm{digitWidth}\ rs)$ with $j \notin \mathrm{guessInIndices}(c)$, we must have $j = \alpha_0$: if $j \neq \alpha_0$, then `insert j (insert α₀ (guessInIndices c))` has cardinality $57 + 2 = 59$ (by `Finset.card_insert_of_notMem`), contradicting `Finset.card_le_univ` and `Fintype.card_fin` since $\mathrm{digitWidth}\ rs \le 58$. Substituting $j = \alpha_0$ and `hα₀val` turns disjunct 4 of `hf` and `hg` directly into `∀ w, h w = (w.getLsbD a.val ^^ Y₀ w)`.

4. `[s4]` `[LEMMA]` `oneObs_r1_and_impossible : ∀ {obs : u64 → u64} (hobs : DecObsProps11 obs) {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) (isXor_o : Bool) (p q : Fin 64) (Y₀ : u64 → Bool) (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨ (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) (f g : u64 → Bool) (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨ (∀ w : u64, f w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨ (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨ (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w))) (hval : ∀ w : u64, w.getLsbD b.val = (f w && g w)), False`

   **Why massively simpler than the parent goal**: Pure single-factor `AND` refutation on $B_1 \cup \{2^b\}$; contains zero circuits, zero `hforce1`, zero `B_0`, zero `lin_indep`, and does not even inspect `g`.

   **Complete Bedrock Proof**:
   From `hval`, whenever $w.\mathrm{getLsbD}\ b.\mathrm{val} = \mathrm{true}$, we must have $f(w) = \mathrm{true}$. In particular, $f(\mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}) = \mathrm{true}$, and for every $r : \mathrm{Fin}\ 32$ with $w_r := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val} \in B_1$, since $5 \le b.\mathrm{val}$ we have $w_r.\mathrm{getLsbD}\ b.\mathrm{val} = \mathrm{true}$, hence $f(w_r) = \mathrm{true}$. Refute all 4 disjuncts of `hf`:
   1. `f w = o_i(w)`: `hobs.pair_00_B1 i i` yields $r : \mathrm{Fin}\ 32$ with $f(w_r) = \mathrm{false}$, contradiction.
   2. `f w = boolBin isXor_o o_p(w) o_q(w)`: `hobs.pair_00_B1 p q` yields $r : \mathrm{Fin}\ 32$ with $o_p(w_r) = \mathrm{false}$ and $o_q(w_r) = \mathrm{false}$, so $f(w_r) = \mathrm{boolBin}\ \mathrm{isXor}_o\ \mathrm{false}\ \mathrm{false} = \mathrm{false}$ (for both `isXor_o` and regardless of $p = q$), contradiction.
   3. `f w = w_m` ($m \neq b$): evaluate at $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$; `BitVec.getLsbD_twoPow` gives $f(2^b) = (2^b)_m = \mathrm{false}$, contradiction.
   4. `f w = w_a ⊕ Y₀(w)`: since $5 \le a.\mathrm{val}$, on every $w_r \in B_1$ we have $(w_r)_a = \mathrm{true}$, so $f(w_r) = !Y_0(w_r)$, meaning $Y_0(w_r) = \mathrm{false}$ for all $r : \mathrm{Fin}\ 32$. Case-split on `hY₀`:
      - $Y_0 = o_{i_0}$: `hobs.pair_11_B1 i₀ i₀` yields $r$ with $Y_0(w_r) = \mathrm{true}$, contradiction.
      - $Y_0 = o_p \land o_q$ (`isXor_o = false`): `hobs.pair_11_B1 p q` yields $r$ with $o_p(w_r) = \mathrm{true} \land o_q(w_r) = \mathrm{true}$, so $Y_0(w_r) = \mathrm{true}$, contradiction.
      - $Y_0 = o_p \oplus o_q$ (`isXor_o = true`):
        - If $p = q$: $Y_0(w) = o_p(w) \oplus o_p(w) = \mathrm{false}$ for all $w$, so $f(w) = w_a$. Evaluate at $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$: since $a \neq b$, $f(2^b) = (2^b)_a = \mathrm{false}$, contradiction.
        - If $p \neq q$: `hobs.pair_01_B1 p q` yields $r$ with $o_p(w_r) = \mathrm{false} \land o_q(w_r) = \mathrm{true}$, so $Y_0(w_r) = \mathrm{true}$, contradiction.

5. `[s5]` `[LEMMA]` `oneObs_r1_xor_linear_impossible : ∀ {obs : u64 → u64} (hobs : DecObsProps11 obs) {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) (p q : Fin 64) (Y₀ : u64 → Bool) (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨ (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val))) (f g : u64 → Bool) (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨ (∀ w : u64, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) ∨ (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨ (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w))) (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨ (∀ w : u64, g w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) ∨ (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨ (∀ w : u64, g w = (w.getLsbD a.val ^^ Y₀ w))) (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)), False`

   **Why massively simpler than the parent goal**: Pure GF(2) linear algebra over `obsMask` and `hobs.lin_indep` on `seed64` plus evaluation at $2^b$; contains zero circuits, zero `hforce1`, zero `B_0`/`B_1` pair witnesses, and zero `AND` gates.

   **Complete Bedrock Proof**:
   - **Step 5.1 (Linear normal form for each wire)**:
     For any $h : u64 \to \mathrm{Bool}$ satisfying the 4-branch hypothesis (together with `hY₀`, `ha`, `hab`), construct lists $L, T : \mathrm{List}(\mathrm{Fin}\ 64)$ with $|L| \le 2$, $\forall m \in T,\; 5 \le m.\mathrm{val} \land m \neq b$, and
     $$\forall w : u64,\quad h(w) = L.\mathrm{foldr}\ (\lambda i\, x \Rightarrow o_i(w) \oplus x)\ \bigl(T.\mathrm{foldr}\ (\lambda m\, x \Rightarrow w_m \oplus x)\ \mathrm{false}\bigr):$$
     - $o_i \mapsto ([i], [])$;
     - $o_p \oplus o_q \mapsto ([p, q], [])$;
     - $w_m \mapsto ([], [m])$;
     - $w_a \oplus o_{i_0} \mapsto ([i_0], [a])$;
     - $w_a \oplus (o_p \oplus o_q) \mapsto ([p, q], [a])$.
     Applying this to $f$ and $g$ yields $(L_1, T_1)$ and $(L_2, T_2)$.
   - **Step 5.2 (Combine into a single linear form)**:
     Set $L := L_1 \mathbin{++} L_2$ (so $|L| = |L_1| + |L_2| \le 4$) and $T := T_1 \mathbin{++} T_2$ (so $\forall m \in T,\; 5 \le m.\mathrm{val} \land m \neq b$). By induction on $L_1, T_1$ (`foldr_xor_shift` + `List.foldr_append` + `Bool.xor_assoc` + `Bool.xor_comm`), for every $w : u64$:
     $$w_b = f(w) \oplus g(w) = L.\mathrm{foldr}\ (\lambda i\, x \Rightarrow o_i(w) \oplus x)\ \bigl(T.\mathrm{foldr}\ (\lambda m\, x \Rightarrow w_m \oplus x)\ \mathrm{false}\bigr).$$
   - **Step 5.3 (`obsMask` inner product and Hamming weight)**:
     Using public `gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit` from `Minecraft.Computability.CircuitIR` (by induction on `L`, matching `Example_1_0.lean` lines 178–209):
     - `gf2Dot_obsMask`: $\forall w\, c,\; \mathrm{gf2InnerProduct}\ (\mathrm{obsMask}\ L)\ (\mathrm{obs}\ w) \oplus c = L.\mathrm{foldr}\ (\lambda i\, x \Rightarrow o_i(w) \oplus x)\ c$.
     - `obsMask_weight_le`: $|\{t : \mathrm{Fin}\ 64 \mid (\mathrm{obsMask}\ L).\mathrm{getLsbD}\ t.\mathrm{val} = \mathrm{true}\}| \le |L| \le 4$.
   - **Step 5.4 (Apply `hobs.lin_indep` on `seed64`)**:
     For every $r : \mathrm{Fin}\ 64$ and $k : \mathrm{Fin}\ 64$ with $5 \le k.\mathrm{val}$, $(\mathrm{seed64}\ r).\mathrm{getLsbD}\ k.\mathrm{val} = \mathrm{decide}(32 \le r.\mathrm{val})$ (splitting $r.\mathrm{val} < 32$ vs $32 \le r.\mathrm{val}$ with `Nat.testBit_lt_two_pow`). By induction on $T$,
     $$T.\mathrm{foldr}\ (\lambda m\, x \Rightarrow (\mathrm{seed64}\ r).\mathrm{getLsbD}\ m.\mathrm{val} \oplus x)\ \mathrm{false} = (\mathrm{decide}(|T| \bmod 2 = 1) \land \mathrm{decide}(32 \le r.\mathrm{val})).$$
     Let $\chi := \mathrm{decide}(|T| \bmod 2 = 0)$. From Step 5.2 and `gf2Dot_obsMask` evaluated at `seed64 r`, we obtain for all $r : \mathrm{Fin}\ 64$:
     $$\mathrm{gf2InnerProduct}\ (\mathrm{obsMask}\ L)\ (\mathrm{obs}\ (\mathrm{seed64}\ r)) \oplus \mathrm{false} \oplus (\chi \land \mathrm{decide}(32 \le r.\mathrm{val})) = \mathrm{false}.$$
     Since $\mathrm{wt}(\mathrm{obsMask}\ L) + \mathrm{false}.\mathrm{toNat} + \chi.\mathrm{toNat} \le 4 + 0 + 1 = 5 \le 6$, `hobs.lin_indep (obsMask L) false chi` forces `obsMask L = 0#64` (note this holds regardless of whether $|T|$ is even or odd!).
   - **Step 5.5 (Refute globally at $2^b$)**:
     Since `obsMask L = 0#64`, `gf2Dot_obsMask` and `gf2Dot_zero` give $L.\mathrm{foldr}\ (\lambda i\, x \Rightarrow o_i(w) \oplus x)\ c = c$ for **every** $w : u64$. Hence $\forall w : u64,\; w_b = T.\mathrm{foldr}\ (\lambda m\, x \Rightarrow w_m \oplus x)\ \mathrm{false}$. Evaluating at $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$ gives LHS $= \mathrm{true}$ and (since every $m \in T$ satisfies $m \neq b$, so $(2^b)_m = \mathrm{false}$) RHS $= \mathrm{false}$, contradiction.

6. `[s6]` `[LEMMA]` `oneObs_r1_xor_obsAnd_impossible : ∀ {obs : u64 → u64} (hobs : DecObsProps11 obs) {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) (p q : Fin 64) (Y₀ : u64 → Bool) (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨ (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val))) (f g : u64 → Bool) (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨ (∀ w : u64, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨ (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨ (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w))) (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨ (∀ w : u64, g w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨ (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨ (∀ w : u64, g w = (w.getLsbD a.val ^^ Y₀ w))) (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)), False`

   **Why massively simpler than the parent goal**: Pure $B_0 \cup \{2^b\}$ low-degree observation refutation; contains zero circuits, zero `hforce1`, zero `B_1`, and zero `lin_indep`, using only `pair_11_B0`, `pair_01_B0`, and $2^b$.

   **Complete Bedrock Proof**:
   - **Step 6.1 (Collapse on the test set $S_b := B_0 \cup \{2^b\}$)**:
     Define `InTest (w : u64) : Prop := (∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = BitVec.twoPow 64 b.val`.
     For any $m : \mathrm{Fin}\ 64$ with $5 \le m.\mathrm{val} \land m \neq b$ and any $w$ with `InTest w`, we have $w.\mathrm{getLsbD}\ m.\mathrm{val} = \mathrm{false}$ (on $B_0$ since $r.\mathrm{val} < 2^5 \le 2^{m.\mathrm{val}}$; at $2^b$ since $m \neq b$). In particular, $w_a = \mathrm{false}$ on `InTest`.
     Hence any $h \in \{f, g\}$ collapses on `InTest` to one of three forms:
     - **(Z)** $\forall w,\; \mathrm{InTest}\ w \to h(w) = \mathrm{false}$ (from $w_m$);
     - **(O $i$)** $\forall w,\; \mathrm{InTest}\ w \to h(w) = o_i(w)$ (from $o_i$, or from $w_a \oplus Y_0$ when $Y_0 = o_{i_0}$);
     - **(A)** $\forall w,\; \mathrm{InTest}\ w \to h(w) = (o_p(w) \land o_q(w))$ (from $o_p \land o_q$, or from $w_a \oplus Y_0$ when $Y_0 = o_p \land o_q$).
   - **Step 6.2 (Test-set specification of `f ⊕ g`)**:
     From `hval` and $5 \le b.\mathrm{val}$:
     - $\forall r : \mathrm{Fin}\ 32,\; f(\mathrm{ofNat}\ 64\ r.\mathrm{val}) \oplus g(\mathrm{ofNat}\ 64\ r.\mathrm{val}) = \mathrm{false}$;
     - $f(\mathrm{twoPow}\ 64\ b.\mathrm{val}) \oplus g(\mathrm{twoPow}\ 64\ b.\mathrm{val}) = \mathrm{true}$.
   - **Step 6.3 (Exhaustive $3 \times 3$ refutation of `(f, g)` on `InTest`)**:
     - **(Z, Z)** or **(A, A)**: $f(2^b) \oplus g(2^b) = \mathrm{false} \neq \mathrm{true}$ (using `Bool.xor_self`).
     - **(Z, O $i$)** or **(O $i$, Z)**: $\forall r : \mathrm{Fin}\ 32,\; o_i(\mathrm{ofNat}\ 64\ r.\mathrm{val}) = \mathrm{false}$, contradicting `hobs.pair_11_B0 i i`.
     - **(Z, A)** or **(A, Z)**: $\forall r : \mathrm{Fin}\ 32,\; o_p(\mathrm{ofNat}\ 64\ r.\mathrm{val}) \land o_q(\mathrm{ofNat}\ 64\ r.\mathrm{val}) = \mathrm{false}$, contradicting `hobs.pair_11_B0 p q`.
     - **(O $i$, O $j$)**:
       - If $i = j$: $f(2^b) \oplus g(2^b) = o_i(2^b) \oplus o_i(2^b) = \mathrm{false} \neq \mathrm{true}$.
       - If $i \neq j$: `hobs.pair_01_B0 i j` gives $r : \mathrm{Fin}\ 32$ with $o_i = \mathrm{false} \land o_j = \mathrm{true}$, so $o_i \oplus o_j = \mathrm{true} \neq \mathrm{false}$.
     - **(O $l$, A)** or **(A, O $l$)**: $\forall w,\; \mathrm{InTest}\ w \to f(w) \oplus g(w) = (o_p(w) \land o_q(w)) \oplus o_l(w)$ (using `Bool.xor_comm`).
       - If $p \neq l$: `hobs.pair_01_B0 p l` gives $r : \mathrm{Fin}\ 32$ with $o_p = \mathrm{false} \land o_l = \mathrm{true}$, giving $(\mathrm{false} \land o_q) \oplus \mathrm{true} = \mathrm{true} \neq \mathrm{false}$.
       - If $p = l$ and $q \neq l$: `hobs.pair_01_B0 q l` gives $r : \mathrm{Fin}\ 32$ with $o_q = \mathrm{false} \land o_l = \mathrm{true}$, giving $(o_p \land \mathrm{false}) \oplus \mathrm{true} = \mathrm{true} \neq \mathrm{false}$.
       - If $p = l$ and $q = l$: at $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$, $(o_l \land o_l) \oplus o_l = o_l \oplus o_l = \mathrm{false} \neq \mathrm{true}$.

7. `[s7]` `[ELEM]` Combine `s1`, `s2`, `s3`, `s4`, `s5`, and `s6` to discharge `False`.

   After `s3` has replaced branch 4 of `hf` and `hg` with `∀ w, h w = (w.getLsbD a.val ^^ Y₀ w)`, split on `isXor₁`:
   - `isXor₁ = false`: apply `s4` (`oneObs_r1_and_impossible hobs ha hb hab isXor_o p q Y₀ hY₀ f g hf' hval₁`).
   - `isXor₁ = true`: split on `isXor_o`:
     - `isXor_o = true`: `boolBin true x y = (x ^^ y)` definitionally, so apply `s5` (`oneObs_r1_xor_linear_impossible hobs ha hb hab p q Y₀ hY₀ f g hf' hg' hval₁`).
     - `isXor_o = false`: `boolBin false x y = (x && y)` definitionally, so apply `s6` (`oneObs_r1_xor_obsAnd_impossible hobs ha hb hab p q Y₀ hY₀ f g hf' hg' hval₁`).

## 4. Supporting Evidence & Positive Test Cases
All supporting checks were executed in `scratch/verify_oneObs.py` against the bit-exact `Xoroshiro128++` implementation of `decorationObs 1 1` from `Minecraft/Reference.lean` (`obsTable11[0] = 0xa7b093feab808800`, `obsTable11[63] = 0xaeb59e2ee1f8a540`).

### 4.1 Exhaustive Topological Placement Table (`s1`)
With `c.size = 3`, `|G_obs| = 1`, `|G_mix| = 2`, `G_const = G_guess = ∅`, all 3 placements of `(r_o, r₀, r₁)` in `Fin 3` verify that `r_o` has **zero** earlier guess-free gates, `r₀` only sees `r_o` (if `r_o < r₀`), and `r₁` only sees subsets of `{r_o, r₀}`:

| `r_o` | `r₀` (earliest mixed) | `r₁` (second mixed) | Guess-free gates `< r_o` | Gates `< r₀` | Gates `< r₁` |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `0` | `1` | `2` | `[]` | `[0]` (`= {r_o}`) | `[0, 1]` (`= {r_o, r₀}`) |
| `1` | `0` | `2` | `[]` | `[]` | `[0, 1]` (`= {r₀, r_o}`) |
| `2` | `0` | `1` | `[]` | `[]` | `[0]` (`= {r₀}`) |

### 4.2 Empirical Verification of All Observation Barriers (`s2`, `s4`, `s6`)
Over all $64^2 = 4{,}096$ pairs `(p, q)` and $64^3 = 262{,}144$ triples `(p, q, l)` on `decorationObs 1 1`:
- All 5 required `DecObsProps11` pair fields (`pair_11_B0`, `pair_01_B0`, `pair_11_B1`, `pair_00_B1`, `pair_01_B1`): **0 failures**.
- `Y₀` not-all-true on $B_1$ (`o_i`, `o_p ∧ o_q`, `o_p ⊕ o_q`, including $p = q$): **0 failures**.
- `Y₀` not-all-false on $B_0$ (`o_i`, `o_p ∧ o_q`, and `o_p ⊕ o_q` for $p \neq q$): **0 failures**.
- `r₁` `AND`-factor $B_1$ barriers (`o_i`, `!o_i`, `o_p ∧ o_q`, `!(o_p ∧ o_q)`, `o_p ⊕ o_q`, `!(o_p ⊕ o_q)` for $p \neq q$): **0 failures**.
- `r₁` `XOR` with `r_o = AND` on $B_0$ (`(o_p ∧ o_q) ⊕ o_l` over all $64^3 - 64 = 262{,}080$ triples with $\neg(p = q = l)$): **0 failures**.

Concrete witness indices `r ∈ Fin 32` on `decorationObs 1 1` for degenerate and non-degenerate triples:

| `(p, q, l)` | `pair_00_B1 p q` | `pair_11_B1 p q` | `pair_01_B1 p q` | `pair_11_B0 p q` | `B0` witness for `(o_p ∧ o_q) ⊕ o_l = 1` |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `(0, 0, 5)` | `r = 1` | `r = 0` | N/A ($p = q$, killed at $2^b$) | `r = 1` | `r = 2` (`pair_01_B0 0 5`) |
| `(5, 5, 5)` | `r = 1` | `r = 0` | N/A ($p = q$, killed at $2^b$) | `r = 2` | N/A ($p = q = l$, killed at $2^b$) |
| `(5, 6, 5)` | `r = 1` | `r = 0` | `r = 5` | `r = 2` | `r = 6` (`pair_01_B0 6 5`) |
| `(5, 6, 7)` | `r = 1` | `r = 0` | `r = 5` | `r = 2` | `r = 1` (`pair_01_B0 5 7`) |
| `(63, 62, 0)` | `r = 0` | `r = 2` | `r = 1` | `r = 2` | `r = 3` (`pair_01_B0 63 0`) |

### 4.3 Concrete Parity & `obsMask` Verification (`s5`)
Verified for all $|T| \in \{0, 1, 2, 3, 4\}$ and all $(v_{\mathrm{hi}}, \mathrm{dot}) \in \{0, 1\}^2$ that:
$$v_{\mathrm{hi}} = \mathrm{dot} \oplus (|T| \bmod 2 \land v_{\mathrm{hi}}) \iff \mathrm{dot} \oplus 0 \oplus (\mathrm{decide}(|T| \bmod 2 = 0) \land v_{\mathrm{hi}}) = 0.$$
Verified on all 64 seeds of `seed64` for duplicate and non-duplicate lists `L` of length $\le 4$:
- `L = []` $\to$ `obsMask = 0x0`, `wt = 0 ≤ 0`;
- `L = [5, 5]` $\to$ `obsMask = 0x0`, `wt = 0 ≤ 2`;
- `L = [5, 6, 5, 6]` $\to$ `obsMask = 0x0`, `wt = 0 ≤ 4`;
- `L = [5, 6, 6, 7]` $\to$ `obsMask = 0xa0`, `wt = 2 ≤ 4`;
- `L = [0, 1, 2, 3]` $\to$ `obsMask = 0x0f`, `wt = 4 ≤ 4`.

## 5. Adversarial Refutation & Falsification Attempts
Every potential failure mode and boundary input was systematically probed:

1. **Degenerate obs-only gate `r_o = o_p ⊕ o_p` (syntactically in `G_obs`, semantically constant `false`)**:
   - *Attack*: In `Cslib.Circuits`, `wireSupport` is syntactic, so `o_p ⊕ o_p` has `wireSupport = {castAdd D p}` and lies in `G_obs c` even though its Boolean value is identically `false`. Any proof assuming `p ≠ q` or invoking `pair_01_B0 p q` / `pair_01_B1 p q` without checking `p = q` would fail!
   - *Resolution*:
     - In `s2` (Step 2.1): `pair_00_B1 p q` requires NO `p ≠ q` hypothesis and yields `false ^^ false = false`.
     - In `s2` (Step 2.4): we explicitly split `p = q` (refuted at $2^a$, since `false ≠ true`) vs `p ≠ q` (`pair_01_B0 p q`).
     - In `s4` (Step 4, case `f = w_a ⊕ (o_p ⊕ o_q)`): we explicitly split `p = q` (giving $f = w_a$, refuted at $2^b$ since $a \neq b$) vs `p ≠ q` (`pair_01_B1 p q`).
     - In `s5`: `obsMask [p, p] = 0` is handled automatically because `lin_indep` only needs `obsMask L = 0`, never `obsMask L ≠ 0`; the contradiction always comes from $2^b$!
2. **Degenerate triple `p = q = l` in `(o_p ∧ o_q) ⊕ o_l` (`s6`)**:
   - *Attack*: When `p = q = l`, `(o_l ∧ o_l) ⊕ o_l` is identically `false`, so it DOES vanish on all of $B_0$ and cannot be refuted on $B_0$ alone!
   - *Resolution*: `s6` includes $2^b$ in `InTest` (where $w_b = \mathrm{true}$ while $w_a = w_m = \mathrm{false}$) and explicitly splits $p \neq l$, $p = l \land q \neq l$, and $p = l \land q = l$ (refuted at $2^b$).
3. **Arbitrary placement of `r_o` (`r_o.val ∈ {0, 1, 2}`)**:
   - *Attack*: Assuming `r_o.val = 0` (as in `obsGate_zero_shape` in `Example_1_0.lean`) would fail when `r_o = 1` or `r_o = 2`!
   - *Resolution*: Step 1.5 of `s1` proves `r_o = boolBin isXor_o o_p o_q` for **all** `r_o : Fin c.size` using ONLY `G_const = ∅` and `G_obs = {r_o}` (any earlier gate `< r_o` cannot use guess, so it would lie in `G_const ∪ G_obs`, forcing `k = r_o < r_o`, contradiction).
4. **Boundary `digitWidth rs = 57` (no extra wire outside `J`)**:
   - *Attack*: Could `hforce1` return `digitWidth rs ≤ 58` with `digitWidth rs = 57`, causing a vacuous or contradictory case?
   - *Resolution*: `s2` proves `α₀ ∉ J` BEFORE splitting on `hforce1`; since `α₀ : Fin (digitWidth rs)` and `J.card = 57`, `insert α₀ J` has card `58 ≤ digitWidth rs`, so `digitWidth rs = 57` is automatically impossible and `digitWidth rs ≤ 58` forces `digitWidth rs = 58` with `α₀` unique outside `J`.
5. **Absence of `hnonconst` in target signature**:
   - *Attack*: The target theorem `card57_oneObs_impossible` does NOT list `hnonconst : ∀ k, (c.program.wireSupport (c.outputs k)).Nonempty` as a hypothesis! Does any step in `s1`–`s7` accidentally rely on `hnonconst`?
   - *Resolution*: Checked every step of `s1`: `gate_classes_card`, `S_mix_card_le`, `guessInIndices_card_eq`, and `a, b, m ∉ S_obs c` rely ONLY on `hinj`, `hobsEq`, `h57`, `hmix2`, `hGo1`, and `hsize` — ZERO uses of `hnonconst`!
6. **Odd `|T|` in `s5` (e.g. `w_b = o_i ⊕ w_a`, where `chi = false`)**:
   - *Attack*: When `|T|` is odd, the `v_hi` terms cancel on `seed64`, so `chi = false` and `hobs.lin_indep` does NOT produce a contradiction on `chi`!
   - *Resolution*: `hobs.lin_indep` still yields `obsMask L = 0#64`, which implies $L.\mathrm{foldr}\ (\oplus)\ c = c$ for **all** $w : u64$ (not just `seed64`), reducing `hval` to $w_b = T.\mathrm{foldr}\ (\oplus)\ \mathrm{false}$ globally, which is unconditionally refuted at $w = 2^b$ since every $m \in T$ satisfies $m \neq b$!
7. **Self-cancellation `f = g` in `s5` and `s6`**:
   - *Attack*: If `r₁` feeds the same wire twice (`u = v`, e.g. `r₁ = r_o ⊕ r_o` or `r₁ = α₀ ⊕ α₀`), then `f = g`, so `f ^^ g = false`.
   - *Resolution*: In `s5`, `obsMask (L₁ ++ L₁) = 0#64` and `T₁ ++ T₁` has even length, and evaluation at $2^b$ yields `true = false`. In `s6`, `(Z, Z)`, `(O i, O i)`, and `(A, A)` are all explicitly refuted at $2^b$.

## 6. Freshness & Anti-Recycling Audit
- Prior proof attempts on `card57_oneObs_impossible`: **0**. Prior decomposition attempts: **0**. No retired subgoals exist in §6 of `context.md`.
- No step cites any unproved sibling node from another branch; all five subgoals (`s1`, `s2`, `s4`, `s5`, `s6`) are fresh, dedicated, mutually independent, and strictly smaller than the target goal.
- Only public lemmas from `Minecraft.Computability.CircuitIR` (`gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit`) and standard Mathlib/Batteries lemmas verified verbatim in `Minecraft/Decoration/Example_1_0.lean` are cited.
- None of the four refuted shortcuts documented in `nodes/decoration_seed_1_1_3_2pow58_impossible/findings.md` appear in this plan.

## 7. Open Risks
- **`s1` boilerplate length**: Because `Minecraft/Decoration/Example_1_0.lean` is a `module` with private helpers, `s1` must locally reprove `program_wire_gate_lt`, `program_trace_gate`, `program_wireSupport_gate`, `gf2_gate_nonempty_cases`, `gate_classes_card`, `S_mix_card_le`, and `guessInIndices_card_eq` (~140 lines total, all directly adaptable from `Example_1_0.lean` lines 1904–2386). There is no mathematical risk; the only minor formalization friction is matching Lean `v4.37.0-rc2` coercions on `Fin.castAdd` / `Fin.natAdd` and `Program.lines_gate_last` / `Program.lines_gate_castSucc`, all of which have exact templates in `Example_1_0.lean`.
- **Lean `v4.37.0-rc2` `BitVec.getLsbD_twoPow` / `BitVec.getLsbD_ofNat` simp lemmas**: In `s2`, `s4`, `s5`, `s6`, evaluating `w.getLsbD k.val` at `ofNat 64 r.val`, `allOnes 64 ^^^ ofNat 64 r.val`, and `twoPow 64 b.val` should follow the exact 3-line helpers `ofNat_getLsbD_false_of_lt_two_pow`, `allOnes_xor_ofNat_getLsbD_true`, `twoPow_getLsbD_self`, `twoPow_getLsbD_ne` in `Example_1_0.lean` lines 69–107.
