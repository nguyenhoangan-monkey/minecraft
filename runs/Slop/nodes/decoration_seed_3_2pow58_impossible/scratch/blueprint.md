# Blueprint: decoration_seed_3_2pow58_impossible
Revision: 1

## 1. Statement
Prove that no `CircuitDecoder` over `u64` (`BitVec 64`) of gate cost at most `3` can invert the Minecraft decoration-seed map `w ↦ decorationSeed w 1 0` with at most `2 ^ 58` guesses:
$$\neg\,\mathsf{DecorationSeedTheorem}\; 1\; 0\; 3\; (2^{58}).$$
Unfolding `DecorationSeedTheorem`, `HaveToGuessXTimes`, `CircuitDecoder`, and `ConcreteUFast` (from `Minecraft/Decoration/Definition.lean`, `Minecraft/Computability/Reconstructor.lean`, and `Minecraft/Computability/Unranker.lean`), this means: there do NOT exist $N \le 2^{58}$, a guess-inversion pair `R : GuessInversion (decorationObs 1 0) (Fin N)`, a mixed-radix list `rs : List ℕ` with `rs.prod = N`, and an `AffineLUTSpec u64 rs 64` circuit of `affineLUTCost ≤ 3` whose evaluation on `(inputWires rs o g)` equals `R.reconstruct o (g.cast hrs)` for all `o : u64` and `g : Fin rs.prod`.

**Difficulty calibration:** This is a concrete small-circuit lower bound comparable to a sharp Putnam B5/B6 or research-grade combinatorics + Boolean circuit lower bound, sitting right above the verified 2-gate upper bound for $N = 2^{59}$ (`decoration_seed_2adic_proof` in `Minecraft/Decoration/Statements.lean`) and relying on the fact that `(chunkX, chunkZ) = (1, 0)` is not both even (whereas `(2, 0)` does admit a 2-gate decoder at $N = 2^{58}$). It decomposes cleanly into 7 genuinely separable, orthogonal lemmas: LUT-to-GF(2) simulation, two mixed-radix `digitBits` combinatorial lemmas, a 64-seed GF(2) + nonlinear empirical certificate for `decorationSeed · 1 0`, syntactic obs-only gate classification, and two independent mixed-gate elimination lemmas (`|S_guess| = 58` and `|S_guess| = 57`).

## 2. Strategy
First simulate any `LUTCircuit` of `affineLUTCost ≤ 3` by an equivalent `Gf2Circuit` (`const`, `xor`, `and`) of size $g \le 3$ over the same input wires `(o_0..o_63, u_0..u_{D-1})` where $D = \mathsf{digitWidth}\;rs$. Partition all circuit wires syntactically via `Program.wireSupport` into four disjoint classes—constant, obs-only, guess-only, and mixed—and certify 10 concrete properties (`DecObsProps`) of `o(w) = decorationSeed w 1 0` on a single 64-seed basis $B_0 \cup B_1$ ($B_0 = \{0,\dots,31\}$, $B_1 = \{\mathbf{1}_{64} \oplus t : t < 32\}$), headed by an explicit $64 \times 64$ GF(2) dual-matrix certificate showing that $\{o_0,\dots,o_{63}, \mathbf{1}, v_{\mathrm{hi}}\}$ has minimum nonzero linear dependency weight $29$. Using `DecObsProps`, obs-only outputs cannot exceed $\{0,1,2,3,4\}$ (with bit $4$ costing at least $2$ gates: one `const` and one obs-only gate) and all-obs 3-gate circuits are impossible; combined with the capacity bound $|S_{\mathrm{guess}}| \le 58$ (from $2^{|S_{\mathrm{guess}}|} \le N \le 2^{58}$), only two tight mixed-gate regimes survive: $|S_{\mathrm{guess}}| = 58$ (where `rs.prod = 2^58` forces `digitWidth rs = 58` and `digitBits rs` bijective, so every guess wire is a known bit or 2-bit XOR of $w$ and the first/second mixed gate contradicts `DecObsProps`) and $|S_{\mathrm{guess}}| = 57$ (where all 3 gates are mixed outputs, forced to be `xor` gates each using an extra guess wire outside the 57 direct guess wires; our mixed-radix All-Ones Forcing Lemma shows either $\le 1$ extra guess wire exists—eliminating the shared wire to contradict GF(2) independence—or setting all 57 direct guess wires to `1` forces every extra guess wire to `0`, contradicting `o_i ≠ 1` on $B_1[:16]$). The mathematical difficulty is distributed across `[s3]`–`[s7]`, so no single step is tagged `[CRUX]`.

## 3. Proof

### Shared Definitions (for the scaffold / `[s4]`–`[s7]`)
To make `[s4]`, `[s5]`, `[s6]`, and `[s7]` completely self-contained and parallelizable without unfolding `decorationSeed` inside the circuit proofs, define:

1. **64-seed test family** (`seed64 : Fin 64 → u64`):
   - For $r < 32$: $\mathsf{seed64}(r) = \mathsf{BitVec.ofNat}\; 64\; r$ (so bits $5,\dots,63$ are all `false`, and $(w_0,\dots,w_4)$ ranges over all $\{0,1\}^5$; for $r < 16$, bit $4$ is also `false`; for $16 \le r < 32$, bit $4$ is `true`).
   - For $32 \le r < 64$: $\mathsf{seed64}(r) = \mathsf{BitVec.allOnes}\; 64 \oplus \mathsf{BitVec.ofNat}\; 64\; (r - 32)$ (so bits $5,\dots,63$ are all `true`, and $(w_0,\dots,w_4)$ ranges over all $\{0,1\}^5$; for $32 \le r < 48$, bit $4$ is `true`).
   - Crucially, for EVERY $r : \mathsf{Fin}\; 64$ and EVERY $k \in \{5, \dots, 63\}$:
     $$(\mathsf{seed64}(r)).\mathsf{getLsbD}\; k = \mathsf{decide}(32 \le r.\mathsf{val}).$$

2. **Abstract observation properties** (`DecObsProps (obs : u64 → u64) : Prop`) consisting of 10 fields:
   - `low_lt4`: $\forall (w : \mathrm{u64})\,(j : \mathbb{N}),\; j < 4 \to (\mathsf{obs}\; w).\mathsf{getLsbD}\; j = w.\mathsf{getLsbD}\; j$.
   - `low_eq4`: $\forall (w : \mathrm{u64}),\; (\mathsf{obs}\; w).\mathsf{getLsbD}\; 4 = !(w.\mathsf{getLsbD}\; 4)$.
   - `lin_indep`: $\forall (\mathsf{mask} : \mathrm{u64})\,(c_1\; c_{\mathrm{hi}} : \mathsf{Bool})$, if
     $$(\mathsf{Finset.univ.filter}\; (\lambda i : \mathsf{Fin}\; 64 \Rightarrow \mathsf{mask}.\mathsf{getLsbD}\; i)).\mathsf{card} + c_1.\mathsf{toNat} + c_{\mathrm{hi}}.\mathsf{toNat} \le 6$$
     and $\forall r : \mathsf{Fin}\; 64,\; \mathsf{gf2InnerProduct}\;\mathsf{mask}\;(\mathsf{obs}\;(\mathsf{seed64}\;r)) \oplus c_1 \oplus (c_{\mathrm{hi}} \land \mathsf{decide}(32 \le r.\mathsf{val})) = \mathsf{false}$, then $\mathsf{mask} = 0 \land c_1 = \mathsf{false} \land c_{\mathrm{hi}} = \mathsf{false}$. (In fact proved up to weight $\le 28$.)
   - `not_zero_B0_16`: $\forall i : \mathsf{Fin}\; 64,\; \exists r : \mathsf{Fin}\; 16,\; (\mathsf{obs}\;(\mathsf{BitVec.ofNat}\;64\;r.\mathsf{val})).\mathsf{getLsbD}\;i = \mathsf{true}$.
   - `not_one_B1_16`: $\forall i : \mathsf{Fin}\; 64,\; \exists r : \mathsf{Fin}\; 16,\; (\mathsf{obs}\;(\mathsf{BitVec.allOnes}\;64 \oplus \mathsf{BitVec.ofNat}\;64\;r.\mathsf{val})).\mathsf{getLsbD}\;i = \mathsf{false}$.
   - `not_one_B0_hi16`: $\forall i : \mathsf{Fin}\; 64,\; \exists r : \mathsf{Fin}\; 16,\; (\mathsf{obs}\;(\mathsf{BitVec.ofNat}\;64\;(16 + r.\mathsf{val}))).\mathsf{getLsbD}\;i = \mathsf{false}$.
   - `ne_w4_B0`: $\forall i : \mathsf{Fin}\; 64,\; \exists r : \mathsf{Fin}\; 32,\; (\mathsf{obs}\;(\mathsf{BitVec.ofNat}\;64\;r.\mathsf{val})).\mathsf{getLsbD}\;i \ne (\mathsf{BitVec.ofNat}\;64\;r.\mathsf{val}).\mathsf{getLsbD}\;4$.
   - `pair_not_imp_hi`: $\forall l\; i : \mathsf{Fin}\; 64,\; \exists r : \mathsf{Fin}\; 64,\; ((\mathsf{obs}\;(\mathsf{seed64}\;r)).\mathsf{getLsbD}\;l \oplus \mathsf{decide}(32 \le r.\mathsf{val})) = \mathsf{true} \land (\mathsf{obs}\;(\mathsf{seed64}\;r)).\mathsf{getLsbD}\;i = \mathsf{false}$.
   - `pair_not_imp_w4`: $\forall l\; i : \mathsf{Fin}\; 64,\; \exists r : \mathsf{Fin}\; 64,\; ((\mathsf{obs}\;(\mathsf{seed64}\;r)).\mathsf{getLsbD}\;l \oplus (\mathsf{seed64}\;r).\mathsf{getLsbD}\;4) = \mathsf{true} \land (\mathsf{obs}\;(\mathsf{seed64}\;r)).\mathsf{getLsbD}\;i = \mathsf{false}$.
   - `pair_and_not_zero_B0`: $\forall i\; j : \mathsf{Fin}\; 64,\; \exists r : \mathsf{Fin}\; 32,\; (\mathsf{obs}\;(\mathsf{BitVec.ofNat}\;64\;r.\mathsf{val})).\mathsf{getLsbD}\;i = \mathsf{true} \land (\mathsf{obs}\;(\mathsf{BitVec.ofNat}\;64\;r.\mathsf{val})).\mathsf{getLsbD}\;j = \mathsf{true}$.

3. **Syntactic wire classification for `c : Gf2Circuit (64 + D) 64`**:
   Using `Cslib.Circuits.Program.wireSupport : Wire (64 + D) c.size → Finset (Fin (64 + D))`:
   - `wireUsesObs c v : Prop := ∃ i ∈ c.program.wireSupport v, i.val < 64`
   - `wireUsesGuess c v : Prop := ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val`
   Partition the gates `Fin c.size` into four disjoint `Finset`s:
   - `G_const c := univ.filter (fun r => ¬wireUsesObs c (.gate r) ∧ ¬wireUsesGuess c (.gate r))`
   - `G_obs c   := univ.filter (fun r => wireUsesObs c (.gate r) ∧ ¬wireUsesGuess c (.gate r))`
   - `G_guess c := univ.filter (fun r => ¬wireUsesObs c (.gate r) ∧ wireUsesGuess c (.gate r))`
   - `G_mix c   := univ.filter (fun r => wireUsesObs c (.gate r) ∧ wireUsesGuess c (.gate r))`
   (Clearly `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size`.)
   Partition the outputs `Fin 64` into:
   - `S_obs c   := univ.filter (fun k => wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k))`
     (split into `S_obsIn c`, where `c.outputs k = .input i`, and `S_obsGate c`, where `c.outputs k = .gate r`),
   - `S_guess c := univ.filter (fun k => ¬wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))`
     (split into `S_guessIn c` and `S_guessGate c`),
   - `S_mix c   := univ.filter (fun k => wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))`.
   Also define `guessInIndices c : Finset (Fin D) := univ.filter (fun j => ∃ k : Fin 64, c.outputs k = .input (Fin.natAdd 64 j))`.
   And define the inversion predicate:
   `CircuitInverts (obs : u64 → u64) (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop := ∀ w : u64, ∃ g : Fin rs.prod, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w`.

---

### Step-by-Step Proof Plan

1. [s1] [LEMMA] concreteUFast_to_gf2Fast : For all `maxGates N k : ℕ` and `f : u64 → Fin N → BitVec k`, `ConcreteUFast u64 maxGates N k f → Gf2Fast u64 maxGates N k f`.

   *Note:* In `Minecraft/Computability/Unranker.lean`, `LUTCircuit.exists_gf2` and `concreteUFast_gf2Fast` are `private`, whereas `ConcreteUFast`, `Gf2Fast`, `LUTCircuit`, `Gf2Circuit`, `affineLUTSig`, `affineLUTInterp`, `affineLUTCost`, `lutCost`, `lutLo`, `lutHi`, and `Cslib.Circuits.Circuit.exists_simulationWithCost` are all `public`. Thus we reprove this clean simulation lemma as a standalone node.

   *Full mathematical proof:* Unfold `ConcreteUFast u64 maxGates N k f` to obtain `rs : List ℕ`, `h : rs.prod = N`, and `spec : AffineLUTSpec u64 rs k` with `spec.circuit.program.cost affineLUTCost ≤ maxGates` and `∀ o g, BitVec.ofFnLE (spec.circuit.eval affineLUTInterp (inputWires rs o g)) = f o (g.cast h)`. To build an equivalent `Gf2Circuit` of size at most `spec.circuit.program.cost affineLUTCost`, apply `Cslib.Circuits.Circuit.exists_simulationWithCost` using `gf2Interp.SimulatesWithCost affineLUTInterp affineLUTCost`:
   - For `.gate op`: the 1-gate circuit `⟨.gate .empty ⟨op, Wire.input⟩, fun _ => .gate 0⟩` computes `gf2Interp op` with size $1 = \mathsf{affineLUTCost}(\mathsf{.gate}\;op)$.
   - For `.lut w t`: prove by induction on $w$ that for every `select : Fin w → Fin n`, the function `evalLut t select x := t.getLsbD (Nat.ofBits (x ∘ select))` is synthesizable over `gf2Interp` from `Cslib.Circuits.inputs n` with cost `lutCost t` (via `Cslib.Circuits.Synthesis`), then call `Synthesis.exists_circuit` at `select = id`.
     - Base case $w = 0$: `evalLut t select` is the constant `t.getLsbD 0`, synthesized by `Synthesis.gate (Gf2Op.const (t.getLsbD 0))` in cost $1 = \mathsf{lutCost}\;t$.
     - Step $w + 1$: using `Nat.ofBits x = Nat.ofBits (Fin.init x) + 2^w * (x (Fin.last w)).toNat`, decompose `evalLut t select x = if x (select (Fin.last w)) then evalLut (lutHi t) (select ∘ Fin.castSucc) x else evalLut (lutLo t) (select ∘ Fin.castSucc) x`. Let `top x := x (select (Fin.last w)) ∈ inputs n` and obtain inductive syntheses $h_0$ (cost `lutCost (lutLo t)`) and $h_1$ (cost `lutCost (lutHi t)`). Case-split on the exact 6 branches of `lutCost`:
       1. `lutLo t = lutHi t`: output equals `evalLut (lutLo t) rest`, cost `lutCost (lutLo t)`.
       2. `lutLo t = 0 ∧ lutHi t = BitVec.allOnes _`: output equals `top`, cost `0` via `Synthesis.of_mem`.
       3. `lutHi t = ~~~lutLo t`: output equals `f₀ ^^ top`, cost `lutCost (lutLo t) + 1` via `h₀.trans (xor top)`.
       4. `lutLo t = 0`: output equals `top && f₁`, cost `lutCost (lutHi t) + 1` via `h₁.trans (and top)`.
       5. `lutHi t = 0`: output equals `f₀ ^^ (top && f₀)`, cost `lutCost (lutLo t) + 2`.
       6. Otherwise: output equals `f₀ ^^ (top && (f₀ ^^ f₁))`, cost `lutCost (lutLo t) + lutCost (lutHi t) + 3`.
   Applying `Circuit.exists_simulationWithCost` gives `d : Gf2Circuit (64 + digitWidth rs) k` with `d.eval gf2Interp = spec.circuit.eval affineLUTInterp` and `d.size ≤ spec.circuit.program.cost affineLUTCost ≤ maxGates`, yielding `Gf2Fast u64 maxGates N k f`.

2. [s2] [LEMMA] digitBits_pow_two_bijective : For all `rs : List ℕ` and `M : ℕ`, if `rs.prod = 2 ^ M`, then `digitWidth rs = M ∧ Function.Bijective (digitBits rs)`.

   *Full mathematical proof:* Proceed by induction on `rs` generalizing `M`.
   - Base case `rs = []`: `1 = 2 ^ M` forces `M = 0`; `digitWidth [] = 0 = M`, and `digitBits [] : Fin 1 → (Fin 0 → Bool)` is a map between 1-element types (`Fin 1` and `Fin 0 → Bool`), hence bijective.
   - Step `r :: rs`: `r * rs.prod = 2 ^ M`, so `r ∣ 2 ^ M` and `rs.prod ∣ 2 ^ M`. By `Nat.dvd_prime_pow Nat.prime_two`, there exist $a, b \in \mathbb{N}$ with $r = 2^a$, $\mathsf{rs.prod} = 2^b$, and $a + b = M$ (since $2^{a+b} = 2^M$ and $2^x$ is injective).
     - Width: `Nat.clog 2 (2 ^ a) = a` (note for $a = 0$, `Nat.clog 2 1 = 0`), and by IH `digitWidth rs = b`, so `digitWidth (r :: rs) = a + b = M`.
     - Bijectivity: because `Fintype.card (Fin rs'.prod) = 2 ^ M = Fintype.card (Fin (digitWidth (r :: rs)) → Bool)`, by `Fintype.bijective_iff_injective_and_card` it suffices to show `digitBits (r :: rs)` is injective! Suppose `digitBits (r :: rs) g₁ = digitBits (r :: rs) g₂`.
       - Evaluating at `Fin.castAdd (digitWidth rs) i` (via `digitBits_cons_castAdd`) gives `(g₁.val / rs.prod).testBit i = (g₂.val / rs.prod).testBit i` for all $i < a$. Since $g_1.\mathsf{val}, g_2.\mathsf{val} < r \cdot \mathsf{rs.prod} = 2^a \cdot \mathsf{rs.prod}$, both quotients are $< 2^a$, so all bits $\ge a$ are `false` too (`Nat.testBit_lt_two_pow`); by `Nat.eq_of_testBit_eq`, `g₁.val / rs.prod = g₂.val / rs.prod`.
       - Evaluating at `Fin.natAdd a j` (via `digitBits_cons_natAdd`) gives `digitBits rs (Fin.modNat g₁) = digitBits rs (Fin.modNat g₂)`. By IH injectivity, `g₁.val % rs.prod = g₂.val % rs.prod`.
       - Recombining via `Nat.div_add_mod` gives `g₁.val = g₂.val`, hence `g₁ = g₂`.

3. [s3] [LEMMA] digitBits_allOnes_forcing : For all `rs : List ℕ`, `M : ℕ`, and `J : Finset (Fin (digitWidth rs))`, if `0 < rs.prod`, `rs.prod ≤ 2 ^ (M + 1)`, `J.card = M`, and `Function.Surjective (fun g : Fin rs.prod => fun j : J => digitBits rs g j)`, then either `digitWidth rs ≤ M + 1` or `∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false`.

   *Full mathematical proof:* First prove a helper structural lemma by induction on `rs` (for ANY `rs : List ℕ` with `0 < rs.prod` and ANY `J : Finset (Fin (digitWidth rs))` on which `digitBits rs` is surjective — WITHOUT yet assuming `rs.prod ≤ 2 ^ (M + 1)`):
   Let `rs = [r_0, ..., r_{L-1}]` with widths `w_t = Nat.clog 2 r_t`, and let $J_t \subseteq \mathsf{Fin}\; w_t$ be the slice of $J$ falling in block $t$, with $k_t = |J_t| \le w_t$ (so $\sum_t k_t = |J| = M$ and $\sum_t w_t = \mathsf{digitWidth}\;rs$).
   - **Per-block lower bound ($2^{k_t} \le r_t$):** By induction on `rs = r :: rs'`, split $J$ via `Fin.castAdd` and `Fin.natAdd` into $J_{\mathrm{head}} \subseteq \mathsf{Fin}(\mathsf{Nat.clog}\;2\;r)$ of card $k_0$ and $J_{\mathrm{tail}} \subseteq \mathsf{Fin}(\mathsf{digitWidth}\;rs')$ of card $M - k_0$. Because `digitBits (r :: rs') g` splits into `(fun i => (g.val / rs'.prod).testBit i)` (with `g.val / rs'.prod < r`) and `digitBits rs' (Fin.modNat g)`, surjectivity on $J$ implies:
     1. The map `Fin r → (J_head → Bool)`, `d ↦ (fun i => d.val.testBit i)`, is surjective; by `Fintype.card_le_of_surjective`, $2^{k_0} \le r$.
     2. The map `Fin rs'.prod → (J_tail → Bool)` is surjective; by IH, every tail block satisfies $2^{k_t} \le r_t$!
   - **Strict lower bound on blocks with extra bits:** Whenever $k_t < w_t = \mathsf{Nat.clog}\;2\;r_t$, we have $w_t \ge k_t + 1 \ge 1$, so by the definition of `Nat.clog 2` (`Nat.pow_pred_clog_lt` / `Nat.lt_pow_clog`),
     $$2^{w_t - 1} < r_t \le 2^{w_t}.$$
     In particular $r_t \ge 2^{w_t - 1} + 1 \ge 2^{k_t} + 1 > 2^{k_t}$.
   - **Global capacity arithmetic:** We are given $\prod_t r_t = \mathsf{rs.prod} \le 2^{M+1} = 2 \cdot \prod_t 2^{k_t}$, with $2^{k_t} \le r_t$ and $0 < 2^{k_t}$ for every $t$.
     1. *No block has $\ge 2$ extra bits:* If some $t_0$ had $w_{t_0} \ge k_{t_0} + 2$, then $r_{t_0} > 2^{w_{t_0} - 1} \ge 2^{k_{t_0} + 1} = 2 \cdot 2^{k_{t_0}}$, while $r_t \ge 2^{k_t} > 0$ for all $t \ne t_0$. Multiplying yields $\prod_t r_t > 2 \cdot \prod_t 2^{k_t} = 2^{M+1}$, contradiction! Hence $w_t - k_t \le 1$ for every $t$.
     2. *Assume $\neg(\mathsf{digitWidth}\;rs \le M + 1)$*, i.e., $\sum_t (w_t - k_t) = \mathsf{digitWidth}\;rs - M \ge 2$. Since every term $w_t - k_t \in \{0, 1\}$, at least TWO distinct blocks have $w_t - k_t = 1$. Therefore, for ANY block $t$ with $w_t = k_t + 1$, there exists another block $t' \ne t$ with $w_{t'} = k_{t'} + 1$, so $r_{t'} > 2^{k_{t'}}$. If we had $r_t \ge 2^{k_t + 1} = 2 \cdot 2^{k_t}$, then $r_t \cdot r_{t'} > 2 \cdot 2^{k_t} \cdot 2^{k_{t'}}$ and multiplying by $r_s \ge 2^{k_s} > 0$ for $s \notin \{t, t'\}$ would give $\prod_s r_s > 2 \cdot \prod_s 2^{k_s} = 2^{M+1}$, contradiction! Hence **$r_t < 2^{w_t}$ for EVERY block $t$ with an extra bit**!
     3. *All-ones forcing:* Take any $g : \mathsf{Fin}\;\mathsf{rs.prod}$ with $\forall j \in J,\; \mathsf{digitBits}\;rs\;g\;j = \mathsf{true}$, and any $e \notin J$. Let $t$ be the block containing $e$, with local bit index $i_e < w_t$ and digit value $d_t < r_t < 2^{w_t}$. Since $w_t - k_t = 1$, $i_e$ is the UNIQUE index in $\mathsf{Fin}\;w_t$ outside $J_t$; all other $w_t - 1$ indices lie in $J_t$, hence have $d_t.\mathsf{testBit}\;i = \mathsf{true}$. Suppose for contradiction $d_t.\mathsf{testBit}\;i_e = \mathsf{true}$ as well. Then $\forall i < w_t,\; d_t.\mathsf{testBit}\;i = \mathsf{true} = (2^{w_t} - 1).\mathsf{testBit}\;i$; since both $d_t < 2^{w_t}$ and $2^{w_t} - 1 < 2^{w_t}$, `Nat.eq_of_testBit_eq` gives $d_t = 2^{w_t} - 1$, contradicting $d_t < r_t < 2^{w_t}$! Therefore $d_t.\mathsf{testBit}\;i_e = \mathsf{false}$, i.e., `digitBits rs g e = false`.

4. [s4] [LEMMA] decorationSeed_empirical_props : `DecObsProps (decorationObs 1 0)`.

   *Full mathematical proof:*
   - **Low 5 bits (`low_lt4`, `low_eq4`)**: Cite `decorationSeed_xor_mask_setWidth` from `Minecraft/Decoration/SeedSpace.lean` at `chunkX = 1, chunkZ = 0, k = 0` (using `Nat.one_dvd _`). Since `16 * 1 + 16 * 0 = 16#64`, its bit $j$ is `false` for $j < 4$ and `true` for $j = 4$. Reading bit $j < 5$ of `(decorationSeed w 1 0 ^^^ 16#64).setWidth 5 = w.setWidth 5` immediately yields `(decorationSeed w 1 0).getLsbD j = w.getLsbD j` for $j < 4$ and `!(w.getLsbD 4)` for $j = 4$.
   - **Cached 64-seed table `obsTable : Vector u64 64`**: Define the exact 64 precomputed outputs `obsTable[r] = decorationSeed (seed64 r) 1 0` ($r = 0, \dots, 63$):
     ```
     0xa2ca487ccbc22d70, 0x1a7acb25988f2031, 0xb9029ab86e03caf2, 0x3244ef938e0877d3,
     0xc5cab0f7b09e01d4, 0x052afa155a9af4f5, 0x79d66ac581442e36, 0xa110cf8a48606d57,
     0xbf748c1d9d462418, 0xca0a42aec704fc59, 0x8994ffb9af7b0eba, 0x00bcd488fa6b57fb,
     0x25fc2626027a909c, 0xa36390267e3beb9d, 0x975a92b0e69352de, 0x0bea66823d9c3b3f,
     0x96e84b78196c64c0, 0xb5bec11394ff9481, 0x289ceb2a341c32e2, 0xd076f252aa2f85c3,
     0xae2311d03951de44, 0x3b49a917c14c5ba5, 0xe90c493ea4a9fd66, 0x70878e87e04318e7,
     0x4d3fd27ec46dce28, 0x74b024dabf7eabc9, 0xb73500673334a50a, 0xb95b8146f0cc65ab,
     0x00eab765dd80382c, 0x301cebeedf8227ed, 0xf508a539c55f294e, 0x6ea258fc642f320f,
     0x86924210c0dd642f, 0x8c9284be7f0acd2e, 0x49a55a7fb6eba0cd, 0x2ba9aa3029145aac,
     0xe323dfc57a9ea0ab, 0x5f818c9dee3751aa, 0x3f713cb54cdcf6e9, 0xa010fd05b1a56d68,
     0xf38cd2dff28514a7, 0x6ed932c772c2fb06, 0xfcadfce9182ca485, 0xba0e2323dcc303c4,
     0xd72eb50f1fa38863, 0xff6086f6d2e905a2, 0x898bdf8de690c421, 0x305835ca6d2c28e0,
     0x01dbff45dcd1f9bf, 0x5b44a05d31e2b7de, 0xf5123e072805fc9d, 0x2c655e2e3c28349c,
     0xa6e1461095b0d45b, 0xbe4484f5c0fc6e1a, 0xf6b6dd4c13fd1a39, 0xcde1cefdae4a8578,
     0x1e1a8dafb8977ef7, 0x2eb000002d374416, 0x35e9d0ad6b5bdab5, 0x23103565f5a92714,
     0x42446519561e32b3, 0x6ca8df1657505cd2, 0xd13e3270def7b5f1, 0xff8ff0aedf20a330
     ```
     Prove `obsTable_eq : ∀ r : Fin 64, decorationSeed (seed64 r) 1 0 = obsTable[r]` once via `fin_cases r <;> decide` (64 evaluations of `decorationSeed` total, comparable to `Naive.lean`'s 32 evaluations). All remaining checks operate exclusively on `obsTable` with zero further `decorationSeed` evaluations!
   - **GF(2) linear independence certificate (`lin_indep`)**:
     Form the 66 column vectors `colVec : Fin 66 → u64` whose bit $r \in \{0,\dots,63\}$ is:
     - `(obsTable[r]).getLsbD c` for $c < 64$,
     - `true` for $c = 64$ (`v_one = BitVec.allOnes 64`),
     - `decide (32 ≤ r)` for $c = 65$ (`v_hi = 0xffffffff00000000#64`).
     Select the 64 linearly independent pivot columns `piv (j : Fin 64) : Fin 66 := if j < 62 then j else if j = 62 then 63 else 64` (dropping non-pivot columns `62` and `65`), and define the explicit 64 dual rows `dualRows : Vector u64 64`:
     ```
     0x1e660dc4a1f290b2, 0x8618758e9640ee6b, 0x0623d29f715ca1ed, 0x535bbfd09ca675cf,
     0x5a73723c9f2adf40, 0xad394cda9b6d6c19, 0xa0e0b9b700b38a22, 0xbeef185191f6f12b,
     0x3699f989d1107385, 0xa9b0ec107e8daf5e, 0xa0e9b72ddd7140d7, 0xd7f602356ebb641a,
     0x8b2432d61f80f57b, 0x1e42fa632118a969, 0xd636d872ae2fd065, 0x4af34d917cb77480,
     0x3aea72306906cb21, 0xa109a9e0d72007dd, 0x6ecdcddc8172226c, 0x30a6d363fafba6f0,
     0xbbc2aa9f2d5c8536, 0x678714c2d317fc5b, 0x30143b1b2c6fa2a7, 0x8e9a4f4dbd86ff53,
     0xdfda231b5ff440fd, 0x0ed99105b36ac987, 0xaa2b9ebec029c565, 0x57574b4df13dacc3,
     0x33d2f21fe74d2f4a, 0x972e8b94293648c2, 0xf1226f67530d49a5, 0x307dd03b9d20f984,
     0xc3730ae2176325b4, 0x61069052d6148d83, 0x90c92ae3cce72f0d, 0x220c7706c57df018,
     0x45336233846e30a8, 0xb232519ad1d08f06, 0x0bcea1b0104952d0, 0x3d08c1191a1c6e75,
     0xd783f70324c77000, 0x545785f93f9ef1c7, 0x6723834faffc93b7, 0x484eba83d4c557d3,
     0x19d9f2a0ad3c0974, 0x47ba381a7a9dfddd, 0x994810d3d274d9a1, 0x2c431ad10cabfb1f,
     0x38b51a449c94a26e, 0x7cd56e9fa2c560de, 0x37e577031a5dc9eb, 0xffaa163a3f262299,
     0x6a84cd95646f6458, 0x931b95ae017e66e8, 0xedf9dc8262781ccd, 0x436bc455b6fa65e1,
     0x1a47075733c38a35, 0xe9aa065258780a0e, 0xaa1f3e37dc45231e, 0xd00810c34c41eb63,
     0xff2168bd136fd586, 0x3d3ac04d67290d48, 0x109472011f82d6a4, 0x26071bdaf11f5e7a
     ```
     Verify by `decide` on the 64-word `obsTable` and `dualRows`:
     1. $\forall j\; k : \mathsf{Fin}\;64,\; \mathsf{gf2InnerProduct}\;(\mathsf{dualRows}[j])\;(\mathsf{colVec}(\mathsf{piv}\;k)) = \mathsf{decide}(j = k)$.
     2. $\forall j : \mathsf{Fin}\;64,\; \mathsf{gf2InnerProduct}\;(\mathsf{dualRows}[j])\;(\mathsf{colVec}\;62) = u_{62}.\mathsf{getLsbD}\;j$, where $u_{62} = \mathtt{0x213b40f2cde1868a\#64}$ (Hamming weight $28$).
     3. $\forall j : \mathsf{Fin}\;64,\; \mathsf{gf2InnerProduct}\;(\mathsf{dualRows}[j])\;(\mathsf{colVec}\;65) = u_{65}.\mathsf{getLsbD}\;j$, where $u_{65} = \mathtt{0xfdfbb20107d94f3c\#64}$ (Hamming weight $36$), and $u_{62} \oplus u_{65} = \mathtt{0xdcc0f2f3ca38c9b6\#64}$ (Hamming weight $34$).
     Now, given any `mask, c1, chi` satisfying $\forall r : \mathsf{Fin}\;64,\; \mathsf{gf2InnerProduct}\;\mathsf{mask}\;(\mathsf{obsTable}[r]) \oplus c_1 \oplus (c_{\mathrm{hi}} \land \mathsf{decide}(32 \le r)) = \mathsf{false}$, this says the XOR combination $\bigl(\bigoplus_{k=0}^{63} (\text{if } a_k \text{ then } \mathsf{colVec}(\mathsf{piv}\;k) \text{ else } 0)\bigr) \oplus (\text{if } b_1 \text{ then } \mathsf{colVec}\;62 \text{ else } 0) \oplus (\text{if } b_2 \text{ then } \mathsf{colVec}\;65 \text{ else } 0) = 0\#64$, where $a_k$ collects `mask[0..61]`, `mask[63]`, `c1`, and $(b_1, b_2) = (\mathsf{mask}[62], c_{\mathrm{hi}})$. Taking `gf2InnerProduct (dualRows[j]) ·` of both sides (via `gf2Dot_xor_right` and `gf2Dot_zero_right` from `CircuitIR.lean`) gives $a_j = (b_1 \land u_{62}[j]) \oplus (b_2 \land u_{65}[j])$ for every $j < 64$. Case-splitting on $(b_1, b_2) \in \mathsf{Bool} \times \mathsf{Bool}$:
     - `(false, false)`: $a_j = \mathsf{false}$ for all $j$, so `mask = 0 ∧ c1 = false ∧ chi = false`.
     - `(true, false)`: total weight $= 28 + 1 = 29 > 6$, contradiction!
     - `(false, true)`: total weight $= 36 + 1 = 37 > 6$, contradiction!
     - `(true, true)`: total weight $= 34 + 2 = 36 > 6$, contradiction!
   - **Single-bit and pairwise nonlinear checks**: Rewrite via `obsTable_eq` and verify directly on the 64-bit column bitmasks `colVec[i]` (each check is $O(64)$ or $O(4096)$ bitwise operations on `u64`, instantaneous by `decide`):
     - `not_zero_B0_16`: `(colVec[i] &&& 0xffff#64) ≠ 0` for all $i < 64$.
     - `not_one_B1_16`: `(colVec[i] &&& 0x0000ffff00000000#64) ≠ 0x0000ffff00000000#64` for all $i < 64$.
     - `not_one_B0_hi16`: `(colVec[i] &&& 0xffff0000#64) ≠ 0xffff0000#64` for all $i < 64$.
     - `ne_w4_B0`: `(colVec[i] &&& 0xffffffff#64) ≠ 0xffff0000#64` for all $i < 64$.
     - `pair_not_imp_hi`: `((colVec[l] ^^^ v_hi) &&& ~~~colVec[i]) ≠ 0` for all $l, i < 64$.
     - `pair_not_imp_w4`: `((colVec[l] ^^^ (colVec[4] ^^^ v_one)) &&& ~~~colVec[i]) ≠ 0` for all $l, i < 64$.
     - `pair_and_not_zero_B0`: `((colVec[i] &&& colVec[j]) &&& 0xffffffff#64) ≠ 0` for all $i, j < 64$.
     For each nonzero bitmask, pick any set bit position $r$ (e.g., via `BitVec.ne_zero_iff` / `exists_getLsbD_eq_true`) as the required witness $r$!

5. [s5] [LEMMA] obsOnly_gate_bounds : For any `obs : u64 → u64` satisfying `DecObsProps obs`, `rs : List ℕ` with `0 < rs.prod` and `rs.prod ≤ 2 ^ 58`, and `c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size ≤ 3` and `CircuitInverts obs rs c`:
   1. `Function.Injective c.outputs` and `∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty` (no output wire is constant);
   2. `(S_guess c).card ≤ 58`;
   3. `(S_obs c) ⊆ {0, 1, 2, 3, 4}` and `(G_const c).card + (G_obs c).card ≤ 2`;
   4. Either:
      - `(S_guess c).card = 58` and `((S_obs c = {0,1,2,3,4} ∧ (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧ (G_mix c).card = 1 ∧ (S_mix c).card = 1) ∨ (S_obs c ⊆ {0,1,2,3} ∧ 2 ≤ (G_mix c).card))`, OR
      - `S_obs c = {0,1,2,3} ∧ (S_guess c).card = 57 ∧ (S_mix c).card = 3 ∧ (G_mix c).card = 3 ∧ (G_const c).card = 0 ∧ (G_obs c).card = 0 ∧ (G_guess c).card = 0`.

   *Full mathematical proof:*
   Fix a witness choice `g : u64 → Fin rs.prod` from `CircuitInverts obs rs c`, so for every $w : \mathrm{u64}$ and $k : \mathsf{Fin}\;64$, `c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) = w.getLsbD k`.
   - **Step 5.1 (Semantic independence from `Program.trace_congr`)**: By `Cslib.Circuits.Program.trace_congr`:
     - If `¬wireUsesObs c v`, then `c.program.trace gf2Interp (inputWires rs o idx) v` is independent of `o` (evaluate at `o = 0` to get a function of `idx` alone).
     - If `¬wireUsesGuess c v`, then `c.program.trace gf2Interp (inputWires rs o idx) v` is independent of `idx` (evaluate at `idx = ⟨0, hpos⟩` to get a function of `o` alone).
     - If `c.program.wireSupport v = ∅` (both false), then `v` evaluates to a constant `b : Bool`.
   - **Step 5.2 (Injectivity, non-constancy, and `|S_guess| ≤ 58`)**:
     - If `c.program.wireSupport (c.outputs k) = ∅`, then output $k$ is constant `b`; evaluating at `w = if b then 0 else BitVec.allOnes 64` gives `b = !b`, contradiction.
     - If `c.outputs k₁ = c.outputs k₂` with `k₁ ≠ k₂`, evaluating at `w = BitVec.twoPow 64 k₁` gives `true = false`, contradiction. Thus `c.outputs` is injective, whence `Fin 64` is partitioned into `S_obs c`, `S_guess c`, `S_mix c`, and `(S_obsGate c).card ≤ (G_obs c).card`, `(S_guessGate c).card ≤ (G_guess c).card`, `(S_mix c).card ≤ (G_mix c).card`.
     - For `|S_guess| ≤ 58`: define `Ψ : Fin rs.prod → (S_guess c → Bool)` using Step 5.1 (evaluating at `o = 0`). For any `f : S_guess c → Bool`, construct `w : u64` with `w.getLsbD k = f k` for `k ∈ S_guess c` (and `false` elsewhere); then `Ψ (g w) = f`, so `Ψ` is surjective! By `Fintype.card_le_of_surjective`, $2^{|S_{\mathrm{guess}}|} \le \mathsf{rs.prod} \le 2^{58}$, hence $|S_{\mathrm{guess}}| \le 58$.
   - **Step 5.3 (`S_obsIn c ⊆ {0, 1, 2, 3}`)**: If `c.outputs k = .input i` (`i < 64`), then `∀ w, (obs w).getLsbD i = w.getLsbD k`.
     - If $k \ge 5$: restricting to `seed64 r` gives `(obs (seed64 r)).getLsbD i ^^ decide (32 ≤ r) = false`, contradicting `hobs.lin_indep` at `mask = twoPow 64 i`, `c1 = false`, `chi = true` (weight $2 \le 6$).
     - If $k = 4$: restricting to `seed64 r` and using `hobs.low_eq4` gives `(obs (seed64 r)).getLsbD i ^^ (obs (seed64 r)).getLsbD 4 ^^ true = false`, contradicting `hobs.lin_indep` at `mask = twoPow 64 i ^^^ twoPow 64 4`, `c1 = true`, `chi = false` (weight $1$ or $3 \le 6$).
     Hence `S_obsIn c ⊆ {0, 1, 2, 3}`, so `(S_obsIn c).card ≤ 4`.
   - **Step 5.4 (1-gate and 2-gate obs-only classification)**: Let $r \in G_{\mathrm{obs}}\;c$ be any obs-only gate whose preceding-or-self gates in $G_{\mathrm{const}}\;c \cup G_{\mathrm{obs}}\;c$ number at most $2$ (i.e., either $(G_{\mathrm{const}}\;c).card + (G_{\mathrm{obs}}\;c).card \le 2$, OR $r$ is one of the first two gates in $G_{\mathrm{const}}\;c \cup G_{\mathrm{obs}}\;c$). Because any input wire to a gate in $G_{\mathrm{const}} \cup G_{\mathrm{obs}}$ has `¬wireUsesGuess`, it must be an obs input `o_i` or an earlier gate in $G_{\mathrm{const}} \cup G_{\mathrm{obs}}$.
     We prove: (a) gate $r$ CANNOT equal `w_k` (for all $w$) for any $k \ge 5$; and (b) if gate $r$ equals `w_4` (for all $w$), then its subcircuit MUST use a `const` gate (so $(G_{\mathrm{const}}\;c).card \ge 1$ and $(G_{\mathrm{obs}}\;c).card \ge 1$).
     *Proof by explicit enumeration of the $\le 2$ gates:*
     - **Case 1 (1 binary gate, optionally 1 `const` gate):** Gate $r$ computes one of `o_i ^^ o_j`, `o_i && o_j`, `o_i ^^ true`, `o_i ^^ false`, `o_i && true`, `o_i && false` (up to commutativity).
       - `const` / `o_i && false`: constant, cannot equal `w_k`.
       - `o_i` / `o_i ^^ false` / `o_i && true`: cannot equal `w_k` ($k \ge 4$) by Step 5.3.
       - `o_i ^^ true` (uses a `const` gate!): for $k \ge 5$, on `seed64 r`, `o_i ^^ true ^^ decide (32 ≤ r) = false`, contradicting `hobs.lin_indep` (weight $3 \le 6$). For $k = 4$, `o_4 ^^ true = w_4` IS allowed and uses `const` + `obs`!
       - `o_i ^^ o_j`: for $k \ge 5$, on `seed64 r`, `o_i ^^ o_j ^^ decide (32 ≤ r) = false`, contradicting `hobs.lin_indep` (`chi = true`, weight $\le 3 \le 6$). For $k = 4$, on `seed64 r`, `o_i ^^ o_j ^^ o_4 ^^ true = false`, contradicting `hobs.lin_indep` (`c1 = true`, weight $\le 4 \le 6$).
       - `o_i && o_j`: for ANY $k \ge 4$, on `B1[:16]` (`32 ≤ r < 48`), $w_k = \mathsf{true}$, forcing `(obs w).getLsbD i = true` for all $w \in B_1[:16]$, contradicting `hobs.not_one_B1_16 i`!
     - **Case 2 (2 binary gates, 0 `const` gates):** First gate $\gamma_a = o_i \;\mathrm{op}_0\; o_j$; second gate $\gamma_b = A \;\mathrm{op}_1\; B$ with $A, B \in \{o_0,\dots,o_{63}, \gamma_a\}$. If neither is $\gamma_a$, or $A = B = \gamma_a$ (`γ_a ^^ γ_a = false`, `γ_a && γ_a = γ_a`), this reduces to Case 1. Otherwise WLOG $\gamma_b = (o_i \;\mathrm{op}_0\; o_j) \;\mathrm{op}_1\; o_l$:
       1. `(o_i && o_j) && o_l = w_k` ($k \ge 4$): on `B1[:16]`, $w_k = \mathsf{true} \implies o_i = \mathsf{true}$, contradicting `hobs.not_one_B1_16 i`.
       2. `(o_i ^^ o_j) && o_l = w_k` ($k \ge 4$): on `B1[:16]`, $w_k = \mathsf{true} \implies o_l = \mathsf{true}$, contradicting `hobs.not_one_B1_16 l`.
       3. `(o_i ^^ o_j) ^^ o_l = w_k`:
          - $k \ge 5$: on `seed64`, `o_i ^^ o_j ^^ o_l ^^ decide (32 ≤ r) = false`, contradicting `hobs.lin_indep` (`chi = true`, weight $\le 4 \le 6$).
          - $k = 4$: on `seed64`, `o_i ^^ o_j ^^ o_l ^^ o_4 ^^ true = false`, contradicting `hobs.lin_indep` (`c1 = true`, weight $\le 5 \le 6$).
       4. `(o_i && o_j) ^^ o_l = w_k`:
          - $k \ge 5$: on `seed64`, `o_i && o_j = o_l ^^ decide (32 ≤ r)`, so `(o_l ^^ decide (32 ≤ r)) = true → o_i = true` for all `r : Fin 64`, contradicting `hobs.pair_not_imp_hi l i`!
          - $k = 4$: on `seed64`, `o_i && o_j = o_l ^^ w_4`, so `(o_l ^^ w_4) = true → o_i = true` for all `r : Fin 64`, contradicting `hobs.pair_not_imp_w4 l i`!
   - **Step 5.5 (Impossibility of `g_const + g_obs = 3`)**: Suppose `(G_const c).card + (G_obs c).card = 3`. Then `c.size = 3` and `G_guess = G_mix = ∅`, so `S_mix = ∅`. Since `|S_obsIn| ≤ 4` and `|S_guess| ≤ 58`, we get `|S_obsGate| = 64 - |S_obsIn| - |S_guess| ≥ 2`.
     - If `g_const ≥ 2`: `g_obs ≤ 1 < 2 ≤ |S_obsGate|`, contradiction.
     - If `g_const = 1, g_obs = 2`: then `|S_obsGate| = 2`, forcing `|S_obsIn| = 4` (`S_obsIn = {0,1,2,3}`), so BOTH obs-only gates $\gamma_a, \gamma_b$ (with $\gamma_a$ before $\gamma_b$) output bits $\ge 4$! By Step 5.4, $\gamma_a$ (at most 1 const + 1 obs gate) cannot output any $k \ge 5$, so $\gamma_a$ MUST output $w_4$ (`!o_4`), and $\gamma_b$ must output some $w_k$ with $k \ge 5$. Now $\gamma_b = X \;\mathrm{op}\; Y$ with $X, Y \in \{o_0, \dots, o_{63}, \text{const } b, !o_4\}$:
       - `op = xor`: on `seed64`, $X \oplus Y \oplus v_{\mathrm{hi}} = 0$ is a GF(2) combination with `chi = true` and weight $\le 4 \le 6$, contradicting `hobs.lin_indep`!
       - `op = and`: on `B1[:16]` (where $w_k = \mathsf{true}$), BOTH $X$ and $Y$ must be `true` on `B1[:16]` (and on `B1[16..31]` as well, since $w_k = \mathsf{true}$ on all of `B1`!). Neither `o_i` (by `not_one_B1_16`), nor `!o_4 = w_4` (false on `B1[16..31]`), nor `const false` is `true` on all of `B1`. Thus both $X, Y$ would have to be `const true`, making $\gamma_b$ constant `true` $\ne w_k$! Contradiction!
     - If `g_const = 0, g_obs = 3`: all 3 gates $\gamma_0, \gamma_1, \gamma_2$ are obs-only (constant-free), and $|S_{\mathrm{obsGate}}| \in \{2, 3\}$.
       - If $|S_{\mathrm{obsGate}}| = 2$: then $|S_{\mathrm{obsIn}}| = 4$, so $S_{\mathrm{obsIn}} = \{0,1,2,3\}$, so all outputs in $S_{\mathrm{obsGate}}$ are $\ge 4$. Since 2 of $\{\gamma_0, \gamma_1, \gamma_2\}$ are in $S_{\mathrm{obsGate}}$, at least one of $\{\gamma_0, \gamma_1\}$ outputs a bit $\ge 4$, contradicting Step 5.4 (constant-free $\le 2$ gates cannot output any bit $\ge 4$)!
       - If $|S_{\mathrm{obsGate}}| = 3$: all 3 gates are outputs and $|S_{\mathrm{obsIn}}| + 3 = 64 - |S_{\mathrm{guess}}| \ge 6$, while $S_{\mathrm{obsIn}} \subseteq \{0,1,2,3\}$, so at least $6 - 4 = 2$ of $\{\gamma_0, \gamma_1, \gamma_2\}$ output bits $\ge 4$. Hence at least one of $\{\gamma_0, \gamma_1\}$ outputs a bit $\ge 4$, contradicting Step 5.4!
   - **Step 5.6 (Final arithmetic case split)**: Now `g_const + g_obs ≤ 2`, so EVERY gate in `G_obs` falls under Step 5.4! Thus `S_obs ⊆ {0, 1, 2, 3, 4}`.
     - If `4 ∈ S_obs`: by Step 5.3, `4 ∈ S_obsGate`, so by Step 5.4(b), `g_const ≥ 1` and `g_obs ≥ 1`. Since `g_const + g_obs ≤ 2` and `g ≤ 3`, we have `g_const = 1, g_obs = 1`, `g_guess + g_mix ≤ 1`. From $64 = |S_{\mathrm{obs}}| + |S_{\mathrm{guess}}| + |S_{\mathrm{mix}}| \le 5 + 58 + g_{\mathrm{mix}} \le 64$, equality holds everywhere: `S_obs = {0,1,2,3,4}`, `|S_guess| = 58`, `|S_mix| = 1`, `g_mix = 1`, `g_guess = 0`.
     - If `4 ∉ S_obs`: then `S_obs ⊆ {0, 1, 2, 3}`, so `|S_obs| ≤ 4`. From $64 = |S_{\mathrm{obs}}| + |S_{\mathrm{guess}}| + |S_{\mathrm{mix}}| \le 4 + |S_{\mathrm{guess}}| + g_{\mathrm{mix}}$ with $|S_{\mathrm{guess}}| \le 58$ and $g_{\mathrm{mix}} \le 3$:
       - We get $|S_{\mathrm{guess}}| \in \{57, 58\}$ and $g_{\mathrm{mix}} \ge |S_{\mathrm{mix}}| \ge 64 - 4 - 58 = 2$.
       - If $|S_{\mathrm{guess}}| = 58$, we are in the first disjunct.
       - If $|S_{\mathrm{guess}}| = 57$, then $64 = |S_{\mathrm{obs}}| + 57 + |S_{\mathrm{mix}}| \le 4 + 57 + 3 = 64$, forcing `S_obs = {0,1,2,3}`, `|S_mix| = 3`, `g_mix = 3`, and `g_const = g_obs = g_guess = 0`.

6. [s6] [LEMMA] mixed_regime_card58_impossible : For any `obs : u64 → u64` satisfying `DecObsProps obs`, `rs : List ℕ` with `rs.prod = 2 ^ 58`, `digitWidth rs = 58`, and `Function.Bijective (digitBits rs)`, and `c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size ≤ 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `(∀ k, (c.program.wireSupport (c.outputs k)).Nonempty)`, and `(S_guess c).card = 58`: if either `(S_obs c = {0,1,2,3,4} ∧ (G_const c).card = 1 ∧ (G_obs c).card = 1 ∧ (G_guess c).card = 0 ∧ (G_mix c).card = 1 ∧ (S_mix c).card = 1)` or `(S_obs c ⊆ {0,1,2,3} ∧ 2 ≤ (G_mix c).card)`, then `False`.

   *Full mathematical proof:* Fix a witness function `g : u64 → Fin rs.prod` from `CircuitInverts obs rs c`. Note that whenever `g_guess = 0`, every `k ∈ S_guess c` satisfies `c.outputs k = .input (Fin.natAdd 64 (j k))`; since `c.outputs` is injective and `|S_guess c| = 58 = digitWidth rs`, `j : S_guess c → Fin 58` is a bijection, so for EVERY guess wire `u_idx`, its value at `(obs w, g w)` equals `w.getLsbD (m idx)` for a unique `m idx ∈ S_guess c`!

   - **Subregime A (`S_obs = {0,1,2,3,4}, g_const = 1, g_obs = 1, g_guess = 0, g_mix = 1, |S_mix| = 1`)**:
     Let `b` be the unique element of `S_mix c` ($b \ge 5$) and `r_mix` the unique gate in `G_mix c` (`c.outputs b = .gate r_mix`). Also `4 ∉ S_obsIn c` (by `low_eq4` and `lin_indep`, `o_i ≠ w_4`), so `4 ∈ S_obsGate c`, meaning the unique gate `r_obs ∈ G_obs c` outputs `w_4`. Since `r_mix` is the ONLY mixed gate, neither of its two inputs is mixed, and neither can be in `G_const c` (otherwise the other input would have to carry both `usesObs` and `usesGuess`). Hence by commutativity of `xor`/`and`, `r_mix` computes `L op w_m` where `m ∈ S_guess c` (so $m \ge 5, m \ne b$) and `L` evaluates to either `o_i` or `w_4`:
     - `op = and`: `w_b = L && w_m`. At `w = BitVec.twoPow 64 b`, `w_b = true` and `w_m = false` → `true = false`, contradiction.
     - `op = xor`: `w_b = L ^^ w_m`.
       - If `L = w_4`: at `w = BitVec.twoPow 64 b`, `w_b = true, w_4 = false, w_m = false` → `true = false`, contradiction.
       - If `L = o_i`: on `B0[:16]` (`r < 16`), `w_b = false` and `w_m = false` (since $b, m \ge 5$), so `o_i = false` on all of `B0[:16]`, contradicting `hobs.not_zero_B0_16 i`!

   - **Subregime B (`S_obs ⊆ {0,1,2,3}` and `g_mix ≥ 2`)**:
     Since `g_const + g_obs + g_guess + g_mix ≤ 3` and `g_mix ≥ 2`, there are 3 exhaustive cases:
     - **Case B1 (`g_guess = 0`, and the earliest gate `r₀` in `G_mix c` is an output wire `c.outputs a = .gate r₀`)**:
       *(This covers `(0,0,0,2)`, `(1,0,0,2)`, `(0,1,0,2)`, `(0,0,0,3)` with `|S_mix| = 3`, and `(0,0,0,3)` with `|S_mix| = 2` and `r₀` an output.)*
       Since `r₀` is the earliest mixed gate, neither of its inputs is a mixed gate or a `const` gate; WLOG `r₀` computes `L op w_m` (`m ∈ S_guess c`, so $m \ne a$) where `L` is an obs-only wire (`o_i` or a gate in `G_obs c`).
       - `op = and`: at `w = BitVec.twoPow 64 a`, `w_a = true, w_m = false` → contradiction.
       - `op = xor`: `w_a ^^ w_m = L(w)` (`m ≠ a`).
         - *Subcase `L = o_i`*: evaluate on `seed64 r` ($r : \mathsf{Fin}\;64$). Each `w_k` ($k \in \{a, m\}$) equals `o_k` (if $k < 4$, by `low_lt4`), `o_4 ^^ true` (if $k = 4$, by `low_eq4`), or `decide (32 ≤ r)` (if $k \ge 5$). Thus `o_i ^^ w_a ^^ w_m = 0` on `seed64` gives a GF(2) linear relation of weight $\le 5 \le 6$ which is NONZERO in all cases with $a \ne m$:
           - $a, m \ge 5$: `mask = twoPow 64 i ≠ 0`;
           - one $\ge 5$, one $< 5$: `chi = true`;
           - one $= 4$, one $< 4$: `c1 = true`;
           - $a, m < 4$ ($a \ne m$): `mask = twoPow 64 i ^^^ twoPow 64 a ^^^ twoPow 64 m` has odd popcount ($1$ or $3$), so `mask ≠ 0`.
           Contradicts `hobs.lin_indep`!
         - *Subcase `L` is a gate in `G_obs c`*: then `g_obs ≥ 1`; combined with `g_mix ≥ 2` and `g ≤ 3`, this forces `g_obs = 1, g_mix = 2, g_const = 0, g_guess = 0`. Since `|S_mix| ≤ g_mix = 2` and `|S_obs| + 58 + |S_mix| = 64` with `|S_obs| ≤ 4`, we get `|S_obs| = 4`, so **`S_obs = {0, 1, 2, 3}`**, hence **$a \ge 4$ and $m \ge 4$** ($a \ne m$)! Since `g_obs = 1` and `g_const = 0`, `L = o_i op₀ o_j`:
           - `op₀ = xor`: if $i = j$, `w_a ^^ w_m = false`, contradicting `w = BitVec.twoPow 64 a`. If $i \ne j$, on `seed64`, `w_a ^^ w_m` is either `false` ($a, m \ge 5$, leaving `mask = twoPow i ^^^ twoPow j ≠ 0`) or `o_4 ^^ true ^^ decide (32 ≤ r)` (one $= 4$, one $\ge 5$, leaving `chi = true`); weight $\le 5 \le 6$, contradicting `hobs.lin_indep`!
           - `op₀ = and`: `o_i && o_j = w_a ^^ w_m` ($a, m \ge 4, a \ne m$). If $a, m \ge 5$, on `B0` ($r < 32$), `o_i && o_j = false`, contradicting `hobs.pair_and_not_zero_B0 i j`! If one of $a, m$ is $4$ and the other is $\ge 5$, on `B0[16..31]` (`BitVec.ofNat 64 (16 + r)` for $r < 16$), `w_a ^^ w_m = true`, forcing `o_i = true` on all of `B0[16..31]`, contradicting `hobs.not_one_B0_hi16 i`!
     - **Case B2 (`g_guess = 1`, forcing `g_const = 0, g_obs = 0, g_mix = 2`, hence `|S_mix| = 2`, `S_obs = {0,1,2,3}`, so `S_guess ⊆ {4..63}` and `S_mix ⊆ {4..63}`)**:
       Let `γ_g` be the unique gate in `G_guess c` and `r₀` the earliest gate in `G_mix c` (necessarily an output `c.outputs a = .gate r₀` with $a \ge 4$, since `|S_mix| = 2 = g_mix`).
       First characterize EVERY guess-only wire `v` (any `u_j` or `γ_g`):
       - If `γ_g` is NOT an output wire: all 58 outputs in `S_guess c` are direct guess wires, giving a bijection `u_j = w_{m(j)}`, and `γ_g = w_{m₁} op_g w_{m₂}` (`m₁, m₂ ∈ S_guess c ⊆ {4..63}`).
       - If `γ_g` IS an output wire `c.outputs k₀ = .gate γ_g` (`k₀ ∈ S_guess c`): the other 57 outputs in `S_guess c \ {k₀}` are 57 distinct guess wires, leaving a unique unmapped guess wire `u_{j₀}`. Because `digitBits rs : Fin (2^58) → (Fin 58 → Bool)` is bijective and the 58 outputs in `S_guess c` are surjective onto `{0,1}^58`, the map `u ↦ ((u_j)_{j ≠ j₀}, γ_g(u))` is a bijection on `{0,1}^58`! Thus for every fixing of `(u_j)_{j ≠ j₀}`, `γ_g(u)` must take both values `{false, true}` as `u_{j₀}` varies. Inspecting `γ_g = u_p op_g u_q` (`op_g ∈ {xor, and}`):
         - `op_g = and`: if `p ≠ j₀` and `q ≠ j₀` it ignores `u_{j₀}`; if `p = j₀, q ≠ j₀` (or vice versa) setting `u_q = false` forces `γ_g = false` for both values of `u_{j₀}`; hence `p = q = j₀`, so `γ_g = u_{j₀}` and `u_{j₀} = w_{k₀}`.
         - `op_g = xor`: if `p, q ≠ j₀` or `p = q = j₀`, it ignores `u_{j₀}`; hence WLOG `p = j₀, q ≠ j₀`, so `w_{k₀} = u_{j₀} ^^ w_{m_q}`, giving `u_{j₀} = w_{k₀} ^^ w_{m_q}` (`k₀, m_q ∈ S_guess c ⊆ {4..63}`).
       In ALL subcases, every guess-only wire `G` evaluates at `(obs w, g w)` to one of `w_m`, `w_{m₁} ^^ w_{m₂}`, or `w_{m₁} && w_{m₂}` with `m, m₁, m₂ ∈ S_guess c ⊆ {4..63}` (so $a \notin \{m, m_1, m_2\}$).
       Now `r₀` (earliest mixed gate, `g_const = g_obs = 0`) computes `o_i op G = w_a`:
       - `op = and`: at `w = BitVec.twoPow 64 a`, `w_a = true` while `w_k = false` for all $k \ne a$, so `G(w) = false` in all 3 forms → `true = false`, contradiction!
       - `op = xor`: `o_i(w) = w_a ^^ G(w)`. Restrict to `B0` (`BitVec.ofNat 64 r`, $r < 32$): every bit $w_k$ ($k \ge 5$) is `false` on `B0`, so `w_a` and each `w_m, w_{m₁}, w_{m₂}` is either `false` or `w_4` on `B0`; hence `w_a ^^ G(w)` on `B0` is either identically `false` (contradicting `hobs.not_zero_B0_16 i`) or identically `w_4` (contradicting `hobs.ne_w4_B0 i`)!
     - **Case B3 (`g_const = 0, g_obs = 0, g_guess = 0, g_mix = 3`, `|S_mix| = 2`, and gate `0` is NOT an output wire)**:
       Then `|S_obs| = 4`, so **`S_obs = {0, 1, 2, 3}`**, `S_guess ⊆ {4..63}`, `S_mix ⊆ {4..63}`, and every guess wire `u_j` equals `w_{m(j)}` (`m(j) ∈ S_guess c ⊆ {4..63}`). Gate `0` is mixed, so WLOG `γ_0 = o_{i₀} op₀ w_{m₀}` ($m_0 \ge 4$). Since `|S_mix| = 2` and gate `0` is not an output, gate `1` IS an output `c.outputs a = .gate 1` ($a \in S_{\mathrm{mix}} \subseteq \{4..63\}$, $a \ne m_0$).
       - If gate `1` does not read `γ_0`, or reads `γ_0` on both inputs (`γ_0 ^^ γ_0 = false`, `γ_0 && γ_0 = γ_0`), this reduces directly to Case B1 (`o_i op w_m = w_a`).
       - Otherwise WLOG gate `1` is `γ_0 op₁ X` with `X` either `w_{m₁}` (`m₁ ∈ S_guess c`, so $m_1 \ge 4, m_1 \ne a$) or `o_{i₁}`:
         1. `X = w_{m₁}, op₁ = and`: at `w = BitVec.twoPow 64 a`, `w_a = true, w_{m₁} = false` → contradiction.
         2. `X = w_{m₁}, op₁ = xor, op₀ = and`: `w_a ^^ w_{m₁} = o_{i₀} && w_{m₀}`. At `w = BitVec.twoPow 64 a`, since $a \notin \{m_0, m_1\}$, `w_a = true, w_{m₀} = w_{m₁} = false` → `true = false`, contradiction!
         3. `X = w_{m₁}, op₁ = xor, op₀ = xor`: `o_{i₀} = w_a ^^ w_{m₀} ^^ w_{m₁}`. Since $a, m_0, m_1 \ge 4$, on `B0` the RHS is `false` or `w_4`, contradicting `not_zero_B0_16` or `ne_w4_B0`.
         4. `X = o_{i₁}, op₁ = and`: `w_a = γ_0 && o_{i₁}`. On `B1[:16]`, $w_a = \mathsf{true}$ ($a \ge 4$), so `o_{i₁} = true` on all of `B1[:16]`, contradicting `hobs.not_one_B1_16 i₁`.
         5. `X = o_{i₁}, op₁ = xor, op₀ = xor`: `o_{i₀} ^^ o_{i₁} = w_a ^^ w_{m₀}` ($a, m_0 \ge 4, a \ne m_0$). If $i_0 = i_1$, `w_a = w_{m₀}` contradicts `w = BitVec.twoPow 64 a`. If $i_0 \ne i_1$, on `seed64`, `w_a ^^ w_{m₀}` is `false` ($a, m_0 \ge 5$) or `o_4 ^^ true ^^ decide (32 ≤ r)` (one $= 4$, one $\ge 5$), giving a nonzero GF(2) dependency of weight $\le 5 \le 6$, contradicting `hobs.lin_indep`.
         6. `X = o_{i₁}, op₁ = xor, op₀ = and`: `w_a = (o_{i₀} && w_{m₀}) ^^ o_{i₁}` ($a, m_0 \ge 4, a \ne m_0$).
            - If $m_0 \ge 5$: on `B0` ($r < 32$), `w_{m₀} = false`, so `o_{i₁} = w_a` (`false` or `w_4`) on `B0`, contradicting `not_zero_B0_16` or `ne_w4_B0`.
            - If $m_0 = 4$ (hence $a \ge 5$): on `B0[:16]` ($r < 16$), `w_4 = false` and `w_a = false`, so `o_{i₁} = false` on all of `B0[:16]`, contradicting `hobs.not_zero_B0_16 i₁`.

7. [s7] [LEMMA] mixed_regime_card57_impossible : For any `obs : u64 → u64` satisfying `DecObsProps obs`, `rs : List ℕ` with `0 < rs.prod` and `rs.prod ≤ 2 ^ 58`, and `c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size = 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `S_obs c = {0,1,2,3}`, `(S_guess c).card = 57`, `(S_mix c).card = 3`, `(G_mix c).card = 3`, `(G_const c).card = 0`, `(G_obs c).card = 0`, `(G_guess c).card = 0`, and `(digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false)`, we have `False`.

   *Full mathematical proof:* Fix a witness choice `g : u64 → Fin rs.prod`.
   - Since `G_const = G_obs = G_guess = ∅` and `|G_mix| = 3 = |S_mix|`, ALL 3 gates `0, 1, 2` are mixed outputs for three distinct bit indices $a, b, c \in \{4, \dots, 63\}$ (`c.outputs a = .gate 0`, `c.outputs b = .gate 1`, `c.outputs c = .gate 2`), and ALL 57 outputs in `S_guess c = {4..63} \ {a, b, c}` are direct guess input wires `u_j` ($j \in J := \mathsf{guessInIndices}\;c$, $|J| = 57$).
   - **Step 7.1 (All 3 gates must be `xor`)**: Take any gate `r ∈ {0, 1, 2}` outputting `w_x` ($x \in \{a, b, c\}$, so $x \ge 4$). It cannot be `const` (`r ∈ G_mix`). Suppose it is `and L R`. Because `wireUsesObs c (.gate r)` holds, at least one of `L, R` has `wireUsesObs`—hence is EITHER an obs input `o_i` OR an earlier gate `r' < r` (which outputs `w_y` for some $y \in \{a, b, c\} \setminus \{x\}$):
     - If `o_i`: on `B1[:16]`, $w_x = \mathsf{true}$ ($x \ge 4$), forcing `o_i = true` on all of `B1[:16]`, contradicting `hobs.not_one_B1_16 i`.
     - If `.gate r'` (`= w_y`, $y \ne x$): at `w = BitVec.twoPow 64 x`, `w_x = true, w_y = false` → `true = false`, contradiction!
     Hence gates `0, 1, 2` are all `xor` gates!
   - **Step 7.2 (Gates `0` and `1` each use an extra guess wire outside `J`)**:
     - Look at gate `0` (`c.outputs a = .gate 0`, $a \ge 4$): its inputs cannot be gates, and since `0 ∈ G_mix`, WLOG gate `0` is `o_{i₀} ^^ u_{α₀}`. Can `α₀ ∈ J`? If `α₀ ∈ J`, then `u_{α₀}(g w) = w_m` for some $m \in S_{\mathrm{guess}} \subseteq \{4..63\}$ ($m \ne a$), so `o_{i₀}(w) = w_a ^^ w_m` for all $w$; on `B0`, `w_a ^^ w_m` is `false` or `w_4`, contradicting `not_zero_B0_16` or `ne_w4_B0`! Therefore **`α₀ ∉ J`**, and for all $w : \mathrm{u64}$:
       $$u_{\alpha_0}(g(w)) = w_a \oplus o_{i_0}(w).$$
     - Look at gate `1` (`c.outputs b = .gate 1`, $b \ge 4, b \ne a$): its two inputs `L₁, R₁` lie in `{o_i} ∪ {u_j : j ∈ J} ∪ {u_α : α ∉ J} ∪ {.gate 0}`.
       - Can BOTH `L₁, R₁` be guess input wires? NO, then `¬wireUsesObs c (.gate 1)`, contradicting `1 ∈ G_mix`.
       - Can NEITHER `L₁, R₁` be an extra guess wire `u_α` ($\alpha \notin J$)? Check all pairings from `{o_i} ∪ {w_m : m ∈ S_guess} ∪ {w_a}`:
         - Both obs inputs (`o_i, o_j`): then `¬wireUsesGuess c (.gate 1)`, contradicting `1 ∈ G_mix`.
         - Both $w$-bits (`w_p, w_q` with $p, q \in S_{\mathrm{guess}} \cup \{a\}$, so $b \notin \{p, q\}$): at `w = BitVec.twoPow 64 b`, `w_b = true, w_p = w_q = false` → contradiction!
         - One obs input `o_i` and one $w$-bit `w_p` ($p \in S_{\mathrm{guess}} \cup \{a\} \subseteq \{4..63\}$, $p \ne b$): `o_i = w_b ^^ w_p`, so on `B0`, `o_i` is `false` or `w_4`, contradicting `not_zero_B0_16` or `ne_w4_B0`!
       - Therefore, WLOG `L₁ = u_{α₁}` with **`α₁ ∉ J`**, and `R₁ = Z₁` where `Z₁` is either an obs input `o_{i₁}` or `.gate 0` (`= w_a`)! (It cannot be `u_j` with `j ∈ J`, else `¬wireUsesObs c (.gate 1)`.) Thus for all $w : \mathrm{u64}$:
         $$u_{\alpha_1}(g(w)) = w_b \oplus Z_1(w), \qquad Z_1 \in \{o_{i_1}, w_a\}.$$
   - **Step 7.3 (Case split on the forcing hypothesis)**:
     - **Case A (`digitWidth rs ≤ 58`)**: Since `|J| = 57` and `α₀, α₁ ∈ Fin (digitWidth rs) \ J`, the complement `Finset.univ \ J` has card `digitWidth rs - 57 ≤ 1`, forcing **`α₀ = α₁`**! Eliminating `u_{α₀}(g w) = u_{α₁}(g w)` yields for all $w : \mathrm{u64}$:
       $$w_a \oplus o_{i_0}(w) = w_b \oplus Z_1(w).$$
       - If `Z₁ = w_a`: canceling `w_a` gives `o_{i₀}(w) = w_b` ($b \ge 4$) for all $w$, so on `B0`, `o_{i₀}` is `false` ($b \ge 5$) or `w_4` ($b = 4$), contradicting `not_zero_B0_16` or `ne_w4_B0`!
       - If `Z₁ = o_{i₁}`: `o_{i₀}(w) ^^ o_{i₁}(w) = w_a ^^ w_b` ($a, b \ge 4, a \ne b$). If $i_0 = i_1$, `w_a = w_b` contradicts `w = BitVec.twoPow 64 a`. If $i_0 \ne i_1$, on `seed64`, `w_a ^^ w_b` is `false` ($a, b \ge 5$, leaving `mask = twoPow i₀ ^^^ twoPow i₁ ≠ 0`) or `o_4 ^^ true ^^ decide (32 ≤ r)` (one $= 4$, one $\ge 5$, leaving `chi = true`); weight $\le 5 \le 6$, contradicting `hobs.lin_indep`!
     - **Case B (All-ones forcing holds)**: Take ANY $r : \mathsf{Fin}\;16$ and set $w = \mathsf{BitVec.allOnes}\;64 \oplus \mathsf{BitVec.ofNat}\;64\;r.\mathsf{val} \in B_1[:16]$. Because $S_{\mathrm{guess}} \subseteq \{4, \dots, 63\}$ and every bit $k \ge 4$ of $w$ is `true`, we have `digitBits rs (g w) j = w.getLsbD k = true` for EVERY $j \in J$! Since $\alpha_0 \notin J$, the forcing hypothesis yields `digitBits rs (g w) α₀ = false`! Substituting into gate 0's equation gives:
       $$(obs\;w).\mathsf{getLsbD}\;i_0 = w.\mathsf{getLsbD}\;a \oplus \mathsf{false} = \mathsf{true}$$
       (since $a \ge 4$, $w.\mathsf{getLsbD}\;a = \mathsf{true}$). This holds for ALL $r : \mathsf{Fin}\;16$, directly contradicting `hobs.not_one_B1_16 i₀`!

8. [s8] [ELEM] Combine `[s1]`–`[s7]` to discharge `¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)`.

   *Full mathematical proof:* Assume `DecorationSeedTheorem 1 0 3 (2 ^ 58)`, obtaining `N ≤ 2 ^ 58`, `R : GuessInversion (decorationObs 1 0) (Fin N)`, and `CircuitDecoder u64 u64 3 N R.reconstruct`.
   1. Rewrite via `[CITE] circuitDecoder_bitVec_iff` to `ConcreteUFast u64 3 N 64 R.reconstruct`, and apply `[s1]` (`concreteUFast_to_gf2Fast`) to obtain `rs : List ℕ`, `hrs : rs.prod = N`, and `c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size ≤ 3` and `∀ o g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs o g)) = R.reconstruct o (g.cast hrs)`.
   2. From `R.complete`, derive `CircuitInverts (decorationObs 1 0) rs c` (taking `g w := (R.witness w).cast hrs.symm`), and note `0 < rs.prod` (since `(R.witness 0).isLt` gives `0 < N = rs.prod`).
   3. Apply `[s4]` (`decorationSeed_empirical_props`) to get `hobs : DecObsProps (decorationObs 1 0)`.
   4. Apply `[s5]` (`obsOnly_gate_bounds`) to obtain injectivity, non-constancy, and the two-way split:
      - *Case `(S_guess c).card = 58`*: Since the guess-only output map `Fin rs.prod → (S_guess c → Bool)` is surjective (same 3-line argument from `CircuitInverts`), `2 ^ 58 ≤ rs.prod`; combined with `rs.prod = N ≤ 2 ^ 58`, we get `rs.prod = 2 ^ 58`. Apply `[s2]` (`digitBits_pow_two_bijective`) to get `digitWidth rs = 58 ∧ Bijective (digitBits rs)`, then apply `[s6]` (`mixed_regime_card58_impossible`) to derive `False`.
      - *Case `(S_guess c).card = 57`*: We have `c.size = 3` (since `g_mix = 3` and `c.size ≤ 3`), `S_obs = {0,1,2,3}`, `S_mix.card = 3`, `g_mix = 3`, `g_const = g_obs = g_guess = 0`. Because `g_guess = 0`, every `k ∈ S_guess c` maps injectively to a direct guess wire in `J := guessInIndices c`, so `J.card = 57` and `fun g => fun j : J => digitBits rs g j` is surjective onto `J → Bool` (given `f : J → Bool`, set `w_k = f (j k)` on `S_guess c` and `0` elsewhere; `CircuitInverts` produces `g` matching `f`). Apply `[s3]` (`digitBits_allOnes_forcing`) at `M = 57` to obtain the forcing disjunction, then apply `[s7]` (`mixed_regime_card57_impossible`) to derive `False`.

## 4. Supporting Evidence & Positive Test Cases

All numerical checks were computed with Python scripts (`scratch/verify_proof.py`, `scratch/test_matrix.py`, `scratch/check_all_empirical.py`, `scratch/gen_certificate_data.py`, `scratch/export_cert.py`) implementing `decorationSeed` identically to `Minecraft/Reference.lean` (cross-checked against `missMaskVal 1 0 = 0x3e00ec83` from `Minecraft/Decoration/Naive.lean`: exact bit-for-bit match across all 32 `hTab` entries).

### 4.1 Sample `obs64` Values & Low-5-Bit Verification
On `B0 = {0..31}` and `B1 = {0xffffffffffffffff ^ t : t < 32}` (first 8 entries of each):

| $r$ | $w = \mathsf{seed64}(r)$ | $o(w) = \mathsf{decorationSeed}(w, 1, 0)$ | $w \bmod 32$ | $o(w) \bmod 32$ | $(o \oplus w) \bmod 32$ |
|---:|---:|---:|---:|---:|---:|
| 0 | `0x0000000000000000` | `0xa2ca487ccbc22d70` | `0x00` | `0x10` | `0x10` |
| 1 | `0x0000000000000001` | `0x1a7acb25988f2031` | `0x01` | `0x11` | `0x10` |
| 2 | `0x0000000000000002` | `0xb9029ab86e03caf2` | `0x02` | `0x12` | `0x10` |
| 3 | `0x0000000000000003` | `0x3244ef938e0877d3` | `0x03` | `0x13` | `0x10` |
| 32 | `0xffffffffffffffff` | `0x86924210c0dd642f` | `0x1f` | `0x0f` | `0x10` |
| 33 | `0xfffffffffffffffe` | `0x8c9284be7f0acd2e` | `0x1e` | `0x0e` | `0x10` |
| 34 | `0xfffffffffffffffd` | `0x49a55a7fb6eba0cd` | `0x1d` | `0x0d` | `0x10` |
| 35 | `0xfffffffffffffffc` | `0x2ba9aa3029145aac` | `0x1c` | `0x0c` | `0x10` |

Every seed satisfies $(o(w) \oplus w) \bmod 32 = 16$, confirming `low_lt4` and `low_eq4`.

### 4.2 Exact Verification of All 10 `DecObsProps` Fields
- **GF(2) rank & nullspace of the $64 \times 66$ matrix $[o_0,\dots,o_{63}, \mathbf{1}, v_{\mathrm{hi}}]$ on $B_0 \cup B_1$:**
  - Rank = $64$, nullspace dimension = $2$.
  - Pivot submatrix (dropping columns $62$ and $65$) is invertible with explicit inverse `dualRows` (64 words printed in Section 3); verified `gf2_dot(D[j], M_cols[k]) == (j == k)` for all $4096$ pairs $(j, k)$.
  - The 3 nonzero nullspace vectors have exact Hamming weights:
    - $n_0$ (`u62 = 0x213b40f2cde1868a` + col 62): weight $28 + 1 = \mathbf{29}$;
    - $n_1$ (`u65 = 0xfdfbb20107d94f3c` + col 65): weight $36 + 1 = \mathbf{37}$;
    - $n_0 \oplus n_1$ (`u62 ^ u65 = 0xdcc0f2f3ca38c9b6` + cols 62, 65): weight $34 + 2 = \mathbf{36}$.
  - Thus the minimum nonzero linear dependency weight is **$29$** (far above the $\le 6$ needed).
- **Single-bit & pairwise nonlinear counts (0 failures out of all tested indices/pairs):**
  - `not_zero_B0_16`: $0/64$ failures.
  - `not_one_B1_16`: $0/64$ failures.
  - `not_one_B0_hi16`: $0/64$ failures.
  - `ne_w4_B0`: $0/64$ failures.
  - `pair_not_imp_hi`: $0/4096$ failures.
  - `pair_not_imp_w4`: $0/4096$ failures.
  - `pair_and_not_zero_B0`: $0/4096$ failures.
  *(As an extra sanity check, even over all $\binom{64}{4} = 635{,}376$ 4-tuples of obs bits, $0$ 4-tuples separate $B_0$ from $B_1$.)*

### 4.3 Exhaustive Small-Case Verification of `[s3]` (`digitBits_allOnes_forcing`)
Exhaustively tested over all lists `rs` of length $\le 4$ with `0 < rs.prod ≤ 2^(M+1)` and all $M$-element subsets `J` on which `digitBits rs` is surjective:

| $M$ | $2^{M+1}$ | Surjective `(rs, J)` tested | `digitWidth rs ≤ M + 1` | `digitWidth rs ≥ M + 2` & all-ones forced | Violations |
|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 15 | 15 | 0 | **0** |
| 1 | 4 | 70 | 70 | 0 | **0** |
| 2 | 8 | 225 | 225 | 0 | **0** |
| 3 | 16 | 629 | 589 | 40 | **0** |

Concrete nontrivial `|E| = 2` example ($M = 3$): `rs = [3, 5]`, $N = 15 \le 16$, `digitWidth [3, 5] = 2 + 3 = 5`, $J = \{0, 2, 3\}$ (bit 0 of radix 3 and bits 0, 1 of radix 5; surjects onto all $2^3 = 8$ triples). The unique $g \in \mathsf{Fin}\;15$ matching $J = (1,1,1)$ has digit pair $(d_0, d_1) = (1, 3)$, giving bit-vector `(1, 0, 1, 1, 0)`: BOTH extra bits $E = \{1, 4\}$ are forced to `0`!

## 5. Adversarial Refutation & Falsification Attempts

1. **Boundary chunk coordinates `(chunkX, chunkZ) = (0, 0)` and `(2, 0)`:**
   - For `(0, 0)`, `decorationSeed w 0 0 = w`, so 0 gates and $N = 1$ suffice!
   - For `(2, 0)` (both even), `exact_2adic_coord_partition` reveals 6 bits (`w_0..w_5`), with only bit 5 flipped (`mask = 32`), so 2 gates (`const true` + `xor` on bit 5) achieve $N = 2^{58}$!
   - *Why avoided:* Our proof uses `chunkX = 1, chunkZ = 0` strictly through `[s4]` (`DecObsProps`), where `mask = 16` reveals only 5 bits with bit 4 flipped (`low_eq4`) and bits $\ge 5$ are genuinely mixed by Xoroshiro128++ (`lin_indep` fails for `(2, 0)` because $o_5 \oplus w_5 = 1$, giving a weight-3 dependency on $B_0 \cup B_1$).

2. **Sharpness of capacity bound $N \le 2^{M+1}$ in `[s3]` (`digitBits_allOnes_forcing`):**
   - Tested `M = 2`, `rs = [2, 5]`, $N = 10 > 8 = 2^{2+1}$, `digitWidth = 1 + 3 = 4`, $J = \{1, 2\}$ (bits 0, 1 of radix 5). The vectors with $J = (1, 1)$ are `(0, 1, 1, 0)` and `(1, 1, 1, 0)`—extra bit `0` is NOT forced to `false`!
   - *Why avoided:* `[s3]` explicitly requires `rs.prod ≤ 2 ^ (M + 1)`; when `|E| ≥ 2`, the product inequality strictly forces $r_t < 2^{w_t}$ for every block with an extra bit.

3. **Degenerate radix lists (`N = 0`, `0 ∈ rs`, `1 ∈ rs`, `rs = []`):**
   - If `N = 0` or `0 ∈ rs`, `R.witness 0 : Fin 0` is immediately absurd, so `0 < rs.prod` holds before invoking `[s3]` or `[s5]`.
   - If `1 ∈ rs`, `Nat.clog 2 1 = 0`, so radix `1` contributes $0$ wires ($k_t = w_t = 0$) and factor $1 = 2^0$; both `[s2]` and `[s3]` hold seamlessly (verified in the $M = 0..3$ exhaustive table which includes all lists containing `1`).
   - If `rs = []`, `rs.prod = 1`, so `|S_guess| = 0` while `|S_obs| + |S_mix| ≤ 5 + 3 = 8 < 64`, immediately ruled out by `[s5]`.

4. **Fewer than 3 gates (`c.size ∈ {0, 1, 2}`):**
   - Checked all tuples `(g_const, g_obs, g_guess, g_mix)` with sum $\le 3$: `c.size = 0` gives $64 \le 4 + 58 + 0 = 62$; `c.size = 1` gives at most $4 + 58 + 1 = 63$; `c.size = 2` gives at most $63$ except `(0, 0, 0, 2)` which is explicitly handled in `[s6]` Case B1.

5. **Syntactically mixed / obs-only gates that are semantically degenerate (cancellations):**
   - Probed `o_i ^^ o_i` (semantically `0`), `(o_i && false) ^^ u_j` (semantically `u_j`), `(o_i ^^ w_m) ^^ o_i` (semantically `w_m`), `(o_i ^^ w_m) ^^ w_m` (semantically `o_i`), `(o_i && w_m) ^^ w_m` (`m_1 = m_0`), `(o_i && w_m) ^^ o_i` (`i_1 = i_0`), and helper guess gate `γ_g = w_{m₁} && w_{m₂}` in `[s6]` Case B2.
   - *Catch & fix during design:* Early drafts assumed in Case B2 (`g_guess = 1`) that `γ_g` had to be an output `xor` gate; adversarial probing caught that `γ_g` can be a helper `and` gate (`w_{m₁} && w_{m₂}`) when all 58 guess outputs are direct guess wires, AND caught that `o_i && o_j = w_4` on `B0` needed `not_one_B0_hi16` (since `w_4 = true` on `B0[16..31]`), AND caught that `o_l → o_i` on `B0` alone had one accidental pair `(23, 51)` which is eliminated when using `o_l ^^ v_hi → o_i` on `B0 ∪ B1` (0 pairs!). All three catches are fully built into `DecObsProps`, `[s5]`, and `[s6]`.

6. **Attempting to compute $w_0 = (o_0 \oplus o_1) \oplus u_1$ in `[s6]` Case B1:**
   - If $a, m \in \{0, 1, 2, 3\}$ and `L = o_a ^^ o_m`, then `L ^^ w_m = w_a` actually holds!
   - *Why avoided:* In Case B1, `L` can only be a gate in `G_obs c` when `g_obs = 1`, which forces `g_mix = 2`, hence `|S_mix| = 2`, `|S_obs| = 4`, so `S_obs = {0, 1, 2, 3}` and $a, m \ge 4$ automatically! When `|S_obs| = 3`, we must have `g_mix = 3` and `g_obs = 0`, so `L` can ONLY be a single obs input `o_i`, where `o_i ^^ w_a ^^ w_m = 0` ($a \ne m$) has odd weight $\ge 1$ even for $a, m < 4$!

7. **Private declarations in `Minecraft/Computability/Unranker.lean`:**
   - Verified by direct inspection that `concreteUFast_gf2Fast` and `LUTCircuit.exists_gf2` are `private` (missing `public` modifier), whereas `circuitDecoder_bitVec_iff`, `ConcreteUFast`, `Gf2Fast`, `lutCost`, `affineLUTCost`, and `Cslib.Circuits.Circuit.exists_simulationWithCost` are `public`. Hence `[s1]` is proposed as a `[LEMMA]` rather than a broken `[CITE]`.

## 6. Freshness & Anti-Recycling Audit
- This is the initial planning pass (Revision 1) of the root node `decoration_seed_3_2pow58_impossible` with 0 prior attempts, 0 retired subgoals, and 0 sibling nodes (confirmed via `state_manager_bin --action=get_accessible_nodes`).
- No subgoal recycles any failed subgoal, and no step cites any unproved node.
- All `[CITE]` references (`circuitDecoder_bitVec_iff`, `decorationSeed_xor_mask_setWidth`, `Cslib.Circuits.Circuit.exists_simulationWithCost`, `Cslib.Circuits.Program.trace_congr`, `gf2Dot_xor`, `gf2Dot_xor_right`, `gf2Dot_unit`, `gf2Dot_zero`, `gf2Dot_zero_right`) were verified as `public` directly in the repository and Cslib source files.

## 7. Open Risks
- **Kernel elaboration time in `[s4]` (`decorationSeed_empirical_props`)**: Proving `∀ r : Fin 64, decorationSeed (seed64 r) 1 0 = obsTable[r]` evaluates `decorationSeed` 64 times via `decide` (twice the 32 evaluations in `Minecraft/Decoration/Naive.lean`, which uses `set_option maxRecDepth 100000`). If 64 evaluations in a single theorem hit heartbeat/recursion limits, the prover for `[s4]` should split `obsTable_eq` into 2–4 small helper lemmas of 16 seeds each (or evaluate `obsTable` via `native_decide`? No—never use `native_decide`, it adds the `Lean.ofReduceBool` axiom! Keep pure kernel `decide` in chunks of 16 or 8 seeds, which easily compiles under default/moderate heartbeats!).
- **Lean `v4.37.0-rc2` `module` visibility in shared definitions**: Remember `AGENTS.md` notes that `private` definitions cannot appear in `public` signatures under `module`; any shared helper definitions (`seed64`, `DecObsProps`, `wireUsesObs`, `wireUsesGuess`, `G_const`, ..., `CircuitInverts`) introduced by the formalizer in the scaffold must be marked `public` (or `@[expose] public`) if used in public theorem signatures.
- **Dependent typing of `Program gf2Sig n g` in `[s5]`–`[s7]`**: Since `Program` is indexed by `g : ℕ`, inspecting gates for `g ≤ 3` is cleanest by case-splitting on `c.size` (`0, 1, 2, 3`) and destructing `c.program` (`Program.empty` / `Program.gate`) or using `Program.lines` and `Program.lines_eval` (already proved in `Cslib/Computability/Circuit/Program.lean`).
