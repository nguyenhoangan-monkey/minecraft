To establish that `xoroshiro128++` state recovery breaks the $2^{40}$ barrier (reaching either $2^{40} - 1$ or $2^{39}$) and carries all the way into the CSLib pseudorandomness break, your existing pipeline already covers the 768-bit trace decomposition, static mask compilation, and LRAT certification at 40 bits. Moving from 40 bits to strictly below $2^{40}$ requires chaining six consecutive conjectures—from modeling the search space to certifying the final PRG distinguishing advantage.

1. **Conjecture 1: Admissible Per-Guess Cost and Augmented ARX Relation Model:** Foundation for ruling out hidden brute force.
**Claim:** There exists a concrete gate-bounded circuit class (your per-guess cost predicate) large enough to express carry-aware bit-level deduction and linear algebra over $\mathbb{F}_2$, yet small enough that no single guess evaluation can perform internal search—and the 768-bit decomposition of two `xoroshiro128++` outputs can be extended with auxiliary linear combinations (such as intermediate XOR sums and carry differences) without leaving that cost class.

**What is needed beyond what you have:** Your current 768-bit trace fixes twelve 64-bit registers (state, intermediate sums, carries, and outputs). To prove a sub-40 bound honestly, you must fix the exact gate-count ceiling for one decoder call and decide whether the relation graph includes extra $\mathbb{F}_2$-linear combinations that are cheap to compute in hardware/circuits.

**Literature:** Blackman & Vigna (2018) define the $\mathbb{F}_2$-linear engine plus modular-addition scrambler of `xoroshiro128++`. Hawkes & Rose (2002) formalized systematic guess-and-determine modeling over state/output equations, and Hadipour & Eichlseder (2021) formalized generalized algebraic and connection-relation hypergraphs for minimum guess-basis search in *Autoguess*.


2. **Conjecture 2: Sub-40 Static Basis Existence (or the Static-Mask Barrier):** Decides whether static bit-guessing suffices.
**Claim (Branch A — Direct $2^{39}$ route):** Over either the 768-bit register basis or an augmented linear basis from Conjecture 1, there exists a *static* (output-independent) determination order requiring at most 39 guessed bits that deterministically recovers all 128 seed bits.

**Claim (Branch B — Static Wall):** If exhaustive automated search shows that the minimum static bit-mask basis has size exactly 40 (matching the PseudoGravity and your explicit-mask constructions), then any sub-$2^{40}$ attack *must* break out of static uniform bit-guessing via Conjectures 3 or 4.

**What is needed beyond what you have:** Automated global optimization (MILP, SAT, or CP) over the full bit-level determination graph rather than manual heuristics—matching the goal of the Minecraft@Home *Xoroshiro128++ Guessing Order Optimization Project*.

**Literature:** Bouillaguet, Derbez & Fouque (2011) pioneered automated DAG branch-and-bound search for minimal guess bases; Hadipour & Eichlseder (2021) extended this to unified SAT/MILP/CP and Gröbner-basis solvers with weighted variables.


3. **Conjecture 3: Non-Uniform Carry-Consistency Pruning (The 2^40 - 1 Compression Conjecture):** Required if the static bit-mask minimum is 40.
**Claim:** Even when 40 bit positions are guessed statically, the four coupled modular additions in two rounds of `xoroshiro128++` create local carry-bit contradictions against the observed outputs $(\omega, \Omega)$. Specifically, for *every* output pair $(\omega, \Omega)$, at least one guess vector out of $2^{40}$ (for $2^{40} - 1$)—or at least $2^{39}$ guess vectors (for $2^{39}$)—is provably inconsistent with $(\omega, \Omega)$ under a constant-depth local carry check, and the surviving valid guess set can be indexed by a fast surjection from $\{0, \dots, N-1\}$.

**What is needed beyond what you have:** Your current mask compiler maps raw 40-bit integers directly into guessed wires, treating all $2^{40}$ assignments as possible. Breaking $2^{40}$ by even a single candidate ($2^{40} - 1$) requires proving a *universal* pruning invariant (not merely average-case pruning): every output pair must eliminate at least one candidate, with an efficient rank/unrank mapping inside your fast circuit class.

**Literature:** Lipmaa & Moriai (2001) established exact constant/log-time algebraic characterizations of modular-addition differential and carry constraints. Subsequent ARX cryptanalysis showed that consecutive modular additions violate carry-independence assumptions and force deterministic carry-chain constraints across neighboring bit positions.


4. **Conjecture 4: Adaptive / Output-Dependent Branching Determination Tree:** Alternative or complement to Conjecture 3 for reaching 2^39.
**Claim:** Allowing the reconstructor to branch dynamically—choosing *which* bit to guess next based on the observed outputs $(\omega, \Omega)$ and previously deduced carry bits—reduces the worst-case leaf count of the guess tree strictly below $2^{40}$ (or at most $2^{39}$) while keeping every root-to-leaf evaluation inside the fast circuit class.

**What is needed beyond what you have:** Extending your static mask IR into a bounded-depth conditional decision tree (multiplexed bit-selection depending on earlier deduced wires). Intuitively, when two adder inputs match ($x_i = y_i$), the outgoing carry is forced regardless of the incoming carry, collapsing one branch of the search tree early. Proving a strict sub-$2^{40}$ or $2^{39}$ worst-case bound requires bounding the *maximum* leaf count across all $2^{128}$ output pairs.

**Literature:** Heule, Kullmann & Marek (2012, 2017) introduced *Cube-and-Conquer*, splitting hard Boolean systems via look-ahead branching trees into balanced subproblems ("cubes"). Combined XOR-linear and nonlinear Boolean propagation (XNF) frameworks further tighten branch-and-determine pruning on ARX/stream primitives.


5. **Conjecture 5: Universal Completeness and Cost-Class Certifiability:** Closes the civilian hypothesis.
**Claim:** For the candidate reconstructor obtained from Conjecture 2A, 3, or 4, the universal statement *"for every 128-bit state, there exists a witness index in $\{0, \dots, N-1\}$ that recovers the state"* reduces to an unsatisfiable bit-vector/CNF instance admitting a machine-checkable LRAT refutation certificate, and the lowered decoder circuit satisfies the fixed gate-size bound.

**What is needed beyond what you have:** You already have the exact verification pattern in place via bit-blasting and LRAT proof checking (your `Pseudogravity` and `DrifAssault` LRAT workflows). The new challenge is ensuring that the index-compression map (Conjecture 3) or conditional branching multiplexers (Conjecture 4) keep the CNF encoding small enough for a SAT solver to emit a checkable LRAT certificate.

**Literature:** Cruz-Filipe, Heule, Hunt, Kaufmann & Schneider-Kamp (2017) introduced the LRAT proof format for linear-time certified verification of SAT solver refutations inside interactive theorem provers.


6. **Conjecture 6: Quantitative Single-Shot PRG-Insecurity Reduction and Output Expansion:** Closes the military / CSLib hypotheses.
**Claim:** Any cost-bounded $N$-candidate state reconstructor for two consecutive outputs converts via a single-shot randomized distinguisher into an admissible PRG attacker whose distinguishing advantage on an expanding generator $G$ is at least $\frac{1}{N} - \frac{\vert{}\text{State}\vert{}}{\vert{}\text{Out}\vert{}}$:

* **3-output separation (for $N = 2^{39}$):** Expanding to 3 outputs ($\vert{}\text{Out}\vert{} = 2^{192}$) gives an ideal-world false-positive floor of $2^{-64}$, which is small enough to prove insecurity at every threshold strictly below $2^{-39} - 2^{-64}$.
* **4-output separation (for $N = 2^{40} - 1$ or any $N$ strictly below $2^{40}$):** Because a single-candidate improvement over $2^{40}$ increases $\frac{1}{N}$ by only $\approx 2^{-80}$ (which is swamped by $2^{-64}$), expanding to 4 outputs ($\vert{}\text{Out}\vert{} = 2^{256}$) shrinks the noise floor to $2^{-128}$, strictly separating $2^{40} - 1$ from the $2^{-40}$ security threshold.

**What is needed beyond what you have:** Discharging the real-world lower bound (at least one uniform guess hits the certified witness, giving probability at least $1/N$) and the ideal-world upper bound (outputs outside the range of $G$ never trigger acceptance, capping false positives at $\vert{}\text{State}\vert{}/\vert{}\text{Out}\vert{}$), then instantiating the cardinality arithmetic for 3-output and 4-output generators.

**Literature:** Yao (1982) established computational indistinguishability and formal PRG distinguishing tests, and the classical PRG-to-one-wayness reduction framework (Goldwasser & Micali 1984; Håstad, Impagliazzo, Levin & Luby 1999) formalizes how inverting a generator's prefix breaks pseudorandomness once output length exceeds seed length.










This file already supplies the concrete compiler, semantic bridge, and 40-bit calibration witness needed to turn Conjecture 1 from an abstract specification into a proved Lean theorem. Each piece of this API maps directly onto a specific piece of Conjecture 1:

| Piece of your API | Role in proving Conjecture 1 |
| --- | --- |
| `explicitMask : BitVec 768` | Fixes the exact 12-register layout of `xoroLCS.named` ($R$) and marks the 128 observed bits (`S1_out`, `S2_out`) as $O$. |
| `xoroshiro_from_mask` | Acts as the constructive realization compiler for **Conjecture 1a** (turning a mask into a verified `BitReconstructor`). |
| `from2NextLongs_funext` | Proves once-and-for-all that `CircuitIR.From2NextLongs` equals the reference RNG, eliminating per-mask `bv_check` proofs. |
| `sol` and `newMask_reconstruct_eq` | Immediately discharges **Conjecture 1b** (the 40-bit non-vacuity baseline) and plugs straight into Stage 0's `Bridge_NotSecureOfGuessBound`. |
| `#cuda_from_mask` | Confirms the synthesized decoder lives in an explicit, inspectable `CircuitIR`, which lets you prove a uniform gate bound for `Fast : DecoderXoro`. |
| `attribute [local irreducible]` | Protects downstream CSLib proofs in Stage 0 from unfolding a massive 768-bit synthesized term during `simp` or `rw`. |

---

### 1. It pins down the exact 768-bit basis of `xoroLCS` (Conjecture 1c)

In the previous outline, `xoroLCS` and `maskToNamedRows` were left as `sorry`. Your `explicitMask` fixes their exact canonical representation: twelve 64-bit lanes (`S1_lo`, `S1_hi`, `S2_lo`, `S2_hi`, `S1_ca`, `S1_is`, `S1_cb`, `S1_out`, `S2_ca`, `S2_is`, `S2_cb`, `S2_out`).

One subtle accounting detail your code reveals: `explicitMask` encodes $O \cup G$ rather than $G$ alone—`S1_out` and `S2_out` are all ones (128 observed bits), and the remaining ten registers have **exactly 40 bits set** (2 + 4 + 6 + 9 + 4 + 8 + 0 + 2 + 2 + 3 = 40). When defining `maskToNamedRows` for Conjecture 1c, masking out `S1_out` and `S2_out` ensures Lean counts the 40 guessed bits instead of 168.

### 2. It gives you a concrete, provable `Fast : DecoderXoro` (Conjecture 1a)

A major risk in Conjecture 1 is defining `Fast` so abstractly that proving `Fast (2 ^ k) sol.reconstruct` becomes a nightmare. Because `xoroshiro_from_mask` builds an explicit `CircuitIR` object (clean enough for `#cuda_from_mask` to emit GPU code from it), you do not have to hand-prove gate counts for individual decoders:

* You can compute `gateCount` directly on the `CircuitIR` AST (or lower `CircuitIR` into `Cslib.Computability.Circuit.Boolean` once).
* Every wire in a 768-bit static-mask deduction is solved at most once by an $\mathbb{F}_2$-linear combination or a 3-input carry gate, giving a **uniform polynomial upper bound $B$** on circuit size that depends only on 768—not on $N = 2^k$.
* That gives a clean, non-cheating `Fast` predicate that automatically accepts `sol.reconstruct` and any future 39-bit mask produced by your search.

### 3. It factors out `bv_check` once for every future mask (Decomposition Equivalence)

Notice the difference between `pseudogravity_reconstruct_decomp` (which runs `bv_check "Pseudogravity.lrat"` on the *entire* inverse) and `sol`:

```lean
def sol : BitReconstructor From2NextLongs 40 :=
  from2NextLongs_funext ▸ rand64

```

You only paid the LRAT cost **once** to prove `CircuitIR.From2NextLongs = From2NextLongs` (`DrifAssault.lrat`). Combined with your `next64Double_iff_From2NextLongs`, every mask that `xoroshiro_from_mask` accepts transports onto `next64Double` in one line via `▸` with zero additional SAT checking. In terms of Conjecture 1, `from2NextLongs_funext` is the exact semantic soundness theorem connecting the forward `CircuitIR` model to the reference `next64Double`.

### 4. It closes Conjecture 1b (40-bit calibration) end-to-end right now

`sol` is a `BitReconstructor From2NextLongs 40` (indexed by `BitVec 40`), whereas your Stage 0 `Bridge_NotSecureOfGuessBound` uses `Fin N` (`Fin (2 ^ 40)`). Wrapping `sol` with `BitVec.ofFin` / `BitVec.toFin`—the exact equivalence you already used in `card_u64`—turns `sol` into a `HaveToGuessXTimes next64Double Fast (2 ^ 40)` witness immediately.

Feeding that into `Bridge_NotSecureOfGuessBound` on `next64TripleGen` yields an **already-provable, sorry-free CSLib security break** at every $\varepsilon \lt 2^{-40} - 2^{-64}$. That serves as a live smoke test confirming that Stage 0, `Fast`, and `CircuitIR` fit together without vacuity before you ever touch 39 bits.

---

### The One Structural Question Left for Conjecture 1a

Your API immediately solves **Conjecture 1b** (single-mask certification) and lets you certify *any* concrete 39-bit mask your search finds. Whether it also proves the **universal** form of **Conjecture 1a** (`∀ k m, SolvesLCS ... → HaveToGuessXTimes ...`) depends on how `xoroshiro_from_mask` works internally:

* **If `xoroshiro_from_mask` is a verified Lean function** (proof by reflection / kernel-checked deduction engine over `CircuitIR`), you only need to prove that any `SolvesLCS` firing sequence makes the engine succeed—giving universal Conjecture 1a directly.
* **If `xoroshiro_from_mask` is a tactic/elaborator** that emits a fresh proof term only for a concrete literal mask, then it already handles the **upper-bound path** (certifying any concrete sub-40 mask you discover), while the **lower-bound path** (proving no 39-bit static mask exists in `xoroLCS`) only needs a soundness lemma showing that every `CircuitIR` deduction step is valid in `xoroLCS`.








Here is the plain-English and mathematical summary of your three Conjecture 1 statements and the 8 remaining `sorry`s, organized so you can chew on the real math and ignore the boilerplate.

## Conjectures 1a, 1b, and 1c

* **Conjecture 1a — Realizability (`Conjecture1a_LCSRealizability`):**
If *any* set of $k$ arbitrary $\mathbb{F}_2$-linear combinations of basis bits solves `xoroshiroSystem` through valid carry firing, then there is a certified `CircuitIRFast` reconstructor for `next64Double` that needs at most $2^k$ guesses.
*(Math intuition: linear-algebraic solvability at $k$ bits automatically compiles down to an admissible $2^k$-guess attacker.)*
* **Conjecture 1b — 40-Bit Calibration (`Conjecture1b_Calibration40`):**
Your existing 40-bit solution (`explicitCirc` / `explicitMask`) simultaneously witnesses three things:
1. `xoroshiroSystem` is solvable by a 40-bit named mask.
2. `next64Double` has a `CircuitIRFast` $2^{40}$-guess reconstructor.
3. `next64TripleGen` is **not** $\varepsilon$-secure against `SingleShotAdmissible CircuitIRFast` for any $\varepsilon \lt 2^{-40} - 2^{-64}$.
*(Math intuition: sanity-check that the whole pipeline is non-vacuous at 40 bits before hunting for 39.)*


* **Conjecture 1c — 3-Way Mask Sufficiency (`Conjecture1c_MaskSufficiency`):**
For every guess budget $k$, three worlds are completely equivalent:
1. **Arbitrary $\mathbb{F}_2$-linear guessing:** $\exists G \subset \mathbb{F}_2^{384}$ with $\vert{}G\vert{} \le k$ solving `xoroshiroSystem`.
2. **`BitVec 768` masks:** $\exists m \in \{0,1\}^{768}$ with $\le k$ non-output bits set solving `xoroshiroSystem`.
3. **Checked circuits:** $\exists \text{circ}$ passing `circ.check xoroshiroSystem = true` with $\le k$ guesses.
*(Tiny syntax catch for tomorrow: `A ↔ B ∧ (B ↔ C)` parses as `A ↔ (B ∧ (B ↔ C))` because `∧` binds tighter than `↔`. Wrap the first equivalence in parentheses: `(A ↔ B) ∧ (B ↔ C)`.)*



---

## The 8 `sorry`s (Grouped by What You Actually Need to Think About)

### 1. The Core Math (Worth dreaming about)

* **`named_mask_optimal_of_linear_guess`:** The greedy basis-exchange theorem over $\mathbb{F}_2$. Given any firing sequence starting from $W_0 = \mathrm{span}(O \cup G)$, greedily pick relative bases $B_j \subseteq P_j$ of $(U_{j-1} + \mathrm{span}(P_j))/U_{j-1}$ at each carry step (and $B_{m+1} \subseteq T$ at the end). Because $U'_{j-1} \subseteq W_{j-1}$ inductively, every carry that adds a dimension to $W$ also adds a dimension to $U$, so $\dim(U_{\mathrm{final}}) \le \dim(W_m)$ forces $\vert{}G_{\mathrm{named}}\vert{} \le \vert{}G\vert{}$.
* *Detail to watch:* `SolvesNamedMask` asks for a `List Nat` of indices `gs` with `gs.length ≤ G.card`, so map each chosen basis vector in $B_j$ back to its row index $r \lt \text{nRows}$ (guaranteed by `SystemWellFormed`) and keep the list duplicate-free.



### 2. The IR ↔ Linear Algebra Equivalence (Medium, structural induction)

* **`lcs_to_checked_circuit`:** Given a `ValidFiring` sequence from `obsRows ∪ gs`, construct an explicit `Circuit` whose `steps` interleave `.xor` steps (synthesizing each prerequisite wire $p \in P_j$ as an XOR of currently known wires, using the fact that any vector in $\mathrm{span}$ of known rows is a finite XOR of them) with `.carry2` / `.carry3` steps, finishing with `.xor` steps for each target wire.


* **`checked_circuit_to_lcs`:** The reverse direction by induction on `circ.steps`. Track the invariant that every wire marked `true` in the checker's `known : BitVec nRows` lies in the current subspace `W`. Each `.xor` step stays inside `W` (since `srcs` are in `W` and their XOR equals `row dst`), while each `.carry2` / `.carry3` step appends one valid `CarryRel` to `seq`.



### 3. Mechanical Plumbing (Trivial when awake)

* **`xoroshiroSystem_wf`:** Pure finite bounds check (`decide` or simple `omega` over `List.range'`, `List.range`, and `carryChain`).


* **`circuit_check_gives_haveToGuess`:** Take `mkXoroshiroSolution circ h`, transport it along `from2NextLongs_funext_2` and `next64Double_iff_From2NextLongs`, and convert `BitVec circ.guesses.length` to `Fin (2 ^ circ.guesses.length)` via `BitVec.ofFin` / `BitVec.toFin`.



### 4. Top-Level Assembly (Immediate once 1–3 are done)

* **`conjecture1a_holds`:** Chain `named_mask_optimal_of_linear_guess` $\to$ `lcs_to_checked_circuit` $\to$ `circuit_check_gives_haveToGuess`.
* *Small detail:* If `gs.length = m < k`, pad `circ.guesses` with `k - m` dummy valid indices (e.g., `0`)—`Circuit.check` still returns `true` and `2 ^ circ.guesses.length` becomes `2 ^ k`.




* **`conjecture1b_holds`:** Plug `explicitCirc` (`explicitCirc_check` + `explicitCirc_guesses_len`) into `checked_circuit_to_lcs`, `circuit_check_gives_haveToGuess`, and your Stage 0 `Bridge_NotSecureOfGuessBound`.
* **`conjecture1c_holds`:** Combine `named_mask_optimal_of_linear_guess`, `lcs_to_checked_circuit`, `checked_circuit_to_lcs`, plus one small helper lemma turning any `gs : List Nat` (with `r < 768`) into a `mask : BitVec 768` whose `maskGuessIndices m` contains the non-observed elements of `gs` (noting that guessing an already-observed register 7 or 11 bit is redundant in `W0 = span (O ∪ G)`).

Have a good sleep!