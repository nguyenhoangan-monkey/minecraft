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





