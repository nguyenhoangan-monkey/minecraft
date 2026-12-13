Because `Definition.lean` already closes the entire CSlib PRG reduction (`Bridge_2pow39`, `Bridge_Sub2pow40`, `Bridge_2pow40_sub1`) and `Conjecture1c_MaskSufficiency` eliminates linear basis augmentation, your original six-conjecture roadmap collapses into a much shorter critical path. Everything between your verified 40-bit circuit (`explicitSol`) and the Grand Conjecture now funnels through a single object: constructing a fast `VerifiedUnranker`.

## Dependency Map to the Grand Conjecture

```text
[DONE] Definition.lean                         [DONE] Model.lean + Conj 1a(NoPrune), 1c
  Bridge_NotSecureOfGuessBound                   explicitCirc (40-bit), explicitSol
  Bridge_2pow39 / Bridge_Sub2pow40               SolvesLCS ↔ Mask ↔ Circuit
                 │                                              │
                 └──────────────────────┬───────────────────────┘
                                        ▼
                       ┌────────────────────────────────┐
                       │ STAGE 1: Conj 1a, 1b, 1d       │  (pure wiring, closes 3 sorrys)
                       │  Hooks VerifiedUnranker →      │
                       │  Civilian + CSlib Military     │
                       └────────────────┬───────────────┘
                                        │
        ┌───────────────────────────────┴───────────────────────────────┐
        ▼ (CRITICAL PATH)                                               ▼ (OPTIONAL / PARALLEL)
┌──────────────────────────────────┐                           ┌──────────────────────────────┐
│ STAGE 2: Concrete Cost Model     │                           │ STAGE 2B: The Static Wall    │
│  Define ConcreteUFast (gates/LUT)│                           │  ¬ SolvesNamedMask sys 39    │
│  Prove AllowsRawUnrank           │                           │  (via Conj 1c: no 39-bit     │
└───────────────┬──────────────────┘                           │   linear/carry basis exists) │
                ▼                                              └──────────────────────────────┘
┌──────────────────────────────────┐
│ STAGE 3: Tetrahedron Soundness   │
│  Full/half adder ∈ K={000,001,   │
│  010,100} & projected {00,01,10} │
│  Prove witness_valid via GF(2)   │
└───────────────┬──────────────────┘
                ▼
┌──────────────────────────────────┐
│ STAGE 4: Worst-Case Volume &     │
│          Fast Unranker           │
│  ∀ out, |valid out| ≤ N (< 2^40) │
│  Build unrank + prove surj &     │
│  ConcreteUFast N k unrank        │
└───────────────┬──────────────────┘
                ▼
┌──────────────────────────────────────────────────────────────────────┐
│ STAGE 5: THE GRAND CONJECTURE (Zero-Assumption Theorems)             │
│  • Milestone A (N < 2^40): Hypothesis_Sub2pow40 → Next64Twice_2^40-1 │
│  • Milestone B (N = 2^39): Hypothesis_2pow39    → Next64Twice_2^39   │
│  • Stretch     (N ≤ 2^36): Tighter CSlib advantage on next64Triple   │
└──────────────────────────────────────────────────────────────────────┘

```

## Milestone Tracker

| Stage | Lean Target / Conjecture | Role in Pipeline | Status |
| --- | --- | --- | --- |
| **0 (Bridge)** | `Bridge_2pow39`, `Bridge_Sub2pow40`, `Bridge_2pow40_sub1` | Converts any civilian guess bound into CSlib `¬ G.Secure` on 3 or 4 outputs (original Conjecture 6) | **Done** |
| **0 (Model)** | `explicitSol`, `Conjecture1a_NoPrune`, `Conjecture1c` | Verifies 40-bit baseline and proves $\mathbb{F}_2$-linear augmentation adds no power over 768-bit masks | **Done** |
| **1 (Hooks)** | `Conjecture1a`, `Conjecture1b`, `Conjecture1d` | Connects `ast` $\subseteq$ `PrunedCircuitIRFast`, calibrates at $2^{40}$, and exposes the `VerifiedUnranker` hook | **3 `sorry`s** |
| **2 (Anti-Cheat)** | `ConcreteUFast` + `AllowsRawUnrank ConcreteUFast` | Instantiates `UFast` with a concrete bounded-gate / affine + LUT class so no search can be smuggled | **Open** |
| **2B (Wall)** | `¬ SolvesNamedMask xoroshiroSystem 39` | Proves pruning is *necessary* (not needed to prove the Grand Conjecture, only to justify why masks stop at 40) | **Parallel** |
| **3 (Geometry)** | `TetrahedronValid` + `witness_valid` | Proves every real seed trace satisfies selected full-adder tetrahedron / triangle constraints in `span(obs ∪ G)` | **Open** |
| **4 (Unranker)** | `VerifiedUnranker sol.witness N` + `ConcreteUFast N k unrank` | Proves worst-case surviving volume $\le N$ across all `out : Out2` and builds a fast surjection `Fin N → BitVec k` | **Open** |
| **5 (Grand)** | `Hypothesis_2pow39` $\wedge$ `Next64Twice_2pow39` (and `Sub2pow40` / `2pow40_sub1`) | Concrete, assumption-free civilian + military PRG breaks for `xoroshiro128++` | **Final Goal**

 |

## Detailed Breakdown of Each Remaining Stage

### Stage 1: Finish the Conjecture 1 Hooks (and One Small Generalization)

All three `sorry`s in your current Conjecture 1 file drop directly from `Bridge_NotSecureOfGuessBound`, `Bridge_2pow39`, `explicitCirc`, and an inclusion lemma `ast ⊆ PrunedCircuitIRFast UFast`. One small tweak now will save refactoring later: generalize `Conjecture1d_PrunedSub40Hook` into a master hook parameterized by arbitrary `(N k : Nat)` and any verified `k`-bit circuit `circ` (not just `explicitSol` at `k = 40` and `N = 2^39`). That single theorem immediately handles three cases:

* **Incremental milestone ($N = 2^{40} - 1$ or any $N < 2^{40}$):** Feeds straight into `Bridge_Sub2pow40` to prove `Next64Twice_2pow40_sub1 next64QuadrupleGen` as soon as you eliminate even a single candidate per output pair.
* **Primary target ($N = 2^{39}$):** Feeds straight into `Bridge_2pow39` to prove `Next64Twice_2pow39 next64TripleGen`.
* **Mask flexibility ($k \ge 40$):** If a 41-bit mask exposes cleaner independent tetrahedra whose pruned volume drops below $2^{39}$ (say $2^{37}$), `PrunedCircuitIRFast` already existentially quantifies over `k` and `circ`, so it plugs in with zero extra machinery.



### Stage 2: Conjecture 2 — Concrete Anti-Cheat Class (`ConcreteUFast`)

Right now `UFast : UnrankerClass` is an abstract parameter. If the Grand Conjecture leaves `UFast` universally quantified with `AllowsRawUnrank UFast`, you can never exhibit an actual `UFast (2^39) 40 U.unrank` without instantiating `UFast` (since a malicious `UFast` could accept *only* the raw identity map). Define a concrete `ConcreteUFast`—for example, straight-line Boolean circuits (or `GF(2)`-affine maps plus bounded constant LUTs) with a fixed explicit gate-count ceiling $C$ (say $C \le 10^4$)—and prove:

* `AllowsRawUnrank ConcreteUFast`: the identity `BitVec.ofFin` uses 0 gates.
* `ConcreteUFast` is strong enough to run your tetrahedron unranker (fixed $k \times k$ $\mathbb{F}_2$-matrix multiplication, output-dependent XOR shift, and a small constant LUT) while obviously incapable of brute-forcing even a small search space.



### Stage 2B (Parallel Branch): The 39-Bit Static Wall

If you also want to formally justify *why* selective pruning is required, this sits completely off the critical path:

* **Target:** `¬ SolvesNamedMask xoroshiroSystem 39` (certified externally by a SAT/MILP/CP unsat proof over the 768-bit carry hypergraph, imported via LRAT or DRAT).
* **Payoff:** Combined with your already-proved `Conjecture1c_MaskSufficiency`, this yields `∀ G, G.card ≤ 39 → ¬ SolvesLCS xoroshiroSystem G`—proving no arbitrary $\mathbb{F}_2$-linear basis of size $\le 39$ can solve the carry system without nonlinear pruning.



### Stage 3: Conjecture 3 — Boolean Tetrahedron Soundness (`witness_valid`)

This replaces the heavy SAT/LRAT completeness step from the original Conjecture 5 with pure linear algebra plus a tiny truth table. For any full adder (`carry3 dst a b cin`) or half adder (`carry2 dst a b`, taking `cin = 0`), define its shifted triple $u = (a \oplus \mathrm{dst},\; b \oplus \mathrm{dst},\; c_{\mathrm{in}} \oplus \mathrm{dst})$.

* **Local algebraic lemma (8 cases by `decide`):** Every valid adder assignment satisfies $u \in K = \{000, 001, 010, 100\}$, and every 2-coordinate projection satisfies $(u_i, u_j) \in \{00, 01, 10\}$.
* **Linear-algebra certificate (by `native_decide`):** Exhibit explicit linear combinations of `obsRows` and the $k$ guessed rows of `circ` whose XORs in $\mathbb{F}_2^{384}$ equal the chosen $u$-coordinates.
* **Soundness theorem:** Because `sol.witness s` records the true wire values of the seed `s` trace, `witness_valid : ∀ s, valid (Xoroshiro s) (sol.witness s)` follows purely by linearity and the 8-case lemma.



### Stage 4: Conjecture 4 — Worst-Case Volume Bound & Fast Unranker (`unrank_surj`)

Once `valid : Out2 → BitVec k → Prop` is defined by a small set of tetrahedra or projected triangles:

* **Uniform / independent case (easiest to formalize):** Find either **1 full tetrahedron** (3 linearly independent rows $\implies$ factor $1/2$, exact size $2^{39}$), **1 projected triangle** (2 linearly independent rows $\implies$ factor $3/4$, giving $3 \cdot 2^{38} < 2^{40}$ and immediately winning `Hypothesis_Sub2pow40` + `Next64Twice_2pow40_sub1`), or **3 linearly independent projected triangles** (6 linearly independent rows $\implies$ factor $27/64 < 1/2$, winning `Hypothesis_2pow39` + `Next64Twice_2pow39`). Because the constraint rows are linearly independent, the valid count is *identical* for every `out : Out2`.
* **Coupled / interconnected cluster case (needed only if independent constraints fall short of $2^{39}$, or to push toward $2^{36}$):** Compute the exact slice cardinality for every possible syndrome vector $b(\mathrm{out})$ of the small cluster (say $d \le 12$ bits) via `decide`/`native_decide`, prove the *maximum* slice size is $\le M$, and tabulate a tiny syndrome-indexed LUT for `unrank`.
* **Package the struct:** Combine Stages 3 and 4 into `def tetraUnranker : VerifiedUnranker sol.witness N` and prove `ConcreteUFast N k tetraUnranker.unrank`.



### Stage 5: The Grand Conjecture (Final Assembly)

Applying Stage 1's hook to `ConcreteUFast` (Stage 2) and `tetraUnranker` (Stage 4) discharges every assumption and produces the final theorem pair:

* **First Grand Milestone (1 projected triangle alone suffices, $N = 3 \cdot 2^{38} < 2^{40}$):**
```lean
theorem grand_sub2pow40 :
    Hypothesis_Sub2pow40 next64Double (PrunedCircuitIRFast ConcreteUFast) ∧
    Next64Twice_2pow40_sub1 next64QuadrupleGen (PrunedCircuitIRFast ConcreteUFast)

```


* **Main Grand Conjecture (1 full tetrahedron or 3 triangles, $N = 2^{39}$):**
```lean
theorem grand_2pow39 :
    Hypothesis_2pow39 next64Double (PrunedCircuitIRFast ConcreteUFast) ∧
    Next64Twice_2pow39 next64TripleGen (PrunedCircuitIRFast ConcreteUFast)

```


* **Bonus ($N \approx 2^{36}$ via interconnected tetrahedra):** Plugging any smaller certified $N$ straight into `Bridge_NotSecureOfGuessBound` on `next64TripleGen` raises the proven CSlib distinguishing advantage from $2^{-39} - 2^{-64}$ all the way toward $2^{-36} - 2^{-64}$ without changing a single line of `Definition.lean`.



Would you like to design the exact Lean definition for `ConcreteUFast` next, or first write out the Lean proof template for closing the three `sorry`s in `Conjecture1a`/`1b`/`1d`?