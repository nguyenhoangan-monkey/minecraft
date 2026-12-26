# Blueprint: decoration_seed_1_1_3_2pow58_impossible
Revision: 1

## 1. Statement
We must prove:
$$\neg\,\mathrm{DecorationSeedTheorem}\ 1\ 1\ 3\ (2^{58}).$$
Unpacking `Minecraft/Decoration/Definition.lean` and `Minecraft/Computability/Unranker.lean`, this asserts that there is no $N \le 2^{58}$ and no `CircuitDecoder u64 u64 3` (equivalently, via `circuitDecoder_bitVec_iff` and `concreteUFast_gf2Fast`, no mixed-radix base list `rs : List ℕ` with `rs.prod = N ≤ 2^58` and no GF(2) circuit `c : Gf2Circuit (64 + digitWidth rs) 64` of gate count `c.size ≤ 3` using `{const b, xor, and}`) that inverts the map `decorationObs 1 1 : u64 → u64`, defined by
$$\mathrm{obs}(w) = \mathrm{decorationSeed}\ w\ 1\ 1 = (16 \cdot 1 \cdot a(w) + 16 \cdot 1 \cdot b(w)) \oplus w,$$
where $a(w), b(w)$ are odd 64-bit integers (`nextLongJ ||| 1`) generated from `xSetSeed w`.

**Calibration**: This is a substantial circuit-complexity lower bound of the same class as `example_1_0 : ¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)` in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean), and **strictly harder** than `example_1_0`. At chunk `(1, 0)`, the 2-adic mask is $16 \cdot 1 + 16 \cdot 0 = 16$, so only 4 bits (`0..3`) are directly visible in `obs w` and recovering bit 4 requires 2 gates (`const true` + `xor`). At chunk `(1, 1)`, the 2-adic mask is $16 \cdot 1 + 16 \cdot 1 = 32 = 2^5$, so **all 5 low bits (`0..4`)** equal `w[0..4]` with **zero gates**. This strictly enlarges the space of candidate 3-gate circuits: an obs-only 3-gate circuit might attempt to compute a single high bit $w_k$ ($k \ge 5$), the `|S_guess| = 58` regime allows a full 3-gate mixed circuit computing a single bit $w_a$, the `|S_guess| = 57` regime allows two mixed outputs with a third helper/non-mixed gate, and a brand-new `|S_guess| = 56` regime (`|S_obs| = 5, |S_mix| = 3`, two extra guess wires) appears. Accordingly, the proof naturally breaks into **five genuinely independent, orthogonal subgoals** (`s2`–`s6`) whose difficulty is distributed across the empirical/2-adic certificate, the obs-only circuit barrier, and the three distinct guess-cardinality regimes (`|S_guess| = 58, 57, 56`).

## 2. Strategy
We adapt the four-layer architecture of `Minecraft/Decoration/Example_1_0.lean` (citing its pattern; note `Example_1_0.lean` is a `module` whose helper lemmas are private, so shared definitions are placed in the root scaffold) and strengthen it to handle the extra free bit at `(1, 1)`. The core mechanism combines:
1. **Exact 2-adic + 64-seed GF(2) certificate (`DecObsProps11`)**: Using `decorationSeed_xor_mask_setWidth` at `k = 0` with mask $32$, bits `0..4` of `obs w` match `w` identically. Evaluating `obs` on the 64 structured test seeds `seed64` ($B_0 = \{0, \dots, 31\}$ where all bits $\ge 5$ are `0`, and $B_1 = \{\text{allOnes} \oplus 0, \dots, \text{allOnes} \oplus 31\}$ where all bits $\ge 5$ are `1`) yields a full-rank $64 \times 64$ GF(2) matrix `obsTable11` whose exact inverse `dualRows11` certifies that the 66-column matrix `[obs_0..obs_63, 1, v_hi]` has minimum nullspace weight **29** (obs weight $\ge 28$), together with 8 bitwise `orMaskList` pair/triple non-degeneracy properties.
2. **Obs-only 3-gate barrier (`s3`)**: Exhaustively classifying all GF(2) circuits of size $\le 3$ over `obs` inputs alone shows that no wire in `S_obs c` can compute any high bit $w_k$ ($k \ge 5$). Hence $S_{\mathrm{obs}}(c) \subseteq \{0, 1, 2, 3, 4\}$ (`|S_obs| ≤ 5`), and combined with `2^|S_guess| ≤ rs.prod ≤ 2^58` and `|S_mix| ≤ |G_mix| ≤ 3`, this forces `|S_guess c| ∈ {56, 57, 58}`.
3. **Three independent regime refutations (`s4`, `s5`, `s6`)**:
   - For `|S_guess| = 58` (`s4`), `rs.prod = 2^58` and `D = 58`, so the guess-only output map $\Psi : \mathrm{Fin}(2^{58}) \to (S_{\mathrm{guess}} \to \mathrm{Bool})$ is a **bijection**; setting all `S_guess` bits to `0` (on $B_0$ and at $2^a$) forces a constant (or all-zero when $G_{\mathrm{const}} = \emptyset$) guess, collapsing every 3-gate circuit onto `obs`-only forms refuted by `DecObsProps11` and $2^a$.
   - For `|S_guess| = 57` (`s5`), `rs.prod ≤ 2^(57+1)`, splitting cleanly on `|S_obs| = 4, |S_mix| = 3` vs `|S_obs| = 5, |S_mix| = 2`, using `digitBits_allOnes_forcing` when $D \ge 59$ (which zeroes every extra wire on $H = \{w : \forall m \in S_{\mathrm{guess}}, w_m = 1\}$) and solving for the unique extra wire $\alpha_0$ when $D = 58$ (or the 2-extra-wire bound when `G_guess = {γ}` outputs $k_0 \in S_{\mathrm{guess}}$).
   - For `|S_guess| = 56` (`s6`), the topology is completely rigid (`S_obs = {0..4}`, `G_mix = univ`, `|J| = 56`, all 3 gates are mixed outputs $a, b, c \ge 5$); Gates 0, 1, 2 force three distinct extra wires $\alpha_0, \alpha_1, \alpha_2 \notin J$ (or else Gate 2 is linear in $\{o_i, w_m, w_a, w_b\}$ and refuted), contradicting pigeonhole for $D \le 58$ and the generalized all-ones support bound (`digitBits_allOnes_forcing_two`, allowing at most one `1`-bit outside $J$ on $H$) for $D \ge 59$ via `pair_00_B1` or the algebraic test seeds $\text{allOnes} \oplus 2^a$ and $\text{allOnes} \oplus 2^b$.

Difficulty is genuinely distributed across the five independent subgoals `s2`–`s6`, so no single step is tagged `[CRUX]`.

## 3. Proof

### Shared Definitions (to be placed in the root scaffold)
All downstream subgoals `s2`–`s6` share these explicit definitions (matching the conventions of `Minecraft/Decoration/Example_1_0.lean`):
- `boolBin (isXor x y : Bool) : Bool := if isXor then (x ^^ y) else (x && y)`.
- `obsMask (L : List (Fin 64)) : u64 := L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64`.
- `seed64 (r : Fin 64) : u64 := if r.val < 32 then BitVec.ofNat 64 r.val else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)`.
  Note: on `seed64 r`, every bit $k \ge 5$ equals `decide (32 ≤ r.val)`.
- `DecObsProps11 (obs : u64 → u64) : Prop` is a structure with **10 fields**:
  1. `low_lt5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j`
  2. `lin_indep : ∀ (mask : u64) (c1 chi : Bool), (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card + c1.toNat + chi.toNat ≤ 6 → (∀ r : Fin 64, (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) → mask = 0 ∧ c1 = false ∧ chi = false`
  3. `pair_11_B0 : ∀ i j : Fin 64, ∃ r : Fin 32, (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧ (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = true`
  4. `pair_00_B0 : ∀ i j : Fin 64, ∃ r : Fin 32, (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = false ∧ (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = false`
  5. `pair_01_B0 : ∀ i j : Fin 64, i ≠ j → ∃ r : Fin 32, (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = false ∧ (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = true`
  6. `pair_11_B1 : ∀ i j : Fin 64, ∃ r : Fin 32, (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧ (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = true`
  7. `pair_00_B1 : ∀ i j : Fin 64, ∃ r : Fin 32, (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false ∧ (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = false`
  8. `pair_01_B1 : ∀ i j : Fin 64, i ≠ j → ∃ r : Fin 32, (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false ∧ (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = true`
  9. `half0_xor2_ne_vhi : ∀ i l m : Fin 64, ∃ r : Fin 64, (obs (seed64 r)).getLsbD i.val = false ∧ ((obs (seed64 r)).getLsbD l.val ^^ (obs (seed64 r)).getLsbD m.val) ≠ decide (32 ≤ r.val)`
  10. `seed64_and_xor_pair : ∀ l i j : Fin 64, i ≠ j → ∃ r : Fin 64, (obs (seed64 r)).getLsbD l.val = true ∧ (obs (seed64 r)).getLsbD i.val ≠ (obs (seed64 r)).getLsbD j.val`
- Wire/gate/output support classes for `c : Gf2Circuit (64 + D) 64`:
  - `wireUsesObs c v := ∃ i ∈ c.program.wireSupport v, i.val < 64`
  - `wireUsesGuess c v := ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val`
  - `G_const c`, `G_obs c`, `G_guess c`, `G_mix c : Finset (Fin c.size)` partitioning `Fin c.size` by `(wireUsesObs c (.gate r), wireUsesGuess c (.gate r))`
  - `S_obs c`, `S_guess c`, `S_mix c : Finset (Fin 64)` filtering `Fin 64` by `(wireUsesObs c (c.outputs k), wireUsesGuess c (c.outputs k))`
  - `guessInIndices c : Finset (Fin D) := Finset.univ.filter (fun j => ∃ k : Fin 64, c.outputs k = .input (Fin.natAdd 64 j))`
  - `CircuitInverts (obs : u64 → u64) (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop := ∀ w : u64, ∃ g : Fin rs.prod, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w`

**Immediate corollaries of `DecObsProps11` used across `s3`–`s6`** (each is a 2–5 line derivation from the 10 fields above):
- `not_zero_B0 i` $\Leftarrow$ `pair_11_B0 i i`; `not_one_B0 i` $\Leftarrow$ `pair_00_B0 i i`; `not_zero_B1 i` $\Leftarrow$ `pair_11_B1 i i`; `not_one_B1 i` $\Leftarrow$ `pair_00_B1 i i`.
- `pair_eq_B0 i j` $\Leftarrow$ `pair_00_B0 i j`; `pair_eq_B1 i j` $\Leftarrow$ `pair_00_B1 i j`; `pair_neq_B0` ($i \neq j$) $\Leftarrow$ `pair_01_B0 i j`; `pair_neq_B1` ($i \neq j$) $\Leftarrow$ `pair_01_B1 i j`.
- `B0_and_xor_not_zero i j l` (assuming $\neg(i = j \land j = l)$): if $i \neq l$, take `pair_01_B0 i l` (so $o_i = 0, o_l = 1$, hence $(o_i \land o_j) \oplus o_l = 1$); if $i = l$, then $j \neq l$, take `pair_01_B0 j l` (so $o_j = 0, o_l = 1$, hence $(o_i \land o_j) \oplus o_l = 1$).
- `obs_ne_highBit i p` ($p \ge 5$): refuted on `B0` by `not_zero_B0 i`.
- `obs_and_ne_highBit i p Y` ($p \ge 5$): refuted on `B1` by `not_one_B1 i`.
- `obs_xor_ne_bits i a m` (**for ALL distinct $a \neq m \in \mathrm{Fin}\ 64$!**):
  - If $a \ge 5, m \ge 5$: on `B0`, $w_a \oplus w_m = 0$, refuted by `not_zero_B0 i`.
  - If $a \ge 5, m < 5$ (or symmetrically $a < 5, m \ge 5$): on `seed64`, $o_i \oplus o_m \oplus v_{\mathrm{hi}} = 0$ (using `low_lt5`), refuted by `lin_indep` (weight $\le 3 \le 6$, `chi = true`).
  - If $a < 5, m < 5$ ($a \neq m$): on `seed64`, $o_i \oplus o_a \oplus o_m = 0$. Since $a \neq m$, at least one of $a, m$ differs from $i$ and remains set in `obsMask [i, a, m]`, so `obsMask [i, a, m] ≠ 0` with weight $\le 3 \le 6$, refuted by `lin_indep`.
- `obs_pair_xor_ne_bits i₀ i₁ a b` ($a \neq b$, $a \ge 5 \lor b \ge 5$): if $i_0 = i_1$, test at $2^a$ ($0 \neq 1$). Otherwise, if both $a, b \ge 5$, on `seed64` $o_{i_0} \oplus o_{i_1} = 0$, refuted by `lin_indep` since $i_0 \neq i_1$; if $a \ge 5, b < 5$ (or vice versa), on `seed64` $o_{i_0} \oplus o_{i_1} \oplus o_b \oplus v_{\mathrm{hi}} = 0$, refuted by `lin_indep` (`chi = true`).
- `half0_lin_indep1 i l b`: if $b = \mathrm{false}$, `pair_00_B1 i l` gives $o_i = 0, o_l = 0 \neq 1 = v_{\mathrm{hi}}$; if $b = \mathrm{true}$, `pair_00_B0 i l` gives $o_i = 0, o_l \oplus 1 = 1 \neq 0 = v_{\mathrm{hi}}$.

---

### Proof Steps

1. `[s1]` `[CITE]` `circuitDecoder_bitVec_iff` & `concreteUFast_gf2Fast` : Reduce `DecorationSeedTheorem 1 1 3 (2 ^ 58)` to an inverting GF(2) circuit of size $\le 3$.

   Assume `⟨N, hNle, R, hdec⟩ : DecorationSeedTheorem 1 1 3 (2 ^ 58)`. Applying `circuitDecoder_bitVec_iff.mp hdec` gives `ConcreteUFast u64 3 N 64 R.reconstruct`, and `concreteUFast_gf2Fast` yields `rs : List ℕ`, `hrs : rs.prod = N`, `c : Gf2Circuit (64 + digitWidth rs) 64`, `hsize : c.size ≤ 3`, and `heval : ∀ o g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs o g)) = R.reconstruct o (g.cast hrs)`. Then `hprod_le : rs.prod ≤ 2 ^ 58` follows by `hrs` and `hNle`, and `hinv : CircuitInverts (decorationObs 1 1) rs c` follows by witnessing `(R.witness w).cast hrs.symm` and using `R.complete w` (identical to lines 3605–3613 of `Example_1_0.lean`).

2. `[s2]` `[LEMMA]` `decorationSeed_1_1_empirical_props : DecObsProps11 (decorationObs 1 1)`

   **Why massively simpler than the parent goal**: Pure finite computation on 64 explicit seeds plus a single application of the public 2-adic theorem `decorationSeed_xor_mask_setWidth`; involves zero circuits, zero mixed-radix encodings, and zero quantifier elimination over unknown topologies.

   **Complete Proof Sketch**:
   - **Field 1 (`low_lt5`)**: Apply `decorationSeed_xor_mask_setWidth w 1 1 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)`. Since `(16 * 1 + 16 * 1 : u64) = 32#64` has `(32#64).getLsbD j = false` for all $j < 5$, taking bit $j < 5$ yields `(decorationObs 1 1 w).getLsbD j = w.getLsbD j`.
   - **64 concrete evaluations (`obsTable11 : Vector u64 64`)**: Precompute `obsTable11[r] = decorationObs 1 1 (seed64 r)` for $r = 0, \dots, 63$ (e.g. `obsTable11[0] = 0xa7b093feab808800#64`, ..., `obsTable11[63] = 0xaeb59e2ee1f8a540#64`) and verify in 4 batches of 16 via `decide +kernel`, matching `obsTable_eq` in `Example_1_0.lean`.
   - **Field 2 (`lin_indep`)**: Over $\mathbb{F}_2$, the $64 \times 64$ matrix `obsTable11` is **full rank (rank 64)** — even cleaner than `(1, 0)`, with no column-62 swap required! Let `dualRows11 : Vector u64 64` be its exact $\mathbb{F}_2$ inverse, so that:
     - `obsRowCombAux dualRows11[j] 0 obsTable11.toList 0#64 = BitVec.twoPow 64 j.val` for all $j \in \mathrm{Fin}\ 64$;
     - `gf2InnerProduct dualRows11[j] (BitVec.allOnes 64) = u64Cert.getLsbD j.val`, where `u64Cert = 0x3f5b2c08dc204ae4#64` (Hamming weight **28**, 7-element witness `{2, 5, 6, 7, 9, 11, 14}`);
     - `gf2InnerProduct dualRows11[j] obsVHi = u65Cert.getLsbD j.val`, where `u65Cert = 0x7128f21c65f8eef5#64` (Hamming weight **35**, 7-element witness `{0, 2, 4, 5, 6, 7, 9}`);
     - `u64Cert ^^^ u65Cert = 0x4e73de14b9d8a411#64` (Hamming weight **31**, 7-element witness `{0, 4, 10, 13, 15, 19, 20}`).
     All three identities hold by `decide +kernel`. By the row-combination linearity lemma (`obsLin_swap`, using `gf2Dot_xor_right`, `gf2Dot_unit_right`, `gf2Dot_zero_right`), any `(mask, c1, chi)` satisfying `gf2InnerProduct mask obsTable11[r] ^^ c1 ^^ (chi && decide (32 ≤ r)) = false` for all $r$ obeys for every $j \in \mathrm{Fin}\ 64$:
     $$\mathrm{mask}_j = (c_1 \land \mathrm{u64Cert}_j) \oplus (\chi \land \mathrm{u65Cert}_j).$$
     Case-splitting on `(c1, chi)`: `(false, false)` forces `mask = 0`; the three nonzero cases force `mask` to equal `u64Cert`, `u65Cert`, or `u64Cert ^^^ u65Cert`, each of weight $\ge 7$ (in fact $\ge 28$), contradicting `weight(mask) + c1.toNat + chi.toNat ≤ 6`.
   - **Fields 3–10**: Transported from `obsTable11` via `orMaskList` all-ones checks verified by `decide +kernel`:
     - `pair_11_B0`: `∀ i, orMaskList (fun _ x => x.getLsbD i.val) (fun _ x => x) 0 obsLo32 = allOnes 64`.
     - `pair_00_B0`: `∀ i, orMaskList (fun _ x => !x.getLsbD i.val) (fun _ x => ~~~x) 0 obsLo32 = allOnes 64`.
     - `pair_01_B0`: `∀ i, orMaskList (fun _ x => !x.getLsbD i.val) (fun _ x => x) 0 obsLo32 = allOnes 64 ^^^ twoPow 64 i.val`.
     - `pair_11_B1`, `pair_00_B1`, `pair_01_B1`: identical on `obsHi32 = obsTable11.toList.drop 32`.
     - `half0_xor2_ne_vhi`: `∀ i l, orMaskList (fun r x => !x.getLsbD i.val) (fun r x => if x.getLsbD l.val ^^ decide (32 ≤ r) then ~~~x else x) 0 obsTable11.toList = allOnes 64`.
     - `seed64_and_xor_pair`: `∀ l i, orMaskList (fun _ x => x.getLsbD l.val) (fun _ x => if x.getLsbD i.val then ~~~x else x) 0 obsTable11.toList = allOnes 64 ^^^ twoPow 64 i.val`.

3. `[s3]` `[LEMMA]` `obs_only_regime_bounds : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → rs.prod ≤ 2 ^ 58 → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs ∧ (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧ 2 ^ (S_guess c).card ≤ rs.prod ∧ S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧ ((S_guess c).card = 58 ∨ (S_guess c).card = 57 ∨ (S_guess c).card = 56)`

   **Why massively simpler than the parent goal**: Completely eliminates guess wires, mixed gates, and mixed-radix encodings; proves only basic output/capacity invariants and that no size-$\le 3$ obs-only GF(2) circuit computes any bit $w_k$ ($k \ge 5$).

   **Complete Proof Sketch**:
   - **Part 1 (Basic invariants)**: Identical to `circuitInverts_basic` in `Example_1_0.lean`:
     - Injectivity of `c.outputs`: if `c.outputs k₁ = c.outputs k₂` with $k_1 \neq k_2$, evaluate at $2^{k_1}$ to get `true = false`.
     - Non-empty support: empty support makes an output constant, contradicting evaluation at `0` vs `allOnes`.
     - Surjectivity of $\Psi : \mathrm{Fin}\ rs.\mathrm{prod} \to (S_{\mathrm{guess}}\ c \to \mathrm{Bool})$, $g \mapsto (k \mapsto \mathrm{trace}(0, g, c.\mathrm{outputs}\ k))$: any $f : S_{\mathrm{guess}} \to \mathrm{Bool}$ is realized by $w = \mathrm{ofFnLE}(\text{if } k \in S_{\mathrm{guess}} \text{ then } f(k) \text{ else false})$ since `c.outputs k` uses no obs inputs (`Program.trace_congr`). By `Fintype.card_le_of_surjective`, $2^{|S_{\mathrm{guess}}|} \le rs.\mathrm{prod} \le 2^{58}$, so $|S_{\mathrm{guess}}| \le 58$.
     - Partition counts: $|S_{\mathrm{obs}}| + |S_{\mathrm{guess}}| + |S_{\mathrm{mix}}| = 64$, and $|S_{\mathrm{mix}}| \le |G_{\mathrm{mix}}| \le c.\mathrm{size} \le 3$.
   - **Part 2 (No size-$\le 3$ obs-only wire computes $w_k$ for $k \ge 5$)**:
     Let $k \in S_{\mathrm{obs}}\ c$ and suppose for contradiction $k \ge 5$.
     - If `c.outputs k = .input (castAdd D i)`: `o_i(w) = w_k` contradicts `obs_ne_highBit` (`not_zero_B0 i`).
     - If `c.outputs k = .gate r` with $r \in G_{\mathrm{obs}}\ c$: every gate in the cone of $r$ lies in $G_{\mathrm{const}} \cup G_{\mathrm{obs}}$ (no guess inputs) and has index $< r < c.\mathrm{size} \le 3$. We prove by strong induction on `r.val ∈ {0, 1, 2}` that no guess-free gate at index $\le 2$ computes $w_k$ ($k \ge 5$):
       - **Case `r` is `const b`**: contradicts `0` vs `2^k`.
       - **Case `r` is `AND(u, v)`**:
         - If `u` or `v` is an obs input `o_i`: contradicts `obs_and_ne_highBit` (`not_one_B1 i`).
         - If `u` or `v` is a `const` gate: `const false` makes $r \equiv \mathrm{false}$; `const true` makes $r$ equal to the other wire (an obs input or an earlier gate $< r$, refuted by base case / IH).
         - If `u = v`: `u ∧ u = u`, an earlier gate $< r$, refuted by IH.
         - Otherwise `u` and `v` are two distinct non-constant earlier gates, so one of them MUST be gate `0` (since $r \le 2$). Gate `0` reads only inputs (and is non-constant), so `g0` is either `o_i ∧ o_j` (making `r = o_i ∧ (o_j ∧ Y)`, refuted by `not_one_B1 i`) or `o_i ⊕ o_j` (if $i = j$, $g_0 \equiv 0$; if $i \neq j$, `pair_eq_B1 i j` gives $w \in B_1$ with $o_i(w) = o_j(w)$, so $g_0(w) = 0 \implies r(w) = 0 \neq 1 = w_k(w)$).
       - **Case `r` is `XOR(u, v)`**:
         - **Subcase (0 `AND`s in cone)**: Every gate in the cone is `const` or `xor`, so gate `0` has obs-affine length $\le 2$, gate `1` has length $\le 3$, and $r$ has obs-affine length $\le 5$: $w_k = L.\mathrm{foldr}\ (\oplus)\ b$ with $|L| \le 5$. On `seed64`, $w_k = v_{\mathrm{hi}}$, giving `gf2InnerProduct (obsMask L) (obs (seed64 s)) ^^ b ^^ v_hi = false` with $\mathrm{wt}(\mathrm{obsMask}\ L) + b.\mathrm{toNat} + 1 \le 5 + 1 + 1$ — wait: if $|L| = 5$, how can $r = u \oplus v$ reach length 5? Only if `g0 = o_a ⊕ o_b` (len 2), `g1 = g0 ⊕ o_c` (len 3), `r = g1 ⊕ g0`, where `g0` **cancels** leaving `[o_c]` (len 1)! Indeed, a 3-gate XOR/const tree has at most $3 + 1 = 4$ leaf inputs, so every obs-affine circuit of size $\le 3$ has **at most 4 obs inputs** (`|L| ≤ 4`), and if $|L| = 4$ then all 3 gates are `xor` (no `const` gate, so $b = \mathrm{false}$)! Thus in ALL cases, $|L| + b.\mathrm{toNat} + 1 \le 5 \le 6$! Applying `lin_indep` forces `chi = false`, contradiction.
         - **Subcase (only `g0` is `AND`, so `g0 = o_i ∧ o_j`, and `g1` if used is `const`/`xor`)**:
           If `g0` cancels in $r = g_0 \oplus (g_0 \oplus \dots)$, $r$ is purely obs-affine of length $\le 2$, refuted above. Otherwise $r(w) = (o_i \land o_j) \oplus L(o) \oplus b$ with $|L| + b.\mathrm{toNat} \le 2$ (and specifically if $|L| = 2$, both `g1` and `r` are `xor` so $b = \mathrm{false}$!).
           - If $|L| = 0$: on `seed64`, when $o_i = 0$ we have $b = v_{\mathrm{hi}}$, contradicting `half0_lin_indep1` (or `not_zero_B0` / `not_one_B1`).
           - If $|L| = 1$ ($L = [l]$): when $o_i = 0$, $o_l \oplus b = v_{\mathrm{hi}}$, contradicting `half0_lin_indep1 i l b`.
           - If $|L| = 2$ ($L = [l, m]$, $b = \mathrm{false}$): when $o_i = 0$, $o_l \oplus o_m = v_{\mathrm{hi}}$, contradicting `half0_xor2_ne_vhi i l m`.
         - **Subcase (only `g1` is `AND`, `g0` is `const`/`xor`)**:
           - If `g0 = const b`: `g1` is `const`, `o_i`, or `o_i ∧ o_j` (reduces to 0-AND or `g0`-AND above).
           - If `g0 = o_i ⊕ o_j`: `g1 = A ∧ B` with $A, B \in \{o_l, g_0\}$, and $r = g_1 \oplus C$ with $C \in \{o_m, g_0\}$. If $A = B = g_0$, `g1 = g0`, so $r$ has 0 `AND`s. Otherwise WLOG $A = o_l$, so whenever $o_l = 0$, $r = C$: if $C = o_m$ this contradicts `half0_lin_indep1 l m false`; if $C = g_0 = o_i \oplus o_j$ this contradicts `half0_xor2_ne_vhi l i j`.
         - **Subcase (both `g0` and `g1` are `AND`, $r = g_0 \oplus g_1$)**:
           Here `g0 = o_i ∧ o_j` and `g1 = A ∧ B` with $A, B \in \{o_l, g_0\}$. If $A = g_0$ or $B = g_0$, then $r = (o_i \land o_j) \land \neg B$, so $o_i = 0 \implies r = 0$, contradicting `not_one_B1 i`. Otherwise `g1 = o_l ∧ o_m`, so `o_i = 0 ∧ o_l = 0 ⇒ r = 0`, contradicting `pair_00_B1 i l` (on $B_1$, $w_k = 1$).
   - **Part 3 (Counting)**: Part 2 gives $S_{\mathrm{obs}}\ c \subseteq \{0, 1, 2, 3, 4\}$, so $|S_{\mathrm{obs}}| \le 5$. Since $|S_{\mathrm{obs}}| + |S_{\mathrm{guess}}| + |S_{\mathrm{mix}}| = 64$, $|S_{\mathrm{guess}}| \le 58$, and $|S_{\mathrm{mix}}| \le 3$, we get $56 \le |S_{\mathrm{guess}}| \le 58$, i.e. $|S_{\mathrm{guess}}| \in \{56, 57, 58\}$.

4. `[s4]` `[LEMMA]` `regime_card58_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → rs.prod ≤ 2 ^ 58 → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) → 2 ^ (S_guess c).card ≤ rs.prod → S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 58 → False`

   **Why massively simpler than the parent goal**: Fixes `|S_guess| = 58`, forcing `rs.prod = 2^58`, `D = digitWidth rs = 58` (via `digitWidth_of_prod_eq_two_pow`), and making the guess-only output map $\Psi : \mathrm{Fin}(2^{58}) \to (S_{\mathrm{guess}} \to \mathrm{Bool})$ a **bijection** — completely eliminating mixed-radix slack and extra guess wires.

   **Complete Proof Sketch**:
   From `2^58 ≤ rs.prod ≤ 2^58`, `rs.prod = 2^58`, hence `D = digitWidth rs = 58` (`digitWidth_of_prod_eq_two_pow`). Also `|S_obs| + |S_mix| = 6`, with `|S_obs| ≤ 5`, so `1 ≤ |S_mix| ≤ |G_mix| ≤ 3`. Because $\Psi : \mathrm{Fin}(2^{58}) \to (S_{\mathrm{guess}} \to \mathrm{Bool})$ is surjective between finite types of cardinality $2^{58}$, **$\Psi$ is a bijection**: `W.guess w` is uniquely determined by `(w_k)_{k ∈ S_guess}`. Moreover, when `G_const c = ∅`, `Ψ(0) = (fun _ => false)` (every guess-only wire evaluates to `false` when all guess inputs are `false`), so **Zero-Guess Bijection Lemma**: whenever `∀ k ∈ S_guess, w_k = false`, we have `W.guess w = 0`, hence every guess input `W.digit w j = false` and every guess-only gate `γ ∈ G_guess` evaluates to `false`.

   Split on `|G_guess c| = 0` vs `|G_guess c| ≥ 1`:
   - **Case 4A: `|G_guess c| = 0`**:
     Every $k \in S_{\mathrm{guess}}$ is a direct guess input wire; since $|S_{\mathrm{guess}}| = D = 58$, every guess input $j \in \mathrm{Fin}\ 58$ satisfies `W.digit w j = w.getLsbD m_j` for a unique $m_j \in S_{\mathrm{guess}}$ (`S_guess_covers_guess_inputs`).
     - **Subcase 4A-i: $S_{\mathrm{guess}} \subseteq \{5, \dots, 63\}$** (includes $|S_{\mathrm{obs}}| = 5$ and any $|S_{\mathrm{obs}}| \le 4$ where $\{0..4\} \setminus S_{\mathrm{obs}} \subseteq S_{\mathrm{mix}}$).
       Since $|S_{\mathrm{obs}}| + |S_{\mathrm{mix}}| = 6 > 5$ and $S_{\mathrm{obs}} \subseteq \{0..4\}$, there exists $a \in S_{\mathrm{mix}}$ with **$a \ge 5$**; let `c.outputs a = .gate r` ($r \in G_{\mathrm{mix}}$). Every leaf wire of the circuit is either `o_i` or `w_m` ($m \in S_{\mathrm{guess}}$, so $m \ge 5$ and $m \neq a$). We refute `W.tr w (.gate r) = w_a` by classifying the size-$\le 3$ circuit computing `r`:
       - **Top gate `r` is `AND(u, v)`**:
         - `u` or `v` is `o_i`: contradicts `obs_and_ne_highBit` (`not_one_B1 i`).
         - `u` or `v` is `w_m` ($m \neq a$): contradicts evaluation at $2^a$ (`w_m(2^a) = 0 ≠ 1 = w_a(2^a)`).
         - `u` or `v` is `const`: `false` impossible; `true` reduces to earlier gate.
         - `u = v`: reduces to earlier gate.
         - Otherwise one of `u, v` is gate `0` (index `0`, non-constant):
           - `g0 = o_i ∧ o_j`: killed by `not_one_B1 i`.
           - `g0 = o_i ⊕ o_j`: if $i = j$, `g0 ≡ 0`; if $i \neq j$, killed by `pair_eq_B1 i j`.
           - `g0 = w_m ∧ Y` or `w_m ⊕ w_n`: killed at $2^a$.
           - `g0 = o_i ⊕ w_m`: on $B_1$ ($w_m = 1$), `g0 = !o_i`, killed by `not_zero_B1 i`.
       - **Zero `AND` gates in cone of `r` (purely affine)**:
         $w_a = L_{\mathrm{obs}}(o(w)) \oplus L_{\mathrm{guess}}(w_{S_{\mathrm{guess}}}) \oplus b$ with $|L_{\mathrm{obs}}| + |L_{\mathrm{guess}}| \le 4$ and $|L_{\mathrm{obs}}| \le 3$ (if $|L_{\mathrm{obs}}| = 3$, then $|L_{\mathrm{guess}}| = 1$ and $b = \mathrm{false}$). On `seed64`, every bit $\ge 5$ equals $v_{\mathrm{hi}}$, giving $L_{\mathrm{obs}}(o) \oplus b \oplus ((1 \oplus (|L_{\mathrm{guess}}| \bmod 2)) \cdot v_{\mathrm{hi}}) = 0$ with weight $\le 5 \le 6$. By `lin_indep`, `obsMask L_obs = 0`, `b = false`, and $|L_{\mathrm{guess}}|$ is odd, so $w_a = L_{\mathrm{guess}}(w_{S_{\mathrm{guess}}})$, contradicted at $w = 2^a$ ($1 = 0$).
       - **Top gate `r` is `XOR(u, v)` with $\ge 1$ `AND` gate**:
         Define $f_0(o)$ by substituting $w_m = 0$ for all $m \in S_{\mathrm{guess}}$. Both on $B_0$ (where $w_a = 0$) and at $w = 2^a$ (where $w_a = 1$), every $w_m = 0$, so $f_0(o(w)) = 0$ for all $w \in B_0$ while $f_0(o(2^a)) = 1$ (so $f_0 \not\equiv 0$). Check the three placements of `AND` among `{g0, g1}`:
         - **Type (i): `g0` is `AND`, `g1` is `const`/`xor`, `r` is `xor`**:
           - If `g0` reads a `w_m`: under $w_m = 0$, `g0 = 0`, so $f_0(o)$ is obs-affine of length $\le 2$ (and if `g1 = const b`, length $\le 1$). Checking all cases on $B_0$: `0` fails at $2^a$; `1` fails on $B_0$; `o_i` fails by `not_zero_B0`; `!o_i` fails by `not_one_B0`; `o_i ⊕ o_j` fails at $2^a$ ($i = j$) or `pair_neq_B0` ($i \neq j$); `o_i ⊕ o_j ⊕ 1` fails by `pair_eq_B0`.
           - If `g0 = o_i ∧ o_j`: then $w_a = (o_i \land o_j) \oplus L_{\mathrm{obs}}(o) \oplus L_{\mathrm{guess}}(w) \oplus b$ with $|L_{\mathrm{guess}}| \ge 1$ and $|L_{\mathrm{obs}}| + |L_{\mathrm{guess}}| + b.\mathrm{toNat} \le 2$. If $|L_{\mathrm{guess}}| = 2$, $L_{\mathrm{obs}} = [], b = 0$, so on $B_0$ $o_i \land o_j = 0$, contradicting `pair_11_B0`. If $|L_{\mathrm{guess}}| = 1$, on `seed64` $(o_i \land o_j) \oplus L_{\mathrm{obs}}(o) \oplus b = 0$: `L = [], b = 0` fails by `pair_11_B0`; `L = [], b = 1` fails by `not_one_B1`; `L = [l], b = 0` fails by `B0_and_xor_not_zero` (if $\neg(i = j = l)$) or gives $w_a = w_m$ failing at $2^a$ (if $i = j = l$).
         - **Type (ii): `g0` is `const`/`xor`, `g1` is `AND`, `r` is `xor`**:
           - `g0 = const b`: reduces to Type (i) or purely affine.
           - `g0 = w_m ⊕ w_n`: under $w_p = 0$, `g0 = 0`, and since `r` is mixed, $f_0 \in \{0, o_l, o_i \land o_j\}$, refuted at $2^a$, `not_zero_B0`, `pair_11_B0`.
           - `g0 = o_i ⊕ o_j`: if `g1` reads a `w_m`, then under $w_p = 0$, `g1 = 0`, so $f_0 \in \{0, o_l, o_i \oplus o_j\}$, refuted at $2^a$ / `not_zero_B0` / `pair_neq_B0`. Otherwise `r = g1 ⊕ w_m` with `g1` obs-only, so `g1 = w_a ⊕ w_m = 0` on ALL 64 seeds of `seed64`: `o_p ∧ o_q` fails by `pair_11_B0`; `o_l ∧ (o_i ⊕ o_j)` fails at $2^a$ ($i = j$) or by `seed64_and_xor_pair` ($i \neq j$); `(o_i ⊕ o_j) ∧ (o_i ⊕ o_j)` fails at $2^a$ or `pair_neq_B0`.
           - `g0 = o_i ⊕ w_m`: under $w_p = 0$, `g0 = o_i`, so $f_0 \in \{0, o_l, o_p \land o_q, (o_p \land o_q) \oplus o_l\}$; all four fail at $2^a$ / `not_zero_B0` / `pair_11_B0` / `B0_and_xor_not_zero`.
         - **Type (iii): `g0` and `g1` are `AND`, `r = g0 ⊕ g1`**: since `r` is mixed, at least one of `g0, g1` uses a `w_m` and collapses to `0` under $w_p = 0$, so $f_0 \in \{0, o_i \land o_j\}$, refuted at $2^a$ / `pair_11_B0`.
     - **Subcase 4A-ii: $S_{\mathrm{guess}} \cap \{0, 1, 2, 3, 4\} \neq \emptyset$**:
       Then $|S_{\mathrm{obs}}| \le 4$, so $|S_{\mathrm{mix}}| \in \{2, 3\}$.
       - If $|S_{\mathrm{obs}}| = 3$, then $|S_{\mathrm{mix}}| = 3$, `G_mix = {0, 1, 2}`, and Gate 0 outputs some $w_a$ as `boolBin isXor o_i w_m` ($m \neq a$): `AND` fails at $2^a$, `XOR` contradicts our unconditional `obs_xor_ne_bits` (valid for ALL $a \neq m \in \mathrm{Fin}\ 64$!).
       - If $|S_{\mathrm{obs}}| = 4$, then $|S_{\mathrm{mix}}| = 2$ and $|S_{\mathrm{guess}} \cap \{0..4\}| = 1$ (say $l_0 \in S_{\mathrm{guess}} \cap \{0..4\}$), so $S_{\mathrm{obs}} \cup \{l_0\} = \{0..4\}$, hence **every $a \in S_{\mathrm{mix}}$ has $a \ge 5$**!
         - If the earliest mixed gate $r_0$ is an output $w_a$ ($a \ge 5$): `r_0 = boolBin isXor w_m Y` with $m \neq a$ and $Y \in \{o_i, o_p \oplus o_q, o_p \land o_q\}$ (`r' ∈ G_obs` at depth 1). `AND` fails at $2^a$; for `XOR`, $Y = w_a \oplus w_m$ with $a \ge 5, m \neq a$:
           - `Y = o_i`: contradicts `obs_xor_ne_bits`.
           - `Y = o_p ⊕ o_q`: contradicts `obs_pair_xor_ne_bits`.
           - `Y = o_p ∧ o_q`: if $m \ge 5$, contradicts `pair_11_B0`; if $m = l_0 < 5$, on $B_1$ where $w_{l_0} = 0$ we have $w_a \oplus w_{l_0} = 1$, contradicting `pair_00_B1 l_0 p` (since $o_{l_0} = w_{l_0} = 0$ and $o_p = 0$ gives $o_p \land o_q = 0 \neq 1$).
         - If $r_0$ is not an output: then `G_mix = {0, 1, 2}`, `r_1 = 1` outputs $w_a$ ($a \ge 5$), `r_0 = boolBin isXor_0 o_{i_0} w_{m_0}` ($m_0 \neq a$).
           - `r_1 = AND(d, d')`: `o_i` fails by `not_one_B1`; `w_m` fails at $2^a$; `r_0 ∧ r_0 = r_0` fails at $2^a$ (`AND`) or `obs_xor_ne_bits` (`XOR`).
           - `r_1 = XOR(d, d')`: `r_0 ⊕ r_0 = 0` fails at $2^a$; `o_i ⊕ w_m` fails by `obs_xor_ne_bits`; `r_0 ⊕ o_{i_1}` with `r_0 = o_{i_0} ∧ w_{m_0}` fails on $B_0$ (`not_zero_B0`, if $m_0 \ge 5$) or on $\{o_{m_0} = 0\}$ (`half0_lin_indep1 m_0 i_1 false`, if $m_0 < 5$); `r_0 ⊕ o_{i_1}` with `r_0 = o_{i_0} ⊕ w_{m_0}` fails by `obs_pair_xor_ne_bits`; `r_0 ⊕ w_{m_1}` with `r_0 = o_{i_0} ∧ w_{m_0}` fails at $2^a$; `r_0 ⊕ w_{m_1}` with `r_0 = o_{i_0} ⊕ w_{m_0}` gives $o_{i_0} = w_a \oplus w_{m_0} \oplus w_{m_1}$ (note $m_0, m_1$ cannot be two distinct bits $< 5$ since $|S_{\mathrm{guess}} \cap \{0..4\}| = 1$: if both $\ge 5$ or $m_0 = m_1$, contradicts `not_zero_B0`; if one is $l_0 < 5$ and the other $\ge 5$, on `seed64` $o_{i_0} \oplus o_{l_0} \oplus v_{\mathrm{hi}} = 0$, contradicting `lin_indep`).
   - **Case 4B: `|G_guess c| ≥ 1`**:
     Since $|G_{\mathrm{mix}}| \ge 1$ and $c.\mathrm{size} \le 3$, we have $|G_{\mathrm{guess}}| \in \{1, 2\}$.
     - **Subcase 4B-i: $|G_{\mathrm{const}}| = 1$**: forces $|G_{\mathrm{guess}}| = 1, |G_{\mathrm{mix}}| = 1, |G_{\mathrm{obs}}| = 0, |S_{\mathrm{mix}}| = 1, S_{\mathrm{obs}} = \{0..4\}$, so $S_{\mathrm{guess}} \subseteq \{5..63\}$ and the unique mixed output $a \ge 5$ is `r_m = boolBin isXor o_i Y` where $Y$ is a guess-only wire. `AND` contradicts `obs_and_ne_highBit`; for `XOR`, $o_i(w) = w_a \oplus Y(w)$. Since $\Psi$ is a bijection and all $k \in S_{\mathrm{guess}}$ are `0` on $B_0$, `W.guess w` is constant on $B_0$, so $Y(w)$ is constant on $B_0$, forcing $o_i$ to be constant on $B_0$, contradicting `not_zero_B0` + `not_one_B0`.
     - **Subcase 4B-ii: $|G_{\mathrm{const}}| = 0$**: by the Zero-Guess Bijection Lemma, whenever $\forall k \in S_{\mathrm{guess}}, w_k = 0$, EVERY guess input and EVERY guess-only gate evaluates to `false`!
       - If $|G_{\mathrm{mix}}| = 1$ (so $|S_{\mathrm{mix}}| = 1, S_{\mathrm{obs}} = \{0..4\}, S_{\mathrm{guess}} \subseteq \{5..63\}, |G_{\mathrm{obs}}| \le 1$): `r_m = boolBin isXor Z Y` outputting $w_a$ ($a \ge 5$), where $Y$ vanishes on $B_0$ and at $2^a$, and $Z \in \{o_i, o_p \oplus o_q, o_p \land o_q\}$. `AND` fails at $2^a$; `XOR` forces $Z = 0$ on $B_0$ and $Z(2^a) = 1$, refuted by `not_zero_B0` / `pair_neq_B0` + $2^a$ / `pair_11_B0`.
       - If $|G_{\mathrm{mix}}| = 2$ (so $|G_{\mathrm{guess}}| = 1, |G_{\mathrm{obs}}| = 0$):
         - If $S_{\mathrm{guess}} \subseteq \{5..63\}$: pick $b \in S_{\mathrm{mix}}$ with $b \ge 5$. On $B_0$ and at $2^b$, all guess inputs and $\gamma \in G_{\mathrm{guess}}$ are `0`, so the earliest mixed gate $r_0$ evaluates to `0` or `o_i`, and the second mixed gate $r_1$ evaluates to one of `0, o_l, o_i, o_l ⊕ o_i, o_l ∧ o_i`; all fail on $B_0$ + $2^b$.
         - If $l_0 \in S_{\mathrm{guess}} \cap \{0..4\}$: then $|S_{\mathrm{obs}}| = 4$, $|S_{\mathrm{mix}}| = 2$, and both mixed gates are outputs $a, b \ge 5$. The earliest mixed gate $r_0$ (`w_a`) is `boolBin isXor o_{i_0} Y` where $Y$ is guess-only and vanishes at $2^a$ and on $\{w \in B_0 : w_{l_0} = 0\}$. `AND` fails at $2^a$. For `XOR`: if $i_0 = l_0$, then at $w = 2^a$ we have $o_{l_0}(2^a) = w_{l_0}(2^a) = 0$ and $Y(2^a) = 0$, giving $0 = 1$; if $i_0 \neq l_0$, on $\{w \in B_0 : w_{l_0} = 0\}$ we get $o_{i_0} = 0$, contradicting `pair_01_B0 l_0 i_0`.

5. `[s5]` `[LEMMA]` `regime_card57_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → rs.prod ≤ 2 ^ 58 → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) → 2 ^ (S_guess c).card ≤ rs.prod → S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → False`

   **Why massively simpler than the parent goal**: Fixes `|S_guess| = 57` and `rs.prod ≤ 2^(57+1)`, restricting to just two output shapes (`(|S_obs|, |S_mix|) ∈ {(4, 3), (5, 2)}`) where mixed-radix all-ones forcing (`digitBits_allOnes_forcing`) immediately resolves $D \ge 59$ and leaves at most one extra wire for $D = 58$.

   **Complete Proof Sketch**:
   First prove the generalized mixed-radix forcing helper (same proof as `digitBits_allOnes_forcing` in `Example_1_0.lean` via `digitBits_support_bound`):
   - `digitBits_allOnes_forcing_k`: for `rs : List ℕ`, $M, k \in \mathbb{N}$, $J \subseteq \mathrm{Fin}(\mathrm{digitWidth}\ rs)$ with $|J| = M$ and $rs.\mathrm{prod} \le 2^{M + k}$: either $\mathrm{digitWidth}\ rs \le M + k$, or for every $g \in \mathrm{Fin}\ rs.\mathrm{prod}$ with $\forall j \in J, \mathrm{digitBits}\ rs\ g\ j = \mathrm{true}$, the set $\{e \notin J : \mathrm{digitBits}\ rs\ g\ e = \mathrm{true}\}$ has cardinality $\le k - 1$ (for $k = 1$, every $e \notin J$ is `false`; for $k = 2$, at most one $e \notin J$ is `true`).

   Since $|S_{\mathrm{obs}}| + |S_{\mathrm{mix}}| = 7$, $|S_{\mathrm{obs}}| \le 5$, $|S_{\mathrm{mix}}| \le 3$, there are only two cases:

   - **Case 5A: $|S_{\mathrm{obs}}| = 4, |S_{\mathrm{mix}}| = 3$** (forces `G_mix = univ`, `c.size = 3`, `G_const = G_obs = G_guess = ∅`, `|J| = |guessInIndices c| = 57`, all 3 gates `0, 1, 2` are mixed outputs):
     Let $l_0$ be the unique element of $\{0..4\} \setminus S_{\mathrm{obs}}$.
     - **Subcase 5A-i ($l_0 \in S_{\mathrm{guess}}$)**: All three mixed outputs $a, b, c \ge 5$. Gate 0 (`w_a`) gives $\alpha_0 \notin J$ with $U(w, \alpha_0) = w_a \oplus o_{i_0}$ (since `AND` fails by `not_one_B1`, and $\alpha_0 \in J$ fails by `obs_xor_ne_bits`, valid even if $m = l_0 < 5$!). Gate 1 (`w_b`) gives $\alpha_1 \notin J$ with $U(w, \alpha_1) = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$ (`AND` fails by `not_one_B1`/`2^b`, `j ∈ J` fails by `obs_xor_ne_bits`/`2^b`). By `obs_pair_xor_ne_bits` / `obs_ne_highBit`, $\alpha_0 \neq \alpha_1$. Apply `digitBits_allOnes_forcing_k` ($M = 57, k = 1$):
       - If $D \le 58$: pigeonhole forces $\alpha_0 = \alpha_1$, contradiction.
       - If $D \ge 59$: $U(w, \alpha_0) = \mathrm{false}$ whenever $\forall m \in S_{\mathrm{guess}}, w_m = 1$. If $i_0 = l_0$, test at $w^* = \mathrm{allOnes} \oplus 2^a$ (every $m \in S_{\mathrm{guess}}$ has $w^*_m = 1$ since $a \notin S_{\mathrm{guess}}$, so $U(w^*, \alpha_0) = w^*_a \oplus w^*_{l_0} = 0 \oplus 1 = \mathrm{true}$, contradiction!). If $i_0 \neq l_0$, `pair_01_B1 i_0 l_0` gives $w \in B_1$ with $w_{l_0} = o_{l_0}(w) = 1$ (hence all $m \in S_{\mathrm{guess}}$ have $w_m = 1$) and $o_{i_0}(w) = 0$, giving $U(w, \alpha_0) = 1 \oplus 0 = \mathrm{true}$, contradiction!
     - **Subcase 5A-ii ($l_0 \in S_{\mathrm{mix}}$)**: Then $S_{\mathrm{guess}} \subseteq \{5..63\}$, and the gate outputting $l_0$ evaluates to $w_{l_0} = o_{l_0}$ (an observation bit!). Thus the remaining two gates (outputting distinct $p, q \ge 5$, in order $r_p < r_q$) only see observation bits, guess inputs, and (for $r_q$) $w_p$. Exactly as above, $r_p$ forces $\alpha_1 \notin J$ with $U(w, \alpha_1) = w_p \oplus o_{i_1}$, and $r_q$ forces $\alpha_2 \notin J$ with $U(w, \alpha_2) = w_q \oplus o_{i_2}$ or $w_q \oplus w_p$, so $\alpha_1 \neq \alpha_2$. Apply `digitBits_allOnes_forcing_k` ($M = 57, k = 1$): $D \le 58$ contradicts $\alpha_1 \neq \alpha_2$; $D \ge 59$ contradicts `not_one_B1 i_1` on $B_1$.

   - **Case 5B: $|S_{\mathrm{obs}}| = 5, |S_{\mathrm{mix}}| = 2$** (forces $S_{\mathrm{obs}} = \{0..4\}$, $S_{\mathrm{guess}} \subseteq \{5..63\}$, $S_{\mathrm{mix}} = \{a, b\}$ with $a, b \ge 5, a \neq b$, and $|G_{\mathrm{mix}}| \in \{2, 3\}$):
     Split on the remaining gate budget ($|G_{\mathrm{const}}| + |G_{\mathrm{obs}}| + |G_{\mathrm{guess}}| \le 1$):
     - **Subcase 5B-1 (`G_const = G_obs = G_guess = ∅`, $|G_{\mathrm{mix}}| \in \{2, 3\}$, $|J| = 57$)**:
       - *Outputs at `{0, 1}`*: Same as `mixed_allThree_impossible`: Gates 0 & 1 give $\alpha_0 \neq \alpha_1 \notin J$, killed by `digitBits_allOnes_forcing_k` ($M = 57, k = 1$) + `not_one_B1`.
       - *Outputs at `{0, 2}`* ($c.\mathrm{size} = 3$, Gate 0 outputs $w_a$, Gate 2 outputs $w_b$): Gate 0 gives $\alpha_0 \notin J$ with $U(w, \alpha_0) = w_a \oplus o_{i_0}$. If $D \ge 59$, `digitBits_allOnes_forcing_k` contradicts `not_one_B1 i_0` on $B_1$. If $D = 58$, $\alpha_0$ is the unique wire outside $J$, so Gate 1 and Gate 2 only see $\{o_i, w_m, w_a, w_a \oplus o_{i_0}\}$.
         - Gate 2 = `AND(u, v)`: `w_a`/`w_m` fail at $2^b$; `o_i` fails by `not_one_B1`; `α_0` fails on $B_1$ by `not_zero_B1`; `r_1 ∧ r_1 = r_1` reduces to 1 gate (killed by the same bullets for `AND`, or `lin_indep`+`2^b` for `XOR`).
         - Gate 2 = `XOR(u, v)` and Gate 1 = `XOR`: `w_b` is linear in $\{o_i, w_m, w_a\}$ with $\le 4$ obs bits, refuted by `lin_indep` on `seed64` + $2^b$.
         - Gate 2 = `XOR(u, v)` and Gate 1 = `AND`: on $B_0$ and at $2^b$, $w_m = w_a = 0$ and $\alpha_0 = o_{i_0}$, so Gate 2 reduces to one of `0, o_l, o_s ⊕ o_t, o_s ∧ o_t, (o_s ∧ o_t) ⊕ o_l`; all five fail on $B_0$ + $2^b$ (using `not_zero_B0`, `pair_neq_B0`, `pair_11_B0`, `B0_and_xor_not_zero`).
       - *Outputs at `{1, 2}`* ($c.\mathrm{size} = 3$, Gate 0 is helper `boolBin isXor_0 o_{i_0} (U · α_0)`, Gate 1 outputs $w_a$, Gate 2 outputs $w_b$):
         - If $\alpha_0 \in J$ ($U(w, \alpha_0) = w_m$): Gate 1 (`w_a`) cannot avoid extra wires (else `card58_secondGateOutput_impossible`), so Gate 1 uses $\alpha_1 \notin J$. `AND` fails (`o_{i_1}` by `not_one_B1`; `w_{m'}` at $2^a$; `r_0` at $2^a$ if `AND`, or on $B_1$ by `not_zero_B1` if `XOR`). So Gate 1 is `XOR`: $U(w, \alpha_1) = w_a \oplus X$ with $X \in \{o_{i_1}, r_0\}$:
           - If $D \ge 59$: on $B_1$, $U(w, \alpha_1) = \mathrm{false}$ contradicts `not_one_B1` ($X = o_{i_1}$ or $o_{i_0} \land w_m$) or `not_zero_B1` ($X = o_{i_0} \oplus w_m$).
           - If $D = 58$: $\alpha_1$ is the unique wire outside $J$. On $B_0$ and at $2^b$, $w_a = w_m = 0$, so $r_0 \in \{0, o_{i_0}\}$ and $\alpha_1 \in \{0, o_{i_0}, o_{i_1}\}$; Gate 2 (`w_b`) reduces to `0, o_i, o_i ⊕ o_j, o_i ∧ o_j`, all refuted on $B_0$ + $2^b$.
         - If $\alpha_0 \notin J$:
           - If $D \ge 59$: by `digitBits_allOnes_forcing_k`, on $H = \{w : \forall m \in S_{\mathrm{guess}}, w_m = 1\}$, EVERY $e \notin J$ is `false` and EVERY $j \in J$ is `true`. Thus `r_0` is `0` or `o_{i_0}` on $H$, and Gate 1 (`w_a`) evaluates on $H$ to one of `0, 1, o_i, !o_i, o_i ∧ o_j, o_i ⊕ o_j`. `1` fails at $\mathrm{allOnes} \oplus 2^a \in H$; the remaining five fail on $B_1 \subseteq H$ (`not_one_B1`, `not_zero_B1`, `pair_eq_B1`).
           - If $D = 58$: $\alpha_0$ is the unique wire outside $J$.
             - *If `r_0 = o_{i_0} ∧ α_0`*: Gate 1 (`w_a`) cannot be `AND` (`o_i`, `r_0` fail by `not_one_B1`; `w_m` fails at $2^a$; `α_0 ∧ α_0` is not in `G_mix`). So Gate 1 is `XOR`:
               - `{o_{i_1}, α_0}` $\implies \alpha_0 = w_a \oplus o_{i_1}$: Gate 2 (`w_b`) as `AND` fails on $2^b$/$B_1$; as `XOR`, on $B_0$ and $2^b$ it reduces to `0, o_l, o_s ⊕ o_t, o_{i_0} ∧ o_{i_1}, (o_{i_0} ∧ o_{i_1}) ⊕ o_l`, all refuted on $B_0$ + $2^b$.
               - `{r_0, o_{i_1}}`: $o_{i_0} = 0 \implies w_a = o_{i_1}$, contradicts `pair_00_B1 i_0 i_1`.
               - `{r_0, α_0}` ($w_a = !o_{i_0} \land \alpha_0$): contradicts `not_zero_B1 i_0`.
               - `{r_0, w_m}` ($o_{i_0} \land \alpha_0 = w_a \oplus w_m$): Gate 2 (`w_b`) as `AND` fails on $2^b$/$B_1$ (note $r_0 = w_a \oplus w_m = 0$ at $2^b$!). As `XOR`: if it doesn't use $\alpha_0$, it's linear in $\{o_i, w_{m'}, w_a, w_m\}$ with $\le 2$ obs bits, refuted by `lin_indep`+`2^b`; if it is `u' ⊕ α_0`:
                 - `u' = o_{i_2}` $\implies \alpha_0 = w_b \oplus o_{i_2}$, so on $B_0$ $o_{i_0} \land o_{i_2} = 0$, contradicting `pair_11_B0`.
                 - `u' = w_{m'}` $\implies \alpha_0 = w_b \oplus w_{m'}$, test `r_1 = w_a` at $w = 2^a$: $0 = 1$.
                 - `u' = w_a` or `u' = r_0 (= w_a ⊕ w_m)` $\implies \alpha_0 = w_b \oplus w_a$ or $w_b \oplus w_a \oplus w_m$, test `r_1 = w_a` at $w = 2^a \oplus 2^b$: $0 = 1$!
             - *If `r_0 = o_{i_0} ⊕ α_0`*: Gate 1 (`w_a`) as `AND` fails (`o_i` by `not_one_B1`, `w_m` at $2^a$, `r_0 ∧ α_0 = !o_{i_0} ∧ α_0` by `not_zero_B1`, `r_0 ∧ r_0 = r_0` gives $\alpha_0 = w_a \oplus o_{i_0}$). As `XOR` (using $\alpha_0$ or $r_0$): solves $\alpha_0 \in \{w_a \oplus o_{i_1}, w_a \oplus o_{i_0} \oplus o_{i_1}, w_a \oplus w_m \oplus o_{i_0}\}$ (`r_0 ⊕ α_0 = o_{i_0}` fails by `not_zero_B0`). Then Gate 2 (`w_b`): as `XOR`, linear in $\{o_i, w_m, w_a\}$ with $\le 4$ obs bits, refuted by `lin_indep`+`2^b`; as `AND`, `w_m`/`w_a` fail at $2^b$, `o_i` fails by `not_one_B1`, and $\alpha_0, r_0$ on $B_1$ are in $\{w_a, o_p, !o_p, !(o_{i_0} \oplus o_{i_1})\}$ (failing at $2^b$, `not_one_B1`, `not_zero_B1`, or `pair_01_B1 i_0 i_1`).
     - **Subcase 5B-2 (`|G_obs| = 1, |G_mix| = 2`, $|J| = 57$)**:
       Unique obs-only gate $r_o$ is $o_p \oplus o_q$ or $o_p \land o_q$. Earliest mixed gate $r_0$ (`w_a`) combines a guess input $\alpha_0$ with $Y_0 \in \{o_{i_0}, r_o\}$: `AND` fails on $B_1$ (`not_one_B1`/`pair_eq_B1`), so `XOR`, and $\alpha_0 \notin J$ (else $Y_0 = w_a \oplus w_m$, failing by `not_zero_B0`/`pair_11_B0`/`lin_indep`+`2^a`), so $U(w, \alpha_0) = w_a \oplus Y_0$. If $D \ge 59$, on $B_1$ $Y_0 = 1$, refuted by `not_one_B1`/`pair_eq_B1`. If $D = 58$, $\alpha_0$ is unique outside $J$; look at $r_1$ (`w_b`):
       - `AND`: `w_a`/`w_m` fail at $2^b$; `o_i`/`r_o` fail on $B_1$; `α_0 = !Y_0` on $B_1$ fails by `not_zero_B1` / `pair_neq_B1` + $2^b$ / `pair_11_B1`.
       - `XOR`: if $r_o = o_p \oplus o_q$, $w_b$ is linear in $\{o_i, w_a, w_m\}$ with $\le 3$ obs bits, refuted by `lin_indep`+`2^b`; if $r_o = o_p \land o_q$, on $B_0$ and $2^b$ $r_1$ reduces to `0, o_i, o_i ⊕ o_j, o_p ∧ o_q, (o_p ∧ o_q) ⊕ o_i`, all refuted on $B_0$ + $2^b$.
     - **Subcase 5B-3 (`|G_const| = 1, |G_mix| = 2`, $|J| = 57$)**:
       Earliest mixed gate $r_0$ (`w_a`) cannot use $\kappa \in G_{\mathrm{const}}$ (needs both obs and guess), so $r_0$ gives $\alpha_0 \notin J$, $U(w, \alpha_0) = w_a \oplus o_{i_0}$. If $D \ge 59$, refuted by `not_one_B1` on $B_1$. If $D = 58$, $r_1$ (`w_b`) combines wires from $\{c_0, o_i, w_m, w_a, w_a \oplus o_{i_0}\}$: `AND` fails on $2^b$/$B_1$; `XOR` is linear with $\le 2$ obs bits + constant, refuted by `lin_indep`+`2^b`.
     - **Subcase 5B-4 (`|G_guess| = 1, |G_mix| = 2`, $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$)**:
       Let $G_{\mathrm{guess}} = \{\gamma\}$ ($\gamma = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ p\ q$ on guess inputs $p, q$) and $G_{\mathrm{mix}} = \{r_0, r_1\}$ ($r_0 < r_1$, outputs $w_a, w_b$).
       - *If $\gamma$ is not an output* ($|J| = 57$):
         - If $D \ge 59$: on $H = \{w : \forall m \in S_{\mathrm{guess}}, w_m = 1\}$, every $j \in J$ is `1`, every $e \notin J$ is `0`, so $\gamma$ is constant on $H$, hence $r_0$ (`w_a`, combining `o_{i_0}` with a guess-only wire) is in `{0, o_{i_0}, !o_{i_0}}` on $B_1 \subseteq H$, refuted by `not_one_B1`/`not_zero_B1`.
         - If $D = 58$: unique $\alpha \notin J$. Earliest mixed gate $r_0$ (`w_a = boolBin isXor_0 o_{i_0} Y`) must be `XOR`, so $Y = w_a \oplus o_{i_0}$ with $Y \in \{\alpha, \gamma\}$ (`w_m` fails by `obs_xor_ne_bits`):
           - If $Y = \alpha$: $\alpha = w_a \oplus o_{i_0}$, so on $B_0$ and $2^b$, $\alpha = o_{i_0}$ and $\gamma \in \{0, o_{i_0}\}$, so $r_1$ (`w_b`) reduces to `0, o_i, o_i ⊕ o_j, o_i ∧ o_j`, all refuted on $B_0$ + $2^b$.
           - If $Y = \gamma$: `p, q ∈ J` or `γ = α ∧ w_m` forces $\gamma = 0$ on $B_0$, contradicting `not_zero_B0 i_0`; `γ = α ⊕ w_m` gives $\alpha = w_a \oplus w_m \oplus o_{i_0}$, so on $B_0$ and $2^b$ $\alpha = \gamma = o_{i_0}$, refuting $r_1$ on $B_0$ + $2^b$ as above.
       - *If $\gamma$ IS an output $k_0 \in S_{\mathrm{guess}}$* ($|J| = 56$, `rs.prod ≤ 2^(56+2)`):
         Since `p, q ∈ J` fails at $2^{k_0}$, $\gamma = w_{k_0}$ forces at least one extra wire outside $J$: either (1) `U(w, β) = w_{k_0}`, (2) `U(w, β) = w_{k_0} ⊕ w_m`, (3) `γ = β_1 ∧ β_2` ($\beta_1 \neq \beta_2 \notin J$), or (4) `γ = β_1 ⊕ β_2` ($\beta_1 \neq \beta_2 \notin J$). Meanwhile, $r_0$ (`w_a`) forces an extra wire $\alpha_0 \notin J$ with $U(w, \alpha_0) = w_a \oplus o_{i_0}$ (`w_m`, `w_{k_0}` fail by `obs_xor_ne_bits`).
         - In (3): $\alpha_0 = \beta_1$ gives $w_{k_0} = !o_{i_0} \land \beta_2$ on $B_1$, contradicting `not_zero_B1`; so $\alpha_0, \beta_1, \beta_2 \notin J$ are 3 distinct extra wires. $D \le 58$ contradicts pigeonhole; $D \ge 59$ contradicts `digitBits_allOnes_forcing_k` ($M = 56, k = 2$: at most one extra wire can be `true` on $H$, yet $\beta_1 = \beta_2 = 1$ on $B_1 \subseteq H$).
         - In (4) with $\alpha_0 \notin \{\beta_1, \beta_2\}$: 3 distinct extra wires $\alpha_0, \beta_1, \beta_2 \notin J$; $D \le 58$ impossible; $D \ge 59$ fails on $B_1$ at a seed with $o_{i_0} = 0$ (`not_one_B1`: $\alpha_0 = 1$ AND one of $\beta_1, \beta_2$ is `1` since $\beta_1 \oplus \beta_2 = w_{k_0} = 1$).
         - In (4) with $\alpha_0 = \beta_1$: $\beta_1 = w_a \oplus o_{i_0}$, $\beta_2 = w_a \oplus w_{k_0} \oplus o_{i_0}$. Look at $r_1$ (`w_b`):
           - If $r_1$ uses no 3rd extra wire $\alpha_1 \notin J \cup \{\beta_1, \beta_2\}$: `AND` fails at $2^b$/$B_1$ (on $B_1$, $\beta_1 = !o_{i_0}$, $\beta_2 = o_{i_0}$); `XOR` is linear in $\{o_i, w_m, w_{k_0}, w_a\}$ with $\le 2$ obs bits, refuted by `lin_indep`+`2^b`.
           - If $r_1$ uses a 3rd extra wire $\alpha_1 \notin J \cup \{\beta_1, \beta_2\}$: $D \le 58$ impossible; for $D \ge 59$, the other argument of $r_1$ must use obs (`o_{i_1}` or `r_0 = w_a`), `AND` fails at $2^b$/$B_1$, so $\alpha_1 = w_b \oplus o_{i_1}$ (killed with $\beta_1$ by `pair_00_B1 i_0 i_1` on $B_1$) or $\alpha_1 = w_b \oplus w_a$ (at $w^* = \mathrm{allOnes} \oplus 2^a \in H$, $\alpha_1 = 1$ AND $\beta_1 \oplus \beta_2 = w^*_{k_0} = 1$, so $\ge 2$ extra wires are `true`!).
         - In (1) or (2): $\alpha_0 \neq \beta$ (else $o_{i_0} = w_a \oplus w_{k_0}$ or $w_a \oplus w_{k_0} \oplus w_m$, contradicting `not_zero_B0`). Look at $r_1$ (`w_b`):
           - If $r_1$ uses no 3rd extra wire $\alpha_1 \notin J \cup \{\beta, \alpha_0\}$: `AND` fails at $2^b$/$B_1$; `XOR` is linear in $\{o_i, w_m, w_{k_0}, w_a\}$ with $\le 2$ obs bits, refuted by `lin_indep`+`2^b`.
           - If $r_1$ uses a 3rd extra wire $\alpha_1 \notin J \cup \{\beta, \alpha_0\}$: $D \le 58$ impossible; for $D \ge 59$, $\alpha_1 \in \{w_b \oplus o_{i_1}, w_b \oplus w_a\}$: `w_b ⊕ o_{i_1}` is killed with $\alpha_0$ by `pair_00_B1 i_0 i_1`; `w_b ⊕ w_a` is killed with $\beta$ at $w^* = \mathrm{allOnes} \oplus 2^a \in H$ (in case (1), $\beta = w^*_{k_0} = 1, \alpha_1 = 1$) or at $w^* = \mathrm{allOnes} \oplus 2^a \oplus 2^{k_0} \in H$ (in case (2), $\beta = w^*_{k_0} \oplus w^*_m = 0 \oplus 1 = 1, \alpha_1 = 1$).

6. `[s6]` `[LEMMA]` `regime_card56_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → rs.prod ≤ 2 ^ 58 → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) → 2 ^ (S_guess c).card ≤ rs.prod → S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 56 → False`

   **Why massively simpler than the parent goal**: Fixes `|S_guess| = 56`, which uniquely rigidifies the entire circuit topology (`S_obs = {0..4}`, `c.size = 3`, `G_mix = univ`, `G_const = G_obs = G_guess = ∅`, all 3 gates are mixed outputs $a, b, c \ge 5$, `|J| = 56`), reducing to a clean 3-gate extension of `mixed_allThree_impossible`.

   **Complete Proof Sketch**:
   From `|S_obs| + |S_guess| + |S_mix| = 64`, `|S_obs| ≤ 5`, `|S_mix| ≤ |G_mix| ≤ c.size ≤ 3`, and `|S_guess| = 56`: we immediately force `|S_obs| = 5` (hence `S_obs = {0, 1, 2, 3, 4}`), `|S_mix| = 3`, `c.size = 3`, `G_mix = Finset.univ`, `G_const = G_obs = G_guess = ∅`, and `|J| = |guessInIndices c| = 56` (`S_guess ⊆ {5..63}`). Let the three gates `0, 1, 2` output distinct high bits $a, b, c \ge 5$.
   - **Gate 0 (`w_a`)**: `gate0_mixed_shape` + `gate0_extra_wire` yield $\alpha_0 \notin J$ with $U(w, \alpha_0) = w_a \oplus o_{i_0}$.
   - **Gate 1 (`w_b`)**: `gate1_mixed_decomp` + `gate1_extra_wire` yield $\alpha_1 \notin J$ with $U(w, \alpha_1) = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$, and $\alpha_1 \neq \alpha_0$ (by `obs_pair_xor_ne_bits` / `obs_ne_highBit`).
   - **Gate 2 (`w_c`)**: Every wire before Gate 2 is one of `o_i`, `w_m` ($m \in S_{\mathrm{guess}}$), `r_0 = w_a`, `r_1 = w_b`, $\alpha_0 = w_a \oplus o_{i_0}$, $\alpha_1 \in \{w_b \oplus o_{i_1}, w_b \oplus w_a\}$, or a third extra guess wire $\alpha_2 \notin J \cup \{\alpha_0, \alpha_1\}$.
     - **Case 6A (no third extra wire $\alpha_2$)**:
       - `AND(u, v)`: `w_m, w_a, w_b, w_b ⊕ w_a` all vanish at $2^c$; `o_i` fails by `not_one_B1`; $\alpha_0 = !o_{i_0}$ and $\alpha_1 = !o_{i_1}$ on $B_1$ fail by `not_zero_B1`.
       - `XOR(u, v)`: $w_c = L_{\mathrm{obs}}(o) \oplus L_{\mathrm{seed}}(w_m, w_a, w_b)$ with $|L_{\mathrm{obs}}| \le 2$ and every seed bit $\ge 5, \neq c$. On `seed64`, $L_{\mathrm{obs}}(o) \oplus \chi \cdot v_{\mathrm{hi}} = 0$ contradicts `lin_indep` unless `obsMask L_obs = 0` and $\chi = 0$, leaving $w_c = L_{\mathrm{seed}}(w_m, w_a, w_b)$, refuted at $w = 2^c$ ($1 = 0$).
     - **Case 6B (uses a third extra wire $\alpha_2 \notin J \cup \{\alpha_0, \alpha_1\}$)**:
       Since Gate 2 is in `G_mix`, its other argument $X$ must satisfy `wireUsesObs c X`, so $X \in \{o_{i_2}, w_a, w_b\}$. `AND` fails on `not_one_B1` ($X = o_{i_2}$) or at $2^c$ ($X \in \{w_a, w_b\}$). Hence Gate 2 is `XOR`, giving $U(w, \alpha_2) \in \{w_c \oplus o_{i_2}, w_c \oplus w_a, w_c \oplus w_b\}$.
       Apply `digitBits_allOnes_forcing_k` with $M = 56, k = 2$ (`rs.prod ≤ 2^(56+2)`):
       - **If $D \le 58 = |J| + 2$**: `(Fin D) \ J` has cardinality $\le 2$, contradicting the three distinct elements $\alpha_0, \alpha_1, \alpha_2 \notin J$.
       - **If $D \ge 59 = |J| + 3$**: for every $w \in H = \{w : \forall m \in S_{\mathrm{guess}}, w_m = 1\}$, **at most one** of $\{U(w, \alpha_0), U(w, \alpha_1), U(w, \alpha_2)\}$ can be `true`! Check all four combinations of $(\alpha_1, \alpha_2)$:
         1. $\alpha_1 = w_b \oplus o_{i_1}$: pick $w \in B_1 \subseteq H$ with $o_{i_0}(w) = o_{i_1}(w) = 0$ (`pair_00_B1 i_0 i_1`) $\implies \alpha_0 = \alpha_1 = \mathrm{true}$.
         2. $\alpha_2 = w_c \oplus o_{i_2}$: pick $w \in B_1 \subseteq H$ with $o_{i_0}(w) = o_{i_2}(w) = 0$ (`pair_00_B1 i_0 i_2`) $\implies \alpha_0 = \alpha_2 = \mathrm{true}$.
         3. $\alpha_1 = w_b \oplus w_a, \alpha_2 = w_c \oplus w_a$: at $w^* = \mathrm{allOnes} \oplus 2^a \in H$, $\alpha_1 = 1 \oplus 0 = \mathrm{true}$ and $\alpha_2 = 1 \oplus 0 = \mathrm{true}$.
         4. $\alpha_1 = w_b \oplus w_a, \alpha_2 = w_c \oplus w_b$: at $w^* = \mathrm{allOnes} \oplus 2^b \in H$, $\alpha_1 = 0 \oplus 1 = \mathrm{true}$ and $\alpha_2 = 1 \oplus 0 = \mathrm{true}$.
       All four cases contradict the at-most-one-true bound!

7. `[s7]` `[ELEM]` Combine `s1`–`s6` to discharge `¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)`.

   From `s1`, obtain `rs, hprod_le, c, hsize, hinv`. From `s2`, obtain `hobs : DecObsProps11 (decorationObs 1 1)`. From `s3 hobs hprod_le hsize hinv`, obtain `hinj, hnonconst, hcap, hobsSub, hcase`. Split on `hcase : (S_guess c).card = 58 ∨ (S_guess c).card = 57 ∨ (S_guess c).card = 56` and close the three branches immediately using `s4`, `s5`, and `s6`.

## 4. Supporting Evidence & Positive Test Cases
All empirical calculations below were executed via Python scripts (`scratch/analyze_1_1.py`, `scratch/verify_all_lemmas.py`, `scratch/verify_minimal_props.py`, `scratch/evidence_tables.py`) whose `decorationSeed` implementation was first verified bit-for-bit against `obsTable` in `Minecraft/Decoration/Example_1_0.lean` at `(1, 0)` (exact match on all checked indices $r \in \{0, 1, 2, 3, 31, 32, 63\}$).

### Table 1: Concrete evaluations of `decorationObs 1 1 (seed64 r)`
| $r$ | `seed64 r` (hex) | `decorationObs 1 1 (seed64 r)` (hex) | `w[0..4]` | `obs[0..4]` |
|---:|---|---|---:|---:|
| 0 | `0x0000000000000000` | `0xa7b093feab808800` | `00000` | `00000` |
| 1 | `0x0000000000000001` | `0x85f052765e32b1c1` | `00001` | `00001` |
| 2 | `0x0000000000000002` | `0xff4313730d9dcc62` | `00010` | `00010` |
| 3 | `0x0000000000000003` | `0x736ccb7d7e8c6843` | `00011` | `00011` |
| 15 | `0x000000000000000f` | `0x0e407956f71fad4f` | `01111` | `01111` |
| 16 | `0x0000000000000010` | `0x59de1881162451f0` | `10000` | `10000` |
| 31 | `0x000000000000001f` | `0xfe791cea328539bf` | `11111` | `11111` |
| 32 | `0xffffffffffffffff` | `0x047c8f328c29847f` | `11111` | `11111` |
| 33 | `0xfffffffffffffffe` | `0x7c9a31040fd6ef9e` | `11110` | `11110` |
| 47 | `0xfffffffffffffff0` | `0xc02643747a280a70` | `10000` | `10000` |
| 48 | `0xffffffffffffffef` | `0x748a3353a0d8be8f` | `01111` | `01111` |
| 63 | `0xffffffffffffffe0` | `0xaeb59e2ee1f8a540` | `00000` | `00000` |

### Table 2: GF(2) Linear Independence & 10-Field `DecObsProps11` Verification for `(1, 1)`
- `obsTable11` ($64 \times 64$ over $\mathbb{F}_2$): **rank = 64** (invertible; exact inverse `dualRows11` computed and verified: `XOR_{r : dualRows11[j]_r = 1} obsTable11[r] = 2^j` for all $j \in \{0..63\}$).
- Nonzero nullspace vectors of the $64 \times 66$ matrix `[obsTable11, 1, v_hi]`:
  - `(c1 = 1, chi = 0)`: `u64Cert = 0x3f5b2c08dc204ae4#64`, obs weight = **28**, total weight = **29**, first 7 set bits `[2, 5, 6, 7, 9, 11, 14]`.
  - `(c1 = 0, chi = 1)`: `u65Cert = 0x7128f21c65f8eef5#64`, obs weight = **35**, total weight = **36**, first 7 set bits `[0, 2, 4, 5, 6, 7, 9]`.
  - `(c1 = 1, chi = 1)`: `u64Cert ^^^ u65Cert = 0x4e73de14b9d8a411#64`, obs weight = **31**, total weight = **33**, first 7 set bits `[0, 4, 10, 13, 15, 19, 20]`.
  - Minimum total nullspace weight = **29** $\gg 6$.
- All 10 fields of `DecObsProps11` verified with **0 failures** across all $64^2$ / $64^3$ tuples:
  `low_lt5` (PASS), `lin_indep` (PASS), `pair_11_B0` (PASS), `pair_00_B0` (PASS), `pair_01_B0` (PASS), `pair_11_B1` (PASS), `pair_00_B1` (PASS), `pair_01_B1` (PASS), `half0_xor2_ne_vhi` (PASS), `seed64_and_xor_pair` (PASS).

### Table 3: Concrete Verification of Generalized `digitBits_allOnes_forcing_k` ($k = 2$)
| `rs` | `rs.prod` | Bound $2^{M+2}$ | `digitWidth rs` | $M$ | $J$ | Matching $g$ | Max extra 1-bits | Bound $\le 1$ |
|---|---:|---:|---:|---:|---|---:|---:|---|
| `[3, 3, 3]` | 27 | $2^5 = 32$ | 6 ($\ge M+3$) | 3 | `{0, 2, 4}` | 1 | 0 | PASS |
| `[3, 3, 3]` | 27 | $2^5 = 32$ | 6 ($\ge M+3$) | 3 | `{0, 1, 2}` | 0 | — | PASS |
| `[3, 3, 3]` | 27 | $2^5 = 32$ | 6 ($\ge M+3$) | 3 | `{1, 3, 5}` | 1 | 0 | PASS |
| `[5, 3]` | 15 | $2^4 = 16$ | 5 ($\ge M+3$) | 2 | `{0, 1}` | 3 | 1 | PASS |
| `[5, 3]` | 15 | $2^4 = 16$ | 5 ($\ge M+3$) | 2 | `{0, 3}` | 2 | 1 | PASS |
| `[5, 3]` | 15 | $2^4 = 16$ | 5 ($\ge M+3$) | 2 | `{1, 4}` | 2 | 1 | PASS |
| `[5, 3]` | 15 | $2^4 = 16$ | 5 ($\ge M+3$) | 2 | `{2, 3}` | 1 | 0 | PASS |

## 5. Adversarial Refutation & Falsification Attempts
We actively attacked every step of our proof on degenerate inputs, non-power-of-two mixed-radix lists, dummy mixed gates, and low-bit collisions, catching and resolving **six** subtle pitfalls before finalizing the plan:

1. **Attack 1 — `o_l ∧ (o_i ⊕ o_j) = 0` on $B_0$ alone (32 seeds)**:
   By birthday calculation, $(3/4)^{32} \cdot 64 \cdot \binom{64}{2} \approx 12$ triples should vanish on $B_0$. Python confirmed **10 failing triples** on $B_0$!
   *Resolution*: Never test `o_l ∧ (o_i ⊕ o_j) = 0` on $B_0$ alone. In `s4` (Subcase 4A-i, Type ii, `r = g1 ⊕ w_m`), `g1 = w_a ⊕ w_m` vanishes on **all 64 seeds** of `seed64` (both $B_0$ and $B_1$), where `seed64_and_xor_pair` was verified with **0 failures**! And top-gate `AND` circuits are refuted on $B_1$ (never $B_0$).

2. **Attack 2 — Restricting $B_0$ by two low bits (`not_zero_B0_quarter`, 8 seeds)**:
   If $|S_{\mathrm{guess}} \cap \{0..4\}| = 2$, clearing both low bits leaves only 8 seeds in $B_0$, and Python confirmed **3 failing `(l1, l2, i)` triples** where `o_i = 0` on all 8 seeds!
   *Resolution*: Never rely on a quarter-cube of $B_0$. Whenever $|S_{\mathrm{guess}} \cap \{0..4\}| = 2$, counting forces $|S_{\mathrm{obs}}| = 3, |S_{\mathrm{guess}}| = 58, |S_{\mathrm{mix}}| = 3, G_{\mathrm{mix}} = \{0, 1, 2\}$, so Gate 0 directly gives `boolBin isXor o_i w_m = w_a` ($m \neq a$), which is killed unconditionally by $2^a$ (`AND`) and `obs_xor_ne_bits` (`XOR`) using only `not_zero_B0` and `lin_indep`.

3. **Attack 3 — Dummy mixed gate outputting a low bit $l_0 < 5$**:
   A circuit can syntactically put $l_0 < 5$ into `S_mix` via a dummy mixed gate such as `r_0 = o_{l_0} ⊕ (g_0 ⊕ g_0)` or `r_0 = o_{l_0} ∧ 1`, which evaluates semantically to $w_{l_0} = o_{l_0}$ and escapes high-bit tests!
   *Resolution*: Handled explicitly everywhere $|S_{\mathrm{obs}}| \le 4$:
   - In `s4` (Subcase 4A-i), pigeonhole on $|S_{\mathrm{obs}}| + |S_{\mathrm{mix}}| = 6 > 5$ guarantees an output $a \in S_{\mathrm{mix}}$ with $a \ge 5$, and we refute the entire 3-gate circuit computing $w_a$ regardless of what other gates output.
   - In `s4` (Subcase 4B-ii, `|G_mix| = 2, S_guess ⊆ {5..63}`), we pick $b \in S_{\mathrm{mix}}$ with $b \ge 5$ and collapse all guess wires + $\gamma$ to `0` on $B_0$ and $2^b$.
   - In `s5` (Subcase 5A-ii, $l_0 \in S_{\mathrm{mix}}$), the gate outputting $l_0$ evaluates to $w_{l_0} = o_{l_0}$, which is literally an observation bit, so the other two mixed gates (outputting distinct $p, q \ge 5$) still force two distinct extra wires $\alpha_1, \alpha_2 \notin J$!

4. **Attack 4 — $i_0 = l_0$ collision when $l_0 \in S_{\mathrm{guess}} \cap \{0..4\}$**:
   When $l_0 \in S_{\mathrm{guess}} \cap \{0..4\}$, `not_one_B1_half` (`∃ w ∈ B1, w_{l_0} = 1 ∧ o_{i_0}(w) = 0`) and `not_zero_B0_half` (`∃ w ∈ B0, w_{l_0} = 0 ∧ o_{i_0}(w) = 1`) are **FALSE** when $i_0 = l_0$ (since $o_{l_0} = w_{l_0}$)!
   *Resolution*: Handled algebraically without any table lookup!
   - In `s5` (Subcase 5A-i, $D \ge 59$): when $i_0 = l_0$, test $U(w^*, \alpha_0) = w^*_a \oplus w^*_{l_0}$ at $w^* = \mathrm{allOnes} \oplus 2^a$: every $m \in S_{\mathrm{guess}}$ (including $l_0$) has $w^*_m = 1$ while $w^*_a = 0$, giving $U(w^*, \alpha_0) = 1$, contradicting `digitBits_allOnes_forcing_k`.
   - In `s4` (Subcase 4B-ii, `|G_mix| = 2, l_0 ∈ S_guess`): when $i_0 = l_0$, test $w_a = o_{l_0} \oplus Y$ at $w = 2^a$: $o_{l_0}(2^a) = w_{l_0}(2^a) = 0$ and $Y(2^a) = 0$, giving $1 = 0$.

5. **Attack 5 — Two non-obs extra wires in `s6` (`D ≥ 59`, `rs = [3, 3, 3, 2^53]`)**:
   In `s6` ($|S_{\mathrm{guess}}| = 56, D \ge 59$), if $\alpha_0 = w_a \oplus o_{i_0}$, $\alpha_1 = w_b \oplus w_a$, $\alpha_2 = w_c \oplus w_a$ (or $w_c \oplus w_b$), then on all of $B_1$ we have $\alpha_1 = \alpha_2 = 0$, so at most ONE extra wire ($\alpha_0$) is `true` on $B_1$ — $B_1$ alone does NOT refute this!
   *Resolution*: Flip $w_a$ (or $w_b$) to `0` while keeping all $m \in S_{\mathrm{guess}}$ equal to `1`: at $w^* = \mathrm{allOnes} \oplus 2^a \in H$ (or $\mathrm{allOnes} \oplus 2^b \in H$), BOTH $\alpha_1 = 1$ and $\alpha_2 = 1$ simultaneously, contradicting `digitBits_allOnes_forcing_k` ($k = 2$) without even evaluating `obs(w*)`!

6. **Attack 6 — `r_0 = o_{i_0} ∧ α_0`, `r_1 = r_0 ⊕ w_m = w_a`, `r_2 = r_1 ⊕ α_0 = w_b` in `s5` (`D = 58`)**:
   On all 64 seeds of `seed64`, $r_0 = w_a \oplus w_m = 0$ and $\alpha_0 = w_a \oplus w_b = 0$, so ALL 64 test seeds satisfy both equations!
   *Resolution*: Test $r_1 = w_a$ algebraically at $w = 2^a \oplus 2^b$ (where $w_a = w_b = 1, w_m = 0 \implies \alpha_0 = 0 \implies r_1 = 0 \neq 1 = w_a$)! Similarly `u' = w_{m'}` is refuted at $w = 2^a$.

## 6. Freshness & Anti-Recycling Audit
- **Prior attempts / retired subgoals**: None (`Proof Attempts: 0`, `Decomposition Attempts: 0`; §6 and §9 of `context.md` are empty).
- **Accessible nodes / siblings**: `--action=get_accessible_nodes` returned an empty list; no unproved sibling is cited or depended upon.
- **Public library citations**: All cited declarations (`circuitDecoder_bitVec_iff`, `concreteUFast_gf2Fast`, `decorationSeed_xor_mask_setWidth`, `gf2Dot_*`, `digitBits_*`, `inputWires_*`) were verified directly in the workspace `.lean` files.
- **No recycling**: All five `[LEMMA]` steps (`s2`–`s6`) are fresh, self-contained, and strictly smaller than the target goal.

## 7. Open Risks
- **Kernel evaluation speed of Fields 9 and 10 in `s2`**: `half0_xor2_ne_vhi` and `seed64_and_xor_pair` run `orMaskList` over $64 \times 64 = 4096$ pairs `(i, l)` across 64 rows ($262{,}144$ bit checks). If a single `decide +kernel` call hits heartbeats, the prover for `s2` can batch `i` into 4 or 8 chunks of 8–16 indices (matching `obsTable_eq_00_16` in `Example_1_0.lean`) or precompute the transposed column vector `obsCols : Vector u64 64` so each check is a 64-bit bitwise word op.
- **Proof length of `s4` and `s5`**: `s4` (`|S_guess| = 58`) and `s5` (`|S_guess| = 57`) each have several cleanly separated sub-regimes (e.g., `|G_guess| = 0` vs `|G_guess| ≥ 1` in `s4`, and `5A` / `5B-1..4` in `s5`); downstream planners for `s4` and `s5` can subdivide them further along those exact sub-regime boundaries into 3–4 parallel children each.
- **Tool availability note**: Both `lean_search_tool_bin` (network blocked in sandbox) and `lean_verifier_tool_bin` (`lake` not accessible in sandbox) were unavailable during this planning phase; every Lean signature cited in `s1`–`s7` was verified directly against the repository source files (`Definition.lean`, `SeedSpace.lean`, `Unranker.lean`, `CircuitIR.lean`, `Example_1_0.lean`).
