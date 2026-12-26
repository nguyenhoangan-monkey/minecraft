# Blueprint: card57_allMix_impossible
Revision: 1

## 1. Statement
We must prove:
```lean
theorem card57_allMix_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGc : (G_const c).card = 0) (hGo : (G_obs c).card = 0) (hGg : (G_guess c).card = 0)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
```
In plain mathematics: let `obs : u64 → u64` satisfy the 10-field empirical and 2-adic specification `DecObsProps11`, and let `c` be an inverting GF(2) circuit of size `c.size ≤ 3` over 64 observation bits and `D := digitWidth rs` mixed-radix guess bits, with injective non-constant outputs, `S_obs c = {0, 1, 2, 3, 4}`, `|S_guess c| = 57`, `|S_mix c| = 2`, and **every gate mixed** (`|G_const c| = |G_obs c| = |G_guess c| = 0`). Assume the $k = 1$ mixed-radix all-ones forcing property `hforce1` holds for every 57-element subset `J ⊆ Fin D`. Then no such circuit exists (`False`).

**Calibration**: This is a substantial, multi-case 3-gate circuit-complexity refutation comparable in total volume to `mixed_allThree_impossible` plus two helper-gate regimes in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean), and strictly harder than the single-topology case `(0, 1)` because allowing one non-output mixed helper gate opens both `(0, 2)` and `(1, 2)` (with the helper gate's guess wire either inside or outside `J`, and either `AND` or `XOR`). It naturally partitions into **five genuinely independent, parallel subgoals** (`s3`–`s7`), each fixing a single rigid gate-0/output/forcing configuration (~90–200 lines of formalization each), with difficulty genuinely distributed across them.

## 2. Strategy
Because every gate is mixed (`G_mix c = Finset.univ`) and `|S_mix c| = 2 ≤ c.size ≤ 3`, the two mixed outputs $a, b \ge 5$ sit at gates $r_a < r_b < c.\mathrm{size} \le 3$, and the 57 direct guess-input outputs biject onto $J := \mathrm{guessInIndices}\ c$ with $|J| = 57$. Unpacking Gate 0 once as $\mathrm{boolBin}\ \mathrm{isXor}_0\ o_{i_0}\ (W.\mathrm{digit}\ w\ \alpha_0)$ and specializing `hforce1` at $J$ splits the problem exhaustively into two top-level regimes:
1. **$r_a = 0$ (covering both `(0, 1)` and `(0, 2)`, and both `c.size = 2` and `c.size = 3`)**: Gate 0 outputs $w_a$, immediately forcing `isXor₀ = true`, $\alpha_0 \notin J$, and $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus o_{i_0}$, which kills the all-ones forcing branch inline on $B_1$ via `pair_00_B1` and leaves only $D \le 58$ (`s3`, where $\alpha_0$ is unique outside $J$).
2. **$r_a = 1, r_b = 2$ (`c.size = 3`, Gate 0 is a mixed helper)**: splits cleanly into $\alpha_0 \in J$ (`s4`, where Gate 1 is forced to read an extra wire $\alpha_1 \notin J$ and Gate 2 collapses on $B_0 \cup \{2^b\}$), $\alpha_0 \notin J$ under all-ones forcing (`s5`, where Gate 1 alone is refuted on $H = \{w : \forall j \in J, W.\mathrm{digit}\ w\ j = 1\}$), and $\alpha_0 \notin J$ under $D \le 58$ for `isXor₀ = false` (`s6`, resolved via $B_0 \cup \{2^b\}$ and test seeds $2^a, 2^a \oplus 2^b$) and `isXor₀ = true` (`s7`, unified into a 6-shape linear/AND-factor family).

Difficulty is genuinely distributed across the five independent subgoals (`s3`–`s7`), so no single step is tagged `[CRUX]`. Architecture and wire-classification lemmas are adapted from [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) and the parent blueprint [nodes/regime_card57_impossible/scratch/blueprint.md](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/regime_card57_impossible/scratch/blueprint.md).

## 3. Proof

### Shared Bedrock Corollaries of `DecObsProps11` (used across `s2`–`s7`)
Each of the following abstract lemmas depends only on the 10 fields of `DecObsProps11` and `gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit` (from `Minecraft/Computability/CircuitIR.lean`):

- **Single-bit non-constancy on $B_0$ and $B_1$**:
  - `not_zero_B0 i`: `∃ r : Fin 32, (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true` $\Leftarrow$ `(hobs.pair_11_B0 i i).1`.
  - `not_one_B0 i`: `∃ r : Fin 32, (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = false` $\Leftarrow$ `(hobs.pair_00_B0 i i).1`.
  - `not_zero_B1 i`: `∃ r : Fin 32, (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = true` $\Leftarrow$ `(hobs.pair_11_B1 i i).1`.
  - `not_one_B1 i`: `∃ r : Fin 32, (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false` $\Leftarrow$ `(hobs.pair_00_B1 i i).1`.
  Note that for every $k \in \mathrm{Fin}\ 64$ with $5 \le k.\mathrm{val}$ and every $r : \mathrm{Fin}\ 32$:
  - `(BitVec.ofNat 64 r.val).getLsbD k.val = false` (since $r.\mathrm{val} < 32 = 2^5 \le 2^{k.\mathrm{val}}$);
  - `(BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true` (since `true ^^ false = true`);
  - `(seed64 s).getLsbD k.val = decide (32 ≤ s.val)` for every $s : \mathrm{Fin}\ 64$.

- **Elementary seed-bit barriers**:
  - `obs_and_ne_highBit i k Y` ($5 \le k.\mathrm{val}$): `¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD k.val`.
    *Proof*: Instantiate at `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val` from `not_one_B1 i`: `false && Y w = false ≠ true = w_k`.
  - `highBit_ne_bit_and` ($m \neq k$): `¬ ∀ w : u64, w.getLsbD k.val = (w.getLsbD m.val && Y w)`.
    *Proof*: Instantiate at `w := BitVec.twoPow 64 k.val`: `true = (false && Y w) = false`.
  - `obs_ne_xor_highBits i a m` ($5 \le a.\mathrm{val}, 5 \le m.\mathrm{val}$): `¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)`.
    *Proof*: Instantiate at `w := BitVec.ofNat 64 r.val` from `not_zero_B0 i`: `true = (false ^^ false) = false`.

- **Universal linear-form barrier `obs_linear_ne_highBit`**:
  For any $k \in \mathrm{Fin}\ 64$ with $5 \le k.\mathrm{val}$, $L : \mathrm{List}(\mathrm{Fin}\ 64)$ with $L.\mathrm{length} \le 4$, $b : \mathrm{Bool}$, and $T : \mathrm{List}(\mathrm{Fin}\ 64)$ with $\forall t \in T, 5 \le t.\mathrm{val} \land t \neq k$:
  $$\neg \forall w : u64,\; w.\mathrm{getLsbD}\ k.\mathrm{val} = L.\mathrm{foldr}\ (\lambda i\, \mathrm{acc} \Rightarrow (\mathrm{obs}\ w).\mathrm{getLsbD}\ i.\mathrm{val} \oplus \mathrm{acc})\ \bigl(T.\mathrm{foldr}\ (\lambda t\, \mathrm{acc} \Rightarrow w.\mathrm{getLsbD}\ t.\mathrm{val} \oplus \mathrm{acc})\ b\bigr).$$
  *Full bedrock proof*:
  1. Show by induction on $L$ that `gf2InnerProduct (obsMask L) v ^^ c = L.foldr (fun i acc => v.getLsbD i.val ^^ acc) c` (using `gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit`) and `wt(obsMask L) ≤ L.length ≤ 4`.
  2. Show by induction on $T$ that for any `v : Bool`, `T.foldr (fun _ acc => v ^^ acc) b = (decide (T.length % 2 = 1) && v) ^^ b`.
  3. On `w := seed64 s` ($s : \mathrm{Fin}\ 64$), both $w_k$ and every $w_t$ ($t \in T$) equal `v := decide (32 ≤ s.val)`. Setting `chi := decide (T.length % 2 = 0)`, the hypothesis gives for every $s : \mathrm{Fin}\ 64$:
     `(gf2InnerProduct (obsMask L) (obs (seed64 s)) ^^ b ^^ (chi && decide (32 ≤ s.val))) = false`.
  4. Since `wt(obsMask L) + b.toNat + chi.toNat ≤ 4 + 1 + 1 = 6`, `hobs.lin_indep` yields `obsMask L = 0`, `b = false`, and `chi = false`.
  5. From `obsMask L = 0` and `gf2Dot_obsMask`, for EVERY `w : u64`:
     `L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) false = gf2InnerProduct 0#64 (obs w) = false`.
  6. Substituting `b = false` and step 5 into the hypothesis at `w := BitVec.twoPow 64 k.val`:
     - LHS is `(BitVec.twoPow 64 k.val).getLsbD k.val = true`.
     - For every $t \in T$, $t \neq k$ implies `(BitVec.twoPow 64 k.val).getLsbD t.val = false`, so by induction on $T$, `T.foldr (fun t acc => w_t ^^ acc) false = false`.
     - Thus `true = false`, contradiction. (Works even when `L` or `T` contains duplicate elements!)

- **Universal $B_0 \cup \{2^b\}$ low-degree barrier `B0_twoPow_obs_shape_impossible`**:
  Let $b \in \mathrm{Fin}\ 64$ with $5 \le b.\mathrm{val}$, and let $S_b(w) :\equiv (\exists r : \mathrm{Fin}\ 32,\; w = \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}) \lor w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$. Then $w_b$ cannot agree on $\{w \mid S_b(w)\}$ with any of the five functions:
  1. `fun _ => false`: evaluate at `w = BitVec.twoPow 64 b.val` (`true = false`).
  2. `fun w => (obs w).getLsbD i.val`: evaluate at `not_zero_B0 i` (`false = true`).
  3. `fun w => (obs w).getLsbD i.val ^^ (obs w).getLsbD j.val`:
     - if $i = j$: equals `false`, evaluate at `BitVec.twoPow 64 b.val` (`true = false`);
     - if $i \neq j$: evaluate at `hobs.pair_01_B0 i j hij` (`false = (false ^^ true) = true`).
  4. `fun w => (obs w).getLsbD i.val && (obs w).getLsbD j.val`: evaluate at `hobs.pair_11_B0 i j` (`false = (true && true) = true`).
  5. `fun w => ((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val`:
     - if $i \neq l$: evaluate at `hobs.pair_01_B0 i l hil` (`false = ((false && o_j) ^^ true) = true`);
     - if $i = l$ and $j \neq l$: evaluate at `hobs.pair_01_B0 j l hjl` (`false = ((o_i && false) ^^ true) = true`);
     - if $i = l$ and $j = l$: `(o_l && o_l) ^^ o_l = false`, evaluate at `BitVec.twoPow 64 b.val` (`true = false`).

---

### Proof Steps

1. `[s1]` `[ELEM]` Establish the rigid all-mixed circuit structure, the guess-input bijection $J := \mathrm{guessInIndices}\ c$ ($|J| = 57$), the ordered mixed output gates $r_a < r_b < c.\mathrm{size} \le 3$, and Gate 0's exact binary formula.

   Let `D := digitWidth rs`, `W := hinv.witness`, and `J := guessInIndices c`.
   - **All gates are mixed and `c.size ∈ {2, 3}`**:
     Using `Finset.card_filter_add_card_filter_not` on `Fin c.size` (identical to `gate_classes_card` in `Example_1_0.lean` lines 2032–2045):
     `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size`.
     From `hGc`, `hGo`, `hGg`, `(G_mix c).card = c.size = Fintype.card (Fin c.size)`, so `G_mix c = Finset.univ` (`Finset.eq_univ_of_card`), i.e., **`hGmix : ∀ r : Fin c.size, r ∈ G_mix c`**.
     By `S_mix_card_le` (`Finset.card_le_card_of_injOn` using `hinj` and `Wire.gate.inj`), `2 = (S_mix c).card ≤ (G_mix c).card = c.size ≤ 3`, so `2 ≤ c.size` and `c.size ≤ 3`.
   - **Direct guess-input bijection `J.card = 57` and high-bit membership**:
     Since `(G_guess c).card = 0`, `G_guess c = ∅` (`Finset.card_eq_zero`), so every `k ∈ S_guess c` satisfies `∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)` (`S_guess_is_guess_input`).
     By `Finset.card_bij` (`guessInIndices_card_eq`, `Example_1_0.lean` lines 2157–2175), **`hJcard : J.card = (S_guess c).card = 57`**.
     For every `j ∈ J`, unpacking `Finset.mem_filter` gives `m : Fin 64` with `c.outputs m = .input (Fin.natAdd 64 j)`. Its wire support is `{Fin.natAdd 64 j}` (index `64 + j.val ≥ 64`), so `m ∈ S_guess c`, hence:
     - `m ∉ S_obs c = {0, 1, 2, 3, 4}` (since `m ∈ S_guess c` has `¬ wireUsesObs`, whereas `S_obs c` has `wireUsesObs`), so **`5 ≤ m.val`**;
     - `m ∉ S_mix c` (since `S_mix c` has `wireUsesObs`), so `m ≠ a` and `m ≠ b` for any `a, b ∈ S_mix c`;
     - `∀ w : u64, W.digit w j = w.getLsbD m.val` (from `W.tr_guess` and `W.tr_output`).
   - **Ordered mixed output gates `r_a < r_b`**:
     By `Finset.card_eq_two.mp hmix2`, there exist `x, y : Fin 64` with `x ≠ y` and `S_mix c = {x, y}`. Both `x, y ∈ S_mix c` satisfy `wireUsesGuess`, so neither lies in `S_obs c = {0, 1, 2, 3, 4}`, hence `5 ≤ x.val` and `5 ≤ y.val`. By `S_mix_output_is_gate`, there exist `rx, ry : Fin c.size` with `c.outputs x = .gate rx` and `c.outputs y = .gate ry`; by `hinj` and `x ≠ y`, `rx ≠ ry`. Swapping `(x, rx)` and `(y, ry)` if `ry.val < rx.val`, we obtain `a, b : Fin 64` and `r_a, r_b : Fin c.size` with:
     `5 ≤ a.val`, `5 ≤ b.val`, `a ≠ b`, `r_a.val < r_b.val`, `c.outputs a = .gate r_a`, `c.outputs b = .gate r_b`.
     Since `r_a.val < r_b.val < c.size ≤ 3`, we have **`r_a.val = 0 ∨ (r_a.val = 1 ∧ r_b.val = 2 ∧ c.size = 3)`**, and in the `r_a.val = 0` branch `1 ≤ r_b.val`.
   - **Gate 0's binary shape**:
     Let `g0 : Fin c.size := ⟨0, by omega⟩`. Since `g0 ∈ G_mix c`, `gf2_gate_nonempty_cases` gives `isXor₀ : Bool` and wires `v, v'` strictly before Gate 0 (`∀ k, v = .gate k → k.val < 0`, impossible!) with `wireSupport (.gate g0) = wireSupport v ∪ wireSupport v'` and `∀ x, trace x (.gate g0) = boolBin isXor₀ (trace x v) (trace x v')`. Hence both `v` and `v'` are `.input` wires. Because `g0 ∈ G_mix c` uses both obs (`< 64`) and guess (`≥ 64`), one is `.input (Fin.castAdd D i₀)` and the other is `.input (Fin.natAdd 64 α₀)`. Using `boolBin_comm`, we get `isXor₀ : Bool`, `i₀ : Fin 64`, `α₀ : Fin D` such that:
     $$\forall w : u64,\; W.\mathrm{tr}\ w\ (\mathrm{.gate}\ g_0) = \mathrm{boolBin}\ \mathrm{isXor}_0\ ((\mathrm{obs}\ w).\mathrm{getLsbD}\ i_0.\mathrm{val})\ (W.\mathrm{digit}\ w\ \alpha_0).$$
   - **Specialize `hforce1`**:
     Applying `hforce1 J hJcard` yields `hforceJ : D ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e : Fin D, e ∉ J → digitBits rs g e = false`.

2. `[s2]` `[ELEM]` In the `r_a.val = 0` branch, deduce `α₀ ∉ J` and `∀ w, W.digit w α₀ = w_a ⊕ o_{i₀}(w)`, and discharge the all-ones forcing disjunct of `hforceJ` inline on $B_1$.

   Assume `r_a.val = 0` (so `r_a = g0`, `c.outputs a = .gate g0`, and `∀ w, w_a = boolBin isXor₀ (o_{i₀}(w)) (W.digit w α₀)`).
   - If `isXor₀ = false`: `w_a = o_{i₀}(w) && W.digit w α₀`, contradicted immediately by `obs_and_ne_highBit hobs i₀ a ha5` (`hobs.pair_00_B1 i₀ i₀`).
   - Hence `isXor₀ = true`, so `∀ w, W.digit w α₀ = (w_a ^^ o_{i₀}(w))` (by `bool_xor_eq_right`).
   - If `α₀ ∈ J`: then `∃ m, 5 ≤ m.val ∧ ∀ w, W.digit w α₀ = w_m`, giving `∀ w, o_{i₀}(w) = (w_a ^^ w_m)`, contradicted by `obs_ne_xor_highBits hobs i₀ a m ha5 hm5` (`hobs.pair_11_B0 i₀ i₀`).
   - Thus **`hα₀_notJ : α₀ ∉ J`** and **`hα₀_val : ∀ w, W.digit w α₀ = (w_a ^^ o_{i₀}(w))`**.
   - Now split on `hforceJ`:
     - If the right disjunct (`hzero`, all-ones forcing) holds: let `r : Fin 32` be from `hobs.pair_00_B1 i₀ i₀`, and set `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`. Every `j ∈ J` satisfies `W.digit w j = w_m = true` (since `5 ≤ m.val`), so `hzero (W.guess w)` forces `W.digit w α₀ = false`. Yet `W.digit w α₀ = (w_a ^^ o_{i₀}(w)) = (true ^^ false) = true`, contradiction.
     - Otherwise `hD : D ≤ 58` holds; dispatch to `s3`!

3. `[s3]` `[LEMMA]` `card57_allMix_gate0Out_D58_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) {a b i₀ : Fin 64} {r_b : Fin c.size} {α₀ : Fin (digitWidth rs)}, DecObsProps11 obs → c.size ≤ 3 → (∀ r : Fin c.size, r ∈ G_mix c) → digitWidth rs ≤ 58 → (guessInIndices c).card = 57 → (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) → 5 ≤ a.val → 5 ≤ b.val → a ≠ b → (hr0 : 0 < c.size) → c.outputs a = Cslib.Circuits.Wire.gate ⟨0, hr0⟩ → 1 ≤ r_b.val → c.outputs b = Cslib.Circuits.Wire.gate r_b → α₀ ∉ guessInIndices c → (∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)) → False`

   **Why massively simpler than the parent goal**: Eliminates all-ones forcing, fixes `D ≤ 58` with the unique extra wire `α₀ ∉ J` explicitly solved as `w_a ⊕ o_{i₀}`, and eliminates the entire `r_a = 1` helper-gate regime; reduces directly to checking that no 1-gate or 2-gate circuit over `{o_i, w_m, w_a, w_a ⊕ o_{i₀}}` computes `w_b`.

   **Complete Bedrock Proof Sketch**:
   1. **Classification of wires strictly before Gate 1**: Let `v` be any wire with `∀ k, v = .gate k → k.val < 1`.
      - If `v = .gate k`, then `k = ⟨0, hr0⟩`, so `W.tr w v = w_a`.
      - If `v = .input ι`, either `ι = castAdd D i` (`W.tr w v = o_i(w)`) or `ι = natAdd 64 j`: if `j ∈ J` then `W.tr w v = w_m` (`5 ≤ m, m ≠ b`); if `j ∉ J` then `eq_of_two_notMem_of_card_le` (`J.card = 57, D ≤ 58`) forces `j = α₀`, so `W.tr w v = w_a ^^ o_{i₀}(w)`.
   2. **Helper A (AND-factor impossibility before Gate 1)**: No wire `v` strictly before Gate 1 satisfies `∀ w, w_b = (W.tr w v && Y w)`:
      - `o_i`: `not_one_B1 i` (`w_b = true, o_i = false`).
      - `w_m` (`m ≠ b`) or `w_a` (`a ≠ b`): evaluate at `BitVec.twoPow 64 b.val`.
      - `w_a ^^ o_{i₀}`: `not_zero_B1 i₀` (`w_b = w_a = o_{i₀} = true ⇒ true ^^ true = false`).
   3. **Helper B (Linearity before Gate 1)**: Every wire `v` strictly before Gate 1 has `L, T` with `L.length ≤ 1`, `∀ t ∈ T, 5 ≤ t.val ∧ t ≠ b`, and `∀ w, W.tr w v = L.foldr (o_i ⊕ ·) (T.foldr (w_t ⊕ ·) false)` (`[i]/[]`, `[]/[m]`, `[]/[a]`, `[i₀]/[a]`).
   4. **Helper C ($B_0 \cup \{2^b\}$ collapse before Gate 1)**: On $S_b = B_0 \cup \{2^b\}$, every bit $t \ge 5$ with $t \neq b$ vanishes (`w_m = w_a = false`), so every wire strictly before Gate 1 evaluates on $S_b$ to either `fun _ => false` or `fun w => o_p(w)`.
   5. **Case `r_b.val = 1`**: `gf2_gate_nonempty_cases` on `r_b ∈ G_mix c` gives `w_b = boolBin isXor₁ (W.tr w u₁) (W.tr w v₁)` with `u₁, v₁` strictly before Gate 1.
      - `isXor₁ = false`: contradicted by Helper A on `u₁`.
      - `isXor₁ = true`: Helper B yields `w_b` linear with `|L| ≤ 2 ≤ 4`, `const = false`, all `t ∈ T` having `5 ≤ t ∧ t ≠ b`; contradicted by `obs_linear_ne_highBit`.
   6. **Case `r_b.val = 2`** (`c.size = 3`): Unpack `g1 := ⟨1, _⟩` (`boolBin isXor₁ u₁ v₁`, `u₁, v₁` strictly before Gate 1) and `r_b = ⟨2, _⟩` (`boolBin isXor₂ u₂ v₂`, each of `u₂, v₂` either strictly before Gate 1 or equal to `.gate g1`).
      - `isXor₂ = false` (`AND`): if either `u₂` or `v₂` is strictly before Gate 1, Helper A refutes it (using `Bool.and_comm`). Thus `u₂ = v₂ = .gate g1`, so `∀ w, w_b = W.tr w (.gate g1) = boolBin isXor₁ (W.tr w u₁) (W.tr w v₁)`, which is refuted identically to the `r_b.val = 1` case above!
      - `isXor₂ = true`, `isXor₁ = true` (`XOR + XOR`): by Helper B, `g1` has `|L| ≤ 2`, so every wire before Gate 2 has `|L| ≤ 2`, hence `w_b = u₂ ^^ v₂` has `|L| ≤ 4`, `const = false`, all `t ∈ T` having `5 ≤ t ∧ t ≠ b`; refuted by `obs_linear_ne_highBit`.
      - `isXor₂ = true`, `isXor₁ = false` (`XOR + AND`): by Helper C, on $S_b$, `g1 = u₁ && v₁` evaluates to `false` or `o_p && o_q`. Hence `w_b = u₂ ^^ v₂` on $S_b$ is `false` (including `g1 ^^ g1`), `o_l`, `o_s ^^ o_t`, `o_p && o_q`, or `(o_p && o_q) ^^ o_l`; all five are refuted by `B0_twoPow_obs_shape_impossible`.

4. `[s4]` `[LEMMA]` `card57_allMix_out12_inJ_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) {a b i₀ m₀ : Fin 64} {isXor₀ : Bool}, DecObsProps11 obs → (hcsize : c.size = 3) → (∀ r : Fin c.size, r ∈ G_mix c) → (guessInIndices c).card = 57 → (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) → 5 ≤ a.val → 5 ≤ b.val → a ≠ b → 5 ≤ m₀.val → m₀ ≠ a → m₀ ≠ b → c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩ → c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩ → (∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) = boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD m₀.val)) → (digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) → False`

   **Why massively simpler than the parent goal**: Fixes `c.size = 3`, output positions `(1, 2)`, and Gate 0's guess input inside `J` (`g0 = boolBin isXor₀ o_{i₀} w_{m₀}` with known `m₀`), eliminating all `r_a = 0` cases and all `α₀ ∉ J` nonlinear interactions.

   **Complete Bedrock Proof Sketch**:
   1. Unpack Gate 1 (`⟨1, _⟩ ∈ G_mix c`, outputting `w_a`) via `gf2_gate_nonempty_cases`: `w_a = boolBin isXor₁ (W.tr w u₁) (W.tr w v₁)` with `u₁, v₁` strictly before Gate 1.
   2. **Step A (Gate 1 must read an extra wire `α₁ ∉ J`)**: Suppose for contradiction neither `u₁` nor `v₁` is `.input (natAdd 64 j)` with `j ∉ J`. Then each of `u₁, v₁` is `O i` (`o_i`), `M m` (`5 ≤ m, m ≠ a`), or `G0` (`boolBin isXor₀ o_{i₀} w_{m₀}`).
      - If `isXor₁ = false` (`AND`): `O i` fails by `not_one_B1 i`; `M m` fails at `2^a`; `(G0, G0)` gives `w_a = g0`, which fails at `2^a` if `isXor₀ = false` (`m₀ ≠ a`) and fails on $B_0$ by `not_zero_B0 i₀` if `isXor₀ = true` (`a, m₀ ≥ 5`).
      - If `isXor₁ = true` (`XOR`): since `⟨1, _⟩ ∈ G_mix c`, `(O, O)` and `(M, M)` are impossible. Checking the 4 symmetric mixed pairs:
        - `(G0, G0)`: `w_a = false`, fails at `2^a`.
        - `(O i, M m)`: `w_a = o_i ^^ w_m`, fails on $B_0$ by `not_zero_B0 i`.
        - `(G0, O i)`: if `isXor₀ = false`, on $B_0$ `w_a = w_{m₀} = false ⇒ o_i = false`, contradicts `not_zero_B0 i`; if `isXor₀ = true`, `w_a = o_{i₀} ^^ o_i ^^ w_{m₀}`, refuted by `obs_linear_ne_highBit` (`L = [i₀, i], T = [m₀], b = false`).
        - `(G0, M m)`: if `isXor₀ = false`, evaluate at `2^a` (`w_{m₀} = w_m = false ⇒ true = false`); if `isXor₀ = true`, on $B_0$ `w_a = w_{m₀} = w_m = false ⇒ o_{i₀} = false`, contradicts `not_zero_B0 i₀`.
   3. **Step B (Solve for `α₁ ∉ J`)**: WLOG (by `boolBin_comm`) `v₁ = .input (natAdd 64 α₁)` with `α₁ ∉ J`. Since `⟨1, _⟩ ∈ G_mix c` uses obs and `v₁` does not (`not_wireUsesObs_natAdd`), `u₁` must use obs, so `u₁` is either `O i₁` (`o_{i₁}`) or `G0` (`boolBin isXor₀ o_{i₀} w_{m₀}`).
      - `isXor₁ = false` (`AND`) fails in all three subcases: `O i₁` by `not_one_B1 i₁`; `G0` with `isXor₀ = false` at `2^a` (`m₀ ≠ a`); `G0` with `isXor₀ = true` on $B_1$ by `not_zero_B1 i₀` (`w_{m₀} = w_a = true ⇒ !o_{i₀}`).
      - Thus `isXor₁ = true`, and `∀ w, W.digit w α₁ = (w_a ^^ W.tr w u₁)`.
   4. **Step C (Split on `hforceJ`)**:
      - **All-ones forcing (`hzero`)**: On $B_1$, all `j ∈ J` are `true`, so `W.digit w α₁ = false`, forcing `W.tr w u₁ = w_a = true` on all of $B_1$: contradicts `not_one_B1 i₁` (`u₁ = O i₁`), `not_one_B1 i₀` (`u₁ = G0, isXor₀ = false`), or `not_zero_B1 i₀` (`u₁ = G0, isXor₀ = true`).
      - **`D ≤ 58`**: By `eq_of_two_notMem_of_card_le`, `α₁` is the unique element outside `J`. On $S_b = B_0 \cup \{2^b\}$, every $m \ge 5$ with $m \neq b$ (including $a$ and $m_0$) vanishes, so EVERY wire strictly before Gate 2 evaluates on $S_b$ to `false` (`M m`, `gate 1 = w_a`, `G0` when `isXor₀ = false`, `α₁` when `u₁ = G0` and `isXor₀ = false`) or `o_p` (`O i`, `G0` when `isXor₀ = true`, `α₁` in remaining cases). Hence Gate 2 (`boolBin isXor₂ u₂ v₂ = w_b`) evaluates on $S_b$ to `false`, `o_p`, `o_p ^^ o_q`, or `o_p && o_q`, all refuted by `B0_twoPow_obs_shape_impossible`.

5. `[s5]` `[LEMMA]` `card57_allMix_out12_outJ_forcing_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) {a i₀ : Fin 64} {α₀ : Fin (digitWidth rs)} {isXor₀ : Bool}, DecObsProps11 obs → (hcsize : c.size = 3) → (⟨1, by omega⟩ : Fin c.size) ∈ G_mix c → (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) → 5 ≤ a.val → c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩ → α₀ ∉ guessInIndices c → (∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀)) → (∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) → False`

   **Why massively simpler than the parent goal**: Eliminates Gate 2, bit `b`, and all `D ≤ 58` analysis completely; refutes Gate 1 (`w_a`) in one pass by restricting to the all-ones-on-$J$ slice $H$, where every wire before Gate 1 collapses to `{false, true, o_i}`.

   **Complete Bedrock Proof Sketch**:
   1. Define $H(w) :\equiv \forall j \in J,\; W.\mathrm{digit}\ w\ j = \mathrm{true}$.
      - Every $w \in B_1$ satisfies $H(w)$ and $w_a = \mathrm{true}$ (by `hJ_spec` and `5 ≤ a.val`).
      - $w^* := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val}$ satisfies $H(w^*)$ (since every $m$ from `hJ_spec` has $m \neq a$, so $w^*_m = \mathrm{true}$) and $w^*_a = \mathrm{false}$.
   2. On $H$, every $j \in J$ evaluates to `true`, every $e \notin J$ (including $\alpha_0$) evaluates to `false` (by `hzero`), so Gate 0 evaluates to `false` (`isXor₀ = false`) or `o_{i₀}` (`isXor₀ = true`). Thus EVERY wire `v` strictly before Gate 1 satisfies on $H$: `(∀ w, H w → W.tr w v = false) ∨ (∀ w, H w → W.tr w v = true) ∨ (∃ i, ∀ w, H w → W.tr w v = o_i(w))`.
   3. Unpack Gate 1 (`⟨1, _⟩ ∈ G_mix c`, outputting `w_a`) via `gf2_gate_nonempty_cases`: `w_a = boolBin isXor₁ (W.tr w u₁) (W.tr w v₁)`. Case-splitting on `isXor₁ ∈ {false, true}` and the 3-way classification of `u₁, v₁` reduces `w_a` on $H$ to one of 6 functions:
      - `false`: fails at `BitVec.allOnes 64 ∈ B₁` (`true = false`).
      - `true`: fails at `w^*` (`false = true`).
      - `o_i`: fails on $B_1$ by `not_one_B1 i`.
      - `!o_i`: fails on $B_1$ by `not_zero_B1 i`.
      - `o_i && o_j`: fails on $B_1$ by `hobs.pair_00_B1 i j`.
      - `o_i ^^ o_j`: fails on $B_1$ by `hobs.pair_00_B1 i j` (works even when $i = j$!).

6. `[s6]` `[LEMMA]` `card57_allMix_out12_outJ_D58_and_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) {a b i₀ : Fin 64} {α₀ : Fin (digitWidth rs)}, DecObsProps11 obs → (hcsize : c.size = 3) → (∀ r : Fin c.size, r ∈ G_mix c) → digitWidth rs ≤ 58 → (guessInIndices c).card = 57 → (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) → 5 ≤ a.val → 5 ≤ b.val → a ≠ b → c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩ → c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩ → α₀ ∉ guessInIndices c → (∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) = ((obs w).getLsbD i₀.val && W.digit w α₀)) → False`

   **Why massively simpler than the parent goal**: Fixes `c.size = 3`, `(r_a, r_b) = (1, 2)`, `D ≤ 58`, unique extra wire `α₀ ∉ J`, and `g0 = o_{i₀} ∧ α₀`; eliminates all-ones forcing, `isXor₀ = true`, `α₀ ∈ J`, and `r_a = 0`.

   **Complete Bedrock Proof Sketch**:
   Let `U w := W.digit w α₀`. By `eq_of_two_notMem_of_card_le`, every wire strictly before Gate 1 is one of `O i` (`o_i`), `M m` (`w_m`, `5 ≤ m, m ≠ a, m ≠ b`), `A` (`U`), or `G0` (`o_{i₀} && U`).
   1. Unpack Gate 1 (`⟨1, _⟩ ∈ G_mix c`, outputting `w_a`) via `gf2_gate_nonempty_cases`:
      - **`isXor₁ = false` (`AND`)**: `O i` fails by `not_one_B1 i`; `M m` fails at `2^a`; `G0` (`(o_{i₀} && U) && Y = o_{i₀} && (U && Y)`) fails by `not_one_B1 i₀`; `(A, A)` violates `⟨1, _⟩ ∈ G_mix c` (neither argument uses obs).
      - **`isXor₁ = true` (`XOR`)**: Since `⟨1, _⟩ ∈ G_mix c`, `(O, O)`, `(M, M)`, `(M, A)`, `(A, A)` are impossible. Up to symmetry (`Bool.xor_comm`), the 6 mixed pairs are:
        1. `(O i₁, M m)`: fails on $B_0$ by `not_zero_B0 i₁`.
        2. `(G0, G0)`: `w_a = false`, fails at `2^a`.
        3. `(G0, O i₁)`: `w_a = (o_{i₀} && U) ^^ o_{i₁}`, fails on $B_1$ by `hobs.pair_00_B1 i₀ i₁`.
        4. `(G0, A)`: `w_a = (o_{i₀} && U) ^^ U`, fails on $B_1$ by `hobs.pair_11_B1 i₀ i₀` (`o_{i₀} = true ⇒ (true && U) ^^ U = false ≠ true`).
        5. **Surviving Case (α) `(O i₁, A)`**: `∀ w, U w = (w_a ^^ o_{i₁}(w))`, `g0 w = o_{i₀}(w) && (w_a ^^ o_{i₁}(w))`.
           Unpack Gate 2 (`⟨2, _⟩ ∈ G_mix c`, outputting `w_b`):
           - `isXor₂ = false` (`AND`): every wire before Gate 2 fails as an AND-factor of `w_b`: `O i` (`not_one_B1 i`), `M m` / `G1 (= w_a)` (at `2^b`), `A (= w_a ^^ o_{i₁})` (on $B_1$ by `not_zero_B1 i₁`), `G0 (= o_{i₀} && A)` (`not_one_B1 i₀`).
           - `isXor₂ = true` (`XOR`): on $S_b = B_0 \cup \{2^b\}$, `w_m = w_a = false`, so every wire before Gate 2 is `false` (`M m, G1`), `o_p` (`O i, A`), or `o_{i₀} && o_{i₁}` (`G0`). Hence `w_b = u₂ ^^ v₂` on $S_b$ is in `{false, o_l, o_s ^^ o_t, o_{i₀} && o_{i₁}, (o_{i₀} && o_{i₁}) ^^ o_l}`, refuted by `B0_twoPow_obs_shape_impossible`.
        6. **Surviving Case (β) `(G0, M m)`** (`5 ≤ m, m ≠ a, m ≠ b`): `∀ w, g0 w = (o_{i₀}(w) && U w) = (w_a ^^ w_m)`.
           Unpack Gate 2 (`⟨2, _⟩ ∈ G_mix c`, outputting `w_b`):
           - `isXor₂ = false` (`AND`): `O i` fails by `not_one_B1 i`; `M m'` (`m' ≠ b`), `G1 (= w_a)`, and `G0 (= w_a ^^ w_m)` all fail at `2^b`; `(A, A)` violates `⟨2, _⟩ ∈ G_mix c` (and also `U = w_b` contradicts `o_{i₀} && U = w_a ^^ w_m` at `2^a`).
           - `isXor₂ = true` (`XOR`):
             - Neither arg is `A`: every remaining wire (`O i`, `M m'`, `G1 = w_a`, `G0 = w_a ^^ w_m`) is linear with `|L| ≤ 1`, `const = false`, all seed bits `≥ 5, ≠ b`, so `w_b` has `|L| ≤ 2 ≤ 4`, refuted by `obs_linear_ne_highBit`.
             - Both args are `A`: `w_b = U ^^ U = false`, fails at `2^b`.
             - Exactly one arg is `A` (WLOG `v₂ = A`): `∀ w, U w = (w_b ^^ W.tr w u₂)` with `u₂ ∈ {O i₂, M m', G1, G0}`:
               - `u₂ = O i₂`: on $B_0$, `w_a = w_m = w_b = false ⇒ o_{i₀} && o_{i₂} = false`, contradicts `hobs.pair_11_B0 i₀ i₂`.
               - `u₂ = M m'` (`m' ≠ a`): evaluate `o_{i₀} && U = w_a ^^ w_m` at `w := BitVec.twoPow 64 a.val`: `w_b = w_{m'} = w_m = false, w_a = true ⇒ U = false ⇒ false = true`, contradiction.
               - `u₂ = G1` (`w_a`): evaluate at `w := BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val`: since `a ≠ b, m ≠ a, m ≠ b`, we have `w_a = w_b = true, w_m = false ⇒ U = (true ^^ true) = false ⇒ false = true`, contradiction.
               - `u₂ = G0` (`w_a ^^ w_m`): evaluate at `w := BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val`: `w_a = w_b = true, w_m = false ⇒ U = (true ^^ (true ^^ false)) = false ⇒ false = true`, contradiction.

7. `[s7]` `[LEMMA]` `card57_allMix_out12_outJ_D58_xor_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c) {a b i₀ : Fin 64} {α₀ : Fin (digitWidth rs)}, DecObsProps11 obs → (hcsize : c.size = 3) → (∀ r : Fin c.size, r ∈ G_mix c) → digitWidth rs ≤ 58 → (guessInIndices c).card = 57 → (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) → 5 ≤ a.val → 5 ≤ b.val → a ≠ b → c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩ → c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩ → α₀ ∉ guessInIndices c → (∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) = ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) → False`

   **Why massively simpler than the parent goal**: Fixes `c.size = 3`, `(r_a, r_b) = (1, 2)`, `D ≤ 58`, unique extra wire `α₀ ∉ J`, and `g0 = o_{i₀} ⊕ α₀`; collapses every surviving Gate-1 branch into a single 6-shape linear/AND-factor family refuted uniformly at Gate 2.

   **Complete Bedrock Proof Sketch**:
   Let `U w := W.digit w α₀`. By `eq_of_two_notMem_of_card_le`, every wire strictly before Gate 1 is one of `O i`, `M m`, `A` (`U`), or `G0` (`o_{i₀} ^^ U`).
   1. **Define the 6-shape wire family `WireShape6 (f : u64 → Bool) : Prop`**:
      - (S1) `∃ i : Fin 64, ∀ w, f w = o_i(w)`;
      - (S2) `∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w, f w = w_m` (covers both `M m` and `w_a`!);
      - (S3) `∃ p : Fin 64, ∀ w, f w = (w_a ^^ o_p(w))`;
      - (S4) `∃ p q : Fin 64, ∀ w, f w = (w_a ^^ o_p(w) ^^ o_q(w))`;
      - (S5) `∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w, f w = (w_a ^^ w_m)`;
      - (S6) `∃ m p : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w, f w = (w_a ^^ w_m ^^ o_p(w))`.
   2. **Step A (Gate 1 forces `WireShape6` on both `U` and `g0`)**: Unpack Gate 1 (`⟨1, _⟩ ∈ G_mix c`, outputting `w_a`) via `gf2_gate_nonempty_cases`:
      - **`isXor₁ = false` (`AND`)**: `O i` fails by `not_one_B1 i`; `M m` fails at `2^a`; `(A, A)` violates `⟨1, _⟩ ∈ G_mix c`; `(G0, A)` gives `w_a = (o_{i₀} ^^ U) && U`, failing on $B_1$ by `hobs.pair_11_B1 i₀ i₀` (`o_{i₀} = true ⇒ (true ^^ U) && U = false ≠ true`); `(G0, G0)` gives `w_a = g0 = o_{i₀} ^^ U`, so `U = w_a ^^ o_{i₀}` (S3) and `g0 = w_a` (S2 with `m = a`).
      - **`isXor₁ = true` (`XOR`)**: 6 mixed pairs:
        1. `(O i₁, M m)`: fails on $B_0$ by `not_zero_B0 i₁`.
        2. `(G0, G0)`: `w_a = false`, fails at `2^a`.
        3. `(G0, A)`: `w_a = (o_{i₀} ^^ U) ^^ U = o_{i₀}`, fails on $B_0$ by `not_zero_B0 i₀`.
        4. `(O i₁, A)`: `U = w_a ^^ o_{i₁}` (S3), `g0 = w_a ^^ o_{i₀} ^^ o_{i₁}` (S4).
        5. `(G0, O i₁)`: `U = w_a ^^ o_{i₀} ^^ o_{i₁}` (S4), `g0 = w_a ^^ o_{i₁}` (S3).
        6. `(G0, M m)`: `U = w_a ^^ w_m ^^ o_{i₀}` (S6), `g0 = w_a ^^ w_m` (S5).
      Hence in ALL surviving cases, EVERY wire strictly before Gate 2 (`O i`, `M m'`, `G1 = w_a`, `A = U`, `G0 = g0`) satisfies `WireShape6`!
   3. **Step B (Uniform Gate 2 refutation)**: Unpack Gate 2 (`⟨2, _⟩ ∈ G_mix c`, outputting `w_b`):
      - **`isXor₂ = true` (`XOR`)**: Every `WireShape6` is linear with `|L| ≤ 2`, `const = false`, and all `t ∈ T` having `5 ≤ t.val ∧ t ≠ b`. Concatenating the two lists for `u₂` and `v₂` expresses `w_b` linearly with `|L| ≤ 4`, `const = false`, and all `t ∈ T` having `5 ≤ t.val ∧ t ≠ b`; refuted in one call to `obs_linear_ne_highBit`.
      - **`isXor₂ = false` (`AND`)**: `w_b = W.tr w u₂ && W.tr w v₂`, where `W.tr · u₂` satisfies `WireShape6`:
        - (S1) `o_i`: fails on $B_1$ by `not_one_B1 i`.
        - (S2) `w_m` (`m ≠ b`): fails at `BitVec.twoPow 64 b.val`.
        - (S3) `w_a ^^ o_p`: on $B_1$, `w_a = w_b = true`, fails by `not_zero_B1 p`.
        - (S4) `w_a ^^ o_p ^^ o_q`:
          - if `p = q`: simplifies to `w_a`, fails at `BitVec.twoPow 64 b.val`;
          - if `p ≠ q`: on $B_1$, `w_a = w_b = true`, fails by `hobs.pair_01_B1 p q hpq` (`true ^^ false ^^ true = false ≠ true`).
        - (S5) `w_a ^^ w_m` (`a ≠ b, m ≠ b`): fails at `BitVec.twoPow 64 b.val` (`false ^^ false = false ≠ true`).
        - (S6) `w_a ^^ w_m ^^ o_p` (`5 ≤ a, 5 ≤ m`): on $B_1$, `w_a = w_m = w_b = true`, so `true ^^ true ^^ o_p = o_p`, fails by `not_one_B1 p`.

8. `[s8]` `[ELEM]` Combine `s1`–`s7` to discharge `card57_allMix_impossible`.

   From `s1`, branch on `r_a.val = 0` vs `(r_a.val = 1 ∧ r_b.val = 2 ∧ c.size = 3)`:
   - If `r_a.val = 0`: `s2` discharges the `hzero` branch and hands the `D ≤ 58` branch to `s3`.
   - If `r_a.val = 1 ∧ r_b.val = 2 ∧ c.size = 3`:
     - If `α₀ ∈ J`: unpack `m₀` from `J`-spec (`5 ≤ m₀, m₀ ≠ a, m₀ ≠ b, W.digit w α₀ = w_{m₀}`) and dispatch to `s4`.
     - If `α₀ ∉ J`: branch on `hforceJ`:
       - Right disjunct (`hzero`): dispatch to `s5`.
       - Left disjunct (`D ≤ 58`): case-split on `isXor₀`:
         - `isXor₀ = false`: dispatch to `s6`.
         - `isXor₀ = true`: dispatch to `s7`.

## 4. Supporting Evidence & Positive Test Cases
All empirical barriers, boolean identities, and exhaustive case splits were verified programmatically against the bit-exact `Xoroshiro128++` `decorationObs 1 1` from [Minecraft/Reference.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Reference.lean) in `scratch/verify_allMix.py` (exit code 0, all assertions passing):

| Verification Target | Concrete Scope Checked | Result |
|---|---|---|
| `low_lt5` on `seed64` | 64 seeds $\times$ 5 low bits (`0..4`) | **320 / 320 PASS** |
| `pair_{11,00,01}_{B0,B1}` | All $64 \times 64$ pairs (`i ≠ j` for `01`) | **0 failures** |
| `GF(2)` rank of `obsTable11` | $64 \times 64$ matrix on `seed64` | **64 / 64 (full rank)** |
| `B0_twoPow_obs_shape_impossible` | All 64 `o_i`, 4,032 `o_i ⊕ o_j`, 4,096 `o_i ∧ o_j`, 262,080 non-degenerate `(o_i ∧ o_j) ⊕ o_l` triples on $B_0$ | **0 / 262,080 failures** |
| `WireShape6` `AND`-factor barrier | All 64 `o_p`, 64 `!o_p`, 4,032 `!(o_p ⊕ o_q)` (`p ≠ q`) on $B_1$ | **0 failures** |
| `s5` ($H$-restriction combinations) | All $2 \times 4 \times 4 = 32$ truth tables of `boolBin isXor₁ u₁ v₁` over `{0, 1, o_i, o_j}` | **32 / 32 killed** by `allOnes ⊕ 2^a`, `(0,0) ∈ B₁`, or `(1,1) ∈ B₁` |
| `s6` / `s7` mixed Gate-1 pairs | All $\binom{4+1}{2} = 10$ unordered pairs from `{O, M, A, G0}` | Exactly **6 mixed pairs**: `(O,M), (O,A), (O,G0), (M,G0), (A,G0), (G0,G0)`; all algebraic identities verified |
| `s6` Case (β) test seeds | Truth-table check of `o_{i₀} ∧ (w_b ⊕ u) ≠ w_a ⊕ w_m` for $u \in \{w_{m'}, w_a, w_a \oplus w_m\}$ at $2^a$ and $2^a \oplus 2^b$ | **All 6 `(o_{i₀}, case)` pairs strictly unequal** |

**Concrete small-case trace of `s6` Case (β)** (`a = 5, b = 6, m = 7, m' = 8`):
- At $w = 2^5 = 32$: `(w_5, w_6, w_7, w_8) = (1, 0, 0, 0)`. For $u = w_8$, $U = w_6 \oplus w_8 = 0 \oplus 0 = 0$, so `o_{i₀} ∧ 0 = 0 ≠ 1 = w_5 ⊕ w_7`.
- At $w = 2^5 \oplus 2^6 = 96$: `(w_5, w_6, w_7) = (1, 1, 0)`. For $u = w_5$, $U = 1 \oplus 1 = 0$; for $u = w_5 \oplus w_7$, $U = 1 \oplus (1 \oplus 0) = 0$. In both cases `o_{i₀} ∧ 0 = 0 ≠ 1 = w_5 ⊕ w_7`.

**Concrete small-case trace of `obs_linear_ne_highBit` parity**:
- $|T| = 0$ ($T = []$): on `seed64`, `w_k = v`, `T.foldr = b`, so `L(o) ⊕ b ⊕ (true ∧ v) = false` (`chi = true`), weight $\le 4 + 1 + 1 = 6$, killed immediately by `lin_indep`.
- $|T| = 1$ ($T = [m]$): on `seed64`, `w_k = w_m = v` cancel, giving `L(o) ⊕ b = false` (`chi = false`), `lin_indep` forces `obsMask L = 0, b = false`, then at $w = 2^k$, `true = w_m(2^k) = false`.
- $|T| = 2$ ($T = [m_1, m_2]$, even if $m_1 = m_2$): on `seed64`, `w_{m_1} ⊕ w_{m_2} = v ⊕ v = false`, leaving `L(o) ⊕ b ⊕ (true ∧ v) = false` (`chi = true`), killed immediately by `lin_indep`.

## 5. Adversarial Refutation & Falsification Attempts
1. **Boundary `c.size = 2` vs `c.size = 3`**:
   - *Probe*: Could `c.size < 2`? No: `2 = |S_mix c| ≤ |G_mix c| = c.size`. When `c.size = 2`, `r_a.val < r_b.val < 2` forces `(r_a.val, r_b.val) = (0, 1)`. Does `s3` handle `c.size = 2` without asserting `c.size = 3`? Yes: `s3` only assumes `c.size ≤ 3`, `0 < c.size`, `1 ≤ r_b.val`, and splits `r_b.val = 1` vs `r_b.val = 2` (`c.size = 3` only enters in `r_b.val = 2`).
2. **Boundary `D = 57` (`J = Finset.univ`)**:
   - *Probe*: `hforce1` gives `D ≤ 58 ∨ all-ones forcing`, which permits `D = 57`! Could any branch assume `D = 58` prematurely?
   - *Result*: In `s2` (`r_a = 0`), we first prove `α₀ ∉ J` (which already rules out `D = 57` by `Finset.card_insert_of_notMem` without ever assuming `D = 58`). In `s4` (`r_a = 1, α₀ ∈ J`), Step A proves Gate 1 must read `α₁ ∉ J` *before* splitting on `hforceJ`. In `s5`–`s7`, `α₀ ∉ J` is already a hypothesis. And `eq_of_two_notMem_of_card_le` requires only `D ≤ J.card + 1 = 58`, so `D ≤ 58` is exact everywhere.
3. **Degeneracy `i₀ = i₁` / `p = q` / `i = j = l`**:
   - *Probe*: `hobs.pair_01_B0` and `hobs.pair_01_B1` require `i ≠ j`! Could an equality case slip through?
   - *Result*: Every call to `pair_01_B0` (in `B0_twoPow_obs_shape_impossible` for `o_i ⊕ o_j` and `(o_i ∧ o_j) ⊕ o_l`) and `pair_01_B1` (in `s7` for `WireShape6` shape S4 `w_a ⊕ o_p ⊕ o_q`) has an explicit `by_cases` guard; the equality branch simplifies to `false` or `w_a` and is killed directly at `BitVec.twoPow 64 b.val`. Every other pair call uses `pair_00_*` or `pair_11_*`, which hold unconditionally including `i = j`.
4. **Degenerate `G1 = A ∧ A` or `G2 = A ∧ A`**:
   - *Probe*: In `s6` and `s7`, `u = v = .input (natAdd 64 α₀)` has `A ∧ A = A`, which is not killed by `B1` or `2^a`/`2^b` alone without knowing `A`.
   - *Result*: Both `⟨1, _⟩ ∈ G_mix c` and `⟨2, _⟩ ∈ G_mix c` are explicit hypotheses in `s6` and `s7`. Since `wireSupport (.input (natAdd 64 α₀))` contains only `64 + α₀.val ≥ 64`, `A ∧ A` has `¬ wireUsesObs`, immediately contradicting `r ∈ G_mix c`.
5. **Equality `m = m'` in `s6` Case (β) (`u₂ = M m'`)**:
   - *Probe*: Could `m = m'` break the test seed `w = 2^a`?
   - *Result*: At `w = 2^a`, we only use `m ≠ a`, `m' ≠ a`, `b ≠ a`, so `w_m = w_{m'} = w_b = false` and `w_a = true` hold identically whether `m = m'` or `m ≠ m'`.
6. **Duplicate indices in `L` or `T` inside `obs_linear_ne_highBit`**:
   - *Probe*: Concatenating `L₁ ++ L₂` or `T₁ ++ T₂` may introduce duplicate observation or seed indices.
   - *Result*: `obsMask_weight_le` holds for arbitrary lists with duplicates (duplicates cancel in XOR, decreasing weight); `gf2Dot_obsMask` holds for all `w : u64` regardless of duplicates; and on `seed64` (resp. `2^k`), every element of `T` evaluates to `v` (resp. `false`) regardless of duplicates.
7. **Ordering `r_b < r_a`**:
   - *Probe*: Unpacking `(S_mix c).card = 2` yields unordered distinct `x, y ∈ S_mix c`.
   - *Result*: `s1` explicitly swaps `(x, rx)` and `(y, ry)` when `ry.val < rx.val` (using `hinj` to get `rx ≠ ry`), rigorously guaranteeing `r_a.val < r_b.val`.

## 6. Freshness & Anti-Recycling Audit
- **Prior decomposition history (§6)**: None (0 prior attempts, 0 retired or failed subgoals).
- **Reusable proved lemmas (§10)**: None in scope yet.
- **Unproved sibling nodes**: None of the steps `s1`–`s8` cites or depends on any unproved sibling node from `get_accessible_nodes`. All five `[LEMMA]` steps (`s3`–`s7`) are fresh, mutually independent, dedicated subgoals strictly smaller than `card57_allMix_impossible`.

## 7. Open Risks
- **Low formalization risk — shared small helper duplication vs scaffold placement**: The five parallel subgoals `s3`–`s7` each use small 15–25 line helpers (`obs_linear_ne_highBit`, `B0_twoPow_obs_shape_impossible`, `gf2_gate_nonempty_cases`, `eq_of_two_notMem_of_card_le`). Because `Example_1_0.lean` is a `module` with private lemmas, each child can prove the 1–2 helpers it needs inline in ~30 lines (or `card57_allMix_impossible`'s prover can place pure helper defs if desired, though keeping `-- [START_DEFINITIONS]` empty avoids any signature coupling).
- **Low formalization risk — `InvWitness` accessor shape**: The five subgoal signatures reference `InvWitness`, `InvWitness.tr`, and `InvWitness.digit` from the root `-- [START_DEFINITIONS]`; the formalizer should confirm exact argument order against the live root scaffold when writing `-- [START_SUBGOALS]` (and if `InvWitness.tr` / `InvWitness.digit` are `abbrev`s as in `Example_1_0.lean`, they match verbatim).
