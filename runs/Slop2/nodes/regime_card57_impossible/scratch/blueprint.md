# Blueprint: regime_card57_impossible
Revision: 1

## 1. Statement
We must prove:
```lean
theorem regime_card57_impossible {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod_le : rs.prod ≤ 2 ^ 58) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hcap : 2 ^ (S_guess c).card ≤ rs.prod)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) : False
```
In plain mathematics: let `obs : u64 → u64` satisfy the 10-field empirical and 2-adic specification `DecObsProps11` (all 5 low bits `0..4` match `w`, weight-$\le 6$ GF(2) linear independence on the 64 structured seeds `seed64`, and 8 bitwise pair/triple non-degeneracy witnesses on $B_0, B_1, \text{seed64}$). Suppose a mixed-radix base list `rs : List ℕ` with `rs.prod ≤ 2^58` and a GF(2) circuit `c` of size `c.size ≤ 3` invert `obs`, with injective non-constant outputs, `2^|S_guess c| ≤ rs.prod`, `S_obs c ⊆ {0, 1, 2, 3, 4}`, and `|S_guess c| = 57`. Then `False`.

**Calibration**: This is a substantial, multi-regime circuit-complexity lower bound strictly harder than `mixed_allThree_impossible` in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) (lines 3545–3601). At chunk `(1, 0)`, `|S_guess| = 57` forced `S_obs = {0,1,2,3}` and `|S_mix| = 3`, a single rigid topology. At chunk `(1, 1)`, having 5 free low bits (`S_obs ⊆ {0..4}`) opens **two** output-count shapes (`(|S_obs|, |S_mix|) ∈ {(4, 3), (5, 2)}`), and the `(5, 2)` shape admits **five** distinct 3-gate topological configurations (all-mixed with a helper gate, one obs-only gate, one constant gate, one non-output guess-only gate, and one output guess-only gate). Accordingly, the theorem naturally decomposes into **seven genuinely independent, parallel subgoals**: one pure mixed-radix forcing theorem (`s1`) plus six mutually exclusive, rigidly fixed topological refutations (`s3`–`s8`), with difficulty genuinely distributed across them.

## 2. Strategy
We combine **generalized mixed-radix all-ones support forcing** (extending `digitBits_allOnes_forcing` from `Minecraft/Decoration/Example_1_0.lean` to slack parameter $k \in \{1, 2\}$) with an **exhaustive structural partition of 3-gate circuits at `|S_guess| = 57`**:
1. **Pure mixed-radix forcing (`s1`)**: From `digitBits_support_bound`, if $|J| = M$ and `rs.prod ≤ 2^(M+k)`, then either `digitWidth rs ≤ M + k` (at most $k$ extra guess wires outside $J$) or every guess $g$ setting all bits in $J$ to `true` sets **strictly fewer than $k$** extra bits outside $J$ to `true`. Specializing to $(M, k) = (57, 1)$ gives `hforce1` (either $D \le 58$ or every extra wire vanishes on all-ones-on-$J$ seeds), and $(M, k) = (56, 2)$ gives `hforce2` (either $D \le 58$ or no two distinct extra wires are simultaneously `true` on any all-ones-on-$J$ seed).
2. **Exact topological partition (`s2`)**: Counting $|S_{\mathrm{obs}}| + |S_{\mathrm{guess}}| + |S_{\mathrm{mix}}| = 64$, $|S_{\mathrm{obs}}| \le 5$, $|S_{\mathrm{mix}}| \le |G_{\mathrm{mix}}| \le c.\mathrm{size} \le 3$ splits `regime_card57_impossible` into six pairwise-disjoint rigid topologies (`s3`–`s8`), each receiving `hforce1` or `hforce2` as a clean hypothesis so all 7 children run completely in parallel with zero duplicated mixed-radix code.
3. **Uniform refutation machinery inside each topology (`s3`–`s8`)**: In every topology, we identify the earliest mixed gate(s) to extract explicit formulas for the extra guess wire(s) outside $J$. When $D \ge 59$, `hforce1`/`hforce2` is violated on $B_1$ (via `not_one_B1`, `pair_00_B1`, `pair_01_B1`) or algebraically at $\mathrm{allOnes} \oplus 2^a$ / $\mathrm{allOnes} \oplus 2^a \oplus 2^{k_0}$. When $D \le 58$, the unique extra wire (or pair of extra wires) collapses the remaining mixed output gate onto either an `AND` with a factor failing on $B_1$ or $2^b$, a purely linear form of obs-weight $\le 4$ refuted by `lin_indep` + $2^b$, or a $B_0 \cup \{2^b\}$-restricted low-degree observation function refuted by `pair_11_B0`/`pair_01_B0`.

Difficulty is genuinely distributed across the seven independent subgoals (`s1`, `s3`–`s8`), so no single step is tagged `[CRUX]`. Architecture and notation are adapted from [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) and the parent blueprint [nodes/decoration_seed_1_1_3_2pow58_impossible/scratch/blueprint.md](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/decoration_seed_1_1_3_2pow58_impossible/scratch/blueprint.md).

## 3. Proof

### Shared Abstract Corollaries of `DecObsProps11` (used across `s3`–`s8`)
Every downstream lemma `s3`–`s8` relies only on the 10 fields of `DecObsProps11` (in scope from the root scaffold) through these explicit, elementary 3–25 line derivations:
- **Single-bit non-constancy on $B_0$ and $B_1$**:
  - `not_zero_B0 i` (`∃ r : Fin 32, o_i(ofNat 64 r) = true`) $\Leftarrow$ `hobs.pair_11_B0 i i`.
  - `not_one_B0 i` (`∃ r : Fin 32, o_i(ofNat 64 r) = false`) $\Leftarrow$ `hobs.pair_00_B0 i i`.
  - `not_zero_B1 i` (`∃ r : Fin 32, o_i(allOnes ^^^ ofNat 64 r) = true`) $\Leftarrow$ `hobs.pair_11_B1 i i`.
  - `not_one_B1 i` (`∃ r : Fin 32, o_i(allOnes ^^^ ofNat 64 r) = false`) $\Leftarrow$ `hobs.pair_00_B1 i i`.
- **Single-bit & AND-factor impossibility**:
  - `obs_ne_highBit i p` ($5 \le p$): `¬ ∀ w, o_i(w) = w_p`, refuted by `not_zero_B0 i` (on $B_0$, $w_p = \mathrm{false}$).
  - `obs_and_ne_highBit i p Y` ($5 \le p$): `¬ ∀ w, (o_i(w) && Y w) = w_p`, refuted by `not_one_B1 i` (on $B_1$, $w_p = \mathrm{true}$).
  - `highBit_ne_bit_and` ($m \neq b$): `¬ ∀ w, w_b = (w_m && Y w)`, refuted at `BitVec.twoPow 64 b.val`.
- **Unconditional `obs_xor_ne_bits i a m`** (for ALL distinct $a \neq m \in \mathrm{Fin}\ 64$): `¬ ∀ w, o_i(w) = (w_a ^^ w_m)`.
  - $a \ge 5, m \ge 5$: on $B_0$, $w_a \oplus w_m = 0$, contradicted by `not_zero_B0 i`.
  - $a \ge 5, m < 5$ (or symmetrically $a < 5, m \ge 5$): on `seed64 r`, $w_a = \mathrm{decide}(32 \le r)$ and $w_m = o_m$ (`low_lt5`), so `gf2InnerProduct (obsMask [i, m]) (obs (seed64 r)) ^^ false ^^ (true && decide (32 ≤ r)) = false` with $\mathrm{wt}(\mathrm{obsMask}\ [i, m]) + 0 + 1 \le 3 \le 6$; `lin_indep` forces `chi = false`, contradiction.
  - $a < 5, m < 5$ ($a \neq m$): on `seed64 r`, `gf2InnerProduct (obsMask [i, a, m]) (obs (seed64 r)) = false` with weight $\le 3 \le 6$. By `lin_indep`, `obsMask [i, a, m] = 0`. Since $a \neq m$, if $a \neq i$ then bit $a$ appears once in `[i, a, m]` giving `(obsMask [i, a, m]).getLsbD a = true`, contradiction; if $a = i$ then $m \neq i$ and $m \neq a$, so bit $m$ appears once giving `(obsMask [i, a, m]).getLsbD m = true`, contradiction.
- **`obs_pair_xor_ne_bits i₀ i₁ a b`** ($a \neq b$, $5 \le a \lor 5 \le b$): `¬ ∀ w, (o_{i₀}(w) ^^ o_{i₁}(w)) = (w_a ^^ w_b)`.
  - If $i_0 = i_1$: evaluate at `BitVec.twoPow 64 a.val` ($\mathrm{false} = \mathrm{true}$).
  - If $i_0 \neq i_1$ and $a \ge 5, b \ge 5$: on `seed64 r`, `gf2InnerProduct (obsMask [i₀, i₁]) (obs (seed64 r)) = false` with weight $\le 2 \le 6$; `lin_indep` gives `obsMask [i₀, i₁] = 0`, contradicting bit $i_0$ being `true`.
  - If $i_0 \neq i_1$ and $a \ge 5, b < 5$ (or vice versa): on `seed64 r`, `gf2InnerProduct (obsMask [i₀, i₁, b]) (obs (seed64 r)) ^^ false ^^ (true && decide (32 ≤ r)) = false` with weight $\le 3 + 0 + 1 = 4 \le 6$; `lin_indep` gives `chi = false`, contradiction.
- **Universal linear-form barrier `obs_linear_ne_highBit`**:
  For any $k \in \mathrm{Fin}\ 64$ with $5 \le k$, $L : \mathrm{List}(\mathrm{Fin}\ 64)$ with $|L| \le 4$, $b : \mathrm{Bool}$, and $T : \mathrm{List}(\mathrm{Fin}\ 64)$ with $\forall m \in T, 5 \le m \land m \neq k$:
  $$\neg \forall w : u64,\; w_k = L.\mathrm{foldr}\ (\lambda i\, a \Rightarrow o_i(w) \oplus a)\ \bigl(T.\mathrm{foldr}\ (\lambda m\, a \Rightarrow w_m \oplus a)\ b\bigr).$$
  *Proof*: On `seed64 r`, every $m \in T$ and $k$ satisfies $w_m = w_k = \mathrm{decide}(32 \le r)$, giving `gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ b ^^ (chi && decide (32 ≤ r)) = false` where $\chi = \mathrm{decide}(|T| \bmod 2 = 0)$. Since $\mathrm{wt}(\mathrm{obsMask}\ L) + b.\mathrm{toNat} + \chi.\mathrm{toNat} \le 4 + 1 + 1 = 6$, `lin_indep` forces `obsMask L = 0`, `b = false`, and `chi = false`. By `gf2Dot_obsMask`, for **every** $w : u64$, $L.\mathrm{foldr}\ (\lambda i\,a \Rightarrow o_i(w) \oplus a)\ \mathrm{false} = \mathrm{gf2InnerProduct}\ 0\ (\mathrm{obs}\ w) = \mathrm{false}$. Hence $\forall w, w_k = T.\mathrm{foldr}\ (\lambda m\, a \Rightarrow w_m \oplus a)\ \mathrm{false}$. Evaluating at $w = \mathrm{BitVec.twoPow}\ 64\ k.\mathrm{val}$ yields $\mathrm{true} = \mathrm{false}$ (since every $m \in T$ has $m \neq k$), contradiction.
- **Universal $B_0 \cup \{2^b\}$ low-degree barrier `B0_twoPow_obs_shape_impossible`**:
  If $b \in \mathrm{Fin}\ 64$ ($5 \le b$) and $f : u64 \to \mathrm{Bool}$ vanishes on all $B_0 = \{\mathrm{ofNat}\ 64\ r : r < 32\}$ while $f(\mathrm{twoPow}\ 64\ b) = \mathrm{true}$, then $f$ cannot agree on $B_0 \cup \{2^b\}$ with any of:
  1. `fun _ => false` (fails at $2^b$);
  2. `fun w => o_i(w)` (fails by `not_zero_B0 i`);
  3. `fun w => o_i(w) ^^ o_j(w)` (if $i = j$, fails at $2^b$; if $i \neq j$, fails by `pair_01_B0 i j`);
  4. `fun w => o_i(w) && o_j(w)` (fails by `pair_11_B0 i j`);
  5. `fun w => (o_i(w) && o_j(w)) ^^ o_l(w)` (if $i = j = l$, equals `false`, fails at $2^b$; if $i \neq l$, `pair_01_B0 i l` gives $o_i = 0, o_l = 1 \implies (0 \land o_j) \oplus 1 = 1$; if $i = l$, then $j \neq l$, `pair_01_B0 j l` gives $o_j = 0, o_l = 1 \implies (o_i \land 0) \oplus 1 = 1$).
- **Universal $B_1 \cup \{2^b\}$ `AND`-factor barrier `B1_twoPow_and_factor_impossible`**:
  If $5 \le b$ and $\forall w, w_b = X(w) \land Y(w)$, then $X$ cannot equal any of:
  - $w_m$ ($m \neq b$) or $w_a \oplus w_m$ ($a, m \neq b$) — fails at $2^b$;
  - $o_i$ — fails by `not_one_B1 i`;
  - $!o_i$ or $w_a \oplus o_i$ ($5 \le a$) — on $B_1$, $w_a = 1 \implies !o_i$, fails by `not_zero_B1 i`;
  - $o_p \land o_q$ — fails by `not_one_B1 p`;
  - $!(o_p \land o_q)$ or $w_a \oplus (o_p \land o_q)$ ($5 \le a$) — on $B_1$, fails by `pair_11_B1 p q`;
  - $o_p \oplus o_q$ — on $B_1$, fails by `pair_00_B1 p q` (works even when $p = q$);
  - $w_a \oplus o_p \oplus o_q$ ($a \neq b, 5 \le a$) — if $p = q$, equals $w_a$, fails at $2^b$; if $p \neq q$, on $B_1$ equals $!(o_p \oplus o_q)$, fails by `pair_01_B1 p q`;
  - $w_a \oplus w_m \oplus o_i$ ($5 \le a, 5 \le m$) — on $B_1$, $1 \oplus 1 \oplus o_i = o_i$, fails by `not_one_B1 i`.

---

### Proof Steps

1. `[s1]` `[LEMMA]` `digitBits_allOnes_forcing_k : ∀ (rs : List ℕ) (M k : ℕ) (J : Finset (Fin (digitWidth rs))), rs.prod ≤ 2 ^ (M + k) → J.card = M → digitWidth rs ≤ M + k ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → (Finset.univ.filter (fun e : Fin (digitWidth rs) => e ∉ J ∧ digitBits rs g e = true)).card < k`

   **Why massively simpler than the parent goal**: Pure mixed-radix arithmetic on `List ℕ` and `digitBits`; contains zero circuits, zero `DecObsProps11`, zero 64-bit observations, and generalizes the ~110-line `digitBits_allOnes_forcing` proof in `Minecraft/Decoration/Example_1_0.lean` (lines 302–443) by replacing `1` with `k`.

   **Complete Proof Sketch**:
   1. Prove `two_pow_card_testBit_le (c d : ℕ) : 2 ^ |{i : Fin c | d.testBit i = true}| ≤ d % 2^c + 1` by induction on `c` (peeling bit `c` via `Nat.mod_pow_succ` and `Nat.testBit_eq_decide_div_mod_eq`, identical to `Example_1_0.lean` lines 302–327).
   2. Prove `digit_two_pow_card_testBit_bound (r d : ℕ) (hd : d < r)` using `Nat.mod_le` and `Nat.lt_clog_iff_pow_lt` (`Example_1_0.lean` lines 334–343).
   3. Prove `digitBits_trueBits_card_cons` and `digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod)` by induction on `rs` using `Fin.sum_univ_add`, `digitBits_cons_castAdd`, `digitBits_cons_natAdd`: letting $S = \{x : \mathrm{Fin}(\mathrm{digitWidth}\ rs) \mid \mathrm{digitBits}\ rs\ g\ x = \mathrm{true}\}$, we get $2^{|S|} \le rs.\mathrm{prod}$ and ($|S| < \mathrm{digitWidth}\ rs \implies 2^{|S|} < rs.\mathrm{prod}$) (`Example_1_0.lean` lines 350–405).
   4. Deduce `digitBits_allOnes_forcing_k`: If `digitWidth rs ≤ M + k`, take `Or.inl`. Otherwise `M + k < digitWidth rs`; take `Or.inr`, let $g : \mathrm{Fin}\ rs.\mathrm{prod}$ with $\forall j \in J, \mathrm{digitBits}\ rs\ g\ j = \mathrm{true}$, let $S = \{x \mid \mathrm{digitBits}\ rs\ g\ x = \mathrm{true}\}$ and $E = \{e \mid e \notin J \land \mathrm{digitBits}\ rs\ g\ e = \mathrm{true}\}$. Since $J \subseteq S$, $E \subseteq S$, and $J \cap E = \emptyset$, we have $M + |E| = |J| + |E| = |J \cup E| \le |S|$. Suppose for contradiction $k \le |E|$, so $M + k \le |S|$.
      - If $M + k < |S|$: $2^{M+k} < 2^{|S|} \le rs.\mathrm{prod} \le 2^{M+k}$, contradiction.
      - If $|S| = M + k$: since $M + k < \mathrm{digitWidth}\ rs$, we have $|S| < \mathrm{digitWidth}\ rs$, so the strict branch of `digitBits_support_bound` gives $2^{M+k} = 2^{|S|} < rs.\mathrm{prod} \le 2^{M+k}$, contradiction.

2. `[s2]` `[ELEM]` Derive the specialized forcing hypotheses `hforce1` ($M=57, k=1$) and `hforce2` ($M=56, k=2$) from `s1` and `hprod_le`, and partition the circuit into six mutually exclusive topological cases.

   - **Specializing `s1`**:
     - `hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false`: apply `digitBits_allOnes_forcing_k rs 57 1 J hprod_le hJ`; in the right disjunct, if `digitBits rs g e = true` for `e ∉ J`, then $e$ belongs to the filtered set so $1 \le \mathrm{card} < 1$, contradiction.
     - `hforce2 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 56 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ → ¬ (digitBits rs g e₁ = true ∧ digitBits rs g e₂ = true)`: apply `digitBits_allOnes_forcing_k rs 56 2 J hprod_le hJ`; in the right disjunct, if $e_1 \neq e_2$ are both outside $J$ and both `true`, then $\{e_1, e_2\}$ is a subset of the filtered set, so $2 = |\{e_1, e_2\}| \le \mathrm{card} < 2$, contradiction.
   - **Cardinality partition**:
     - `output_classes_card c hnonconst` gives `|S_obs c| + |S_guess c| + |S_mix c| = 64`; with `h57`, `|S_obs c| + |S_mix c| = 7`.
     - `Finset.card_le_card hobsSub` gives `|S_obs c| ≤ 5`.
     - `S_mix_card_le c hinj` and `gate_classes_card c` give `|S_mix c| ≤ |G_mix c|` and `|G_const c| + |G_obs c| + |G_guess c| + |G_mix c| = c.size ≤ 3`, so `|S_mix c| ≤ 3`.
     - Hence either:
       1. `|S_obs c| = 4 ∧ |S_mix c| = 3` (discharged by `s3`), or
       2. `|S_obs c| = 5 ∧ |S_mix c| = 2`, which forces `S_obs c = {0, 1, 2, 3, 4}` (by `Finset.eq_of_subset_of_card_le hobsSub`) and `|G_const c| + |G_obs c| + |G_guess c| ≤ 1`, splitting exhaustively into:
          - `|G_const c| = 0 ∧ |G_obs c| = 0 ∧ |G_guess c| = 0` (`s4`),
          - `|G_obs c| = 1` (`s5`),
          - `|G_const c| = 1` (`s6`),
          - `|G_guess c| = 1` and `∀ r ∈ G_guess c, ∀ k, c.outputs k ≠ .gate r` (`s7`),
          - `|G_guess c| = 1` and `∃ r ∈ G_guess c, ∃ k, c.outputs k = .gate r` (`s8`).

3. `[s3]` `[LEMMA]` `card57_obs4_mix3_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) → S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_obs c).card = 4 → (S_guess c).card = 57 → (S_mix c).card = 3 → (∀ J : Finset (Fin (digitWidth rs)), J.card = 57 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) → False`

   **Why massively simpler than the parent goal**: Fixes the rigid topology `c.size = 3, G_mix = univ, G_const = G_obs = G_guess = ∅, |J| = 57` where every gate `0, 1, 2` is a mixed output, and receives `hforce1` directly.

   **Complete Proof Sketch**:
   From `|S_mix| = 3 ≤ |G_mix| ≤ c.size ≤ 3`, we get `c.size = 3`, `G_mix = univ`, `G_const = G_obs = G_guess = ∅`, every gate `0, 1, 2` is a distinct mixed output (`mix_outputs_onto_gates`), and `|J| = |guessInIndices c| = 57`. Since `S_obs ⊆ {0..4}` has cardinality 4, there is a unique $l_0 \in \{0..4\} \setminus S_{\mathrm{obs}}$; every $k \notin S_{\mathrm{obs}}$ with $k \neq l_0$ satisfies $5 \le k$. By `hnonconst`, $l_0 \in S_{\mathrm{guess}} \cup S_{\mathrm{mix}}$.
   - **Subcase 3A ($l_0 \in S_{\mathrm{guess}}$)**:
     All three mixed outputs $a_0, a_1, a_2$ (at gates $0, 1, 2$) satisfy $5 \le a_0, a_1, a_2$ and are pairwise distinct.
     - Gate 0 (`w_{a_0}`): `gate0_mixed_shape` gives $w_{a_0} = \mathrm{boolBin}\ \mathrm{isXor}_0\ o_{i_0}\ (W.\mathrm{digit}\ w\ \alpha_0)$. `AND` fails by `obs_and_ne_highBit`; `XOR` forces $\alpha_0 \notin J$ (if $\alpha_0 \in J$ then $W.\mathrm{digit}\ w\ \alpha_0 = w_m$ with $m \neq a_0$, even if $m = l_0 < 5$, contradicting unconditional `obs_xor_ne_bits`) and $W.\mathrm{digit}\ w\ \alpha_0 = w_{a_0} \oplus o_{i_0}$.
     - Gate 1 (`w_{a_1}`): `gate1_mixed_decomp` + `Gate1Pair.cases_symm` with $g_0 = w_{a_0}$: `(gate0, gate0)` fails at $2^{a_1}$; `(gate0, obs i')` fails by `obs_and_ne_highBit` / `obs_xor_ne_bits`; `(gate0, guess j')` fails at $2^{a_1}$ for `AND` or $j' \in J$, giving $j' \notin J$ with $W.\mathrm{digit}\ w\ j' = w_{a_1} \oplus w_{a_0}$; `(obs i', guess j')` gives $j' \notin J$ with $W.\mathrm{digit}\ w\ j' = w_{a_1} \oplus o_{i'}$. Hence $\exists \alpha_1 \notin J$ with $W.\mathrm{digit}\ w\ \alpha_1 = w_{a_1} \oplus o_{i_1}$ or $w_{a_1} \oplus w_{a_0}$.
     - Apply `hforce1 J hJcard`:
       - **If $D \le 58$**: `eq_of_two_notMem_of_card_le` gives $\alpha_0 = \alpha_1$, contradicting `obs_pair_xor_ne_bits` ($a_0 \neq a_1, 5 \le a_0$) or `obs_ne_highBit` ($5 \le a_1$).
       - **If all-ones forcing holds**:
         - If $i_0 = l_0$: evaluate at $w^* := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.twoPow}\ 64\ a_0.\mathrm{val}$. For every $m \in S_{\mathrm{guess}}$, $m \neq a_0$ so $w^*_m = \mathrm{true}$, hence $\forall j \in J, W.\mathrm{digit}\ w^*\ j = \mathrm{true}$, forcing $W.\mathrm{digit}\ w^*\ \alpha_0 = \mathrm{false}$. Yet $w^*_{a_0} = \mathrm{false}$ and $o_{l_0}(w^*) = w^*_{l_0} = \mathrm{true}$ (`low_lt5`, $l_0 \neq a_0$), so $W.\mathrm{digit}\ w^*\ \alpha_0 = \mathrm{false} \oplus \mathrm{true} = \mathrm{true}$, contradiction.
         - If $i_0 \neq l_0$: `hobs.pair_01_B1 i₀ l₀` gives $w \in B_1$ with $o_{i_0}(w) = \mathrm{false}$ and $w_{l_0} = o_{l_0}(w) = \mathrm{true}$ (`low_lt5`). Every other $m \in S_{\mathrm{guess}}$ has $5 \le m$, so $w_m = \mathrm{true}$ on $B_1$. Thus $\forall j \in J, W.\mathrm{digit}\ w\ j = \mathrm{true}$, forcing $W.\mathrm{digit}\ w\ \alpha_0 = \mathrm{false}$; yet $w_{a_0} \oplus o_{i_0}(w) = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$, contradiction.
   - **Subcase 3B ($l_0 \in S_{\mathrm{mix}}$)**:
     Here $S_{\mathrm{guess}} \subseteq \{5..63\}$. Let $r_l \in \mathrm{Fin}\ 3$ be the gate outputting $l_0$, and let $r_p < r_q$ be the other two gates in $\mathrm{Fin}\ 3$, outputting distinct $p, q \ge 5$. Crucially, by `low_lt5`, $\forall w, W.\mathrm{tr}\ w\ (\mathrm{.gate}\ r_l) = w_{l_0} = o_{l_0}(w)$.
     - For $r_p$ (`w_p`, $5 \le p$): any gate $k < r_p$ must be $r_l$ (since $r_p < r_q$), so every wire strictly before $r_p$ evaluates either to $o_i$ (possibly $i = l_0$) or to $W.\mathrm{digit}\ w\ j$. Both arguments cannot be guess inputs (since $r_p \in G_{\mathrm{mix}}$ uses obs). If both evaluate to obs bits $(o_{i_1}, o_{i_2})$: `AND` fails by `obs_and_ne_highBit`; `XOR` gives $w_p = o_{i_1} \oplus o_{i_2}$, refuted by `obs_linear_ne_highBit` ($|L|=2, T=[], b=\mathrm{false}$). If one is $o_i$ and the other is `guess j`: `AND` fails by `obs_and_ne_highBit`; `XOR` forces $j \notin J$ (else `obs_xor_ne_bits`), giving $\alpha_1 \notin J$ with $W.\mathrm{digit}\ w\ \alpha_1 = w_p \oplus o_{i_1}$.
     - For $r_q$ (`w_q`, $5 \le q, q \neq p$): any gate $k < r_q$ is $r_l$ ($o_{l_0}$) or $r_p$ ($w_p$), so every wire strictly before $r_q$ evaluates to $o_i$, $w_p$, or $W.\mathrm{digit}\ w\ j$. Both args cannot be guess inputs ($r_q \in G_{\mathrm{mix}}$). Check the remaining 5 unordered pairs:
       1. $(o_{i_1}, o_{i_2})$: `AND` fails by `obs_and_ne_highBit`; `XOR` fails by `obs_linear_ne_highBit` ($|L|=2, T=[], b=\mathrm{false}$).
       2. $(o_i, w_p)$: `AND` fails by `obs_and_ne_highBit`; `XOR` fails by `obs_xor_ne_bits` ($q \neq p$).
       3. $(w_p, w_p)$: fails at $2^q$.
       4. $(o_i, \mathrm{guess}\ j)$: `AND` fails by `obs_and_ne_highBit`; `XOR` forces $\alpha_2 := j \notin J$ with $W.\mathrm{digit}\ w\ \alpha_2 = w_q \oplus o_i$.
       5. $(w_p, \mathrm{guess}\ j)$: `AND` fails at $2^q$; `XOR` forces $\alpha_2 := j \notin J$ (else $w_q = w_p \oplus w_m$ fails at $2^q$) with $W.\mathrm{digit}\ w\ \alpha_2 = w_q \oplus w_p$.
     - Apply `hforce1 J hJcard`: $D \le 58$ forces $\alpha_1 = \alpha_2$, contradicting `obs_pair_xor_ne_bits` / `obs_ne_highBit`; all-ones forcing contradicts `not_one_B1 i₁` on $B_1$ (since $S_{\mathrm{guess}} \subseteq \{5..63\}$ implies all $j \in J$ are `true` on $B_1$).

4. `[s4]` `[LEMMA]` `card57_allMix_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_const c).card = 0 → (G_obs c).card = 0 → (G_guess c).card = 0 → (∀ J : Finset (Fin (digitWidth rs)), J.card = 57 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) → False`

   **Why massively simpler than the parent goal**: Fixes `S_obs = {0..4}`, `G_mix = univ`, `G_const = G_obs = G_guess = ∅`, `|S_mix| = 2`, `|J| = 57`, and receives `hforce1`; eliminates all non-mixed gate classes and low-bit collisions (`S_guess ∪ S_mix ⊆ {5..63}`).

   **Complete Proof Sketch**:
   Here `G_mix = univ`, `c.size ∈ {2, 3}`, `|J| = 57`, and `S_mix = {a, b}` with $a \neq b$, $5 \le a, b$, outputting at gates $r_a < r_b < c.\mathrm{size} \le 3$ (WLOG by swapping $a, b$). There are three possible pairs $(r_a.\mathrm{val}, r_b.\mathrm{val})$:
   - **Subcase 4A (`(0, 1)`, covering `c.size = 2` and `c.size = 3` outputs `{0, 1}`)**:
     Gate 0 (`w_a`) forces $\alpha_0 \notin J$ with $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus o_{i_0}$; Gate 1 (`w_b`) forces $\alpha_1 \notin J$ with $W.\mathrm{digit}\ w\ \alpha_1 \in \{w_b \oplus o_{i_1}, w_b \oplus w_a\}$. Apply `hforce1`: $D \le 58$ forces $\alpha_0 = \alpha_1$ (contradicting `obs_pair_xor_ne_bits` / `obs_ne_highBit`); all-ones forcing fails by `not_one_B1 i₀` on $B_1$.
   - **Subcase 4B (`(0, 2)`, `c.size = 3`, Gate 0 outputs `w_a`, Gate 1 is mixed helper, Gate 2 outputs `w_b`)**:
     Gate 0 gives $\alpha_0 \notin J$ with $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus o_{i_0}$. Apply `hforce1`:
     - All-ones forcing fails by `not_one_B1 i₀` on $B_1$.
     - If $D \le 58$: $\alpha_0$ is the unique wire outside $J$. Every wire before Gate 1 is in $\{o_i, w_m, w_a, \alpha_0 = w_a \oplus o_{i_0}\}$.
       - *Gate 2 is `AND(u, v)`*: $o_i, w_m, w_a, \alpha_0$ all fail as `AND`-factors for $w_b$ (`B1_twoPow_and_factor_impossible`). Hence $u = v = \mathrm{.gate}\ 1$, so Gate 1 outputs $w_b$: `AND` fails identically on $\{o_i, w_m, w_a, \alpha_0\}$; `XOR` is linear with $\le 2$ obs bits and $b = \mathrm{false}$, refuted by `obs_linear_ne_highBit`.
       - *Gate 2 is `XOR` and Gate 1 is `XOR`*: every wire before Gate 1 has $\le 1$ obs bit, so Gate 1 has $\le 2$ and Gate 2 has $\le 4$ obs bits (`b = false`), refuted by `obs_linear_ne_highBit`.
       - *Gate 2 is `XOR` and Gate 1 is `AND`*: on $B_0 \cup \{2^b\}$, $w_m = w_a = 0$ and $\alpha_0 = o_{i_0}$, so Gate 1 evaluates to `0` or `o_p ∧ o_q`, and Gate 2 evaluates to one of `0, o_l, o_p ⊕ o_q, o_p ∧ o_q, (o_p ∧ o_q) ⊕ o_l`, all five refuted by `B0_twoPow_obs_shape_impossible`.
   - **Subcase 4C (`(1, 2)`, `c.size = 3`, Gate 0 is mixed helper `boolBin isXor₀ o_{i₀} (W.digit · α₀)`, Gate 1 outputs `w_a`, Gate 2 outputs `w_b`)**:
     - *If $\alpha_0 \in J$* ($W.\mathrm{digit}\ w\ \alpha_0 = w_{m_0}$, $5 \le m_0$, $m_0 \neq a, b$):
       - Gate 1 (`w_a`) cannot have all its guess inputs in $J$: `AND` fails (`o_i` by `not_one_B1`, `w_m` at $2^a$, `r₀ ∧ r₀ = r₀` at $2^a$ if `AND` or `not_zero_B0` if `XOR`); `XOR` fails (`r₀ ⊕ r₀ = 0` at $2^a$; `o_i ⊕ w_m` by `obs_xor_ne_bits`; `r₀ ⊕ o_i` on $B_0$ if `isXor₀=false` or `obs_linear_ne_highBit` if `true`; `r₀ ⊕ w_m` at $2^a$ if `isXor₀=false` or `obs_linear_ne_highBit` if `true`).
       - Hence Gate 1 uses $\alpha_1 \notin J$ paired with $X \in \{o_{i_1}, r_0\}$. `AND` fails (`o_{i_1}` by `not_one_B1`; `o_{i_0} ∧ w_{m_0}` at $2^a$; `o_{i_0} ⊕ w_{m_0}` on $B_1$ by `not_zero_B1`). So Gate 1 is `XOR`, giving $W.\mathrm{digit}\ w\ \alpha_1 = w_a \oplus X$.
       - Apply `hforce1`: all-ones forcing forces $X = 1$ on $B_1$ (refuted by `not_one_B1` / `not_zero_B1`); if $D \le 58$, $\alpha_1$ is unique outside $J$, and on $B_0 \cup \{2^b\}$ every wire before Gate 2 evaluates to `0` or `o_i` ($w_a = w_m = 0 \implies r_0 \in \{0, o_{i_0}\}, \alpha_1 \in \{0, o_{i_0}, o_{i_1}\}$), so Gate 2 evaluates to `0, o_i, o_i ⊕ o_j, o_i ∧ o_j`, refuted by `B0_twoPow_obs_shape_impossible`.
     - *If $\alpha_0 \notin J$*: apply `hforce1`:
       - **All-ones forcing**: on $H = \{w \mid \forall m \in S_{\mathrm{guess}}, w_m = 1\}$, every $j \in J$ is `1` and every $e \notin J$ (including $\alpha_0$) is `0`, so $r_0 \in \{0, o_{i_0}\}$ and every wire before Gate 1 evaluates on $H$ to $\{0, 1, o_i\}$. Thus Gate 1 (`w_a`) evaluates on $H$ to one of `0, 1, o_i, !o_i, o_i ⊕ o_j, o_i ∧ o_j`: `1` fails at $\mathrm{allOnes} \oplus 2^a \in H$; the other five fail on $B_1 \subseteq H$ (`not_one_B1`, `not_zero_B1`, `pair_00_B1`).
       - **$D \le 58$** ($\alpha_0$ is unique outside $J$; wires before Gate 1 are $\{r_0, o_i, w_m, \alpha_0\}$):
         - **Case `isXor₀ = false` ($r_0 = o_{i_0} \land \alpha_0$)**:
           Gate 1 (`w_a`) as `AND` fails (`o_i, r_0` by `not_one_B1`, `w_m` at $2^a$, `α₀ ∧ α₀ ∉ G_mix`). As `XOR` (mixed, checking all 10 unordered pairs): `{o, w_m}` fails by `obs_xor_ne_bits`; `{r₀, r₀}` fails at $2^a$; `{r₀, o_{i_1}}` fails by `pair_00_B1 i₀ i₁`; `{r₀, α₀}` (`!o_{i_0} ∧ α₀`) fails by `not_zero_B1 i₀`. Two cases remain:
           1. `{o_{i_1}, α₀}` $\implies \alpha_0 = w_a \oplus o_{i_1}$: Gate 2 (`w_b`) as `AND` fails on every wire (`o_i, r_0` by `not_one_B1`, `w_m, w_a` at $2^b$, `α₀` by `not_zero_B1 i₁`). As `XOR`, on $B_0 \cup \{2^b\}$ ($w_m = w_a = 0, \alpha_0 = o_{i_1}, r_0 = o_{i_0} \land o_{i_1}$), Gate 2 is in $\{0, o_l, o_s \oplus o_t, o_{i_0} \land o_{i_1}, (o_{i_0} \land o_{i_1}) \oplus o_l\}$, refuted by `B0_twoPow_obs_shape_impossible`.
           2. `{r₀, w_m}` $\implies r_0 = o_{i_0} \land \alpha_0 = w_a \oplus w_m$: Gate 2 (`w_b`) as `AND` fails (`o_i` by `not_one_B1`; `w_{m'}, w_a, r_0` at $2^b$; `α₀ ∧ α₀ ∉ G_mix`). As `XOR`: without $\alpha_0$, linear in $\{o_i, w_{m'}, w_a, w_m\}$ ($\le 2$ obs bits), refuted by `obs_linear_ne_highBit`; `α₀ ⊕ α₀` fails at $2^b$; `u ⊕ α₀` gives $\alpha_0 = w_b \oplus u$ with $u \in \{o_{i_2}, w_{m'}, w_a, r_0\}$:
              - $u = o_{i_2}$: on $B_0$, $o_{i_0} \land o_{i_2} = 0$, contradicts `pair_11_B0 i₀ i₂`.
              - $u = w_{m'}$: test $o_{i_0} \land \alpha_0 = w_a \oplus w_m$ at $w = 2^a$: $\alpha_0 = 0 \implies 0 = 1$.
              - $u \in \{w_a, r_0 (= w_a \oplus w_m)\}$: test $o_{i_0} \land \alpha_0 = w_a \oplus w_m$ at $w = 2^a \oplus 2^b$ ($w_a = w_b = 1, w_m = 0 \implies \alpha_0 = 0 \implies 0 = 1$).
         - **Case `isXor₀ = true` ($r_0 = o_{i_0} \oplus \alpha_0$)**:
           Gate 1 (`w_a`): as `AND`, `o_i` (`not_one_B1`), `w_m` ($2^a$), `α₀ ∧ α₀ ∉ G_mix`, `r₀ ∧ α₀ = !o_{i_0} ∧ α₀` (`not_zero_B1`), leaving only `r₀ ∧ r₀ = r₀` ($\alpha_0 = w_a \oplus o_{i_0}$). As `XOR`, `{o, w_m}` (`obs_xor_ne_bits`), `{r₀, r₀}` ($2^a$), `{r₀, α₀} = o_{i_0}` (`obs_ne_highBit`), leaving three linear forms for $(\alpha_0, r_0)$:
           - (I) $\alpha_0 = w_a \oplus o_{i_1}$, $r_0 = w_a \oplus o_{i_0} \oplus o_{i_1}$ (includes `r₀ ∧ r₀` with $i_1 = i_0$);
           - (II) $\alpha_0 = w_a \oplus o_{i_0} \oplus o_{i_1}$, $r_0 = w_a \oplus o_{i_1}$;
           - (III) $\alpha_0 = w_a \oplus w_m \oplus o_{i_0}$, $r_0 = w_a \oplus w_m$.
           Now for Gate 2 (`w_b`): as `XOR`, every wire before Gate 2 is linear in $\{o_i, w_{m'}, w_m, w_a\}$ with $\le 2$ obs bits (`b = false`), so Gate 2 has $\le 4$ obs bits, refuted by `obs_linear_ne_highBit`. As `AND`, EVERY wire before Gate 2 (`o_i`, `w_{m'}`, `w_a`, `w_a ⊕ o_p`, `w_a ⊕ w_m`, `w_a ⊕ w_m ⊕ o_{i_0}`, `w_a ⊕ o_{i_0} ⊕ o_{i_1}` — noting $i_0 = i_1$ simplifies to $w_a$ and fails at $2^b$, while $i_0 \neq i_1$ fails on $B_1$ by `pair_01_B1 i₀ i₁`) fails by `B1_twoPow_and_factor_impossible`.

5. `[s5]` `[LEMMA]` `card57_oneObs_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_obs c).card = 1 → (∀ J : Finset (Fin (digitWidth rs)), J.card = 57 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) → False`

   **Why massively simpler than the parent goal**: Fixes the exact gate classes `G_obs = {r_o}`, `|G_mix| = 2`, `G_const = G_guess = ∅`, `c.size = 3`, `|J| = 57`, and receives `hforce1`; both mixed gates are outputs `w_a, w_b` ($a, b \ge 5$).

   **Complete Proof Sketch**:
   From `|S_mix| = 2 ≤ |G_mix|`, `|G_obs| = 1`, `c.size ≤ 3`, we get `c.size = 3`, `|G_mix| = 2`, `G_const = G_guess = ∅`, `|J| = 57`, and both mixed gates $r_0 < r_1$ are outputs `w_a, w_b` ($a \neq b, 5 \le a, b$). Since $G_{\mathrm{const}} = \emptyset$ and $G_{\mathrm{obs}} = \{r_o\}$, `guessFree_gate_cases` shows $r_o$ cannot read any earlier gate (regardless of its index!), so $r_o = \mathrm{boolBin}\ \mathrm{isXor}_o\ o_p\ o_q$.
   - Earliest mixed gate $r_0$ (`w_a`): by `earliestMixGate_shape_noGuessGate`, $w_a = \mathrm{boolBin}\ \mathrm{isXor}_0\ (W.\mathrm{digit}\ w\ \alpha_0)\ Y_0$ with $Y_0 \in \{o_{i_0}, r_o\}$. `AND` fails on $B_1$ (`not_one_B1` / `pair_00_B1`). For `XOR`, $\alpha_0 \in J$ ($w_m$) fails by `obs_xor_ne_bits` / `obs_pair_xor_ne_bits` / `pair_11_B0`. Hence $\alpha_0 \notin J$ and $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus Y_0$.
   - Apply `hforce1`:
     - All-ones forcing yields $Y_0 = 1$ on $B_1$, contradicting `not_one_B1` / `pair_00_B1`.
     - If $D \le 58$: $\alpha_0$ is unique outside $J$. For second mixed gate $r_1$ (`w_b`, wires before $r_1$ are $\{o_i, r_o, w_m, w_a, \alpha_0\}$):
       - `AND`: every wire in $\{o_i, r_o, w_m, w_a, \alpha_0\}$ fails by `B1_twoPow_and_factor_impossible` (for $\alpha_0 = w_a \oplus (o_p \oplus o_q)$, $p = q$ fails at $2^b$ and $p \neq q$ fails by `pair_01_B1 p q`; for $w_a \oplus (o_p \land o_q)$, fails by `pair_11_B1 p q`).
       - `XOR`: if `isXor_o = true` ($r_o = o_p \oplus o_q$), every wire before $r_1$ is linear with $\le 2$ obs bits (`b = false`), so $r_1$ has $\le 4$ obs bits, refuted by `obs_linear_ne_highBit`. If `isXor_o = false` ($r_o = o_p \land o_q$), on $B_0 \cup \{2^b\}$ ($w_m = w_a = 0$), every wire before $r_1$ evaluates to `0`, `o_i`, or `o_p ∧ o_q`, so $r_1 = u \oplus v$ is in $\{0, o_i, o_i \oplus o_j, o_p \land o_q, (o_p \land o_q) \oplus o_i\}$, refuted by `B0_twoPow_obs_shape_impossible`.

6. `[s6]` `[LEMMA]` `card57_oneConst_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_const c).card = 1 → (∀ J : Finset (Fin (digitWidth rs)), J.card = 57 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) → False`

   **Why massively simpler than the parent goal**: Fixes `G_const = {κ}`, `|G_mix| = 2`, `G_obs = G_guess = ∅`, `c.size = 3`, `|J| = 57`, and receives `hforce1`; a single direct linear/AND refutation.

   **Complete Proof Sketch**:
   Immediately `c.size = 3`, `|G_mix| = 2`, `G_obs = G_guess = ∅`, `|J| = 57`, `G_const = {κ}` (empty wire support, so $\forall x, \mathrm{trace}\ x\ (\mathrm{.gate}\ \kappa) = b_0$ by `trace_const_of_empty_support`), and both mixed gates $r_0 < r_1$ are outputs `w_a, w_b` ($a \neq b, 5 \le a, b$).
   - Earliest mixed gate $r_0$ (`w_a`): cannot read $\kappa$ (since $\kappa$ uses neither obs nor guess and $r_0 \in G_{\mathrm{mix}}$ needs both), so $r_0$ combines $o_{i_0}$ and $\alpha_0$: `AND` fails by `not_one_B1 i₀`, $\alpha_0 \in J$ fails by `obs_xor_ne_bits`, so $\alpha_0 \notin J$ and $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus o_{i_0}$.
   - Apply `hforce1`: all-ones forcing fails by `not_one_B1 i₀` on $B_1$. If $D \le 58$, $\alpha_0$ is unique outside $J$; examine $r_1$ (`w_b`, wires before $r_1$ are $\{\kappa (= b_0), o_i, w_m, w_a, \alpha_0\}$):
     - `XOR`: every wire before $r_1$ is affine in $\{o_i, w_m, w_a\}$ with $\le 1$ obs bit (and optional constant $b_0$), so $r_1$ is affine with $\le 2$ obs bits and constant $b'$, refuted by `obs_linear_ne_highBit`.
     - `AND(u, v)`: if either arg is in $\{o_i, w_m, w_a, \alpha_0\}$, it fails immediately by `B1_twoPow_and_factor_impossible`; otherwise $u = v = \kappa$, which violates $r_1 \in G_{\mathrm{mix}}$ (and fails at $0$ vs $2^b$). (Note: if $u = \kappa$ with $b_0 = \mathrm{true}$ and $v \in \{o_i, w_m, w_a, \alpha_0\}$, the bullet for $v$ ALREADY refutes $w_b = v \land \mathrm{true} = v$ since `B1_twoPow_and_factor_impossible` only uses $v$!)

7. `[s7]` `[LEMMA]` `card57_oneGuess_nonOutput_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_guess c).card = 1 → (∀ r ∈ G_guess c, ∀ k : Fin 64, c.outputs k ≠ .gate r) → (∀ J : Finset (Fin (digitWidth rs)), J.card = 57 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) → False`

   **Why massively simpler than the parent goal**: Fixes `G_guess = {γ}` non-output, `|G_mix| = 2`, `G_const = G_obs = ∅`, `|J| = 57`, and receives `hforce1`; isolates the `k = 1` forcing branch of `|G_guess| = 1`.

   **Complete Proof Sketch**:
   Immediately `c.size = 3`, `|G_mix| = 2`, `G_const = G_obs = ∅`, `G_guess = {γ}`, every $k \in S_{\mathrm{guess}}$ is a direct guess input (by `S_guess_output_shape` + `hnoOut`), so `|J| = |guessInIndices c| = 57`, both mixed gates $r_0 < r_1$ are outputs `w_a, w_b` ($a \neq b, 5 \le a, b$), and `unique_guessGate_shape` gives $\gamma = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ (W.\mathrm{digit}\ w\ p)\ (W.\mathrm{digit}\ w\ q)$.
   - Earliest mixed gate $r_0$ (`w_a`): by `earliestMixGate_arg_of_oneGuessGate`, $r_0 = \mathrm{boolBin}\ \mathrm{isXor}_0\ o_{i_0}\ Y$ where $Y \in \{\mathrm{.gate}\ \gamma\} \cup \{\mathrm{guess}\ j\}$. `AND` fails by `not_one_B1 i₀`, so `XOR`, giving $W.\mathrm{tr}\ w\ Y = w_a \oplus o_{i_0}$.
   - Apply `hforce1 J hJcard`:
     - **All-ones forcing**: on $B_1$, every $j \in J$ is `true` and every $e \notin J$ is `false`, so every guess input and therefore $\gamma$ and $Y$ is **constant** ($c_Y$) on all of $B_1$. Thus $o_{i_0} = !c_Y$ on all of $B_1$, contradicting `not_one_B1 i₀` ($c_Y = \mathrm{false}$) or `not_zero_B1 i₀` ($c_Y = \mathrm{true}$).
     - **$D \le 58$**:
       - If $Y = \mathrm{guess}\ j$ with $j \in J$: `obs_xor_ne_bits` contradicts $o_{i_0} = w_a \oplus w_m$.
       - If $D = 57$ ($J = \mathrm{univ}$): $Y$ must be $\mathrm{.gate}\ \gamma$ with $p, q \in J$, so on $B_0$ both $p, q$ vanish $\implies \gamma = 0 \implies o_{i_0} = 0$ on $B_0$, contradicting `not_zero_B0 i₀`.
       - Otherwise $D = 58$ with a unique $\alpha \notin J$:
         - If $Y = \mathrm{guess}\ \alpha$: $W.\mathrm{digit}\ w\ \alpha = w_a \oplus o_{i_0}$. On $B_0 \cup \{2^b\}$ ($w_m = w_a = 0$), $\alpha = o_{i_0}$, every $j \in J$ is `0`, so $\gamma = \mathrm{boolBin}\ \mathrm{isXor}_\gamma\ p\ q \in \{0, o_{i_0}\}$.
         - If $Y = \mathrm{.gate}\ \gamma$: if $p, q \in J$, or (`isXor_γ = false` and ($p \in J \lor q \in J$)), or (`isXor_γ = true` and $p = q = \alpha$), then $\gamma = 0$ on $B_0$, contradicting `not_zero_B0 i₀`. If `isXor_γ = false` and $p = q = \alpha$, then $\alpha = \gamma = w_a \oplus o_{i_0}$ (reduces to above). If `isXor_γ = true` and $\{p, q\} = \{\alpha, j\}$ ($j \in J$, $w_m$), then $\alpha = w_a \oplus w_m \oplus o_{i_0}$, so on $B_0 \cup \{2^b\}$ both $\alpha = o_{i_0}$ and $\gamma = o_{i_0}$.
         In every surviving case, every wire before $r_1$ evaluates on $B_0 \cup \{2^b\}$ to `0` or `o_i`, so $r_1$ (`w_b`) evaluates on $B_0 \cup \{2^b\}$ to one of `0, o_i, o_i ⊕ o_j, o_i ∧ o_j`, refuted by `B0_twoPow_obs_shape_impossible`.

8. `[s8]` `[LEMMA]` `card57_oneGuess_output_impossible : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, DecObsProps11 obs → c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_guess c).card = 1 → (∃ r ∈ G_guess c, ∃ k : Fin 64, c.outputs k = .gate r) → (∀ J : Finset (Fin (digitWidth rs)), J.card = 56 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ → ¬ (digitBits rs g e₁ = true ∧ digitBits rs g e₂ = true)) → False`

   **Why massively simpler than the parent goal**: Fixes `G_guess = {γ}` outputting a specific $k_0 \in S_{\mathrm{guess}}$, `|J| = 56`, `|G_mix| = 2`, `G_const = G_obs = ∅`, and receives `hforce2` directly; isolates the $k = 2$ all-ones forcing analysis.

   **Complete Proof Sketch**:
   Immediately `c.size = 3`, `|G_mix| = 2`, `G_const = G_obs = ∅`, `G_guess = {γ}`, `c.outputs k₀ = .gate γ` with $k_0 \in S_{\mathrm{guess}}$ ($5 \le k_0$), both mixed gates $r_0 < r_1$ are outputs `w_a, w_b` ($a, b, k_0 \ge 5$ pairwise distinct), and `(S_guess c).erase k₀` bijects onto `J = guessInIndices c`, so `J.card = 56`. Define $H := \{w : u64 \mid \forall m \in (S_{\mathrm{guess}}\ c).\mathrm{erase}\ k_0, w_m = \mathrm{true}\}$ (constraining ONLY the 56 bits in $J$, NOT $k_0, a, b$). By `hforce2 J hJcard`, either $D \le 58$ (so $|\mathrm{Fin}\ D \setminus J| \le 2$, ruling out any 3 distinct extra wires outside $J$) or on every $w \in H$, no two distinct $e_1 \neq e_2 \notin J$ are simultaneously `true`.
   - **Gate $\gamma$ (`w_{k_0} = boolBin isXor_γ (W.digit w p) (W.digit w q)`)**:
     $p, q \in J$ fails at $2^{k_0}$. Up to commutativity of `boolBin`, four exhaustive forms survive:
     - **Form (1)**: $p = q = \beta \notin J$, `AND` $\implies W.\mathrm{digit}\ w\ \beta = w_{k_0}$ (`XOR` fails at $2^{k_0}$).
     - **Form (2)**: $p = \beta \notin J$, $q \in J$ ($w_m$, $m \in (S_{\mathrm{guess}}\ c).\mathrm{erase}\ k_0$), `XOR` $\implies W.\mathrm{digit}\ w\ \beta = w_{k_0} \oplus w_m$ (`AND` fails at $2^{k_0}$).
     - **Form (3)**: $p = \beta_1 \notin J, q = \beta_2 \notin J, \beta_1 \neq \beta_2$, `AND` $\implies w_{k_0} = \beta_1 \land \beta_2$.
     - **Form (4)**: $p = \beta_1 \notin J, q = \beta_2 \notin J, \beta_1 \neq \beta_2$, `XOR` $\implies w_{k_0} = \beta_1 \oplus \beta_2$.
   - **Earliest mixed gate $r_0$ (`w_a`)**: `earliestMixGate_arg_of_oneGuessGate` gives $r_0 = \mathrm{boolBin}\ \mathrm{isXor}_0\ o_{i_0}\ Y$ with $Y \in \{\mathrm{.gate}\ \gamma (= w_{k_0})\} \cup \{\mathrm{guess}\ j\}$. `AND` fails by `not_one_B1 i₀`; `XOR` rules out $Y = \mathrm{.gate}\ \gamma$ and $Y = \mathrm{guess}\ j$ ($j \in J$) by `obs_xor_ne_bits`, forcing $\alpha_0 \notin J$ with $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus o_{i_0}$.
   - **Helper for second mixed gate $r_1$ (`w_b`) using a 3rd extra wire**: whenever $r_1$ reads a third extra wire $\alpha_1 \notin J \cup S_2$ (for a 2-element set $S_2 \subseteq \mathrm{Fin}\ D \setminus J$), since $r_1 \in G_{\mathrm{mix}}$ uses obs and neither guess inputs nor $\gamma \in G_{\mathrm{guess}}$ use obs, the other argument $X$ of $r_1$ must be in $\{o_{i_1}, r_0 (= w_a)\}$. `AND` fails by `not_one_B1 i₁` or at $2^b$; so `XOR` gives $W.\mathrm{digit}\ w\ \alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$. And $D \le 58$ is immediately impossible because $S_2 \cup \{\alpha_1\} \subseteq \mathrm{Fin}\ D \setminus J$ has cardinality $3 > 2$.
   - **Close Forms (3), (4), (1), (2)**:
     - **Form (3) ($w_{k_0} = \beta_1 \land \beta_2$)**: $\alpha_0 = \beta_1$ (or $\beta_2$) forces $w_{k_0} = !o_{i_0} \land \beta_2$ on $B_1$, contradicting `not_zero_B1 i₀`. Thus $\{\alpha_0, \beta_1, \beta_2\}$ are 3 distinct wires outside $J$: $D \le 58$ fails by cardinality; `hforce2` fails at $w = \mathrm{BitVec.allOnes}\ 64 \in H$ since $w_{k_0} = 1 \implies \beta_1 = \beta_2 = \mathrm{true}$.
     - **Form (4) ($w_{k_0} = \beta_1 \oplus \beta_2$)**:
       - *If $\alpha_0 \notin \{\beta_1, \beta_2\}$*: 3 distinct extra wires; $D \le 58$ fails; `hforce2` fails on $B_1 \subseteq H$ at `not_one_B1 i₀` ($\alpha_0 = 1$ and $\beta_1 \oplus \beta_2 = 1$ forces one of $\beta_1, \beta_2$ to be `true`).
       - *If $\alpha_0 \in \{\beta_1, \beta_2\}$* (WLOG $\alpha_0 = \beta_1$): $\beta_1 = w_a \oplus o_{i_0}$ and $\beta_2 = w_{k_0} \oplus w_a \oplus o_{i_0}$. Inspect $r_1$ (`w_b`):
         - No 3rd extra wire: `XOR` is linear in $\{o_i, w_m, w_{k_0}, w_a\}$ with $\le 2$ obs bits (`obs_linear_ne_highBit`); `AND` fails on every wire in $\{o_i, w_m, w_{k_0}, w_a, \beta_1, \beta_2\}$ (`B1_twoPow_and_factor_impossible`).
         - Uses 3rd extra wire $\alpha_1 \notin J \cup \{\beta_1, \beta_2\}$: $D \le 58$ fails; under `hforce2`, if $\alpha_1 = w_b \oplus o_{i_1}$, `pair_00_B1 i₀ i₁` gives $w \in B_1 \subseteq H$ with $\beta_1 = \alpha_1 = \mathrm{true}$; if $\alpha_1 = w_b \oplus w_a$, at $w^* := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val} \in H$, $\alpha_1 = 1 \oplus 0 = \mathrm{true}$ and $\beta_1 \oplus \beta_2 = w^*_{k_0} = \mathrm{true}$ forces one of $\beta_1, \beta_2$ to be `true`, giving two distinct extra `true` wires.
     - **Forms (1) & (2) ($\beta = w_{k_0}$ or $\beta = w_{k_0} \oplus w_m$)**:
       $\alpha_0 \neq \beta$ (else $o_{i_0} = w_a \oplus w_{k_0}$ fails by `obs_xor_ne_bits`, or $o_{i_0} = w_a \oplus w_{k_0} \oplus w_m$ fails on $B_0$ by `not_zero_B0 i₀`). Inspect $r_1$ (`w_b`):
       - No 3rd extra wire: `XOR` is linear in $\{o_i, w_{m'}, w_m, w_{k_0}, w_a\}$ with $\le 2$ obs bits (`obs_linear_ne_highBit`); `AND` fails on every wire in $\{o_i, w_{m'}, w_{k_0}, w_a, \alpha_0, \beta\}$ (`B1_twoPow_and_factor_impossible`).
       - Uses 3rd extra wire $\alpha_1 \notin J \cup \{\alpha_0, \beta\}$: $D \le 58$ fails; under `hforce2`:
         - If $\alpha_1 = w_b \oplus o_{i_1}$: `pair_00_B1 i₀ i₁` gives $w \in B_1 \subseteq H$ with $\alpha_0 = \alpha_1 = \mathrm{true}$.
         - If $\alpha_1 = w_b \oplus w_a$ in Form (1) ($\beta = w_{k_0}$): at $w^* := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val} \in H$, $\alpha_1 = 1 \oplus 0 = \mathrm{true}$ and $\beta = w^*_{k_0} = \mathrm{true}$.
         - If $\alpha_1 = w_b \oplus w_a$ in Form (2) ($\beta = w_{k_0} \oplus w_m$, $m \in (S_{\mathrm{guess}}\ c).\mathrm{erase}\ k_0$): at $w^* := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val} \oplus \mathrm{BitVec.twoPow}\ 64\ k_0.\mathrm{val}$, every $x \in (S_{\mathrm{guess}}\ c).\mathrm{erase}\ k_0$ has $x \neq a$ and $x \neq k_0$, so $w^* \in H$, while $w^*_a = w^*_{k_0} = \mathrm{false}$ and $w^*_b = w^*_m = \mathrm{true}$, giving $\alpha_1 = 1 \oplus 0 = \mathrm{true}$ and $\beta = 0 \oplus 1 = \mathrm{true}$ simultaneously!

9. `[s9]` `[ELEM]` Combine `s1`–`s8` to close `regime_card57_impossible`.

   From `s1`, build `hforce1` and `hforce2` (`s2`). Perform the cardinality case split (`s2`) and dispatch each of the six mutually exclusive branches directly to `s3`–`s8`.

## 4. Supporting Evidence & Positive Test Cases
All empirical and combinatorial claims above were verified programmatically in `scratch/verify_card57.py` against the exact `Xoroshiro128++` `decorationSeed` implementation from `Minecraft/Reference.lean` (first cross-checked bit-for-bit against `obsTable[0, 1, 32, 63]` of `Minecraft/Decoration/Example_1_0.lean` at `(1, 0)` and `obsTable11[0, 63]` at `(1, 1)`).

### Table 1: Exhaustive Verification of `DecObsProps11` Derived Barriers on `decorationObs 1 1`
| Derived Barrier | Domain Checked | Total Tuples | Failures | Used In |
|---|---|---:|---:|---|
| `not_zero_B0` ($o_i \neq 0$ on $B_0$) | $i \in \mathrm{Fin}\ 64$ | 64 | 0 | `s3`–`s8` |
| `pair_01_B0` ($o_i \oplus o_j \neq 0$ on $B_0$, $i \neq j$) | $i \neq j \in \mathrm{Fin}\ 64$ | 4,032 | 0 | `s4, s5, s7` |
| `pair_11_B0` ($o_i \land o_j \neq 0$ on $B_0$) | $i, j \in \mathrm{Fin}\ 64$ | 4,096 | 0 | `s4, s5, s7` |
| `B0_and_xor_not_zero` ($(o_i \land o_j) \oplus o_l \neq 0$ on $B_0$, $\neg(i=j=l)$) | $(i, j, l) \in \mathrm{Fin}\ 64^3$ | 262,080 | 0 | `s4, s5` |
| `not_one_B1` / `not_zero_B1` ($o_i, !o_i \neq 1$ on $B_1$) | $i \in \mathrm{Fin}\ 64$ | 128 | 0 | `s3`–`s8` |
| `pair_00_B1` ($o_i \oplus o_j \neq 1$ on $B_1$) | $i, j \in \mathrm{Fin}\ 64$ | 4,096 | 0 | `s4, s5, s8` |
| `pair_01_B1` ($!(o_i \oplus o_j) \neq 1$ on $B_1$, $i \neq j$) | $i \neq j \in \mathrm{Fin}\ 64$ | 4,032 | 0 | `s4, s5` |
| `pair_11_B1` ($!(o_i \land o_j) \neq 1$ on $B_1$) | $i, j \in \mathrm{Fin}\ 64$ | 4,096 | 0 | `s5` |
| `pair_01_B1` half-$B_1$ ($o_{l_0}=1 \land o_{i_0}=0$, $l_0 < 5, i_0 \neq l_0$) | $l_0 < 5, i_0 \neq l_0$ | 315 | 0 | `s3` (3A) |

### Table 2: Exhaustive Verification of `digitBits_allOnes_forcing_k` (`s1`) on Concrete Mixed-Radix Lists
| `rs` | `rs.prod` | Bound $2^{M+k}$ | `D = digitWidth rs` | $(M, k)$ | Branch | Matching $(J, g)$ | Max Extra 1-Bits | Result |
|---|---:|---:|---:|---|---|---:|---:|---|
| `[3]` | 3 | 4 | 2 | $(1, 1)$ | $D \le M+k$ | — | — | PASS |
| `[3, 3]` | 9 | 16 | 4 | $(3, 1)$ | $D \le M+k$ | — | — | PASS |
| `[3, 3, 3]` | 27 | 32 | 6 | $(4, 1)$ | $D > M+k$ | 0 | — ($< 1$) | PASS |
| `[3, 3, 3]` | 27 | 32 | 6 | $(3, 2)$ | $D > M+k$ | 8 | 0 ($< 2$) | PASS |
| `[5, 3]` | 15 | 16 | 5 | $(3, 1)$ | $D > M+k$ | 2 | 0 ($< 1$) | PASS |
| `[5, 3]` | 15 | 16 | 5 | $(2, 2)$ | $D > M+k$ | 13 | 1 ($< 2$) | PASS |
| `[5, 3]` | 15 | 16 | 5 | $(4, 0)$ | $D > M+k$ | 0 | — ($< 0$) | PASS |
| `[1, 5, 3, 1]` | 15 | 16 | 5 | $(3, 1)$ | $D > M+k$ | 2 | 0 ($< 1$) | PASS |
| `[5, 5]` | 25 | 32 | 6 | $(4, 1)$ | $D > M+k$ | 1 | 0 ($< 1$) | PASS |
| `[5, 5]` | 25 | 32 | 6 | $(3, 2)$ | $D > M+k$ | 10 | 1 ($< 2$) | PASS |
| `[3, 5, 2]` | 30 | 32 | 6 | $(4, 1)$ | $D > M+k$ | 2 | 0 ($< 1$) | PASS |
| `[3, 5, 2]` | 30 | 32 | 6 | $(3, 2)$ | $D > M+k$ | 17 | 1 ($< 2$) | PASS |

## 5. Adversarial Refutation & Falsification Attempts
We actively attacked every subgoal `s1`, `s3`–`s8` on degenerate inputs, index collisions, and boundary widths:

1. **Attack 1 — Width $D = 57$ (zero extra wires outside $J$)**:
   In `s2`–`s7`, the left disjunct of `hforce1` gives $D \le 58$, which allows $D = 57$ as well as $D = 58$. Assuming "there exists a unique extra wire $\alpha \notin J$" from $D \le 58$ alone would be FALSE at $D = 57$!
   *Resolution*: In `s3`, `s4`, `s5`, `s6`, we **already** proved $\alpha_0 \notin J$ BEFORE invoking `hforce1`, so $57 + 1 = |\mathrm{insert}\ \alpha_0\ J| \le D \le 58$ forces $D = 58$. In `s7` (where $Y$ could be `.gate γ`), we explicitly handle $D = 57$ ($J = \mathrm{univ} \implies p, q \in J \implies \gamma = 0$ on $B_0$, contradicting `not_zero_B0 i₀`) before concluding $D = 58$.

2. **Attack 2 — $i_0 = l_0$ collision in `s3` (Subcase 3A, $l_0 \in S_{\mathrm{guess}}$)**:
   Python confirmed that for all 5 values $l_0 \in \{0..4\}$, `pair_01_B1 l₀ l₀` is FALSE (the half-$B_1$ mask where $o_{l_0} = 1 \land o_{l_0} = 0$ is empty).
   *Resolution*: Split explicitly on $i_0 = l_0$: when $i_0 = l_0$, test algebraically at $w^* = \mathrm{allOnes} \oplus 2^{a_0}$ (every $m \in S_{\mathrm{guess}}$ including $l_0$ has $w^*_m = 1$ while $w^*_{a_0} = 0$, giving $W.\mathrm{digit}\ w^*\ \alpha_0 = 1$, contradicting `hforce1`).

3. **Attack 3 — Dummy mixed gate outputting $l_0 < 5$ in `s3` (Subcase 3B, $l_0 \in S_{\mathrm{mix}}$)**:
   When $r_l < r_p$ or $r_l < r_q$, the gate $r_p$ or $r_q$ can read `.gate r_l` and an obs input `o_i`, making $r_p$ or $r_q$ syntactically in `G_mix` while semantically computing `boolBin isXor o_{l₀} o_i` with **no** extra guess wire!
   *Resolution*: Explicitly included the `(o_{i_1}, o_{i_2})` pair for BOTH $r_p$ and $r_q$: `AND` fails by `not_one_B1`, and `XOR` ($o_{i_1} \oplus o_{i_2} = w_p$ or $w_q$) is closed directly by `obs_linear_ne_highBit` ($|L| = 2, T = [], b = \mathrm{false}$).

4. **Attack 4 — $i_0 = i_1$ or $p = q$ collision in `!(o_p ⊕ o_q)` `AND`-factors (`s4` Subcase 4C, `s5`)**:
   `pair_01_B1 p q` requires $p \neq q$, and indeed when $p = q$, $!(o_p \oplus o_q) = \mathrm{true}$ on all of $B_1$, so $B_1$ does NOT refute it!
   *Resolution*: In `B1_twoPow_and_factor_impossible`, the factor is $w_a \oplus o_p \oplus o_q$ ($a \neq b$). When $p = q$, the $o_p$ terms cancel identically leaving $w_a$, which vanishes at $2^b$ ($0 \neq 1 = w_b$)! When $p \neq q$, `pair_01_B1 p q` applies.

5. **Attack 5 — Constant gate `κ = true` inside `AND(κ, v)` in `s6`**:
   If $r_1 = \kappa \land v$ with $b_0 = \mathrm{true}$, then $\kappa$ itself never vanishes on $B_1$ or $2^b$.
   *Resolution*: Because $r_1 = \mathrm{true} \land v = v$, the other factor $v$ alone must equal $w_b$, and every non-$\kappa$ wire $v \in \{o_i, w_m, w_a, \alpha_0\}$ ALREADY fails `B1_twoPow_and_factor_impossible` (while $v = \kappa$ gives $w_b = \mathrm{const}$, failing at $0$ vs $2^b$).

6. **Attack 6 — `r₀ = o_{i₀} ∧ α₀, r₁ = r₀ ⊕ w_m = w_a, r₂ = r₁ ⊕ α₀ = w_b` in `s4` (Subcase 4C)**:
   All 64 test seeds in `seed64` satisfy $r_0 = w_a \oplus w_m = 0$ and $\alpha_0 = w_a \oplus w_b = 0$, so `DecObsProps11` alone cannot refute this!
   *Resolution*: Refuted purely algebraically at $w = 2^a \oplus 2^b$ ($w_a = w_b = 1, w_m = 0 \implies \alpha_0 = 0 \implies r_0 = 0 \neq 1 = w_a \oplus w_m$), verified in `scratch/verify_card57.py` for both $o_{i_0} \in \{0, 1\}$.

7. **Attack 7 — Constraining $k_0$ in $H$ in `s8` (Form 2, $\beta = w_{k_0} \oplus w_m$)**:
   If $H$ were defined to require $w_{k_0} = 1$, then $w^* = \mathrm{allOnes} \oplus 2^a \oplus 2^{k_0}$ would NOT lie in $H$!
   *Resolution*: Define $H = \{w \mid \forall m \in (S_{\mathrm{guess}}\ c).\mathrm{erase}\ k_0, w_m = \mathrm{true}\}$, matching the exact 56 direct-input wires $J = \mathrm{guessInIndices}\ c$. Since $a, k_0 \notin (S_{\mathrm{guess}}\ c).\mathrm{erase}\ k_0$, $w^* \in H$ holds cleanly and sets both $\alpha_1 = w^*_b \oplus w^*_a = 1$ and $\beta = w^*_{k_0} \oplus w^*_m = 1$.

8. **Attack 8 — Gate-index orderings for non-mixed gate (`r_o, κ, γ`) in `s5`–`s8`**:
   The non-mixed gate need not be at index `0` — it could sit at index `0`, `1`, or `2` (before $r_0$, between $r_0$ and $r_1$, or after $r_1$).
   *Resolution*: None of `s5`–`s8` assumes the index of `r_o, κ, γ`: `r_o` has `G_const = ∅, G_obs = {r_o}` so `guessFree_gate_cases` forces both its inputs to be obs inputs at ANY index; `κ` has empty wire support so `trace_const_of_empty_support` makes it constant at ANY index; `γ` has `G_const = ∅, G_guess = {γ}` so `unique_guessGate_shape` forces both its inputs to be guess inputs at ANY index; and $r_0$ is chosen as `(G_mix c).min'`, so any earlier gate before $r_0$ can only be `r_o`/`κ`/`γ`.

## 6. Freshness & Anti-Recycling Audit
- **Prior attempts / retired subgoals**: None (`Proof Attempts: 0`, `Decomposition Attempts: 0`; §6 and §9 of `context.md` are empty).
- **Accessible sibling nodes**: `--action=get_accessible_nodes` returned 4 in-progress siblings (`decorationSeed_1_1_empirical_props`, `obs_only_regime_bounds`, `regime_card56_impossible`, `regime_card58_impossible`). None of `s1`, `s3`–`s8` duplicates or cites any sibling node.
- **Public library & scaffold verification**: All referenced base definitions (`boolBin`, `obsMask`, `seed64`, `DecObsProps11`, `wireUsesObs`, `wireUsesGuess`, `G_const`, `G_obs`, `G_guess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`, `guessInIndices`, `CircuitInverts`, `InvWitness`) are in scope from the root scaffold, and public `Minecraft`/`Cslib` lemmas (`gf2Dot_*`, `digitBits_*`, `inputWires_*`) were verified directly in `Minecraft/Computability/CircuitIR.lean`, `Minecraft/Computability/Unranker.lean`, and `Minecraft/Decoration/Example_1_0.lean`.
- **No recycling**: All seven `[LEMMA]` steps (`s1`, `s3`–`s8`) are fresh, mutually independent, self-contained, and strictly smaller than `regime_card57_impossible`.

## 7. Open Risks
- **Proof length of `s4` (`card57_allMix_impossible`)**: `s4` has three output-position subcases (`(0,1)`, `(0,2)`, `(1,2)`), of which `(1,2)` has the most casework (~200–250 lines). If a single formal dispatch on `s4` finds `(1,2)` long, `s4`'s own planner can trivially split `(1,2)` along `α₀ ∈ J` vs `α₀ ∉ J` (`isXor₀ = false` vs `true`).
- **Boilerplate circuit helpers across `s3`–`s8`**: Because `Minecraft/Decoration/Example_1_0.lean` is a `module` with private Layer-3 helpers (`gate_classes_card`, `gf2_gate_nonempty_cases`, `gate0_mixed_shape`, etc.), each of `s3`–`s8` will re-prove the small subset of Layer-3 wire helpers it uses (typically 40–80 lines, directly modeled on `Example_1_0.lean`). This is completely straightforward and well within a single dispatch per child.
- **Tool availability note**: `lean_search_tool_bin` failed due to sandbox network restrictions; all workspace types and Mathlib idioms were verified directly against `Minecraft/Decoration/Example_1_0.lean`, `Minecraft/Computability/CircuitIR.lean`, and `Minecraft/Computability/Unranker.lean`.
