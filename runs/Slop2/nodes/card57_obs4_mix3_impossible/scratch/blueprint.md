# Blueprint: card57_obs4_mix3_impossible
Revision: 1

## 1. Statement
We must prove:
```lean
theorem card57_obs4_mix3_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hnonconst : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hobs4 : (S_obs c).card = 4) (h57 : (S_guess c).card = 57) (hmix3 : (S_mix c).card = 3)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
```
In plain mathematics: suppose `obs : u64 → u64` satisfies `DecObsProps11` (bits `0..4` of `obs w` equal bits `0..4` of `w`, GF(2) linear independence up to weight 6 on `seed64`, and bitwise pair non-degeneracy on $B_0, B_1, \mathrm{seed64}$), and a mixed-radix base list `rs` together with a GF(2) circuit `c` of size at most 3 inverts `obs` with injective, non-constant outputs such that `S_obs c ⊆ {0, 1, 2, 3, 4}`, `|S_obs c| = 4`, `|S_guess c| = 57`, `|S_mix c| = 3`, and the $k = 1$ mixed-radix all-ones forcing property `hforce1` holds for every 57-element subset $J \subseteq \mathrm{Fin}(\mathrm{digitWidth}\ rs)$. Then `False`.

**Calibration**: This is a single rigid 3-gate circuit-topology refutation, strictly harder than `mixed_allThree_impossible` in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) (lines 3545–3601) because `|S_obs c| = 4 < 5` leaves a unique low bit $l_0 \in \{0, 1, 2, 3, 4\} \setminus S_{\mathrm{obs}}(c)$ that may land either in $S_{\mathrm{guess}}(c)$ (polluting $J$ with a low bit $< 5$ and threatening $B_1$-based forcing when $i_0 = l_0$) or in $S_{\mathrm{mix}}(c)$ (placing an output gate $r_l \in \{0, 1, 2\}$ that evaluates to $o_{l_0}(w)$ ahead of the two high mixed output gates $r_a < r_b$). Moreover, because `Example_1_0.lean` is a `module` with private helpers, the circuit-topology, gate-unpacking, and `DecObsProps11` exclusion machinery must be proved from scratch. Accordingly, the theorem breaks cleanly into **five completely independent, genuinely parallel, strictly simpler lemmas** (`s1`–`s5`), with difficulty evenly distributed across topology, local gate extraction, and pure observation/forcing refutation (no single `[CRUX]` tag).

## 2. Strategy
Our key unifying insight is that the two apparent subcases ($l_0 \in S_{\mathrm{guess}}(c)$ vs. $l_0 \in S_{\mathrm{mix}}(c)$) satisfy a **single unified predecessor invariant** and share a **single unified all-ones forcing witness**, eliminating duplicated gate-extraction and forcing proofs:
1. **Rigid topology & unified predecessor invariant (`s1`)**: From `|S_mix| = 3 ≤ |G_mix| ≤ c.size ≤ 3`, we get `c.size = 3`, `G_mix = univ`, `G_guess = ∅`, a bijection between `Fin 3` and `S_mix c`, and `|J| = |guessInIndices c| = 57`. Letting $l_0$ be the unique element of $\{0, 1, 2, 3, 4\} \setminus S_{\mathrm{obs}}(c)$, whether $l_0 \notin S_{\mathrm{mix}}(c)$ (take $(r_a, r_b) = (0, 1)$) or $l_0 \in S_{\mathrm{mix}}(c)$ at gate $r_l \in \{0, 1, 2\}$ (take $r_a < r_b$ to be the other two gates, noting $W.\mathrm{tr}\ w\ (\mathrm{.gate}\ r_l) = w_{l_0} = o_{l_0}(w)$ by `low_lt5`), we obtain two distinct high mixed outputs $a, b \ge 5$ at gates $r_a, r_b \in G_{\mathrm{mix}}(c)$ such that: (i) every gate $k < r_a$ evaluates to some observation bit $o_i(w)$; (ii) every gate $k < r_b$ evaluates to some $o_i(w)$ or to $w_a$; and (iii) every $j \in J$ evaluates to $w_m$ for some $m \notin \{a, b\}$ with $m = l_0 \lor 5 \le m$.
2. **Independent local single-gate extractions (`s2`, `s3`)**: Under predecessor invariant (i), `r_a` forces an extra guess wire $\alpha_0 \notin J$ with $W.\mathrm{digit}\ w\ \alpha_0 = w_a \oplus o_{i_0}(w)$ (`s2`). Independently, under predecessor invariant (ii), `r_b` forces an extra guess wire $\alpha_1 \notin J$ with $W.\mathrm{digit}\ w\ \alpha_1 \in \{w_b \oplus o_{i_1}(w),\ w_b \oplus w_a\}$ (`s3`). Both handle $m = l_0 < 5$ seamlessly via `seed64` + `lin_indep` (for `obs_xor_ne_highBit_bit`) and $2^b$ (for `w_b = w_a ⊕ w_m`).
3. **Pure `DecObsProps11` closure (`s4`, `s5`)**: Applying `hforce1` to $J$: if $D \le 58$, pigeonhole forces $\alpha_0 = \alpha_1$, refuted by `s4` (`obs_extra_wire_collision_impossible`); if all-ones forcing on $J$ holds, `s5` (`obs_allOnes_forcing_witness`) builds a single seed $w$ setting bit $l_0$ and every bit $m \ge 5$ ($m \neq a$) to `true` while achieving $w_a \oplus o_{i_0}(w) = \mathrm{true}$ (using $\mathrm{allOnes} \oplus 2^a$ when $i_0 = l_0$, and `pair_01_B1 i₀ l₀` when $i_0 \neq l_0$), forcing $W.\mathrm{digit}\ w\ \alpha_0 = \mathrm{false} \neq \mathrm{true}$.

Difficulty is distributed across `s1`–`s5` (all five are mutually independent and run in parallel), so no step carries `[CRUX]`. Architecture and conventions are adapted from [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) (specifically `mixed_allThree_impossible`, lines 3545–3601) and the parent blueprint [nodes/regime_card57_impossible/scratch/blueprint.md](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/regime_card57_impossible/scratch/blueprint.md).

## 3. Proof

### Shared Notation & Verified Library Facts
Throughout, let $D := \mathrm{digitWidth}\ rs$, $w_k := w.\mathrm{getLsbD}\ k.\mathrm{val}$, $o_i(w) := (\mathrm{obs}\ w).\mathrm{getLsbD}\ i.\mathrm{val}$, and let `W : InvWitness obs rs c := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩`. All definitions `boolBin`, `obsMask`, `seed64`, `DecObsProps11`, `wireUsesObs`, `wireUsesGuess`, `G_const`, `G_obs`, `G_guess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`, `guessInIndices`, `CircuitInverts`, `InvWitness` (`env`, `tr`, `digit`) are in scope from the root scaffold; `gf2InnerProduct`, `gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit` are public in `Minecraft.Computability.CircuitIR`; `inputWires_castAdd`, `inputWires_natAdd` are public in `Minecraft.Computability.Unranker`; and `Cslib.Circuits.Program.wireSupport_input`, `Program.trace_input`, `Program.lines_eval`, `Program.lines_gate_last`, `Program.lines_gate_castSucc` are verified in `Minecraft/Decoration/Example_1_0.lean`.

### Proof Steps

1. `[s1]` `[LEMMA]` `obs4_mix3_topology : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, (∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j) → c.size ≤ 3 → InvWitness obs rs c → Function.Injective c.outputs → S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_obs c).card = 4 → (S_guess c).card = 57 → (S_mix c).card = 3 → ∃ (l₀ a b : Fin 64) (r_a r_b : Fin c.size), l₀.val < 5 ∧ 5 ≤ a.val ∧ 5 ≤ b.val ∧ a ≠ b ∧ r_a ∈ G_mix c ∧ r_b ∈ G_mix c ∧ c.outputs a = Cslib.Circuits.Wire.gate r_a ∧ c.outputs b = Cslib.Circuits.Wire.gate r_b ∧ (guessInIndices c).card = 57 ∧ (∀ j ∈ guessInIndices c, ∃ m : Fin 64, m ≠ a ∧ m ≠ b ∧ (m = l₀ ∨ 5 ≤ m.val) ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val) ∧ (∀ k : Fin c.size, k < r_a → ∃ i : Fin 64, ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate k) = (obs w).getLsbD i.val) ∧ (∀ k : Fin c.size, k < r_b → (∃ i : Fin 64, ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate k) = (obs w).getLsbD i.val) ∨ (∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate k) = w.getLsbD a.val))`

   *(Notation: in the signature, bind `(W : InvWitness obs rs c)` explicitly so `W.digit` and `W.tr` are in scope.)*

   **Why massively simpler than the parent goal**: Pure finite-set cardinality and `Fin 3` indexing. Uses zero GF(2) linear algebra, zero `DecObsProps11` empirical fields (`lin_indep`, `pair_*`), zero circuit gate-operation unpacking (`gf2_gate_cases`), and zero mixed-radix forcing (`hforce1`).

   **Complete Bedrock Proof**:
   - **Step 1.1 (`InvWitness` accessors)**: For any `w : u64` and `k : Fin 64`, taking bit `k.val` of `W.eval_eq w` yields `W.tr w (c.outputs k) = w.getLsbD k.val`. If `c.outputs k = .gate r`, then `W.tr w (.gate r) = w.getLsbD k.val`. If `c.outputs k = .input (Fin.natAdd 64 j)`, then `W.digit w j = W.tr w (.input (Fin.natAdd 64 j)) = w.getLsbD k.val` (via `Program.trace_input` and `inputWires_natAdd`).
   - **Step 1.2 (Gate-class partition and `c.size = 3`)**:
     Applying `Finset.card_filter_add_card_filter_not` three times on `(Finset.univ : Finset (Fin c.size))` with predicates `wireUsesObs c (.gate r)` and `wireUsesGuess c (.gate r)` gives
     $$|G_{\mathrm{const}}(c)| + |G_{\mathrm{obs}}(c)| + |G_{\mathrm{guess}}(c)| + |G_{\mathrm{mix}}(c)| = c.\mathrm{size}.$$
     Every $k \in S_{\mathrm{mix}}(c)$ satisfies `wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k)`. If `c.outputs k = .input idx`, then `Program.wireSupport_input` forces `idx.val < 64` and `64 ≤ idx.val`, impossible. Hence `c.outputs k = .gate r` with $r \in G_{\mathrm{mix}}(c)$. Therefore $(S_{\mathrm{mix}}\ c).\mathrm{image}\ c.\mathrm{outputs} \subseteq (G_{\mathrm{mix}}\ c).\mathrm{image}\ \mathrm{Wire.gate}$, and by `Finset.card_le_card` with `hinj` and `Wire.gate.inj`, $|S_{\mathrm{mix}}(c)| \le |G_{\mathrm{mix}}(c)|$.
     Combining `hmix3 : |S_mix c| = 3`, `|S_mix c| ≤ |G_mix c|`, the gate-class sum, and `hsize : c.size ≤ 3` yields:
     $$c.\mathrm{size} = 3,\quad |G_{\mathrm{mix}}(c)| = 3,\quad G_{\mathrm{mix}}(c) = \mathrm{Finset.univ},\quad G_{\mathrm{guess}}(c) = \emptyset.$$
   - **Step 1.3 (Surjection of `S_mix c` onto all 3 gates)**:
     Let $T := (S_{\mathrm{mix}}\ c).\mathrm{image}\ c.\mathrm{outputs}$ and $G_s := \mathrm{Finset.univ}.\mathrm{image}\ \mathrm{Wire.gate}$. We have $T \subseteq G_s$, $|T| = |S_{\mathrm{mix}}(c)| = 3$ (by `hinj`), and $|G_s| = c.\mathrm{size} = 3$ (by `Wire.gate.inj`), so $T = G_s$ (`Finset.eq_of_subset_of_card_le`). Thus for every $r : \mathrm{Fin}\ c.\mathrm{size}$, $\exists x \in S_{\mathrm{mix}}(c),\ c.\mathrm{outputs}\ x = \mathrm{.gate}\ r$.
   - **Step 1.4 (Unique missing low bit $l_0$)**:
     Let $L_5 := (\{0, 1, 2, 3, 4\} : \mathrm{Finset}\ (\mathrm{Fin}\ 64))$, so $|L_5| = 5$ (by `decide`) and $\forall k : \mathrm{Fin}\ 64,\ k \in L_5 \iff k.\mathrm{val} < 5$. By `Finset.card_sdiff_of_subset hobsSub`, $|L_5 \setminus S_{\mathrm{obs}}(c)| = 5 - 4 = 1$. By `Finset.card_eq_one`, there exists $l_0 : \mathrm{Fin}\ 64$ with $L_5 \setminus S_{\mathrm{obs}}(c) = \{l_0\}$. Hence $l_0.\mathrm{val} < 5$, $l_0 \notin S_{\mathrm{obs}}(c)$, and for EVERY $k : \mathrm{Fin}\ 64$:
     $$k \notin S_{\mathrm{obs}}(c) \implies k = l_0 \lor 5 \le k.\mathrm{val}$$
     (proof: if $k.\mathrm{val} < 5$ then $k \in L_5 \setminus S_{\mathrm{obs}}(c) = \{l_0\}$, so $k = l_0$).
   - **Step 1.5 (`|guessInIndices c| = 57` and witness map `hJ`)**:
     For every $k \in S_{\mathrm{guess}}(c)$, `c.outputs k` cannot be `.gate r` (else $r \in G_{\mathrm{guess}}(c) = \emptyset$), so `c.outputs k = .input idx` with `64 ≤ idx.val`, i.e., `c.outputs k = .input (Fin.natAdd 64 j)` for $j := \langle idx.\mathrm{val} - 64, \dots \rangle$. Conversely, if $j \in \mathrm{guessInIndices}\ c$ via `c.outputs m = .input (Fin.natAdd 64 j)`, then `¬ wireUsesObs c (c.outputs m)` and `wireUsesGuess c (c.outputs m)`, so $m \in S_{\mathrm{guess}}(c)$. By `Finset.card_bij` (using `hinj` and injectivity of `Fin.natAdd 64`), `(guessInIndices c).card = (S_guess c).card = 57`. Moreover, for every $j \in \mathrm{guessInIndices}\ c$, its bit $m \in S_{\mathrm{guess}}(c)$ satisfies $m \notin S_{\mathrm{obs}}(c)$ (so $m = l_0 \lor 5 \le m.\mathrm{val}$), $m \notin S_{\mathrm{mix}}(c)$ (so $m \neq a \land m \neq b$ for any $a, b \in S_{\mathrm{mix}}(c)$), and $\forall w,\ W.\mathrm{digit}\ w\ j = w_m$.
   - **Step 1.6 (Unified gate pair $(r_a, r_b)$)**:
     Split on `by_cases hl : l₀ ∈ S_mix c`:
     - **Case $l_0 \notin S_{\mathrm{mix}}(c)$**: Set $r_a := \langle 0, \text{by omega}\rangle$ and $r_b := \langle 1, \text{by omega}\rangle : \mathrm{Fin}\ c.\mathrm{size}$. By Step 1.3, pick $a, b \in S_{\mathrm{mix}}(c)$ with `c.outputs a = .gate r_a` and `c.outputs b = .gate r_b`. Since $r_a \neq r_b$, $a \neq b$. Since $a, b \in S_{\mathrm{mix}}(c)$ and $l_0 \notin S_{\mathrm{mix}}(c)$, $a, b \notin S_{\mathrm{obs}}(c)$ and $a, b \neq l_0$, so $5 \le a.\mathrm{val}$ and $5 \le b.\mathrm{val}$. For $k < r_a$: $k.\mathrm{val} < 0$ is impossible (`omega`), so `hprev_a` holds vacuously. For $k < r_b$: $k.\mathrm{val} < 1 \implies k = r_a$, giving `Or.inr` since $\forall w,\ W.\mathrm{tr}\ w\ (\mathrm{.gate}\ r_a) = w_a$.
     - **Case $l_0 \in S_{\mathrm{mix}}(c)$**: Obtain $r_l \in G_{\mathrm{mix}}(c)$ with `c.outputs l₀ = .gate r_l`. Since $c.\mathrm{size} = 3$, $r_l.\mathrm{val} \in \{0, 1, 2\}$. Define explicitly:
       $$(r_a, r_b) := \begin{cases} (\langle 1, \dots\rangle, \langle 2, \dots\rangle) & \text{if } r_l.\mathrm{val} = 0, \\ (\langle 0, \dots\rangle, \langle 2, \dots\rangle) & \text{if } r_l.\mathrm{val} = 1, \\ (\langle 0, \dots\rangle, \langle 1, \dots\rangle) & \text{if } r_l.\mathrm{val} = 2. \end{cases}$$
       In all three branches (verified directly by `omega`): $r_a, r_b, r_l$ are pairwise distinct, $\forall k : \mathrm{Fin}\ c.\mathrm{size},\ k < r_a \to k = r_l$, and $\forall k : \mathrm{Fin}\ c.\mathrm{size},\ k < r_b \to k = r_l \lor k = r_a$. By Step 1.3, pick $a, b \in S_{\mathrm{mix}}(c)$ with `c.outputs a = .gate r_a` and `c.outputs b = .gate r_b`. Distinctness of $r_a, r_b, r_l$ implies $a \neq b$, $a \neq l_0$, $b \neq l_0$; since $a, b \notin S_{\mathrm{obs}}(c)$, Step 1.4 gives $5 \le a.\mathrm{val}$ and $5 \le b.\mathrm{val}$. Finally, by Step 1.1 and `hlow` (since $l_0.\mathrm{val} < 5$),
       $$\forall w : u64,\quad W.\mathrm{tr}\ w\ (\mathrm{.gate}\ r_l) = w.\mathrm{getLsbD}\ l_0.\mathrm{val} = (\mathrm{obs}\ w).\mathrm{getLsbD}\ l_0.\mathrm{val},$$
       which immediately discharges `hprev_a` (with $i = l_0$) and `hprev_b` ($k = r_l \implies \mathrm{Or.inl}\ \langle l_0, \dots\rangle$; $k = r_a \implies \mathrm{Or.inr}\ (\text{Step 1.1})$).

2. `[s2]` `[LEMMA]` `first_high_mix_extra_wire : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps11 obs) (W : InvWitness obs rs c) {r_a : Fin c.size} (hr_a : r_a ∈ G_mix c) {a : Fin 64} (ha5 : 5 ≤ a.val) (hoa : c.outputs a = Cslib.Circuits.Wire.gate r_a) (hprev : ∀ k : Fin c.size, k < r_a → ∃ i : Fin 64, ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate k) = (obs w).getLsbD i.val) {J : Finset (Fin (digitWidth rs))} (hJ : ∀ j ∈ J, ∃ m : Fin 64, m ≠ a ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val), ∃ (α₀ : Fin (digitWidth rs)) (i₀ : Fin 64), α₀ ∉ J ∧ ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)`

   **Why massively simpler than the parent goal**: Local analysis of a single mixed gate `r_a` whose earlier gates all evaluate to observation bits. Completely independent of `c.size ≤ 3`, `S_obs`, `S_guess`, `S_mix`, `hforce1`, and the second gate `r_b`.

   **Complete Bedrock Proof**:
   - **Step 2.1 (Three local `DecObsProps11` exclusions)**:
     - *(a) `obs_and_ne_highBit`*: Suppose $\forall w,\ (o_i(w) \land Y(w)) = w_a$ with $5 \le a.\mathrm{val}$. From `hobs.pair_00_B1 i i`, obtain $r : \mathrm{Fin}\ 32$ such that $w := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ has $o_i(w) = \mathrm{false}$. Since $r.\mathrm{val} < 32 = 2^5 \le 2^{a.\mathrm{val}}$, `BitVec.getLsbD_ofNat` + `Nat.testBit_lt_two_pow` give $(\mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}).\mathrm{getLsbD}\ a.\mathrm{val} = \mathrm{false}$, hence $w_a = \mathrm{true}$. Thus $\mathrm{false} = \mathrm{true}$, contradiction.
     - *(b) `obs_xor2_ne_highBit`*: Suppose $\forall w,\ (o_{i_1}(w) \oplus o_{i_2}(w)) = w_a$ with $5 \le a.\mathrm{val}$. Let $\mathrm{mask} := \mathrm{obsMask}\ [i_1, i_2] = \mathrm{BitVec.twoPow}\ 64\ i_1.\mathrm{val} \oplus \mathrm{BitVec.twoPow}\ 64\ i_2.\mathrm{val}$. Its Hamming weight is $\le 2$ (by induction on `L` using `Finset.card_insert_le`), so $\mathrm{wt}(\mathrm{mask}) + \mathrm{false}.\mathrm{toNat} + \mathrm{true}.\mathrm{toNat} \le 3 \le 6$. For every $r : \mathrm{Fin}\ 64$: on $w := \mathrm{seed64}\ r$, since $5 \le a.\mathrm{val}$, $w_a = \mathrm{decide}(32 \le r.\mathrm{val})$ (for $r < 32$, $\mathrm{ofNat}\ 64\ r$ has bit $a$ false; for $r \ge 32$, $r - 32 < 32$ so $\mathrm{allOnes} \oplus \mathrm{ofNat}\ 64\ (r-32)$ has bit $a$ true). By `gf2Dot_xor`, `gf2Dot_unit`, `gf2Dot_zero`,
       $$\mathrm{gf2InnerProduct}\ \mathrm{mask}\ (\mathrm{obs}\ (\mathrm{seed64}\ r)) = o_{i_1}(\mathrm{seed64}\ r) \oplus o_{i_2}(\mathrm{seed64}\ r) = \mathrm{decide}(32 \le r.\mathrm{val}),$$
       so $(\mathrm{gf2InnerProduct}\ \mathrm{mask}\ (\mathrm{obs}\ (\mathrm{seed64}\ r)) \oplus \mathrm{false} \oplus (\mathrm{true} \land \mathrm{decide}(32 \le r.\mathrm{val}))) = \mathrm{false}$ for all $r : \mathrm{Fin}\ 64$ (valid even when $i_1 = i_2$!). Applying `hobs.lin_indep` yields $\mathrm{true} = \mathrm{false}$, contradiction.
     - *(c) `obs_xor_ne_highBit_bit`*: Suppose $\forall w,\ o_i(w) = (w_a \oplus w_m)$ with $5 \le a.\mathrm{val}$ and $m \neq a$.
       - If $5 \le m.\mathrm{val}$: from `hobs.pair_11_B0 i i`, obtain $r : \mathrm{Fin}\ 32$ such that $w := \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ has $o_i(w) = \mathrm{true}$. Since $r.\mathrm{val} < 32 = 2^5$ and $5 \le a.\mathrm{val}, 5 \le m.\mathrm{val}$, we have $w_a = \mathrm{false}$ and $w_m = \mathrm{false}$, giving $\mathrm{true} = \mathrm{false}$, contradiction.
       - If $m.\mathrm{val} < 5$: by `hobs.low_lt5`, $\forall w,\ w_m = o_m(w)$, so $\forall w,\ (o_i(w) \oplus o_m(w)) = w_a$. This is literally Step 2.1(b) (`obs_xor2_ne_highBit` with $i_1 = i, i_2 = m$, valid even if $i = m$!), contradiction!
   - **Step 2.2 (Unpack gate `r_a`)**:
     Using `Program.lines_eval`, `Program.lines_gate_last`, `Program.lines_gate_castSucc` (exact 40-line `gf2_gate_nonempty_cases` derivation from `Example_1_0.lean` lines 2286–2386), since `r_a ∈ G_mix c` has `wireUsesObs c (.gate r_a)` (hence nonempty support, ruling out `Gf2Op.const`), there exist `isXor : Bool` and `v, v' : Wire (64 + D) c.size` such that:
     - any gate $k$ referenced by $v$ or $v'$ satisfies $k < r_a$,
     - `c.program.wireSupport (.gate r_a) = c.program.wireSupport v ∪ c.program.wireSupport v'`,
     - $\forall w : u64,\ w_a = \mathrm{boolBin}\ \mathrm{isXor}\ (W.\mathrm{tr}\ w\ v)\ (W.\mathrm{tr}\ w\ v')$.
   - **Step 2.3 (Classify arguments of `r_a`)**:
     For any wire $u : \mathrm{Wire}\ (64 + D)\ c.\mathrm{size}$ satisfying $\forall k,\ u = \mathrm{.gate}\ k \to k < r_a$:
     - if $u = \mathrm{.gate}\ k$, `hprev k (hu k rfl)` yields $\exists i : \mathrm{Fin}\ 64,\ \forall w,\ W.\mathrm{tr}\ w\ u = o_i(w)$ (`Obs i`);
     - if $u = \mathrm{.input}\ \iota$ with $\iota.\mathrm{val} < 64$, then $\iota = \mathrm{Fin.castAdd}\ D\ i$, giving $\forall w,\ W.\mathrm{tr}\ w\ u = o_i(w)$ (`Obs i`);
     - if $u = \mathrm{.input}\ \iota$ with $64 \le \iota.\mathrm{val}$, then $\iota = \mathrm{Fin.natAdd}\ 64\ j$, giving $\neg\mathrm{wireUsesObs}\ c\ u$ and $\forall w,\ W.\mathrm{tr}\ w\ u = W.\mathrm{digit}\ w\ j$ (`Guess j`).
   - **Step 2.4 (Exhaustive 4-way case analysis on `(v, v')`)**:
     - `(Obs i₁, Obs i₂)`: if `isXor = false`, contradicts `obs_and_ne_highBit`; if `isXor = true`, contradicts `obs_xor2_ne_highBit`.
     - `(Guess j₁, Guess j₂)`: neither $v$ nor $v'$ uses obs, so by `hsupp`, `¬ wireUsesObs c (.gate r_a)`, contradicting `hr_a`.
     - `(Obs i₀, Guess α₀)` (and symmetrically `(Guess α₀, Obs i₀)` via `boolBin_comm`):
       We have $\forall w,\ w_a = \mathrm{boolBin}\ \mathrm{isXor}\ (o_{i_0}(w))\ (W.\mathrm{digit}\ w\ \alpha_0)$.
       - `isXor = false`: contradicts `obs_and_ne_highBit`.
       - `isXor = true`: rearranging XOR gives $\forall w,\ W.\mathrm{digit}\ w\ \alpha_0 = (w_a \oplus o_{i_0}(w))$. If $\alpha_0 \in J$, then `hJ α₀` gives $m \neq a$ with $\forall w,\ W.\mathrm{digit}\ w\ \alpha_0 = w_m$, hence $\forall w,\ o_{i_0}(w) = (w_a \oplus w_m)$, contradicting `obs_xor_ne_highBit_bit`. Thus $\alpha_0 \notin J$, yielding $\langle \alpha_0, i_0, \dots \rangle$.

3. `[s3]` `[LEMMA]` `second_high_mix_extra_wire : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64} (hobs : DecObsProps11 obs) (W : InvWitness obs rs c) {r_b : Fin c.size} (hr_b : r_b ∈ G_mix c) {a b : Fin 64} (hb5 : 5 ≤ b.val) (hab : a ≠ b) (hob : c.outputs b = Cslib.Circuits.Wire.gate r_b) (hprev : ∀ k : Fin c.size, k < r_b → (∃ i : Fin 64, ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate k) = (obs w).getLsbD i.val) ∨ (∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate k) = w.getLsbD a.val)) {J : Finset (Fin (digitWidth rs))} (hJ : ∀ j ∈ J, ∃ m : Fin 64, m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val), ∃ α₁ : Fin (digitWidth rs), α₁ ∉ J ∧ ((∃ i₁ : Fin 64, ∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨ (∀ w : u64, W.digit w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val)))`

   **Why massively simpler than the parent goal**: Local analysis of a single mixed gate `r_b` whose earlier gates evaluate either to observation bits or to $w_a$. Completely independent of `s1`, `s2`, `c.size ≤ 3`, `S_obs`, `S_guess`, `S_mix`, and `hforce1`.

   **Complete Bedrock Proof**:
   - **Step 3.1 (Local helpers)**: Establish `obs_and_ne_highBit`, `obs_xor2_ne_highBit`, `obs_xor_ne_highBit_bit` (identical to Step 2.1, using `hb5 : 5 ≤ b.val`) plus two 4-line `BitVec.twoPow 64 b.val` helpers:
     - `highBit_ne_bit_and`: if $m \neq b$, then $\neg \forall w,\ w_b = (w_m \land Y(w))$ (at $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$, $w_b = \mathrm{true}$ and $w_m = \mathrm{false}$).
     - `highBit_ne_xor_other_bits`: if $a \neq b$ and $m \neq b$, then $\neg \forall w,\ w_b = (w_a \oplus w_m)$ (at $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$, $w_b = \mathrm{true}$ while $w_a = w_m = \mathrm{false}$).
   - **Step 3.2 (Unpack `r_b` and classify its two arguments `(v, v')`)**:
     Unpack `r_b ∈ G_mix c` into `isXor : Bool` and `v, v' : Wire (64 + D) c.size` exactly as in Step 2.2. Each wire $u$ before `r_b` falls into one of three classes:
     - `Obs i`: $\forall w,\ W.\mathrm{tr}\ w\ u = o_i(w)$ (obs input or earlier gate in the left disjunct of `hprev`),
     - `BitA`: $\forall w,\ W.\mathrm{tr}\ w\ u = w_a$ (earlier gate in the right disjunct of `hprev`),
     - `Guess j`: $u = \mathrm{.input}\ (\mathrm{Fin.natAdd}\ 64\ j)$ with $\neg\mathrm{wireUsesObs}\ c\ u$ and $\forall w,\ W.\mathrm{tr}\ w\ u = W.\mathrm{digit}\ w\ j$.
   - **Step 3.3 (Exhaustive 9-case table on `(v, v')`, with symmetric pairs reduced by `boolBin_comm`)**:
     1. `(Obs i₁, Obs i₂)`: `AND` fails by `obs_and_ne_highBit`; `XOR` fails by `obs_xor2_ne_highBit`.
     2. `(Obs i, BitA)` and `(BitA, Obs i)`: `AND` fails by `highBit_ne_bit_and hab` (at $2^b$); `XOR` gives $o_i(w) = w_b \oplus w_a$, failing by `obs_xor_ne_highBit_bit` (since $5 \le b.\mathrm{val}$ and $a \neq b$).
     3. `(BitA, BitA)`: $w_b = \mathrm{boolBin}\ \mathrm{isXor}\ w_a\ w_a$; evaluate at $w = \mathrm{BitVec.twoPow}\ 64\ b.\mathrm{val}$: since $a \neq b$, $w_a = \mathrm{false}$, giving $\mathrm{true} = \mathrm{boolBin}\ \mathrm{isXor}\ \mathrm{false}\ \mathrm{false} = \mathrm{false}$, contradiction.
     4. `(Obs i₁, Guess α₁)` and `(Guess α₁, Obs i₁)`: `AND` fails by `obs_and_ne_highBit`; `XOR` gives $W.\mathrm{digit}\ w\ \alpha_1 = w_b \oplus o_{i_1}(w)$. If $\alpha_1 \in J$, `hJ α₁` gives $m \neq b$ with $o_{i_1}(w) = w_b \oplus w_m$, contradicting `obs_xor_ne_highBit_bit`. Hence $\alpha_1 \notin J$, yielding `Or.inl ⟨i₁, ...⟩`.
     5. `(BitA, Guess α₁)` and `(Guess α₁, BitA)`: `AND` fails by `highBit_ne_bit_and hab` (at $2^b$); `XOR` gives $W.\mathrm{digit}\ w\ \alpha_1 = w_b \oplus w_a$. If $\alpha_1 \in J$, `hJ α₁` gives $m \neq b$ with $w_b = w_a \oplus w_m$, contradicting `highBit_ne_xor_other_bits hab hmb` (at $2^b$). Hence $\alpha_1 \notin J$, yielding `Or.inr ...`.
     6. `(Guess j₁, Guess j₂)`: neither $v$ nor $v'$ uses obs, so by `hsupp`, `¬ wireUsesObs c (.gate r_b)`, contradicting `hr_b`.

4. `[s4]` `[LEMMA]` `obs_extra_wire_collision_impossible : ∀ {obs : u64 → u64} (hobs : DecObsProps11 obs) {a b i₀ : Fin 64} {f : u64 → Bool} (ha5 : 5 ≤ a.val) (hb5 : 5 ≤ b.val) (hab : a ≠ b) (h0 : ∀ w : u64, f w = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)) (h1 : (∃ i₁ : Fin 64, ∀ w : u64, f w = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨ (∀ w : u64, f w = (w.getLsbD b.val ^^ w.getLsbD a.val))), False`

   **Why massively simpler than the parent goal**: Pure `DecObsProps11` and 64-bit `BitVec` algebra (~35 lines). Contains zero circuits, zero programs, zero wires, and zero mixed-radix encodings.

   **Complete Bedrock Proof**:
   - **Branch 1 (`h1 = Or.inr hba`, so $\forall w,\ f(w) = w_b \oplus w_a$)**:
     For all $w : u64$, $w_a \oplus o_{i_0}(w) = w_b \oplus w_a \implies o_{i_0}(w) = w_b$. By `hobs.pair_11_B0 i₀ i₀`, pick $r : \mathrm{Fin}\ 32$ so $w := \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ satisfies $o_{i_0}(w) = \mathrm{true}$. Since $r.\mathrm{val} < 32 = 2^5$ and $5 \le b.\mathrm{val}$, $w_b = \mathrm{false}$, contradiction.
   - **Branch 2 (`h1 = Or.inl ⟨i₁, hi₁⟩`, so $\forall w,\ f(w) = w_b \oplus o_{i_1}(w)$)**:
     For all $w : u64$, $w_a \oplus o_{i_0}(w) = w_b \oplus o_{i_1}(w) \implies o_{i_0}(w) \oplus o_{i_1}(w) = w_a \oplus w_b$.
     - If $i_0 = i_1$: then $\forall w,\ w_a \oplus w_b = \mathrm{false}$. Evaluate at $w := \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val}$: since $a \neq b$, $w_a = \mathrm{true}$ and $w_b = \mathrm{false}$, giving $\mathrm{true} = \mathrm{false}$, contradiction.
     - If $i_0 \neq i_1$: let $\mathrm{mask} := \mathrm{obsMask}\ [i_0, i_1] = \mathrm{BitVec.twoPow}\ 64\ i_0.\mathrm{val} \oplus \mathrm{BitVec.twoPow}\ 64\ i_1.\mathrm{val}$. Its Hamming weight is $\le 2$, so $\mathrm{wt}(\mathrm{mask}) + \mathrm{false}.\mathrm{toNat} + \mathrm{false}.\mathrm{toNat} \le 2 \le 6$. For every $r : \mathrm{Fin}\ 64$, on $w := \mathrm{seed64}\ r$, since $5 \le a.\mathrm{val}$ and $5 \le b.\mathrm{val}$, we have $w_a = \mathrm{decide}(32 \le r.\mathrm{val}) = w_b$, so $w_a \oplus w_b = \mathrm{false}$. Hence
       $$\mathrm{gf2InnerProduct}\ \mathrm{mask}\ (\mathrm{obs}\ (\mathrm{seed64}\ r)) = o_{i_0}(\mathrm{seed64}\ r) \oplus o_{i_1}(\mathrm{seed64}\ r) = \mathrm{false}$$
       for all $r : \mathrm{Fin}\ 64$. Applying `hobs.lin_indep mask false false` yields $\mathrm{mask} = 0\#64$. Yet taking bit $i_0.\mathrm{val}$ of $\mathrm{mask}$ yields $(\mathrm{BitVec.twoPow}\ 64\ i_0.\mathrm{val}).\mathrm{getLsbD}\ i_0.\mathrm{val} \oplus (\mathrm{BitVec.twoPow}\ 64\ i_1.\mathrm{val}).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$ (since $i_0 \neq i_1$), contradicting $(0\#64).\mathrm{getLsbD}\ i_0.\mathrm{val} = \mathrm{false}$.

5. `[s5]` `[LEMMA]` `obs_allOnes_forcing_witness : ∀ {obs : u64 → u64} (hobs : DecObsProps11 obs) {l₀ a : Fin 64} (hl₀5 : l₀.val < 5) (ha5 : 5 ≤ a.val) (i₀ : Fin 64), ∃ w : u64, w.getLsbD l₀.val = true ∧ (∀ m : Fin 64, 5 ≤ m.val → m ≠ a → w.getLsbD m.val = true) ∧ (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) = true`

   **Why massively simpler than the parent goal**: Pure 20-line `DecObsProps11` + `BitVec` witness construction. Contains zero circuits, zero programs, zero wires, and zero mixed-radix encodings.

   **Complete Bedrock Proof**:
   Split on `by_cases hi : i₀ = l₀`:
   - **Case $i_0 = l_0$**: Take $w := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val}$.
     - Since $l_0.\mathrm{val} < 5 \le a.\mathrm{val}$, $l_0 \neq a$, so $(\mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val}).\mathrm{getLsbD}\ l_0.\mathrm{val} = \mathrm{false}$ and $w_{l_0} = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$.
     - For any $m : \mathrm{Fin}\ 64$ with $m \neq a$: $(\mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val}).\mathrm{getLsbD}\ m.\mathrm{val} = \mathrm{false}$, so $w_m = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$.
     - $w_a = \mathrm{true} \oplus \mathrm{true} = \mathrm{false}$, and by `hobs.low_lt5 w l₀.val hl₀5`, $o_{l_0}(w) = w_{l_0} = \mathrm{true}$. Hence $w_a \oplus o_{l_0}(w) = \mathrm{false} \oplus \mathrm{true} = \mathrm{true}$.
   - **Case $i_0 \neq l_0$**: By `hobs.pair_01_B1 i₀ l₀ hi`, obtain $r : \mathrm{Fin}\ 32$ such that $w := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}$ satisfies $o_{i_0}(w) = \mathrm{false}$ and $o_{l_0}(w) = \mathrm{true}$.
     - By `hobs.low_lt5 w l₀.val hl₀5`, $w_{l_0} = o_{l_0}(w) = \mathrm{true}$.
     - For any $m : \mathrm{Fin}\ 64$ with $5 \le m.\mathrm{val}$: since $r.\mathrm{val} < 32 = 2^5$, $(\mathrm{BitVec.ofNat}\ 64\ r.\mathrm{val}).\mathrm{getLsbD}\ m.\mathrm{val} = \mathrm{false}$, so $w_m = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$.
     - In particular, $5 \le a.\mathrm{val} \implies w_a = \mathrm{true}$, so $w_a \oplus o_{i_0}(w) = \mathrm{true} \oplus \mathrm{false} = \mathrm{true}$.

6. `[s6]` `[ELEM]` Combine `s1`–`s5` with `hforce1` and `Finset` pigeonhole to derive `False`.

   Let `W : InvWitness obs rs c := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩`.
   1. Apply `s1` (`obs4_mix3_topology hobs.low_lt5 hsize W hinj hobsSub hobs4 h57 hmix3`) to obtain `l₀, a, b, r_a, r_b` with `hl₀5, ha5, hb5, hab, hr_a, hr_b, hoa, hob, hJcard, hJ, hprev_a, hprev_b`.
   2. Apply `s2` (`first_high_mix_extra_wire hobs W hr_a ha5 hoa hprev_a (fun j hj => let ⟨m, hma, _, _, hmw⟩ := hJ j hj; ⟨m, hma, hmw⟩)`) to obtain `α₀, i₀, hα₀, h0`.
   3. Apply `s3` (`second_high_mix_extra_wire hobs W hr_b hb5 hab hob hprev_b (fun j hj => let ⟨m, _, hmb, _, hmw⟩ := hJ j hj; ⟨m, hmb, hmw⟩)`) to obtain `α₁, hα₁, h1`.
   4. Apply `hforce1 (guessInIndices c) hJcard`:
      - **Left disjunct (`hD : digitWidth rs ≤ 58`)**: Prove `α₀ = α₁` by `by_contra hne`: since `α₀ ∉ insert α₁ (guessInIndices c)` and `α₁ ∉ guessInIndices c`, `Finset.card_le_univ` gives `59 = (insert α₀ (insert α₁ (guessInIndices c))).card ≤ digitWidth rs ≤ 58`, contradicting `omega`. Substitute `α₁ = α₀` and apply `s4` (`obs_extra_wire_collision_impossible hobs ha5 hb5 hab h0 h1`).
      - **Right disjunct (`hF : ∀ g, (∀ j ∈ J, digitBits rs g j = true) → ∀ e ∉ J, digitBits rs g e = false`)**: Apply `s5` (`obs_allOnes_forcing_witness hobs hl₀5 ha5 i₀`) to get `⟨w, hwl₀, hwhi, hxor⟩`. For every `j ∈ guessInIndices c`, `hJ j hj` yields `m` with `m ≠ a`, `m = l₀ ∨ 5 ≤ m.val`, and `W.digit w j = w.getLsbD m.val`; in either case (`m = l₀` via `hwl₀`, or `5 ≤ m.val` via `hwhi m hm5 hma`), `W.digit w j = true`. Applying `hF (W.guess w) hJtrue α₀ hα₀` yields `W.digit w α₀ = false`. Rewriting with `h0 w` and `hxor` yields `true = false`, contradiction.

## 4. Supporting Evidence & Positive Test Cases
All empirical barriers, all-ones witnesses, and 3-gate orderings were verified directly in `scratch/verify_obs4_mix3.py` against the bit-exact Xoroshiro128++ `decorationObs 1 1` from [Minecraft/Reference.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Reference.lean):

1. **Cross-check of `decorationObs 1 1` against root certificate**:
   - `obs(seed64 0) = 0xa7b093feab808800`, `obs(seed64 63) = 0xaeb59e2ee1f8a540` (bit-exact match with root blueprint).
   - `obs64` GF(2) rank = 64; nullspace weights of `[obs64, 1, v_hi]` are `wt(u64) = 28`, `wt(u65) = 35`, `wt(u64 ^ u65) = 31` (all $\ge 7 > 6$).
   - `low_lt5` verified on all 64 `seed64` values, all 59 `allOnes ^ 2^k` ($k \in 5..63$), and all 59 `2^k` ($k \in 5..63$).
2. **Exhaustive barrier verification across all bit indices**:
   | Barrier / Lemma | Domain Tested | Failures |
   |---|---|---|
   | `not_zero_B0`, `not_one_B1` | All $i \in \{0..63\}$ (64 cases) | 0 |
   | `pair_01_B1` | All $i \neq j \in \{0..63\}$ (4,032 pairs) | 0 |
   | `obs_xor_ne_highBit_bit` (`s2`, `s3`) | All $i \in \{0..63\}, a \in \{5..63\}, m \neq a \in \{0..63\}$ (237,888 triples, including $m < 5$ and $i = m$) | 0 |
   | `obs_xor2_ne_highBit` (`s2`, `s3`) | All $i_1, i_2 \in \{0..63\}, a \in \{5..63\}$ (241,664 triples, including $i_1 = i_2$) | 0 |
   | `obs_pair_xor_ne_highBits` (`s4`) | All $i_0 \neq i_1 \in \{0..63\}$ on `seed64` (4,032 pairs); $i_0 = i_1$ algebraically at $2^a$ | 0 |
   | `obs_allOnes_forcing_witness` (`s5`) | All $l_0 \in \{0..4\}, i_0 \in \{0..63\}, a \in \{5..63\}$ (18,880 triples, covering both $i_0 = l_0$ via `allOnes ^ 2^a` and $i_0 \neq l_0$ via `pair_01_B1`) | 0 |
3. **Explicit `Fin 3` gate-ordering verification (`s1`, case $l_0 \in S_{\mathrm{mix}}$)**:
   | $r_l$ | $(r_a, r_b)$ | $\{k : \mathrm{Fin}\ 3 \mid k < r_a\}$ | $\{k : \mathrm{Fin}\ 3 \mid k < r_b\}$ | Predecessor invariants satisfied? |
   |---|---|---|---|---|
   | `0` | `(1, 2)` | `{0} = {r_l}` | `{0, 1} = {r_l, r_a}` | Yes |
   | `1` | `(0, 2)` | `∅` | `{0, 1} = {r_a, r_l}` | Yes |
   | `2` | `(0, 1)` | `∅` | `{0} = {r_a}` | Yes |

## 5. Adversarial Refutation & Falsification Attempts
1. **Boundary $D = 57$ (`J = Finset.univ`, zero extra wires)**:
   - *Attack*: What if `digitWidth rs = 57` so no wire exists outside $J$? Does `hforce1` return `Or.inl (57 ≤ 58)` and break anything?
   - *Result*: Avoided cleanly. In `s2`, if $\alpha_0 \in J$, `obs_xor_ne_highBit_bit` derives `False` directly (so `s2` already proves `False` vacuously when `J = Finset.univ`). Moreover, in `s6`, `insert α₀ (insert α₁ J)` having cardinality $59 \le D \le 58$ still forces $\alpha_0 = \alpha_1$ for $D = 57$ as well as $D = 58$.
2. **Degenerate `i₀ = l₀` in all-ones forcing (`s5`)**:
   - *Attack*: When $l_0 \in S_{\mathrm{guess}}(c)$, every $w \in B_1$ with $w_{l_0} = \mathrm{true}$ has $o_{l_0}(w) = w_{l_0} = \mathrm{true}$, so `pair_01_B1 i₀ l₀` CANNOT be called when $i_0 = l_0$ (this matches the refuted `not_one_B1_half` shortcut documented in root `findings.md`).
   - *Result*: Avoided cleanly in `s5` by splitting on `i₀ = l₀` and taking $w^* = \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val}$, which flips bit $a$ to `false` while keeping bit $l_0$ (`l₀ < 5 ≤ a ⇒ l₀ ≠ a`) and every $m \neq a$ equal to `true`, yielding $w^*_a \oplus o_{l_0}(w^*) = \mathrm{false} \oplus \mathrm{true} = \mathrm{true}$.
3. **Self-feeding / low-bit gate `r_l` feeding `r_p` or `r_q` (`s2`, `s3`)**:
   - *Attack*: When $l_0 \in S_{\mathrm{mix}}(c)$ and $r_l = 0$, gate $r_a = 1$ can read `(r_l, r_l)` or `(r_l, obs i)` and STILL belong to `G_mix c` because `wireUsesGuess c (.gate r_l)` holds!
   - *Result*: Avoided cleanly. Neither `s2` nor `s3` assumes `(Obs, Obs)` violates `wireUsesGuess`; instead, BOTH explicitly refute `(Obs i₁, Obs i₂)` (including $i_1 = i_2 = l_0$) via `obs_and_ne_highBit` (`AND`) and `obs_xor2_ne_highBit` (`XOR`, where `obsMask [i₁, i₁] = 0` has weight 0 and `chi = true` still contradicts `lin_indep`).
4. **Low bit $m = l_0 < 5$ inside $J$ (`s2`, `s3`)**:
   - *Attack*: When $l_0 \in S_{\mathrm{guess}}(c)$, one wire $j \in J$ evaluates to $w_{l_0}$ ($l_0 < 5$), so $w_m$ does NOT vanish on $B_0$!
   - *Result*: Avoided cleanly. `hJ` in `s2` and `s3` requires only `m ≠ a` (resp. `m ≠ b`), NOT `5 ≤ m.val`. In `obs_xor_ne_highBit_bit`, the $m.\mathrm{val} < 5$ branch replaces $w_m$ by $o_m(w)$ via `hobs.low_lt5` and applies `obs_xor2_ne_highBit` (`lin_indep` on `seed64`), which holds even when $i = m$. In `s3` Case 5 (`w_b = w_a ⊕ w_m`), evaluating at $2^b$ requires only $a \neq b$ and $m \neq b$, not $5 \le m$.
5. **Degenerate `i₀ = i₁` in collision refutation (`s4`)**:
   - *Attack*: When `i₀ = i₁`, `obsMask [i₀, i₁] = 0`, so `lin_indep` with `c1 = false, chi = false` does NOT yield a contradiction.
   - *Result*: Avoided cleanly in `s4` by explicitly splitting on `i₀ = i₁`: when `i₀ = i₁`, $w_a \oplus w_b = \mathrm{false}$ is refuted immediately at $w = \mathrm{BitVec.twoPow}\ 64\ a.\mathrm{val}$ (since $a \neq b$).
6. **Necessity of `hforce1` (sanity counterexample)**:
   - *Probe*: Verified in `scratch/verify_obs4_mix3.py` that dropping `hforce1` (allowing $D = 60$ with 3 unconstrained extra guess wires $e_0 = w_{61} \oplus o_0$, $e_1 = w_{62} \oplus o_1$, $e_2 = w_{63} \oplus o_2$ and $S_{\mathrm{obs}} = \{0, 1, 2, 3\}$, $S_{\mathrm{guess}} = \{4..60\}$, $S_{\mathrm{mix}} = \{61, 62, 63\}$) yields a valid 3-gate inverting circuit for `decorationObs 1 1`. Thus `hforce1` is mathematically essential.
7. **Degenerate `digitWidth rs = 0` or `rs.prod = 0`**:
   - If `rs.prod = 0`, `W.guess 0#64 : Fin 0` is impossible. If `digitWidth rs = 0`, `(guessInIndices c).card = 57` in `s1` is impossible (and in `s2`/`s3`, `wireUsesGuess` requires an input index $\ge 64$, impossible in `Fin (64 + 0)`). Zero `Nat` subtraction or division appears in any subgoal signature.

## 6. Freshness & Anti-Recycling Audit
- **Prior attempts (§6)**: 0 prior decomposition or proof attempts on `card57_obs4_mix3_impossible`; zero recycled subgoals.
- **No unproved sibling citations**: None of `s1`–`s6` cites any unproved sibling or cousin node (`card57_allMix_impossible`, `card57_oneConst_impossible`, `card57_oneObs_impossible`, `card57_oneGuess_nonOutput_impossible`, `card57_oneGuess_output_impossible`, `digitBits_allOnes_forcing_k`, `regime_card58_impossible`, `regime_card56_impossible`, `obs_only_regime_bounds`, `decorationSeed_1_1_empirical_props`).
- **No refuted shortcuts**: Complies with all refuted shortcuts listed in root `findings.md` (specifically handles `i₀ = l₀` algebraically via `allOnes ⊕ 2^a` rather than `not_one_B1_half`).

## 7. Open Risks
- **Minor shared helper repetition between `s2` and `s3`**: Because `s2` and `s3` are independent parallel leaves and `Example_1_0.lean` keeps `gf2_gate_nonempty_cases` and `obsMask_weight_le` private, each of `s2` and `s3` will locally derive `gf2_gate_nonempty_cases` (~35 lines) and `obs_xor2_ne_highBit` / `obs_xor_ne_highBit_bit` (~30 lines). This is tiny, completely standard (verbatim pattern in `Example_1_0.lean`), and buys full 5-way parallel dispatch with zero dependency bottlenecks.
- **`InvWitness` naming in root scaffold**: We verified in root `findings.md` that `InvWitness`, `InvWitness.env`, `InvWitness.tr`, `InvWitness.digit` are hoisted in `-- [START_DEFINITIONS]`, and `s6` constructs `W` directly via `⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩` without relying on `CircuitInverts.witness`.
