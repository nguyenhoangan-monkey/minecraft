# Concrete Informal Proof Notes: `decoration_seed_1_1_3_2pow58_impossible`

## 1. Mathematical Goal & Core Ideas

We prove:
$$\neg\,\mathrm{DecorationSeedTheorem}\;1\;1\;3\;(2^{58}).$$
Expanding `DecorationSeedTheorem`, `HaveToGuessXTimes`, and `CircuitDecoder`, and simulating the affine-LUT circuit over GF(2) (`circuitDecoder_bitVec_iff`, `concreteUFast_gf2Fast`), this reduces to showing that there do not exist a mixed-radix base list $rs : \mathrm{List}\;\mathbb{N}$ with $rs.\mathrm{prod} \le 2^{58}$ and a GF(2) circuit $c : \mathrm{Gf2Circuit}\;(64 + \mathrm{digitWidth}\;rs)\;64$ with $c.\mathrm{size} \le 3$ that inverts $\mathrm{obs} := \mathrm{decorationObs}\;1\;1$ (`CircuitInverts obs rs c`: for every $w \in \{0,1\}^{64}$, there exists $g \in \mathrm{Fin}\;rs.\mathrm{prod}$ such that $\mathrm{BitVec.ofFnLE}(c.\mathrm{eval}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;(\mathrm{obs}\;w)\;g)) = w$).

### Named Mathematical Ideas
1. **2-adic truncation + GF(2) dual-basis certification + finite reflection (`decorationObs_1_1_props`):**
   - For chunk $(1,1)$, $16 \cdot 1 + 16 \cdot 1 = 32 \equiv 0 \pmod{32}$, so `decorationSeed_xor_mask_setWidth` gives $(\mathrm{obs}\;w)_j = w_j$ for all $j < 5$.
   - On the 64-seed table `seed64`, the $64 \times 64$ GF(2) observation matrix has full rank $64$, certified by an explicit dual basis `dualRows11`. The unique masks for $\mathbf{1}$, $v_{\mathrm{hi}}$, and $\mathbf{1} \oplus v_{\mathrm{hi}}$ have weights $28, 35, 31 \ge 7$, certifying GF(2) linear independence up to weight $6$.
   - Pairwise all-4-pattern realizations (`pair_pattern_lo`, `pair_pattern_hi`), implication exclusions (`pair_not_imp_hi_b`, `triple_not_imp_hi`), and triple-AND/XOR non-vanishing (`triple_and_xor_not_zero`) are certified via `orMaskList`.
   - Six separating seeds `sep6` whose high bits ($k \ge 5$) equal $\mathrm{testBit}(k, t)$ separate all distinct high-bit pairs while vanishing on all 7 triples whose AND vanishes on `seed64` (`triple_and_sep6`).
2. **Mixed-radix support invariant (`mixed_radix_bounds`):**
   - Unique prime-power factorization of $2^M$ yields $rs.\mathrm{prod} = 2^M \implies \mathrm{digitWidth}\;rs = M$.
   - Peeling the highest bit of each digit yields $2^{|\mathrm{trueBits}(rs, g)|} \le rs.\mathrm{prod}$, strict whenever $|\mathrm{trueBits}(rs, g)| < \mathrm{digitWidth}\;rs$. This immediately yields all-ones forcing at both $+1$ ($rs.\mathrm{prod} \le 2^{M+1}$) and $+2$ ($rs.\mathrm{prod} \le 2^{M+2}$).
3. **Wire-support partition & 5-shape structural induction on $\le 3$-gate obs-only cones (`circuit_basic_and_obs_lt_five`):**
   - Surjectivity onto $S_{\mathrm{guess}} \to \mathrm{Bool}$ gives $2^{|S_{\mathrm{guess}}|} \le rs.\mathrm{prod}$; injectivity and non-constancy partition $\mathrm{Fin}\,64 = S_{\mathrm{obs}} \sqcup S_{\mathrm{guess}} \sqcup S_{\mathrm{mix}}$ with $|S_{\mathrm{mix}}| \le |G_{\mathrm{mix}}| \le c.\mathrm{size} \le 3$.
   - Induction on the number of earlier guess-free gates ($0, 1, 2$) shows every guess-free gate in a $\le 3$-gate circuit obeys `ObsCone3Shape` (5 clauses), each refuted for any high seed bit $w_k$ ($k \ge 5$) by `DecObsProps11`. Hence $S_{\mathrm{obs}} \subseteq \{0, 1, 2, 3, 4\}$, $|S_{\mathrm{obs}}| \le 5$, forcing $|S_{\mathrm{guess}}| \in \{56, 57, 58\}$.
4. **Equal-cardinality bijection & algebraic exclusion (`regime_card58_impossible`):**
   - When $|S_{\mathrm{guess}}| = 58$, $2^{58} \le rs.\mathrm{prod} \le 2^{58}$ forces $rs.\mathrm{prod} = 2^{58}$ and $D = \mathrm{digitWidth}\;rs = 58$.
   - When $G_{\mathrm{const}} = \emptyset$ and $|S_{\mathrm{guess}}| = D$, the guess evaluation map $\Phi : (\mathrm{Fin}\,D \to \mathrm{Bool}) \to (S_{\mathrm{guess}} \to \mathrm{Bool})$ is a surjection between equal finite sets, hence bijective with $\Phi(0) = 0$; clearing $S_{\mathrm{guess}}$ zeroes all guess inputs and guess-only gates.
   - Combined with `DecObsProps11` (including `sep6` for the triple-AND case and low-bit handling when $|S_{\mathrm{obs}}| \in \{3, 4\}$), all subcases (`R58a` and `R58b`) reach contradiction.
5. **All-ones forcing ($+1$), unified linear/AND exclusion, and pigeonhole injection (`regime_card57_impossible`, `[CRUX]`):**
   - When $|S_{\mathrm{guess}}| = 57$, either $|S_{\mathrm{obs}}| = 4, |S_{\mathrm{mix}}| = 3$ (`R57a`, with low bit $u \in \{0..4\} \setminus S_{\mathrm{obs}}$ handled in $S_{\mathrm{guess}}$ via $w = \mathrm{allOnes} \oplus 2^a$ / `pair_pattern_hi`, or in $S_{\mathrm{mix}}$ via shifting the two high mixed outputs), or $|S_{\mathrm{obs}}| = 5, |S_{\mathrm{mix}}| = 2$ (`R57b.1`–`R57b.4`).
   - Every surviving gate configuration forces extra guess wires outside $J$, defeated by $+1$ all-ones forcing (`D ≥ 59`), `unified_final_gate_impossible` (`D ≤ 58`), two-seed comparison $w_0 = \mathrm{allOnes} \oplus 2^a$ vs $w_1 = \mathrm{allOnes}$ (`R57b.4` Choice `(1,2)`), or the explicit pigeonhole injection `Option (Fin 58 → Bool) ↪ Fin rs.prod` (`R57b.3` Shapes (ii) and (iii.1)).
6. **All-ones forcing ($+2$) & pigeonhole injection (`regime_card56_impossible`):**
   - When $|S_{\mathrm{guess}}| = 56$, $|S_{\mathrm{obs}}| + 56 + |S_{\mathrm{mix}}| = 64$ with $|S_{\mathrm{obs}}| \le 5, |S_{\mathrm{mix}}| \le 3$ forces $S_{\mathrm{obs}} = \{0..4\}$, $|S_{\mathrm{mix}}| = |G_{\mathrm{mix}}| = c.\mathrm{size} = 3$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = G_{\mathrm{guess}} = \emptyset$, and $|J| = 56$.
   - Gates $0, 1, 2$ force three pairwise distinct extra guess wires $\alpha_0, \alpha_1, \alpha_2 \notin J$ (so $D \ge 59$), with $\alpha_0 = w_a \oplus o_{i_0}$, $\alpha_1 \in \{w_b \oplus o_{i_1}, w_b \oplus w_a\}$, $\alpha_2 \in \{w_{c_{\mathrm{out}}} \oplus o_{i_2}, w_{c_{\mathrm{out}}} \oplus w_a, w_{c_{\mathrm{out}}} \oplus w_b\}$.
   - Any obs bit in $\alpha_1$ or $\alpha_2$ sets two distinct wires outside $J$ to `true` on `seed64 r` ($r \in 32..63$) where all 56 bits of $J$ are `true`, contradicting $+2$ all-ones forcing (`hsupp` with $58 < 59 \le D$ and $rs.\mathrm{prod} \le 2^{58}$).
   - Pure-seed $\alpha_1 = w_b \oplus w_a$ and $\alpha_2 = w_{c_{\mathrm{out}}} \oplus w_x$ ($x \in \{a, b\}$) yield a surjection $P : \mathrm{u64} \to ((S_{\mathrm{guess}} \to \mathrm{Bool}) \times \mathrm{Bool} \times \mathrm{Bool})$ factoring through $W.\mathrm{guess}$ while $q(w) = \alpha_0(w)$ takes both values on $P^{-1}(0)$ (`0..31`), giving $2^{58} + 1 \le rs.\mathrm{prod} \le 2^{58}$, contradiction.

## 2. Top-Level Assembly Proof (Closed)

Assume `h : DecorationSeedTheorem 1 1 3 (2 ^ 58)`.
1. Unpack `⟨N, hNle, R, hdec⟩ := h`.
2. By `concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)`, obtain `rs : List ℕ`, `hrs : rs.prod = N`, `c : Gf2Circuit (64 + digitWidth rs) 64`, `hsize : c.size ≤ 3`, and `heval : ∀ o g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs o g)) = R.reconstruct o (g.cast hrs)`.
3. From `hrs` and `hNle`, `hprod_le : rs.prod ≤ 2 ^ 58`.
4. For every `w : u64`, let `g := (R.witness w).cast hrs.symm : Fin rs.prod`. Since `g.cast hrs = R.witness w`, `heval` and `R.complete w` yield `BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (decorationObs 1 1 w) g)) = w`. Hence `hinv : CircuitInverts (decorationObs 1 1) rs c`.
5. Apply `decorationObs_1_1_props` to get `hobs : DecObsProps11 (decorationObs 1 1)`.
6. Apply `mixed_radix_bounds rs` to get `hmr_pow : ∀ M, rs.prod = 2 ^ M → digitWidth rs = M` and `hsupp`.
7. Apply `circuit_basic_and_obs_lt_five hobs hsize hinv` to get `hinj`, `hne`, `hcap : 2 ^ (S_guess c).card ≤ rs.prod`, `hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64`, `hmixle : (S_mix c).card ≤ (G_mix c).card`, and `hobsSub : S_obs c ⊆ {0, 1, 2, 3, 4}`.
8. Cardinality bounds:
   - `(S_obs c).card ≤ ({0, 1, 2, 3, 4} : Finset (Fin 64)).card = 5`.
   - `(S_mix c).card ≤ (G_mix c).card ≤ Fintype.card (Fin c.size) = c.size ≤ 3`.
   - `2 ^ (S_guess c).card ≤ rs.prod ≤ 2 ^ 58`, so `(S_guess c).card ≤ 58` by strict monotonicity of `2 ^ ·`.
   - Together with `hsum`, `(S_guess c).card ∈ {56, 57, 58}`.
9. Case split on `(S_guess c).card`:
   - `56`: apply `regime_card56_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h56`.
   - `57`: apply `regime_card57_impossible hobs hprod_le hsupp hsize hinv hinj hne hsum hmixle hobsSub h57`.
   - `58`: since `2 ^ 58 = 2 ^ (S_guess c).card ≤ rs.prod ≤ 2 ^ 58`, we have `rs.prod = 2 ^ 58`, so `hmr_pow 58` gives `hw58 : digitWidth rs = 58`; apply `regime_card58_impossible hobs hw58 hsize hinv hinj hne hsum hmixle hobsSub h58`.
Every branch derives `False`. QED.

## 3. Decomposition Structure & 4-Point Semantic Self-Audit

Because the proof naturally factors into 6 self-contained, orthogonal theorems (matching `scratch/blueprint.md` steps `[s2]`–`[s7]`, totaling ~4000 lines if inlined), we decompose early into those exact 6 subgoals in `-- [START_SUBGOALS]` and realize `[s1]` + `[s8]` inline in `-- [START_PROOF]`.

### Audit Checklist
1. **Boundary & Counterexample:**
   - `mixed_radix_bounds`: checked on `rs = []`, `[0]`, `[1]`, `[1, 3, 5, 1]`, `[3, 5, 2^54]`. When `0 ∈ rs`, `Fin 0` is empty and `0 = 2^M` is false, so both conjuncts hold vacuously.
   - `circuit_basic_and_obs_lt_five`: holds for all `c.size ∈ {0, 1, 2, 3}` and all `rs` (in particular `CircuitInverts` forces `rs.prod > 0` and nonempty outputs).
   - `regime_card58_impossible`, `regime_card57_impossible`, `regime_card56_impossible`: checked on `c.size ∈ {0, 1, 2, 3}` (`c.size = 0` impossible since `5 + 58 + 0 = 63 < 64`), constant gates `const false`/`const true`, low bits `u ∈ {0..4} \ S_obs`, and non-power-of-two `rs`.
   - `sep6`: verified bit-by-bit that for every `t : Fin 6` and `5 ≤ k < 64`, `(sep6 t).getLsbD k = k.testBit t.val`.
2. **Hypothesis Completeness:**
   - Every regime lemma receives `hobs : DecObsProps11 obs`, `hsize : c.size ≤ 3`, `hinv`, `hinj`, `hne`, `hsum`, `hmixle`, `hobsSub`, plus its exact regime hypothesis (`hw : digitWidth rs = 58` and `hcard58`; or `hprod`, `hsupp`, and `hcard57`/`hcard56`). No implicit assumptions remain in prose.
3. **Anti-Tautology & Genuine Progress:**
   - Six mutually independent lemmas partitioning orthogonal mathematical domains (finite evaluation/reflection; pure natural-number mixed-radix arithmetic; 3-gate obs-only exclusion; and three disjoint guess-cardinality regimes `58`, `57`, `56`). None restates the target; `[CRUX]` lives explicitly in `regime_card57_impossible`.
4. **Strict Typing:**
   - All arithmetic in signatures uses `ℕ`, `BitVec 64` (`u64`), `Fin`, `Bool`, `Finset`; zero `Nat` division or subtraction in any subgoal signature (only `r.val - 32` inside `seed64` guarded by `¬ r.val < 32`).
