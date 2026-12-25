# Blueprint: decoration_seed_1_1_3_2pow58_impossible
Revision: 1

## 1. Statement
We must prove:
$$\neg\,\mathrm{DecorationSeedTheorem}\ 1\ 1\ 3\ (2^{58}).$$
Unpacking the formal definitions in `Minecraft.Decoration.Definition`, `Minecraft.Computability.Reconstructor`, and `Minecraft.Computability.Unranker`, `DecorationSeedTheorem 1 1 3 (2 ^ 58)` asserts that there exist:
- a guess count $N \le 2^{58}$,
- a guess inversion $R : \mathrm{GuessInversion}\ (\mathrm{decorationObs}\ 1\ 1)\ (\mathrm{Fin}\ N)$ (consisting of `reconstruct : u64 → Fin N → u64`, `witness : u64 → Fin N`, and `complete : ∀ w, reconstruct (obs w) (witness w) = w`), where $\mathrm{obs}(w) := \mathrm{decorationSeed}\ w\ 1\ 1 = (16 a(w) + 16 b(w)) \oplus w$, and
- a mixed-radix affine-LUT circuit decoder of `affineLUTCost ≤ 3` implementing `R.reconstruct` over a list of radices `rs : List Nat` with `rs.prod = N`.

Our goal is to derive `False` from the existence of such a decoder.

**Calibration.** This is a research-level formal circuit lower bound combining three distinct mathematical domains: (i) 2-adic / pseudorandom properties of `decorationSeed · 1 1` (unlike `(1, 0)`, here $16 \cdot 1 + 16 \cdot 1 = 32 \equiv 0 \pmod{32}$, so all five low bits $w_0, \dots, w_4$ equal $o_0, \dots, o_4$ with **zero** gates, leaving all 3 GF(2) gates free for obs-only and mixed formulas, including the $|S_{\mathrm{dir}}| = 56$ regime), (ii) mixed-radix unranker fiber combinatorics (`digitBits`), and (iii) exhaustive small-circuit Boolean elimination over $\mathbb{F}_2$ for 1, 2, and 3 output gates. It is comparable in depth to an IMO/Putnam-level combinatorial-algebraic impossibility theorem coupled with a certified finite-seed cryptographic check, and it naturally divides into **5 independent, orthogonal subgoals** (plus an elementary simulation reduction and final wire-support case split).

## 2. Strategy
We decouple the cryptographic properties of `obs := decorationObs 1 1` from the circuit lower bound via an abstract interface `DecObsProps obs` certified on 128 concrete seeds ($W_{\mathrm{bot}}, W_{\mathrm{top}}, W_{\mathrm{extra}}$) together with an explicit $64 \times 64$ $\mathbb{F}_2$-inverse matrix $V^{-1}$ on $W_{64} = W_{\mathrm{bot}} \cup W_{\mathrm{top}}$. After simulating the affine-LUT decoder by a `Gf2Circuit` $c$ of size $\le 3$ (`concreteUFast_gf2Fast`), we partition the 64 output bits syntactically by `Program.wireSupport` into obs-only ($J_{\mathrm{obs}}$), direct-guess ($J_{\mathrm{dir}}$, size $M$), pure-guess gates ($J_{\mathrm{pgate}}$), and mixed gates ($J_{\mathrm{mixed}}$), with $K := |J_{\mathrm{pgate}}| + |J_{\mathrm{mixed}}| \le c.\mathrm{size} \le 3$. A unified single-output 3-gate obstruction proves $J_{\mathrm{obs}} \subseteq \{0, 1, 2, 3, 4\}$ (so $|J_{\mathrm{obs}}| \le 5$), while pure-guess surjectivity gives $M + |J_{\mathrm{pgate}}| \le 58$, leaving only $M \in \{56, 57, 58\}$ and four $(|J_{\mathrm{obs}}|, M, K)$ regimes. A general mixed-radix **all-ones fiber lemma** proves that the all-ones fiber $F_1 = \pi_{S_{\mathrm{dir}}}^{-1}(\vec{1})$ has minimum size $k = |F_1| \le rs.\mathrm{prod} / 2^M \in \{1, 2, 3, 4\}$, has an explicit initial-segment structure (at most 2 active extra bits on $F_1$, all other extra bits forced to $0$, and zero dead bits whenever $rs.\mathrm{prod} = 2^{58}$), and thereby reduces every remaining regime ($M = 58$; $M = 57, K = 2$; $M = 57, K = 3$; $M = 56, K = 3$) to elementary contradictions against `DecObsProps obs`. **The difficulty is distributed** across five mutually independent `[LEMMA]` components (`s2`–`s6`), so no single step carries the `[CRUX]` tag.

## 3. Proof

### Shared Definitions (to be placed in the shared definitions block)
Let `u64 := BitVec 64`. Define the fixed seed families:
- `seedBot (k : Fin 32) : u64 := BitVec.ofNat 64 k.val` (bits $0..4$ equal $k$, bits $5..63$ are `false`).
- `seedTop (k : Fin 32) : u64 := (BitVec.allOnes 64 <<< 5) ||| BitVec.ofNat 64 k.val` (bits $0..4$ equal $k$, bits $5..63$ are `true`; numerically `0xffffffffffffffe0 ||| k`).
- `seed64 (s : Fin 64) : u64 := if h : s.val < 32 then seedBot ⟨s.val, h⟩ else seedTop ⟨s.val - 32, by omega⟩`.
- `seedExtra (t : Fin 64) : u64 := mix64 (BitVec.ofNat 64 t.val)`.
- For any `obs : u64 → u64` and `i : Fin 64`:
  `obsVec64 (obs : u64 → u64) (i : Fin 64) : u64 := BitVec.ofFnLE fun s : Fin 64 => (obs (seed64 s)).getLsbD i.val`.
- `targetVec64 : u64 := BitVec.ofFnLE fun s : Fin 64 => decide (32 ≤ s.val)` (numerically `0xffffffff00000000#64`, matching `(seed64 s).getLsbD j` for every $j \ge 5$).

Define the abstract observation interface `DecObsProps (obs : u64 → u64) : Prop` as the conjunction (or `structure`) of six properties:
1. `low5`: $\forall w : \mathrm{u64},\ \forall j : \mathrm{Fin}\ 5,\ (\mathrm{obs}\ w).\mathrm{getLsbD}\ j.\mathrm{val} = w.\mathrm{getLsbD}\ j.\mathrm{val}$.
2. `pair_surj_top`: $\forall a\ b : \mathrm{Fin}\ 64,\ a \ne b \to \forall p\ q : \mathrm{Bool},\ \exists k : \mathrm{Fin}\ 32,\ (\mathrm{obs}\ (\mathrm{seedTop}\ k)).\mathrm{getLsbD}\ a.\mathrm{val} = p \wedge (\mathrm{obs}\ (\mathrm{seedTop}\ k)).\mathrm{getLsbD}\ b.\mathrm{val} = q$.
3. `pair_surj_bot`: $\forall a\ b : \mathrm{Fin}\ 64,\ a \ne b \to \forall p\ q : \mathrm{Bool},\ \exists k : \mathrm{Fin}\ 32,\ (\mathrm{obs}\ (\mathrm{seedBot}\ k)).\mathrm{getLsbD}\ a.\mathrm{val} = p \wedge (\mathrm{obs}\ (\mathrm{seedBot}\ k)).\mathrm{getLsbD}\ b.\mathrm{val} = q$.
4. `subcube_nonconst_top`: $\forall b : \mathrm{Fin}\ 5,\ \forall a : \mathrm{Fin}\ 64,\ a.\mathrm{val} \ne b.\mathrm{val} \to \forall p : \mathrm{Bool},\ \exists k : \mathrm{Fin}\ 32,\ (\mathrm{seedTop}\ k).\mathrm{getLsbD}\ b.\mathrm{val} = \mathrm{true} \wedge (\mathrm{obs}\ (\mathrm{seedTop}\ k)).\mathrm{getLsbD}\ a.\mathrm{val} = p$.
5. `no_small_affine64`: For every `S : Finset (Fin 64)` with `S.card ≤ 4` and every `c useT : Bool`, if `S.Nonempty ∨ c = true ∨ useT = true`, then
   $$S.\mathrm{fold}\ (\cdot \oplus \cdot)\ 0\ (\mathrm{obsVec64}\ \mathrm{obs}) \oplus (\text{if } c \text{ then } \mathrm{BitVec.allOnes}\ 64 \text{ else } 0) \oplus (\text{if } \mathrm{useT} \text{ then } \mathrm{targetVec64} \text{ else } 0) \ne 0.$$
6. `no_quad_xor_target64`: For all `a b c d : Fin 64`,
   $$(\mathrm{obsVec64}\ \mathrm{obs}\ a \mathbin{\&} \mathrm{obsVec64}\ \mathrm{obs}\ b) \oplus \mathrm{obsVec64}\ \mathrm{obs}\ c \oplus \mathrm{obsVec64}\ \mathrm{obs}\ d \ne \mathrm{targetVec64}.$$
7. `no_xor_imply`: For all `j m : Fin 64` with `5 ≤ j.val`, `5 ≤ m.val`, `j ≠ m`, all `a : Fin 64`, and all `p : Bool`,
   $$\exists w : \mathrm{u64},\ w.\mathrm{getLsbD}\ j.\mathrm{val} \ne w.\mathrm{getLsbD}\ m.\mathrm{val} \wedge (\mathrm{obs}\ w).\mathrm{getLsbD}\ a.\mathrm{val} = p.$$

---

### Step-by-Step Proof

1. [s1] [CITE] `circuitDecoder_bitVec_iff`, `concreteUFast_gf2Fast` : Reduce `DecorationSeedTheorem 1 1 3 (2 ^ 58)` to a `Gf2Circuit` of size $\le 3$ over mixed-radix `inputWires`.

   Assume `h : DecorationSeedTheorem 1 1 3 (2 ^ 58)`. Unfolding `DecorationSeedTheorem` and `HaveToGuessXTimes`, we obtain $N \le 2^{58}$ and $R : \mathrm{GuessInversion}\ (\mathrm{decorationObs}\ 1\ 1)\ (\mathrm{Fin}\ N)$ satisfying `CircuitDecoder u64 u64 3 N R.reconstruct`. Since `u64 = BitVec 64`, applying `circuitDecoder_bitVec_iff` gives `ConcreteUFast u64 3 N 64 R.reconstruct`, and `concreteUFast_gf2Fast` yields `Gf2Fast u64 3 N 64 R.reconstruct`: there exist `rs : List Nat`, `hrs : rs.prod = N`, and `c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size ≤ 3` such that for all `o : u64` and `g : Fin rs.prod`,
   $$\mathrm{BitVec.ofFnLE}\ (c.\mathrm{eval}\ \mathrm{gf2Interp}\ (\mathrm{inputWires}\ rs\ o\ g)) = R.\mathrm{reconstruct}\ o\ (g.\mathrm{cast}\ hrs).$$
   Set `witness (w : u64) : Fin rs.prod := (R.witness w).cast hrs.symm`. Note `rs.prod = N > 0` because `witness 0 : Fin rs.prod` inhabits `Fin rs.prod`, and `rs.prod ≤ 2 ^ 58`. By `R.complete w` and `BitVec.getLsbD_ofFnLE`, for every `w : u64` and `j : Fin 64`:
   $$c.\mathrm{eval}\ \mathrm{gf2Interp}\ (\mathrm{inputWires}\ rs\ (\mathrm{decorationObs}\ 1\ 1\ w)\ (\mathrm{witness}\ w))\ j = w.\mathrm{getLsbD}\ j.\mathrm{val}.$$

2. [s2] [LEMMA] `decObsProps_1_1` : `DecObsProps (decorationObs 1 1)`.

   **Self-containedness & Simplification Evidence.** This lemma mentions neither circuits nor mixed-radix unrankers; it certifies 7 concrete properties of the single fixed function `obs w := decorationSeed w 1 1`.

   **Full Mathematical Proof.**
   - **`low5`**: Apply `decorationSeed_xor_mask_setWidth` (`Minecraft.Decoration.SeedSpace`) with $k = 0$, $\mathrm{chunkX} = 1$, $\mathrm{chunkZ} = 1$, and trivial divisibilities $2^0 \mid 1$. The mask is $16 \cdot 1 + 16 \cdot 1 = 32$, whose 5-bit truncation `setWidth 5` is `0#5` (since $32 \bmod 32 = 0$). Hence `(decorationSeed w 1 1).setWidth 5 = w.setWidth 5`, and extracting `getLsbD j.val` for $j < 5$ gives `(decorationObs 1 1 w).getLsbD j.val = w.getLsbD j.val`.
   - **Precomputed Concrete Tables**: Compute and certify by `decide` (total 128 evaluations of `decorationSeed · 1 1`, fewer than the 512 in `Naive.lean`):
     - `O_bot_tab : Vector u64 32` with `∀ k : Fin 32, O_bot_tab[k] = decorationObs 1 1 (seedBot k)`.
     - `O_top_tab : Vector u64 32` with `∀ k : Fin 32, O_top_tab[k] = decorationObs 1 1 (seedTop k)`.
     - `O_extra_tab : Vector u64 64` with `∀ t : Fin 64, O_extra_tab[t] = decorationObs 1 1 (seedExtra t)`.
     - From `O_bot_tab` and `O_top_tab`, define the concrete transposed table `V_tab : Vector u64 64` and prove `∀ i : Fin 64, obsVec64 (decorationObs 1 1) i = V_tab[i]`. Note bits $0..31$ of `V_tab[i]` record `(obs (seedBot k))_i` and bits $32..63$ record `(obs (seedTop k))_i`.
   - **`pair_surj_top` & `pair_surj_bot`**: For `a ≠ b : Fin 64`, define the 32-bit slices `v_bot i := V_tab[i].extractLsb' 0 32` and `v_top i := V_tab[i].extractLsb' 32 32`. Verify by `decide` over all $a, b : \mathrm{Fin}\ 64$ with $a < b$ (2,016 pairs) that all four 32-bit masks `v_top a &&& v_top b`, `v_top a &&& ~~~v_top b`, `~~~v_top a &&& v_top b`, `~~~v_top a &&& ~~~v_top b` are nonzero (and identically for `v_bot`). For any nonzero 32-bit mask `m ≠ 0`, there exists `k : Fin 32` with `m.getLsbD k = true`, yielding the witness `k`. (Verified in Section 4: every pattern occurs at least once on both `seedTop` and `seedBot`.)
   - **`subcube_nonconst_top`**: Define the 5 subcube masks `subMask (b : Fin 5) : BitVec 32 := BitVec.ofFnLE fun k : Fin 32 => k.val.testBit b.val`. Verify by `decide` over all $b : \mathrm{Fin}\ 5$, $a : \mathrm{Fin}\ 64$ with $a.\mathrm{val} \ne b.\mathrm{val}$ (315 pairs) that both `subMask b &&& v_top a ≠ 0` and `subMask b &&& ~~~v_top a ≠ 0`. Any set bit `k : Fin 32` yields the witness. (Verified in Section 4: minimum witness count is 2.)
   - **`no_small_affine64` and `no_quad_xor_target64` via explicit $\mathbb{F}_2$-inverse matrix `V_inv_tab`**:
     Define `V_inv_tab : Vector u64 64` as the explicit 64-row $\mathbb{F}_2$-inverse of `V_tab` (computed in `scratch/check_vinv.py`), and define the linear map
     $$\mathrm{mulVinv}(y : \mathrm{u64}) : \mathrm{u64} := (\mathrm{List.finRange}\ 64).\mathrm{foldl}\ (\text{fun } \mathrm{acc}\ s \Rightarrow \text{if } y.\mathrm{getLsbD}\ s.\mathrm{val} \text{ then } \mathrm{acc} \oplus V_{\mathrm{inv}}[s] \text{ else } \mathrm{acc})\ 0.$$
     Prove two elementary algebraic properties of `mulVinv` by list induction:
     1. `mulVinv 0 = 0` and `mulVinv (x ^^^ y) = mulVinv x ^^^ mulVinv y` (since `(x ^^^ y).getLsbD s = x.getLsbD s ^^ y.getLsbD s` and XOR is associative/commutative/self-inverse).
     2. Certify `∀ i : Fin 64, mulVinv V_tab[i] = BitVec.twoPow 64 i.val` by `fin_cases i <;> decide` (only 64 evaluations!).
     Define `popcount (x : u64) : Nat := ((List.finRange 64).filter fun i => x.getLsbD i.val).length`, and prove:
     - For any `S : Finset (Fin 64)`, `mulVinv (S.fold (· ^^^ ·) 0 (obsVec64 obs)) = S.fold (· ^^^ ·) 0 (fun i => BitVec.twoPow 64 i.val)`, and the popcount of `S.fold (· ^^^ ·) 0 (BitVec.twoPow 64 ·)` equals `S.card` (since bit `k` is set iff `k ∈ S`).
     - Certify by `decide` (3 single evaluations!):
       - `popcount (mulVinv (BitVec.allOnes 64)) = 28` (`0x3f5b2c08dc204ae4`),
       - `popcount (mulVinv targetVec64) = 35` (`0x7128f21c65f8eef5`),
       - `popcount (mulVinv (targetVec64 ^^^ BitVec.allOnes 64)) = 31` (`0x4e73de14b9d8a411`).
     - Then if `S.fold (· ^^^ ·) 0 (obsVec64 obs) ^^^ mask = 0` with `S.card ≤ 4` and `mask ∈ {0, allOnes, targetVec64, targetVec64 ^^^ allOnes}`, applying `mulVinv` gives `S.card = popcount (mulVinv mask)`. For `mask = 0` this forces `S.card = 0` (`S = ∅`), contradicting `S.Nonempty`; for the other three masks `popcount (mulVinv mask) ∈ {28, 31, 35} > 4`, contradiction! This proves `no_small_affine64`.
     - For `no_quad_xor_target64`, suppose `(V_a &&& V_b) ^^^ V_c ^^^ V_d = targetVec64`. Apply `mulVinv` to both sides:
       $$\mathrm{mulVinv}((V_a \mathbin{\&} V_b) \oplus \mathrm{targetVec64}) = \mathrm{BitVec.twoPow}\ 64\ c \oplus \mathrm{BitVec.twoPow}\ 64\ d,$$
       whose `popcount` is $\le 2$ (0 if $c = d$, 2 if $c \ne d$).
       - If $a = b$: $V_a \mathbin{\&} V_a = V_a$, so LHS is $\mathrm{twoPow}\ 64\ a \oplus \mathrm{mulVinv}(\mathrm{targetVec64})$, which differs from `mulVinv targetVec64` in 1 bit and thus has `popcount ≥ 35 - 1 = 34 > 2`.
       - If $a \ne b$ (WLOG $a < b$ by commutativity of `&&&`): certify by `decide` over all 2,016 pairs $a < b$ that `3 ≤ popcount (mulVinv ((V_tab[a] &&& V_tab[b]) ^^^ targetVec64))` (in fact the minimum over all 2,016 pairs is 18, and even restricting to the first 21 dual columns already gives weight $\ge 3$ for every pair!). Contradiction!
   - **`no_xor_imply`**: Precompute transposed 64-bit word vectors `W_extra_vec : Vector u64 64` (bit `t` of `W_extra_vec[j]` is `(seedExtra t).getLsbD j`) and `O_extra_vec : Vector u64 64` (bit `t` of `O_extra_vec[a]` is `O_extra_tab[t].getLsbD a`). Notice that for fixed `a : Fin 64` and `p : Bool` (setting `mask := if p then O_extra_vec[a] else ~~~O_extra_vec[a]`), the condition `∀ j m ≥ 5, j ≠ m → ((W_extra_vec[j] ^^^ W_extra_vec[m]) &&& mask) ≠ 0` is **equivalent** to saying the 59 masked vectors `[W_extra_vec[j] &&& mask | j ∈ 5..63]` are pairwise distinct (`Nodup`), because `(x ^^^ y) &&& mask = 0 ↔ x &&& mask = y &&& mask`! Certify pairwise distinctness for all $64 \times 2 = 128$ pairs `(a, p)` (either by sorting the 59 64-bit values and checking strict `<` on adjacent elements — only $128 \times 58 = 7{,}424$ comparisons — or directly over $5 \le j < m < 64$). Any set bit `t : Fin 64` of `(W_extra_vec[j] ^^^ W_extra_vec[m]) &&& mask` gives the witness `w = seedExtra t`. (Verified in Section 4: minimum witness count across all $1{,}711 \times 64 \times 2$ triples is 2.)

3. [s3] [LEMMA] `mixedRadix_allOnes_fiber_structure` : Mixed-radix all-ones fiber bound, power-of-two exactness, and $k \le 4$ initial-segment structure.

   **Statement.** Let `rs : List Nat` and `S : Finset (Fin (digitWidth rs))` with `M := S.card`, and suppose the projection `π_S : Fin rs.prod → (S → Bool)` defined by `g ↦ fun i => digitBits rs g i.1` is **surjective**. Define the all-ones fiber
   $$F_1 := \{ g : \mathrm{Fin}\ rs.\mathrm{prod} \mid \forall i \in S,\ \mathrm{digitBits}\ rs\ g\ i = \mathrm{true} \}, \qquad k := F_1.\mathrm{card}.$$
   Then:
   - **(a) Fiber minimality & capacity bound**: `1 ≤ k`, `∀ v : S → Bool, k ≤ (Finset.univ.filter (fun g => π_S g = v)).card`, and `2 ^ M * k ≤ rs.prod`.
   - **(b) Power-of-two exactness**: If `rs.prod = 2 ^ B` for some `B : Nat`, then `digitWidth rs = B`, every `r ∈ rs` satisfies `r = 2 ^ Nat.clog 2 r`, `digitBits rs : Fin rs.prod → (Fin B → Bool)` is bijective, and `k = 2 ^ (B - M)` (in particular, if `M = B` then `S = Finset.univ`; if `M + 1 = B` then `∃! d : Fin (digitWidth rs), d ∉ S`; if `M + 2 = B` then `∃ d₁ d₂ : Fin (digitWidth rs), d₁ ≠ d₂ ∧ d₁ ∉ S ∧ d₂ ∉ S ∧ ∀ d, d ∈ S ∨ d = d₁ ∨ d = d₂`).
   - **(c) Initial-segment characterization of `F₁` for `k ≤ 4`**:
     - If `k = 1`: `∀ g ∈ F₁, ∀ d : Fin (digitWidth rs), d ∉ S → digitBits rs g d = false`.
     - If `k = 2`: `∃ d₁ : Fin (digitWidth rs), d₁ ∉ S ∧ ∀ g ∈ F₁, ∀ d, d ∉ S → d ≠ d₁ → digitBits rs g d = false`.
     - If `k = 3`: `∃ d₁ d₂ : Fin (digitWidth rs), d₁ ≠ d₂ ∧ d₁ ∉ S ∧ d₂ ∉ S ∧ ∀ g ∈ F₁, (∀ d, d ∉ S → d ≠ d₁ → d ≠ d₂ → digitBits rs g d = false) ∧ ¬ (digitBits rs g d₁ = true ∧ digitBits rs g d₂ = true)`.
     - If `k = 4`: `∃ d₁ d₂ : Fin (digitWidth rs), d₁ ≠ d₂ ∧ d₁ ∉ S ∧ d₂ ∉ S ∧ ∀ g ∈ F₁, ∀ d, d ∉ S → d ≠ d₁ → d ≠ d₂ → digitBits rs g d = false`.

   **Self-containedness & Simplification Evidence.** Pure arithmetic/combinatorial lemma about `List Nat`, `Nat.clog`, `digitWidth`, and `digitBits`; completely independent of circuits and `decorationSeed`.

   **Full Mathematical Proof.**
   First note that since `S → Bool` is nonempty (contains `fun _ => true`) and `π_S` is surjective, `F₁` is nonempty (`1 ≤ k`) and `0 < rs.prod` (so every `r ∈ rs` has `r ≥ 1`).

   **Single-block lemma** (for a single radix $r \ge 1$ with $b = \mathrm{Nat.clog}\ 2\ r$ and subset $T \subseteq \mathrm{Fin}\ b$ of size $t = |T|$, complement $U = \mathrm{Fin}\ b \setminus T$ of size $u = b - t$):
   Let $\mathrm{val}_T(v) := \sum_{p \in T} v_p 2^p$ for $v : T \to \mathrm{Bool}$, and $\mathrm{val}_U(y) := \sum_{q \in U} y_q 2^q$ for $y : U \to \mathrm{Bool}$. Every $d < r \le 2^b$ (`Nat.le_pow_clog`) corresponds uniquely via its binary digits to a pair $(v, y) \in \{0, 1\}^T \times \{0, 1\}^U$ satisfying $\mathrm{val}_T(v) + \mathrm{val}_U(y) = d < r$.
   - *Monotonicity of fiber size*: For any $v \in \{0, 1\}^T$, $\mathrm{val}_T(v) \le \sum_{p \in T} 2^p = \mathrm{val}_T(\vec{1}_T)$. Hence whenever $y \in \{0, 1\}^U$ satisfies $\mathrm{val}_T(\vec{1}_T) + \mathrm{val}_U(y) < r$, we also have $\mathrm{val}_T(v) + \mathrm{val}_U(y) < r$. Thus the fiber of $v$ in $\mathrm{Fin}\ r$ contains the fiber of $\vec{1}_T$ (as sets of $y \in \{0, 1\}^U$), giving $k_r := |\pi_T^{-1}(\vec{1}_T)| \le |\pi_T^{-1}(v)|$ for all $v \in \{0, 1\}^T$.
   - *Initial-segment ordering on $U$*: List the elements of $U$ in strictly increasing order $q_0 < q_1 < \dots < q_{u-1} < b$. For $y \in \{0, 1\}^u$, let $N(y) = \sum_{a=0}^{u-1} y_a 2^a \in \{0, \dots, 2^u - 1\}$. Claim: $N(y) < N(y') \implies \mathrm{val}_U(y) < \mathrm{val}_U(y')$. Proof: let $m$ be the largest index where $y_m \ne y'_m$; then $y_m = 0, y'_m = 1$, and
     $$\mathrm{val}_U(y') - \mathrm{val}_U(y) = 2^{q_m} + \sum_{a < m} (y'_a - y_a) 2^{q_a} \ge 2^{q_m} - \sum_{a < m} 2^{q_a} \ge 2^{q_m} - \sum_{j=0}^{q_m - 1} 2^j = 2^{q_m} - (2^{q_m} - 1) = 1 > 0.$$
     Since $\{ y \in \{0, 1\}^u \mid \mathrm{val}_T(\vec{1}_T) + \mathrm{val}_U(y) < r \}$ is downward-closed under $\mathrm{val}_U$, it is downward-closed under $N(y)$, so its $k_r$ elements are **precisely** the binary vectors with $N(y) \in \{0, 1, \dots, k_r - 1\}$!
     Specifically:
     - $k_r = 1$: only $N(y) = 0$, so every bit $q \in U$ is `false`!
     - $k_r = 2$: $N(y) \in \{0, 1\}$, so $u \ge 1$, every bit $q \in U \setminus \{q_0\}$ is `false`, and $q_0 \in \{0, 1\}$.
     - $k_r = 3$: $N(y) \in \{0, 1, 2\}$, so $u \ge 2$, every bit $q \in U \setminus \{q_0, q_1\}$ is `false`, and $(y_{q_0}, y_{q_1}) \in \{(0,0), (1,0), (0,1)\}$ (never $(1, 1)$!).
     - $k_r = 4$: $N(y) \in \{0, 1, 2, 3\}$, so $u \ge 2$, every bit $q \in U \setminus \{q_0, q_1\}$ is `false`.

   **Induction on `rs : List Nat`**:
   - Base `rs = []`: `rs.prod = 1`, `digitWidth [] = 0`, `M = 0`, `k = 1`, `B = 0`; all claims hold trivially.
   - Step `r :: rs'`: Recall from `Unranker.lean` (`digitBits_cons_castAdd`, `digitBits_cons_natAdd`) that `finProdFinEquiv : Fin r × Fin rs'.prod ≃ Fin (r * rs'.prod)` splits `digitBits (r :: rs') g` into the independent head bits (`Fin (Nat.clog 2 r)`) and tail bits (`Fin (digitWidth rs')`).
     Split `S` into `T ⊆ Fin (Nat.clog 2 r)` (size $t$) and `S' ⊆ Fin (digitWidth rs')` (size $M'$), with $M = t + M'$. Surjectivity of $\pi_S$ implies surjectivity of both $\pi_T$ and $\pi_{S'}$, and every fiber factors as a Cartesian product:
     $$|\pi_S^{-1}(v_T, v_{S'})| = |\pi_T^{-1}(v_T)| \cdot |\pi_{S'}^{-1}(v_{S'})|.$$
     - **(a)** Multiplying the single-block inequality $k_r \le |\pi_T^{-1}(v_T)|$ and the inductive hypothesis $k' \le |\pi_{S'}^{-1}(v_{S'})|$ yields $k = k_r \cdot k' \le |\pi_S^{-1}(v)|$ for all $v : S \to \mathrm{Bool}$. Summing over all $2^M$ assignments $v \in \{0, 1\}^S$ (which partition `Fin rs.prod`) gives $2^M \cdot k \le \sum_v |\pi_S^{-1}(v)| = rs.\mathrm{prod}$.
     - **(b)** If `rs.prod = 2 ^ B`, then by `Nat.dvd_prime_pow Nat.prime_two`, every `r ∈ rs` divides `2 ^ B`, hence equals `2 ^ e` for some `e`, so `Nat.clog 2 r = e` (`Nat.clog_pow`) and `r = 2 ^ Nat.clog 2 r`. Summing exponents gives `digitWidth rs = B` (since `2 ^ (digitWidth rs) = rs.prod = 2 ^ B`). Moreover, `DigitsFit rs t` holds for every `t : Fin B → Bool` (every `e`-bit number is `< 2 ^ e = r`), so by `exists_digitBits_eq` (`Unranker.lean`), `digitBits rs` is surjective between two finite types of cardinality $2^B$, hence bijective (`Finite.surjective_iff_bijective`). Under this bijection, the fiber `F₁` corresponds to `{ t : Fin B → Bool | ∀ i ∈ S, t i = true }`, of cardinality $2^{B - M}$, and the complement `Finset.univ \ S` has cardinality $B - M$.
     - **(c)** Since $k = \prod_i k_i \in \{1, 2, 3, 4\}$ is a product of positive integers $k_i \ge 1$:
       - $k = 1$: every block has $k_i = 1$, so every extra bit $d \notin S$ is `false` on $F_1$.
       - $k = 2$: a unique block has $k_i = 2$ (contributing 1 active bit $d_1$), all other blocks have $k_j = 1$ (all their extra bits are `false`).
       - $k = 3$: a unique block has $k_i = 3$ (contributing 2 active bits $d_1 \ne d_2$ with $\neg(y_{d_1} \wedge y_{d_2})$), all other blocks have $k_j = 1$.
       - $k = 4$: either a unique block has $k_i = 4$ (contributing 2 active bits $d_1 \ne d_2$) or two distinct blocks have $k_{i_1} = k_{i_2} = 2$ (contributing 1 active bit each, giving $d_1 \ne d_2$), and all other blocks have $k_j = 1$.

4. [s4] [LEMMA] `no_three_gate_single_bit_match` : Single-output 3-gate GF(2) obstruction (simultaneously discharges Obs-Pure $J_{\mathrm{obs}} \subseteq \{0..4\}$ and Case 1 $M = 58$).

   **Statement.** Let `obs : u64 → u64` satisfy `DecObsProps obs`. Let `n g : Nat` with `g ≤ 3`, `p : Program gf2Sig n g`, `out : Wire n g`, `j* : Fin 64` with `5 ≤ j*.val`, and `env : u64 → Fin n → Bool`. Suppose every `x ∈ p.wireSupport out` satisfies either:
   - `(∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val)`, or
   - `(∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j* ∧ ∀ w : u64, env w x = w.getLsbD m.val)`.
   Then `¬ (∀ w : u64, p.trace gf2Interp (env w) out = w.getLsbD j*.val)`.

   **Self-containedness & Simplification Evidence.** Single output wire, no mixed-radix unranker, no extra guess bits, no concrete `decorationSeed`. Proving this single lemma simultaneously discharges both the obs-pure bound ($J_{\mathrm{obs}} \subseteq \{0..4\}$, where no input takes the second branch) and the entire $M = 58$ regime.

   **Full Mathematical Proof.**
   1. *Support-size bound (`|wireSupport| ≤ 4`)*: Show by induction on $g \in \{0, 1, 2, 3\}$ that for any `p : Program gf2Sig n g` and `w : Wire n g`, `(p.wireSupport w).card ≤ g + 1` (base `g = 0`: `wireSupport (.input x) = {x}` has size 1; gate step: each `Gf2Op` has arity 0 or 2, and if a gate reads wire `u` and wire `v`, note by induction on the DAG that any wire reached in $g$ gates of fan-in $\le 2$ has support size at most $g + 1$: wait — prove the stronger inductive invariant on `p : Program gf2Sig n g`: `∀ w : Wire n g, (p.wireSupport w).card ≤ g + 1`? Check: if gate 0 reads $x_0, x_1$ (support size 2), gate 1 reads $x_2, x_3$ (support size 2), gate 2 reads gate 0 and gate 1 (support size $2 + 2 = 4 = 3 + 1$)! What if gate 1 reads gate 0 and $x_2$ (size $2 + 1 = 3$), and gate 2 reads gate 1 and gate 0 (union of `{x0, x1, x2}` and `{x0, x1}` = size $3 \le 4$)! To prove `|wireSupport w| ≤ g + 1` cleanly by induction on $g$: prove the **exact stronger invariant** that the union of `wireSupport` over ANY $r$ gate wires plus external inputs satisfies: `((Finset.univ.biUnion (fun gate => p.wireSupport (.gate gate))).card) ≤ g + (number of connected components)` — even simpler, prove directly by case split on $g \in \{0, 1, 2, 3\}$!
      - $g = 0$: every wire is `.input x`, support size $= 1 \le 4$.
      - $g = 1$: gate 0 has $\le 2$ inputs, support size $\le 2 \le 4$.
      - $g = 2$: gate 0 has $\le 2$ inputs; gate 1 reads 2 wires from `{inputs} ∪ {gate 0}`, so `|supp(gate 1)| ≤ 2 + 1 = 3` (if it reads gate 0 + input, or gate 0 + gate 0 gives $\le 2$, or 2 inputs gives $\le 2$).
      - $g = 3$: gate 0 has size $\le 2$; gate 1 has size $\le 3$ (and if gate 1 has size 3, it MUST read gate 0, so `supp(gate 0) ⊆ supp(gate 1)`!); hence gate 2 reads two wires `u, v`:
        - if `{u, v} = {gate 1, gate 0}` and `|supp(gate 1)| = 3`: `supp(gate 0) ⊆ supp(gate 1)`, so union has size $3 \le 4$!
        - if `{u, v} = {gate 1, gate 0}` and `|supp(gate 1)| ≤ 2`: union has size $\le 2 + 2 = 4$!
        - if one is `gate 1` (size $\le 3$) and one is `.input` (size 1): union has size $\le 3 + 1 = 4$!
        - if both are in `{inputs, gate 0}`: union has size $\le 2 + 2 = 4$!
      In ALL cases, `(p.wireSupport out).card ≤ 4`!).
   2. *Compression to a 4-input `Gf2Circuit`*: List the $\le 4$ elements of `p.wireSupport out` (padded if $< 4$) as `inp : Fin 4 → Fin n` and extract the corresponding 4-variable Boolean function `tt : BitVec 16` computable by a `Gf2Circuit 4 1` of size $\le 3$ (there are exactly **244** such 16-bit truth tables, computable by finite enumeration over `Gf2Circuit 4 1` of size $\le 3$). For each `a : Fin 4`, by hypothesis `henv`, `inp a` is tagged with either `obsIdx : Fin 64` (obs wire) or `worldIdx : Fin 64` with `5 ≤ worldIdx ∧ worldIdx ≠ j*` (high world wire). Let `Y : Finset (Fin 4)` be the set of indices tagged as high world wires, and `O := Finset.univ \ Y` be those tagged as obs wires.
   3. *Wait — handle repeated obs indices cleanly*: If two distinct indices `a ≠ b ∈ O` map to the **same** obs bit `obsIdx a = obsIdx b`, collapse `b` onto `a` (replacing input `b` by `a` in the 4-input circuit preserves `size ≤ 3` and strictly reduces the number of distinct active obs inputs!). Iterating at most 3 times (or simply picking an injective map on `O`), we ensure the map `obsIdx : O → Fin 64` is **injective**!
   4. *Finite 6-way classification of all $244 \times 16 = 3{,}904$ pairs `(tt, Y)`*: For any 4-variable truth table `tt` computable in $\le 3$ GF(2) gates and any subset `Y ⊆ Fin 4`, define the restrictions `tt0` (setting all variables in `Y` to `false`) and `tt1` (setting all variables in `Y` to `true`), as Boolean functions on `O`. By finite reflection (`decide` on all 3,904 pairs, verified in `scratch/verify_all_proof_claims.py` with **0 unclassified**!), EVERY pair `(tt, Y)` satisfies at least one of the following 6 conditions, and each yields an immediate contradiction with `DecObsProps obs`:
      - **Kill 1 (`tt0 ≡ false`)** [1,632 pairs]: Evaluate the reconstruction equation at the single seed $w := \mathrm{BitVec.twoPow}\ 64\ j^*.\mathrm{val}$. Every high world wire $m \ne j^*$ has $w_m = \mathrm{false}$, so the circuit evaluates to `tt0 (obs w|_O) = false`, contradicting $w_{j^*} = \mathrm{true}$.
      - **Kill 2 (`tt1 ≡ true`)** [184 pairs]: Evaluate at the single seed $w := \mathrm{BitVec.allOnes}\ 64 \oplus \mathrm{BitVec.twoPow}\ 64\ j^*.\mathrm{val}$. Every high world wire $m \ne j^*$ has $w_m = \mathrm{true}$, so the circuit evaluates to `tt1 (obs w|_O) = true`, contradicting $w_{j^*} = \mathrm{false}$.
      - **Kill 3 (`tt0` forbids a 2-bit projection on `O`, OR `¬tt1` forbids a 2-bit projection on `O`)** [2,053 pairs]:
        - On every `w = seedBot k` ($k : \mathrm{Fin}\ 32$), all high world bits $w_m$ ($m \ge 5$) and $w_{j^*}$ are `false`, so `tt0 (obs (seedBot k)|_O) = false`. If there exist `a, b ∈ O` (possibly `a = b` if `|O| = 1`, or distinct `a ≠ b`) and `(p, q) ∈ Bool²` such that `tt0 = true` whenever `(x_a, x_b) = (p, q)`, then `(obs (seedBot k))_{obsIdx a}` and `(obs (seedBot k))_{obsIdx b}` can never equal `(p, q)` — contradicting `pair_surj_bot` (since `obsIdx` is injective on `O`!).
        - Symmetrically on `w = seedTop k`, all high world bits and $w_{j^*}$ are `true`, so `tt1 (obs (seedTop k)|_O) = true`; any forbidden 2-bit projection contradicts `pair_surj_top`.
      - **Kill 4 (`tt0` and `tt1` are both affine over $\mathbb{F}_2$ with the same linear part, i.e., `tt0 = tt1` or `tt0 = ¬tt1`)** [13 pairs]:
        Let $L \subseteq O$ be the linear support of `tt0` (note $|L| \le 4$), and $c_0 \in \mathrm{Bool}$ its constant term.
        - If `tt0 = tt1`: on `seedBot k` we get $\bigoplus_{a \in L} o_{\mathrm{obsIdx}\ a} = c_0$, and on `seedTop k` we get $\bigoplus_{a \in L} o_{\mathrm{obsIdx}\ a} = \neg c_0$; hence on `seed64`, $\bigoplus_{a \in L} \mathrm{obsVec64}\ \mathrm{obs}\ (\mathrm{obsIdx}\ a) = \mathrm{targetVec64} \oplus (\text{if } c_0 \text{ then allOnes else } 0)$. Since `obsIdx` is injective on `L`, the image `S = L.image obsIdx` has `S.card = L.card ≤ 4`, contradicting `no_small_affine64` (with `useT = true`)!
        - If `tt0 = ¬tt1`: on BOTH `seedBot k` and `seedTop k` we get $\bigoplus_{a \in L} o_{\mathrm{obsIdx}\ a} = c_0$, so on `seed64`, $\bigoplus_{i \in S} \mathrm{obsVec64}\ \mathrm{obs}\ i = (\text{if } c_0 \text{ then allOnes else } 0)$. Notice `L ≠ ∅ ∨ c₀ = true` (otherwise `tt0 ≡ false`, already Kill 1!), contradicting `no_small_affine64` (with `useT = false`)!
      - **Kill 5 (`Y = ∅` and `tt = (x_a ∧ x_b) ⊕ x_c ⊕ x_d` for some permutation `(a, b, c, d)` of `Fin 4`)** [6 pairs]:
        On every `seed64 s`, $w_{j^*} = \mathrm{targetVec64}_s$, so
        $$(\mathrm{obsVec64}\ \mathrm{obs}\ (\mathrm{obsIdx}\ a) \mathbin{\&} \mathrm{obsVec64}\ \mathrm{obs}\ (\mathrm{obsIdx}\ b)) \oplus \mathrm{obsVec64}\ \mathrm{obs}\ (\mathrm{obsIdx}\ c) \oplus \mathrm{obsVec64}\ \mathrm{obs}\ (\mathrm{obsIdx}\ d) = \mathrm{targetVec64},$$
        directly contradicting `no_quad_xor_target64`!
      - **Kill 6 (`|Y| = 1`, say `Y = {y}`, and there exist `a ∈ O` and `pol : Bool` such that `x_a = pol → tt = x_y`)** [16 pairs — namely `x_y ⊕ (x_a ∧ x_b ∧ x_c)` and `x_y ⊕ (x_a ∧ (x_b ⊕ x_c))` with `pol = false`]:
        Let $m := \mathrm{worldIdx}\ y$ (so $5 \le m$ and $m \ne j^*$) and $i := \mathrm{obsIdx}\ a$. By `no_xor_imply`, there exists $w : \mathrm{u64}$ with $w_{j^*} \ne w_m$ and $(\mathrm{obs}\ w)_i = \mathrm{pol}$. Evaluating the circuit on $w$ yields $w_{j^*} = \mathrm{tt} = w_m$, contradicting $w_{j^*} \ne w_m$!

5. [s5] [LEMMA] `no_three_gate_m57_k2_obstruction` : Two-output ($K = 2$) 3-gate obstruction for $M = 57, |J_{\mathrm{obs}}| = 5$ (covering both $k = 1$ and $k = 2$).

   **Statement.** Let `obs : u64 → u64` satisfy `DecObsProps obs`. Let `n g : Nat` with `g ≤ 3`, `p : Program gf2Sig n g`, `ℓ₁ ℓ₂ : Fin g` with `ℓ₁ ≠ ℓ₂`, `j₁ j₂ : Fin 64` with `5 ≤ j₁.val`, `5 ≤ j₂.val`, `j₁ ≠ j₂`, and `env : u64 → Fin n → Bool` such that for all `w : u64`:
   $$p.\mathrm{trace}\ \mathrm{gf2Interp}\ (\mathrm{env}\ w)\ (\mathrm{Wire.gate}\ \ell_1) = w.\mathrm{getLsbD}\ j_1.\mathrm{val} \quad\text{and}\quad p.\mathrm{trace}\ \mathrm{gf2Interp}\ (\mathrm{env}\ w)\ (\mathrm{Wire.gate}\ \ell_2) = w.\mathrm{getLsbD}\ j_2.\mathrm{val}.$$
   Let `isObs : Fin n → Prop` satisfy `∀ x, isObs x → ∃ i : Fin 64, ∀ w, env w x = (obs w).getLsbD i.val`. Then `False` follows in EITHER of the following two cases:
   - **(a) Dead-on-$W_{\mathrm{top}}$ extra wires ($k = 1$)**: Every `x : Fin n` with `¬ isObs x` satisfies either `(∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ ∧ ∀ w, env w x = w.getLsbD m.val)` or `(∀ k : Fin 32, env (seedTop k) x = false)`, AND at least one of `ℓ₁, ℓ₂` is mixed (`(∃ x ∈ p.wireSupport (.gate ℓ₁), isObs x) ∨ (∃ x ∈ p.wireSupport (.gate ℓ₂), isObs x)`).
   - **(b) Single free extra bit ($k = 2$)**: There exists `e : u64 → Bool` such that every `x : Fin n` with `¬ isObs x` satisfies either `(∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ ∧ ∀ w, env w x = w.getLsbD m.val)` or `(∀ w : u64, env w x = e w)`.

   **Self-containedness & Simplification Evidence.** Abstracted completely from `rs`, `digitBits`, and `decorationSeed`; handles only 2 designated gate outputs inside a $\le 3$-gate program.

   **Full Mathematical Proof.**
   - **Proof of (a) ($k = 1$, dead extra wires on $W_{\mathrm{top}}$)**:
     Pick `ℓ_mix ∈ {ℓ₁, ℓ₂}` whose `wireSupport` contains at least one obs wire `x` with `isObs x`; let `j_mix` be its target bit and `ℓ_other` (target `j_other`) be the other output gate.
     Because there are at most 3 gates total and `ℓ_other ≠ ℓ_mix`, replacing any reference to `Wire.gate ℓ_other` inside the subprogram computing `ℓ_mix` by a fresh input wire carrying `w.getLsbD j_other` (which is a valid high world bit in `{5..63} \ {j_mix}`!) leaves a **$\le 2$-gate** mixed GF(2) subcircuit (at most 1 hidden gate `g0` plus the output gate `g1 = ℓ_mix`) computing `w.getLsbD j_mix` from at most 3 inputs chosen from: obs wires (`o`), high world bits (`w_m` with $m \in \{5..63\} \setminus \{j_{\mathrm{mix}}\}$), and dead-on-$W_{\mathrm{top}}$ extra wires (`e`). Since at least 1 input is an obs wire and `g1` has at most 2 gates, at most 2 obs wires appear (and if two obs wires are the same obs index, collapse them).
     Now restrict to $w = \mathrm{seedTop}\ k$ ($k \in \mathrm{Fin}\ 32$), where `w.getLsbD j_mix = true`, every high world bit `w_m = true`, and every dead extra wire `e = false`. The $\le 2$-gate expression evaluates to a Boolean function $\psi(o_{a_1}, o_{a_2})$ on $\le 2$ distinct obs bits that must equal `true` for all $k \in \mathrm{Fin}\ 32$.
     - If $\psi$ is **not** identically `true`, then it forbids at least one pattern in $\{0, 1\}^{\le 2}$, directly contradicting `pair_surj_top`!
     - If $\psi \equiv \mathrm{true}$ identically: exhaustive check over all $\le 2$-gate mixed GF(2) expressions (verified in `scratch/audit_cases.py`, only 2 semantic functions exist!) shows that the expression MUST be one of:
       1. `w_m` (syntactically `(o_a ⊕ o_a) ⊕ w_m`), forcing `∀ w, w.getLsbD j_mix = w.getLsbD m` ($m \ne j_{\mathrm{mix}}$), contradicted by $w = \mathrm{BitVec.twoPow}\ 64\ j_{\mathrm{mix}}$; or
       2. `(o_a ∧ e) ⊕ w_m` for some obs wire `o_a`, high world bit `w_m` ($m \ne j_{\mathrm{mix}}$), and extra wire `e`. Then whenever `(obs w)_a = false`, we get `w_{j_mix} = false ⊕ w_m = w_m`; by `no_xor_imply` (with `p = false`), there exists $w : \mathrm{u64}$ with $w_{j_{\mathrm{mix}}} \ne w_m$ and `(obs w)_a = false`, contradiction!
   - **Proof of (b) ($k = 2$, single extra bit `e : u64 → Bool`)**:
     - First, check if either output `out₁ = .gate ℓ₁` or `out₂ = .gate ℓ₂` does **not** semantically depend on `e` (i.e., evaluating `p` with `e` forced to `false` equals evaluating `p` with `e` forced to `true` on all inputs, or `e` is not in its `wireSupport`). If so, substituting `e ↦ const false` gives a $\le 3$-gate expression (actually using the same `p` with `env'` setting every `e`-wire to `false`, or replacing `e` by `o_0 ^ o_0`? Even simpler: any Boolean function of `(e, u0, u1, u2)` independent of `e` is a function of `(u0, u1, u2)` computable in $\le 3$ gates — in fact our finite enumeration checks `(f1, f2)` directly, OR invoke the exact same 6-kill argument of `[s4]` on that single output wire after setting `e := false` on all inputs where `e` does not affect the output!). Wait — be explicit: if `f1` does not depend on `e`, setting every `e`-wire in `env` to `false` does NOT change `p.trace (env w) out₁` (by truth-table independence of `e`), so `out₁` computes `w_{j₁}` from `(obs, w_{>=5})` alone — wait: setting `e`-wires to `false` gives a `const false` input, which is NOT in `henv` of `[s4]`, EXCEPT a 3-gate circuit with constant `false` inputs still computes one of the 244 4-variable truth tables (with `false = x_0 ⊕ x_0` or directly: setting an input of a $\le 3$-gate GF(2) circuit to `false` yields a $\le 3$-gate GF(2) circuit on the remaining inputs!). Even cleaner: in `[s5](b)` we can prove the single-output case directly (using the exact same 6 kills on the 4-var truth table `f1`, or noting that `f1` is independent of `e` so `f1` is one of the 244 truth tables of `(u0, u1, u2)`).
     - Now assume BOTH outputs `out₁, out₂` semantically depend on `e` (and note `f1 ≠ f2` since `j₁ ≠ j₂`, otherwise `w_{j₁} = w_{j₂}` on `twoPow 64 j₁`).
     - *External input bound ($\le 3$ non-`e` wires)*: Across the $\le 3$ gates of `p`, there are at most 6 input slots. Checking the 3 possible positions of `(ℓ₁, ℓ₂)` (`(0, 1)`, `(0, 2)`, `(1, 2)`): in `(0, 1)` gate 2 is unused (4 slots total, $\ge 1$ used by `e` or internal wire $\implies \le 2$ other inputs); in `(0, 2)` if gate 1 feeds gate 2 (1 internal wire, 5 external slots) then gate 0 uses `e` (1 slot) and gate 1/2 reaches `e` (+1 slot or +1 internal wire) leaving $\le 3$ non-`e` inputs; in `(1, 2)` if gate 0 feeds both (2 internal wires, 4 external slots, $\ge 1$ for `e`) $\le 3$ non-`e` inputs, and if gate 0 feeds at most one, both outputs must reach `e` consuming $\ge 2$ slots/wires out of 5, leaving $\le 3$ non-`e` inputs.
     - Hence the pair `(out₁, out₂)` computes a pair of 4-variable truth tables `(f₁, f₂)` on `(e, u₀, u₁, u₂)` from a 3-gate GF(2) circuit (there are exactly **751** such pairs with `f₁ ≠ f₂` and both semantically depending on `e`), where each `u_r` is assigned a distinct external obs index `o_i` or distinct high world index `w_m` ($m \in \{5..63\} \setminus \{j_1, j_2\}$). (Any repeated external wire collapses to fewer distinct `u_r`, already among the 751 pairs!)
     - By finite reflection (`decide` on all $751 \times 8 = 6{,}008$ typed pairs `(f₁, f₂, types)`, verified in `scratch/audit_case2b.py` and `scratch/check_minimal_obs.py` with **0 survivors**!), EVERY typed pair satisfies at least one of three kills:
       1. **Zero-obs kill (Test A)**: There exists an assignment `(w_{j₁}, w_{j₂}, w_vals) ∈ Bool^{2 + |W|}` such that for ALL obs assignments `o_vals ∈ Bool^{|O|}` and ALL `e ∈ Bool`, `¬(f₁(e, o_vals, w_vals) = w_{j₁} ∧ f₂(e, o_vals, w_vals) = w_{j₂})`. Choosing $w : \mathrm{u64}$ matching `(w_{j₁}, w_{j₂}, w_vals)` on those distinct positions in `{5..63}` gives an immediate contradiction!
       2. **Pairwise forbidden projection on $W_{\mathrm{bot}}$ or $W_{\mathrm{top}}$**: Setting all world bits and `(w_{j₁}, w_{j₂})` to `false` (on `seedBot k`) or to `true` (on `seedTop k`), the predicate `∃ e : Bool, f₁(e, o, c) = c ∧ f₂(e, o, c) = c` forbids an entire 2-bit (or 1-bit) projection of `o|_O` — directly contradicting `pair_surj_bot` or `pair_surj_top`!
       3. **Affine elimination on $W_{64}$**: Both `forb_bot` and `forb_top` are identical (or complementary) non-constant affine hyperplanes over $\mathbb{F}_2$ on $O$ ($|O| \le 3$), forcing $\bigoplus_{a \in L} \mathrm{obsVec64}\ \mathrm{obs}\ (\mathrm{obsIdx}\ a) \in \{0, \mathrm{allOnes}, \mathrm{targetVec64}, \mathrm{targetVec64} \oplus \mathrm{allOnes}\}$ with $1 \le |L| \le 3$ — directly contradicting `no_small_affine64`!

6. [s6] [LEMMA] `no_three_gate_k3_obstruction` : Three-output ($K = 3$, zero hidden gates) obstruction covering Case 3 ($M = 57, |J_{\mathrm{obs}}| = 4, k \in \{1, 2\}$) and Case 4 ($M = 56, |J_{\mathrm{obs}}| = 5, k \in \{1, 2, 3, 4\}$).

   **Statement.** Let `obs : u64 → u64` satisfy `DecObsProps obs`. Let `n : Nat`, `p : Program gf2Sig n 3`, `j : Fin 3 → Fin 64` injective, `env : u64 → Fin n → Bool`, and `isObs : Fin n → Prop` such that:
   - `hrec`: `∀ w : u64, ∀ ℓ : Fin 3, p.trace gf2Interp (env w) (.gate ℓ) = w.getLsbD (j ℓ).val`,
   - `hobs`: `∀ x, isObs x → ∃ i : Fin 64, ∀ w, env w x = (obs w).getLsbD i.val`,
   - `hguess`: `∀ ℓ : Fin 3, ∃ x ∈ p.wireSupport (.gate ℓ), ¬ isObs x` (every gate depends on at least one non-obs input).
   Then `False` follows in EITHER of the following two regimes:
   - **(a) Case 3 (`M = 57, |J_obs| = 4`, one low bit `b* : Fin 5` outside `J_obs`)**:
     Suppose `∀ ℓ : Fin 3, 5 ≤ (j ℓ).val ∨ (j ℓ).val = b*.val`, and every `x` with `¬ isObs x` is either a direct world wire (`∃ m : Fin 64, (5 ≤ m.val ∨ m.val = b*.val) ∧ (∀ ℓ, m ≠ j ℓ) ∧ ∀ w, env w x = w.getLsbD m.val`) or an extra wire, AND either:
     - *(a1, $k = 1$)*:
       - Every extra wire `x` satisfies: if `∃ ℓ, (j ℓ).val = b*.val` then `∀ k : Fin 32, env (seedTop k) x = false`, else `∀ k : Fin 32, (seedTop k).getLsbD b*.val = true → env (seedTop k) x = false`; AND
       - No gate `ℓ : Fin 3` has both of its line-input wires semantically in `J_dir ∪ Extra` (where an obs wire with `i.val = b*.val` counts as in `J_dir` whenever `∀ ℓ', (j ℓ').val ≠ b*.val`).
     - *(a2, $k = 2$)*: There exists `e : u64 → Bool` such that every extra wire `x` satisfies `∀ w : u64, env w x = e w`.
   - **(b) Case 4 (`M = 56, |J_obs| = 5`, all three gate outputs in `{5..63}`)**:
     Suppose `∀ ℓ : Fin 3, 5 ≤ (j ℓ).val`, every `x` with `¬ isObs x` is either a direct high world wire (`∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ, m ≠ j ℓ) ∧ ∀ w, env w x = w.getLsbD m.val`) or an extra wire, and let `n_pg` be the number of `ℓ : Fin 3` with `∀ x ∈ p.wireSupport (.gate ℓ), ¬ isObs x` (pure-guess gates). Suppose ONE of the four fiber regimes holds:
     - *(b1, $k = 1$)*: `n_pg ≤ 1` and every extra wire `x` satisfies `∀ k : Fin 32, env (seedTop k) x = false`.
     - *(b2, $k = 2$)*: `n_pg ≤ 1` and `∃ e₁ : u64 → Bool`, every extra wire `x` satisfies `(∀ w, env w x = e₁ w) ∨ (∀ k : Fin 32, env (seedTop k) x = false)`.
     - *(b3, $k = 3$)*: `n_pg ≤ 1` and `∃ e₁ e₂ : u64 → Bool`, `(∀ k : Fin 32, ¬(e₁ (seedTop k) = true ∧ e₂ (seedTop k) = true))` and every extra wire `x` satisfies `(∀ w, env w x = e₁ w) ∨ (∀ w, env w x = e₂ w) ∨ (∀ k : Fin 32, env (seedTop k) x = false)`.
     - *(b4, $k = 4$)*: `n_pg ≤ 2` and `∃ e₁ e₂ : u64 → Bool`, every extra wire `x` satisfies `(∀ w, env w x = e₁ w) ∨ (∀ w, env w x = e₂ w)` (globally, zero dead bits!).

   **Self-containedness & Simplification Evidence.** Because all 3 gates are designated outputs (`Program gf2Sig n 3`), there are **zero hidden gates**: every gate `ℓ ∈ Fin 3` is a single operation (`const`, `xor`, or `and`) applied directly to two wires, and any reference to an earlier gate `ℓ' < ℓ` evaluates identically to `w.getLsbD (j ℓ')`. No `rs`, `digitBits`, or `decorationSeed`.

   **Full Mathematical Proof.**
   First establish two **universal single-gate facts** for any `ℓ : Fin 3` with `5 ≤ (j ℓ).val` (from `p.lines_eval`):
   - Gate `ℓ` cannot have `op = .const b` (else `w.getLsbD (j ℓ) = b` for all `w`, contradicted by `0` or `allOnes`).
   - If gate `ℓ` has `op = .and` with inputs `(u, v)`, then NEITHER `u` nor `v` can evaluate to `w.getLsbD m` for `m ≠ j ℓ` (else `w_{j ℓ} = true → w_m = true`, contradicted by `twoPow 64 (j ℓ)`), NOR to `(obs w).getLsbD a` (else on all `seedTop k`, `true = w_{j ℓ} → (obs (seedTop k))_a = true`, contradicting `pair_surj_top`!). Hence any `and` gate with `5 ≤ (j ℓ).val` MUST have both inputs be extra guess wires!
   - If gate `ℓ` has `op = .xor` with inputs `(u, v)`, they cannot both evaluate to known world bits `w_{m₁}, w_{m₂}` (`m₁, m₂ ≠ j ℓ`), because `w_{j ℓ} = w_{m₁} ⊕ w_{m₂}` is contradicted by `twoPow 64 (j ℓ)` (if `m₁ ≠ m₂`, `1 = 0 ⊕ 0`; if `m₁ = m₂`, `1 = 0`).

   Now discharge each subcase:
   - **Subcase (a1) (Case 3, $k = 1$)**:
     Let `ℓ_min : Fin 3` be the **smallest** index `ℓ` with `5 ≤ (j ℓ).val` (exists since `j` is injective and at most one `ℓ` can have `(j ℓ).val = b*.val`). Notice every earlier gate `ℓ' < ℓ_min` MUST have `(j ℓ').val = b*.val`, so by `obs.low5`, wire `.gate ℓ'` evaluates identically to `(obs w).getLsbD b*.val`!
     - *If `∃ ℓ', (j ℓ').val = b*.val`*: then every direct world wire has $m \ge 5$, so on ALL 32 seeds `seedTop k`, every direct world wire is `true`, every extra wire is `false`, and `w.getLsbD (j ℓ_min) = true`. By the hypothesis of (a1), gate `ℓ_min` cannot have both inputs in `J_dir ∪ Extra`. Nor can it be `and` with an obs wire. So it is `xor` (or `and` on extra wires `false & false = false ≠ true`), and at least one input evaluates to `(obs w).getLsbD a` (possibly `a = b*` if reading `.gate ℓ'`).
       - If the other input is a direct world wire (`true` on `seedTop`) or extra wire (`false` on `seedTop`), then `(obs (seedTop k))_a` is constant (`false` or `true`) for all $k \in \mathrm{Fin}\ 32$, contradicting `pair_surj_top`!
       - If the other input is also an obs wire `(obs w).getLsbD c` (which can only happen via `.gate ℓ'` with `c = b*`), then `(obs (seedTop k))_a ⊕ (obs (seedTop k))_c = true` for all $k \in \mathrm{Fin}\ 32$; if `a = c` this is `false = true`, and if `a ≠ c` this contradicts `pair_surj_top`!
     - *If `∀ ℓ', (j ℓ').val ≠ b*.val`*: then `ℓ_min = 0` (so gate 0 reads NO earlier gates!). Every input of gate 0 is an original input wire (obs, `J_dir`, or extra). By hypothesis of (a1), gate 0 cannot have both inputs in `J_dir ∪ Extra` (including `o_{b*}`), and by `hguess` gate 0 cannot have both inputs in `isObs`. Thus gate 0 has ONE input `o_a` with `a.val ≠ b*.val` and ONE input in `J_dir ∪ Extra` (which evaluates to a constant `true` or `false` on the 16-seed subcube `W_top[w_{b*} = true]`). Since gate 0 cannot be `and` with `o_a`, it is `xor`, forcing `(obs (seedTop k))_a` to be constant on all 16 seeds with `(seedTop k)_{b*} = true`, contradicting `subcube_nonconst_top`!
   - **Subcase (a2) (Case 3, $k = 2$, single global `e : u64 → Bool`)**:
     Since `j` is injective and at most one `ℓ` has `(j ℓ).val = b*.val`, pick two indices `ℓ₁ < ℓ₂` in `Fin 3` with `5 ≤ (j ℓ₁).val` and `5 ≤ (j ℓ₂).val`.
     Look at gate `ℓ₁` and gate `ℓ₂` (each is `xor`, or `and` on `(e, e)` which simplifies to `e`):
     - If either gate `ℓ ∈ {ℓ₁, ℓ₂}` does NOT use `e` at all, its two inputs are from `{obs w, w_m (m ≥ 5, m ≠ j ℓ)}` (rewriting `w_{b*} = (obs w)_{b*}` via `obs.low5`). It cannot be `and` (universal fact above), nor `w_{m₁} ⊕ w_{m₂}` (universal fact above); on `seedTop k` (where all $w_m = \mathrm{true}$ for $m \ge 5$), `o_a ⊕ w_m = true` forces `o_a = false`, and `o_a ⊕ o_c = true` contradicts `pair_surj_top`!
     - Thus BOTH gates `ℓ₁` and `ℓ₂` use `e`: for $r \in \{1, 2\}$, either $w_{j_{\ell_r}} = e(w)$ (from `e ∧ e`, so set $A_r := \mathrm{false}$) or $w_{j_{\ell_r}} = e(w) \oplus A_r(w)$ where $A_r(w)$ is either an obs bit `(obs w)_{a_r}` (including `w_{b*} = o_{b*}`) or a high world bit $w_{m_r}$ ($m_r \ge 5, m_r \ne j_{\ell_r}$, and note $m_1 \ne j_{\ell_2}$ because $\ell_1 < \ell_2$!).
     - Eliminating $e(w)$ gives: $\forall w : \mathrm{u64},\ w_{j_{\ell_1}} \oplus w_{j_{\ell_2}} = A_1(w) \oplus A_2(w)$.
       - If both $A_1, A_2$ are obs bits $o_{a_1}, o_{a_2}$: if $a_1 = a_2$ then $\forall w,\ w_{j_{\ell_1}} = w_{j_{\ell_2}}$ (contradicted by `twoPow 64 j_{ℓ₁}`); if $a_1 \ne a_2$ then on `seedTop k`, `o_{a_1} ⊕ o_{a_2} = 1 ⊕ 1 = 0`, contradicting `pair_surj_top`!
       - If one is an obs bit $o_a$ and the other is `false` or a high world bit $w_m$: on `seedTop k`, $o_a$ is forced constant (`false` or `true`), contradicting `pair_surj_top`!
       - If neither is an obs bit (each is `false` or a high world bit $w_{m_r}$): then $w_{j_{\ell_1}} \oplus w_{j_{\ell_2}} = A_1 \oplus A_2$ is a pure $\mathbb{F}_2$-linear identity on `u64` bits in which $j_{\ell_2}$ never appears on the RHS (since $\ell_1 < \ell_2$ and $m_2 \ne j_{\ell_2}$), so evaluating at `w = BitVec.twoPow 64 j_{ℓ₂}` gives `0 ⊕ 1 = 0 ⊕ 0`, contradiction!
   - **Subcase (b) (Case 4, $M = 56, |J_{\mathrm{obs}}| = 5, k \in \{1, 2, 3, 4\}$)**:
     Every gate `ℓ ∈ Fin 3` has `5 ≤ (j ℓ).val`, and every direct world wire or earlier gate wire has index in `{5..63} \ {j ℓ}` (thus evaluates to `true` on `seedTop k`). By the universal single-gate facts above, every gate `ℓ ∈ Fin 3` falls into one of the finite syntactic gate kinds (pure-guess: `w ⊕ e₁`, `w ⊕ e₂`, `w ⊕ e_dead`, `e₁ ⊕ e₂`, `e₁ ⊕ e_dead`, `e₂ ⊕ e_dead`, `e₁ ∧ e₁`, `e₂ ∧ e₂`, `e₁ ∧ e₂`, or dead-on-`W_top` kinds `e_d ⊕ e_d'`, `e_d ∧ X`; mixed: `o_a ⊕ w`, `o_a ⊕ e₁`, `o_a ⊕ e₂`, `o_a ⊕ e_dead`).
     First check pairwise global contradictions between two gates `ℓ₁ < ℓ₂` (using the **global** identities `∀ w, env w x = e₁ w` and `∀ w, env w x = e₂ w`!):
     - Two gates both equal to `o_a ⊕ e₁` (same `a`), or both `o_a ⊕ e₂` (same `a`), or both `e₁ ⊕ e₂`, or both `e₁ ∧ e₂`: immediately `∀ w, w_{j_{ℓ₁}} = w_{j_{ℓ₂}}`, contradicted by `twoPow 64 j_{ℓ₁}`.
     - Two gates both in `{w ⊕ e₁, e₁ ∧ e₁}` (or both in `{w ⊕ e₂, e₂ ∧ e₂}`): eliminating `e₁` (or `e₂`) yields a pure world-bit $\mathbb{F}_2$-linear identity `w_{j_{ℓ₁}} ⊕ w_{j_{ℓ₂}} = A₁ ⊕ A₂` where `j_{ℓ₂}` does not appear on the RHS (since `ℓ₁ < ℓ₂`), contradicted by `twoPow 64 j_{ℓ₂}`!
     Now evaluate all 3 gates on `seedTop k` ($k \in \mathrm{Fin}\ 32$), where all $w_m = \mathrm{true}$, all $w_{j_\ell} = \mathrm{true}$, all dead extra wires $= \mathrm{false}$, and $(e_1, e_2)$ ranges over:
     - $k = 1$: `{(0, 0)}` (`n_pg ≤ 1`),
     - $k = 2$: `{(0, 0), (1, 0)}` (`n_pg ≤ 1`),
     - $k = 3$: `{(0, 0), (1, 0), (0, 1)}` (`n_pg ≤ 1`),
     - $k = 4$: `{(0, 0), (1, 0), (0, 1), (1, 1)}` (`n_pg ≤ 2`, zero dead bits).
     Notice that because every mixed gate has fan-in 2 (at most ONE obs bit `o_a` and ONE other wire from `{w, e₁, e₂, e_dead}`), checking the finite case split over all triples of gate kinds (verified exhaustively in `scratch/audit_case4.py` with **0 survivors** and **0 triples needing more than `pair_surj_top`**!) shows explicitly:
     - Any gate of kind `o_a ⊕ w`, `o_a ⊕ e_dead`, or `o_a ⊕ e_r` with $e_r$ forced to a constant (`0` or `1`) on `W_top` forces `o_a` constant on `W_top`, contradicting `pair_surj_top`!
     - Any gate of kind `e_d ⊕ e_d'`, `e_d ∧ X`, or `e₁ ∧ e₂` when $k \le 3$ evaluates to `false ≠ true` on `W_top`!
     - In `k = 1`: `n_pg ≤ 1` forces at least 2 mixed gates; every mixed gate is `o_a ⊕ w` or `o_a ⊕ e_dead`, forcing `o_a` constant on `W_top`!
     - In `k = 2`: `n_pg ≤ 1` forces at least 2 mixed gates; if neither is `o_a ⊕ w`/`o_a ⊕ e_dead`, both are `o_a ⊕ e₁` and `o_b ⊕ e₁` with `a ≠ b` (since `a = b` is globally dead!), forcing `o_a = ~e₁ = o_b` on `W_top`, contradicting `pair_surj_top`!
     - In `k = 3`: `n_pg ≤ 1` forces at least 2 mixed gates; if all mixed gates use `e₁` or `e₂`:
       - If two use the same `e_r` (`o_a ⊕ e_r`, `o_b ⊕ e_r`, `a ≠ b`): `o_a = o_b` on `W_top`, contradicting `pair_surj_top`!
       - If one uses `e₁` (`o_a ⊕ e₁`) and one uses `e₂` (`o_b ⊕ e₂`): on `W_top`, `e₁ = ~o_a` and `e₂ = ~o_b`, so `¬(e₁ ∧ e₂)` forces `(o_a, o_b) ≠ (false, false)` on `W_top` — contradicting `pair_surj_top` (for `a ≠ b`, misses `(0,0)`; for `a = b`, forces `o_a = true`)!
     - In `k = 4` (zero dead bits, `n_pg ≤ 2`):
       - If `n_pg = 0`: 3 mixed gates, each `o_{a_ℓ} ⊕ e_{r_ℓ}` ($r_ℓ \in \{1, 2\}$); by pigeonhole two share the same `e_r` with distinct obs bits `a ≠ b`, forcing `o_a = o_b` on `W_top`, contradicting `pair_surj_top`!
       - If `n_pg = 1`: 1 pure-guess gate (either forces some `e_r = const`, or forces `e₁ = e₂ = 1`, or forces `e₁ ⊕ e₂ = 1`) and 2 mixed gates `o_a ⊕ e_{r_1}`, `o_b ⊕ e_{r_2}`:
         - If `r_1 = r_2`: `a ≠ b` forces `o_a = o_b` on `W_top`, contradicting `pair_surj_top`!
         - If `r_1 ≠ r_2` (say `e₁ = ~o_a, e₂ = ~o_b`): the pure-guess gate forces either `e₁ = const` (`o_a` constant), `e₂ = const` (`o_b` constant), `e₁ = e₂ = 1` (`o_a = 0`), or `e₁ ⊕ e₂ = 1` (`o_a ⊕ o_b = 1` on `W_top`, contradicting `pair_surj_top` since if `a = b` then `0 = 1`, and if `a ≠ b` then `(o_a, o_b)` misses `(0, 0)`!)!
       - If `n_pg = 2`: 2 pure-guess gates and 1 mixed gate `o_a ⊕ e_r` (WLOG `r = 1`, so `e₁ = ~o_a` on `W_top`). Look at the 2 pure-guess gates among `{w ⊕ e₁, e₁ ∧ e₁, w ⊕ e₂, e₂ ∧ e₂, e₁ ⊕ e₂, e₁ ∧ e₂}`:
         - If either uses `e₁` alone (`w ⊕ e₁`, `e₁ ∧ e₁`) or `e₁ ∧ e₂`, it forces `e₁ = const` on `W_top`, hence `o_a` constant on `W_top`, contradicting `pair_surj_top`!
         - Otherwise both are chosen from `{w ⊕ e₂, e₂ ∧ e₂, e₁ ⊕ e₂}`. They cannot both be in `{w ⊕ e₂, e₂ ∧ e₂}` (already globally dead!), nor both `e₁ ⊕ e₂` (globally dead!). So ONE is in `{w ⊕ e₂, e₂ ∧ e₂}` (forcing `e₂ = c` constant on `W_top`) and the OTHER is `e₁ ⊕ e₂` (forcing `e₁ = ~e₂ = ~c` constant on `W_top`), hence `o_a = ~e₁ = c` is constant on `W_top`, contradicting `pair_surj_top`!
     Every single branch closes cleanly!

7. [s7] [ELEM] Syntactic wire-support partition & final case split combining `s1`–`s6` to derive `False`.

   From `s1` we have `rs : List Nat`, `rs.prod ≤ 2 ^ 58`, `c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size ≤ 3`, and `witness : u64 → Fin rs.prod` reconstructing `w` from `obs w := decorationObs 1 1 w`. Let `hobs : DecObsProps obs := decObsProps_1_1` (`s2`), `D := digitWidth rs`, `env w := inputWires rs (obs w) (witness w)`, and `isObs (x : Fin (64 + D)) : Prop := x.val < 64` (so `isObs x` iff `x = Fin.castAdd D i`, with `env w x = (obs w).getLsbD i` by `inputWires_castAdd`, and `¬ isObs x` iff `x = Fin.natAdd 64 d`, with `env w x = digitBits rs (witness w) d` by `inputWires_natAdd`).

   1. **Output injectivity**: `c.outputs : Fin 64 → Wire (64 + D) c.size` is injective (if `c.outputs j₁ = c.outputs j₂` with `j₁ ≠ j₂`, evaluating at `w = BitVec.twoPow 64 j₁` gives `true = false`).
   2. **Four-way partition of `Fin 64`**: Partition `Finset.univ : Finset (Fin 64)` into four pairwise disjoint subsets:
      - `J_obs := { j | ∀ x ∈ c.program.wireSupport (c.outputs j), isObs x }`,
      - `J_dir := { j | ∃ d : Fin D, c.outputs j = Wire.input (Fin.natAdd 64 d) }`,
      - `J_pgate := { j | (∃ ℓ, c.outputs j = Wire.gate ℓ) ∧ (∃ x ∈ wireSupport, ¬ isObs x) ∧ (∀ x ∈ wireSupport, ¬ isObs x) }`,
      - `J_mixed := { j | (∃ ℓ, c.outputs j = Wire.gate ℓ) ∧ (∃ x ∈ wireSupport, ¬ isObs x) ∧ (∃ x ∈ wireSupport, isObs x) }`.
      (Every `j` whose `c.outputs j = .input x` lies in `J_obs` if `x.val < 64` and in `J_dir` if `64 ≤ x.val`; every `j` whose `c.outputs j = .gate ℓ` lies in `J_obs`, `J_pgate`, or `J_mixed`.) Thus `|J_obs| + |J_dir| + |J_pgate| + |J_mixed| = 64`. Set `M := |J_dir|`, `K := |J_pgate| + |J_mixed|`, `J_gate := J_pgate ∪ J_mixed`, `J_guess := J_dir ∪ J_pgate`. By injectivity of `c.outputs`, `K ≤ c.size ≤ 3` and the direct-guess wire map `j ↦ d(j)` injects `J_dir` onto a subset `S_dir ⊆ Fin D` of size `M`.
   3. **Obs-pure bound (`J_obs ⊆ {0..4}`)**: For any `j ∈ J_obs`, every `x ∈ c.program.wireSupport (c.outputs j)` satisfies `isObs x`, so by `s4` (`no_three_gate_single_bit_match`), `¬ (5 ≤ j.val)`, i.e., `j.val < 5`. Hence `J_obs ⊆ {0, 1, 2, 3, 4}` and `|J_obs| ≤ 5`.
   4. **Pure-guess counting bound (`|J_guess| ≤ 58`)**: By `Program.trace_congr`, for every `j ∈ J_guess`, `c.eval gf2Interp (inputWires rs o g) j` depends only on `g` (independent of `o`). Thus `g ↦ fun j : J_guess => c.eval gf2Interp (inputWires rs 0 g) j` maps `Fin rs.prod` **surjectively** onto `J_guess → Bool` (for any `α : J_guess → Bool`, take `w := BitVec.ofFnLE (fun j => if h : j ∈ J_guess then α ⟨j, h⟩ else false)` and use `witness w`). By `Fintype.card_le_of_surjective`, `2 ^ |J_guess| ≤ rs.prod ≤ 2 ^ 58`, so `M + |J_pgate| = |J_guess| ≤ 58`, and in particular `M ≤ 58`. Restricting to `J_dir` also shows `π_{S_dir} : Fin rs.prod → (S_dir → Bool)` is surjective, so `s3` (`mixedRadix_allOnes_fiber_structure`) applies to `(rs, S_dir)`, giving `1 ≤ k` and `2 ^ M * k ≤ rs.prod ≤ 2 ^ 58`.
   5. **Exhaustive arithmetic case split on `(|J_obs|, M, K)`**: From `|J_obs| + M + K = 64`, `|J_obs| ≤ 5`, `M ≤ 58`, `K ≤ 3`, and `2 ^ M * k ≤ 2 ^ 58`, we have `M ∈ {56, 57, 58}`:
      - **Case `M = 58`**: Then `2 ^ 58 ≤ rs.prod ≤ 2 ^ 58`, so `rs.prod = 2 ^ 58`. By `s3(b)` (with `B = 58`), `D = 58` and `S_dir = Finset.univ`. Since `|{5..63}| = 59 > 58 = |J_dir|` and `J_obs ⊆ {0..4}`, there exists `j* ∈ J_gate` with `5 ≤ j*.val`. Every wire `x : Fin (64 + 58)` is either obs (`x < 64`), or `Fin.natAdd 64 d` where `env w x = w.getLsbD m` for `m ∈ J_dir` (`m ≠ j*`) — if `m < 5`, rewrite `w.getLsbD m = (obs w).getLsbD m` via `hobs.low5`; if `5 ≤ m`, it is a high world bit `≠ j*`. Applying `s4` (`no_three_gate_single_bit_match`) yields `False`!
      - **Case `M = 57, K = 2, |J_obs| = 5`**: Then `J_obs = {0, 1, 2, 3, 4}`, so `J_dir ∪ J_gate = {5..63}`, and `2 ^ 57 * k ≤ 2 ^ 58` gives `k ∈ {1, 2}`. Let `J_gate = {j₁, j₂}` with distinct gate indices `ℓ₁ ≠ ℓ₂`.
        - If `k = 1`: by `s3(c)`, every `d ∉ S_dir` has `digitBits rs g d = false` on `F₁`, hence `env (seedTop k) (Fin.natAdd 64 d) = false` (since `seedTop k` has all bits `≥ 5` equal to `true`, so `witness (seedTop k) ∈ F₁`). Also `|J_pgate| < 2` (since `57 + 2 = 59 > 58`), so `|J_mixed| ≥ 1`, i.e., at least one of `ℓ₁, ℓ₂` has an obs wire in its `wireSupport`. Apply `s5(a)` → `False`!
        - If `k = 2`: `2 ^ 58 = 2 ^ 57 * 2 ≤ rs.prod ≤ 2 ^ 58 ⇒ rs.prod = 2 ^ 58`. By `s3(b)`, `D = 58` and there is a unique `d₁ ∉ S_dir`. Setting `e w := digitBits rs (witness w) d₁`, apply `s5(b)` → `False`!
      - **Case `M = 57, K = 3, |J_obs| = 4`**: Here `3 = K ≤ c.size ≤ 3` forces `c.size = 3`, so `c.outputs` maps `J_gate` bijectively onto `{.gate 0, .gate 1, .gate 2}`, giving an injective `j : Fin 3 → Fin 64` with `hrec`. Also `J_obs ⊂ {0,1,2,3,4}` of size 4 leaves a unique `b* : Fin 5` outside `J_obs`, and `2 ^ 57 * k ≤ 2 ^ 58` gives `k ∈ {1, 2}`.
        - If `k = 1`: by `s3(c)`, every `d ∉ S_dir` is `false` on `F₁`, so on `seedTop k` (if `b* ∈ J_gate`) or on `seedTop k` with `w_{b*} = true` (if `b* ∈ J_dir`), `witness w ∈ F₁`, forcing every extra wire to `false`. Moreover, no gate `ℓ : Fin 3` can have both its line inputs semantically in `J_dir ∪ Extra` (including `o_{b*} = w_{b*}` when `b* ∈ J_dir`), because otherwise `g ↦ (g|_{S_dir}, op(A(g), B(g)))` would surject `Fin rs.prod` onto `{0, 1}^{58}`, forcing `2 ^ 58 ≤ rs.prod ≤ 2 ^ 58 ⇒ rs.prod = 2 ^ 58 ⇒ k = 2` by `s3(b)`, contradicting `k = 1`! Apply `s6(a1)` → `False`!
        - If `k = 2`: `rs.prod = 2 ^ 58`, so by `s3(b)` `D = 58` with a unique `d₁ ∉ S_dir`. Set `e w := digitBits rs (witness w) d₁`, apply `s6(a2)` → `False`!
      - **Case `M = 56, K = 3, |J_obs| = 5`**: Again `c.size = 3`, `J_obs = {0, 1, 2, 3, 4}`, `J_dir ∪ J_gate = {5..63}`, and `2 ^ 56 * k ≤ 2 ^ 58` gives `k ∈ {1, 2, 3, 4}`. Notice `n_pg = |J_pgate| ≤ 2` (since `56 + n_pg = |J_guess| ≤ 58`), and if `n_pg = 2`, then `2 ^ 58 ≤ rs.prod ≤ 2 ^ 58 ⇒ rs.prod = 2 ^ 58 ⇒ k = 4` and `D = 58` by `s3(b)`! Thus:
        - If `k ∈ {1, 2, 3}`: `n_pg ≤ 1`, and `s3(c)` supplies the active extra wire(s) `d₁` (or `d₁, d₂`) with `e_r w := digitBits rs (witness w) d_r` globally and all other extra wires `false` on `seedTop k`. Apply `s6(b1)/(b2)/(b3)` → `False`!
        - If `k = 4`: `2 ^ 58 = 2 ^ 56 * 4 ≤ rs.prod ≤ 2 ^ 58 ⇒ rs.prod = 2 ^ 58`, so by `s3(b)` `D = 58` with exactly two extra wire indices `d₁ ≠ d₂` outside `S_dir` (zero dead bits!). Set `e₁ w := digitBits rs (witness w) d₁` and `e₂ w := digitBits rs (witness w) d₂`, apply `s6(b4)` → `False`!

## 4. Supporting Evidence & Positive Test Cases

All calculations below were independently computed and verified by scratch Python scripts (`scratch/verify_dec.py`, `scratch/enum_3gate.py`, `scratch/check_linind.py`, `scratch/check_m58.py`, `scratch/audit_cases.py`, `scratch/audit_case2b.py`, `scratch/audit_case2b_obs.py`, `scratch/audit_case4.py`, `scratch/check_minimal_obs.py`, `scratch/check_vinv.py`, `scratch/verify_all_proof_claims.py`, `scratch/gen_evidence_table.py`).

### 4.1 Cross-Check of Exact `decorationSeed` Semantics
Our Python implementation of `Minecraft/Reference.lean` matches all 8 `missMaskVal` constants in `Minecraft/Decoration/Naive.lean` bit-for-bit:
- `(0,0): 0x00000000`, `(0,1): 0xf4a96d9f`, `(0,2): 0xffffffff`, `(0,3): 0x0b569260`,
- `(1,0): 0x3e00ec83`, `(1,1): 0x35567ee3`, `(1,2): 0xc1ff137c`, `(1,3): 0xcaa9811c`.

Sample `decorationSeed w 1 1` values across our 3 witness families:

| Family | Index | `w` (hex) | `decorationSeed w 1 1` (hex) | `w % 32` | `obs(w) % 32` |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `seedBot` | 0 | `0x0000000000000000` | `0xa7b093feab808800` | 0 | 0 |
| `seedBot` | 1 | `0x0000000000000001` | `0x85f052765e32b1c1` | 1 | 1 |
| `seedBot` | 2 | `0x0000000000000002` | `0xff4313730d9dcc62` | 2 | 2 |
| `seedBot` | 3 | `0x0000000000000003` | `0x736ccb7d7e8c6843` | 3 | 3 |
| `seedTop` | 0 | `0xffffffffffffffe0` | `0xaeb59e2ee1f8a540` | 0 | 0 |
| `seedTop` | 1 | `0xffffffffffffffe1` | `0xa97ffd06835b10e1` | 1 | 1 |
| `seedTop` | 2 | `0xffffffffffffffe2` | `0xa62bc97d417672e2` | 2 | 2 |
| `seedTop` | 3 | `0xffffffffffffffe3` | `0x06ab6ce64afa1c23` | 3 | 3 |
| `seedExtra` | 0 | `0x0000000000000000` | `0xa7b093feab808800` | 0 | 0 |
| `seedExtra` | 1 | `0x5692161d100b05e5` | `0x5f4c8dbafa07d0a5` | 5 | 5 |
| `seedExtra` | 2 | `0xdbd238973a2b148a` | `0xa3cb43223497b90a` | 10 | 10 |
| `seedExtra` | 3 | `0x1e535eede31428f0` | `0x203b92eca06dbcd0` | 16 | 16 |

### 4.2 Exact Verification of All 7 `DecObsProps (decorationObs 1 1)` Clauses
- `low5`: holds identically for all `w : u64` since `(16 * 1 + 16 * 1) % 32 = 0`.
- `pair_surj_top`: across all $\binom{64}{2} \times 4 = 8{,}064$ checks on `seedTop` (32 seeds), **0 missing patterns** (minimum count $= 1 \ge 1$).
- `pair_surj_bot`: across all $\binom{64}{2} \times 4 = 8{,}064$ checks on `seedBot` (32 seeds), **0 missing patterns** (minimum count $= 1 \ge 1$).
- `subcube_nonconst_top`: across all $5 \times 63 \times 2 = 630$ checks on `seedTop[w_b = 1]` (16 seeds each), **0 failures** (minimum count $= 2 \ge 1$).
- `no_small_affine64`: The $64 \times 64$ matrix `V_tab` on `seed64` has **full rank 64 / 64** over $\mathbb{F}_2$ (`V * V_inv = I_64` verified for all 64 rows):
  - `mulVinv (BitVec.allOnes 64) = 0x3f5b2c08dc204ae4`, `popcount = 28 > 4`.
  - `mulVinv targetVec64 = 0x7128f21c65f8eef5`, `popcount = 35 > 4`.
  - `mulVinv (targetVec64 ^^^ allOnes) = 0x4e73de14b9d8a411`, `popcount = 31 > 4`.
- `no_quad_xor_target64`: Across all $\binom{64}{2} = 2{,}016$ pairs $a < b$, `min popcount (mulVinv ((V[a] &&& V[b]) ^^^ targetVec64)) = 18 ≥ 3` (and even restricting to the first 21 dual columns gives weight $\ge 3$ for all 2,016 pairs!).
- `no_xor_imply`: Across all $\binom{59}{2} \times 64 \times 2 = 219{,}008$ checks on `seedExtra` (64 seeds), **0 failures** (minimum witness count $= 2 \ge 1$).

### 4.3 Mixed-Radix All-Ones Fiber Lemma (`s3`) Concrete Verification Table

| `rs` | `S` (`M`) | `rs.prod` | `D` | `k = \|F₁\|` | `2^M * k` | Active extra bits on `F₁` | Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `[1, 8]` | `[0,1,2]` (3) | 8 | 3 | 1 | 8 | 0 (exact $2^3$) | PASS |
| `[4, 4]` | `[0,1,2,3]` (4) | 16 | 4 | 1 | 16 | 0 (exact $2^4$) | PASS |
| `[5, 2]` | `[0,1,3]` (3) | 10 | 4 | 1 | 8 | 0 (1 dead bit) | PASS |
| `[7, 2]` | `[0,1,3]` (3) | 14 | 4 | 1 | 8 | 0 (1 dead bit) | PASS |
| `[5, 5]` | `[0,1,3,4]` (4) | 25 | 6 | 1 | 16 | 0 (2 dead bits) | PASS |
| `[6, 4]` | `[0,2,3,4]` (4) | 24 | 5 | 1 | 16 | 0 (non-contiguous `T_0={0,2}`) | PASS |
| `[7, 4]` | `[1,2,3,4]` (4) | 28 | 5 | 1 | 16 | 0 (non-contiguous `T_0={1,2}`) | PASS |
| `[8, 4]` | `[0,2,3,4]` (4) | 32 | 5 | 2 | 32 | 1 (exact $2^5$) | PASS |
| `[6, 2]` | `[0,2]` (2) | 12 | 4 | 2 | 8 | 1 (1 dead bit) | PASS |
| `[3, 4]` | `[2,3]` (2) | 12 | 4 | 3 | 12 | 2, pairs `{(0,0),(1,0),(0,1)}` | PASS |
| `[3, 5]` | `[2,3]` (2) | 15 | 5 | 3 | 12 | 2 (+1 dead bit), never `(1,1)` | PASS |
| `[2, 2, 4]` | `[2,3]` (2) | 16 | 4 | 4 | 16 | 2 (exact $2^4$, two $k_i=2$ blocks) | PASS |
| `[4, 4]` | `[2,3]` (2) | 16 | 4 | 4 | 16 | 2 (exact $2^4$, one $k_i=4$ block) | PASS |

### 4.4 Exhaustive Enumeration Evidence for Circuit Obstructions (`s4`, `s5`, `s6`)
- **`s4` (Obs-Pure & $M = 58$)**: All **244** 4-variable truth tables computable in $\le 3$ GF(2) gates (31 canonical functions up to variable permutation), tested across all $2^4 = 16$ subsets `Y ⊆ Fin 4` = **3,904** un-deduplicated `(tt, Y)` pairs:
  - Kill 1 (`tt0 ≡ 0`): 1,632; Kill 2 (`tt1 ≡ 1`): 184; Kill 3 (2-bit projection on $W_{\mathrm{bot}}/W_{\mathrm{top}}$): 2,053; Kill 4 (affine on $W_{64}$): 13; Kill 5 (`(x_a ∧ x_b) ⊕ x_c ⊕ x_d`): 6; Kill 6 (`x_y ⊕ (x_a ∧ ...)` via `no_xor_imply`): 16.
  - **Unclassified: 0 / 3,904.**
- **`s5(a)` (Case 2a, $M = 57, K = 2, k = 1$)**: Exhaustive check of all $\le 2$-gate mixed expressions on `(o0, o1, w0, w1, e0, e1)`: only **2** expressions evaluate identically to `1` on `W_top`, namely `(o0 ⊕ o0) ⊕ w0 = w0` (contradicted by `twoPow`) and `(o0 ∧ e0) ⊕ w0` (contradicted by `no_xor_imply`). All other expressions forbid a $\le 2$-bit pattern on `W_top` (contradicted by `pair_surj_top`).
- **`s5(b)` (Case 2b, $M = 57, K = 2, k = 2$)**: All **751** distinct pairs `(f₁, f₂)` of $e$-dependent outputs from a 3-gate GF(2) circuit on `(e, u0, u1, u2)`, across all $2^3 = 8$ typings into `{obs, high-world}`: **0** survive Test A (zero-obs) + Test B ($W_{\mathrm{bot}}/W_{\mathrm{top}}$), and **0** remain after `no_small_affine64` + `pair_surj_bot`/`pair_surj_top`!
- **`s6(b)` (Case 4, $M = 56, K = 3, k \in \{1, 2, 3, 4\}$)**: Exhaustive check over all triples of gate kinds and obs-slot matchings for every $k \in \{1, 2, 3, 4\}$: **0** survivors on `W_top` and **0** triples requiring anything beyond `pair_surj_top` + pairwise global elimination!

## 5. Adversarial Refutation & Falsification Attempts

We actively tried to break every single step of our proof with adversarial constructions; each attempt uncovered a real subtlety that we explicitly sealed:

1. **Adversarial Attack 1: Multi-block non-power-of-two `rs` with many extra bits (`rs = [2^10+1, 2^10+1, 2^10+1, 2^10+1, 2^17+1]`)**.
   - *Attack*: Here $M = 57$, $rs.\mathrm{prod} \approx 1.0039 \cdot 2^{57} < 2^{58}$, yet `digitWidth rs = 62`, creating **5 extra guess bits**! Any naive claim that "$rs.\mathrm{prod} \le 2^{58} \implies D \le 58$" is **FALSE**.
   - *Resolution*: Instead of bounding `D`, we bound the all-ones fiber cardinality $k = |F_1|$ via `2^M * k ≤ rs.prod` (`s3(a)`). For this `rs`, $k = 1$, forcing all 5 extra bits to `false` on `W_top`, where our proof closes immediately.

2. **Adversarial Attack 2: Near-power-of-two blocks that are completely free on `seedBot` (`rs = [1.4 * 2^50, 179]`)**.
   - *Attack*: With `rs = [1.4 * 2^50, 179]`, $M = 57$, $rs.\mathrm{prod} = 1.96 \cdot 2^{57} < 2^{58}$, and two extra bits $e_0, e_1$ that are **both completely free** on `seedBot = {0..31}`! Thus any decoder `w_{62} = e_0 ⊕ o_a`, `w_{63} = e_1 ⊕ o_b` succeeds on ALL of `seedBot`.
   - *Resolution*: On `seedTop` (bits $5..63$ all `true`), $w|_{S_{\mathrm{dir}}} = \vec{1}$ forces $k = 1$, killing both $e_0 = e_1 = 0$ on `seedTop` and immediately exposing `o_a = 1`, `o_b = 1` on `seedTop`!

3. **Adversarial Attack 3: 3-gate MUX escaping both `seedBot` and `seedTop` (`M = 58`)**.
   - *Attack*: In Case $M = 58$, the 3-gate formula $w_{j^*} = w_{m_1} \oplus (o_a \wedge (w_{m_1} \oplus w_{m_2}))$ evaluates to `0` on ALL of `seedBot` and to `1` on ALL of `seedTop` — completely invisible to `seed64`!
   - *Resolution*: When $y_1 = y_2 = 0$, this formula has `tt0 ≡ false` identically (independent of `o_a`), so Kill 1 evaluates at the single seed `w = BitVec.twoPow 64 j*` (where $w_{m_1} = w_{m_2} = 0$ and $w_{j^*} = 1$) to get `0 = 1` with zero obs computation!

4. **Adversarial Attack 4: 3-gate rare-trigger flip escaping `seed64` (`w_{j*} = w_m ⊕ (o_a ∧ o_b ∧ o_c)`)**.
   - *Attack*: On `seed64`, $w_{j^*} = w_m$ everywhere, so this formula only requires `o_a ∧ o_b ∧ o_c = 0` on `seed64` — and we actually found concrete triples like `(a, b, c) = (1, 22, 56)` where `o_1 ∧ o_22 ∧ o_56 = 0` on all 64 seeds of `seed64`! Thus `seed64` alone CANNOT refute this circuit!
   - *Resolution*: Kill 6 observes that $w_{j^*} \ne w_m \implies o_a = \mathrm{true}$, which depends on only ONE obs bit `o_a` and is refuted by `no_xor_imply` on `seedExtra` (0 failures across all 219,008 checks!).

5. **Adversarial Attack 5: Hidden `AND` gate surviving `seedTop` in Case 2a (`M = 57, K = 2, k = 1`)**.
   - *Attack*: With `rs = [1.4 * 2^50, 179]` ($k = 1$, two dead extra bits $e_0, e_1$), set Gate 0 (hidden) `Γ_0 = o_a ∧ e_0`, Gate 1 `w_{62} = Γ_0 ⊕ w_5`, Gate 2 `w_{63} = e_1 ⊕ w_6`. On `seedTop`, $e_0 = e_1 = 0$ gives `w_{62} = 1, w_{63} = 1` (passes `seedTop`!); on `seedBot`, $e_0 = e_1 = 0$ gives `0, 0` (passes `seedBot`!).
   - *Resolution*: In `s5(a)`, `(o_a ∧ e_0) ⊕ w_5` is one of the 2 exact `W_top`-identically-1 expressions, and forces `o_a = false → w_{62} = w_5`, immediately killed by `no_xor_imply`!

6. **Adversarial Attack 6: Case 4 with $k = 3$ and 1 pure-guess gate on a dead bit (`rs = [3, 1.3 * 2^56]`)**.
   - *Attack*: `rs.prod = 3.9 * 2^56 < 2^58`, $M = 56$, $k = 3$ (two active extra bits $e_1, e_2$ with $\neg(e_1 \wedge e_2)$ and one dead extra bit $e_d$). Set Gate 0 `w_{61} = w_m ⊕ e_d` (passes `seedTop`!), Gate 1 `w_{62} = e_1 ⊕ o_a`, Gate 2 `w_{63} = e_2 ⊕ o_b`.
   - *Resolution*: On `seedTop`, $e_1 = \neg o_a$, $e_2 = \neg o_b$, so $\neg(e_1 \wedge e_2)$ forces $(o_a, o_b) \ne (0, 0)$ on all 32 seeds of `seedTop`, contradicting `pair_surj_top`!

7. **Adversarial Attack 7: Case 3 (`|J_obs| = 4, M = 57, K = 3, k = 1`) where `b* ∈ J_dir` and a gate reads `o_{b*}`**.
   - *Attack*: On the 16-seed subcube `W_top[w_{b*} = 1]`, bit `o_{b*}` IS constant `1`! So a gate `w_{j_0} = o_{b*} ⊕ e_d` passes `W_top[w_{b*} = 1]`!
   - *Resolution*: Since `b* ∈ J_dir` and `o_{b*} = w_{b*}` (`low5`), the wire `o_{b*}` equals the direct guess wire `X_{d(b*)}`. Thus `(w|_{J_dir}, w_{j_0})` depends ONLY on `g : Fin rs.prod`, forcing `2^58 ≤ rs.prod ≤ 2^58 ⇒ rs.prod = 2^58 ⇒ k = 2` (`s3(b)`), contradicting `k = 1`!

8. **Adversarial Attack 8: Degenerate boundary cases (`rs = []`, `1 ∈ rs`, `c.size ∈ {0, 1, 2}`, repeated inputs to a gate)**.
   - *Check*: `rs = []` has `rs.prod = 1 < 2^56` (immediately ruled out by `M + K + |J_obs| = 64` and `2^M ≤ rs.prod`); `1 ∈ rs` has `Nat.clog 2 1 = 0` and `1 = 2^0`, handled seamlessly by `s3`; `c.size < 3` gives `K ≤ c.size < 3`, which simply excludes `K = 3` (and `s4`, `s5` both accept `g ≤ 3`); repeated obs inputs in `s4`/`s5` are explicitly collapsed before applying `pair_surj_top`/`pair_surj_bot`/`no_small_affine64`, and `no_quad_xor_target64` holds without any distinctness assumption on `a, b, c, d`.

## 6. Freshness & Anti-Recycling Audit
- **Prior attempts on this node**: 0 (`context.md` §5, §6, §9 are empty; `get_accessible_nodes` returned `[]`).
- **Recycled subgoals**: None.
- **Unproved sibling citations**: None. Every `[CITE]` references a verified declaration already present in `Minecraft.*`, `Cslib.Circuits.*`, or `Mathlib.*` (verified directly against the repository and installed package sources).

## 7. Open Risks
1. **Kernel reduction speed in `s2` (`decObsProps_1_1`)**: Certifying the 128 evaluations of `decorationSeed · 1 1` (vs. 512 in `Naive.lean`) and the 2,016 pair checks for `no_quad_xor_target64` and `no_xor_imply` via `decide` must stay well within `maxHeartbeats` (note `problem.lean` sets `maxHeartbeats 4000000`). Mitigation is built into `s2`: precomputing concrete `Vector u64` tables separates the 128 `decorationSeed` evaluations from the bitwise checks, `mulVinv` reduces `no_small_affine64` to 64 + 3 checks, `no_quad_xor_target64` can project onto just the first 21 dual columns (`W_col[0..20]`) if full 64-bit `mulVinv` is slow, and `no_xor_imply` reduces via `a`-indexed sorting (`List.Chain' (· < ·)`) from 219,008 checks to 7,424 comparisons!
2. **Boilerplate in compressing a 3-gate `Program gf2Sig n g` to a 4-var truth table in `s4` and `s5(b)`**: Formalizing the support-size bound (`|wireSupport out| ≤ 4`) and finite reflection over the 244 truth tables (`s4`) and 751 pairs (`s5(b)`) requires careful encoding of `Gf2Circuit 4 1` (or inductive evaluation directly on `Program gf2Sig (Fin 4) 3`) so that `decide` closes the finite kill-classification cleanly without blowing up the search space. Using a compact canonical enumeration of 3-gate `BitVec 16` truth tables (computing the reachable set `all_3 : List (BitVec 16)` of size 244, or directly inducting on the 3 lines of `Program gf2Sig 4 g`) keeps the reflection fast and clean.
