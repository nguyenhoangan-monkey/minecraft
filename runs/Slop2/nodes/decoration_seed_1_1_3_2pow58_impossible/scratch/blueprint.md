# Blueprint: decoration_seed_1_1_3_2pow58_impossible
Revision: 2

## 1. Statement

**Target Lean declaration:**
```lean
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)
```

**Plain mathematical statement:**
There does not exist a guess budget $N \le 2^{58}$, a mixed-radix unranker/decoder $R : \mathrm{u64} \times \mathrm{Fin}\,N \to \mathrm{u64}$ with an affine-LUT circuit of cost at most $3$ (equivalently, after simulating LUTs over GF(2), a GF(2) circuit $c$ with at most $3$ gates from $\{\mathrm{const}\;b, \oplus, \wedge\}$ over $64 + D$ Boolean inputs, where $D = \mathrm{digitWidth}(rs)$ for some mixed-radix base list $rs$ with $\prod rs = N \le 2^{58}$), and a witness map $g : \mathrm{u64} \to \mathrm{Fin}\,N$ such that for every 64-bit world seed $w \in \{0,1\}^{64}$,
$$c\bigl(\mathrm{decorationObs}\;1\;1\;w,\;\mathrm{digitBits}(rs, g(w))\bigr) = w.$$
Here $\mathrm{decorationObs}\;1\;1\;w = \mathrm{decorationSeed}\;w\;1\;1 = (16a(w) + 16b(w)) \oplus w$, where $a(w), b(w)$ are the two odd 64-bit multipliers drawn from Minecraft's Xoroshiro128++ generator seeded by $w$. This matches the formal signature in `Minecraft/Decoration/Definition.lean` verbatim (expanding `DecorationSeedTheorem`, `HaveToGuessXTimes`, and `CircuitDecoder`).

**Calibration:**
This is a substantial concrete circuit lower bound, strictly harder than its sibling `example_1_0` (`¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)` in `Minecraft/Decoration/Example_1_0.lean`, 3620 lines). At chunk $(1,0)$, bit 4 is inverted ($o_4 = \neg w_4$), costing 2 gates to recover from observations, so $|S_{\mathrm{guess}}|$ can only be $57$ or $58$ and at most $4$ observation bits are free. At chunk $(1,1)$, $16\cdot 1 + 16\cdot 1 = 32 \equiv 0 \pmod{32}$, so **all five** low bits $w_0,\dots,w_4$ are free direct wires ($o_j = w_j$ for $j < 5$). This unlocks three genuinely new mathematical obstructions absent in $(1,0)$:
1. A 3-gate obs-only circuit targeting a single high bit $w_k$ ($k \ge 5$) must be ruled out directly.
2. A new $|S_{\mathrm{guess}}| = 56$ regime appears where $\prod rs \le 2^{58} = 2^{|S_{\mathrm{guess}}|+2}$ allows **two** free extra guess wires (or one active extra bit on the all-ones fiber when $D \ge 59$).
3. In $|S_{\mathrm{guess}}| = 57$ and $58$, having $S_{\mathrm{obs}} = \{0..4\}$ at cost $0$ allows 3 gates to reconstruct a single mixed output (with $|G_{\mathrm{guess}}| \in \{0,1,2\}$) or two mixed outputs (with an extra constant, obs-only, guess-only, or unused mixed gate), while $|S_{\mathrm{obs}}| \le 4$ allows low bits $u < 5$ to enter $S_{\mathrm{guess}}$ or $S_{\mathrm{mix}}$.

The theorem naturally decomposes into **six mutually independent `[LEMMA]` subgoals** (empirical 64+6-seed certificate; mixed-radix support bounds; basic circuit bounds + 3-gate obs-only exclusion; and the three disjoint guess-cardinality regimes $|S_{\mathrm{guess}}| = 58, 57, 56$) plus a short `[ELEM]` top-level dispatcher.

## 2. Strategy

We adapt and extend the four-layer architecture of `Minecraft/Decoration/Example_1_0.lean` (rebuilding declarations locally without importing `Example_1_0`). First, a concrete empirical certificate `DecObsProps11 (decorationObs 1 1)` packages the 2-adic `low5` identity, full-rank 64×64 GF(2) dual-basis linear independence (weight $\le 6$) on `seed64`, pairwise all-4-pattern and implication checks via `orMaskList`, and **6 separating seeds** `sep6` that defeat the 7 triples $(i,p,q)$ whose AND vanishes on `seed64`. Second, a 5-shape structural theorem `ObsCone3Shape` proves that no $\le 3$-gate obs-only circuit computes any high seed bit $w_k$ ($k \ge 5$), pinning $S_{\mathrm{obs}} \subseteq \{0,1,2,3,4\}$ and $|S_{\mathrm{guess}}| \in \{56, 57, 58\}$. Third, each regime is refuted by combining four mechanisms: (a) mixed-radix support bounds (`digitWidth_of_prod_eq_two_pow`, all-ones forcing for $\prod rs \le 2^{M+1}$ and $\le 2^{M+2}$), (b) a general equal-cardinality bijection lemma `guessOnly_zero_on_S_guess` (covering $|G_{\mathrm{guess}}| = 1, 2$ uniformly whenever $G_{\mathrm{const}} = \emptyset$ and $|S_{\mathrm{guess}}| = D$), (c) a unified linear/AND exclusion for a final mixed gate over covered wires plus $1$–$2$ affine extra wires, and (d) an explicit pigeonhole injection `Option (Fin 58 → Bool) ↪ Fin rs.prod` ($2^{58} + 1 \le \prod rs$) when two extra wires encode pure-seed XOR differences $w_b \oplus w_a, w_c \oplus w_{a/b}$ alongside $\alpha_0 = w_a \oplus o_{i_0}$.

## 3. Proof

### Shared Definitions (Root Scaffold)

All six `[LEMMA]` subgoals share the following canonical definitions (reusing public imports `Minecraft.Decoration.Definition`, `Minecraft.Decoration.SeedSpace`, `Minecraft.Computability.CircuitIR`, `Minecraft.Computability.Unranker`, `Cslib.Circuits`):

- **Binary GF(2) gate op:** $\mathrm{boolBin}(\mathrm{isXor}, x, y) := \text{if }\mathrm{isXor}\text{ then }(x \oplus y)\text{ else }(x \wedge y)$.
- **64-seed family:** $\mathrm{seed64}(r : \mathrm{Fin}\,64) := \text{if }r < 32\text{ then }\mathrm{ofNat}_{64}(r)\text{ else }\mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}(r - 32)$. Notice $(\mathrm{seed64}\;r)_k = [32 \le r]$ for every $5 \le k < 64$.
- **6 separating seeds `sep6 : Fin 6 → u64`:**
  - $\mathrm{sep6}(0) = \texttt{0xaaaaaaaaaaaaaaa1}$, $\mathrm{sep6}(1) = \texttt{0xccccccccccccccc0}$, $\mathrm{sep6}(2) = \texttt{0xf0f0f0f0f0f0f0e0}$,
  - $\mathrm{sep6}(3) = \texttt{0xff00ff00ff00ff01}$, $\mathrm{sep6}(4) = \texttt{0xffff0000ffff0000}$, $\mathrm{sep6}(5) = \texttt{0xffffffff00000003}$.
  For every $t \in \mathrm{Fin}\,6$ and every $5 \le k < 64$, $(\mathrm{sep6}\;t)_k = \mathrm{testBit}(k, t)$. Hence for all distinct $b, m \in \{5,\dots,63\}$, there exists $t \in \mathrm{Fin}\,6$ with $(\mathrm{sep6}\;t)_b \neq (\mathrm{sep6}\;t)_m$.
- **Empirical observation interface `DecObsProps11 (obs : u64 → u64) : Prop`:**
  1. `low5`: $\forall w : \mathrm{u64},\;\forall j < 5,\;(\mathrm{obs}\;w)_j = w_j$.
  2. `lin_indep`: $\forall (\mathrm{mask} : \mathrm{u64})\;(c_1\;\chi : \mathrm{Bool}),\; \mathrm{wt}(\mathrm{mask}) + c_1 + \chi \le 6 \to (\forall r : \mathrm{Fin}\,64,\; \langle \mathrm{mask}, \mathrm{obs}(\mathrm{seed64}\;r)\rangle_{\mathrm{GF}(2)} \oplus c_1 \oplus (\chi \wedge [32 \le r]) = 0) \to \mathrm{mask} = 0 \wedge c_1 = 0 \wedge \chi = 0$.
  3. `pair_pattern_lo`: $\forall i, j \in \mathrm{Fin}\,64,\;\forall b_i, b_j \in \mathrm{Bool},\; i \neq j \to \exists r \in \mathrm{Fin}\,32,\; (\mathrm{obs}(\mathrm{ofNat}_{64}\;r))_i = b_i \wedge (\mathrm{obs}(\mathrm{ofNat}_{64}\;r))_j = b_j$.
  4. `pair_pattern_hi`: $\forall i, j \in \mathrm{Fin}\,64,\;\forall b_i, b_j \in \mathrm{Bool},\; i \neq j \to \exists r \in \mathrm{Fin}\,32,\; (\mathrm{obs}(\mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r))_i = b_i \wedge (\mathrm{obs}(\mathrm{allOnes}_{64} \oplus \mathrm{ofNat}_{64}\;r))_j = b_j$.
  5. `pair_not_imp_hi_b`: $\forall (b : \mathrm{Bool})\;(l, i : \mathrm{Fin}\,64),\; \exists r \in \mathrm{Fin}\,64,\; ((\mathrm{obs}(\mathrm{seed64}\;r))_l \oplus b \oplus [32 \le r]) = 1 \wedge (\mathrm{obs}(\mathrm{seed64}\;r))_i = 0$.
  6. `triple_not_imp_hi`: $\forall (c, d, i : \mathrm{Fin}\,64),\; \exists r \in \mathrm{Fin}\,64,\; ((\mathrm{obs}(\mathrm{seed64}\;r))_c \oplus (\mathrm{obs}(\mathrm{seed64}\;r))_d \oplus [32 \le r]) = 1 \wedge (\mathrm{obs}(\mathrm{seed64}\;r))_i = 0$.
  7. `triple_and_xor_not_zero`: $\forall (i, p, q : \mathrm{Fin}\,64),\; p \neq q \to \exists r \in \mathrm{Fin}\,64,\; (\mathrm{obs}(\mathrm{seed64}\;r))_i = 1 \wedge (\mathrm{obs}(\mathrm{seed64}\;r))_p \neq (\mathrm{obs}(\mathrm{seed64}\;r))_q$.
  8. `triple_and_sep6`: $\forall (i, p, q : \mathrm{Fin}\,64),\; (\exists r \in \mathrm{Fin}\,64,\; (\mathrm{obs}(\mathrm{seed64}\;r))_i = (\mathrm{obs}(\mathrm{seed64}\;r))_p = (\mathrm{obs}(\mathrm{seed64}\;r))_q = 1) \vee (\forall t \in \mathrm{Fin}\,6,\; \neg((\mathrm{obs}(\mathrm{sep6}\;t))_i = 1 \wedge (\mathrm{obs}(\mathrm{sep6}\;t))_p = 1 \wedge (\mathrm{obs}(\mathrm{sep6}\;t))_q = 1))$.
- **Mixed-radix one-bit support:** $\mathrm{trueBits}(rs, g) := \{ e \in \mathrm{Fin}(\mathrm{digitWidth}\;rs) \mid \mathrm{digitBits}\;rs\;g\;e = \mathrm{true} \}$.
- **Circuit predicates & partitions** (for $c : \mathrm{Gf2Circuit}\;(64 + D)\;64$):
  - $\mathrm{wireUsesObs}\;c\;v :\iff \exists i \in c.\mathrm{program.wireSupport}\;v,\; i < 64$.
  - $\mathrm{wireUsesGuess}\;c\;v :\iff \exists i \in c.\mathrm{program.wireSupport}\;v,\; 64 \le i$.
  - Four gate classes partitioning $\mathrm{Fin}\;c.\mathrm{size}$: $G_{\mathrm{const}}, G_{\mathrm{obs}}, G_{\mathrm{guess}}, G_{\mathrm{mix}}$ according to $(\mathrm{wireUsesObs}, \mathrm{wireUsesGuess}) = (\bot,\bot), (\top,\bot), (\bot,\top), (\top,\top)$ on $\mathrm{Wire.gate}\;r$.
  - Three output classes $S_{\mathrm{obs}}, S_{\mathrm{guess}}, S_{\mathrm{mix}} \subseteq \mathrm{Fin}\,64$ according to $(\mathrm{wireUsesObs}, \mathrm{wireUsesGuess}) = (\top,\bot), (\bot,\top), (\top,\top)$ on $c.\mathrm{outputs}\;k$.
  - $\mathrm{CircuitInverts}\;\mathrm{obs}\;rs\;c :\iff \forall w : \mathrm{u64},\;\exists g : \mathrm{Fin}\;rs.\mathrm{prod},\; \mathrm{BitVec.ofFnLE}(c.\mathrm{eval}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;(\mathrm{obs}\;w)\;g)) = w$.

---

### Step-by-Step Proof Plan

1. [s1] [CITE] concreteUFast_gf2Fast : From `DecorationSeedTheorem 1 1 3 (2 ^ 58)`, unpack a mixed-radix base list `rs : List ℕ` with `rs.prod ≤ 2 ^ 58` and a GF(2) circuit `c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size ≤ 3` and `CircuitInverts (decorationObs 1 1) rs c`.

   Assume `DecorationSeedTheorem 1 1 3 (2 ^ 58)`, which unpacks to $N \le 2^{58}$, $R : \mathrm{GuessInversion}\;(\mathrm{decorationObs}\;1\;1)\;(\mathrm{Fin}\;N)$, and $h_{\mathrm{dec}} : \mathrm{CircuitDecoder}\;\mathrm{u64}\;\mathrm{u64}\;3\;N\;R.\mathrm{reconstruct}$. Apply `circuitDecoder_bitVec_iff.mp` (`Minecraft/Computability/Unranker.lean:756`) and `concreteUFast_gf2Fast` (`Minecraft/Computability/Unranker.lean:769`) to obtain $rs : \mathrm{List}\;\mathbb{N}$ with $h_{rs} : rs.\mathrm{prod} = N$ (hence $rs.\mathrm{prod} \le 2^{58}$), a GF(2) circuit $c : \mathrm{Gf2Circuit}\;(64 + \mathrm{digitWidth}\;rs)\;64$ with $c.\mathrm{size} \le 3$, and pointwise equality $\mathrm{BitVec.ofFnLE}(c.\mathrm{eval}\;\mathrm{gf2Interp}\;(\mathrm{inputWires}\;rs\;o\;g)) = R.\mathrm{reconstruct}\;o\;(g.\mathrm{cast}\;h_{rs})$. For any $w : \mathrm{u64}$, choosing $g = (R.\mathrm{witness}\;w).\mathrm{cast}\;h_{rs}.\mathrm{symm}$ yields `CircuitInverts (decorationObs 1 1) rs c` by `R.complete w`.

2. [s2] [LEMMA] decorationObs_1_1_props : `DecObsProps11 (decorationObs 1 1)`.

   **Massive simplification & validity evidence:** Completely independent of circuits, mixed-radix encodings, and regime analysis — purely finite evaluation of `decorationObs 1 1` on $64 + 6 = 70$ concrete 64-bit seeds plus 2-adic bit truncation and `decide +kernel` checks on precomputed 64-bit tables. All 8 fields have been independently verified in Python (`scratch/verify_all_props.py`, `scratch/verify_triples_and_3gate.py`, `scratch/adversarial_check.py`).

   **Complete Bedrock Proof:**
   - **Field 1 (`low5`):** Cite `decorationSeed_xor_mask_setWidth w 1 1 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)` (`Minecraft/Decoration/SeedSpace.lean:129`). Since $(16 \cdot 1 + 16 \cdot 1 : \mathrm{u64}) = 32\#64$ has bits $0,1,2,3,4$ all equal to `false`, taking `getLsbD j` for $j < 5$ gives $(\mathrm{decorationObs}\;1\;1\;w)_j \oplus \mathrm{false} = w_j$, i.e. $(\mathrm{decorationObs}\;1\;1\;w)_j = w_j$.
   - **Concrete evaluation tables (`obsTable11 : Vector u64 64` and `sep6Obs : Vector u64 6`):**
     Store the 64 outputs $\mathrm{obsTable11}[r] = \mathrm{decorationObs}\;1\;1\;(\mathrm{seed64}\;r)$ (exact hex values recorded in `findings.md` lines 29–44) and prove $\forall r : \mathrm{Fin}\,64,\;\mathrm{decorationObs}\;1\;1\;(\mathrm{seed64}\;r) = \mathrm{obsTable11}[r]$ in four 16-seed batches via `decide +kernel` (exactly mirroring `obsTable_eq_00_16`..`obsTable_eq_48_64` in `Example_1_0.lean`). Store the 6 separating outputs $\mathrm{sep6Obs}[t] = \mathrm{decorationObs}\;1\;1\;(\mathrm{sep6}\;t)$:
     `#v[0x683842ecc1def541#64, 0xc62127be0350b560#64, 0xc6c4a914500d5020#64, 0x91b99eb6655a9da1#64, 0x8e353bdc39ec48a0#64, 0xc8b15c3c21af2b83#64]`
     and prove $\forall t : \mathrm{Fin}\,6,\;\mathrm{decorationObs}\;1\;1\;(\mathrm{sep6}\;t) = \mathrm{sep6Obs}[t]$ via `decide +kernel`.
   - **Field 2 (`lin_indep`):** Store `dualRows11 : Vector u64 64` (exact hex values in `findings.md` lines 55–70), `onesMask := 0x3f5b2c08dc204ae4#64`, `vHiMask := 0x7128f21c65f8eef5#64`, and `obsVHi := 0xffffffff00000000#64`. Prove by `decide +kernel`:
     1. $\forall j : \mathrm{Fin}\,64,\; \mathrm{obsRowCombAux}\;\mathrm{dualRows11}[j]\;0\;\mathrm{obsTable11.toList}\;0\#64 = \mathrm{BitVec.twoPow}\;64\;j.\mathrm{val}$.
     2. $\forall j : \mathrm{Fin}\,64,\; \mathrm{gf2InnerProduct}\;\mathrm{dualRows11}[j]\;(\mathrm{BitVec.allOnes}\;64) = \mathrm{onesMask}_j$.
     3. $\forall j : \mathrm{Fin}\,64,\; \mathrm{gf2InnerProduct}\;\mathrm{dualRows11}[j]\;\mathrm{obsVHi} = \mathrm{vHiMask}_j$.
     4. Three 7-bit weight witnesses (by `Finset.card_le_card` + `decide`):
        - `onesMask` has bits $\{2, 5, 6, 7, 9, 11, 14\}$ set (weight $28 \ge 7$);
        - `vHiMask` has bits $\{0, 2, 4, 5, 6, 7, 9\}$ set (weight $35 \ge 7$);
        - `onesMask ^^^ vHiMask` (`0x4e73de14b9d8a411#64`) has bits $\{0, 4, 10, 13, 15, 19, 20\}$ set (weight $31 \ge 7$).
     Now assume $\mathrm{wt}(\mathrm{mask}) + c_1 + \chi \le 6$ and $\forall r : \mathrm{Fin}\,64,\; \langle \mathrm{mask}, \mathrm{obsTable11}[r]\rangle \oplus c_1 \oplus (\chi \wedge [32 \le r]) = 0$. By the row-combination swap lemma (`obsLin_swap` using `gf2Dot_xor_right` and `gf2Dot_unit_right` from `CircuitIR.lean`), applying $\mathrm{dualRows11}[j]$ yields for **every** $j : \mathrm{Fin}\,64$:
     $$\mathrm{mask}_j = (c_1 \wedge \mathrm{onesMask}_j) \oplus (\chi \wedge \mathrm{vHiMask}_j).$$
     Case-split on $(c_1, \chi)$:
     - $(0, 0)$: $\mathrm{mask}_j = 0$ for all $j$, so $\mathrm{mask} = 0$.
     - $(1, 0)$: $\mathrm{mask} = \mathrm{onesMask}$, so $\mathrm{wt}(\mathrm{mask}) \ge 7$, contradicting $\mathrm{wt}(\mathrm{mask}) + 1 \le 6$.
     - $(0, 1)$: $\mathrm{mask} = \mathrm{vHiMask}$, so $\mathrm{wt}(\mathrm{mask}) \ge 7$, contradicting $\mathrm{wt}(\mathrm{mask}) + 1 \le 6$.
     - $(1, 1)$: $\mathrm{mask} = \mathrm{onesMask} \oplus \mathrm{vHiMask}$, so $\mathrm{wt}(\mathrm{mask}) \ge 7$, contradicting $\mathrm{wt}(\mathrm{mask}) + 2 \le 6$.
   - **Fields 3–8 (via `orMaskList`):** Define `orMaskList p f r xs` as in `Example_1_0.lean` (`lines 652–681`) and prove its soundness lemma `exists_of_getLsbD_orMaskList`. Define `obsLo32 := obsTable11.toList.take 32` and `obsHi32 := obsTable11.toList.drop 32`. Verify via `decide +kernel`:
     - Fields 3 & 4 (`pair_pattern_lo`, `pair_pattern_hi`): for all $b_i, b_j : \mathrm{Bool}$ and $i : \mathrm{Fin}\,64$,
       $$\mathrm{orMaskList}\;(\lambda\, \_ \, x \Rightarrow x_i == b_i)\;(\lambda\, \_ \, x \Rightarrow \text{if }b_j\text{ then }x\text{ else }\neg x)\;0\;\mathrm{obsLo32} = \text{if }b_i = b_j\text{ then }\mathrm{allOnes}_{64}\text{ else }\mathrm{allOnes}_{64} \oplus 2^i$$
       and identically for `obsHi32` (512 passes of length 32). Whenever $i \neq j$, bit $j$ of the RHS is `true`, extracting $r \in \mathrm{Fin}\,32$ realizing $(b_i, b_j)$.
     - Field 5 (`pair_not_imp_hi_b`): for all $b : \mathrm{Bool}$ and $l : \mathrm{Fin}\,64$,
       $$\mathrm{orMaskList}\;(\lambda\, r \, x \Rightarrow x_l \oplus b \oplus [32 \le r])\;(\lambda\, \_ \, x \Rightarrow \neg x)\;0\;\mathrm{obsTable11.toList} = \mathrm{allOnes}_{64}$$
       (128 passes of length 64).
     - Field 6 (`triple_not_imp_hi`): for all $c, d : \mathrm{Fin}\,64$ with $c \le d$ (by symmetry of $\oplus$ in $c, d$, reducing 4096 to 2080 passes),
       $$\mathrm{orMaskList}\;(\lambda\, r \, x \Rightarrow x_c \oplus x_d \oplus [32 \le r])\;(\lambda\, \_ \, x \Rightarrow \neg x)\;0\;\mathrm{obsTable11.toList} = \mathrm{allOnes}_{64}.$$
     - Field 7 (`triple_and_xor_not_zero`): for all $p, q : \mathrm{Fin}\,64$ with $p < q$ (symmetry reduces to 2016 passes),
       $$\mathrm{orMaskList}\;(\lambda\, \_ \, x \Rightarrow x_p \neq x_q)\;(\lambda\, \_ \, x \Rightarrow x)\;0\;\mathrm{obsTable11.toList} = \mathrm{allOnes}_{64}.$$
     - Field 8 (`triple_and_sep6`): for all $i, p : \mathrm{Fin}\,64$ with $i \le p$ (2080 passes), let
       $m_{64}(i,p) = \mathrm{orMaskList}\;(\lambda\, \_ \, x \Rightarrow x_i \wedge x_p)\;(\lambda\, \_ \, x \Rightarrow x)\;0\;\mathrm{obsTable11.toList}$ and
       $m_6(i,p) = \mathrm{orMaskList}\;(\lambda\, \_ \, x \Rightarrow x_i \wedge x_p)\;(\lambda\, \_ \, x \Rightarrow x)\;0\;\mathrm{sep6Obs.toList}$.
       Verify $\forall i \le p,\; (m_6(i,p) \mathbin{\&} \neg m_{64}(i,p)) = 0\#64$. For any $(i,p,q)$ (by swapping $i,p$ if $p < i$): if $(m_{64}(i,p))_q = \mathrm{true}$, `exists_of_getLsbD_orMaskList` gives $r \in \mathrm{Fin}\,64$ with $o_i = o_p = o_q = 1$; if $(m_{64}(i,p))_q = \mathrm{false}$, then $(m_6(i,p))_q = \mathrm{false}$, so no $t \in \mathrm{Fin}\,6$ can have $o_i = o_p = o_q = 1$ on $\mathrm{sep6}\;t$.

3. [s3] [LEMMA] mixed_radix_bounds : For every `rs : List ℕ`:
   `(∀ M : ℕ, rs.prod = 2 ^ M → digitWidth rs = M) ∧ (∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))`.

   **Massive simplification & validity evidence:** Pure natural-number arithmetic on `List ℕ` and `Nat.clog 2`, with zero circuits and zero `decorationObs`. Verified exhaustively on 28 adversarial lists `rs` including empty, `[1]`, `[1, 3, 5, 1]`, `[3, 5]`, `[3, 3, 3, 3]`, and `[3, 5, 2^54]` in `scratch/adversarial_check.py`.

   **Complete Bedrock Proof:**
   - **Part 1 (`rs.prod = 2 ^ M → digitWidth rs = M`):** Induct on `rs` generalizing `M`.
     - Base `rs = []`: $1 = 2^M \implies M = 0 = \mathrm{digitWidth}\;[]$.
     - Step `r :: rs`: $r \cdot rs.\mathrm{prod} = 2^M$. By `Nat.dvd_prime_pow Nat.prime_two`, $r = 2^a$ and $rs.\mathrm{prod} = 2^b$ with $2^{a+b} = 2^M$, hence $a + b = M$. Then $\mathrm{digitWidth}(r :: rs) = \mathrm{Nat.clog}\;2\;(2^a) + \mathrm{digitWidth}\;rs = a + b = M$ by `Nat.clog_pow` and the IH.
   - **Part 2 (Support bound on `trueBits rs g`):**
     - First prove by induction on $c \in \mathbb{N}$ that for any $d \in \mathbb{N}$, $2^{|\{i < c \mid d.\mathrm{testBit}\;i\}|} \le (d \bmod 2^c) + 1$: peeling bit $c$, if bit $c$ is $0$ the exponent is unchanged and $(d \bmod 2^c) \le (d \bmod 2^{c+1})$; if bit $c$ is $1$, $d \bmod 2^{c+1} = (d \bmod 2^c) + 2^c$, so $2^{k+1} = 2^k + 2^k \le ((d \bmod 2^c) + 1) + 2^c = (d \bmod 2^{c+1}) + 1$ since $2^k \le 2^c$.
     - Deduce for any $d < r$ with $c = \mathrm{Nat.clog}\;2\;r$ and $k = |\{i < c \mid d.\mathrm{testBit}\;i\}|$: $2^k \le (d \bmod 2^c) + 1 \le d + 1 \le r$; and if $k < c = \mathrm{Nat.clog}\;2\;r$, then $2^k < r$ directly from `Nat.lt_clog_iff_pow_lt Nat.one_lt_two`.
     - Induct on `rs`:
       - Base `rs = []`: `digitWidth [] = 0`, `trueBits [] g = ∅`, $2^0 = 1 \le 1$, and $0 < 0$ is vacuous.
       - Step `r :: rs`: $g.\mathrm{val} < r \cdot rs.\mathrm{prod}$ forces $0 < rs.\mathrm{prod}$, $d := g.\mathrm{val} / rs.\mathrm{prod} < r$, and $0 < r$. By `digitBits_cons_castAdd` and `digitBits_cons_natAdd` (`Unranker.lean:625–633`), $|\mathrm{trueBits}(r :: rs, g)| = k_{\mathrm{head}} + k_{\mathrm{tail}}$ where $k_{\mathrm{head}} = |\{i < \mathrm{clog}\;2\;r \mid d.\mathrm{testBit}\;i\}|$ and $k_{\mathrm{tail}} = |\mathrm{trueBits}(rs, \mathrm{Fin.modNat}\;g)|$. Thus $2^{k_{\mathrm{head}} + k_{\mathrm{tail}}} = 2^{k_{\mathrm{head}}} \cdot 2^{k_{\mathrm{tail}}} \le r \cdot rs.\mathrm{prod}$. If $k_{\mathrm{head}} + k_{\mathrm{tail}} < \mathrm{clog}\;2\;r + \mathrm{digitWidth}\;rs$, then either $k_{\mathrm{head}} < \mathrm{clog}\;2\;r$ (giving $2^{k_{\mathrm{head}}} < r$ and $2^{k_{\mathrm{tail}}} \le rs.\mathrm{prod}$ with $0 < rs.\mathrm{prod}$) or $k_{\mathrm{tail}} < \mathrm{digitWidth}\;rs$ (giving $2^{k_{\mathrm{tail}}} < rs.\mathrm{prod}$ by IH and $2^{k_{\mathrm{head}}} \le r$ with $0 < r$); in either case the product is strictly $< r \cdot rs.\mathrm{prod}$.
   - **Immediate corollaries used downstream in `[s6]` and `[s7]`:**
     - *All-ones forcing ($+1$):* If $|J| = M$ and $rs.\mathrm{prod} \le 2^{M+1}$, then either $\mathrm{digitWidth}\;rs \le M + 1$, or for every $g$ setting all bits of $J$ to `true`, every bit $e \notin J$ is `false` (else $J \cup \{e\} \subseteq \mathrm{trueBits}$ has size $\ge M + 1$; size $\ge M + 2$ gives $2^{M+2} \le rs.\mathrm{prod} \le 2^{M+1}$, and size $= M + 1 < M + 2 \le D$ gives strict $2^{M+1} < rs.\mathrm{prod} \le 2^{M+1}$).
     - *All-ones forcing ($+2$):* If $|J| = M$ and $rs.\mathrm{prod} \le 2^{M+2}$, then either $\mathrm{digitWidth}\;rs \le M + 2$, or for every $g$ setting all bits of $J$ to `true`, no two distinct bits $e_1, e_2 \notin J$ can both be `true` (else $J \cup \{e_1, e_2\} \subseteq \mathrm{trueBits}$ has size $\ge M + 2$; size $\ge M + 3$ gives $2^{M+3} \le 2^{M+2}$, and size $= M + 2 < M + 3 \le D$ gives strict $2^{M+2} < rs.\mathrm{prod} \le 2^{M+2}$).

4. [s4] [LEMMA] circuit_basic_and_obs_lt_five : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `c.size ≤ 3`, and `CircuitInverts obs rs c`, then:
   `Function.Injective c.outputs ∧ (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧ 2 ^ (S_guess c).card ≤ rs.prod ∧ (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧ (S_mix c).card ≤ (G_mix c).card ∧ S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64))`.

   **Massive simplification & validity evidence:** Completely ignores `rs.prod ≤ 2 ^ 58`, mixed-radix forcing, and mixed gates; establishes only basic circuit invariants and rules out $\le 3$-gate obs-only cones computing a high seed bit $w_k$ ($k \ge 5$). Exhaustively validated against all 244 distinct 4-variable truth tables computable by $\le 3$ GF(2) gates in `scratch/adversarial_check.py` (0 uncovered tables).

   **Complete Bedrock Proof:**
   - **Basic invariants (`hinj`, `hne`, `hcap`, `hsum`, `hmixle`):** Identical to `circuitInverts_basic`, `output_classes_card`, `S_mix_card_le` in `Example_1_0.lean` (lines 2048–2284):
     - *Injectivity:* If $c.\mathrm{outputs}\;k_1 = c.\mathrm{outputs}\;k_2$ with $k_1 \neq k_2$, evaluating the inverting witness $W$ at $w = 2^{k_1}$ gives $1 = w_{k_1} = w_{k_2} = 0$.
     - *Nonempty support:* Empty support makes wire trace constant (`Program.trace_congr`), contradicting $w_k(0) = 0 \neq 1 = w_k(\mathrm{allOnes})$. Hence $S_{\mathrm{obs}}, S_{\mathrm{guess}}, S_{\mathrm{mix}}$ partition $\mathrm{Fin}\,64$, giving $|S_{\mathrm{obs}}| + |S_{\mathrm{guess}}| + |S_{\mathrm{mix}}| = 64$.
     - *Guess capacity:* Define $\Psi : \mathrm{Fin}\;rs.\mathrm{prod} \to (S_{\mathrm{guess}} \to \mathrm{Bool})$ by evaluating $c.\mathrm{outputs}\;k$ at `inputWires rs 0#64 g`. Since $k \in S_{\mathrm{guess}}$ uses no obs wire, $\Psi(W.\mathrm{guess}\;w)\;k = w_k$ (`Program.trace_congr`). Given any $f : S_{\mathrm{guess}} \to \mathrm{Bool}$, $w = \mathrm{BitVec.ofFnLE}(\lambda k \Rightarrow \text{if }k \in S_{\mathrm{guess}}\text{ then }f\;k\text{ else }0)$ satisfies $\Psi(W.\mathrm{guess}\;w) = f$. By `Fintype.card_le_of_surjective`, $2^{|S_{\mathrm{guess}}|} \le rs.\mathrm{prod}$.
     - *$|S_{\mathrm{mix}}| \le |G_{\mathrm{mix}}|$:* No input wire can use both obs and guess, so $c.\mathrm{outputs}$ maps $S_{\mathrm{mix}}$ injectively into $\mathrm{Wire.gate}\;''\;G_{\mathrm{mix}}$ (`Finset.card_le_card_of_injOn`).
   - **Eliminating high obs-only outputs (`S_obs c ⊆ {0, 1, 2, 3, 4}`):**
     Suppose $k \in S_{\mathrm{obs}}\;c$ with $5 \le k$. Let $W$ be the inverting witness.
     - *Direct input wire* ($c.\mathrm{outputs}\;k = \mathrm{Wire.input}\;(\mathrm{castAdd}\;i)$): Then $\forall w,\;(\mathrm{obs}\;w)_i = w_k$. Pick any $j \neq i$ and apply `pair_pattern_lo i j true true` to get $r < 32$ with $(\mathrm{obs}(\mathrm{ofNat}\;r))_i = 1$, while $(\mathrm{ofNat}\;r)_k = 0$ (since $k \ge 5$), contradiction.
     - *Obs-only gate* ($c.\mathrm{outputs}\;k = \mathrm{Wire.gate}\;r$ with $r \in G_{\mathrm{obs}}\;c$):
       Define the 5-clause semantic predicate $\mathrm{ObsCone3Shape}\;\mathrm{obs}\;(f : \mathrm{u64} \to \mathrm{Bool})$:
       1. **(Affine $\le 4$)** $\exists (L : \mathrm{List}\;(\mathrm{Fin}\,64))\;(b : \mathrm{Bool}),\; |L| \le 4 \wedge \forall w,\; f(w) = (\bigoplus_{i \in L} (\mathrm{obs}\;w)_i) \oplus b$.
       2. **(Zero when $o_a = 0$)** $\exists a : \mathrm{Fin}\,64,\; \forall w,\; (\mathrm{obs}\;w)_a = 0 \to f(w) = 0$.
       3. **(Zero when $o_a = o_b$)** $\exists a, b : \mathrm{Fin}\,64,\; \forall w,\; (\mathrm{obs}\;w)_a = (\mathrm{obs}\;w)_b \to f(w) = 0$.
       4. **(Restricted affine when $o_a = 0$)** $\exists (a : \mathrm{Fin}\,64)\;(L : \mathrm{List}\;(\mathrm{Fin}\,64))\;(b : \mathrm{Bool}),\; (|L| \le 1 \vee (|L| = 2 \wedge b = \mathrm{false})) \wedge \forall w,\; (\mathrm{obs}\;w)_a = 0 \to f(w) = (\bigoplus_{i \in L} (\mathrm{obs}\;w)_i) \oplus b$.
       5. **(Zero when $o_a = 0 \wedge o_c = 0$)** $\exists a, c : \mathrm{Fin}\,64,\; \forall w,\; (\mathrm{obs}\;w)_a = 0 \to (\mathrm{obs}\;w)_c = 0 \to f(w) = 0$.

       *Step 4A (Structural classification — any guess-free gate $r$ in a circuit of size $\le 3$ has `ObsCone3Shape obs (fun w => W.tr w (.gate r))`):*
       Note every gate strictly before $r$ in the support cone of $r$ is also guess-free (in $G_{\mathrm{const}} \cup G_{\mathrm{obs}}$), and since $r < c.\mathrm{size} \le 3$, there are $0, 1,$ or $2$ earlier guess-free gates. Let $g(w) := W.\mathrm{tr}\;w\;(\mathrm{Wire.gate}\;\cdot)$.
       - **0 earlier guess-free gates:** $r$ reads only obs inputs (or is `const b`), so $g_r$ is `const b` (Clause 1, $|L|=0$), $o_p \oplus o_q$ (Clause 1, $|L|=2$), or $o_p \wedge o_q$ (Clause 2, $a = p$).
       - **1 earlier guess-free gate $g_0$:** $g_0$ is `const b₀`, $o_p \oplus o_q$, or $o_p \wedge o_q$. Gate $r$ is `const`, `and`, or `xor` of $u, v \in \{o_i, g_0\}$:
         - `const`: Clause 1.
         - `and`: if $u$ or $v$ is $o_i$ $\Rightarrow$ Clause 2; else $u = v = g_0$, so $g_r = g_0$ (Clause 1 or 2).
         - `xor`: if $g_0$ is affine $\le 2$, $g_r$ is affine $\le 3$ (Clause 1); if $g_0 = o_p \wedge o_q$, then $o_i \oplus o_j$ is Clause 1, $g_0 \oplus g_0 = 0$ is Clause 1, and $(o_p \wedge o_q) \oplus o_l$ is Clause 4 ($a = p, L = [l], b = 0$).
       - **2 earlier guess-free gates $g_0 < g_1$ (hence $r = 2$, $g_0 = 0$, $g_1 = 1$):**
         First, $g_0$ is `const b₀`, $o_p \oplus o_q$, or $o_p \wedge o_q$. Second, $g_1$ is one of:
         - (P1) affine of length $\le 3$ (specifically: if $g_0$ is `const b₀`, length $\le 2$; if $g_0 = o_p \oplus o_q$, either length $\le 2$ or $g_1 = g_0 \oplus o_l$; if $g_0 = o_p \wedge o_q$, length $\le 2$ because $g_1$ could not read $g_0$);
         - (P2) zero when $o_a = 0$ (from $g_1 = o_a \wedge v_1$, $v_1 \wedge o_a$, or $g_1 = g_0 \wedge g_0$ with $g_0 = o_p \wedge o_q$);
         - (P4) $g_1 = (o_p \wedge o_q) \oplus o_l$ (with $g_0 = o_p \wedge o_q$).
         Now classify $g_2 = \mathrm{op}_2(u_2, v_2)$ with $u_2, v_2 \in \{o_i, g_0, g_1\}$:
         - `const`: Clause 1.
         - `and`: if $u_2$ or $v_2$ is $o_i$ $\Rightarrow$ Clause 2; if $u_2$ or $v_2$ is $g_0$, then $g_0 = o_p \wedge o_q \Rightarrow$ Clause 2, $g_0 = o_p \oplus o_q \Rightarrow$ Clause 3, $g_0 = \mathrm{const}\;0 \Rightarrow$ Clause 1, $g_0 = \mathrm{const}\;1 \Rightarrow g_2$ equals the other arg $\in \{o_i, g_0, g_1\}$ (Clause 1, 2, or 4); else $u_2 = v_2 = g_1$, so $g_2 = g_1$ (Clause 1, 2, or 4).
         - `xor`: if $u_2 = v_2 \Rightarrow 0$ (Clause 1); if $\{u_2, v_2\} \subseteq \{o_i, g_0\} \Rightarrow$ 1-earlier-gate case (Clause 1 or 4). Otherwise WLOG $u_2 = g_1$ and $v_2 \in \{o_m, g_0\}$:
           - If $g_1$ is (P1):
             - $v_2 = o_m$: length $\le 3 + 1 = 4 \Rightarrow$ Clause 1.
             - $v_2 = g_0$ with $g_0 = \mathrm{const}\;b_0$: length $\le 2 \Rightarrow$ Clause 1.
             - $v_2 = g_0$ with $g_0 = o_p \oplus o_q$: if $g_1 = g_0 \oplus o_l$, then $g_1 \oplus g_0 = o_l$ (length $1 \Rightarrow$ Clause 1); if $g_1$ has length $\le 2$, then $g_1 \oplus g_0$ has length $\le 4 \Rightarrow$ Clause 1.
             - $v_2 = g_0 = o_p \wedge o_q$: $g_1$ has length $\le 2$, and note $g_1$ has $b = \mathrm{true}$ only if $g_1 = \mathrm{const}\;1$ (length $0$), because $g_0 = o_p \wedge o_q$ is not a constant gate so $g_1$ cannot XOR a constant with an obs bit! Thus $g_1$ is either `const b₁` ($|L|=0$) or $o_c \oplus o_d$ ($|L|=2, b = 0$). When $o_p = 0$, $g_2 = g_1$, giving Clause 4!
           - If $g_1$ is (P2) (zero when $o_a = 0$):
             - $v_2 = o_m$: when $o_a = 0$, $g_2 = o_m \Rightarrow$ Clause 4 ($L = [m], b = 0$).
             - $v_2 = g_0$: if $g_0 = \mathrm{const}\;b_0$ or $o_p \oplus o_q$, when $o_a = 0$, $g_2 = g_0 \Rightarrow$ Clause 4 (either $|L|=0, b=b_0$ or $|L|=2, b=0$); if $g_0 = o_p \wedge o_q$, when $o_a = 0 \wedge o_p = 0$, $g_2 = 0 \Rightarrow$ Clause 5!
           - If $g_1$ is (P4) ($g_1 = (o_p \wedge o_q) \oplus o_l$, $g_0 = o_p \wedge o_q$):
             - $v_2 = o_m$: when $o_p = 0$, $g_2 = o_l \oplus o_m \Rightarrow$ Clause 4 ($L = [l, m], b = 0$).
             - $v_2 = g_0$: $g_2 = ((o_p \wedge o_q) \oplus o_l) \oplus (o_p \wedge o_q) = o_l \Rightarrow$ Clause 1.

       *Step 4B (Refuting `ObsCone3Shape obs (fun w => w.getLsbD k)` for $5 \le k$):*
       - **Clause 1:** Let $m = \mathrm{obsMask}\;L$ (Hamming weight $\le |L| \le 4$). On `seed64 r`, $(\bigoplus_{i \in L} o_i) \oplus b = w_k = [32 \le r]$, so $\langle m, \mathrm{obs}(\mathrm{seed64}\;r)\rangle \oplus b \oplus (1 \wedge [32 \le r]) = 0$. Weight is $\mathrm{wt}(m) + b + 1 \le 4 + 1 + 1 = 6$, so `lin_indep` forces $\chi = \mathrm{false}$, contradicting $\chi = \mathrm{true}$.
       - **Clause 2:** Pick any $j \neq a$ and apply `pair_pattern_hi a j false false` to obtain $r \in \mathrm{Fin}\,32$ with $w = \mathrm{seed64}(32 + r)$ having $w_k = 1$ (since $k \ge 5$) and $o_a(w) = 0 \implies f(w) = 0 \neq 1$.
       - **Clause 3:** If $a = b$, pick $w = \mathrm{seed64}(32)$ ($w_k = 1, o_a = o_b \implies f = 0$). If $a \neq b$, apply `pair_pattern_hi a b false false` to obtain $w = \mathrm{seed64}(32 + r)$ with $o_a = o_b = 0 \implies f = 0 \neq 1 = w_k$.
       - **Clause 4:** Case-split on $L$:
         - $L = []$, $b = 0$: identical to Clause 2.
         - $L = []$, $b = 1$: pick any $j \neq a$, apply `pair_pattern_lo a j false false` to get $w = \mathrm{ofNat}\;r$ ($r < 32$) with $w_k = 0$ and $o_a = 0 \implies f(w) = 1 \neq 0$.
         - $L = [c]$: apply `pair_not_imp_hi_b b c a` to get $r \in \mathrm{Fin}\,64$ with $o_a(\mathrm{seed64}\;r) = 0$ and $o_c \oplus b \neq [32 \le r] = w_k$.
         - $L = [c, d]$, $b = 0$: apply `triple_not_imp_hi c d a` to get $r \in \mathrm{Fin}\,64$ with $o_a(\mathrm{seed64}\;r) = 0$ and $o_c \oplus o_d \neq [32 \le r] = w_k$.
       - **Clause 5:** If $a = c$, Clause 2; if $a \neq c$, apply `pair_pattern_hi a c false false` to get $w = \mathrm{seed64}(32 + r)$ with $o_a = o_c = 0 \implies f(w) = 0 \neq 1 = w_k$.
       Every case yields `False`, proving $S_{\mathrm{obs}}\;c \subseteq \{0, 1, 2, 3, 4\}$.

5. [s5] [LEMMA] regime_card58_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `digitWidth rs = 58`, `c.size ≤ 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty`, `(S_obs c).card + (S_guess c).card + (S_mix c).card = 64`, `(S_mix c).card ≤ (G_mix c).card`, `S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64))`, and `(S_guess c).card = 58`, then `False`.

   **Massive simplification & validity evidence:** Fixed $D = \mathrm{digitWidth}\;rs = 58 = |S_{\mathrm{guess}}|$ — zero extra guess wires, zero mixed-radix all-ones forcing (`D ≥ 59` cannot occur), and zero concrete seed evaluations. Split cleanly into `R58a` ($|S_{\mathrm{obs}}| = 5, |S_{\mathrm{mix}}| = 1$) and `R58b` ($|S_{\mathrm{obs}}| \in \{3, 4\}, |S_{\mathrm{mix}}| \in \{2, 3\}$). Every algebraic exclusion has been checked against `DecObsProps11` in `scratch/adversarial_check.py`.

   **Complete Bedrock Proof:**
   First establish four short internal helpers from `DecObsProps11`:
   - **(H1) `obs_xor_ne_any_distinct_bits`:** For **any** $i, a, m \in \mathrm{Fin}\,64$ with $a \neq m$, $\neg \forall w,\; o_i(w) = w_a \oplus w_m$.
     *Proof:* (i) $a, m \ge 5$: on $r < 32$, $w_a = w_m = 0 \implies o_i = 0$ on all $0..31$, contradicting `pair_pattern_lo`. (ii) $a < 5, m \ge 5$ (or symmetric): $o_i \oplus o_a = w_m$ by `low5`, so on `seed64`, $\mathrm{obsMask}[i,a] \oplus v_{\mathrm{hi}} = 0$ (weight $\le 3 \le 6$), contradicting `lin_indep` ($\chi = \mathrm{true}$). (iii) $a < 5, m < 5$: $o_i \oplus o_a \oplus o_m = 0$ on `seed64`; since $[i,a,m]$ has length 3, $\mathrm{obsMask}[i,a,m]$ has odd weight ($1$ or $3$), hence is nonzero of weight $\le 3 \le 6$, contradicting `lin_indep`.
   - **(H2) `obs_pair_and_ne_obs`:** For any $p, q, l \in \mathrm{Fin}\,64$ and $a \neq b$ ($a, b \ge 5$), $\neg \forall w,\; (o_p \wedge o_q) \oplus o_l = w_a \oplus w_b$.
     *Proof:* On `seed64`, $w_a \oplus w_b = 0$, so $o_p \wedge o_q = o_l$ on all 64 seeds. If $p = q$: $o_p \oplus o_l = 0$ on `seed64` $\implies p = l$ (by `lin_indep` weight 2), so $0 = (o_p \wedge o_p) \oplus o_p = w_a \oplus w_b$, impossible at $w = 2^a$. If $p \neq q$: if $l = p$, `pair_pattern_lo p q true false` gives $1 \wedge 0 = 1$; if $l = q$, `pair_pattern_lo p q false true` gives $0 \wedge 1 = 1$; if $l \notin \{p, q\}$, `pair_pattern_lo l p true false` gives $0 \wedge o_q = 1$, all contradictions.
   - **(H3) `obs_triple_and_ne_xor_highBits`:** For any $i, p, q \in \mathrm{Fin}\,64$ and distinct $b, m \ge 5$, $\neg \forall w,\; (o_i \wedge o_p \wedge o_q) = w_b \oplus w_m$.
     *Proof:* Apply `triple_and_sep6 i p q`. In the first branch, some $r \in \mathrm{Fin}\,64$ has $(o_i \wedge o_p \wedge o_q)(\mathrm{seed64}\;r) = 1$, contradicting $w_b \oplus w_m = 0$ on `seed64`. In the second branch, since $b \neq m$ and $5 \le b, m < 64$, pick $t \in \mathrm{Fin}\,6$ where $\mathrm{testBit}(b, t) \neq \mathrm{testBit}(m, t)$; at $w = \mathrm{sep6}\;t$, $w_b \oplus w_m = 1$ while $(o_i \wedge o_p \wedge o_q)(w) = 0$, contradiction.
   - **(H4) `guessOnly_zero_on_S_guess`:** Whenever $G_{\mathrm{const}}\;c = \emptyset$ and $|S_{\mathrm{guess}}\;c| = D$: define $\Phi : (\mathrm{Fin}\;D \to \mathrm{Bool}) \to (S_{\mathrm{guess}}\;c \to \mathrm{Bool})$ by $\Phi(x)(k) := c.\mathrm{program.trace}\;\mathrm{gf2Interp}\;(\mathrm{Fin.append}\;(\lambda\_\Rightarrow 0)\;x)\;(c.\mathrm{outputs}\;k)$. As in `circuitInverts_basic`, $\Phi$ is surjective (given $f$, set $w = \mathrm{ofFnLE}(f\text{ on }S_{\mathrm{guess}}, 0\text{ outside})$ so $\Phi(W.\mathrm{digit}\;w) = f$). Since $|\mathrm{Fin}\;D \to \mathrm{Bool}| = 2^D = 2^{|S_{\mathrm{guess}}|} = |S_{\mathrm{guess}} \to \mathrm{Bool}|$, $\Phi$ is injective (if $\Phi(x_1) = \Phi(x_2)$ for $x_1 \neq x_2$, then $\Phi$ maps $\mathrm{univ.erase}\;x_1$ surjectively onto $\mathrm{univ}$, contradiction by `Finset.card_image_le`). Because $G_{\mathrm{const}} = \emptyset$, every gate is binary `and`/`xor`, so by strong induction on gate index every wire evaluates to `false` on the all-zeros input; thus $\Phi(0) = 0$. By injectivity, if $\forall k \in S_{\mathrm{guess}},\; w_k = 0$, then $W.\mathrm{digit}\;w = 0$ and every wire $v$ with $\neg\mathrm{wireUsesObs}\;c\;v$ satisfies $W.\mathrm{tr}\;w\;v = 0$.

   Since $|S_{\mathrm{obs}}| + |S_{\mathrm{mix}}| = 6$, $|S_{\mathrm{obs}}| \le 5$, and $|S_{\mathrm{mix}}| \le 3$, split into two subregimes:

   - **Subregime R58a ($|S_{\mathrm{obs}}| = 5$, hence $S_{\mathrm{obs}} = \{0,1,2,3,4\}$ and $S_{\mathrm{mix}} = \{b\}$ with $b \ge 5$, and every $m \in S_{\mathrm{guess}}$ has $m \ge 5, m \neq b$):**
     Let $r_{\mathrm{out}} \in G_{\mathrm{mix}}$ satisfy $c.\mathrm{outputs}\;b = \mathrm{Wire.gate}\;r_{\mathrm{out}}$. Since $|G_{\mathrm{mix}}| \ge 1$ and $c.\mathrm{size} \le 3$, we have $|G_{\mathrm{guess}}| \in \{0, 1, 2\}$.
     - **Case R58a.1 ($|G_{\mathrm{guess}}| = 0$):** Every guess input $j \in \mathrm{Fin}\,58$ equals $w_m$ for a unique $m \in S_{\mathrm{guess}}$ (`S_guess_covers_guess_inputs`). Analyze by the gates preceding $r_{\mathrm{out}}$ (at most $2$, each in $G_{\mathrm{const}} \cup G_{\mathrm{obs}} \cup G_{\mathrm{mix}}$):
       - *0 earlier gates (or $r_{\mathrm{out}}$ reads only inputs):* $w_b = \mathrm{boolBin}(o_i, w_m)$: `and` killed at $2^b$; `xor` killed by (H1).
       - *1 earlier gate $g_0$ before $r_{\mathrm{out}}$:*
         - $g_0 \in G_{\mathrm{const}}$: $r_{\mathrm{out}} \in G_{\mathrm{mix}}$ cannot read $g_0$ (empty support leaves only 1 input wire, not mixed), reducing to 0 earlier gates.
         - $g_0 \in G_{\mathrm{obs}}$ ($g_0 = \mathrm{boolBin}(o_p, o_q)$): $r_{\mathrm{out}} = \mathrm{boolBin}(g_0, w_m)$ (`and` killed at $2^b$; `xor` gives $o_p \oplus o_q = w_b \oplus w_m$ killed by `lin_indep` or $o_p \wedge o_q = w_b \oplus w_m$ killed on $0..31$ by `pair_pattern_lo`).
         - $g_0 \in G_{\mathrm{mix}}$ ($g_0 = \mathrm{boolBin}(o_{i_0}, w_{m_0})$): killed verbatim by `gate1_covered_and_impossible` and `gate1_covered_xor_impossible` (all $m, b \ge 5$).
       - *2 earlier gates $g_0 < g_1$ before $r_{\mathrm{out}}$ ($r_{\mathrm{out}} = 2$):*
         1. $g_0, g_1 \in G_{\mathrm{const}}$: $g_2 \in G_{\mathrm{mix}}$ cannot read either, reducing to 0 earlier gates.
         2. One of $\{g_0, g_1\}$ is in $G_{\mathrm{const}}$ ($b_0$), the other is $g_{\mathrm{obs}} \in G_{\mathrm{obs}}$: $g_2$ cannot read the constant (else not mixed), so $g_2 = \mathrm{boolBin}(g_{\mathrm{obs}}, w_m)$. `and` killed at $2^b$; `xor` gives $g_{\mathrm{obs}} = w_b \oplus w_m$. Since $g_{\mathrm{obs}}$ is `boolBin` of $\{o_i, b_0\}$, it equals $o_p \oplus b_0$ (killed on `seed64` since $o_p = b_0$ everywhere contradicts `pair_pattern_lo`/`hi`), $o_p \wedge 0 = 0$ (killed at $2^b$), $o_p \wedge 1 = o_p$ (killed by (H1)), $o_p \oplus o_q$ (`lin_indep`), or $o_p \wedge o_q$ (`pair_pattern_lo`).
         3. One of $\{g_0, g_1\}$ is in $G_{\mathrm{const}}$ ($b_0$), the other is $g_{\mathrm{mix}} \in G_{\mathrm{mix}}$: $g_{\mathrm{mix}}$ cannot read the constant (not mixed), so $g_{\mathrm{mix}} = \mathrm{boolBin}(o_{i_1}, w_{m_1})$. If $g_2$ does not read the constant, 1-earlier-gate case; if $g_2 = \mathrm{boolBin}(b_0, g_{\mathrm{mix}})$, then `and` gives $0$ or $g_{\mathrm{mix}}$ (already killed), `xor` with $b_0 = 0$ gives $g_{\mathrm{mix}}$, and `xor` with $b_0 = 1$ gives $g_{\mathrm{mix}} = \neg w_b$ (if $g_{\mathrm{mix}} = o_{i_1} \wedge w_{m_1}$, test at $w = 0$: $0 = 1$; if $g_{\mathrm{mix}} = o_{i_1} \oplus w_{m_1}$, $o_{i_1} = 1$ on all `seed64`, contradicting `pair_pattern_hi`).
         4. $g_0, g_1 \in G_{\mathrm{obs}}$: $g_2 = \mathrm{boolBin}(g_{\mathrm{obs}}, w_m)$ (`and` killed at $2^b$; `xor` gives $g_{\mathrm{obs}} = w_b \oplus w_m$). Here $g_{\mathrm{obs}}$ has `SmallObsConeShape` with $G_{\mathrm{const}} = \emptyset$:
            - Affine of length $\le 3$ ($b = 0$): on `seed64`, $\mathrm{obsMask}\;L = 0$ by `lin_indep` (weight $\le 3 \le 6$), so $g_{\mathrm{obs}} \equiv 0$, contradicting $w_b \oplus w_m = 1$ at $2^b$.
            - $(o_p \wedge o_q) \oplus o_l = w_b \oplus w_m$: killed by (H2).
            - $o_i \wedge Y = w_b \oplus w_m$ where $Y \in \{o_j, o_p \oplus o_q, o_p \wedge o_q\}$: $Y = o_j$ killed on $0..31$ (`pair_pattern_lo`); $Y = o_p \oplus o_q$ killed by `triple_and_xor_not_zero` if $p \neq q$ (and $0 = 1$ at $2^b$ if $p = q$); $Y = o_p \wedge o_q$ killed by (H3) using `sep6`!
         5. One of $\{g_0, g_1\}$ is $g_{\mathrm{obs}} \in G_{\mathrm{obs}}$ ($= \mathrm{boolBin}(o_p, o_q)$) and the other is $g_{\mathrm{mix}} \in G_{\mathrm{mix}}$ ($= \mathrm{boolBin}\;\mathrm{isXor}_1\;w_{m_1}\;Y_1$ with $Y_1 \in \{o_{i_1}, g_{\mathrm{obs}}\}$):
            - $g_2 = \mathrm{and}$: every wire in $\{o_i, w_m, g_{\mathrm{obs}}\}$ vanishes at $2^b$ or on some $r \in 32..63$ (via `pair_pattern_hi`); $g_2 = g_{\mathrm{mix}} \wedge g_{\mathrm{mix}} = g_{\mathrm{mix}}$ reduces to 1 earlier gate.
            - $g_2 = \mathrm{xor}$: WLOG $g_2 = g_{\mathrm{mix}} \oplus z$ with $z \in \{o_l, w_{m_2}, g_{\mathrm{obs}}\}$ (else reduces to $\le 1$ earlier gate).
              - If $\mathrm{isXor}_1 = \mathrm{false}$ ($g_{\mathrm{mix}} = w_{m_1} \wedge Y_1$): on $0..31$, $w_b = w_{m_1} = 0 \implies z = 0$ on all $0..31$. This kills $z = o_l$ (`pair_pattern_lo`), $z = o_p \wedge o_q$ (`pair_pattern_lo`), $z = o_p \oplus o_q$ (`pair_pattern_lo` if $p \neq q$; if $p = q$, $z = 0$ and test at $2^b$); and $z = w_{m_2}$ is killed at $2^b$ ($0 \oplus 0 = 1$).
              - If $\mathrm{isXor}_1 = \mathrm{true}$ ($g_{\mathrm{mix}} = w_{m_1} \oplus Y_1$): if $z = w_{m_2}$, then $Y_1 = w_b \oplus w_{m_1} \oplus w_{m_2}$, which equals $v_{\mathrm{hi}}$ on `seed64` (whether $m_1 = m_2$ or $m_1 \neq m_2$), contradicting `pair_pattern_lo`/`hi` or `lin_indep`; if $z \in \{o_l, g_{\mathrm{obs}}\}$, then $Y_1 \oplus z = w_b \oplus w_{m_1}$, killed by $2^b$ (if $Y_1 = z$), `lin_indep` (if $o_i \oplus o_l$ or $o_p \oplus o_q \oplus o_l$, odd weight $\le 3$), or (H2) (if $(o_p \wedge o_q) \oplus o_l$).
         6. $g_0, g_1 \in G_{\mathrm{mix}}$ ($g_0 = \mathrm{boolBin}\;\mathrm{isXor}_0\;o_{i_0}\;w_{m_0}$, $g_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;u_1\;v_1$):
            - $g_2 = \mathrm{and}$: every wire in $\{o_i, w_m, g_0\}$ vanishes at $2^b$ (for $w_m$ and $o_{i_0} \wedge w_{m_0}$) or on some $r \in 32..63$ (for $o_i$ and $o_{i_0} \oplus w_{m_0}$, via `pair_pattern_hi`); $g_1 \wedge g_1 = g_1$ reduces to 1 earlier gate.
            - $g_2 = \mathrm{xor}$: WLOG $w_b = g_1 \oplus z$ with $z \in \{o_l, w_n, g_0\}$.
              - $\mathrm{isXor}_1 = \mathrm{true}$ ($w_b = u_1 \oplus v_1 \oplus z$):
                - If $\mathrm{isXor}_0 = \mathrm{true}$: rearranges to $(\text{XOR of }L \text{ obs bits}, |L| \le 3) = \bigoplus_{s \in S} w_s$ with $b \in S \subseteq \{5..63\}$. If $\mathrm{obsMask}\;L = 0$, test at $2^b$ ($0 = 1$); else on `seed64`, $\mathrm{obsMask}\;L \oplus (|S| \bmod 2) v_{\mathrm{hi}} = 0$ (weight $\le 4 \le 6$), contradicting `lin_indep`.
                - If $\mathrm{isXor}_0 = \mathrm{false}$: if 0 or 2 of $\{u_1, v_1, z\}$ equal $g_0$, $g_0$ cancels (killed as above); if 1 or 3 equal $g_0$, then $w_b = (o_{i_0} \wedge w_{m_0}) \oplus x \oplus y$ with $x, y \in \{o_i, w_m\}$. On $0..31$, $x \oplus y = 0$: both $w_m$ fails at $2^b$; one $o_i$, one $w_m$ fails by `pair_pattern_lo`; two $o_i, o_j$ fails by `pair_pattern_lo` if $i \neq j$, or at $2^b$ if $i = j$.
              - $\mathrm{isXor}_1 = \mathrm{false}$ ($w_b = (u_1 \wedge v_1) \oplus z$):
                - If $g_0 = o_{i_0} \wedge w_{m_0}$: both $w_m$ and $g_0$ vanish on $0..31$ and at $2^b$. If $u_1$ or $v_1$ is in $\{w_m, g_0\}$, then $z = 0$ on $0..31$ (kills $z = o_l$) and $z \in \{w_n, g_0\}$ fails at $2^b$. If $u_1 = o_p, v_1 = o_q$: $z = o_l$ killed by `pair_not_imp_hi_b false`; $z = w_n$ killed on $0..31$ (`pair_pattern_lo`); $z = g_0$ forces $o_p \wedge o_q = 0$ on $0..31$ (`pair_pattern_lo`).
                - If $g_0 = o_{i_0} \oplus w_{m_0}$: if $u_1$ or $v_1$ is $w_m$, then $z = 0$ on $0..31$ (kills $z = o_l$ and $z = g_0$) and $z = w_n$ fails at $2^b$. Else $u_1, v_1 \in \{o_i, g_0\}$: $u_1 = v_1 = g_0$ reduces to $\mathrm{isXor}_1 = \mathrm{true}$; $u_1 = o_p, v_1 = o_q$ kills $z = o_l$ (`pair_not_imp_hi_b`), $z = w_n$ (`pair_pattern_lo`), $z = g_0$ by (H2); $u_1 = o_p, v_1 = g_0$ kills $z = o_l$ (`pair_not_imp_hi_b false l p` sets $o_p = 0$ and $o_l \neq [32 \le r]$), $z = w_n$ (on $0..31$, $o_p \wedge o_{i_0} = 0$, contradicting `pair_pattern_lo`), and $z = g_0$ (gives $w_b = \neg o_p \wedge (o_{i_0} \oplus w_{m_0})$, killed on $32..63$ with $o_{i_0} = 1$).
     - **Case R58a.2 ($|G_{\mathrm{guess}}| = 1$, say $G_{\mathrm{guess}} = \{\gamma\}$):**
       - *If $|G_{\mathrm{const}}| = 1$* ($\kappa = \mathrm{const}\;b_0$, so $G_{\mathrm{obs}} = \emptyset$ and $G_{\mathrm{mix}} = \{r_{\mathrm{out}}\}$): $r_{\mathrm{out}}$ cannot read $\kappa$ (else not mixed), so $r_{\mathrm{out}} = \mathrm{boolBin}(o_i, u)$ with $u \in \{\gamma, \text{guess input}\}$.
         - If $\gamma$ is not an output: all 58 guess inputs equal $w_m$ ($m \in S_{\mathrm{guess}}$), and $\gamma$ is either `boolBin(w_m, w_n)` (vanishes at $2^b$ and on $0..31$, killed by `obs_bin_zeroOnLow_ne_highBit`) or `boolBin(b_0, w_m)` (gives $0$, $w_m$, or $\neg w_m$, each impossible for $w_b = \mathrm{boolBin}(o_i, u)$ via $2^b$, `allOnes`, `pair_pattern_lo`/`hi`).
         - If $\gamma$ is output $k_0 \in S_{\mathrm{guess}}$: 57 guess inputs cover $S_{\mathrm{guess}} \setminus \{k_0\}$, leaving one uncovered $j^*$. If $\gamma = \mathrm{boolBin}(p, q)$ (two guess inputs), then as in (H4) clearing $S_{\mathrm{guess}}$ forces $j^* = 0$ and $\gamma = 0$ (since $w = 2^{k_0}$ forces $j^* = 1 \implies \gamma(0,\dots,0,1) = 1$), killed by `obs_bin_zeroOnLow_ne_highBit`. If $\gamma = \mathrm{boolBin}(b_0, j)$, non-constancy forces $j = j^*$ and $j^* = w_{k_0} \oplus c$ for constant $c$, so every $u \in \{\gamma, \text{guess input}\}$ is $w_m \oplus c'$, killing $w_b = \mathrm{boolBin}(o_i, w_m \oplus c')$ (`and` by `pair_pattern_hi`, `xor` on `seed64`).
       - *If $|G_{\mathrm{const}}| = 0$:* (H4) gives that whenever all $S_{\mathrm{guess}}$ bits are $0$, every guess digit and $\gamma$ evaluate to $0$!
         - If $|G_{\mathrm{obs}}| = 0, |G_{\mathrm{mix}}| = 1$: $r_{\mathrm{out}} = \mathrm{boolBin}(o_i, u)$, killed directly by `obs_bin_zeroOnLow_ne_highBit` (test $2^b$ for `and`, `0..31` for `xor`).
         - If $|G_{\mathrm{obs}}| = 1$ ($r_o = \mathrm{boolBin}(o_p, o_q)$), $|G_{\mathrm{mix}}| = 1$: $r_{\mathrm{out}} = \mathrm{boolBin}(Y, u)$ with $Y \in \{o_i, r_o\}$. `and` fails at $2^b$; `xor` forces $Y = 0$ on $0..31$, contradicting `pair_pattern_lo` (or $2^b$ if $Y = o_p \oplus o_p$).
         - If $|G_{\mathrm{obs}}| = 0, |G_{\mathrm{mix}}| = 2$ ($r_0 < r_1$ with $r_1 = r_{\mathrm{out}}$): $r_0 = \mathrm{boolBin}\;\mathrm{isXor}_0\;o_{i_0}\;u_0$. If $\mathrm{isXor}_0 = 0$, $r_0$ also vanishes when $S_{\mathrm{guess}} = 0$, so $r_1$ fails by `obs_bin_zeroOnLow_ne_highBit` or at $2^b$. If $\mathrm{isXor}_0 = 1$, $r_0 = o_{i_0} \oplus u_0$: for $r_1 = \mathrm{and}$, every wire vanishes at $2^b$ or on some $r \in 32..63$ (and $r_0 \wedge r_0 = r_0$ fails by `obs_bin_zeroOnLow_ne_highBit`); for $r_1 = \mathrm{xor}$, $r_0 \oplus u_1 = o_{i_0} \oplus (u_0 \oplus u_1)$ fails by `obs_bin_zeroOnLow_ne_highBit`, and $r_0 \oplus o_l = (o_{i_0} \oplus o_l) \oplus u_0$ forces $o_{i_0} = o_l$ on $0..31$ (fails by `pair_pattern_lo` if $i_0 \neq l$, or at $2^b$ if $i_0 = l$).
     - **Case R58a.3 ($|G_{\mathrm{guess}}| = 2$):** Forces $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$ and $|G_{\mathrm{mix}}| = 1$. By (H4), clearing $S_{\mathrm{guess}}$ clears every guess digit and both guess-only gates $\gamma_0, \gamma_1$. Then $r_{\mathrm{out}} = \mathrm{boolBin}(o_i, u)$ is killed immediately by `obs_bin_zeroOnLow_ne_highBit`.

   - **Subregime R58b ($|S_{\mathrm{obs}}| \in \{3, 4\}$, $|S_{\mathrm{mix}}| = 6 - |S_{\mathrm{obs}}| \in \{2, 3\}$, hence $|G_{\mathrm{mix}}| \ge 2$ and $|G_{\mathrm{guess}}| \in \{0, 1\}$):**
     - **Case R58b.1 ($|G_{\mathrm{guess}}| = 1$):** Forces $|S_{\mathrm{obs}}| = 4$, $|S_{\mathrm{mix}}| = 2$, $|G_{\mathrm{mix}}| = 2$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$, and both mixed gates $r_0 < r_1$ are outputs $a, b$. Let $u$ be the unique element of $\{0,1,2,3,4\} \setminus S_{\mathrm{obs}}$. Apply (H4): whenever all $S_{\mathrm{guess}}$ bits are $0$, every guess input and $\gamma$ are $0$.
       - If $u \notin S_{\mathrm{guess}}$ (so all $S_{\mathrm{guess}}$ bits are $\ge 5$): if $a \ge 5$, $r_0 = \mathrm{boolBin}(o_i, v)$ fails by `obs_bin_zeroOnLow_ne_highBit`; if $a = u < 5$, then $b \ge 5$ and $r_0 = w_u = o_u$, so $r_1$ combines wires from $\{o_i, r_0 = o_u, v\}$ (`boolBin(o_i/o_u, v)` fails by `obs_bin_zeroOnLow_ne_highBit`; `boolBin(o_u, o_i)` fails by `pair_pattern_hi` / `lin_indep`; `boolBin(o_u, o_u)` fails by `pair_pattern_lo`).
       - If $u \in S_{\mathrm{guess}}$ (so $a, b \ge 5$): $r_0 = \mathrm{boolBin}(o_i, v)$ outputs $w_a$. `and` fails at $w = 2^a$ (all $S_{\mathrm{guess}}$ bits including $u$ are $0$, so $v(2^a) = 0 \neq 1$). For `xor` ($w_a = o_i \oplus v$): if $i = u$, test at $w = 2^a$ ($o_u(2^a) = w_u(2^a) = 0, v(2^a) = 0$, giving $1 = 0$); if $i \neq u$, apply `pair_pattern_lo u i false true` to get $r < 32$ with $w_u = o_u = 0$ (hence all $S_{\mathrm{guess}}$ bits are $0$, so $v = 0$), $w_a = 0$, and $o_i = 1$, giving $0 = 1$.
     - **Case R58b.2 ($|G_{\mathrm{guess}}| = 0$):** Every guess input $j \in \mathrm{Fin}\,58$ equals $w_m$ for a unique $m \in S_{\mathrm{guess}}$. Let $r_0 = \min G_{\mathrm{mix}}$.
       - *If $r_0$ is an output $a$:* `earliestMixGate_shape_noGuessGate` writes $w_a = \mathrm{boolBin}\;\mathrm{isXor}\;w_m\;Y$ ($m \in S_{\mathrm{guess}}, m \neq a$) with $Y = o_i$ or $Y = \mathrm{gate}\;r'$ ($r' \in G_{\mathrm{obs}}$). `and` fails at $2^a$. For `xor`:
         - If $Y = o_i$: killed for **all** $a \neq m$ (even $a, m < 5$!) by (H1).
         - If $Y = \mathrm{gate}\;r'$ ($r' \in G_{\mathrm{obs}}$): $|G_{\mathrm{obs}}| \ge 1 \implies |G_{\mathrm{mix}}| \le 2 \implies |S_{\mathrm{mix}}| \le 2 \implies |S_{\mathrm{obs}}| = 4$, so at most ONE bit outside $S_{\mathrm{obs}}$ is $< 5$, forcing $a \ge 5 \vee m \ge 5$! Also $G_{\mathrm{const}} = \emptyset$ and $|G_{\mathrm{obs}}| = 1$, so $r' = \mathrm{boolBin}\;\mathrm{isXor}'\;o_p\;o_q = w_a \oplus w_m$:
           - `isXor' = true`: if both $a, m \ge 5$, `lin_indep` forces $p = q$ (contradicting $2^a$); if exactly one (say $l$) is $< 5$ and the other ($h$) is $\ge 5$, $o_p \oplus o_q \oplus o_l \oplus v_{\mathrm{hi}} = 0$ on `seed64` (weight $\le 4 \le 6$), contradicting `lin_indep` ($\chi = 1$).
           - `isXor' = false`: if both $a, m \ge 5$, `pair_pattern_lo` contradicts $o_p \wedge o_q = 0$ on $0..31$; if $l < 5, h \ge 5$, `pair_not_imp_hi_b false l p` gives $r$ with $o_p = 0$ and $o_l \oplus [32 \le r] = 1$, contradicting $0 \wedge o_q = 1$.
       - *If $r_0$ is NOT an output:* `S_mix_card_add_unused_le` forces $|S_{\mathrm{obs}}| = 4$, $|S_{\mathrm{mix}}| = 2$, $|G_{\mathrm{mix}}| = 3$, $c.\mathrm{size} = 3$, $G_{\mathrm{mix}} = \mathrm{univ}$, $r_0 = 0$, and **both** $r_1 = 1$ (output $a$) and $r_2 = 2$ (output $b$) are outputs! Write $r_0 = \mathrm{boolBin}\;\mathrm{isXor}_0\;o_{i_0}\;w_{m_0}$. At most one of $\{a, b\} \cup S_{\mathrm{guess}}$ is $< 5$.
         Analyze $r_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;d\;d'$ ($d, d' \in \{o_i, w_m, r_0\}$) outputting $w_a$:
         - `isXor_1 = false` (`and`): $d = w_m$ fails at $2^a$; $d = d' = r_0$ fails at $2^a$ (if `and`) or by (H1) (if `xor`); $d = o_i$ with $a \ge 5$ fails by `pair_pattern_hi`; $d = o_i$ with $a < 5$ forces $d' = r_0$ and $m_0 \ge 5$: if $r_0 = o_{i_0} \wedge w_{m_0}$, test at $2^a$; if $r_0 = o_{i_0} \oplus w_{m_0}$, then $o_a = o_i \wedge o_{i_0}$ on $0..31$ and $o_a = o_i \wedge \neg o_{i_0}$ on $32..63$ (if $i = i_0$, $o_a = 0$ on $32..63$, contradicting `pair_pattern_hi`; if $i \neq i_0$, `pair_pattern_lo` on $(i, i_0)$ if $a = i$ or on $(a, i)$ if $a \neq i$ kills $o_a \le o_i \wedge o_{i_0}$).
         - `isXor_1 = true` (`xor`): $r_0 \oplus r_0 = 0$ fails; $o_i \oplus w_{m'}$ fails by (H1); $r_0 \oplus o_{i'}$ with `isXor_0 = true` gives $o_{i_0} \oplus o_{i'} = w_a \oplus w_{m_0}$ (at least one $\ge 5$, killed by `lin_indep` as above); $r_0 \oplus o_{i'}$ with `isXor_0 = false` gives $w_a = (o_{i_0} \wedge w_{m_0}) \oplus o_{i'}$ (if $a, m_0 \ge 5$: $o_{i'} = 0$ on $0..31$; if $a \ge 5, m_0 < 5$: $w_a = (o_{i_0} \wedge o_{m_0}) \oplus o_{i'}$, killed by `pair_not_imp_hi_b false i' i_0`; if $a < 5, m_0 \ge 5$: on $0..31$, $o_a = o_{i'}$, so `pair_pattern_lo` forces $i' = a$, leaving $o_{i_0} \wedge w_{m_0} = 0$, contradicted on $32..63$ with $o_{i_0} = 1$); $r_0 \oplus w_{m'}$ with `isXor_0 = false` fails at $2^a$; finally $r_0 \oplus w_{m'}$ with `isXor_0 = true` gives $o_{i_0} = w_a \oplus w_{m_0} \oplus w_{m'}$:
           - If $m_0 \neq m'$: either all three $\ge 5$ ($o_{i_0} = v_{\mathrm{hi}}$ on `seed64`, `lin_indep`), or one $l < 5$ and two $h_1 \neq h_2 \ge 5$ ($o_{i_0} = o_l$ on `seed64` $\implies i_0 = l$ by `lin_indep` $\implies w_{h_1} = w_{h_2}$ everywhere, fails at $2^{h_1}$).
           - If $m_0 = m'$: $o_{i_0} = w_a$. If $a \ge 5$, fails on $0..31$; if $a < 5$ and $i_0 \neq a$, $o_{i_0} = o_a$ fails by `lin_indep`. In the **sole surviving exception** ($a < 5$, $i_0 = a$, $m_0 = m'$), we have $r_1 = w_a = o_a$ AND $b \ge 5$ AND every $m \in S_{\mathrm{guess}}$ has $m \ge 5$! Then $r_2$ (outputting $w_b$, $b \ge 5$) reads wires from $\{o_i, w_m\;(m \ge 5), r_0 = o_a \oplus w_{m_0}, r_1 = o_a\}$, where $r_1$ evaluates identically to the observation input $o_a$, so `gate1_covered_and_impossible` and `gate1_covered_xor_impossible` (all bits $\ge 5$) immediately refute $r_2 = w_b$!

6. [s6] [LEMMA] [CRUX] regime_card57_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `rs.prod ≤ 2 ^ 58`, `∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod)`, `c.size ≤ 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty`, `(S_obs c).card + (S_guess c).card + (S_mix c).card = 64`, `(S_mix c).card ≤ (G_mix c).card`, `S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64))`, and `(S_guess c).card = 57`, then `False`.

   **Massive simplification & validity evidence:** Strictly smaller than the root goal — fixes $|S_{\mathrm{guess}}| = 57$, assumes the empirical certificate `DecObsProps11`, the mixed-radix support bound `hsupp`, and `S_obs c ⊆ {0..4}` as hypotheses (zero concrete seed evaluation, zero mixed-radix induction, zero 3-gate obs-only analysis). Marked `[CRUX]` because it carries the richest case split (`R57a` + 4 gate configurations of `R57b`), and its own child planner can cleanly decompose those subregimes in parallel if desired. Every subcase has been adversarially checked below and in `scratch/adversarial_check.py`.

   **Complete Bedrock Proof:**
   First record the **Unified Linear/AND Exclusion (`unified_final_gate_impossible`)** used across both `[s6]` and `[s7]`:
   *Suppose $b \ge 5$ and a family of wires $\mathcal{W}$ contains only wires whose trace along $W$ has the form $(\bigoplus_{s \in A} w_s) \oplus (\bigoplus_{i \in L} o_i)$ where $A \subseteq \{5..63\} \setminus \{b\}$ and $|L| \le 1$. Then no binary gate $\mathrm{boolBin}(u, v)$ with $u, v \in \mathcal{W}$ can compute $w_b$ for all $w : \mathrm{u64}$.*
   *Proof:*
   - For `and`: every $u \in \mathcal{W}$ vanishes on some seed where $w_b = 1$: if $L = []$, test at $w = 2^b$ ($A \not\ni b \implies u(2^b) = 0$); if $L = [i]$, on $r \in 32..63$, $\bigoplus_{s \in A} w_s$ is the constant $|A| \bmod 2$, and by `pair_pattern_hi` $o_i$ takes both $0$ and $1$ on $32..63$, so some upper seed makes $u = 0$ while $w_b = 1$.
   - For `xor`: $w_b = u \oplus v$ rearranges to $\bigoplus_{i \in L'} o_i = \bigoplus_{s \in S} w_s$ with $|L'| \le 2$ and $b \in S \subseteq \{5..63\}$. If $\mathrm{obsMask}\;L' = 0$, test at $w = 2^b$ ($0 = 1$); if $\mathrm{obsMask}\;L' \neq 0$, on `seed64` we get $\mathrm{obsMask}\;L' \oplus (|S| \bmod 2) v_{\mathrm{hi}} = 0$ (weight $\le 2 + 1 = 3 \le 6$), contradicting `lin_indep`. $\square$

   Also record the **Pigeonhole Injection (`pigeonhole_58_plus_1`)** used in both `[s6]` and `[s7]`:
   *Suppose $P : \mathrm{u64} \to (\mathrm{Fin}\,58 \to \mathrm{Bool})$ and $q : \mathrm{u64} \to \mathrm{Bool}$ both factor through $W.\mathrm{guess} : \mathrm{u64} \to \mathrm{Fin}\;rs.\mathrm{prod}$ (i.e. $P(w) = \hat P(W.\mathrm{guess}\;w)$ and $q(w) = \hat q(W.\mathrm{guess}\;w)$), $P$ is surjective onto $\mathrm{Fin}\,58 \to \mathrm{Bool}$, and there exist $w_0, w_1 : \mathrm{u64}$ with $P(w_0) = P(w_1) = 0$ and $q(w_0) = 0 \neq 1 = q(w_1)$. Then $rs.\mathrm{prod} \ge 2^{58} + 1$ (contradicting $rs.\mathrm{prod} \le 2^{58}$).*
   *Proof:* Define $\Phi : \mathrm{Option}\;(\mathrm{Fin}\,58 \to \mathrm{Bool}) \to \mathrm{Fin}\;rs.\mathrm{prod}$ by $\Phi(\mathrm{none}) := W.\mathrm{guess}\;w_1$, $\Phi(\mathrm{some}\;0) := W.\mathrm{guess}\;w_0$, and $\Phi(\mathrm{some}\;y) := W.\mathrm{guess}\;(\text{preimage of }y\text{ under }P)$ for $y \neq 0$. Then $(\hat P, \hat q) \circ \Phi$ is injective (since $\mathrm{none} \mapsto (0, 1)$, $\mathrm{some}\;0 \mapsto (0, 0)$, and $\mathrm{some}\;y \mapsto (y, \cdot)$ with $y \neq 0$), so $\Phi$ is injective, giving $2^{58} + 1 = |\mathrm{Option}\;(\mathrm{Fin}\,58 \to \mathrm{Bool})| \le rs.\mathrm{prod}$ by `Finset.card_le_card_of_injOn`. $\square$

   Now since $|S_{\mathrm{obs}}| + |S_{\mathrm{mix}}| = 7$, $|S_{\mathrm{obs}}| \le 5$, and $|S_{\mathrm{mix}}| \le 3$, split into two subregimes:

   - **Subregime R57a ($|S_{\mathrm{obs}}| = 4$, $|S_{\mathrm{mix}}| = 3$, hence $c.\mathrm{size} = 3$, $G_{\mathrm{mix}} = \mathrm{univ}$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = G_{\mathrm{guess}} = \emptyset$):**
     Let $J = \mathrm{guessInIndices}\;c$, so $|J| = 57$ and every $j \in J$ equals $w_m$ for a unique $m \in S_{\mathrm{guess}}$. Let $a, b, c_{\mathrm{out}}$ be the outputs of gates $r_0 = 0, r_1 = 1, r_2 = 2$. Let $u$ be the unique element of $\{0,1,2,3,4\} \setminus S_{\mathrm{obs}}$.
     - *Case $u \in S_{\mathrm{guess}}$* (so $a, b, c_{\mathrm{out}} \ge 5$, and all $m \in S_{\mathrm{guess}} \setminus \{u\}$ are $\ge 5$):
       - By `gate0_extra_wire` (valid even with $u \in S_{\mathrm{guess}}$, because `obs_xor_ne_any_distinct_bits` holds for all $a \neq m$!), gate $r_0$ forces $\alpha_0 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_0 = w_a \oplus o_{i_0}$.
       - By `gate1_extra_wire` (valid for the same reason), gate $r_1$ forces $\alpha_1 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$.
       - Apply all-ones forcing ($+1$) from `hsupp` with $|J| = 57, rs.\mathrm{prod} \le 2^{58}$:
         - If $D \le 58$: $\alpha_0 = \alpha_1$, contradicting `obs_extra_wire_pair_impossible` (both $a, b \ge 5$).
         - If $D \ge 59$: whenever all bits of $J$ are $1$, $\alpha_0 = 0$.
           - If $i_0 = u$: test at $w = \mathrm{allOnes}_{64} \oplus 2^a$! Every $k \in S_{\mathrm{guess}}$ (including $u$) has $w_k = 1$, so all bits of $J$ are $1$; meanwhile $o_u(w) = w_u = 1$ (by `low5`) and $w_a = 0$, so $W.\mathrm{digit}\;w\;\alpha_0 = 0 \oplus 1 = 1$, contradiction!
           - If $i_0 \neq u$: apply `pair_pattern_hi u i_0 true false` to get $w = \mathrm{seed64}(32 + r)$ where every bit $\ge 5$ is $1$, $w_u = o_u(w) = 1$ (so all bits of $J$ are $1$), $w_a = 1$, and $o_{i_0}(w) = 0$, giving $W.\mathrm{digit}\;w\;\alpha_0 = 1 \oplus 0 = 1$, contradiction!
     - *Case $u \notin S_{\mathrm{guess}}$* (so every $m \in S_{\mathrm{guess}}$ has $m \ge 5$, and $u \in \{a, b, c_{\mathrm{out}}\}$):
       - If $u = c_{\mathrm{out}}$: $a, b \ge 5$, so $r_0, r_1$ yield $\alpha_0, \alpha_1 \notin J$; all-ones forcing ($+1$) kills $D \le 58$ (via `obs_extra_wire_pair_impossible`) and $D \ge 59$ (via `pair_pattern_hi` giving $o_{i_0} = 0$ on $32..63$, where all $J$ bits are $1$).
       - If $u = b$: $a, c_{\mathrm{out}} \ge 5$ and $r_1 = w_u = o_u$ acts as an obs bit; thus $r_0$ gives $\alpha_0 \notin J$ and $r_2$ is a `Gate1Pair` over $r_0 = w_a$ giving $\alpha_2 \notin J$ (`w_{c_{\mathrm{out}}} \oplus o_{i_2}$ or `w_{c_{\mathrm{out}}} \oplus w_a`); all-ones forcing ($+1$) kills both $D \le 58$ and $D \ge 59$.
       - If $u = a$: $b, c_{\mathrm{out}} \ge 5$ and $r_0 = w_u = o_u$ acts as an obs bit; thus $r_1$ acts as gate 0 giving $\alpha_1 \notin J$ ($w_b \oplus o_{i_1}$) and $r_2$ acts as gate 1 over $r_1 = w_b$ giving $\alpha_2 \notin J$; all-ones forcing ($+1$) kills both $D \le 58$ and $D \ge 59$.

   - **Subregime R57b ($|S_{\mathrm{obs}}| = 5$, hence $S_{\mathrm{obs}} = \{0,1,2,3,4\}$, all $57$ bits of $S_{\mathrm{guess}}$ and both bits $a, b \in S_{\mathrm{mix}}$ are $\ge 5$, and $|G_{\mathrm{mix}}| \in \{2, 3\}$):**
     Split into the four exhaustive gate configurations:
     - **Case R57b.1 ($|G_{\mathrm{mix}}| = 2$, $G_{\mathrm{obs}} = G_{\mathrm{guess}} = \emptyset$, so $|G_{\mathrm{const}}| \le 1$):**
       $|J| = 57$. Let $r_0 < r_1$ be the two mixed gates (outputs $a, b$). $r_0$ cannot read any constant gate $\kappa$ (empty support $\implies$ other arg would have to be mixed, impossible for earliest mixed gate), so $r_0$ gives $\alpha_0 \notin J$ with $\alpha_0 = w_a \oplus o_{i_0}$. For $r_1$: if $r_1$ reads $\kappa = \mathrm{const}\;b_0$, its other arg must be $r_0 = w_a$, giving $w_b = \mathrm{boolBin}(w_a, b_0)$ (killed at $0$ and $2^b$); else $r_1$ gives $\alpha_1 \notin J$ via `gate1_extra_wire`, killed by all-ones forcing ($+1$) for both $D \le 58$ and $D \ge 59$.
     - **Case R57b.2 ($|G_{\mathrm{mix}}| = 2$, $|G_{\mathrm{obs}}| = 1$, $G_{\mathrm{const}} = G_{\mathrm{guess}} = \emptyset$):**
       $|J| = 57$; the unique $r_o \in G_{\mathrm{obs}}$ computes $r_o = \mathrm{boolBin}\;\mathrm{isXor}'\;o_p\;o_q$. Both mixed gates $r_0 < r_1$ are outputs $a, b \ge 5$.
       - Earliest mixed gate $r_0$ combines a guess input $\alpha_0$ with $Y_0 \in \{o_{i_0}, r_o\}$. `and` is killed (`pair_pattern_hi` gives $o_{i_0} = 0$, $o_p = 0$, or $o_p = o_q$ on $32..63$ while $w_a = 1$); `xor` forces $\alpha_0 \notin J$ (since $o_{i_0}, o_p \oplus o_q, o_p \wedge o_q$ cannot equal $w_a \oplus w_m$) and $\alpha_0 = w_a \oplus Y_0$.
       - Second mixed gate $r_1$ reads $\{o_i, r_o, r_0 = w_a, \text{guess inputs}\}$. If it does not read $r_o$, `gate1_extra_wire` gives $\alpha_1 \notin J$ ($\alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$). If it reads $r_o$, its other arg cannot be $w_a$ (`and` fails at $2^b$; `xor` gives $r_o = w_b \oplus w_a$, impossible), so its other arg is a guess input $\alpha_1 \notin J$ with $\alpha_1 = w_b \oplus r_o$.
       - Apply all-ones forcing ($+1$) to $J$ ($|J| = 57, rs.\mathrm{prod} \le 2^{58}$):
         - If $D \ge 59$: pick $r \in 32..63$ with $Y_0(\mathrm{seed64}\;r) = 0$ (exists by `pair_pattern_hi` for $o_{i_0}$, $o_p \wedge o_q$, and $o_p \oplus o_q$); then $\alpha_0 = 1 \oplus 0 = 1$, contradiction.
         - If $D \le 58$: $\alpha_0 = \alpha_1$. Check all pairs: $(w_a \oplus o_{i_0}, w_b \oplus o_{i_1}/w_b \oplus w_a)$ killed by `obs_extra_wire_pair_impossible`; $w_a \oplus r_o = w_b \oplus r_o \implies w_a = w_b$ ($2^a$); $w_a \oplus r_o = w_b \oplus w_a \implies r_o = w_b$ (impossible); $w_a \oplus o_i = w_b \oplus r_o \implies r_o \oplus o_i = w_a \oplus w_b$, killed by `lin_indep` (if $r_o = o_p \oplus o_q$, odd weight $1$ or $3 \le 6$) or (H2) (if $r_o = o_p \wedge o_q$).
     - **Case R57b.3 ($|G_{\mathrm{mix}}| = 2$, $|G_{\mathrm{guess}}| = 1$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = \emptyset$):**
       Write $G_{\mathrm{guess}} = \{\gamma\}$, so $\gamma = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;(\mathrm{digit}\;p)\;(\mathrm{digit}\;q)$, and both mixed gates $r_0 < r_1$ are outputs $a, b \ge 5$.
       - *Subcase 3a ($\gamma$ is NOT an output):* All 57 outputs of $S_{\mathrm{guess}}$ are direct guess inputs ($|J| = 57$). Look at $r_0 = \mathrm{boolBin}(o_{i_0}, u)$ ($u \in \{\gamma, \text{guess input}\}$): `and` killed by `pair_pattern_hi`; so `xor`, giving $u = w_a \oplus o_{i_0}$.
         - If $u$ is a guess input $\alpha_0$: $\alpha_0 \notin J$ (by `gate0_extra_wire`). Apply all-ones forcing ($+1$) to $J$:
           - $D \ge 59$: pick $r \in 32..63$ with $o_{i_0} = 0 \implies \alpha_0 = 1$, contradiction.
           - $D \le 58$: $\mathrm{Fin}\;D = J \cup \{\alpha_0\}$. If $\mathrm{isXor}_\gamma = \mathrm{true}$ (or $p = q = \alpha_0$), then $\gamma$ is linear in $J \cup \{\alpha_0\}$, so `unified_final_gate_impossible` kills $r_1 = w_b$! If $\mathrm{isXor}_\gamma = \mathrm{false}$ and at least one of $p, q$ is in $J$ (so $\gamma = w_m \wedge w_n$ or $\gamma = (w_a \oplus o_{i_0}) \wedge w_m$), then $\gamma$ vanishes on both $0..31$ and $2^b$; if $r_1$ does not read $\gamma$, `unified_final_gate_impossible` kills $r_1$; if $r_1 = \mathrm{boolBin}(\gamma, v)$ with $v \in \{o_l, w_a\}$ ($r_1 \in G_{\mathrm{mix}}$), `and` fails at $2^b$, `xor` with $w_a$ fails at $2^b$, and `xor` with $o_l$ forces $o_l = 0$ on $0..31$ (`pair_pattern_lo`).
         - If $u = \gamma$: $\gamma = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;p\;q = w_a \oplus o_{i_0}$. Cannot have both $p, q \in J$ (on $0..31$, $0 = o_{i_0}$, contradicting `pair_pattern_lo`), so at least one of $p, q$ is outside $J$. Apply all-ones forcing ($+1$) to $J$:
           - $D \ge 59$: on $r \in 32..63$, every bit in $J$ is $1$ and every bit outside $J$ is $0$, so $\gamma$ is constant on $32..63$ ($0$ if both $p, q \notin J$; $\mathrm{isXor}_\gamma$ if one in $J$, one outside $J$), contradicting that $w_a \oplus o_{i_0} = 1 \oplus o_{i_0}$ takes both $0$ and $1$ on $32..63$!
           - $D \le 58$: $\mathrm{Fin}\;D = J \cup \{\alpha\}$. If $p = q = \alpha$: `xor` gives $0$, `and` gives $\alpha = w_a \oplus o_{i_0}$, killed by `unified_final_gate_impossible` on $r_1$. If WLOG $p = \alpha, q \in J$ ($q = w_m$): `and` gives $\alpha \wedge w_m = w_a \oplus o_{i_0}$, so on $0..31$, $0 = o_{i_0}$ (impossible); `xor` gives $\alpha = w_a \oplus w_m \oplus o_{i_0}$ and $\gamma = w_a \oplus o_{i_0}$, so `unified_final_gate_impossible` kills $r_1 = w_b$!
       - *Subcase 3b ($\gamma$ IS an output $k_0 \in S_{\mathrm{guess}}$):* The other 56 outputs of $S_{\mathrm{guess}} \setminus \{k_0\}$ are direct guess inputs $J$ ($|J| = 56$). Analyze $w_{k_0} = \gamma = \mathrm{boolBin}\;\mathrm{isXor}_\gamma\;p\;q$:
         - `isXor_\gamma = false` (`and`): $p \in J$ or $q \in J$ fails at $2^{k_0}$. So $p, q \notin J$.
           - *Shape (i) ($p = q = \beta \notin J$):* $\beta = w_{k_0}$. Setting $J' = J \cup \{\beta\}$ ($|J'| = 57$) turns $\gamma$ into a duplicate of $\beta \in J'$, reducing identically to Case R57b.1!
           - *Shape (i') ($p \neq q$, both $\notin J$):* $w_{k_0} = p \wedge q$. If $D \ge 59$: at $w = \mathrm{allOnes}_{64}$, all 56 bits of $J$ plus $p, q$ are $1$ ($58 < 59 \le D$), contradicting `hsupp` ($2^{58} < rs.\mathrm{prod} \le 2^{58}$). If $D \le 58$: $\mathrm{Fin}\;D = J \cup \{p, q\}$; then $r_0$ ($w_a$) must XOR $o_{i_0}$ with one of $p, q$ (say $p = w_a \oplus o_{i_0}$); testing $w_{k_0} = (w_a \oplus o_{i_0}) \wedge q$ on $r \in 32..63$ with $o_{i_0} = 1$ gives $1 = 0$, contradiction!
         - `isXor_\gamma = true` (`xor`): $p = q$ gives $0$; both $p, q \in J$ fails at $2^{k_0}$.
           - *Shape (ii) (one outside $J$, say $\beta \notin J$, and one in $J$, $w_m$):* $\beta = w_{k_0} \oplus w_m$. Then $r_0$ ($w_a$) cannot use $J$, $\gamma = w_{k_0}$, or $\beta$ (`and` by `pair_pattern_hi`, `xor` gives $o_{i_0} = 0$ on $0..31$), so $r_0$ forces $\alpha_0 \notin J \cup \{\beta\}$ with $\alpha_0 = w_a \oplus o_{i_0}$. Next $r_1$ ($w_b$) cannot use only $\{o_i, J, \gamma, r_0, \beta, \alpha_0\}$ by `unified_final_gate_impossible`, so $r_1$ forces $\alpha_1 \notin J \cup \{\beta, \alpha_0\}$ with $\alpha_1 = w_b \oplus o_{i_1}$ or $w_b \oplus w_a$. Now $D \ge |J \cup \{\beta, \alpha_0, \alpha_1\}| = 59$:
             - If $\alpha_1 = w_b \oplus o_{i_1}$: pick $r \in 32..63$ with $o_{i_0} = o_{i_1} = 0$ (`pair_pattern_hi`), setting all 58 bits of $J \cup \{\alpha_0, \alpha_1\}$ to $1$ while $58 < 59 \le D$, contradicting `hsupp`!
             - If $\alpha_1 = w_b \oplus w_a$: apply `pigeonhole_58_plus_1` to $P(w) = ((w_k)_{k \in S_{\mathrm{guess}}\setminus\{k_0\}}, w_{k_0} \oplus w_m, w_b \oplus w_a)$ (surjective onto $\{0,1\}^{58}$ since $k_0, a, b \notin S_{\mathrm{guess}} \setminus \{k_0\}$ are distinct!) and $q(w) = \alpha_0(w) = w_a \oplus o_{i_0}$, which takes both $0$ and $1$ on $0..31$ (where $P = 0$), contradicting $rs.\mathrm{prod} \le 2^{58}$!
           - *Shape (iii) (both $p, q \notin J$, $p \neq q$):* $p \oplus q = w_{k_0}$. Then $r_0$ ($w_a$) must XOR $o_{i_0}$ with some $u \notin J$ ($u = w_a \oplus o_{i_0}$):
             - *Subcase (iii.2) ($u \notin \{p, q\}$):* $D \ge |J \cup \{p, q, u\}| = 59$. Pick $r \in 32..63$ with $o_{i_0} = 0$: at $w = \mathrm{seed64}\;r$, all 56 bits of $J$ are $1$, $u = 1$, and $p \oplus q = w_{k_0} = 1$ forces at least one of $p, q$ to be $1$, giving $\ge 58$ one-bits with $58 < 59 \le D$, contradicting `hsupp`!
             - *Subcase (iii.1) ($u \in \{p, q\}$, WLOG $u = p$):* $p = w_a \oplus o_{i_0}$ and $q = w_{k_0} \oplus w_a \oplus o_{i_0}$. By `unified_final_gate_impossible`, $r_1$ ($w_b$) forces $\alpha_1 \notin J \cup \{p, q\}$ ($D \ge 59$) with $\alpha_1 = w_b \oplus o_{i_1}$ (killed on $32..63$ with $o_{i_0} = o_{i_1} = 0$ via `hsupp` on $J \cup \{p, \alpha_1\}$) or $\alpha_1 = w_b \oplus w_a$ (killed by `pigeonhole_58_plus_1` on $P(w) = ((w_k)_{k \in S_{\mathrm{guess}}\setminus\{k_0\}}, w_{k_0}, w_b \oplus w_a)$ and $q(w) = p(w) = w_a \oplus o_{i_0}$, since $P$ factors through $(J, p \oplus q, \alpha_1)$!).
     - **Case R57b.4 ($|G_{\mathrm{mix}}| = 3$, hence $c.\mathrm{size} = 3$, $G_{\mathrm{mix}} = \mathrm{univ}$, $|J| = 57$, and two of $\{0, 1, 2\}$ are outputs $a, b \ge 5$):**
       - *Choice (0, 1) (gates 0 and 1 are outputs):* Identical to Case R57b.1.
       - *Choice (0, 2) (gate 0 outputs $a$, gate 1 unused, gate 2 outputs $b$):*
         Gate 0 forces $\alpha_0 \notin J$ with $\alpha_0 = w_a \oplus o_{i_0}$. Apply all-ones forcing ($+1$) to $J$:
         - $D \ge 59$: pick $r \in 32..63$ with $o_{i_0} = 0 \implies \alpha_0 = 1$, contradiction.
         - $D \le 58$: $\mathrm{Fin}\;D = J \cup \{\alpha_0\}$. Let $L_0 = \{o_i, w_m\;(m \in J \cup \{a\}), \alpha_0 = w_a \oplus o_{i_0}\}$. Gate 1 is $r_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;x\;y$ ($x, y \in L_0$), and gate 2 computes $w_b = \mathrm{boolBin}\;\mathrm{isXor}_2\;u_2\;v_2$ ($u_2, v_2 \in L_0 \cup \{r_1\}$).
           - If $\mathrm{isXor}_1 = \mathrm{true}$: for `isXor_2 = true`, $w_b$ is $(\text{XOR of } \le 3 \text{ obs bits}) \oplus (\text{XOR of subset of } J \cup \{a\})$, killed at $2^b$ or by `lin_indep` (weight $\le 4$); for `isXor_2 = false`, every wire in $L_0$ vanishes at $2^b$ or on some $r \in 32..63$, and $r_1 \wedge r_1 = r_1$ is killed as a XOR.
           - If $\mathrm{isXor}_1 = \mathrm{false}$ ($r_1 = x \wedge y$): `isXor_2 = false` puts a factor from $L_0$ into $w_b$, impossible. For `isXor_2 = true`, WLOG $w_b = (x \wedge y) \oplus z$ ($x, y, z \in L_0$). If $x$ or $y$ is $w_m$: on $0..31$, $z = 0$ (kills $o_i$ and $\alpha_0$), while $z = w_n$ fails at $2^b$. Else $x, y \in \{o_i, \alpha_0\}$: $x = y = \alpha_0$ reduces to $\mathrm{isXor}_1 = \mathrm{true}$; $x = o_p, y = o_q$ kills $z = w_m$ (`pair_pattern_lo`), $z = o_l$ (`pair_not_imp_hi_b`), $z = \alpha_0$ by (H2); $x = \alpha_0, y = o_q$ kills $z = o_l$ (`pair_not_imp_hi_b false l q`), $z = w_m$ (on $0..31$, $o_{i_0} \wedge o_q = 0$, contradicting `pair_pattern_lo`), and $z = \alpha_0$ (gives $w_b = (w_a \oplus o_{i_0}) \wedge \neg o_q$, killed on $32..63$ with $o_{i_0} = 1$).
       - *Choice (1, 2) (gate 0 unused, gate 1 outputs $a$, gate 2 outputs $b$):*
         Write $r_0 = \mathrm{boolBin}\;\mathrm{isXor}_0\;o_{i_0}\;(\mathrm{digit}\;j_0)$.
         - *Subcase $j_0 \in J$* ($j_0 = w_m$): By `gate1_covered_and_impossible`/`xor`, $r_1$ ($w_a$) must read an extra wire $\alpha_1 \notin J$ and an obs-using wire $u \in \{o_i, r_0\}$; `and` fails (for $o_i$ and $o_{i_0} \wedge w_m$ via `pair_pattern_hi`/$2^a$; for $o_{i_0} \oplus w_m$ via $r \in 32..63$ with $o_{i_0} = 1$), so `xor` gives $\alpha_1 = w_a \oplus u$.
           - If $D \ge 59$: all-ones forcing ($+1$) makes $\alpha_1 = 0$ on $32..63$, contradicted by picking $r \in 32..63$ with $u = 0$ ($o_i = 0$ / $o_{i_0} = 0$ / $o_{i_0} = 1$).
           - If $D \le 58$: $\mathrm{Fin}\;D = J \cup \{\alpha_1\}$. If $\mathrm{isXor}_0 = \mathrm{true}$, `unified_final_gate_impossible` kills $r_2 = w_b$. If $\mathrm{isXor}_0 = \mathrm{false}$ ($r_0 = o_{i_0} \wedge w_m$), check $r_2 = \mathrm{boolBin}\;\mathrm{isXor}_2\;x\;y$ on $\{o_l, J, w_a, r_0, \alpha_1\}$: `and` fails (every wire vanishes at $2^b$ or on some $r \in 32..63$); for `xor`, if $r_0$ cancels (0 or 2 copies in $x, y$), `unified_final_gate_impossible` kills it; if 1 copy of $r_0$ remains, $w_b = (o_{i_0} \wedge w_m) \oplus z$ where on $0..31$ we get $z = 0$ (kills any $z$ with an obs bit) and pure-seed $z$ fails at $2^b$.
         - *Subcase $j_0 \notin J$:* Apply all-ones forcing ($+1$) to $J$:
           - **If $D \ge 59$:** Whenever all 57 bits of $J$ are $1$, EVERY wire $e \notin J$ (including $j_0$) is `false`! Consider the two seeds $w_0 = \mathrm{allOnes}_{64} \oplus 2^a$ (where all $J$ bits are $1$, $w_a = 0$) and $w_1 = \mathrm{allOnes}_{64}$ (where all $J$ bits are $1$, $w_a = 1$), plus all upper seeds `seed64 r` ($r \in 32..63$, where all $J$ bits are $1$, $w_a = 1$):
             - If $\mathrm{isXor}_0 = \mathrm{false}$ ($r_0 = o_{i_0} \wedge j_0$): $r_0 = 0$ whenever all $J$ bits are $1$! Thus on $\{w_0, w_1\}$ every obs-free wire AND $r_0$ has identical value on $w_0$ and $w_1$ (while $w_a(w_0) = 0 \neq 1 = w_a(w_1)$), so $r_1$ must read some $o_i$ directly; then on $32..63$, $r_1 = \mathrm{boolBin}(o_i, v)$ where $v \in \{0, 1, o_j\}$, none of which is identically $1$ on $32..63$ (`pair_pattern_hi`)!
             - If $\mathrm{isXor}_0 = \mathrm{true}$ ($r_0 = o_{i_0} \oplus j_0$): on $32..63$, $r_0 = o_{i_0}$, so $r_1$ (which must use obs) evaluates on $32..63$ to $\mathrm{boolBin}(o_p, v)$ with $v \in \{0, 1, o_q\}$, none identically $1$ on $32..63$ (`pair_pattern_hi`)!
           - **If $D \le 58$:** $\mathrm{Fin}\;D = J \cup \{j_0\}$. Analyze $r_1 = \mathrm{boolBin}\;\mathrm{isXor}_1\;u\;v$ outputting $w_a$ ($u, v \in \{o_i, J, j_0, r_0\}$, at least one in $\{o_i, r_0\}$ and at least one in $\{J, j_0, r_0\}$):
             - $(o_i, w_k)$: killed at $2^a$ / (H1).
             - $(o_i, j_0)$: `and` killed by `pair_pattern_hi`; `xor` gives **State (1): $j_0 = w_a \oplus o_i$**.
             - $(r_0, o_i)$: `and` killed by `pair_pattern_hi`; `xor` with `isXor_0 = false` gives $o_{i_0} \wedge j_0 = w_a \oplus o_i$, killed by `pair_not_imp_hi_b false i i_0`; `xor` with `isXor_0 = true` gives **State (2): $j_0 = w_a \oplus o_i \oplus o_{i_0}$, $r_0 = w_a \oplus o_i$**.
             - $(r_0, w_k)$: `and` fails at $2^a$; `xor` with `isXor_0 = true` gives **State (3): $j_0 = w_a \oplus w_k \oplus o_{i_0}$, $r_0 = w_a \oplus w_k$**; `xor` with `isXor_0 = false` gives **State (4): $o_{i_0} \wedge j_0 = w_a \oplus w_k$ ($r_0 = w_a \oplus w_k$)**.
             - $(r_0, j_0)$: all 4 combinations of $(\mathrm{isXor}_0, \mathrm{isXor}_1)$ simplify to $o_{i_0} \wedge j_0$ (killed by `pair_pattern_hi`), $\neg o_{i_0} \wedge j_0$ (killed on $32..63$ with $o_{i_0} = 1$), or $o_{i_0}$ (killed on $0..31$).
             - $(r_0, r_0)$: `xor` gives $0$; `and` gives $r_0 = w_a \implies$ State (1) with $i = i_0$.
             Now refute gate $r_2$ outputting $w_b$ ($b \ge 5, b \neq a, b \notin J$) in all 4 states:
             - **State (3):** `unified_final_gate_impossible` kills $r_2$ immediately.
             - **State (2)** (and **State (1)** when `isXor_0 = true`, symmetric): for `and`, every wire vanishes at $2^b$ or on some $r \in 32..63$ (for $w_a \oplus o_i \oplus o_{i_0}$, use `pair_pattern_hi i i_0 true false` if $i \neq i_0$, or $2^b$ if $i = i_0$); for `xor`, gives $(\text{XOR of } \le 3 \text{ obs bits}) = \bigoplus_{s \in S} w_s$ ($b \in S \subseteq \{5..63\}$), killed at $2^b$ or by `lin_indep` (weight $\le 4$).
             - **State (1) with `isXor_0 = false`** ($j_0 = w_a \oplus o_i$, $r_0 = o_{i_0} \wedge (w_a \oplus o_i)$): `and` fails at $2^b$ or on $32..63$. For `xor`, if $r_0$ cancels, `unified_final_gate_impossible` kills it; else $w_b = (o_{i_0} \wedge (w_a \oplus o_i)) \oplus z$ ($z \in \{o_l, w_m, w_a, j_0\}$): $z = o_l$ killed by `pair_not_imp_hi_b false l i_0`; $z = w_m$ or $w_a$ forces $o_{i_0} \wedge o_i = 0$ on $0..31$ (`pair_pattern_lo`); $z = j_0$ gives $w_b = \neg o_{i_0} \wedge (w_a \oplus o_i)$, killed on $32..63$ with $o_i = 1$.
             - **State (4)** ($o_{i_0} \wedge j_0 = w_a \oplus w_k$, $r_0 = w_a \oplus w_k$, $r_1 = w_a$): if $r_2$ does not use $j_0$, `unified_final_gate_impossible` kills it. So $r_2 = \mathrm{boolBin}(j_0, u)$ with $u \in \{o_l, r_0, r_1\}$ ($r_2 \in G_{\mathrm{mix}}$). `and` fails (`pair_pattern_hi` for $o_l$; $2^b$ for $r_0, r_1$). For `xor`:
               - $u = r_1 = w_a$: $j_0 = w_b \oplus w_a \implies o_{i_0} \wedge (w_b \oplus w_a) = w_a \oplus w_k$; test at $w = 2^a + 2^b$ ($w_a = w_b = 1, w_k = 0 \implies 0 = 1$)!
               - $u = r_0 = w_a \oplus w_k$: $j_0 = w_b \oplus w_a \oplus w_k \implies o_{i_0} \wedge (w_b \oplus w_a \oplus w_k) = w_a \oplus w_k$; test at $w = 2^a + 2^b$ ($0 = 1$)!
               - $u = o_l$: $j_0 = w_b \oplus o_l \implies o_{i_0} \wedge (w_b \oplus o_l) = w_a \oplus w_k$; test on $r < 32$ with $o_{i_0} = o_l = 1$ (`pair_pattern_lo`), where $w_a = w_b = w_k = 0$, giving $1 \wedge (0 \oplus 1) = 0$, contradiction!

7. [s7] [LEMMA] regime_card56_impossible : For any `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64`, if `DecObsProps11 obs`, `rs.prod ≤ 2 ^ 58`, `∀ g : Fin rs.prod, 2 ^ (trueBits rs g).card ≤ rs.prod ∧ ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod)`, `c.size ≤ 3`, `CircuitInverts obs rs c`, `Function.Injective c.outputs`, `∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty`, `(S_obs c).card + (S_guess c).card + (S_mix c).card = 64`, `(S_mix c).card ≤ (G_mix c).card`, `S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64))`, and `(S_guess c).card = 56`, then `False`.

   **Massive simplification & validity evidence:** Single rigid gate configuration ($S_{\mathrm{obs}} = \{0..4\}$, $|S_{\mathrm{mix}}| = |G_{\mathrm{mix}}| = c.\mathrm{size} = 3$, $G_{\mathrm{const}} = G_{\mathrm{obs}} = G_{\mathrm{guess}} = \emptyset$, every bit outside $S_{\mathrm{obs}}$ is $\ge 5$, $|J| = 56$). Zero `G_const`/`G_obs`/`G_guess` branches and zero low-bit $u < 5$ cases.

   **Complete Bedrock Proof:**
   1. From $|S_{\mathrm{obs}}| \le 5$, $|S_{\mathrm{mix}}| \le |G_{\mathrm{mix}}| \le c.\mathrm{size} \le 3$, and $|S_{\mathrm{obs}}| + 56 + |S_{\mathrm{mix}}| = 64$, we obtain $S_{\mathrm{obs}} = \{0,1,2,3,4\}$, $|S_{\mathrm{mix}}| = |G_{\mathrm{mix}}| = c.\mathrm{size} = 3$, $G_{\mathrm{mix}} = \mathrm{univ}$, and $G_{\mathrm{const}} = G_{\mathrm{obs}} = G_{\mathrm{guess}} = \emptyset$. Thus $J := \mathrm{guessInIndices}\;c$ has $|J| = 56$, and gates $r_0 = 0, r_1 = 1, r_2 = 2$ output distinct bits $a, b, c_{\mathrm{out}} \ge 5$ disjoint from $S_{\mathrm{guess}}$ (all $\ge 5$).
   2. Gate $r_0$ (`gate0_extra_wire`) forces $\alpha_0 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_0 = w_a \oplus o_{i_0}$.
   3. Gate $r_1$ (`gate1_extra_wire`) forces $\alpha_1 \notin J$ with $W.\mathrm{digit}\;w\;\alpha_1 = w_b \oplus o_{i_1}$ OR $W.\mathrm{digit}\;w\;\alpha_1 = w_b \oplus w_a$. Moreover $\alpha_0 \neq \alpha_1$ (else `obs_extra_wire_pair_impossible` immediately gives `False`).
   4. Gate $r_2$ (outputting $w_{c_{\mathrm{out}}}$) cannot read only wires in $\{o_i, J, r_0 = w_a, r_1 = w_b, \alpha_0, \alpha_1\}$: every wire in that set has the form $(\bigoplus_{s \in A} w_s) \oplus (\bigoplus_{i \in L} o_i)$ with $A \subseteq \{5..63\} \setminus \{c_{\mathrm{out}}\}$ and $|L| \le 1$, so `unified_final_gate_impossible` immediately refutes it!
   5. Therefore gate $r_2$ MUST read a third guess wire $\alpha_2 \notin J \cup \{\alpha_0, \alpha_1\}$. Since $r_2 \in G_{\mathrm{mix}}$, its other argument $u$ must satisfy $\mathrm{wireUsesObs}$, so $u \in \{o_{i_2}, r_0 = w_a, r_1 = w_b\}$.
      - `r_2 = and` is impossible (`pair_pattern_hi` for $o_{i_2}$; test at $2^{c_{\mathrm{out}}}$ for $w_a, w_b$).
      - `r_2 = xor` gives $W.\mathrm{digit}\;w\;\alpha_2 \in \{w_{c_{\mathrm{out}}} \oplus o_{i_2},\; w_{c_{\mathrm{out}}} \oplus w_a,\; w_{c_{\mathrm{out}}} \oplus w_b\}$.
   6. Because $J, \alpha_0, \alpha_1, \alpha_2$ are $56 + 3 = 59$ pairwise distinct indices in $\mathrm{Fin}\;D$, we have $D = \mathrm{digitWidth}\;rs \ge 59 = 56 + 3$. By all-ones forcing ($+2$) from `hsupp` ($|J| = 56, rs.\mathrm{prod} \le 2^{58}$), whenever all 56 bits of $J$ are `true`, no two distinct wires outside $J$ can both be `true`!
   7. Case-split on $(\alpha_1, \alpha_2)$:
      - *If $\alpha_1 = w_b \oplus o_{i_1}$:* Pick $r \in 32..63$ with $o_{i_0} = o_{i_1} = 0$ (`pair_pattern_hi` if $i_0 \neq i_1$, or with any $j \neq i_0$ if $i_0 = i_1$). At $w = \mathrm{seed64}\;r$, all 56 bits of $J$ are $1$, $\alpha_0 = 1 \oplus 0 = 1$, and $\alpha_1 = 1 \oplus 0 = 1$ ($\alpha_0 \neq \alpha_1$), contradicting all-ones forcing ($+2$)!
      - *If $\alpha_2 = w_{c_{\mathrm{out}}} \oplus o_{i_2}$:* Identical using $(\alpha_0, \alpha_2)$ ($\alpha_0 \neq \alpha_2$) and $r \in 32..63$ with $o_{i_0} = o_{i_2} = 0$!
      - *Otherwise $\alpha_1 = w_b \oplus w_a$ AND $\alpha_2 = w_{c_{\mathrm{out}}} \oplus w_x$ ($x \in \{a, b\}$):* Define $P : \mathrm{u64} \to ((S_{\mathrm{guess}} \to \mathrm{Bool}) \times \mathrm{Bool} \times \mathrm{Bool})$ by $P(w) = (\lambda k \Rightarrow w_k,\; w_b \oplus w_a,\; w_{c_{\mathrm{out}}} \oplus w_x)$ and $q(w) = w_a \oplus o_{i_0}(w)$. Both factor through $W.\mathrm{guess}\;w$ (via $J, \alpha_1, \alpha_2, \alpha_0$). $P$ is surjective onto a set of cardinality $2^{56} \cdot 2 \cdot 2 = 2^{58}$: given $(f, d_1, d_2)$, set $w_k = f(k)$ for $k \in S_{\mathrm{guess}}$, $w_a = 0$, $w_b = d_1$, $w_{c_{\mathrm{out}}} = (\text{if }x = a\text{ then }d_2\text{ else }d_1 \oplus d_2)$, and $0$ elsewhere. Finally, on $0..31$, $P(\mathrm{ofNat}\;r) = (0, 0, 0)$, while $q(\mathrm{ofNat}\;r) = o_{i_0}(\mathrm{ofNat}\;r)$ takes both $0$ and $1$ by `pair_pattern_lo`. By `pigeonhole_58_plus_1`, $2^{58} + 1 \le rs.\mathrm{prod} \le 2^{58}$, contradiction!

8. [s8] [ELEM] Combine s1–s7 to discharge `¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)`.

   From `[s1]`, obtain `rs, c` with `hprod : rs.prod ≤ 2 ^ 58`, `hsize : c.size ≤ 3`, and `hinv : CircuitInverts (decorationObs 1 1) rs c`.
   From `[s2]`, obtain `hobs : DecObsProps11 (decorationObs 1 1)`.
   From `[s3] rs`, obtain `hmr_pow : ∀ M, rs.prod = 2 ^ M → digitWidth rs = M` and `hsupp` (the mixed-radix support bound).
   From `[s4] hobs hsize hinv`, obtain `hinj`, `hne`, `hcap : 2 ^ (S_guess c).card ≤ rs.prod`, `hsum : |S_obs| + |S_guess| + |S_mix| = 64`, `hmixle : |S_mix| ≤ |G_mix|`, and `hobsSub : S_obs c ⊆ {0, 1, 2, 3, 4}`.
   Then:
   - `|S_obs| ≤ |{0, 1, 2, 3, 4}| = 5` (`Finset.card_le_card hobsSub`),
   - `|S_mix| ≤ |G_mix| ≤ c.size ≤ 3` (`Finset.card_le_univ` on `Fin c.size`),
   - `2 ^ |S_guess| ≤ rs.prod ≤ 2 ^ 58`, so `|S_guess| ≤ 58` (`Nat.pow_le_pow_iff_right`),
   - `|S_obs| + |S_guess| + |S_mix| = 64` forces `|S_guess| ∈ {56, 57, 58}` (`omega`).
   Case-split on `(S_guess c).card`:
   - `56`: apply `[s7]`.
   - `57`: apply `[s6]`.
   - `58`: `hcap` and `hprod` give `rs.prod = 2 ^ 58`, so `hmr_pow 58` gives `hw : digitWidth rs = 58`; apply `[s5]`. QED.

## 4. Supporting Evidence & Positive Test Cases

All numerical certificates and structural theorems were verified independently by Python scripts in `scratch/verify_all_props.py`, `scratch/verify_triples_and_3gate.py`, and `scratch/adversarial_check.py`:

### 4.1 Low-5-Bit Identity & 64-Seed Table Samples (`decorationObs 1 1`)

| Seed $w$ | `decorationObs 1 1 w` | Low 5 bits of $w$ | Low 5 bits of `obs` | Match? |
|---|---|---|---|---|
| `0x0000000000000000` ($r=0$) | `0xa7b093feab808800` | `00000` | `00000` | Yes |
| `0x0000000000000001` ($r=1$) | `0x85f052765e32b1c1` | `00001` | `00001` | Yes |
| `0x0000000000000010` ($r=16$) | `0x59de1881162451f0` | `10000` | `10000` | Yes |
| `0xffffffffffffffff` ($r=32$) | `0x047c8f328c29847f` | `11111` | `11111` | Yes |
| `0xffffffffffffffef` ($r=48$) | `0x748a3353a0d8be8f` | `01111` | `01111` | Yes |

### 4.2 Full-Rank Dual-Basis Certificate & 7-Bit Witnesses

- $\mathrm{rank}_{\mathrm{GF}(2)}(\mathrm{obsTable11}) = 64$.
- For all $j \in \{0,\dots,63\}$, $\bigoplus_{r : (\mathrm{dualRows11}[j])_r = 1} \mathrm{obsTable11}[r] = 2^j$ (0 mismatches).
- Target decoding masks and explicit 7-bit witnesses:

| Target vector on `seed64` | Decoded mask | Hamming weight | 7-bit witness subset |
|---|---|---|---|
| `allOnes` | `0x3f5b2c08dc204ae4` | 28 | `{2, 5, 6, 7, 9, 11, 14}` |
| `obsVHi = 0xffffffff00000000` | `0x7128f21c65f8eef5` | 35 | `{0, 2, 4, 5, 6, 7, 9}` |
| `allOnes ^^^ obsVHi` | `0x4e73de14b9d8a411` | 31 | `{0, 4, 10, 13, 15, 19, 20}` |

### 4.3 `orMaskList` Table Certificates & 6 Separating Seeds `sep6`

- `pair_pattern_lo` & `pair_pattern_hi`: 512 passes of length 32, 0 misses across all $64 \times 63 \times 4 = 16{,}128$ distinct ordered pairs and patterns on both `0..31` and `32..63`.
- `pair_not_imp_hi_b`: 128 passes ($b \in \{0,1\}$, $l \in \mathrm{Fin}\,64$), 0 misses.
- `triple_not_imp_hi`: 2080 passes ($c \le d$), 0 misses across all $64^3$ triples $(c, d, i)$.
- `triple_and_xor_not_zero`: 2016 passes ($p < q$), 0 misses across all $64 \times 2016$ triples $(i, p, q)$.
- `triple_and_sep6`: Exactly 7 unordered triples have $o_i \wedge o_p \wedge o_q \equiv 0$ on `seed64`:
  `(1,22,56), (5,55,61), (10,25,50), (22,35,56), (27,35,49), (45,54,60), (54,55,61)`.
  On the 6 separating seeds below, **all 7 triples evaluate to `false` on all 6 seeds**, while every pair $5 \le b < m < 64$ disagrees on at least one `sep6 t`:

| $t$ | Low 5 bits | `sep6 t` | `decorationObs 1 1 (sep6 t)` |
|---:|---:|---|---|
| 0 | `1` | `0xaaaaaaaaaaaaaaa1` | `0x683842ecc1def541` |
| 1 | `0` | `0xccccccccccccccc0` | `0xc62127be0350b560` |
| 2 | `0` | `0xf0f0f0f0f0f0f0e0` | `0xc6c4a914500d5020` |
| 3 | `1` | `0xff00ff00ff00ff01` | `0x91b99eb6655a9da1` |
| 4 | `0` | `0xffff0000ffff0000` | `0x8e353bdc39ec48a0` |
| 5 | `3` | `0xffffffff00000003` | `0xc8b15c3c21af2b83` |

### 4.4 Exhaustive 3-Gate Obs-Only Symbolic Check

Enumerating all syntactic 3-gate GF(2) circuits (`const 0, const 1, xor, and`) on 4 symbolic variables yields **244** distinct truth tables; **0** escape our 5-clause `ObsCone3Shape` predicate (with restricted Clause 4 requiring $b = 0$ whenever $|L| = 2$).

### 4.5 Mixed-Radix Small-Case & Boundary Evidence

Exhaustive testing across 28 lists `rs` (all valid guesses $g \in \mathrm{Fin}\;rs.\mathrm{prod}$ and all subsets $J \subseteq \mathrm{Fin}\;D$ of size $M$):

| `rs` | $\prod rs$ | $D = \mathrm{digitWidth}(rs)$ | $M$ | Regime tested | Max one-bits outside $J$ when $J \equiv 1$ |
|---|---:|---:|---:|---|---:|
| `[]`, `[1]`, `[1,1]` | 1 | 0 | 0 | `prod = 2^0` | $D = 0$ (exact) |
| `[1, 2, 1]` | 2 | 1 | 1 | `prod = 2^1` | $D = 1$ (exact) |
| `[3, 5]` | 15 | 5 | 3 | $\prod \le 2^{3+1},\; D = M+2$ | **0** (all-ones forcing $+1$) |
| `[3, 5]` | 15 | 5 | 2 | $\prod \le 2^{2+2},\; D = M+3$ | **1** (all-ones forcing $+2$) |
| `[1, 3, 5, 1]` | 15 | 5 | 2 | $1$-padding, $D = M+3$ | **1** (all-ones forcing $+2$) |
| `[3, 3, 3]` | 27 | 6 | 3 | $\prod \le 2^{3+2},\; D = M+3$ | **1** (all-ones forcing $+2$) |
| `[3, 3, 3, 3]` | 81 | 8 | 5 | $\prod \le 2^{5+2},\; D = M+3$ | **1** (all-ones forcing $+2$) |
| `[5, 5, 5]` | 125 | 9 | 5 | $\prod \le 2^{5+2},\; D = M+4$ | **1** (all-ones forcing $+2$) |
| `[3, 5, 2^54]` | $15\cdot 2^{54} < 2^{58}$ | 59 | 56 | Tight $(1,1)$ `R56` instance ($D = M+3$) | **1** (all-ones forcing $+2$) |

## 5. Adversarial Refutation & Falsification Attempts

1. **Attack 1 — 3-gate obs-only circuit outputting a single high bit $w_k$ ($k \ge 5$):**
   In `Example_1_0.lean`, `obsGates_three_high_card_le_one` only needed $|S_{\mathrm{obs}} \cap \{4..63\}| \le 1$, because $|S_{\mathrm{obs}} \cap \{0..3\}| \le 4$ left $4 + 1 + 58 = 63 < 64$. At $(1,1)$, $|S_{\mathrm{obs}} \cap \{0..4\}| = 5$, so a single high obs-only bit would give $5 + 1 + 58 = 64$, breaking the $(1,0)$ proof!
   *Resolution:* Replaced with the 5-clause `ObsCone3Shape` theorem (`[s4]`), which proves $S_{\mathrm{obs}} \cap \{5..63\} = \emptyset$ directly for every $\le 3$-gate circuit (checked on all 244 3-gate truth tables).

2. **Attack 2 — Counterexample on `seed64` to `∀ i p q, ∃ r, o_i ∧ o_p ∧ o_q = 1`:**
   In `R58a.1` Case 4 ($g_0, g_1 \in G_{\mathrm{obs}}, g_2 = g_1 \oplus w_m = w_b$), we must refute $o_i \wedge o_p \wedge o_q = w_b \oplus w_m$. Testing on `seed64` **FOUND 7 COUNTEREXAMPLE TRIPLES** (`(1,22,56)`, `(5,55,61)`, `(10,25,50)`, `(22,35,56)`, `(27,35,49)`, `(45,54,60)`, `(54,55,61)`) where $o_i \wedge o_p \wedge o_q = 0$ on ALL 64 seeds of `seed64`! Because `seed64` already comprises all 64 seeds whose bits $\ge 5$ are equal, no extension within equal-high-bit seeds can fix this.
   *Resolution:* Introduced the 6 separating seeds `sep6` whose bits $\ge 5$ equal the 6 binary coordinate masks $\mathrm{testBit}(k, t)$, separating every distinct pair $b, m \ge 5$, while all 7 triples vanish on all 6 seeds (`triple_and_sep6`).

3. **Attack 3 — Attempting to survive `R56` ($|S_{\mathrm{guess}}| = 56$) with two free extra guess wires ($D = 58$) or non-power-of-two mixed radix ($D \ge 59$, e.g. `rs = [3, 5, 2^54]`):**
   At $(1,1)$, $|S_{\mathrm{obs}}| = 5, |S_{\mathrm{guess}}| = 56, |S_{\mathrm{mix}}| = 3$ satisfies $\prod rs \le 2^{58} = 2^{|J|+2}$, so `digitBits_allOnes_forcing` ($+1$) does not apply, AND when $\alpha_1 = w_b \oplus w_a, \alpha_2 = w_c \oplus w_a$, both $\alpha_1$ and $\alpha_2$ are `false` on ALL upper seeds `32..63`, evading all-ones forcing ($+2$) on `32..63`!
   *Resolution:* `unified_final_gate_impossible` kills $D \le 58$ (and forces $\alpha_2 \notin J \cup \{\alpha_0, \alpha_1\}$, hence $D \ge 59$); `digitBits_allOnes_forcing_plus2` kills any case where $\alpha_1$ or $\alpha_2$ contains an obs bit; and `pigeonhole_58_plus_1` kills $\alpha_1 = w_b \oplus w_a \wedge \alpha_2 = w_c \oplus w_{a/b}$ by exhibiting $2^{58} + 1$ distinct guess values on $0..31$.

4. **Attack 4 — Low bit $u \in \{0..4\} \setminus S_{\mathrm{obs}}$ hiding in $S_{\mathrm{guess}}$ or $S_{\mathrm{mix}}$ (`R57a` and `R58b`):**
   - If $u \in S_{\mathrm{guess}}$ and $\alpha_0 = w_a \oplus o_u$ ($i_0 = u$), then on every seed setting all of $S_{\mathrm{guess}}$ to $1$ (including $w_u = 1$), $o_u = w_u = 1$, so on `32..63` we get $\alpha_0 = 1 \oplus 1 = 0$, defeating `seed64` all-ones forcing! *Resolution:* Test at $w = \mathrm{allOnes}_{64} \oplus 2^a$, where all $S_{\mathrm{guess}}$ bits (including $u$) are $1$, $o_u = 1$, and $w_a = 0$, yielding $\alpha_0 = 0 \oplus 1 = 1$.
   - If $u = a \in S_{\mathrm{mix}}$ in `R57a`, a mixed gate $r_0 = o_u \wedge \alpha_0$ CAN genuinely output $w_u$ (e.g. if $\alpha_0 = 1$ whenever $w_u = 1$)! *Resolution:* Because $r_0 = w_u = o_u$ acts as an obs input, shifting to $(r_1, r_2)$ yields two extra guess wires for high bits $b, c_{\mathrm{out}} \ge 5$.
   - In `R58b` ($|G_{\mathrm{mix}}| = 3$, $r_0$ unused), $r_0 = o_u \oplus w_{m_0}$ and $r_1 = r_0 \oplus w_{m_0} = o_u = w_u$ CAN genuinely output $w_u$ in 2 mixed gates! *Resolution:* Since $u$ is the unique missing low bit, $r_2$ must output a high bit $b \ge 5$ with all $S_{\mathrm{guess}}$ bits $\ge 5$ and $r_1 = o_u$ acting as an obs wire, killed immediately by `gate1_covered_impossible`.
   - In `R58b` ($r_0$ reads $r' \in G_{\mathrm{obs}}$), $o_a \oplus o_m = w_a \oplus w_m$ WOULD hold if both $a, m < 5$! *Resolution:* $|G_{\mathrm{obs}}| \ge 1 \implies |G_{\mathrm{mix}}| \le 2 \implies |S_{\mathrm{obs}}| = 4$, leaving only ONE low bit outside $S_{\mathrm{obs}}$, so $a \neq m$ forces $a \ge 5 \vee m \ge 5$.

5. **Attack 5 — `R57b.4` Choice (1, 2) ($j_0 \notin J$) evasion via $r_1 = w_m \oplus (o_{i_0} \wedge j_0)$ or $o_{i_0} \wedge j_0 = w_a \oplus w_k$:**
   - For $D \ge 59$, $r_1 = w_m \oplus (o_{i_0} \wedge j_0)$ evaluates to $1 \oplus 0 = 1 = w_a$ on ALL 32 upper seeds `32..63`! *Resolution:* Compare $w_0 = \mathrm{allOnes}_{64} \oplus 2^a$ vs $w_1 = \mathrm{allOnes}_{64}$: all 57 bits of $J$ are $1$ on both, forcing $j_0 = 0 \implies r_1(w_0) = r_1(w_1)$ despite $w_a(w_0) \neq w_a(w_1)$.
   - For $D = 58$, $o_{i_0} \wedge j_0 = w_a \oplus w_k$ cannot be refuted on `seed64` alone (since $w_a = w_k$ on `seed64`). *Resolution:* Incorporate $r_2$ ($w_b$): $j_0 = w_b \oplus w_a$ or $w_b \oplus w_a \oplus w_k$ fails at $w = 2^a + 2^b$ ($0 = 1$), while $j_0 = w_b \oplus o_l$ gives $o_{i_0} \wedge (w_b \oplus o_l) = w_a \oplus w_k$, contradicted on $0..31$ where $o_{i_0} = o_l = 1$ (`pair_pattern_lo`).

6. **Attack 6 — Syntactic support vs. semantic value (`const false` gates) & degenerate `c.size ∈ {0, 1, 2}` / `rs` with `0` or `1`:**
   - Checked `o_p ∧ false = false` in `R58a.1` Case 2 and `j ∧ false = false` in `R58a.2`: both fail at $2^b$ or `obs_ne_highBit`.
   - Checked `c.size = 0` ($5 + 58 + 0 = 63 < 64$, impossible), `c.size = 1` (only `R58a.1` with 0 earlier gates), `c.size = 2` (covered by `R57b.1`, `R58a.1`/`2`, `R58b.2`), and `rs` containing `1`s or `0` ($rs.\mathrm{prod} \ge 2^{56} > 0$ rules out `0`; `[s3]` holds for all `rs : List ℕ`, verified on `[]`, `[1]`, `[1, 3, 5, 1]`).

## 6. Freshness & Anti-Recycling Audit

- **Prior failed subgoals (§6 of `context.md`):** None (0 prior proof attempts, 0 prior decomposition attempts).
- **Unproved sibling citations:** None (`get_accessible_nodes` returned an empty set; all `[CITE]` targets are verified `public` declarations in `Minecraft/Decoration/SeedSpace.lean`, `Minecraft/Computability/Unranker.lean`, `Minecraft/Computability/CircuitIR.lean`, `Cslib.Circuits`, and Mathlib).
- **Anti-procrastination & massive simplification:** Every one of the six `[LEMMA]` subgoals (`[s2]`–`[s7]`) eliminates an orthogonal mathematical domain (concrete empirical certificate; pure mixed-radix arithmetic; 3-gate obs-only exclusion; and the three disjoint guess-cardinality regimes `58`, `57`, `56`), so no child restates or defers the parent goal.

## 7. Open Risks

1. **Kernel evaluation time for 2080-pair `orMaskList` checks in `[s2]`:** `triple_not_imp_hi` (2080 passes), `triple_and_xor_not_zero` (2016 passes), and `triple_and_sep6` (2080 passes) each run ~133k bit operations under `decide +kernel`. If a single universal `∀ c d : Fin 64, c ≤ d → ...` hits default `maxHeartbeats` (note we must not raise `maxHeartbeats` file-wide), the formalizer of `[s2]` can split the outer `c : Fin 64` quantifier into 4 batches of 16 (matching `obsTable_eq_00_16`..`48_64`), keeping each `decide +kernel` lemma tiny and fast.
2. **Proof length of `[s6]` (`regime_card57_impossible`):** While `[s6]` is strictly smaller than the root and completely decoupled from `[s2]`–`[s5]` and `[s7]`, it combines `R57a` and the four subcases of `R57b`. Its child planner/formalizer should split `[s6]` into 4–5 parallel child lemmas (`R57a`, `R57b.1+2`, `R57b.3`, `R57b.4`) rather than attempting to prove all of `[s6]` inline in one file.
3. **Mathlib lemma naming under offline search:** `lean_search_tool_bin` and `lean_verifier_tool_bin` were unavailable in this sandbox (no network / no configured verifier server), so Mathlib lemma names were verified directly against the compiling repository sources (`Minecraft/Decoration/Example_1_0.lean`, `SeedSpace.lean`, `Unranker.lean`, `CircuitIR.lean`). All cited names appear verbatim in those compiling files.
