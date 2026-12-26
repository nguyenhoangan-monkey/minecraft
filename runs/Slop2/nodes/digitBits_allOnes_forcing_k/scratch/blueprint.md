# Blueprint: digitBits_allOnes_forcing_k
Revision: 1

## 1. Statement
We must prove:
```lean
theorem digitBits_allOnes_forcing_k (rs : List ℕ) (M k : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hle : rs.prod ≤ 2 ^ (M + k)) (hcard : J.card = M) :
    digitWidth rs ≤ M + k ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        (Finset.univ.filter (fun e : Fin (digitWidth rs) =>
          e ∉ J ∧ digitBits rs g e = true)).card < k
```
In plain mathematics: let $rs = [r_1, \dots, r_t]$ be a list of natural-number mixed-radix bases with product $P = \prod_{i=1}^t r_i$ and binary encoding width $W = \mathrm{digitWidth}(rs) = \sum_{i=1}^t \lceil \log_2 r_i \rceil$ (where $\mathrm{Nat.clog}\ 2\ 0 = \mathrm{Nat.clog}\ 2\ 1 = 0$), and let $\mathrm{digitBits}\ rs\ g : \mathrm{Fin}\ W \to \mathrm{Bool}$ be the concatenation of the $\lceil \log_2 r_i \rceil$-bit little-endian binary representations of the mixed-radix digits of $g \in \{0, \dots, P - 1\}$. Let $M, k \in \mathbb{N}$ and let $J \subseteq \mathrm{Fin}\ W$ have cardinality $|J| = M$. If $P \le 2^{M + k}$, then either $W \le M + k$, or for every $g \in \mathrm{Fin}\ P$ whose encoded bits are all `true` on $J$, strictly fewer than $k$ encoded bits outside $J$ are `true`.

This matches the formal Lean signature in §2 exactly with zero differences.

**Calibration**: This is one clean, self-contained elementary lemma of textbook/easy-contest difficulty, directly generalizing the ~115-line `digitBits_allOnes_forcing` ($k = 1$) proof in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean#L302-L443) from slack $1$ to arbitrary slack $k \in \mathbb{N}$. Every intermediate step is a short (10–35 line) elementary induction or counting argument on $\mathbb{N}$ and `Finset`, so it requires **zero** `[LEMMA]` child subgoals and should be formalized directly as a leaf node.

## 2. Strategy
The single mathematical idea is a **multiplicative Hamming-weight capacity bound** on mixed-radix encodings (`digitBits_support_bound`, adapted from [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean#L302-L443)):
1. For a single natural $d$ and width $c$, having $h$ one-bits among the low $c$ bits forces $d \bmod 2^c \ge 2^h - 1$, i.e., $2^h \le (d \bmod 2^c) + 1$ (proved by induction on $c$ peeling bit $c$).
2. For a single digit $d < r$ encoded in $c = \mathrm{Nat.clog}\ 2\ r$ bits, this yields $2^h \le r$, and if any of the $c$ bits is `false` ($h < c$), the defining property of `Nat.clog` strengthens this to the strict inequality $2^h < r$.
3. Multiplying across all digits of `rs` by structural induction shows that if $S = \{x \in \mathrm{Fin}\ W \mid \mathrm{digitBits}\ rs\ g\ x = \mathrm{true}\}$, then $2^{|S|} \le rs.\mathrm{prod}$, with strict inequality $2^{|S|} < rs.\mathrm{prod}$ whenever $|S| < W$.
4. Finally, when $W > M + k$ and $g$ is all-ones on $J$, the set $E = \{e \notin J \mid \mathrm{digitBits}\ rs\ g\ e = \mathrm{true}\}$ is disjoint from $J$ and satisfies $J \cup E \subseteq S$ (in fact $J \sqcup E = S$), so $M + |E| \le |S|$. Assuming $|E| \ge k$ gives $|S| \ge M + k$, which contradicts $rs.\mathrm{prod} \le 2^{M + k}$ via $2^{M+k} < 2^{|S|} \le rs.\mathrm{prod}$ (if $|S| > M + k$) or via the strict branch $2^{M+k} = 2^{|S|} < rs.\mathrm{prod}$ (if $|S| = M + k < W$).

## 3. Proof

Throughout, `digitWidth`, `digitBits`, `digitBits_cons_castAdd`, and `digitBits_cons_natAdd` are the public definitions and lemmas in [Minecraft/Computability/Unranker.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Computability/Unranker.lean#L616-L634). Steps `s1`–`s4` follow [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean#L302-L405) verbatim, and `s5` generalizes lines 414–443 from $k = 1$ to arbitrary $k : \mathbb{N}$.

1. [s1] [ELEM] Prove `two_pow_card_testBit_le`: for all $c, d \in \mathbb{N}$, letting $T(c, d) := \{i : \mathrm{Fin}\ c \mid d.\mathrm{testBit}\ i.\mathrm{val} = \mathrm{true}\}$, we have $2^{|T(c, d)|} \le (d \bmod 2^c) + 1$.

   Proceed by induction on $c$:
   - **Base case ($c = 0$)**: $\mathrm{Fin}\ 0$ is empty, so by `Finset.card_filter` and `Fin.sum_univ_zero`, $|T(0, d)| = 0$. Thus $2^0 = 1 \le (d \bmod 2^0) + 1$ (`Nat.le_add_left`).
   - **Inductive step ($c \to c + 1$)**: Assume the induction hypothesis $\mathrm{ih} : 2^{|T(c, d)|} \le (d \bmod 2^c) + 1$.
     Split the cardinality over $\mathrm{Fin}(c + 1)$ at the top index $c$ via `Finset.card_filter` and `Fin.sum_univ_castSucc`:
     $$|T(c + 1, d)| = |T(c, d)| + \begin{cases} 1 & \text{if } d.\mathrm{testBit}\ c = \mathrm{true}, \\ 0 & \text{otherwise.} \end{cases}$$
     By `Nat.mod_pow_succ` and `Nat.testBit_eq_decide_div_mod_eq`,
     $$d \bmod 2^{c + 1} = (d \bmod 2^c) + 2^c \cdot \bigl((d / 2^c) \bmod 2\bigr), \qquad d.\mathrm{testBit}\ c = \mathrm{decide}\bigl((d / 2^c) \bmod 2 = 1\bigr).$$
     Case split on $(d / 2^c) \bmod 2 \in \{0, 1\}$ (`Nat.mod_two_eq_zero_or_one`):
     - If $(d / 2^c) \bmod 2 = 0$: then $d.\mathrm{testBit}\ c = \mathrm{false}$, $|T(c + 1, d)| = |T(c, d)|$, and $d \bmod 2^{c + 1} = d \bmod 2^c$, so the goal is literally $\mathrm{ih}$.
     - If $(d / 2^c) \bmod 2 = 1$: then $d.\mathrm{testBit}\ c = \mathrm{true}$, $|T(c + 1, d)| = |T(c, d)| + 1$, and $d \bmod 2^{c + 1} = (d \bmod 2^c) + 2^c$. Since $2^c > 0$, we have $d \bmod 2^c < 2^c$, so $(d \bmod 2^c) + 1 \le 2^c$, and hence by $\mathrm{ih}$ also $2^{|T(c, d)|} \le 2^c$. Adding $\mathrm{ih}$ and $2^{|T(c, d)|} \le 2^c$ yields
       $$2^{|T(c, d)| + 1} = 2 \cdot 2^{|T(c, d)|} \le \bigl((d \bmod 2^c) + 1\bigr) + 2^c = \bigl((d \bmod 2^c) + 2^c\bigr) + 1 = (d \bmod 2^{c + 1}) + 1.$$

2. [s2] [ELEM] Prove `digit_two_pow_card_testBit_bound`: for all $r, d \in \mathbb{N}$ with $d < r$, letting $c := \mathrm{Nat.clog}\ 2\ r$ and $T_r(d) := \{i : \mathrm{Fin}\ c \mid d.\mathrm{testBit}\ i.\mathrm{val} = \mathrm{true}\}$, we have $2^{|T_r(d)|} \le r$ and ($|T_r(d)| < c \implies 2^{|T_r(d)|} < r$).

   - **Non-strict bound**: By `s1` (`two_pow_card_testBit_le (Nat.clog 2 r) d`), $2^{|T_r(d)|} \le (d \bmod 2^c) + 1$. By `Nat.mod_le`, $d \bmod 2^c \le d$, and since $d < r$, we have $d + 1 \le r$. Combining these gives $2^{|T_r(d)|} \le r$.
   - **Strict bound**: If $|T_r(d)| < \mathrm{Nat.clog}\ 2\ r$, then `Nat.lt_clog_iff_pow_lt Nat.one_lt_two` directly gives $2^{|T_r(d)|} < r$.

3. [s3] [ELEM] Prove `digitBits_trueBits_card_cons`: for all $r \in \mathbb{N}$, $rs : \mathrm{List}\ \mathbb{N}$, and $g : \mathrm{Fin}\ (r :: rs).\mathrm{prod}$,
   $$\bigl|\{e : \mathrm{Fin}(\mathrm{digitWidth}(r :: rs)) \mid \mathrm{digitBits}(r :: rs)\ g\ e = \mathrm{true}\}\bigr|$$
   $$= \bigl|\{i : \mathrm{Fin}(\mathrm{Nat.clog}\ 2\ r) \mid (g.\mathrm{val} / rs.\mathrm{prod}).\mathrm{testBit}\ i.\mathrm{val} = \mathrm{true}\}\bigr| + \bigl|\{j : \mathrm{Fin}(\mathrm{digitWidth}\ rs) \mid \mathrm{digitBits}\ rs\ (\mathrm{Fin.modNat}\ (m := r)\ g)\ j = \mathrm{true}\}\bigr|.$$

   Convert all three filtered cardinalities into indicator sums via `Finset.card_filter`. Since $\mathrm{digitWidth}(r :: rs) = \mathrm{Nat.clog}\ 2\ r + \mathrm{digitWidth}\ rs$ by definition, apply `Fin.sum_univ_add` with $a = \mathrm{Nat.clog}\ 2\ r$ and $b = \mathrm{digitWidth}\ rs$ to split the left-hand sum into a sum over `Fin.castAdd (digitWidth rs) i` and a sum over `Fin.natAdd (Nat.clog 2 r) j`. Rewrite the two summands using `[CITE]` `digitBits_cons_castAdd` and `digitBits_cons_natAdd` ([Minecraft/Computability/Unranker.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Computability/Unranker.lean#L625-L633)).

4. [s4] [ELEM] Prove `digitBits_support_bound`: for all $rs : \mathrm{List}\ \mathbb{N}$ and $g : \mathrm{Fin}\ rs.\mathrm{prod}$, letting $S(rs, g) := \{e : \mathrm{Fin}(\mathrm{digitWidth}\ rs) \mid \mathrm{digitBits}\ rs\ g\ e = \mathrm{true}\}$, we have
   $$2^{|S(rs, g)|} \le rs.\mathrm{prod} \quad\land\quad \bigl(|S(rs, g)| < \mathrm{digitWidth}\ rs \implies 2^{|S(rs, g)|} < rs.\mathrm{prod}\bigr).$$

   Proceed by structural induction on `rs`:
   - **Base case (`rs = []`)**: Since $\mathrm{digitWidth}\ [] = 0$, every element $x : \mathrm{Fin}\ 0$ is impossible (`x.elim0`), so $S([], g) = \emptyset$ (`Finset.card_eq_zero`, `Finset.eq_empty_of_forall_notMem`) and $|S([], g)| = 0$. Then $2^0 = 1 \le 1 = [].\mathrm{prod}$, and $|S([], g)| < 0$ is impossible (`Nat.lt_irrefl 0`).
   - **Inductive step (`r :: rs`)**: Let $g : \mathrm{Fin}\ (r :: rs).\mathrm{prod}$.
     1. By `List.prod_cons`, $(r :: rs).\mathrm{prod} = r \cdot rs.\mathrm{prod}$, so $g.\mathrm{val} < r \cdot rs.\mathrm{prod}$.
     2. Deduce $0 < rs.\mathrm{prod}$: if $rs.\mathrm{prod} = 0$, then $g.\mathrm{val} < r \cdot 0 = 0$, impossible.
     3. Let $d := g.\mathrm{val} / rs.\mathrm{prod}$. By `Nat.div_lt_iff_lt_mul` (using $0 < rs.\mathrm{prod}$), $d < r$, which also implies $0 < r$.
     4. Let $c := \mathrm{Nat.clog}\ 2\ r$, $h := |\{i : \mathrm{Fin}\ c \mid d.\mathrm{testBit}\ i.\mathrm{val} = \mathrm{true}\}|$, $g' := \mathrm{Fin.modNat}\ (m := r)\ g : \mathrm{Fin}\ rs.\mathrm{prod}$, and $t := |S(rs, g')|$.
     5. Apply `s2` to $(r, d)$ to obtain $h_1 : 2^h \le r$ and $h_2 : h < c \implies 2^h < r$.
     6. Apply the induction hypothesis to $g'$ to obtain $t_1 : 2^t \le rs.\mathrm{prod}$ and $t_2 : t < \mathrm{digitWidth}\ rs \implies 2^t < rs.\mathrm{prod}$.
     7. By `s3` and `pow_add`, $|S(r :: rs, g)| = h + t$ and $2^{|S(r :: rs, g)|} = 2^h \cdot 2^t$.
     8. **Non-strict bound**: By `Nat.mul_le_mul h₁ t₁`, $2^h \cdot 2^t \le r \cdot rs.\mathrm{prod} = (r :: rs).\mathrm{prod}$.
     9. **Strict bound**: Assume $h + t < \mathrm{digitWidth}(r :: rs) = c + \mathrm{digitWidth}\ rs$. Split via `Nat.lt_or_ge h c`:
        - If $h < c$: `h₂` gives $2^h < r$, and combining with $t_1 : 2^t \le rs.\mathrm{prod}$ and $0 < rs.\mathrm{prod}$ via `Nat.mul_lt_mul_of_lt_of_le` gives $2^h \cdot 2^t < r \cdot rs.\mathrm{prod} = (r :: rs).\mathrm{prod}$.
        - If $c \le h$: then $h + t < c + \mathrm{digitWidth}\ rs$ forces $t < \mathrm{digitWidth}\ rs$, so `t₂` gives $2^t < rs.\mathrm{prod}$; combining with $h_1 : 2^h \le r$ and $0 < r$ via `Nat.mul_lt_mul_of_le_of_lt` gives $2^h \cdot 2^t < r \cdot rs.\mathrm{prod} = (r :: rs).\mathrm{prod}$.

5. [s5] [ELEM] Close `digitBits_allOnes_forcing_k` from `s4` using the disjoint decomposition of true bits into $J$ and $E$.

   Case split on `hW : digitWidth rs ≤ M + k`:
   - If `digitWidth rs ≤ M + k`: discharge the left disjunct immediately (`Or.inl hW`).
   - Otherwise `M + k < digitWidth rs`: prove the right disjunct (`Or.inr`). Fix $g : \mathrm{Fin}\ rs.\mathrm{prod}$ and `hg : ∀ j ∈ J, digitBits rs g j = true`. Define:
     $$S := \mathrm{Finset.univ.filter}\ (\lambda x : \mathrm{Fin}(\mathrm{digitWidth}\ rs) \Rightarrow \mathrm{digitBits}\ rs\ g\ x = \mathrm{true}),$$
     $$E := \mathrm{Finset.univ.filter}\ (\lambda e : \mathrm{Fin}(\mathrm{digitWidth}\ rs) \Rightarrow e \notin J \land \mathrm{digitBits}\ rs\ g\ e = \mathrm{true}).$$
     1. **Disjointness**: `Disjoint J E` holds by `Finset.disjoint_left`, because any $x \in E$ satisfies $x \notin J$ (`Finset.mem_filter`).
     2. **Subset inclusion**: $J \cup E \subseteq S$ holds by `Finset.union_subset`:
        - If $j \in J$, then `hg j hj` gives $\mathrm{digitBits}\ rs\ g\ j = \mathrm{true}$, so $j \in S$.
        - If $e \in E$, then `Finset.mem_filter` gives $\mathrm{digitBits}\ rs\ g\ e = \mathrm{true}$, so $e \in S$.
        (In fact $J \cup E = S$, so $|S| = M + |E|$.)
     3. **Cardinality bound**: By `Finset.card_le_card`, `Finset.card_union_of_disjoint`, and `hcard : J.card = M`,
        $$M + |E| = |J| + |E| = |J \cup E| \le |S|.$$
     4. **Contradiction from $|E| \ge k$**: Suppose for contradiction $k \le |E|$ (`by_contra hge`; then $M + k \le |S|$). Obtain `⟨h1, h2⟩ := digitBits_support_bound rs g` from `s4` (`h1 : 2 ^ |S| ≤ rs.prod`, `h2 : |S| < digitWidth rs → 2 ^ |S| < rs.prod`). Split on `Nat.lt_or_ge (M + k) |S|`:
        - **If $M + k < |S|$**: By `Nat.pow_lt_pow_right Nat.one_lt_two`, $2^{M + k} < 2^{|S|}$. Together with `h1 : 2 ^ |S| ≤ rs.prod` and `hle : rs.prod ≤ 2 ^ (M + k)`, we obtain $2^{M + k} < 2^{M + k}$, contradiction.
        - **If $|S| \le M + k$**: Together with $M + k \le |S|$ this forces $|S| = M + k$. Since $M + k < \mathrm{digitWidth}\ rs$, we have $|S| < \mathrm{digitWidth}\ rs$, so `h2` gives $2^{M + k} = 2^{|S|} < rs.\mathrm{prod} \le 2^{M + k}$, contradiction.
     Hence $|E| < k$, closing the theorem.

## 4. Supporting Evidence & Positive Test Cases

We verified all intermediate lemmas (`s1`, `s2`, `s4`) and the target theorem (`s5`) exhaustively via `scratch/test_forcing.py`:
- **Test 1 (`s1`, `two_pow_card_testBit_le`)**: Verified for all $c \in \{0, \dots, 6\}$ and all $d \in \{0, \dots, 99\}$ (700/700 passed). Tightness check: for $c = 3, d = 7 = 111_2$, $|T(3, 7)| = 3$, $2^3 = 8 = (7 \bmod 8) + 1$.
- **Test 2 (`s2`, `digit_two_pow_card_testBit_bound`)**: Verified for all $r \in \{1, \dots, 40\}$ and all $d \in \{0, \dots, r - 1\}$ (820/820 passed).
- **Test 3 (`s4` & `s5`, exhaustive check)**: Verified across 27 diverse base lists `rs` (including `[]`, `[0]`, `[1]`, `[1, 1]`, `[2]`..`[8]`, `[1, 3]`, `[3, 1]`, `[3, 3]`, `[3, 5]`, `[3, 7]`, `[5, 5]`, `[2, 3, 5]`, `[3, 3, 3]`, `[1, 3, 5, 1]`, `[0, 3, 5]`, `[3, 0, 5]`), all $0 \le M \le \mathrm{digitWidth}\ rs$, all $k \in \{0, 1, 2, 3, 4\}$ satisfying $rs.\mathrm{prod} \le 2^{M + k}$, and all $\binom{W}{M}$ subsets $J$: **1,954 / 1,954 instances passed with 0 counterexamples**.

### Concrete Table 1: $rs = [3, 5]$ ($rs.\mathrm{prod} = 15$, $\mathrm{digitWidth} = 2 + 3 = 5$)
Each $g \in \mathrm{Fin}\ 15$ decomposes into $d_1 = g / 5 < 3$ (2 bits: positions $0, 1$) and $d_2 = g \bmod 5 < 5$ (3 bits: positions $2, 3, 4$):

| $g$ | $d_1$ (bits $0,1$) | $d_2$ (bits $2,3,4$) | $|S|$ | $2^{|S|}$ vs $15$ |
|---:|:---:|:---:|---:|:---:|
| 0 | `0` (`00`) | `0` (`000`) | 0 | $1 < 15$ |
| 1 | `0` (`00`) | `1` (`100`) | 1 | $2 < 15$ |
| 2 | `0` (`00`) | `2` (`010`) | 1 | $2 < 15$ |
| 3 | `0` (`00`) | `3` (`110`) | 2 | $4 < 15$ |
| 4 | `0` (`00`) | `4` (`001`) | 1 | $2 < 15$ |
| 5 | `1` (`10`) | `0` (`000`) | 1 | $2 < 15$ |
| 6 | `1` (`10`) | `1` (`100`) | 2 | $4 < 15$ |
| 7 | `1` (`10`) | `2` (`010`) | 2 | $4 < 15$ |
| 8 | `1` (`10`) | `3` (`110`) | 3 | $8 < 15$ |
| 9 | `1` (`10`) | `4` (`001`) | 2 | $4 < 15$ |
| 10 | `2` (`01`) | `0` (`000`) | 1 | $2 < 15$ |
| 11 | `2` (`01`) | `1` (`100`) | 2 | $4 < 15$ |
| 12 | `2` (`01`) | `2` (`010`) | 2 | $4 < 15$ |
| 13 | `2` (`01`) | `3` (`110`) | 3 | $8 < 15$ |
| 14 | `2` (`01`) | `4` (`001`) | 2 | $4 < 15$ |

Checking `digitBits_allOnes_forcing_k` on $rs = [3, 5]$ ($15 \le 2^4$, $W = 5 > 4$):
- **$M = 3, k = 1, J = \{0, 2, 3\}$**: Only $g = 8$ (`10110`) is all-ones on $J$, and $|E| = 0 < 1 = k$ (sharp).
- **$M = 2, k = 2, J = \{0, 2\}$**: $g \in \{6, 8\}$ are all-ones on $J$; $g = 8$ (`10110`) has $E = \{3\}$, so $|E| = 1 < 2 = k$ (sharp!).
- **$M = 1, k = 3, J = \{0\}$**: $g = 8$ (`10110`) has $E = \{2, 3\}$, so $|E| = 2 < 3 = k$ (sharp!).
- **$M = 4, k = 0, J = \{0, 1, 2, 3\}$**: No $g \in \mathrm{Fin}\ 15$ is all-ones on $J$ (max $|S| = 3 < 4$), so the right disjunct holds vacuously!

### Concrete Table 2: $rs = [3, 3, 3]$ ($rs.\mathrm{prod} = 27 \le 2^5 = 32$, $\mathrm{digitWidth} = 6 > 5$)
Every digit $d \in \{0, 1, 2\}$ has at most $1$ one-bit, so $\max_{g \in \mathrm{Fin}\ 27} |S(rs, g)| = 3$, achieved by 8 elements ($g \in \{13, 14, 16, 17, 22, 23, 25, 26\}$, e.g. $g = 13 \mapsto \texttt{101010}$ with $2^3 = 8 < 27$). For $M = 3, k = 2, J = \{0, 2, 4\}$: $g = 13$ is all-ones on $J$ and has $|E| = 0 < 2 = k$.

## 5. Adversarial Refutation & Falsification Attempts

1. **Attack 1: Degenerate slack $k = 0$ (where $|E| < 0$ is impossible for any $g$)**.
   - *Attempt*: Take $rs = [3, 5]$ ($rs.\mathrm{prod} = 15 \le 2^{4 + 0}$, $\mathrm{digitWidth} = 5 > 4$), $M = 4, k = 0$, $J = \{0, 1, 2, 3\}$. Left disjunct $5 \le 4$ is false, and right disjunct demands $|E| < 0$ for every all-ones-on-$J$ witness $g$.
   - *Result*: Avoided! If such a $g$ existed, $|S| \ge M = 4$. Since $4 < 5 = \mathrm{digitWidth}$, `digitBits_support_bound` forces $16 = 2^4 < 15$, contradiction (either via $|S| > 4$ or via the strict branch at $|S| = 4$). Thus no such $g$ exists, and the implication holds vacuously. Crucially, `s5` never subtracts $1$ from $k$ or divides by $k$, so the proof works verbatim for $k = 0$.

2. **Attack 2: Zero base $0 \in rs$ (e.g., $rs = [3, 0, 5]$ or $rs = [0, 3]$)**.
   - *Attempt*: With $rs = [3, 0, 5]$, $rs.\mathrm{prod} = 0 \le 2^{M + k}$ while $\mathrm{digitWidth} = 2 + 0 + 3 = 5$, so we can make $W > M + k$ (e.g., $M = 2, k = 1$). Could `s4` divide by `rs.prod = 0` or fail on $r = 0$?
   - *Result*: Avoided! In `s4`, $g : \mathrm{Fin}\ (r :: rs).\mathrm{prod}$ provides $g.\mathrm{val} < r \cdot rs.\mathrm{prod}$. If $rs.\mathrm{prod} = 0$ (zero in tail), $g.\mathrm{val} < 0$ is immediately absurd before any division. If $r = 0$ (zero at head), then $g.\mathrm{val} < 0 \cdot rs.\mathrm{prod} = 0$, again immediately absurd. Thus `0 ∈ rs` makes `Fin rs.prod` empty and is handled cleanly without extra hypotheses.

3. **Attack 3: Unit base $1 \in rs$ (e.g., $rs = [1, 3, 5, 1]$)**.
   - *Attempt*: Here `Nat.clog 2 1 = 0`, so the head digit has width $c = 0$, $h = 0$, and $h < c$ is false. Could the strict branch in `s4` fail when $r = 1$?
   - *Result*: Avoided! Since $d < 1 \implies d = 0$ and $0 < 1 = r$, the $c \le h$ branch of `s4` triggers cleanly: $h + t = 0 + t < 0 + \mathrm{digitWidth}\ rs \implies t < \mathrm{digitWidth}\ rs$, and `Nat.mul_lt_mul_of_le_of_lt` uses $2^0 \le 1$, $2^t < rs.\mathrm{prod}$, and $0 < 1$ to yield $1 \cdot 2^t < 1 \cdot rs.\mathrm{prod}$.

4. **Attack 4: Empty list `rs = []` and empty subset $J = \emptyset$ ($M = 0$)**.
   - *Attempt*: `rs = []` has `rs.prod = 1`, `digitWidth = 0`, forcing $M = 0$.
   - *Result*: `digitWidth [] = 0 ≤ 0 + k` immediately discharges `Or.inl`. For nonempty `rs` with $M = 0$ (e.g., $rs = [3, 5], M = 0, k = 4$), $J = \emptyset$ gives $J \cap E = \emptyset$ and $0 + |E| = |S|$; `s5` works with zero special cases.

5. **Attack 5: Exact power-of-two product $rs.\mathrm{prod} = 2^{M + k}$**.
   - *Attempt*: Take $rs = [4, 4]$ ($rs.\mathrm{prod} = 16 = 2^{2 + 2}$, $\mathrm{digitWidth} = 4$), $M = 2, k = 2$, $J = \{0, 1\}$. For $g = 15$ (`1111`), $|E| = 2 \not< 2$.
   - *Result*: Here `digitWidth rs = 4 ≤ 2 + 2`, so the left disjunct `Or.inl` holds! This confirms that the left disjunct `digitWidth rs ≤ M + k` is genuinely necessary and cannot be dropped.

6. **Attack 6: Missing strictness in `digitBits_support_bound` (if only $2^{|S|} \le rs.\mathrm{prod}$ were proved)**.
   - *Attempt*: Suppose one dropped the strict branch ($|S| < W \implies 2^{|S|} < rs.\mathrm{prod}$) and tried to prove `s5` from $2^{|S|} \le rs.\mathrm{prod}$ alone.
   - *Result*: At $|S| = M + k$ and $rs.\mathrm{prod} = 2^{M + k}$, $2^{|S|} \le rs.\mathrm{prod} \le 2^{M + k}$ would give NO contradiction! The strict branch of `s4` (powered by `Nat.lt_clog_iff_pow_lt` in `s2`) is essential precisely to rule out $|S| = M + k < W$.

## 6. Freshness & Anti-Recycling Audit
- Section 6 of `context.md` has 0 prior decomposition attempts and 0 retired subgoals.
- This blueprint proposes 0 `[LEMMA]` child subgoals (it is a direct leaf proof) and cites zero unproved sibling nodes from other branches.
- All cited project lemmas (`digitBits_cons_castAdd`, `digitBits_cons_natAdd`) are already `public` and kernel-proved in `Minecraft/Computability/Unranker.lean`, and all cited Mathlib lemmas (`Finset.card_filter`, `Fin.sum_univ_zero`, `Fin.sum_univ_castSucc`, `Fin.sum_univ_add`, `Nat.mod_pow_succ`, `Nat.testBit_eq_decide_div_mod_eq`, `Nat.mod_two_eq_zero_or_one`, `Nat.lt_clog_iff_pow_lt`, `Nat.mod_le`, `Nat.mul_le_mul`, `Nat.mul_lt_mul_of_lt_of_le`, `Nat.mul_lt_mul_of_le_of_lt`, `Nat.div_lt_iff_lt_mul`, `Finset.card_union_of_disjoint`, `Finset.disjoint_left`, `Finset.union_subset`, `Finset.card_le_card`, `Nat.pow_lt_pow_right`) are standard Mathlib/Init lemmas (nearly all verified verbatim in `Minecraft/Decoration/Example_1_0.lean` lines 302–443).

## 7. Open Risks
- **Environment/import check for `Finset.card_union_of_disjoint` / `Nat.lt_clog_iff_pow_lt`**: Neither `lean_search_tool_bin` (no network in sandbox) nor `lean_verifier_tool_bin` (`lake` not on sandbox PATH) could run live during planning, so exact import paths in the formalizer's scaffold were checked by reading `Minecraft/Decoration/Example_1_0.lean` (lines 302–443) and `Minecraft/Computability/Unranker.lean` (lines 616–634). Every lemma in `s1`–`s4` appears verbatim in `Example_1_0.lean` with identical Lean 4.37/Mathlib names; in `s5`, if `Finset.card_union_of_disjoint` ever requires a slightly different argument order, an equivalent alternative using only `Finset.card_filter_add_card_filter_not` (already used in `regime_card57_impossible` in `context.md` line 103) is: split `S` by `(· ∈ J)` to get `|S.filter (· ∈ J)| + |S.filter (· ∉ J)| = |S|`, note `J ⊆ S.filter (· ∈ J)` and `E ⊆ S.filter (· ∉ J)`, hence `M + |E| ≤ |S|`.
