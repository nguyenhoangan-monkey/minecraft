# Prover Notes: `digitBits_allOnes_forcing_k`

## Mathematical Idea
**Multiplicative Hamming-weight capacity bound** on mixed-radix binary encodings (`digitBits`), combined with a disjoint-union cardinality count on the set of true bits.

We want to prove: given `rs : List ℕ`, `M k : ℕ`, `J : Finset (Fin (digitWidth rs))` with `rs.prod ≤ 2 ^ (M + k)` and `J.card = M`, either
1. `digitWidth rs ≤ M + k`, or
2. for every `g : Fin rs.prod` with `∀ j ∈ J, digitBits rs g j = true`, the set `E := Finset.univ.filter (fun e => e ∉ J ∧ digitBits rs g e = true)` satisfies `E.card < k`.

## Closed Informal Proof

### Step 1 (`two_pow_card_testBit_le`)
Claim: For all $c, d \in \mathbb{N}$, letting $T(c, d) = \{i : \mathrm{Fin}\ c \mid d.\mathrm{testBit}\ i.\mathrm{val} = \mathrm{true}\}$, we have $2^{|T(c, d)|} \le (d \bmod 2^c) + 1$.

Proof by induction on $c$:
- Base case $c = 0$: $\mathrm{Fin}\ 0$ is empty, so $|T(0, d)| = 0$, and $2^0 = 1 \le (d \bmod 2^0) + 1$.
- Inductive step $c \to c + 1$: Partitioning $\mathrm{Fin}(c + 1)$ into `castSucc` and `last` gives
  $|T(c + 1, d)| = |T(c, d)| + \mathbf{1}_{d.\mathrm{testBit}\ c = \mathrm{true}}$.
  By `Nat.mod_pow_succ`, $d \bmod 2^{c+1} = d \bmod 2^c + 2^c \cdot ((d / 2^c) \bmod 2)$, and by `Nat.testBit_eq_decide_div_mod_eq`, $d.\mathrm{testBit}\ c = \mathrm{decide}((d / 2^c) \bmod 2 = 1)$.
  - If $(d / 2^c) \bmod 2 = 0$: $|T(c + 1, d)| = |T(c, d)|$ and $d \bmod 2^{c+1} = d \bmod 2^c$, so the claim follows directly from IH.
  - If $(d / 2^c) \bmod 2 = 1$: $|T(c + 1, d)| = |T(c, d)| + 1$ and $d \bmod 2^{c+1} = d \bmod 2^c + 2^c$.
    Since $2^c > 0$, $d \bmod 2^c < 2^c$, so $(d \bmod 2^c) + 1 \le 2^c$, and by IH $2^{|T(c, d)|} \le (d \bmod 2^c) + 1 \le 2^c$.
    Hence $2^{|T(c, d)| + 1} = 2^{|T(c, d)|} + 2^{|T(c, d)|} \le (d \bmod 2^c + 1) + 2^c = (d \bmod 2^{c+1}) + 1$.

### Step 2 (`digit_two_pow_card_testBit_bound`)
Claim: For all $r, d \in \mathbb{N}$ with $d < r$, letting $c = \mathrm{Nat.clog}\ 2\ r$ and $T = T(c, d)$, we have:
- $2^{|T|} \le r$, and
- $|T| < c \implies 2^{|T|} < r$.

Proof:
- By Step 1, $2^{|T|} \le (d \bmod 2^c) + 1 \le d + 1 \le r$ (using `Nat.mod_le` and $d < r$).
- If $|T| < \mathrm{Nat.clog}\ 2\ r$, then `(Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp` gives $2^{|T|} < r$.

### Step 3 (`digitBits_trueBits_card_cons`)
Claim: For all $r \in \mathbb{N}$, $rs : \mathrm{List}\ \mathbb{N}$, and $g : \mathrm{Fin}\ (r :: rs).\mathrm{prod}$,
$|S(r :: rs, g)| = |T(\mathrm{Nat.clog}\ 2\ r, g.\mathrm{val} / rs.\mathrm{prod})| + |S(rs, \mathrm{Fin.modNat}\ (m := r)\ g)|$,
where $S(rs, g) = \{e : \mathrm{Fin}(\mathrm{digitWidth}\ rs) \mid \mathrm{digitBits}\ rs\ g\ e = \mathrm{true}\}$.

Proof: Rewrite each `Finset.card (Finset.univ.filter ...)` as a sum via `Finset.card_filter`, apply `Fin.sum_univ_add` since `digitWidth (r :: rs) = Nat.clog 2 r + digitWidth rs` definitionally, and simplify using `digitBits_cons_castAdd` and `digitBits_cons_natAdd`.

### Step 4 (`digitBits_support_bound`)
Claim: For all $rs : \mathrm{List}\ \mathbb{N}$ and $g : \mathrm{Fin}\ rs.\mathrm{prod}$,
$2^{|S(rs, g)|} \le rs.\mathrm{prod} \land (|S(rs, g)| < \mathrm{digitWidth}\ rs \implies 2^{|S(rs, g)|} < rs.\mathrm{prod})$.

Proof by induction on `rs`:
- Base case `rs = []`: $\mathrm{digitWidth}\ [] = 0$, so `Fin 0` is empty, $S([], g) = \emptyset$, $|S([], g)| = 0$. Then $2^0 = 1 \le 1 = [].\mathrm{prod}$, and $0 < 0$ is false.
- Inductive step `r :: rs`: Since $g.\mathrm{val} < (r :: rs).\mathrm{prod} = r \cdot rs.\mathrm{prod}$, we must have $0 < rs.\mathrm{prod}$ (else $g.\mathrm{val} < 0$), hence $d := g.\mathrm{val} / rs.\mathrm{prod} < r$ (by `Nat.div_lt_iff_lt_mul`) and $0 < r$.
  Let $h = |T(\mathrm{Nat.clog}\ 2\ r, d)|$ and $t = |S(rs, \mathrm{Fin.modNat}\ (m := r)\ g)|$.
  By Step 2, $2^h \le r$ and $(h < \mathrm{Nat.clog}\ 2\ r \implies 2^h < r)$.
  By IH, $2^t \le rs.\mathrm{prod}$ and $(t < \mathrm{digitWidth}\ rs \implies 2^t < rs.\mathrm{prod})$.
  By Step 3, $|S(r :: rs, g)| = h + t$, so $2^{|S|} = 2^h \cdot 2^t$.
  - Non-strict: $2^h \cdot 2^t \le r \cdot rs.\mathrm{prod} = (r :: rs).\mathrm{prod}$ by `Nat.mul_le_mul`.
  - Strict: Assume $h + t < \mathrm{Nat.clog}\ 2\ r + \mathrm{digitWidth}\ rs$.
    - If $h < \mathrm{Nat.clog}\ 2\ r$: $2^h < r$ and $2^t \le rs.\mathrm{prod}$ with $0 < rs.\mathrm{prod}$ give $2^h \cdot 2^t < r \cdot rs.\mathrm{prod}$ (`Nat.mul_lt_mul_of_lt_of_le`).
    - If $\mathrm{Nat.clog}\ 2\ r \le h$: then $t < \mathrm{digitWidth}\ rs$, so $2^t < rs.\mathrm{prod}$ and $2^h \le r$ with $0 < r$ give $2^h \cdot 2^t < r \cdot rs.\mathrm{prod}$ (`Nat.mul_lt_mul_of_le_of_lt`).

### Step 5 (`digitBits_allOnes_forcing_k`)
Case split on `hW : digitWidth rs ≤ M + k`:
- If `hW`: return `Or.inl hW`.
- Otherwise `M + k < digitWidth rs`: return `Or.inr`.
  Given `g : Fin rs.prod` and `hg : ∀ j ∈ J, digitBits rs g j = true`, define
  `S := Finset.univ.filter (fun x : Fin (digitWidth rs) => digitBits rs g x = true)` and
  `E := Finset.univ.filter (fun e : Fin (digitWidth rs) => e ∉ J ∧ digitBits rs g e = true)`.
  We have:
  1. `Disjoint J E` by `Finset.disjoint_left`: if `x ∈ J` and `x ∈ E`, then `x ∉ J` from `Finset.mem_filter`, contradiction.
  2. `J ∪ E ⊆ S` by `Finset.union_subset`: elements of `J` have `digitBits rs g j = true` by `hg`, and elements of `E` have `digitBits rs g e = true` by `Finset.mem_filter`.
  3. Therefore `M + E.card = J.card + E.card = (J ∪ E).card ≤ S.card`.
  4. Suppose for contradiction `k ≤ E.card` (i.e. `¬ E.card < k`). Then `M + k ≤ S.card`.
     Obtain `⟨h1, h2⟩ := digitBits_support_bound rs g`.
     Split on `Nat.lt_or_ge (M + k) S.card`:
     - If `M + k < S.card`: then `2 ^ (M + k) < 2 ^ S.card` by `Nat.pow_lt_pow_right Nat.one_lt_two`, while `h1 : 2 ^ S.card ≤ rs.prod` and `hle : rs.prod ≤ 2 ^ (M + k)`, contradiction (`omega`).
     - If `S.card ≤ M + k`: then `S.card = M + k < digitWidth rs`, so `h2` gives `2 ^ S.card < rs.prod`, i.e., `2 ^ (M + k) < rs.prod ≤ 2 ^ (M + k)`, contradiction (`omega`).
  Hence `E.card < k`. QED.
