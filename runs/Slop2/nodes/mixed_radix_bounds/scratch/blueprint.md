# Blueprint: mixed_radix_bounds
Revision: 1

## 1. Statement

For every list of radices `rs : List ℕ`, write `P = rs.prod` and `D = digitWidth rs = Σ_{r ∈ rs} clog₂ r`
(definition: `digitWidth [] = 0`, `digitWidth (r :: rs) = Nat.clog 2 r + digitWidth rs`,
`Minecraft/Computability/Unranker.lean:616`). For `g : Fin P`, `digitBits rs g : Fin D → Bool` writes the
mixed-radix digits of `g` (most significant radix first), each digit `d_r < r` in binary using `clog₂ r` bits
(`Unranker.lean:620`), and

`trueBits rs g := Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)`

(defined in the parent's shared definitions block, `nodes/decoration_seed_1_1_3_2pow58_impossible/proof_scaffold.lean:116`).

Claim (exactly the formal signature, no change):
1. (Part 1) if `P = 2^M` then `D = M`;
2. (Part 2) for every `g : Fin P`, with `k = |trueBits rs g|`: `2^k ≤ P`, and if `k < D` then `2^k < P`.

Calibration: this is textbook-exercise level (comparable to "a number with k one-bits is at least 2^k − 1",
extended over a mixed-radix product). It splits into three genuinely separable claims: a prime-power
divisibility induction (Part 1), a pure binary-counting inequality on one digit, and a cardinality-splitting
identity for `trueBits` over `Fin.append`. The final assembly is a short induction on `rs`.

## 2. Strategy

Everything is induction on `rs` along `digitBits (r :: rs) g = Fin.append (head bits of d) (digitBits rs (g mod P))`
with `d = g / rs.prod < r`. Part 1 uses that every divisor of `2^M` is a power of two and `clog₂ 2^a = a`.
Part 2 rests on the one-digit fact "a number `d` whose low `c` bits contain `k` ones satisfies `2^k ≤ d + 1`"
(so `2^k ≤ r` since `d < r`; and if `k < c = clog₂ r` then `2^k ≤ 2^(c-1) < r`), plus the splitting identity
`|trueBits (r::rs) g| = k_head + |trueBits rs (g mod P)|`; multiplying the per-digit bounds gives the product bound,
and strictness holds as soon as one factor is strict. The difficulty is distributed (no crux): three small,
independent lemmas and an elementary assembly.

## 3. Proof

Lean names below were confirmed by a `#check` probe (`scratch/probe.lean`):
`Nat.dvd_prime_pow : p.Prime → (i ∣ p ^ m ↔ ∃ k ≤ m, i = p ^ k)`, `Nat.prime_two`,
`Nat.clog_pow : ∀ b x, 1 < b → Nat.clog b (b ^ x) = x`,
`Nat.pow_pred_clog_lt_self : ∀ b {x}, 1 < x → b ^ (Nat.clog b x).pred < x`,
`Nat.clog_of_right_le_one : n ≤ 1 → ∀ b, Nat.clog b n = 0`,
`Fin.sum_univ_add : ∑ i : Fin (a+b), f i = ∑ i : Fin a, f (Fin.castAdd b i) + ∑ i : Fin b, f (Fin.natAdd a i)`,
`Fin.sum_univ_eq_sum_range : ∑ i : Fin n, f ↑i = ∑ i ∈ Finset.range n, f i`,
`Finset.card_filter : {i ∈ s | p i}.card = ∑ i ∈ s, if p i then 1 else 0`,
`Finset.sum_range_succ' : ∑ k ∈ range (n+1), f k = ∑ k ∈ range n, f (k+1) + f 0`,
`Nat.testBit_succ : x.testBit (i+1) = (x/2).testBit i`, `Nat.testBit_zero : x.testBit 0 = decide (x % 2 = 1)`,
`Nat.div_add_mod : n * (m / n) + m % n = m`, `Nat.pow_le_pow_right`, `Nat.pow_right_injective : 2 ≤ a → Injective (a ^ ·)`,
`Fin.coe_modNat : ↑(Fin.modNat i) = ↑i % n`, `Nat.div_lt_iff_lt_mul : 0 < k → (x / k < y ↔ x < y * k)`,
`Nat.mul_lt_mul_of_lt_of_le : a < c → b ≤ d → 0 < d → a * b < c * d`,
`Nat.mul_lt_mul_of_le_of_lt : a ≤ c → b < d → 0 < c → a * b < c * d`, `Nat.mul_le_mul`,
`List.prod_cons : (a :: l).prod = a * l.prod` (also `rfl`), and the repository lemmas
`digitBits_cons_castAdd : digitBits (r :: rs) g (Fin.castAdd (digitWidth rs) i) = (↑g / rs.prod).testBit ↑i`,
`digitBits_cons_natAdd : digitBits (r :: rs) g (Fin.natAdd (Nat.clog 2 r) j) = digitBits rs g.modNat j`.

1. [s1] [LEMMA] digitWidth_of_prod_eq_two_pow : ∀ (rs : List ℕ) (M : ℕ), rs.prod = 2 ^ M → digitWidth rs = M

   Proof sketch: induction on `rs`, generalizing `M`.
   - `rs = []`: `[].prod = 1`, so `1 = 2^M`, hence `2^M = 2^0` and `M = 0` by `Nat.pow_right_injective (le_refl 2)`
     (or: if `M ≥ 1` then `2^M ≥ 2`, contradiction, via `Nat.one_lt_two_pow`/`omega`). `digitWidth [] = 0`.
   - `rs = r :: rs'`, `h : r * rs'.prod = 2^M` (`List.prod_cons`). Then `r ∣ 2^M` (`Dvd.intro rs'.prod h`) and
     `rs'.prod ∣ 2^M` (`Dvd.intro_left r h`). By `(Nat.dvd_prime_pow Nat.prime_two).mp` get `a ≤ M` with `r = 2^a` and
     `b ≤ M` with `rs'.prod = 2^b`. Substituting, `2^a * 2^b = 2^M`, i.e. `2^(a+b) = 2^M` (`pow_add`), so `a + b = M`
     by `Nat.pow_right_injective (le_refl 2)`. IH at `M := b` gives `digitWidth rs' = b`; `Nat.clog_pow 2 a (by norm_num)`
     gives `Nat.clog 2 (2^a) = a`. Hence `digitWidth (r :: rs') = Nat.clog 2 r + digitWidth rs' = a + b = M`
     (unfold with `simp only [digitWidth]` or `show`).

   Massive simplification: pure ℕ/list arithmetic, no `digitBits`, no `Fin`, no `Finset`.

2. [s2] [LEMMA] two_pow_count_testBit_le : ∀ (c d : ℕ), 2 ^ ((Finset.range c).filter (fun i => d.testBit i = true)).card ≤ d + 1

   Proof sketch: induction on `c`, generalizing `d`.
   - `c = 0`: `range 0 = ∅`, card `0`, `2^0 = 1 ≤ d + 1`.
   - `c + 1`: rewrite the card as a sum (`Finset.card_filter`) and peel off index `0` with `Finset.sum_range_succ'`:
     `#{i < c+1 | d.testBit i} = #{i < c | d.testBit (i+1)} + [d.testBit 0]`.
     By `Nat.testBit_succ`, `d.testBit (i+1) = (d/2).testBit i`, so the first summand is
     `k' := #{i < c | (d/2).testBit i}` (convert back with `Finset.card_filter`). IH at `d/2`: `2^k' ≤ d/2 + 1`.
     * If `d.testBit 0 = true`: by `Nat.testBit_zero`, `d % 2 = 1`, so `d = 2*(d/2) + 1` (`Nat.div_add_mod d 2`).
       Then `2^(k'+1) = 2 * 2^k' ≤ 2*(d/2) + 2 = d + 1`.
     * If `d.testBit 0 = false`: `2^(k'+0) = 2^k' ≤ d/2 + 1 ≤ d + 1` (`Nat.div_le_self`).
     Both cases close by `omega` after `pow_succ` and the displayed facts.

   Massive simplification: one-variable binary counting on ℕ; no lists, no mixed radix.

3. [s3] [ELEM] One-digit bound (prove inline as a named `have`, from s2): for all `r d : ℕ` with `d < r`, writing
   `k := ((Finset.range (Nat.clog 2 r)).filter (fun i => d.testBit i = true)).card`, we have
   `2^k ≤ r` and `k < Nat.clog 2 r → 2^k < r`.

   Proof. By s2 with `c := Nat.clog 2 r`: `2^k ≤ d + 1 ≤ r`. For strictness assume `k < c := Nat.clog 2 r`.
   Then `c > 0`, so `r > 1` (if `r ≤ 1` then `Nat.clog_of_right_le_one` gives `c = 0`). By
   `Nat.pow_pred_clog_lt_self 2 (h : 1 < r)`: `2^(c.pred) < r`. Since `k ≤ c - 1 = c.pred`,
   `2^k ≤ 2^(c.pred)` by `Nat.pow_le_pow_right (by norm_num)`, hence `2^k < r`.

4. [s4] [LEMMA] trueBits_card_cons : ∀ (r : ℕ) (rs : List ℕ) (g : Fin (r :: rs).prod), (trueBits (r :: rs) g).card = ((Finset.range (Nat.clog 2 r)).filter (fun i => (g.val / rs.prod).testBit i = true)).card + (trueBits rs (Fin.modNat (m := r) g)).card

   Proof sketch. Unfold `trueBits` and rewrite every card by `Finset.card_filter` (univ-filter card = sum of
   indicators). The left side is `∑ e : Fin (digitWidth (r :: rs)), if digitBits (r :: rs) g e = true then 1 else 0`,
   and `digitWidth (r :: rs)` is definitionally `Nat.clog 2 r + digitWidth rs` (`digitWidth` is `@[expose]`), so
   `change` the sum to range over `Fin (Nat.clog 2 r + digitWidth rs)` and apply `Fin.sum_univ_add`. The two pieces
   are rewritten by `digitBits_cons_castAdd` (head: indicator of `(g.val / rs.prod).testBit i`, `i : Fin (clog₂ r)`)
   and `digitBits_cons_natAdd` (tail: indicator of `digitBits rs (Fin.modNat g) j`). The tail sum is
   `(trueBits rs (Fin.modNat g)).card` by `Finset.card_filter` backwards. The head sum over `Fin (clog₂ r)` becomes a
   sum over `Finset.range (clog₂ r)` by `Fin.sum_univ_eq_sum_range (fun i => if (g.val / rs.prod).testBit i = true then 1 else 0)`,
   which is the filter card by `Finset.card_filter` backwards.
   (The expression `Fin.modNat (m := r) g` typechecks because `(r :: rs).prod` is definitionally `r * rs.prod`;
   it is exactly the form used in `digitBits` and `digitBits_cons_natAdd`.)

   Massive simplification: a single bookkeeping identity on one cons cell; no inequalities, no induction.

5. [s5] [ELEM] Part 2 by induction on `rs`: for every `g : Fin rs.prod`, with `k := (trueBits rs g).card`,
   `2^k ≤ rs.prod ∧ (k < digitWidth rs → 2^k < rs.prod)`.

   - `rs = []`: `[].prod = 1`; `trueBits [] g : Finset (Fin 0)` so its card is `0`
     (`Finset.card_le_univ` + `Fintype.card_fin`, or `Finset.univ_eq_empty`). `2^0 = 1 ≤ 1`, and
     `0 < digitWidth [] = 0` is false.
   - `rs = r :: rs'`, IH for all `g' : Fin rs'.prod`. Let `P := rs'.prod`, `hg : g.val < r * P`
     (`g.isLt`, `List.prod_cons`). Then `0 < P` and `0 < r` (if either is `0`, `r * P = 0` and `g.val < 0`).
     Let `d := g.val / P`; `d < r` by `(Nat.div_lt_iff_lt_mul hP).mpr` (`g.val < r * P`).
     Let `kh := ((range (clog₂ r)).filter (fun i => d.testBit i = true)).card` and
     `kt := (trueBits rs' (Fin.modNat (m := r) g)).card`. By s4, `k = kh + kt`.
     By s3 at `(r, d)`: `2^kh ≤ r` and `kh < clog₂ r → 2^kh < r`.
     By IH at `Fin.modNat g`: `2^kt ≤ P` and `kt < digitWidth rs' → 2^kt < P`.
     * Non-strict: `2^(kh+kt) = 2^kh * 2^kt ≤ r * P` (`pow_add`, `Nat.mul_le_mul`).
     * Strict: `digitWidth (r :: rs') = clog₂ r + digitWidth rs'`, so `kh + kt < clog₂ r + digitWidth rs'`
       gives (`omega`) `kh < clog₂ r` or `kt < digitWidth rs'`.
       - `kh < clog₂ r`: `2^kh < r`, `2^kt ≤ P`, `0 < P` ⇒ `2^kh * 2^kt < r * P` (`Nat.mul_lt_mul_of_lt_of_le`).
       - `kt < digitWidth rs'`: `2^kh ≤ r`, `2^kt < P`, `0 < r` ⇒ `2^kh * 2^kt < r * P` (`Nat.mul_lt_mul_of_le_of_lt`).

6. [s6] [ELEM] Assemble: `⟨fun M h => digitWidth_of_prod_eq_two_pow rs M h, s5 rs⟩`.

## 4. Supporting Evidence & Positive Test Cases

`scratch/test_cases.py` mirrors the Lean definitions exactly (`clog₂ 0 = clog₂ 1 = 0`, head digit `g / prod tail`,
tail `g % prod tail`). Run output:

```
[part1+part2+s3] lists checked: 1885, power-of-two products: 156, (rs,g) pairs: 394420
[s2] (c,d) pairs checked: 45056          # 2^k <= d % 2^c + 1  (implies s2's 2^k <= d + 1)
[digit bound] (r,d) pairs checked: 19900 # s3, r < 200
rs=[3,5,2^54]: prod=270215977642229760, digitWidth=59, 20004 sampled g values OK
ALL CHECKS PASSED
```
All lists of length ≤ 3 over radices `{0,1,2,3,4,5,6,7,8,9,12,16}` were checked for Part 1, Part 2 and the
s4 splitting identity (`check_s3` in the script).

Hand cases:
- `rs = [3]`: `P = 3`, `D = 2`. `g = 0,1,2` give bits `00, 10, 01` (LSB first), `k ∈ {0,1,1}`: `2^1 = 2 ≤ 3`, and `k < 2 ⇒ 2 < 3`. ✓
- `rs = [4,1,2]`: `P = 8 = 2^3`, `D = 2 + 0 + 1 = 3` ✓ (Part 1). `g = 7`: head `d = 7/2 = 3` → bits `11`; tail `7 % 2 = 1` → `[1,2]`, head `1/2 = 0` (0 bits), tail bit `1`. `k = 3 = D`, `2^3 = 8 ≤ 8`, strict clause vacuous. ✓
- `rs = [32,3]`: `P = 96`, `D = 5 + 2 = 7`, max `k = 6 < 7`, `2^6 = 64 < 96`. ✓
- s2: `c = 3, d = 5 = 101₂`: `k = 2`, `4 ≤ 6` ✓; `d = 7`: `k = 3`, `8 ≤ 8` (tight) ✓.
- s3 strictness: `r = 5`, `c = 3`, `d = 4 = 100₂` (k=1<3): `2 < 5` ✓; `d = 3 = 011₂` (k=2<3): `4 < 5` ✓ (here `2^(c-1) = 4 < 5`).

## 5. Adversarial Refutation & Falsification Attempts

- Zero radix: `rs = [0]` or `[1,0,3]` give `P = 0`, `Fin 0` is empty, Part 2 vacuous; Part 1 hypothesis `0 = 2^M` is false. In s5 the cons step derives `0 < r`, `0 < P` from the existence of `g`, so no division by zero occurs. ✓
- Radix 1: `clog₂ 1 = 0`, contributes no bits; head count `0`, `2^0 = 1 ≤ 1`, and strict branch `0 < 0` impossible, so the `kt` branch is taken. ✓
- Is the strictness clause in s3 needed with hypothesis `k < clog₂ r` rather than `d < r − 1`? `r = 4`, `c = 2`, `d = 3` gives `k = 2 = c`, `2^2 = 4 = r` — equality; correctly excluded by `k < c`. `r = 3`, `d = 2 = 10₂`: `k = 1 < 2`, `2 < 3` ✓.
- Could Part 2 hold with `k ≤ D` strict? No: `rs = [2,2]`, `g = 3` has `k = 2 = D` and `2^2 = 4 = P`, so the strict clause must require `k < D`; the statement does. ✓
- `prod ≤ 2^58` does not bound `D` (`[3]*36`: `P < 2^58`, `D = 72`) — irrelevant here since the target does not claim it.
- Part 1 with non-power-of-two radices cannot happen: `[2,2,2]`, `[4,1,2]`, `[1,1,1]` (`P = 1`, `D = 0`) all consistent. ✓

No counterexample found; the exhaustive check above covers all edge radices 0, 1.

## 6. Freshness & Anti-Recycling Audit

First decomposition of this node (§5: 0 attempts, §6 empty, §9 empty). No step cites any sibling
(`circuit_basic_and_obs_lt_five`, `decorationObs_1_1_props`, `regime_card5{6,7,8}_impossible` are unrelated circuit/obs
lemmas). The names `digitWidth_of_prod_eq_two_pow`, `two_pow_count_testBit_le`, `trueBits_card_cons` are free in
Mathlib/the repo (probe: unknown identifier). §10 is empty.

## 7. Open Risks

- s4: dependent-type friction when rewriting `digitWidth (r :: rs)` inside `Fin`. Mitigation: use `change`/`show`
  to the definitionally equal sum over `Fin (Nat.clog 2 r + digitWidth rs)` *after* converting to a sum (never `rw`
  `digitWidth` inside `trueBits`). If `digitBits_cons_*` do not fire syntactically on the changed term, use
  `Finset.sum_congr rfl (fun i _ => by rw [digitBits_cons_castAdd])`.
- s2: the `decide`-valued predicate `d.testBit i = true` vs. Bool coercion; state filters with `= true` explicitly
  as above so `Finset.card_filter` produces `if … = true then 1 else 0`.
- s5 nil case: `trueBits [] g` card `0` relies on `digitWidth [] = 0` reducing (it does, `digitWidth` is exposed).
