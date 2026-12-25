# Blueprint: digitBits_allOnes_forcing
Revision: 1

## 1. Statement

Notation. `rs = [r_1, ..., r_L]` is a list of naturals, `P = rs.prod`, `c_t = Nat.clog 2 r_t`,
`W = digitWidth rs = Σ_t c_t`. `digitBits rs g : Fin W → Bool` is the mixed-radix encoding of
`g < P`. The first digit is `d_1 = g / (r_2 ⋯ r_L)`, written in `c_1` bits, LSB first, at
positions `0 .. c_1-1`. It is followed recursively by `digitBits [r_2..r_L] (g % (r_2 ⋯ r_L))`.
(Definition in `Minecraft/Computability/Unranker.lean`, lines 616-633.)

Goal (formal signature as in §2 of the briefing):

```
theorem digitBits_allOnes_forcing (rs : List ℕ) (M : ℕ) (J : Finset (Fin (digitWidth rs)))
    (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ (M + 1)) (hcard : J.card = M)
    (hsurj : Function.Surjective (fun g : Fin rs.prod => fun j : J => digitBits rs g j.val)) :
    digitWidth rs ≤ M + 1 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false
```

In words: if `P ≤ 2^(M+1)` and `|J| = M`, then either `W ≤ M+1`, or every `g` whose bits on `J`
are all 1 has all its other bits equal to 0.

**This plan does not use `hpos` or `hsurj`.** The statement holds without them (see §4–§5). The
existence of `g` already gives `P > 0`, and surjectivity is not needed. The prover can leave both
hypotheses unused. This differs from the parent blueprint's sketch of s3, which went through
surjectivity and `Fintype.card_le_of_surjective`. This route is shorter and needs no
subtype-of-`J` bookkeeping.

Calibration. This is about as hard as a textbook exercise on binary expansions: "a number with
`k` one-bits is at least `2^k − 1`", taken through a product of mixed-radix digits by induction
on the list. It splits into one popcount inequality (an induction on the bit count), one
per-digit bound (that inequality plus a Mathlib `clog` lemma), one induction over `rs`, and an
elementary assembly step. That makes three child lemmas and one inline step.

## 2. Strategy

Let `S(g) = {e : Fin W | digitBits rs g e = true}` be the set of 1-bits of `g`, with `s = |S(g)|`.
**Key invariant (s4):** `2^s ≤ P`, and if some bit is 0 (`s < W`) then `2^s < P`. The reason is
digit-by-digit. A digit `d < r` with `k` one-bits among its `c = clog 2 r` low bits satisfies
`d ≥ 2^k − 1`, so `2^k ≤ r`. If moreover `k < c`, then `2^k < r` by the defining property of
`clog`. Multiplying over the digits gives the invariant, and the inequality is strict as soon as
one digit is strict.

Assembly: a bad `g` (all of `J` set, plus some `e ∉ J` set) has `s ≥ M+1`. If `s ≥ M+2`, then
`2^(M+2) ≤ P ≤ 2^(M+1)`, which is impossible. If `s = M+1 < W` (because `W ≥ M+2`), then
`2^(M+1) < P ≤ 2^(M+1)`, which is also impossible.

The difficulty is spread out: s4 (the induction over `rs` with the count split) is the largest
piece, and s1 (the popcount induction) is the only other non-trivial one. I tag s4 `[CRUX]`
because it carries the structural work.

## 3. Proof

1. [s1] [LEMMA] two_pow_card_testBit_le : ∀ c d : ℕ, 2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤ d % 2 ^ c + 1.

   Lean statement:
   ```
   theorem two_pow_card_testBit_le (c d : ℕ) :
       2 ^ (Finset.univ.filter (fun i : Fin c => d.testBit i.val = true)).card ≤ d % 2 ^ c + 1
   ```
   Proof by induction on `c`, with `d` fixed. Write `k_c` for the filter card.
   - Bound used in the step: `k_c ≤ c`, from `Finset.card_le_univ` and `Fintype.card_fin`.
   - Base `c = 0`: `Fin 0` is empty, so `k_0 = 0` and `2^0 = 1 ≤ d % 1 + 1 = 0 + 1`. Use
     `Finset.univ_eq_empty` or `simp`, together with `Nat.mod_one`.
   - Step `c → c+1`.
     (a) Count split. By `Finset.card_filter`,
     `k_{c+1} = Σ_{i : Fin (c+1)} (if d.testBit i then 1 else 0)`. Then `Fin.sum_univ_castSucc`
     gives `= Σ_{i : Fin c} (if d.testBit (castSucc i) then 1 else 0) + (if d.testBit c then 1 else 0)`.
     `(castSucc i).val = i.val` and `(Fin.last c).val = c` hold by `simp`. Applying
     `Finset.card_filter` backwards gives `k_{c+1} = k_c + (if d.testBit c then 1 else 0)`.
     (b) Remainder split. `Nat.mod_pow_succ` (checked; shape
     `x % b ^ (k + 1) = x % b ^ k + b ^ k * (x / b ^ k % b)`) at `b = 2` gives
     `d % 2^(c+1) = d % 2^c + 2^c * (d / 2^c % 2)`.
     (c) Link to the bit. `Nat.testBit_eq_decide_div_mod_eq` (checked; shape
     `x.testBit i = decide (x / 2 ^ i % 2 = 1)`) holds, and `d / 2^c % 2 ∈ {0,1}`
     (`Nat.mod_two_eq_zero_or_one`).
     - If `d.testBit c = true`: then `d / 2^c % 2 = 1`, so `k_{c+1} = k_c + 1` and
       `d % 2^(c+1) = d % 2^c + 2^c`. From the IH `2^(k_c) ≤ d % 2^c + 1` and
       `2^(k_c) ≤ 2^c` (`Nat.pow_le_pow_right` with `k_c ≤ c`):
       `2^(k_c+1) = 2^(k_c) + 2^(k_c) ≤ (d % 2^c + 1) + 2^c = d % 2^(c+1) + 1`.
       After `pow_succ`, this is linear in the atoms `2^(k_c), 2^c, d % 2^c`, so `omega` closes it.
     - If `d.testBit c = false`: then `d / 2^c % 2 = 0`, so `k_{c+1} = k_c` and
       `d % 2^(c+1) = d % 2^c`. The IH closes it.

2. [s2] [CITE] Nat.lt_clog_iff_pow_lt : `1 < b → (y < Nat.clog b x ↔ b ^ y < x)`.

   Probe-confirmed shape: `@Nat.lt_clog_iff_pow_lt : ∀ {b : ℕ}, 1 < b → ∀ {x y : ℕ}, y < Nat.clog b x ↔ b ^ y < x`.
   It is used at `b = 2` with `(by norm_num : 1 < 2)` and gives
   `k < Nat.clog 2 r → 2 ^ k < r`. It is used only inside s3.

3. [s3] [LEMMA] digit_two_pow_card_testBit_bound : ∀ r d : ℕ, d < r → 2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card ≤ r ∧ ((Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card < Nat.clog 2 r → 2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card < r).

   Lean statement:
   ```
   theorem digit_two_pow_card_testBit_bound (r d : ℕ) (hd : d < r) :
       2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card ≤ r ∧
       ((Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card
           < Nat.clog 2 r →
         2 ^ (Finset.univ.filter (fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true)).card < r)
   ```
   Proof. Write `k` for the filter card.
   - Part 1: s1 at `c = Nat.clog 2 r` gives `2^k ≤ d % 2^c + 1`. `Nat.mod_le` gives
     `d % 2^c ≤ d`, and `d + 1 ≤ r` holds by `hd`. Chaining these (`omega`) gives `2^k ≤ r`.
   - Part 2: `(Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hk`.
   The child's planner should declare s1 as a `[LEMMA]` step with the **identical** statement,
   which adds a DAG edge to the existing node. It must not re-prove s1.

4. [s4] [LEMMA] [CRUX] digitBits_support_bound : for every `rs : List ℕ` and `g : Fin rs.prod`, with `s := (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card`, we have `2 ^ s ≤ rs.prod`, and `s < digitWidth rs → 2 ^ s < rs.prod`.

   Lean statement (no `let`, the filter is written out):
   ```
   theorem digitBits_support_bound (rs : List ℕ) (g : Fin rs.prod) :
       2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
           ≤ rs.prod ∧
       ((Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
           < digitWidth rs →
         2 ^ (Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)).card
           < rs.prod)
   ```
   Proof by induction on `rs`, generalizing `g`.
   - **nil.** `digitWidth [] = 0` (rfl), so `Fin 0` is empty and the card is `0`. Also
     `[].prod = 1`. Part 1 is `1 ≤ 1`. Part 2 has the hypothesis `0 < 0`, which is false.
   - **cons `r :: rs`**, with IH for all `g' : Fin rs.prod`. Set `P' := rs.prod`,
     `d := g.val / P'` and `g' := Fin.modNat (m := r) g : Fin P'`. The term `Fin.modNat g` is
     exactly the one in `digitBits_cons_natAdd`, so it typechecks.
     (i) `(r :: rs).prod = r * P'` (`List.prod_cons`), and `g.val < r * P'`. Hence `0 < P'`,
         since `P' = 0` would give `g.val < 0`. Also `d < r` by
         `(Nat.div_lt_iff_lt_mul hP').mpr` (shape `0 < k → (x / k < y ↔ x < y * k)`, so
         rewrite `r * P'` as `P' * r` with `mul_comm` where needed). Then `0 < r`.
     (ii) **Count split.** Let `s` be the filter card for `r :: rs` and `g`. Let
         `s_h := (univ.filter fun i : Fin (Nat.clog 2 r) => d.testBit i.val = true).card` and
         `s_t := (univ.filter fun j : Fin (digitWidth rs) => digitBits rs g' j = true).card`.
         Claim: `s = s_h + s_t`. Proof: `Finset.card_filter` turns `s` into
         `Σ_{e : Fin (digitWidth (r :: rs))} if digitBits (r::rs) g e = true then 1 else 0`.
         `digitWidth (r :: rs)` is definitionally `Nat.clog 2 r + digitWidth rs`, so apply
         `Fin.sum_univ_add (a := Nat.clog 2 r) (b := digitWidth rs)`. If `rw` fails on the
         syntactic form, state the split as a `have` with explicit `a`, `b` and close it by
         `Fin.sum_univ_add _`, or `change` the sum's index type first. The summands then become
         `digitBits (r::rs) g (Fin.castAdd _ i) = (g.val / rs.prod).testBit i`
         (`digitBits_cons_castAdd`) and
         `digitBits (r::rs) g (Fin.natAdd _ j) = digitBits rs g.modNat j`
         (`digitBits_cons_natAdd`). Applying `Finset.card_filter` backwards on each half gives
         `s_h + s_t`.
     (iii) Head: s3 at `(r, d, d < r)` gives `2^(s_h) ≤ r` and `s_h < clog 2 r → 2^(s_h) < r`.
     (iv) Tail: IH at `g'` gives `2^(s_t) ≤ P'` and `s_t < digitWidth rs → 2^(s_t) < P'`.
     (v) Part 1: `2^s = 2^(s_h) * 2^(s_t)` (`pow_add`) `≤ r * P'` (`Nat.mul_le_mul`).
     (vi) Part 2: suppose `s < digitWidth (r::rs) = clog 2 r + digitWidth rs`. Since
         `s = s_h + s_t`, `omega` gives `s_h < clog 2 r ∨ s_t < digitWidth rs`.
         - Case `s_h < clog 2 r`: `Nat.mul_lt_mul_of_lt_of_le (2^(s_h) < r) (2^(s_t) ≤ P') (0 < P')`
           (shape `a < c → b ≤ d → 0 < d → a * b < c * d`).
         - Case `s_t < digitWidth rs`: `Nat.mul_lt_mul_of_le_of_lt (2^(s_h) ≤ r) (2^(s_t) < P') (0 < r)`
           (shape `a ≤ c → b < d → 0 < c → a * b < c * d`).
   The child's planner should declare s3 as a `[LEMMA]` with the identical statement (a DAG edge).

5. [s5] [ELEM] Assemble the goal from s4.

   `by_cases hW : digitWidth rs ≤ M + 1`. If it holds, take `Or.inl hW`. Otherwise take
   `Or.inr`, and `intro g hg e he`. Prove `digitBits rs g e = false` by contradiction: assume
   `hbit : ¬ digitBits rs g e = false`, so `digitBits rs g e = true`
   (`Bool.not_eq_false`/`eq_true_of_ne_false`, or `cases h : digitBits rs g e` with `simp_all`).
   - Let `S := Finset.univ.filter (fun x : Fin (digitWidth rs) => digitBits rs g x = true)`.
   - `insert e J ⊆ S` (`Finset.insert_subset_iff`): `e ∈ S` follows from `Finset.mem_filter`
     and `hbit`, and `J ⊆ S` follows from `hg`.
   - `(insert e J).card = M + 1` (`Finset.card_insert_of_notMem he`, `hcard`). Hence
     `M + 1 ≤ S.card` (`Finset.card_le_card`).
   - `obtain ⟨h1, h2⟩ := digitBits_support_bound rs g`.
   - Case `S.card ≥ M + 2`: `2^(M+2) ≤ 2^(S.card) ≤ rs.prod ≤ 2^(M+1)` (`Nat.pow_le_pow_right`),
     but `2^(M+1) < 2^(M+2)` (`Nat.pow_lt_pow_right (by norm_num) (by omega)`). Contradiction.
   - Case `S.card = M + 1`: then `S.card < digitWidth rs` (from `¬ hW`, by omega), so `h2` gives
     `2^(M+1) < rs.prod ≤ 2^(M+1)`. Contradiction.
   `hpos` and `hsurj` are not used.

## 4. Supporting Evidence & Positive Test Cases

The script is `scratch/test_cases.py`. It brute-forces a Python model of `digitBits` that follows
the Lean definition (head digit `g // prod(tail)` LSB-first, then recurse on `g % prod(tail)`).
Output:

```
s1 popcount violations: 0          (c ∈ [0,8], d ∈ [0,599])
s2 clog violations: 0              (r ∈ [0,299], k ∈ [0,11])
s3 digit violations: 0             (r ∈ [1,299], all d < r)
s4 instances: 93196 violations: 0  (all lists of length ≤ 3 over radices 1..9, all g)
target nontrivial (W>=M+2, all-ones g) instances: 243 violations: 0
   (lists of length ≤ 3 over radices 1..17 with W ≤ 7, every M with P ≤ 2^(M+1) and W ≥ M+2,
    every J of size M, every g with all J-bits 1; NO surjectivity filter applied)
```

Worked cases.
- s1, `c = 3, d = 5 = 101₂`: `k = 2`, and `2^2 = 4 ≤ 5 % 8 + 1 = 6`. With `d = 7`: `k = 3`, and
  `8 ≤ 8` (tight). With `d = 11 = 1011₂, c = 3`: low bits `011`, so `k = 2`, and
  `4 ≤ 11 % 8 + 1 = 4` (tight).
- s3, `r = 5` (`c = 3`): `d = 3 = 011` gives `k = 2`, `4 ≤ 5`, and `k < 3` gives `4 < 5`.
  `d = 4 = 100` gives `k = 1`, `2 < 5`.
- s4, `rs = [3, 5]` (`P = 15`, `W = 5`): `g = 13` has `d_1 = 13 / 5 = 2 = (0,1)` and
  `d_2 = 13 % 5 = 3 = (1,1,0)`, so bits `(0,1,1,1,0)`, `s = 3`, `2^3 = 8 < 15` ✓.
- s4, `rs = [4, 2]` (`P = 8`, `W = 3`): `g = 7` gives bits `(1,1,1)`, `s = 3 = W`, `2^3 = 8 ≤ 8`.
  This is equality, and it is allowed because `s = W`.
- Target, `rs = [3, 5]`, `M = 3`, `J = {1, 2, 3}`: `P = 15 ≤ 16`, `W = 5 ≥ 5`. All-ones on `J`
  forces `d_1 = 2` (since `3 ≥ r_1`) and `d_2 = 3` (since `7 ≥ r_2`), so positions 0 and 4 are 0 ✓.

## 5. Adversarial Refutation & Falsification Attempts

- **Drop `P ≤ 2^(M+1)`.** `rs = [2, 5]`, `M = 2`, `J = {1, 2}` (low two bits of the radix-5
  digit): `P = 10 > 8`. Then `g` with bits `(1,1,1,0)` violates the conclusion. So `hle` is
  essential, and s5 uses it in both cases.
- **Radix 1 entries.** `clog 2 1 = 0`, so the digit has no bits, `s_h = 0`, and s3 reads
  `1 ≤ 1`. The Part 2 hypothesis `0 < 0` is false. The script covers radix 1.
- **Radix 0.** Then `rs.prod = 0` and `Fin 0` is empty, so s4 is vacuous. In the induction, the
  existence of `g` gives `0 < P'` and `d < r`, so `r ≥ 1` locally. No `hpos` is needed.
- **Powers of two, `r = 2^c`.** `d = 2^c − 1` gives `k = c`, `2^c ≤ r` (equality), and Part 2 does
  not apply. This is consistent with the target: `rs = [4, 2]`, `M = 1`, `P = 8 > 4`, so the
  target is not even in scope there.
- **Is s4 Part 2 too strong?** One might worry that a zero bit in a power-of-two digit does not
  make `P` large. But a zero bit in digit `t` means `k_t < c_t`, and then `2^(k_t) ≤ 2^(c_t − 1)
  < r_t`, by the definition of `clog`, for every `r_t`, power of two or not. Checked on 93196
  instances.
- **The `W ≥ M+2` case when the bad digit has `c − k ≥ 2`.** The bad `g` then has
  `s ≥ M + 1`. If `s = M + 1 < W`, the strict part fires. If `s ≥ M + 2`, the non-strict part
  already overshoots. Both branches are in s5.
- **Off-by-one in bit positions.** `digitBits_cons_castAdd` reads `(g / rs.prod).testBit i` for
  `i < clog 2 r`, which matches the s1/s3 filter over `Fin (Nat.clog 2 r)` with `d.testBit i.val`
  exactly. No index translation is needed.
- **Surjectivity removed.** The script's target check applies no surjectivity filter and finds 0
  violations, which confirms that `hsurj` is not needed.

No counterexample was found to any step.

## 6. Freshness & Anti-Recycling Audit

- This node has no prior attempts or decompositions (briefing §5/§6 are empty), so nothing
  is recycled.
- No step cites an unproved sibling. `digitBits_cons_castAdd`, `digitBits_cons_natAdd`,
  `digitWidth` and `digitBits` are public declarations in `Minecraft.Computability.Unranker`,
  which the scaffold imports (probe-confirmed).
- Children s1, s3 and s4 are new and much smaller than the goal. s1 is a statement about one
  natural number. s3 is about one digit. s4 is an inequality with no `J`, no `M`, no subtype
  and no surjectivity. Only s5 brings `J` in, and that is finite-set bookkeeping.
- Dependencies among the children: s3 needs s1, and s4 needs s3. Each child's planner declares
  its dependency as a `[LEMMA]` with the identical statement (a DAG edge), not a citation.

## 7. Open Risks

- s4 (ii): a dependent-type mismatch between `Fin (digitWidth (r :: rs))` and
  `Fin (Nat.clog 2 r + digitWidth rs)` when rewriting with `Fin.sum_univ_add`. The two are
  definitionally equal: `digitBits_cons_castAdd` already uses `Fin.castAdd (digitWidth rs) i`
  as an index into `Fin (digitWidth (r :: rs))`. So `Fin.sum_univ_add (a := …) (b := …) _` used
  as a term, or a `change`, works even if `rw` does not.
- s4 (i): the shape of `Fin.modNat` on `Fin (r :: rs).prod`. It works because
  `digitBits_cons_natAdd` states it at exactly that type. The fact `g.val < r * rs.prod` may
  need `List.prod_cons` via `simpa`.
- s1 step: `omega` needs `2^(k_c)` and `2^c` as atoms, together with the hypothesis
  `2^(k_c) ≤ 2^c`. Rewrite `2^(k_c+1)` as `2^(k_c) * 2` (`pow_succ`) before calling `omega`.
