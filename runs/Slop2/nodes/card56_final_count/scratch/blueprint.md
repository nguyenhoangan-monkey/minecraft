# Blueprint: card56_final_count
Revision: 1

## 1. Statement

The formal target is the one in §2 of the briefing, unchanged. It is the s4 step of the parent
blueprint (`nodes/regime_card56_impossible/scratch/blueprint.md`), with the identical statement.

Plain mathematics. Write `d_j(w) := digitBits rs (G w) j`, `w_k := w.getLsbD k`,
`o_i(w) := (obs w).getLsbD i`, and `D := digitWidth rs`. We have:
- a set `Sg` of 56 seed bits, all `>= 5`;
- 56 digits `J`, each a copy of some `w_k` with `k ∈ Sg`, and every `k ∈ Sg` copied by some digit;
- three distinct high bits `a, b, e` (all `>= 5`) outside `Sg`;
- three fresh digits, pairwise distinct and outside `J`:
  - `α0 = w_a ⊕ o_{i0}`;
  - `α1 ∈ {w_b ⊕ o_{i1}, w_b ⊕ w_a}`;
  - `α2 ∈ {w_e ⊕ o_{i2}, w_e ⊕ w_a, w_e ⊕ w_b}`.

Together with `rs.prod <= 2^58` and the mixed-radix bound `hsupp`, this is contradictory.

Calibration. This is one solid lemma of moderate size, about the level of a medium olympiad
counting argument. It has two mechanisms: a capacity count (58 true digits against `2^58`) and a
pigeonhole bijection (a surjection onto `Bool^58` from a set of size `<= 2^58`). I split it into
three children. Two of them are small helpers, each used twice or used as a black box. The third,
the pigeonhole case, carries most of the work.

## 2. Strategy

There are three fresh digits outside the 56-digit block `J`, so `D >= 59`. Two cases follow.

- **An obs bit appears in `α1` or `α2` (Cases A, B).** `pair_pattern_hi` gives an upper seed
  `υ_r = allOnes ^^^ r` on which both relevant obs bits are `0`. Every bit `>= 5` of `υ_r` is `1`,
  so 58 digits (`J`, `α0` and the obs-carrying digit) are true at `G υ_r`. Then `hsupp.1` forces
  exactly 58 true bits, and since `58 < 59 <= D`, `hsupp.2` forces `2^58 < rs.prod`.
  This contradicts `hprod`.
- **No obs bit in `α1`, `α2` (Case C).** The 58 pure-seed coordinates
  `P(g) = (d_{j_k}(g))_{k ∈ Sg}, d_{α1}(g), d_{α2}(g)` define a surjection from `Fin rs.prod` onto a
  type of size `2^58 >= rs.prod`, so `P` is a bijection. Two lower seeds `ℓ_r = r < 32` where
  `o_{i0}` differs have the same `P`-image (all bits `>= 5` vanish), so they have the same guess.
  But they differ at `α0`. Contradiction.

Source: this is the parent's s4 sketch (approved by the parent's reviewer, see
`nodes/regime_card56_impossible/scratch/reviewer_log.md`), re-derived and checked here in full.
Children: L1 (`card56_capacity58_contra`, the capacity count), L2 (`card56_upper_seed_allTrue`,
the upper-seed construction, used for both A and B), L3 (`card56_pure_seed_contra`, Case C, the
crux). The top-level proof is the width count plus a three-way case split.

## 3. Proof

**Seed facts (SF).** Each child re-derives these inline. For `k : Fin 64` with `5 <= k.val` and
`r : Fin 32`:
- (SF1) `(BitVec.ofNat 64 r.val).getLsbD k.val = false`. By `BitVec.getLsbD_ofNat` the bit is
  `decide (k < 64) && r.testBit k`. `Nat.testBit_lt_two_pow` applies because
  `r < 32 = 2^5 <= 2^k` (`Nat.pow_le_pow_right`).
- (SF2) `(BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true`. Use
  `BitVec.getLsbD_xor` and `BitVec.getLsbD_allOnes` (which gives `decide (k.val < 64) = true`),
  then SF1, then `Bool.xor_false`.

The parent scaffold already compiles SF1 and SF2 (proof of `regime_card56_impossible`, `have SF1`
and `have SF2`); copy those proofs.

**Partner index.** For `i : Fin 64` let `i' : Fin 64 := if i.val = 0 then 1 else 0`. Then `i ≠ i'`:
if `i.val = 0` then `i' = 1`, otherwise `i' = 0`. Close with `Fin.ext_iff` and `omega` after
`split_ifs`.

---

1. [s1] [LEMMA] card56_capacity58_contra : if `rs.prod <= 2^58`, `hsupp` holds, `59 <= digitWidth rs`, and some `g : Fin rs.prod` has 58 digits all true (a set `T`, `T.card = 58`), then `False`.

   ```lean
   theorem card56_capacity58_contra {rs : List ℕ} (hprod : rs.prod ≤ 2 ^ 58)
       (hsupp : ∀ g : Fin rs.prod,
         2 ^ (trueBits rs g).card ≤ rs.prod ∧
         ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
       (hD : 59 ≤ digitWidth rs) (g : Fin rs.prod) (T : Finset (Fin (digitWidth rs)))
       (hT : T.card = 58) (hTtrue : ∀ j ∈ T, digitBits rs g j = true) : False
   ```
   **Proof.**
   - `T ⊆ trueBits rs g`: for `j ∈ T`, unfold `trueBits` and rewrite with
     `Finset.mem_filter`, `Finset.mem_univ` and `hTtrue j hj`.
   - Hence `58 <= n`, where `n := (trueBits rs g).card` (`Finset.card_le_card`, then `hT`).
   - `obtain ⟨h1, h2⟩ := hsupp g`.
   - `h1 : 2^n <= rs.prod <= 2^58` gives `n <= 58` (`(Nat.pow_le_pow_iff_right (by norm_num)).mp`).
     So `n = 58` (`omega`).
   - Then `n < digitWidth rs`, since `58 < 59 <= D`. So `h2` gives `2^n < rs.prod`.
   - Rewrite `n = 58`. Now `2^58 < rs.prod <= 2^58`, and `exact absurd (lt_of_lt_of_le h hprod)
     (lt_irrefl _)` closes the goal. Avoid relying on `omega` with `2^58`: use `lt_irrefl`.

   **Simplification evidence.** It mentions no seeds, no `obs` and no `G`, only arithmetic on one
   cardinality. It is under 15 lines.

2. [s2] [LEMMA] card56_upper_seed_allTrue : if every `j ∈ J` copies a seed bit `k ∈ Sg` with `k >= 5`, `d_α = w_a ⊕ o_{i0}` and `d_β = w_x ⊕ o_i` with `a, x >= 5`, then some seed `w` makes every digit in `insert β (insert α J)` true.

   ```lean
   theorem card56_upper_seed_allTrue {obs : u64 → u64} (hobs : DecObsProps11 obs)
       {rs : List ℕ} (G : u64 → Fin rs.prod) (Sg : Finset (Fin 64))
       (hSg5 : ∀ k ∈ Sg, 5 ≤ k.val) (J : Finset (Fin (digitWidth rs)))
       (hJ : ∀ j ∈ J, ∃ k ∈ Sg, ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val)
       (a x : Fin 64) (ha : 5 ≤ a.val) (hx : 5 ≤ x.val)
       (α β : Fin (digitWidth rs)) (i0 i : Fin 64)
       (hα : ∀ w : u64, digitBits rs (G w) α = (w.getLsbD a.val ^^ (obs w).getLsbD i0.val))
       (hβ : ∀ w : u64, digitBits rs (G w) β = (w.getLsbD x.val ^^ (obs w).getLsbD i.val)) :
       ∃ w : u64, ∀ j ∈ insert β (insert α J), digitBits rs (G w) j = true
   ```
   **Proof.**
   - *Pick the seed.* We want `r : Fin 32` with `o_{i0}(υ_r) = false` and `o_i(υ_r) = false`,
     where `υ_r := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`.
     - If `i0 ≠ i`: `hobs.pair_pattern_hi i0 i false false hne`.
     - If `i0 = i`: `hobs.pair_pattern_hi i0 i0' false false (partner ≠)` gives
       `o_{i0}(υ_r) = false`. Then `o_i(υ_r) = false` after `subst`.
   - Take `w := υ_r`. Let `j ∈ insert β (insert α J)` and split with `Finset.mem_insert`:
     - `j = β`: `hβ υ_r` gives `(υ_r)_x ^^ o_i(υ_r) = true ^^ false = true`, using SF2 at `x`.
     - `j = α`: `hα υ_r` gives `true ^^ false = true`, using SF2 at `a`.
     - `j ∈ J`: `hJ j hj` gives `k ∈ Sg` with `d_j(υ_r) = (υ_r)_k = true`, using SF2 at `k`
       with `hSg5 k hk`.

   **Simplification evidence.** No cardinality, no `hsupp`: one existential witness from one
   `DecObsProps11` field and one seed fact. It is used twice by the parent proof (Cases A and B),
   so it should be a named lemma (AGENTS.md: give a repeated argument one named lemma).

3. [s3] [LEMMA] [CRUX] card56_pure_seed_contra : with `Sg` (56 bits, all `>= 5`) covered by digits, distinct `a, b, e >= 5` outside `Sg`, `d_{α0} = w_a ⊕ o_{i0}`, `d_{α1} = w_b ⊕ w_a` and `d_{α2} ∈ {w_e ⊕ w_a, w_e ⊕ w_b}`, the bound `rs.prod <= 2^58` is contradictory.

   ```lean
   theorem card56_pure_seed_contra {obs : u64 → u64} (hobs : DecObsProps11 obs)
       {rs : List ℕ} (hprod : rs.prod ≤ 2 ^ 58)
       (G : u64 → Fin rs.prod) (Sg : Finset (Fin 64)) (hSgcard : Sg.card = 56)
       (hSg5 : ∀ k ∈ Sg, 5 ≤ k.val)
       (hcov : ∀ k ∈ Sg, ∃ j : Fin (digitWidth rs), ∀ w : u64,
         digitBits rs (G w) j = w.getLsbD k.val)
       (a b e : Fin 64) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (he : 5 ≤ e.val)
       (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (haS : a ∉ Sg) (hbS : b ∉ Sg) (heS : e ∉ Sg)
       (α0 α1 α2 : Fin (digitWidth rs)) (i0 : Fin 64)
       (h0 : ∀ w : u64, digitBits rs (G w) α0 = (w.getLsbD a.val ^^ (obs w).getLsbD i0.val))
       (h1 : ∀ w : u64, digitBits rs (G w) α1 = (w.getLsbD b.val ^^ w.getLsbD a.val))
       (h2 : (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD a.val)) ∨
         (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD b.val))) :
       False
   ```
   **Proof.** Start with `classical`.
   - **Digit choice.** `choose jk hjk using hcov`. This gives
     `jk : (k : Fin 64) → k ∈ Sg → Fin (digitWidth rs)` and
     `hjk : ∀ k hk w, digitBits rs (G w) (jk k hk) = w.getLsbD k.val`.
   - **Reduce `h2` to one parameter.** From `h2`, obtain `x : Fin 64` with `hx : x = a ∨ x = b`
     and `h2x : ∀ w, d_{α2}(w) = w_e ^^ w_x`: take `x := a` for the left disjunct and `x := b` for
     the right. Then `5 <= x.val` and `x ∉ Sg` follow from `hx`. The rest of the proof uses only
     `x`, `hx` and `h2x`. (Alternative: `rcases h2 with h2 | h2` at the top and run the argument
     twice. The two runs differ only in `e2'` below.)
   - **The map.** Let `C := ({k // k ∈ Sg} → Bool) × Bool × Bool` and
     `P : Fin rs.prod → C`, `P g := (fun k => digitBits rs g (jk k.1 k.2), digitBits rs g α1,
     digitBits rs g α2)`.
   - **Card of `C`.** `Fintype.card C = 2^58`. Rewrite with
     `Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hSgcard`. The goal
     becomes `2^56 * (2 * 2) = 2^58`, closed by `norm_num`. (`DecidableEq {k // k ∈ Sg}` comes from
     `Fin 64`'s `DecidableEq`. If `Fintype.card_coe` does not fire because of the instance, use
     `Fintype.card_subtype` / `Finset.card_attach` or `simp [hSgcard]`.)
   - **`P` is surjective.** Fix `(y, e1, e2) : C`. Define
     `e2' := if x = b then e2 ^^ e1 else e2`. (In the two-run variant: `e2' := e2` for `x = a`,
     `e2' := e2 ^^ e1` for `x = b`.) Let
     `w := BitVec.ofFnLE (fun k : Fin 64 => if hk : k ∈ Sg then y ⟨k, hk⟩ else if k = b then e1
     else if k = e then e2' else false)`.
     By `BitVec.getLsbD_ofFnLE` with `k.isLt` (and `Fin.eta`), `w.getLsbD k.val` is that function
     at `k`. Then:
     - `k ∈ Sg`: `w_k = y ⟨k, hk⟩`;
     - `w_a = false`, since `a ∉ Sg`, `a ≠ b` and `a ≠ e`;
     - `w_b = e1`, since `b ∉ Sg`;
     - `w_e = e2'`, since `e ∉ Sg` and `e ≠ b` (from `hbe`).

     Now check `P (G w) = (y, e1, e2)` with `Prod.ext` / `Prod.mk.injEq`:
     - first component: `funext ⟨k, hk⟩`. Then `hjk k hk w` gives `w_k = y ⟨k, hk⟩`;
     - second: `h1 w` gives `w_b ^^ w_a = e1 ^^ false = e1`;
     - third, `x = a`: `w_e ^^ w_a = e2 ^^ false = e2`;
     - third, `x = b`: `w_e ^^ w_b = (e2 ^^ e1) ^^ e1 = e2` (`Bool.xor_assoc`, `Bool.xor_self`,
       `Bool.xor_false`). Since `a ≠ b`, the `if x = b` resolves correctly in each branch.
   - **`P` is injective.** `Fintype.card_le_of_surjective P hsurj` gives
     `2^58 = card C <= card (Fin rs.prod) = rs.prod` (`Fintype.card_fin`). With `hprod`,
     `Fintype.card (Fin rs.prod) = Fintype.card C`. Then
     `(Fintype.bijective_iff_surjective_and_card P).mpr ⟨hsurj, hcard⟩` gives `Bijective P`. Take
     `.1`. (`Function.Surjective.injective_of_fintype` does **not** exist; the probe confirmed it.)
   - **Two colliding lower seeds.** Let `ℓ_r := BitVec.ofNat 64 r.val`.
     - `hobs.pair_pattern_lo i0 i0' true true (partner ≠)` gives `r1 : Fin 32` with
       `o_{i0}(ℓ_{r1}) = true`.
     - `hobs.pair_pattern_lo i0 i0' false false _` gives `r0` with `o_{i0}(ℓ_{r0}) = false`.
     - For both `r ∈ {r0, r1}`, `P (G ℓ_r) = (fun _ => false, false, false)`:
       - `Sg` coordinates: `hjk` and SF1 at `k` (`hSg5`);
       - `α1`: `h1` plus SF1 at `b` and `a` gives `false ^^ false`;
       - `α2`: `h2x` plus SF1 at `e` and `x` gives `false ^^ false`. Here `5 <= x` follows from
         `x = a ∨ x = b`; in the two-run variant use SF1 at `a` or `b` directly.
     - Hence `P (G ℓ_{r0}) = P (G ℓ_{r1})`, and injectivity gives `G ℓ_{r0} = G ℓ_{r1}`.
   - **Contradiction.** By `h0`, `d_{α0}(ℓ_{r0}) = false ^^ false = false` and
     `d_{α0}(ℓ_{r1}) = false ^^ true = true` (SF1 at `a`). But `d_{α0}(ℓ_r)` is
     `digitBits rs (G ℓ_r) α0`, and the two guesses are equal, so `false = true`.

   **Simplification evidence.** It uses neither `hsupp`, nor `J`, nor any fact about `digitWidth`.
   This is a single-case pigeonhole argument with one explicit seed construction, one of three
   cases of the parent with the capacity machinery removed.

4. [s4] [ELEM] Width count: `59 <= digitWidth rs`.

   Let `J3 := insert α2 (insert α1 (insert α0 J))`. Apply `Finset.card_insert_of_notMem` three
   times, with `hα2`, `hα1` and `hα0` (outermost first). Each call needs its own `DecidableEq`;
   `Fin` has one. This gives `J3.card = 56 + 1 + 1 + 1 = 59` (`hJcard`, `omega`).
   `Finset.card_le_univ J3` with `Fintype.card_fin` gives `J3.card <= digitWidth rs`. So
   `hD : 59 <= digitWidth rs`.

5. [s5] [ELEM] Case split and close.

   `rcases h1 with ⟨i1, h1⟩ | h1`.
   - **Case A** (`d_{α1} = w_b ⊕ o_{i1}`).
     - `obtain ⟨w, hw⟩ := card56_upper_seed_allTrue hobs G Sg hSg5 J hJ a b ha hb α0 α1 i0 i1 h0 h1`.
     - `T := insert α1 (insert α0 J)`, with
       `T.card = 58` by `Finset.card_insert_of_notMem hα1`,
       `Finset.card_insert_of_notMem hα0` and `hJcard`.
     - `exact card56_capacity58_contra hprod hsupp hD (G w) T hTcard hw`.
   - **Otherwise** `rcases h2 with ⟨i2, h2⟩ | h2`.
     - **Case B** (`d_{α2} = w_e ⊕ o_{i2}`).
       - `hα2' : α2 ∉ insert α0 J := fun h => hα2 (Finset.mem_insert_of_mem h)`.
       - `obtain ⟨w, hw⟩ := card56_upper_seed_allTrue hobs G Sg hSg5 J hJ a e ha he α0 α2 i0 i2 h0 h2`.
       - `T := insert α2 (insert α0 J)`, with `T.card = 58` by
         `Finset.card_insert_of_notMem hα2'`, `Finset.card_insert_of_notMem hα0` and `hJcard`.
       - Close with `card56_capacity58_contra` as in Case A.
     - **Case C** (`h1 : ∀ w, d_{α1} = w_b ^^ w_a`, `h2` the remaining two-way disjunction).
       `exact card56_pure_seed_contra hobs hprod G Sg hSgcard hSg5 hcov a b e ha hb he hab hae hbe
       haS hbS heS α0 α1 α2 i0 h0 h1 h2`.
       Here `h2` has exactly the shape
       `(∀ w, … ^^ w.getLsbD a.val) ∨ (∀ w, … ^^ w.getLsbD b.val)`, which is the target's second
       and third disjuncts in order.

   Every hypothesis of the target is consumed: `hSgcard` (L3), `hJcard` (width, T),
   `hJ` (L2), `hcov` (L3), and `hsupp`, `hprod` (L1, L3). The distinctness facts go to L3.

## 4. Supporting Evidence & Positive Test Cases

Script: `scratch/check.py`.

1. **Capacity analog of L1 under the real mixed-radix digit model** (head digit
   `(g // tail.prod).testBit i` for `i < clog2 r`, tail recursive on `g % tail.prod`). Range: all
   `rs` of length 1-3 with entries `1..9`, and all `M <= 11` with `prod <= 2^M` and `D >= M+1`.
   - Result: **314 `(rs, M)` pairs, 0 guesses with `>= M` true digits.**
   - So the configuration L1 excludes, `M = 58` true digits with `D >= 59` and `prod <= 2^58`,
     is excluded in every small analog.
   - Example: `rs = [3,5,7]`. Here `prod = 105 <= 128 = 2^7` and `D = 2+3+3 = 8 >= 7 + 1`, and no
     `g < 105` has 7 true digits.
   - L1 itself is pure arithmetic from `hsupp`:
     - `n >= 58` and `2^n <= 2^58` give `n = 58`;
     - `58 < 59 <= D` gives `2^58 < prod <= 2^58`.
2. **L3 surjectivity witness.** Toy run with 3 `Sg` bits, for both `x = a` and `x = b`, over all
   `y ∈ Bool^3` and `e1, e2 ∈ Bool`. The constructed seed hits `(y, e1, e2)` every time:
   **0 failures in 64 checks.**

   Worked instance, `x = b`, `y = 0`, `e1 = 1`, `e2 = 0`:
   - `e2' = 0 ⊕ 1 = 1`, so `w = 2^b + 2^e`;
   - `α1 = w_b ⊕ w_a = 1 ⊕ 0 = 1 = e1`;
   - `α2 = w_e ⊕ w_b = 1 ⊕ 1 = 0 = e2`.
3. **Seed facts.** For all `r < 32` and `5 <= k < 64`, bit `k` of `r` is `0` and bit `k` of
   `(2^64-1) ⊕ r` is `1`: **0 failures** (`32 * 59 * 2` checks).
4. **Card arithmetic.**
   - `|C| = 2^56 · 2 · 2 = 2^58`.
   - Width: `56 + 3 = 59`.
   - `T` in Cases A and B: `56 + 2 = 58`.
5. **Mathlib probe** (`scratch/probe.lean`, compiled with the project imports). These exist with
   the shapes used above:
   - `digitBits : (rs : List ℕ) → Fin rs.prod → Fin (digitWidth rs) → Bool`;
   - `Fintype.card_le_of_surjective`, `Fintype.bijective_iff_surjective_and_card`;
   - `Fintype.card_fun` (needs `DecidableEq α`), `Fintype.card_prod`, `Fintype.card_bool`,
     `Fintype.card_coe`, `Fintype.card_fin`;
   - `Finset.card_insert_of_notMem`, `Finset.card_le_card`, `Finset.card_le_univ`,
     `Finset.subset_iff`;
   - `Nat.pow_le_pow_iff_right`, `Nat.testBit_lt_two_pow`;
   - `BitVec.getLsbD_ofFnLE` (`= if h : i < n then f ⟨i, h⟩ else false`), `BitVec.getLsbD_ofNat`,
     `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`;
   - `Bool.xor_false`, `Bool.xor_self`.

   `Function.Surjective.injective_of_fintype` is **unknown** (do not use it).

## 5. Adversarial Refutation & Falsification Attempts

1. **`i0 = i1` (or `i0 = i2`) in Cases A/B.** `pair_pattern_hi` needs distinct indices. This is
   handled by the partner index `i0'`, after which `o_i = o_{i0}` follows by `subst`. Covered
   in L2.
2. **`x` in L2 equal to `a`?** It cannot happen at the call sites (`x ∈ {b, e}`, both `≠ a`), and
   L2 does not need `x ≠ a`: SF2 makes `w_x = true` for any `x >= 5`. No hidden hypothesis.
3. **`α1 = w_b ⊕ w_a` together with `α2 = w_e ⊕ w_b`: is the surjection valid?** Yes, via
   `e2' = e2 ⊕ e1` (§4.2). The three pure functionals `w_b ⊕ w_a`, `w_e ⊕ w_x` and `(w_k)_{k ∈ Sg}`
   are linearly independent because `a, b, e, Sg` are pairwise distinct. If `a = b` were
   allowed, `α1 ≡ 0` and surjectivity would fail. That is why `hab` is a hypothesis of L3.
4. **Does L3 need the `α`s distinct or outside `J`?** No. The contradiction is a collision of
   guesses, which only needs `P` injective and `d_{α0}` to differ on two lower seeds. The
   statement is therefore weaker in its hypotheses (stronger as a lemma), with nothing missing.
5. **Could the `Sg`-digits `jk k` coincide for different `k`?** That would only make surjectivity
   fail, but surjectivity was proved directly (each `jk k` reads `w_k`, and distinct `k` give
   independent bits). Two distinct `k` with the same `jk` would force `w_k = w_{k'}` for all `w`,
   which is false, so it cannot happen anyway. Nothing to assume.
6. **Large `D`, small product** (`rs = [3, 5, 2^54]`, product `15·2^54 < 2^58`, `D = 59`). Cases
   A/B are not refuted by `hsupp.1` alone. The strict half `hsupp.2` (`58 < D`) is what bites, and
   L1 uses it. Case C never mentions `D`.
7. **`hprod` slack** (`rs.prod < 2^58`). L1: `2^58 < prod` is still contradicted. L3:
   `card C = 2^58 <= prod` contradicts it even earlier. Since `card_le_of_surjective` already
   forces equality, the bijection argument is uniform.
8. **Degenerate `digitWidth`.** `hD : 59 <= D` is derived, not assumed, and L3 does not need it.

No counterexample found.

## 6. Freshness & Anti-Recycling Audit

- Briefing §5/§6: 0 prior attempts and no retired decompositions, so nothing is recycled.
- The three child names (`card56_capacity58_contra`, `card56_upper_seed_allTrue`,
  `card56_pure_seed_contra`) do not appear among the accessible nodes. Those are
  `mixed_radix_bounds` (proved; not needed, since `hsupp` arrives as a hypothesis),
  `card56_structure`, `gate_step_extra_wire` and `mixed_gate_semantics`, all with different content.
- No step cites an unproved node.

## 7. Open Risks

- **L3 instance plumbing.** `Fintype.card_fun` needs `DecidableEq {k // k ∈ Sg}`. This comes from
  `Fin 64`, but under `classical` there may be an instance mismatch with `Fintype.card_coe`. The
  fallback is `simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
  Fintype.card_coe, hSgcard]` or `rw [Fintype.card_congr …]`. This is risk of effort, not of
  mathematics.
- **L3 `BitVec.ofFnLE` evaluation.** `getLsbD_ofFnLE` returns `f ⟨k.val, h⟩`. Rewriting it to
  `f k` needs `Fin.eta` (or `simp [k.isLt]`). The parent scaffold's `T1` uses exactly
  `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte]`.
- **L1 `2^58` literals.** Avoid `omega` on `2^58`-sized terms after `subst`. Use `lt_irrefl` or
  `Nat.lt_irrefl` on `lt_of_lt_of_le`.
