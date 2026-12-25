# Blueprint: digitBits_pow_two_bijective
Revision: 1

## 1. Statement

For every list of naturals `rs` and every `M : ℕ` with `rs.prod = 2 ^ M`:
(i) `digitWidth rs = M`, and
(ii) `digitBits rs : Fin rs.prod → (Fin (digitWidth rs) → Bool)` is a bijection.

Definitions (from `Minecraft/Computability/Unranker.lean`, lines 616-633):
```
digitWidth []        = 0
digitWidth (r :: rs) = Nat.clog 2 r + digitWidth rs
digitBits [] _       = Fin.elim0
digitBits (r :: rs) g = Fin.append (fun i => (g.val / rs.prod).testBit i)
                                   (digitBits rs (Fin.modNat (m := r) g))
```
Here `(r :: rs).prod = r * rs.prod` holds by `rfl` (probe-checked), so `g : Fin (r * rs.prod)`,
and `(Fin.modNat g).val = g.val % rs.prod` holds by `rfl` (probe-checked).
Available rewriting lemmas (already proved in the repo, probe-checked):
- `digitBits_cons_castAdd r rs g i : digitBits (r :: rs) g (Fin.castAdd (digitWidth rs) i) = (↑g / rs.prod).testBit ↑i`
- `digitBits_cons_natAdd r rs g j : digitBits (r :: rs) g (Fin.natAdd (Nat.clog 2 r) j) = digitBits rs g.modNat j`

No difference from the formal signature.

Calibration: this is the standard fact "mixed-radix representation with all radices powers of two
is exactly binary representation", a textbook-exercise-level induction. It is easier than e.g.
`Nat.digits` bijectivity lemmas in Mathlib. It splits into one induction plus two separable
arithmetic facts (factor a power of two; recombine a number from its quotient bits and remainder).

## 2. Strategy

Induction on `rs`, generalizing `M`. In the cons case `r * rs.prod = 2 ^ M`, so both factors are
powers of two (`r = 2^a`, `rs.prod = 2^b`, `a + b = M`), and `Nat.clog 2 (2^a) = a` gives the width
claim from the IH. Bijectivity reduces (domain and codomain both have `2^M` elements,
`Fintype.bijective_iff_injective_and_card`) to injectivity: equal bit-vectors give equal tail bits
(hence equal remainders `g % P` by IH injectivity) and equal head bits `0..a-1` of `g / P`; since
`g / P < 2^a`, all higher bits vanish, so `g / P` is equal too and `g = P*(g/P) + g%P` is determined.

## 3. Proof

1. [s1] [LEMMA] two_pow_factor_of_mul_eq : ∀ (r P M : ℕ), r * P = 2 ^ M → ∃ a b : ℕ, r = 2 ^ a ∧ P = 2 ^ b ∧ a + b = M.

   Proof sketch. From `h : r * P = 2 ^ M`:
   - `r ∣ 2 ^ M` by `Dvd.intro P h`; then `(Nat.dvd_prime_pow Nat.prime_two).1` gives `a ≤ M` with `r = 2 ^ a`.
   - `P ∣ 2 ^ M` by `Dvd.intro_left r h`; same lemma gives `b` with `P = 2 ^ b`.
   - Substituting, `2 ^ a * 2 ^ b = 2 ^ M`, i.e. `2 ^ (a + b) = 2 ^ M` by `← pow_add`, so
     `a + b = M` by `Nat.pow_right_injective (le_refl 2)`.
   Checked names: `Nat.dvd_prime_pow : Nat.Prime p → (i ∣ p ^ m ↔ ∃ k ≤ m, i = p ^ k)`,
   `Dvd.intro (c) : a * c = b → a ∣ b`, `Dvd.intro_left (c) : c * a = b → a ∣ b`,
   `Nat.pow_right_injective : 2 ≤ a → Injective (a ^ ·)`.

2. [s2] [LEMMA] eq_of_div_testBit_of_mod_eq : ∀ (a P x y : ℕ), 0 < P → x < 2 ^ a * P → y < 2 ^ a * P → (∀ i < a, (x / P).testBit i = (y / P).testBit i) → x % P = y % P → x = y.

   Proof sketch.
   - `x / P < 2 ^ a` by `(Nat.div_lt_iff_lt_mul hP).2 hx` (`Nat.div_lt_iff_lt_mul : 0 < k → (x / k < y ↔ x < y * k)`); likewise `y / P < 2 ^ a`.
   - Claim `∀ i, (x / P).testBit i = (y / P).testBit i`. Case `i < a`: hypothesis. Case `a ≤ i`:
     `2 ^ a ≤ 2 ^ i` (`Nat.pow_le_pow_right (by norm_num) hai`), so `x / P < 2 ^ i` and
     `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false` makes both sides `false`.
   - Hence `x / P = y / P` by `Nat.eq_of_testBit_eq`.
   - `x = P * (x / P) + x % P` and `y = P * (y / P) + y % P` by `Nat.div_add_mod`; rewrite with the
     two equalities: `x = y`. (`omega`-free: `rw [← Nat.div_add_mod x P, ← Nat.div_add_mod y P, hdiv, hmod]`.)

3. [s3] [ELEM] Induction on `rs` generalizing `M`; base case `rs = []`.

   `h : [].prod = 2 ^ M` is `1 = 2 ^ M`. `Nat.pow_eq_one : a ^ n = 1 ↔ a = 1 ∨ n = 0` gives
   `M = 0` (the `2 = 1` branch is absurd). Width: `digitWidth [] = 0 = M` (`rfl` after `subst`).
   Bijectivity: use `Fintype.bijective_iff_injective_and_card`.
   Injective: any `g g' : Fin [].prod = Fin 1` have `g.val < 1`, `g'.val < 1`, so `Fin.ext (by omega)`
   (or `Subsingleton.elim` after `show Fin 1`). Card: `Fintype.card (Fin 1) = 1` and
   `Fintype.card (Fin 0 → Bool) = 2 ^ 0 = 1` via `simp [Fintype.card_fun, digitWidth]`.
   (Alternative for surjectivity: given `f`, take `⟨0, by simp⟩` and `funext x; exact x.elim0`
   — `digitWidth [] = 0` is definitional.)

4. [s4] [ELEM] Cons case `rs = r :: rs`, IH: `∀ M, rs.prod = 2 ^ M → digitWidth rs = M ∧ Bijective (digitBits rs)`.

   `h : r * rs.prod = 2 ^ M` (definitionally `(r :: rs).prod`; use `List.prod_cons` if needed).
   Apply s1 with `P := rs.prod`: obtain `a b`, `hr : r = 2 ^ a`, `hP : rs.prod = 2 ^ b`, `hab : a + b = M`.
   IH at `b` with `hP`: `hw : digitWidth rs = b`, `hbij : Bijective (digitBits rs)`.
   `subst hr` (r is a local variable). Set `hclog : Nat.clog 2 (2 ^ a) = a := Nat.clog_pow 2 a (by norm_num)`.
   Also `hPpos : 0 < rs.prod` (rewrite `hP`, `Nat.pos_pow_of_pos`/`by positivity`).

   Width: `digitWidth (2^a :: rs) = Nat.clog 2 (2^a) + digitWidth rs = a + b = M`:
   `simp only [digitWidth, hclog, hw, hab]` (or `show Nat.clog 2 (2^a) + digitWidth rs = M; rw [hclog, hw, hab]`).
   Call this `hwidth`.

5. [s5] [ELEM] Cons case, cardinality: `Fintype.card (Fin (2^a :: rs).prod) = Fintype.card (Fin (digitWidth (2^a :: rs)) → Bool)`.

   LHS `= (2^a :: rs).prod = 2^a * rs.prod = 2 ^ M` by `Fintype.card_fin` and `h`.
   RHS `= 2 ^ digitWidth (2^a :: rs) = 2 ^ M` by `Fintype.card_fun`, `Fintype.card_bool`,
   `Fintype.card_fin`, `hwidth`. `simp [Fintype.card_fun, h, hwidth]` should close it; if `simp`
   rewrites `h` awkwardly, do `rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, hwidth]; exact h`
   (with `List.prod_cons` to expose `2^a * rs.prod`).

6. [s6] [ELEM] Cons case, injectivity of `digitBits (2^a :: rs)`.

   Let `g g' : Fin (2^a * rs.prod)` with `heq : digitBits (2^a :: rs) g = digitBits (2^a :: rs) g'`.
   - Tail: for each `j : Fin (digitWidth rs)`, `congrFun heq (Fin.natAdd (Nat.clog 2 (2^a)) j)` rewritten
     by `digitBits_cons_natAdd` on both sides gives `digitBits rs g.modNat j = digitBits rs g'.modNat j`.
     So `funext` and `hbij.1` give `g.modNat = g'.modNat`; taking `.val` (definitionally `% rs.prod`):
     `hmod : g.val % rs.prod = g'.val % rs.prod` (`congrArg Fin.val`, closes by `rfl`/`simpa [Fin.modNat]`).
   - Head: for `i < a`, `hi' : i < Nat.clog 2 (2^a)` by `hclog ▸ hi`; `congrFun heq (Fin.castAdd (digitWidth rs) ⟨i, hi'⟩)`
     rewritten by `digitBits_cons_castAdd` gives `(g.val / rs.prod).testBit i = (g'.val / rs.prod).testBit i`.
   - Bounds: `g.isLt : g.val < 2^a * rs.prod`, likewise `g'`.
   - Apply s2 with `a, P := rs.prod, x := g.val, y := g'.val` and `hPpos`: `g.val = g'.val`, then `Fin.ext`.

7. [s7] [ELEM] Combine: `⟨hwidth, (Fintype.bijective_iff_injective_and_card _).2 ⟨s6, s5⟩⟩`.

   Checked names: `Fintype.bijective_iff_injective_and_card f : Bijective f ↔ Injective f ∧ card α = card β`,
   `Fintype.card_fun : card (α → β) = card β ^ card α`, `Fintype.card_bool`, `Fintype.card_fin`,
   `Nat.clog_pow : 1 < b → Nat.clog b (b ^ x) = x`, `Nat.eq_of_testBit_eq`, `Nat.testBit_lt_two_pow`,
   `Nat.div_add_mod : n * (m / n) + m % n = m`. NOTE: `Nat.testBit_eq_false_of_lt` does NOT exist
   (probe: unknown constant); use `Nat.testBit_lt_two_pow`.

   Alternative route for bijectivity (if injectivity bookkeeping is awkward): strengthen the
   induction to `digitWidth rs = M ∧ ∀ t, DigitsFit rs t`; cons case of `DigitsFit` needs
   `(BitVec.ofFnLE _ : BitVec (Nat.clog 2 (2^a))).toNat < 2^a`, which is `BitVec.isLt` plus `hclog`.
   Then `exists_digitBits_eq` gives surjectivity and `Fintype.bijective_iff_surjective_and_card`
   closes with the same card computation s5.

## 4. Supporting Evidence & Positive Test Cases

`scratch/test_cases.py` re-implements `digitWidth`/`digitBits` exactly (head digit `g // prod(tail)`,
low bits first, tail on `g % prod(tail)`, `clog2` with `clog 2 0 = clog 2 1 = 0`) and checks, for
all lists of length 0..3 with entries `2^e`, `e ∈ {0,1,2,3}` (85 lists, including `[]`, `[1]`, `[1,1,2]`),
that `digitWidth rs = Σ e` and that the image of `digitBits rs` has exactly `2^M` distinct vectors of
length `M`. All 85 pass.

Hand example: `rs = [4, 2]`, `M = 3`. `digitWidth = clog 2 4 + clog 2 2 = 2 + 1 = 3`. For `g = 5`:
head `5 / 2 = 2 = 0b10` → bits `(0,1)`; tail `5 % 2 = 1` → bit `(1)`; vector `(0,1,1)`.
The 8 values `g = 0..7` give `(0,0,0),(0,0,1),(1,0,0),(1,0,1),(0,1,0),(0,1,1),(1,1,0),(1,1,1)`: all distinct.

s2 instance: `a = 2, P = 2, x = 5, y = 5`: trivially equal; `x = 5, y = 4`: `5/2 = 2 = 4/2`, but
`5 % 2 = 1 ≠ 0 = 4 % 2`, hypothesis fails as expected.

## 5. Adversarial Refutation & Falsification Attempts

- `rs = []`: product 1 forces `M = 0`; `Fin 1 → (Fin 0 → Bool)` is a bijection of singletons. OK.
- Entries equal to 1 (`2^0`): `clog 2 1 = 0` contributes no bits, quotient `g / P < 1` so `g / P = 0`; s2 with `a = 0` has vacuous bit hypothesis and `x < P` forces `x = x % P`. Checked `[1,4]`, `[1,1,2]` in Python: bijective.
- Entry 0: impossible, product would be `0 ≠ 2^M`.
- Non-power-of-two entries (`[3]`, `[6]`, `[2,3]`): product is not a power of two, so outside the hypothesis; Python confirms these are NOT surjective (image 3 < 4, 6 < 8), showing the hypothesis is used exactly in s1.
- s2 without `0 < P`: `P = 0` would make `x < 2^a * 0` false, so harmless, but `Nat.div_lt_iff_lt_mul` needs it; kept as hypothesis (discharged by `rs.prod = 2^b > 0`).
- s2 at `a ≤ i` boundary `i = a`: `x / P < 2^a = 2^i` so bit `a` is zero. OK.

No counterexample found.

## 6. Freshness & Anti-Recycling Audit

No prior attempts (§5, §6 of context empty). s1 and s2 are new, purely arithmetic, and do not
mention `digitBits`/`digitWidth`; neither cites a sibling. No unproved sibling is cited.

## 7. Open Risks

- Dependent-type friction after `subst hr`: `Fin.castAdd`/`Fin.natAdd` indices mention
  `Nat.clog 2 (2^a)`, which must NOT be rewritten inside types; only rewrite Prop-level bounds
  (`i < Nat.clog 2 (2^a)` from `i < a`). The plan above respects this.
- `List.prod` unfolding: `(r :: rs).prod = r * rs.prod` is `rfl` in this toolchain (probe), so
  `g.isLt` already has the right shape up to defeq; use `List.prod_cons` if a rewrite is needed.
