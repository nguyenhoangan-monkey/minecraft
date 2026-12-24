# Blueprint: synth_mulConst
Revision: 1

## 1. Statement

```lean
theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w)
```

Definitions (shared header, read from `nodes/synth_xorWord/proof_scaffold.lean`):
- `wordBits W = Set.range fun i : Fin w => fun x => (W x).getLsbD i`
- `constBits n = {fun _ => false, fun _ => true}`
- `shiftSum X p₀ ps = ps.foldl (fun acc p => acc + (X <<< p)) (X <<< p₀)`, i.e. `X·2^{p₀} + Σ_{p∈ps} X·2^p (mod 2^w)`.
- `shiftSumCost w ps = (ps.map fun p => 5 * (w - p)).sum` (truncated `ℕ` subtraction: a shift `p ≥ w` costs 0).

In words: if the constant `K` is written as `P − Q` with `P = 2^{p₀} + Σ_{p∈ps} 2^p` and
`Q = 2^{q₀} + Σ_{q∈qs} 2^q` (mod `2^w`), then from the bits of `X` (and the two constants)
the bits of `X·K` can be built with `Σ_{p∈ps} 5(w−p) + Σ_{q∈qs} 5(w−q) + 6w` GF(2) gates.
No deviation from the formal statement.

Calibration: this is the textbook "shift-and-add multiplication by a constant" (CSD / NAF
recoding), comparable to a short exercise in a digital-design course. The algebra is a ring
identity; the circuit content is one ripple adder per nonzero digit plus one subtractor. I
expect three genuinely separable claims plus one shared gadget: (i) the ring identity,
(ii) the list-induction plumbing of the chain, (iii) the cost of one "add a shifted copy"
step (where the only arithmetic of the node lives), (iv) the existing subtractor node.

## 2. Strategy

Multiplication by `K = P − Q` distributes: `X·K = X·P − X·Q`, and `X·P = shiftSum X p₀ ps`
because `X <<< p = X·(1 <<< p)` (ring identity, s1). So the circuit computes the two chains
`shiftSum X p₀ ps`, `shiftSum X q₀ qs` and subtracts them (`synth_subWord`, `6w`). A chain
starts from `X <<< p₀`, which is free (every bit is a bit of `X` or `false`), and each step
`acc ↦ acc + (X <<< p)` is free when `p ≥ w` and otherwise only touches the top `w − p`
bits: those are `acc[p..w) + X[0..w−p)`, one `(w−p)`-bit ripple-carry adder (`5(w−p)`
gates), while the low `p` bits are copied. The chain induction (s2) takes the step cost as a
hypothesis, so all four children are independent and run in parallel.

This plan is the one sketched in the root blueprint (`nodes/high59Unranker_1_0_v0/scratch/blueprint.md`,
step s11) and in the parent (`nodes/synth_lo3/scratch/blueprint.md`, step s2), re-checked here
and re-cut so the children are independent. The crux is s3 (`synth_addShift`), the only step
with bit arithmetic.

## 3. Proof

Notation: `S0 := wordBits X ∪ constBits n`. `P' x := shiftSum (X x) p₀ ps`,
`Q' x := shiftSum (X x) q₀ qs`.

1. [s1] [LEMMA] shiftSum_eq_mul : for every `w`, `X : BitVec w`, `p₀ : ℕ`, `ps : List ℕ`, `shiftSum X p₀ ps = X * shiftSum (1#w) p₀ ps`.

```lean
theorem shiftSum_eq_mul {w : ℕ} (X : BitVec w) (p₀ : ℕ) (ps : List ℕ) :
    shiftSum X p₀ ps = X * shiftSum (1#w) p₀ ps
```
   Proof sketch (complete).
   - (a) Shift as multiplication: for every `p`, `X <<< p = X * (1#w <<< p)`. This is
     `BitVec.shiftLeft_eq_mul_twoPow X p : X <<< p = X * BitVec.twoPow w p` together with
     `BitVec.twoPow w p = 1#w <<< p`, which is the *definition* of `BitVec.twoPow`
     (`def twoPow (w i : Nat) : BitVec w := 1#w <<< i`), so `rfl` / `unfold BitVec.twoPow`.
   - (b) Accumulator generalization, by induction on `ps` generalizing `acc : BitVec w`:
     `ps.foldl (fun a p => a + (X <<< p)) (X * acc) = X * ps.foldl (fun a p => a + (1#w <<< p)) acc`.
     * `ps = []`: both sides are `X * acc` (`List.foldl_nil`, `rfl`).
     * `ps = p :: ps'`: by `List.foldl_cons` the left side is
       `ps'.foldl _ (X * acc + (X <<< p))`; rewrite `X <<< p = X * (1#w <<< p)` by (a) and
       `X * acc + X * (1#w <<< p) = X * (acc + (1#w <<< p))` by `← BitVec.mul_add`
       (`BitVec.mul_add : x * (y + z) = x * y + x * z`); then the IH at
       `acc := acc + (1#w <<< p)` gives `X * ps'.foldl _ (acc + (1#w <<< p))`, which is the
       right side after `List.foldl_cons`.
   - (c) Unfold `shiftSum`: the left seed is `X <<< p₀ = X * (1#w <<< p₀)` by (a); apply (b)
     with `acc := 1#w <<< p₀`. The right side is literally `X * shiftSum (1#w) p₀ ps`.

2. [s2] [LEMMA] synth_shiftChain : given that one step `A ↦ A + (X <<< p)` costs `5 * (w - p)` for every word `A` and every `p`, the chain `shiftSum X p₀ ps` costs `shiftSumCost w ps` from `wordBits X ∪ constBits n`.

```lean
theorem synth_shiftChain {n w : ℕ} (X : (Fin n → Bool) → BitVec w)
    (hstep : ∀ (A : (Fin n → Bool) → BitVec w) (p : ℕ),
      Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
        (wordBits fun x => A x + (X x <<< p)) (5 * (w - p)))
    (p₀ : ℕ) (ps : List ℕ) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => shiftSum (X x) p₀ ps)
      (shiftSumCost w ps)
```
   Proof sketch (complete; pure `Synthesis` plumbing, no arithmetic).
   - (a) General accumulator, by induction on `ps` generalizing `A : (Fin n → Bool) → BitVec w`:
     `Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
        (wordBits fun x => ps.foldl (fun acc p => acc + (X x <<< p)) (A x)) (shiftSumCost w ps)`.
     * `ps = []`: the target is `wordBits fun x => A x` (`List.foldl` on `[]` reduces by
       `rfl`), which is `wordBits A ⊆` the sources: `Synthesis.of_subset
       (Set.subset_union_left.trans Set.subset_union_left)`. Cost `shiftSumCost w [] = 0`
       (`rfl` or `simp [shiftSumCost]`).
     * `ps = p :: ps'`: put `A' := fun x => A x + (X x <<< p)`. Then
       `h1 := hstep A p : Synthesis (wordBits A ∪ wordBits X ∪ constBits n) (wordBits A') (5*(w-p))`.
       IH at `A'`: `Synthesis (wordBits A' ∪ wordBits X ∪ constBits n) T (shiftSumCost w ps')`
       with `T = wordBits fun x => ps'.foldl _ (A' x)`. Enlarge its sources by
       `Synthesis.mono` along
       `wordBits A' ∪ wordBits X ∪ constBits n ⊆ (wordBits A ∪ wordBits X ∪ constBits n) ∪ wordBits A'`
       (each of the three pieces lands in a union component; `rcases hf with (h | h) | h`
       then `simp only [Set.mem_union, h, true_or, or_true]`). `Synthesis.trans h1 IH'`
       gives target `T` at cost `5*(w-p) + shiftSumCost w ps'`. `T` is definitionally the
       target for `p :: ps'` (`List.foldl_cons`: `foldl f (A x) (p :: ps') = foldl f (A x + (X x <<< p)) ps'`).
       Cost: `shiftSumCost w (p :: ps') = 5 * (w - p) + shiftSumCost w ps'` by
       `simp [shiftSumCost]` (`List.map_cons`, `List.sum_cons`); use `Synthesis.mono`
       with `le_of_eq`.
   - (b) Seed. Apply (a) with `A := fun x => X x <<< p₀`; the target
     `wordBits fun x => ps.foldl _ (X x <<< p₀)` is definitionally
     `wordBits fun x => shiftSum (X x) p₀ ps` (`unfold shiftSum` / `show`). Shrink the
     sources by `Synthesis.mono` along
     `wordBits (fun x => X x <<< p₀) ∪ wordBits X ∪ constBits n ⊆ wordBits X ∪ constBits n`.
     The only nontrivial piece is `wordBits (fun x => X x <<< p₀)`: for `i : Fin w`,
     `BitVec.getLsbD_shiftLeft` gives
     `(X x <<< p₀).getLsbD i = (decide (i < w) && !decide (i < p₀) && (X x).getLsbD (i - p₀))`.
     * `i < p₀`: the bit function is `fun _ => false`, which is in `constBits n`
       (`Or.inr (Or.inl rfl)` in `S0`, after `funext x; simp [hi]`).
     * `p₀ ≤ i`: the bit function is `fun x => (X x).getLsbD (i - p₀)` with
       `i - p₀ < w`, i.e. `⟨⟨i - p₀, _⟩, rfl⟩ ∈ wordBits X`.

3. [s3] [LEMMA] [CRUX] synth_addShift : adding a shifted copy `X <<< p` to a word `A` costs `5 * (w - p)` gates from the bits of `A`, `X` and the constants.

```lean
theorem synth_addShift {n w : ℕ} (A X : (Fin n → Bool) → BitVec w) (p : ℕ) :
    Synthesis gf2Interp (wordBits A ∪ wordBits X ∪ constBits n)
      (wordBits fun x => A x + (X x <<< p)) (5 * (w - p))
```
   Proof sketch (complete). Write `S1 := wordBits A ∪ wordBits X ∪ constBits n`.
   - Case `w ≤ p`. `X x <<< p = 0#w` (`BitVec.shiftLeft_eq_zero : w ≤ n → x <<< n = 0#w`)
     and `A x + 0#w = A x` (`BitVec.add_zero`), so the target is `wordBits A ⊆ S1`:
     `Synthesis.of_subset`, cost `0 ≤ 5 * (w - p)`.
   - Case `p < w` (the argument below works for `p ≤ w`). Put `m := w - p`, so `w = p + m`.
     * (B) Bit identity — recommended as this node's own `[LEMMA]`:
       ```lean
       theorem getLsbD_add_shiftLeft {w : ℕ} (a y : BitVec w) (p i : ℕ) (hp : p ≤ w) (hi : i < w) :
           (a + (y <<< p)).getLsbD i =
             if i < p then a.getLsbD i else (a.extractLsb' p (w - p) + y.setWidth (w - p)).getLsbD (i - p)
       ```
       Proof via `Nat`. Let `α = a.toNat`, `η = y.toNat`, `m = w - p`, `2^w = 2^m * 2^p`
       (`Nat.pow_add` after `w = m + p`).
       - `(y <<< p).toNat = η * 2^p % 2^w` (`BitVec.toNat_shiftLeft`, `Nat.shiftLeft_eq`)
         `= (η % 2^m) * 2^p` (`Nat.mul_mod_mul_right : x * z % (y * z) = x % y * z`).
       - Put `N := α + (η % 2^m) * 2^p`. Left side, via `BitVec.testBit_toNat`,
         `BitVec.toNat_add`: `testBit (N % 2^w) i = testBit N i`
         (`Nat.testBit_mod_two_pow`, `i < w`).
       - `i < p`: `testBit N i = testBit (N % 2^p) i` (`Nat.testBit_mod_two_pow`, `i < p`)
         and `N % 2^p = α % 2^p` (`Nat.add_mul_mod_self_right`), so it is
         `testBit α i = a.getLsbD i`.
       - `p ≤ i`: `testBit N i = testBit (N / 2^p) (i - p)` (`Nat.testBit_div_two_pow :
         (x / 2^n).testBit i = x.testBit (i + n)`, with `i - p + p = i`), and
         `N / 2^p = α / 2^p + η % 2^m` (`Nat.add_mul_div_right`, `0 < 2^p`).
         Right side: `(a.extractLsb' p m).toNat = α >>> p % 2^m = (α / 2^p) % 2^m`
         (`BitVec.extractLsb'_toNat`, `Nat.shiftRight_eq_div_pow`),
         `(y.setWidth m).toNat = η % 2^m` (`BitVec.toNat_setWidth`), sum
         `((α/2^p) % 2^m + η % 2^m) % 2^m = (α/2^p + η % 2^m) % 2^m` (`Nat.mod_add_mod`),
         and `testBit (· % 2^m) (i - p) = testBit (α/2^p + η % 2^m) (i - p)` since
         `i - p < m` (`Nat.testBit_mod_two_pow`). Both sides agree.
     * Words of width `m`: `AH x := (A x).extractLsb' p m`, `XL x := (X x).setWidth m`.
       `hadc := synth_adc AH XL (fun _ => false)` :
       `Synthesis (wordBits AH ∪ wordBits XL ∪ {fun _ => false}) (wordBits SUM) (5 * m)`
       with `SUM x = AH x + XL x + (BitVec.ofBool false).setWidth m`.
       Since `(BitVec.ofBool false).setWidth m = 0#m` (`BitVec.ofBool_false`,
       `BitVec.setWidth_zero`) and `BitVec.add_zero`, `SUM x = AH x + XL x`; rewrite the
       target by `funext` + `simp` before or after applying `synth_adc`.
     * Sources of `hadc` lie in `S1`: bit `j < m` of `AH x` is `(A x).getLsbD (p + j)`
       (`BitVec.getLsbD_extractLsb'`), and `p + j < w`, so it is in `wordBits A`; bit `j < m`
       of `XL x` is `(X x).getLsbD j` (`BitVec.getLsbD_setWidth`), `j < m ≤ w`, in
       `wordBits X`; `fun _ => false ∈ constBits n`. So `hadc.mono hsrc subset_rfl le_rfl :
       Synthesis S1 (wordBits SUM) (5 * m)`.
     * Target: `wordBits (fun x => A x + (X x <<< p)) ⊆ S1 ∪ wordBits SUM`. For `i : Fin w`,
       by (B) the bit function equals `fun x => (A x).getLsbD i` if `i < p` (in
       `wordBits A ⊆ S1`) and `fun x => (SUM x).getLsbD (i - p)` with `i - p < m` otherwise
       (in `wordBits SUM` at index `⟨i - p, _⟩`).
     * Close with `(hadc'.trans (Synthesis.of_subset htgt))`, cost `5 * m + 0 = 5 * (w - p)`.
   - Dependencies to take as `[LEMMA]` steps of `synth_addShift`'s own plan: `synth_adc`
     (existing live node, statement verbatim below) and (B).
     ```lean
     theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
         Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
           (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w)
     ```

4. [s4] [LEMMA] synth_subWord : subtraction of two `w`-bit words costs `6 * w` gates (existing shared node, statement verbatim).

```lean
theorem synth_subWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x - B x) (6 * w)
```
   Already planned and formally sketched by its own node (two's complement:
   `A − B = A + (B ^^^ allOnes) + 1`, `w` XOR gates + `synth_adc` with `cin = true`). This
   is a dependency edge, not a citation.

5. [s5] [ELEM] Assembly in `synth_mulConst`.
   - `hstep : ∀ A p, … := fun A p => synth_addShift A X p` (types match syntactically:
     sources `wordBits A ∪ wordBits X ∪ constBits n`, target `wordBits fun x => A x + (X x <<< p)`).
   - `hP := synth_shiftChain X hstep p₀ ps : Synthesis S0 (wordBits P') (shiftSumCost w ps)`.
   - `hQ := synth_shiftChain X hstep q₀ qs : Synthesis S0 (wordBits Q') (shiftSumCost w qs)`.
   - `hPQ := hP.union hQ : Synthesis S0 (wordBits P' ∪ wordBits Q') (shiftSumCost w ps + shiftSumCost w qs)`.
   - `hS := synth_subWord P' Q'` (with `P' := fun x => shiftSum (X x) p₀ ps`, etc.), then
     `hS.mono hsrc subset_rfl le_rfl` with
     `hsrc : wordBits P' ∪ wordBits Q' ∪ constBits n ⊆ S0 ∪ (wordBits P' ∪ wordBits Q')`
     (`rcases hf with (h | h) | h` and `simp only [Set.mem_union, h, true_or, or_true]`;
     `constBits n` goes to the `S0` side).
   - `hPQ.trans (…)` : `Synthesis S0 (wordBits fun x => P' x - Q' x)
       (shiftSumCost w ps + shiftSumCost w qs + 6 * w)` — exactly the goal's cost.
   - Target identity: `(fun x => P' x - Q' x) = fun x => X x * K`, by `funext x` and
     `X x * K = X x * (shiftSum 1#w p₀ ps − shiftSum 1#w q₀ qs)` (`← hK`)
     `= X x * shiftSum 1#w p₀ ps − X x * shiftSum 1#w q₀ qs` (`BitVec.mul_sub`)
     `= shiftSum (X x) p₀ ps − shiftSum (X x) q₀ qs` (`← shiftSum_eq_mul` twice).
     Rewrite the target with it (`rw [hfun] at h` or `simpa only [hfun]`).

## 4. Supporting Evidence & Positive Test Cases

Script `scratch/test_cases.py` (run, output below):

```
algebra cases 20000 bad 0
bit identity cases 208744 bad 0
p > w: bits equal A's: True
circuit cases 20000 bad 0 overbudget 0
kMix1 hK True budget 3664 gates 3664 correct True
kMix2 hK True budget 3449 gates 3449 correct True
kMix2/33 hK True budget 918 gates 918 correct True
kMix1/36 hK True budget 1181 gates 1181 correct True
kMix1/6 hK True budget 36 gates 36 correct True
```
- s1 / s5 algebra: random `w ∈ [0,10]`, `p₀, q₀, p ∈ [0,12]` (so shifts `≥ w` included),
  `|ps|, |qs| ≤ 4`: `shiftSum X p₀ ps = X·shiftSum 1 p₀ ps` and
  `X·K = shiftSum X p₀ ps − shiftSum X q₀ qs (mod 2^w)` — 0 failures.
- (B) bit identity: exhaustive over `w ≤ 6`, all `p ≤ w`, all `a, y`, all `i < w` —
  208,744 bit checks, 0 failures (includes `p = 0`, `p = w`, `w = 0`).
- Gate-level simulation of the exact planned circuit (seed free; per step either copy for
  `p ≥ w` or `(w−p)`-bit 5-gate full adders on the top bits; final `w` NOT gates + `w`
  full adders with carry-in 1): 20,000 random instances correct, never over budget.
- The five call-site instances (from `synth_lo3`, `synth_lo1`, `synth_hi3`): `hK` holds and
  the gate count equals the budget exactly.
- Small hand case: `w = 3`, `K = 3 = 4 − 1` (`p₀ = 2, ps = [], q₀ = 0, qs = []`),
  `X = 5`: chain P = `5 <<< 2 = 20 mod 8 = 4`, chain Q = `5`, `4 − 5 = −1 ≡ 7`, and
  `5·3 = 15 ≡ 7 (mod 8)`. ✓ Cost `0 + 0 + 18`.
- Small hand case for (B): `w = 4, p = 1, a = 0b0111, y = 0b0101`: `a + (y<<<1) = 7 + 10 =
  17 ≡ 1 = 0b0001`. Right side: bit 0 = `a[0] = 1`; `a.extractLsb' 1 3 = 0b011 = 3`,
  `y.setWidth 3 = 0b101 = 5`, `3 + 5 = 8 ≡ 0 (mod 8)`, bits 1..3 = 0. Gives `0b0001`. ✓

Lean names confirmed by `#check` (`scratch/probe.lean`, verifier valid):
`BitVec.shiftLeft_eq_mul_twoPow : x <<< n = x * BitVec.twoPow w n`, `BitVec.twoPow`,
`BitVec.mul_add : x * (y + z) = x * y + x * z`, `BitVec.mul_sub : x * (y - z) = x * y - x * z`,
`BitVec.shiftLeft_eq_zero : w ≤ n → x <<< n = 0#w`,
`BitVec.getLsbD_shiftLeft : (x <<< n).getLsbD i = (decide (i < m) && !decide (i < n) && x.getLsbD (i - n))`,
`BitVec.toNat_shiftLeft : (x <<< n).toNat = x.toNat <<< n % 2 ^ v`,
`BitVec.getLsbD_extractLsb' : … = (decide (i < len) && x.getLsbD (start + i))`,
`BitVec.extractLsb'_toNat : … = x.toNat >>> s % 2 ^ m`, `BitVec.getLsbD_setWidth`,
`BitVec.toNat_setWidth`, `BitVec.toNat_add`, `BitVec.testBit_toNat`, `BitVec.getLsbD_of_ge`,
`BitVec.eq_of_getLsbD_eq`, `BitVec.add_zero`, `BitVec.ofBool_false`, `BitVec.setWidth_zero`,
`Nat.testBit_mod_two_pow : (x % 2 ^ j).testBit i = (decide (i < j) && x.testBit i)`,
`Nat.testBit_div_two_pow : (x / 2 ^ n).testBit i = x.testBit (i + n)`,
`Nat.mul_mod_mul_right : x * z % (y * z) = x % y * z`,
`Nat.add_mul_div_right : 0 < z → (x + y * z) / z = x / z + y`,
`Nat.add_mul_mod_self_right : (x + y * z) % z = x % z`, `List.foldl_cons`,
`Synthesis.trans/comp/union/of_subset/mono` (shapes as in Cslib).

## 5. Adversarial Refutation & Falsification Attempts

- **Shifts `p ≥ w` in `ps`** (e.g. kMix2 has `p = 63` at `w = 64`; a caller could pass
  `p = 70`): cost `5(w − p) = 0` in `ℕ`; the step is the identity since `X <<< p = 0`.
  Covered in s3's first case and in the simulation (`p` up to 12 with `w` down to 0). ✓
- **`p₀ ≥ w`**: seed `X <<< p₀ = 0`, every bit `false ∈ constBits`; s2(b) handles it via
  the `i < p₀` branch (all `i < w ≤ p₀`). ✓
- **`w = 0`**: `wordBits` of a `BitVec 0` word is empty, all costs 0, every goal is
  `of_subset`-trivial; the simulation includes `w = 0`. ✓
- **Is the step really only `w − p` wide?** Low `p` bits of `X <<< p` are zero, so no carry
  enters the top part from below: checked exhaustively (B). A version with `y.setWidth`
  replaced by `y` truncated differently (e.g. `y.extractLsb' p m`) is false — the shifted
  copy's top part is the *low* `m` bits of `y`; the statement uses `setWidth m`, correct.
- **`hstep` must be quantified over all `A`**: the chain's accumulator changes at every
  step, so a hypothesis for a single `A` would not suffice. The statement quantifies `∀ A p`,
  and `synth_addShift` provides exactly that. ✓
- **Source set of `synth_subWord` needs `constBits n`** (for the NOT gates / carry-in):
  available in `S0`. ✓
- **Cost bookkeeping**: goal cost is `shiftSumCost w ps + shiftSumCost w qs + 6 * w`;
  `union` gives `a + b`, `trans` gives `(a + b) + 6w` — syntactically the goal's
  left-associated sum. ✓
- **Hypothesis hK direction**: `hK : P − Q = K`; used as `← hK` inside `X x * K`. ✓
- No counterexample found.

## 6. Freshness & Anti-Recycling Audit

- §5/§6/§9 of the briefing are empty: no prior attempts, no retired subgoals.
- Fresh lemmas: `shiftSum_eq_mul` (s1), `synth_shiftChain` (s2), `synth_addShift` (s3).
  None of these names exist in the graph (checked `get_accessible_nodes`).
- `synth_subWord` (s4) is an existing unproved shared node (status FORMAL_SKETCHED),
  taken as a `[LEMMA]` dependency with its statement copied verbatim from
  `get_accessible_nodes`; this is an edge, not a citation. Likewise `synth_adc` is
  recommended (verbatim) as a dependency of `synth_addShift`'s own plan.
- No step cites an unproved node; proved nodes in §10 are not needed here.

## 7. Open Risks

- s3: definitional unfolding of `wordBits fun x => A x + (X x <<< p)` vs. `synth_adc`'s
  `A x + B x + (BitVec.ofBool (cin x)).setWidth w` needs a `funext`/`simp` rewrite of the
  `ofBool false` term; peers (`synth_matchBit`) did exactly this (`simp` kills
  `(ofBool false).setWidth w`). Low risk.
- s2: the target `wordBits fun x => shiftSum (X x) p₀ ps` must be unfolded to the `foldl`
  form; `shiftSum` is a plain `def`, so `unfold shiftSum` / `show` works. If the
  elaborator produces `fun acc p => acc + X x <<< p` without parentheses, it is the same
  term (`<<<` binds tighter than `+`).
- s5: `hstep`'s type must match `synth_addShift A X p` syntactically; both are written with
  `(X x <<< p)`. If the scaffold elaborates differently, `fun A p => by simpa using synth_addShift A X p`.
