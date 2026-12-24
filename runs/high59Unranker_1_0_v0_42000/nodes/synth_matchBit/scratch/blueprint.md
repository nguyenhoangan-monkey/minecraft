# Blueprint: synth_matchBit
Revision: 1

## 1. Statement

```lean
theorem synth_matchBit {n : ℕ} (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multHi59 (LO x) (HI x) == T x} 2150
```

In words: starting from the 64 bits of `LO`, the 64 bits of `HI`, the 59 bits of `T` and the two
constant functions, the single Boolean function `x ↦ (multHi59 (LO x) (HI x) == T x)` can be
built with at most 2150 further XOR/AND/const gates. Here (definitions from the root's
START_DEFINITIONS block, unchanged)

```
xoroOut lo hi = rotl (lo + hi) 17 + lo
multHi59 lo hi = let r1 := xoroOut lo hi; let h := hi ^^^ lo;
                 let r2 := xoroOut (rotl lo 49 ^^^ h ^^^ (h <<< 21)) (rotl h 28);
                 (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++ r2.extractLsb' 33 31
rotl x r = (x <<< r) ||| (x >>> (64 - r))           (Reference.lean, @[expose])
wordBits W = Set.range fun i : Fin w => fun x => (W x).getLsbD i
constBits n = {fun _ => false, fun _ => true}
```

`^^^` is `infixl`, so `rotl lo 49 ^^^ h ^^^ (h <<< 21) = (rotl lo 49 ^^^ h) ^^^ (h <<< 21)`.

Calibration. This is a textbook hardware exercise: two 64-bit Xoroshiro output computations
(four 64-bit ripple-carry adders, three XOR words), a 28-bit decrement and a 59-bit equality
comparator. It is easier than the root's s16 assembly (which the root prover already
completed in the same `Synthesis` style). It splits into three generic gadgets that are not in
any library (adder with carry-in, subtractor, equality comparator), one existing sibling gadget
(XOR word), and an assembly with bit-index bookkeeping. Four children plus an elementary
assembly is the right size.

## 2. Strategy

Follow the definition of `multHi59` literally and build each intermediate word with one word
gadget, composing the stages with `Synthesis.comp` (which keeps every wire built so far, so the
shared words `LO`, `H`, `L2` are reused for free). Rotations, left shifts, extractions, appends
and the "one bit padded with zeros" word cost nothing, because each of their bits is a bit of an
already available word or a constant; five small inclusion facts (I1–I5 below) express this.
The last stage is the equality comparator applied directly to the word
`fun x => multHi59 (LO x) (HI x)`, whose bits are bits of the subtractor output `HA` and of
`R2`, so the produced function is literally the target. Gate total 1817 ≤ 2150 (simulated at
gate level: 1816). The difficulty is distributed over the generic gadgets (the adder carries the
most, an induction over bit positions); there is no single crux.

## 3. Proof

Throughout, `s0 := wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n`, and all words are
functions `(Fin n → Bool) → BitVec _`.

1. [s1] [LEMMA] synth_xorWord : bitwise XOR of two words costs one gate per bit.

```lean
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w
```
   This is the **existing sibling node** `synth_xorWord` (statement copied verbatim from
   `get_accessible_nodes`); taking it as a `[LEMMA]` adds an edge, not a copy. Proof sketch (for
   completeness): `Synthesis.family (fun i : Fin w => fun x => (A x ^^^ B x).getLsbD i) (fun _ => 1)`;
   for each `i`, `Synthesis.gate (I := gf2Interp) Gf2Op.xor ![fun x => (A x).getLsbD i, fun x => (B x).getLsbD i]`
   with both arguments in the sources (`Or.inl ⟨i, rfl⟩`, `Or.inr ⟨i, rfl⟩`); the produced
   function equals the target bit by `funext` + `BitVec.getLsbD_xor` + `simp [gf2Interp]`;
   `∑ i : Fin w, 1 = w` by `simp`.

2. [s2] [LEMMA] synth_adc : a ripple-carry adder with carry-in costs five gates per bit.

```lean
theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w)
```
   (Statement verbatim from the root blueprint step s6, so that `synth_lo3`/`synth_hi3`, which
   also need it, land on the same node.)

   Proof sketch. Write `s := wordBits A ∪ wordBits B ∪ {cin}`,
   `a j := fun x => (A x).getLsbD j`, `b j := fun x => (B x).getLsbD j`,
   `c j := fun x => BitVec.carry j (A x) (B x) (cin x)` and
   `sum j := fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD j`.
   Library facts (all confirmed by `#check`):
   `BitVec.getLsbD_add_add_bool : i < w → (x + y + setWidth w (ofBool c)).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ carry i x y c))`,
   `BitVec.carry_zero : carry 0 x y c = c`,
   `BitVec.carry_succ : carry (i+1) x y c = (x.getLsbD i).atLeastTwo (y.getLsbD i) (carry i x y c)`.

   Local gate helpers (Unranker.lean's `synthesis_xor`/`synthesis_and` are *not* public, so
   re-derive them, same proof):
   `hxor : f ∈ s' → g ∈ s' → Synthesis gf2Interp s' {fun x => f x ^^ g x} 1 :=
      by simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg) Gf2Op.xor`,
   and `hand` likewise with `Gf2Op.and` and `&&`.

   Invariant, by induction on `k` with `k ≤ w`:
   `P k : Synthesis gf2Interp s (G k) (5 * k)` where `G k := {c k} ∪ {f | ∃ j, j < k ∧ f = sum j}`.
   - Base `k = 0`: `c 0 = cin` (`funext`, `BitVec.carry_zero`), so `G 0 ⊆ s`
     (`{f | ∃ j < 0, …}` is empty); `Synthesis.of_subset`.
   - Step `k → k + 1` with `k < w`. Sources available: `s ∪ G k`, containing `a k`, `b k`
     (index `⟨k, hk⟩`) and `c k`. Five gates, each by `hxor`/`hand` on functions already
     available, chained with `Synthesis.comp`:
     `t := fun x => a k x ^^ b k x`, `σ := fun x => t x ^^ c k x`,
     `u := fun x => a k x && b k x`, `v := fun x => t x && c k x`,
     `c' := fun x => u x ^^ v x`.
     Then `σ = sum k` by `getLsbD_add_add_bool hk` and `Bool.xor_assoc`, and `c' = c (k+1)` by
     `carry_succ` and the 8-case identity `atLeastTwo a b c = ((a && b) ^^ ((a ^^ b) && c))`
     (`cases a <;> cases b <;> cases c <;> rfl`). So `G (k+1) ⊆ G k ∪ {t, σ, u, v, c'}` and
     `Synthesis.comp` + `Synthesis.mono` give `P (k+1)` with cost `5k + 5 = 5 (k+1)`.
   - Finish: `wordBits (…) ⊆ G w` (`⟨i, rfl⟩ ↦ Or.inr ⟨i, i.isLt, rfl⟩`), `Synthesis.mono`.
   `w = 0` is the base case itself (`wordBits` over `Fin 0` is empty).

3. [s3] [LEMMA] synth_subWord : subtraction costs six gates per bit.

```lean
theorem synth_subWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x - B x) (6 * w)
```
   (Verbatim root s8.) Proof sketch: depends on `synth_xorConstWord` (existing sibling) and
   `synth_adc` (s2), which its planner takes as `[LEMMA]` steps.
   - Identity: `A - B = A + ~~~B + (BitVec.ofBool true).setWidth w`. By `BitVec.sub_eq_add_neg`,
     `BitVec.neg_eq_not_add` and `BitVec.add_assoc`, `A - B = A + ~~~B + 1#w`; and
     `(BitVec.ofBool true).setWidth w = 1#w` by `BitVec.eq_of_getLsbD_eq` with
     `getLsbD_setWidth`, `getLsbD_ofBool`, `getLsbD_one` (both sides are
     `decide (i < w) && decide (i = 0)`; true also for `w = 0`).
   - `synth_xorConstWord B (BitVec.allOnes w)`: `w` gates for `NB := fun x => ~~~B x`
     (`BitVec.xor_allOnes`).
   - `synth_adc A NB (fun _ => true)`: `5w` gates; its source `{fun _ => true} ⊆ constBits n`.
   - `Synthesis.trans`, total `w + 5w = 6w`.

4. [s4] [LEMMA] synth_eqWord : an equality test on `w`-bit words costs at most `3w` gates.

```lean
theorem synth_eqWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) {fun x => A x == B x} (3 * w)
```
   (Verbatim root s7.) Proof sketch. Let `s` be the source set and
   `acc k := fun x => decide (∀ j < k, (A x).getLsbD j = (B x).getLsbD j)`.
   Induction on `k ≤ w`: `Synthesis gf2Interp s {acc k} (3 * k)`.
   - Base: `acc 0 = fun _ => true ∈ constBits n` (`funext`, the `∀ j < 0` is vacuous);
     `Synthesis.of_mem`.
   - Step `k < w`: three gates on `s ∪ {acc k}`: `d := a_k ^^ b_k`, `e := d ^^ true`
     (`fun _ => true ∈ constBits n`), `acc' := acc k && e`. Then `acc' = acc (k+1)`:
     `e x = decide (a_k x = b_k x)` (4 cases), and
     `(∀ j < k+1, P j) ↔ (∀ j < k, P j) ∧ P k` (`Nat.lt_succ_iff_lt_or_eq`), `decide_and`.
   - Finish: `(fun x => A x == B x) = acc w`: `funext x`, `Bool.eq_iff_iff`, `beq_iff_eq`,
     `decide_eq_true_iff`, and `A x = B x ↔ ∀ j < w, (A x).getLsbD j = (B x).getLsbD j`
     (`BitVec.eq_of_getLsbD_eq` one way, `congrArg` the other). Cost exactly `3w`; `w = 0`
     is covered (both sides are `true`).

5. [s5] [ELEM] Five free-inclusion facts (local `have`s, all for an arbitrary word `V`).
   Each is `rintro _ ⟨i, rfl⟩`, then exhibit an index (or a constant) and close the function
   equality by `funext x` and `simp only [BitVec.getLsbD_*, …]` with the displayed index facts
   (`omega` for the arithmetic side conditions).
   - (I1) rotation, `r ≤ 64`: `wordBits (fun x => rotl (V x) r) ⊆ wordBits V` with
     `V : _ → u64`. Unfolding `rotl` and `getLsbD_or/shiftLeft/ushiftRight`, for `i < 64`:
     `(rotl v r).getLsbD i = (decide (i < 64) && !decide (i < r) && v.getLsbD (i - r)) || v.getLsbD (64 - r + i)`.
     Case `i < r`: the left disjunct is false, and the bit is `v.getLsbD (64 - r + i)`; index
     `⟨64 - r + i, by omega⟩`. Case `r ≤ i`: `64 - r + i ≥ 64`, so the right disjunct is false
     by `BitVec.getLsbD_of_ge`, and the bit is `v.getLsbD (i - r)`; index `⟨i - r, by omega⟩`.
     Used with `r = 17, 49, 28`.
   - (I2) left shift: `wordBits (fun x => V x <<< k) ⊆ wordBits V ∪ constBits n`. Bit `i < w`
     is `!decide (i < k) && v.getLsbD (i - k)`: for `i < k` it is `fun _ => false`
     (`Or.inr (Or.inl rfl)`), else index `⟨i - k, by omega⟩`. Used with `k = 21`, `w = 64`.
   - (I3) extraction, `start + len ≤ w`:
     `wordBits (fun x => (V x).extractLsb' start len) ⊆ wordBits V`. Bit `i < len` is
     `v.getLsbD (start + i)` (`getLsbD_extractLsb'`); index `⟨start + i, by omega⟩`. Used with
     `(32, 28)` and `(33, 31)`, `w = 64`.
   - (I4) append: `wordBits (fun x => A x ++ B x) ⊆ wordBits A ∪ wordBits B` for
     `A : _ → BitVec p`, `B : _ → BitVec q`. Bit `i < p + q` is (`getLsbD_append`)
     `if i < q then (B x).getLsbD i else (A x).getLsbD (i - q)`; index `⟨i, _⟩` in `B` or
     `⟨i - q, by omega⟩` in `A`.
   - (I5) one padded bit: for `f : (Fin n → Bool) → Bool`,
     `wordBits (fun x => (BitVec.ofBool (f x)).setWidth w) ⊆ {f} ∪ constBits n`. Bit `i < w`
     is `decide (i = 0) && f x` (`getLsbD_setWidth`, `getLsbD_ofBool`): `i = 0` gives `f`,
     `i ≠ 0` gives `fun _ => false`.

6. [s6] [ELEM] Adder without carry (local `have`, from s2):
   `hadd : ∀ {w} (A B : _ → BitVec w), Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x + B x) (5 * w)`.
   Take `synth_adc A B (fun _ => false)`, then `Synthesis.mono`: sources
   `{fun _ => false} ⊆ constBits n` (`Or.inl rfl`), and the target sets agree because
   `(fun x => A x + B x + (BitVec.ofBool false).setWidth w) = fun x => A x + B x` by `funext`
   and `simp [BitVec.ofBool_false, BitVec.setWidth_zero, BitVec.add_zero]` (the probe shows
   `(BitVec.ofBool false).setWidth 64 = 0` elaborates; `ofBool_false : ofBool false = 0`,
   `setWidth_zero : setWidth m 0#n = 0#m`).

7. [s7] [ELEM] Intermediate words (local `let`/`set` or plain `fun` terms, chosen to match the
   body of `multHi59` *syntactically*):
   - `S1 x := LO x + HI x`
   - `R1 x := rotl (S1 x) 17 + LO x`                         (= `xoroOut (LO x) (HI x)`)
   - `H x := HI x ^^^ LO x`
   - `E x := rotl (LO x) 49 ^^^ H x`
   - `L2 x := E x ^^^ (H x <<< 21)`                          (= `rotl (LO x) 49 ^^^ H x ^^^ (H x <<< 21)`)
   - `S2 x := L2 x + rotl (H x) 28`
   - `R2 x := rotl (S2 x) 17 + L2 x`                         (= `xoroOut (L2 x) (rotl (H x) 28)`)
   - `HA x := (R1 x).extractLsb' 32 28 - (BitVec.ofBool ((R2 x).getLsbD 63)).setWidth 28`
   - `MH x := multHi59 (LO x) (HI x)`; key fact
     `hMH : ∀ x, multHi59 (LO x) (HI x) = HA x ++ (R2 x).extractLsb' 33 31`, by `rfl`
     (zeta-reduction of the `let`s and unfolding `xoroOut`; fallback
     `simp only [multHi59, xoroOut]`).

8. [s8] [ELEM] The nine stages (sources → targets, gadget, cost). Each stage's source set must be
   shown `⊆ s0 ∪ (targets of earlier stages)`, using I1–I5 and the set-union lemmas.

| # | target | gadget | sources come from | cost |
|---|---|---|---|---|
| 1 | `wordBits S1` | `hadd LO HI` | `LO`, `HI`, const ∈ `s0` | 320 |
| 2 | `wordBits R1` | `hadd (fun x => rotl (S1 x) 17) LO` | I1 on `S1`; `LO`; const | 320 |
| 3 | `wordBits H` | `synth_xorWord HI LO` | `HI`, `LO` | 64 |
| 4 | `wordBits E` | `synth_xorWord (fun x => rotl (LO x) 49) H` | I1 on `LO`; `H` | 64 |
| 5 | `wordBits L2` | `synth_xorWord E (fun x => H x <<< 21)` | `E`; I2 on `H` | 64 |
| 6 | `wordBits S2` | `hadd L2 (fun x => rotl (H x) 28)` | `L2`; I1 on `H`; const | 320 |
| 7 | `wordBits R2` | `hadd (fun x => rotl (S2 x) 17) L2` | I1 on `S2`; `L2`; const | 320 |
| 8 | `wordBits HA` | `synth_subWord (fun x => (R1 x).extractLsb' 32 28) (fun x => (BitVec.ofBool ((R2 x).getLsbD 63)).setWidth 28)` | I3 on `R1` (32+28 ≤ 64); I5 with `f = fun x => (R2 x).getLsbD 63`, which is `∈ wordBits R2` via index `⟨63, by omega⟩`; const | 168 |
| 9 | `{fun x => multHi59 (LO x) (HI x) == T x}` | `synth_eqWord (fun x => multHi59 (LO x) (HI x)) T` | `wordBits MH ⊆ wordBits HA ∪ wordBits R2`: rewrite with `hMH` (`funext`), then I4 and I3 on `R2` (33+31 ≤ 64); `T`, const ∈ `s0` | 177 |

   The target set of stage 9 is *syntactically* the goal's target set, so no rewriting of the
   final target is needed.

   Composition: the step rule already used successfully in the root proof,
   `step : Synthesis gf2Interp s0 S a → Synthesis gf2Interp S' U b → S' ⊆ s0 ∪ S → Synthesis gf2Interp s0 (S ∪ U) (a + b) := fun h1 h2 hS => h1.comp (h2.mono hS subset_rfl le_rfl)`.
   Start with `c1 := stage1.mono (sources ⊆ s0) subset_rfl le_rfl`, then
   `c2 := step c1 stage2 _`, …, `c9 := step c8 stage9 _`. The inclusion side goals are
   discharged as in the root (`intro f hf; simp only [Set.mem_union] at hf ⊢; rcases hf … <;> simp [h]`),
   after first turning I1–I5 into memberships. Finally
   `exact c9.mono subset_rfl Set.subset_union_right (by norm_num)`, since the accumulated
   cost is `5*64 + 5*64 + 64 + 64 + 64 + 5*64 + 5*64 + 6*28 + 3*59 = 1817 ≤ 2150`.

   Nothing in this node uses `bv_decide`, `native_decide` or any `bv_decide`-proved project
   lemma (root finding: those are refused at submission).

## 4. Supporting Evidence & Positive Test Cases

`scratch/check.py` is a bit-level simulator of exactly the circuit of s8: only XOR/AND create
wires; rotations, shifts, extracts and appends only re-index wires; the adder is the 5-gate cell
of s2, the subtractor is NOT (XOR with the constant-true wire) followed by the adder with
carry-in `true`, the comparator is the `(a ^ b) ^ true` + AND chain of s4. Output:

```
mismatches: 0                (3000 samples: 1500 with T = multHi59, 500 one-bit misses, 1000 random)
  s1 = LO + HI                     320
  r1 = rotl s1 17 + LO             320
  h = HI ^ LO                      64
  e = rotl LO 49 ^ h               64
  lo' = e ^ (h << 21)              64
  s2 = lo' + rotl h 28             320
  r2 = rotl s2 17 + lo'            320
  hiAdj = r1[32..59] - r2[63]      168
  eq(out, T)                       176      (3·59 − 1; the lemma bound 3·59 = 177 starts from acc 0 = true)
total gates: 1816 budget 2150
rotl index formula OK for r = 17, 28, 49
A - B = A + ~B + 1 OK, widths 1..11
```

The simulated 59-bit word `out` equals a direct integer implementation of `multHi59` on all 3000
samples, so the stage formulas of s7 reproduce the definition. The root's independent simulation
(`nodes/high59Unranker_1_0_v0/scratch/gate_sim.py`) gave the same 1816 per test.

Small worked cases:
- Adder cell, `a = 1, b = 1, c = 0`: `t = 0`, `σ = 0`, `u = 1`, `v = 0`, `c' = 1`: `1+1 = 10₂` ✓.
  `a = 1, b = 0, c = 1`: `t = 1`, `σ = 0`, `u = 0`, `v = 1`, `c' = 1` ✓.
- `atLeastTwo a b c = (a∧b) ⊕ ((a⊕b)∧c)` on all 8 inputs: (000→0, 001→0, 010→0, 011→1, 100→0,
  101→1, 110→1, 111→1) on both sides ✓.
- Subtractor, `w = 3`, `A = 010₂ = 2`, `B = 001₂`: `~~~B = 110₂`, `2 + 6 + 1 = 9 ≡ 1 = 2 − 1` ✓.
- (I1) with `r = 17`: bit 0 of `rotl v 17` is `v[47]` (`64 − 17 + 0`), bit 17 is `v[0]` ✓ (the
  script's `rotl_bits` uses exactly this formula and matches the integer rotation).
- (I5) `w = 28`: `(ofBool b).setWidth 28 = b` at bit 0 and `0` elsewhere, i.e. the subtrahend is
  `r2[63]` ✓.

Lean API confirmed by `#check` (`scratch/probe.lean`, two runs): `Synthesis.comp/trans/union/
mono/gate/family/of_mem/of_subset`, `BitVec.getLsbD_add_add_bool`, `carry_zero`, `carry_succ`,
`ofBool_false`, `ofBool_true`, `setWidth_zero`, `add_zero`, `add_assoc`, `getLsbD_append`,
`getLsbD_extractLsb'`, `getLsbD_shiftLeft`, `getLsbD_ushiftRight`, `getLsbD_or`, `getLsbD_xor`,
`getLsbD_setWidth`, `getLsbD_ofBool`, `getLsbD_one`, `getLsbD_not`, `getLsbD_allOnes`,
`getLsbD_of_ge`, `eq_of_getLsbD_eq`, `eq_of_zero_length`, `sub_eq_add_neg`, `neg_eq_not_add`,
`xor_allOnes`, `Bool.atLeastTwo`, `Bool.xor_assoc`, `beq_iff_eq`, `Bool.eq_iff_iff`,
`Subsingleton (BitVec 0)`. `BitVec.getLsbD_ge` does **not** exist (use `getLsbD_of_ge`).
Unranker.lean's `synthesis_xor/and/const` are not `public`; s2 re-derives them.

## 5. Adversarial Refutation & Falsification Attempts

- **Is the target false?** The target is a pure existence-of-circuit bound; the explicit circuit
  above computes the function exactly (0 mismatches in 3000 samples, including 500 one-bit
  near misses that would expose an off-by-one in the `extractLsb'` windows or in the sign-bit
  subtraction) within 1817 ≤ 2150. No counterexample.
- **Rotation amounts.** (I1) needs `r ≤ 64`; all uses have `r ∈ {17, 28, 49}`. At `r = 64` the
  formula would still hold, at `r > 64` `64 - r = 0` truncates and the claim would fail — not
  used.
- **Associativity trap.** `rotl lo 49 ^^^ h ^^^ (h <<< 21)` is left-associated; stage 4–5
  build `(rotl LO 49 ^^^ H) ^^^ (H <<< 21)` in that order, so `hMH` is `rfl`. Building
  `rotl LO 49 ^^^ (H ^^^ H <<< 21)` instead would require an extra `BitVec.xor_assoc` rewrite
  (harmless but not needed).
- **Width-0 and degenerate cases of the gadgets.** s2 at `w = 0`: `wordBits` of a `BitVec 0`
  family is `Set.range` over `Fin 0` = `∅`, cost 0 ✓. s4 at `w = 0`: `A x == B x` is `true`
  (`Subsingleton (BitVec 0)`), equal to `acc 0` ✓. s3 at `w = 0`: `(ofBool true).setWidth 0 = 1#0`
  (both are the unique element) ✓.
- **Carry identity at the top bit.** s2's invariant also synthesizes `c w`, the carry out of the
  top bit, which is never needed; it costs 3 wasted gates per adder but keeps the induction
  uniform, and `5w` already accounts for it.
- **Sign-bit subtraction.** The subtrahend is a 28-bit word whose only nonzero bit is `r2[63]`.
  A plan that tried to fold it into the comparator would be cheaper but would need a new identity;
  the generic `synth_subWord` avoids that at a cost of 168 (inside the 333-gate slack).
- **Hidden gates in "free" operations.** In Lean, free operations are not gates at all: they
  appear only as inclusions `wordBits (…) ⊆ …`, which are proved by exhibiting the bit index.
  The simulator mirrors this (free operations cannot create wires), and the count still matches.
- **Axiom trap.** The root's findings record that `bv_decide` reaching SAT emits `_native`
  axioms that `submit` refuses. Every step here is a `simp`/`omega`/case-split proof; none needs
  `bv_decide`.

## 6. Freshness & Anti-Recycling Audit

First decomposition of this node (§5: 0 proof attempts, 0 decomposition attempts; §6 and §9
empty; no `findings.md` existed for this node or any sibling). No step recycles a retired or
failed subgoal.

Dependencies on unproved nodes are taken as `[LEMMA]` steps, never cited:
- s1 `synth_xorWord` is the live sibling node of the same name (statement copied verbatim from
  `get_accessible_nodes`); needed by stages 3–5.
- s2 `synth_adc`, s3 `synth_subWord`, s4 `synth_eqWord` are new nodes whose statements are copied
  verbatim from the root blueprint (steps s6, s8, s7), so that `synth_lo3`/`synth_hi3` (which the
  root blueprint says also need `synth_adc`) attach to the same node. s3 in turn depends on s2
  and on the live sibling `synth_xorConstWord`.

## 7. Open Risks

- **`hMH` by `rfl`.** If elaboration of the local word definitions produces terms that are not
  syntactically the `let` body (e.g. `S1` folded), `rfl` still succeeds by defeq; if `rfl` is
  slow, use `simp only [multHi59, xoroOut]`. Low risk.
- **Set-inclusion bookkeeping** in s8 grows with the nested unions (nine stages). The root's
  assembly used the same pattern for eleven stages and compiled. If `simp`/`rcases` becomes
  slow, prove each word's inclusion into one fixed final set
  `Acc := s0 ∪ wordBits S1 ∪ … ∪ wordBits HA` once and reuse it.
- **s2 induction form.** The set `G k` with an existential is the cleanest invariant; an
  alternative is to induct on `k` with targets `{c k} ∪ Set.range (fun j : Fin k => sum j)`.
  Either works; the cost arithmetic `5 * k + 5 = 5 * (k + 1)` is `omega`/`ring`.
