# Blueprint: johnSeedTheorem_of_low5_forward_coset
Revision: 3

## 1. Statement
Let `f : u64 → u64` and `flip4 : Bool`, and assume:
- `hf_low`: for every `w` and every `j < 5`, `(f w).getLsbD j ^^ (decide (j = 4) && flip4) = w.getLsbD j`. So the low five bits of `w` can be read off `f w`, with bit 4 flipped when `flip4` holds.
- `hc`: some `LUTCircuit 64 64` of cost `≤ 31000` computes `f`, in the `bvOfFn` form of the node statement.
- `hu`: there are `u1 u2 : BitVec 57` such that every coset `rrefCoset a u1 u2` has at most two elements with any given image `o`.

Then `JohnSeedTheorem u64 u64 f DecorationCostClass 65536 ((2 : ℝ) ^ (58 : ℕ))`. This is the formal signature unchanged.

Calibration: an elementary decoder-and-circuit construction, comparable to a careful exercise in finite combinatorics plus routine circuit bookkeeping. It splits into three separable claims: completeness of the decoder, a preparation circuit, and a selection circuit. The rest is composition.

## 2. Strategy
Guess 57 high bits to pick a coset `{e0, e1, e2, e3}` of the span of `D1, D2`, and 1 selector bit. Evaluate `f` on two candidates and return the first whose image is `o`, or else a fixed third candidate. Because `hu` allows at most two coset elements per image, one of the two selector values always reaches the true seed. The difficulty is distributed: `[s1]` is the only step that uses `hf_low` and `hu`, and it is pure combinatorics. `[s2]` and `[s3]` never mention `f`.

## 3. Proof

Objects, with explicit formulas:
- `D1 = rrefD1 u1 = (ofNat 64 (1 + 4·u1)) <<< 5` and `D2 = rrefD2 u2 = (ofNat 64 (2 + 4·u2)) <<< 5`. Bits 0–4 of both are 0. Bits 5–6 are `10` for `D1` and `01` for `D2`, and bits 7–63 are `u1` and `u2`. Let `D3 = D1 ^^^ D2`.
- `recoverLow5 flip4 o = (o &&& 31) ^^^ (if flip4 then 16 else 0)`.
- `cosetBase flip4 o hi = recoverLow5 flip4 o ||| (ofNat 64 hi <<< 7)`: bits 0–4 recovered, bits 5–6 zero, `hi` in bits 7–63.
- `cosetDecode f flip4 u1 u2 o g`: let `sel = g.testBit 0` and `a = cosetBase flip4 o (g / 2)`. Set `x1 = if sel then a ^^^ D3 else a`, `x2 = x1 ^^^ D1` and `xf = x1 ^^^ D2`. Return `x1` if `f x1 = o`, else `x2` if `f x2 = o`, else `xf`.

1. [s1] [LEMMA] cosetDecode_complete : under `hf_low` and, for fixed `u1 u2`, `∀ a o, ((rrefCoset a u1 u2).filter (f · = o)).card ≤ 2`, every `w : u64` has some `g : Fin (2^58)` with `cosetDecode f flip4 u1 u2 (f w) g = w`.

   ```lean
   lemma cosetDecode_complete (f : u64 → u64) (flip4 : Bool) (u1 u2 : BitVec 57)
       (hf_low : ∀ w : u64, ∀ j : Nat, j < 5 →
         ((f w).getLsbD j ^^ (decide (j = 4) && flip4)) = w.getLsbD j)
       (hu : ∀ a o : u64,
         ((rrefCoset a u1 u2).filter (fun x => f x = o)).card ≤ 2) :
       ∀ w : u64, ∃ g : Fin (2 ^ 58), cosetDecode f flip4 u1 u2 (f w) g = w
   ```
   - **Bit facts.** Prove the bit pattern of `D1`, `D2` and `D3` once, using `BitVec.getLsbD_shiftLeft`, `BitVec.getLsbD_ofNat` and `Nat.testBit_two_pow_mul_add`.
   - **No three.** For any `a`, the elements `a`, `a ^^^ D1`, `a ^^^ D2` and `a ^^^ D3` have bits 5–6 equal to `(b5, b6)`, `(!b5, b6)`, `(b5, !b6)` and `(!b5, !b6)`. So they are pairwise distinct members of `rrefCoset a u1 u2`. If three of them had image `o`, they would form a 3-element subset of the filtered set, contradicting `hu a o`.
   - **Canonical base.** Fix `w`, `o = f w`, `b5 = w.getLsbD 5` and `b6 = w.getLsbD 6`. Let `a_w = w ^^^ (if b5 then D1 else 0) ^^^ (if b6 then D2 else 0)`. Its bits 5–6 are `00`, bits 7–63 are unchanged, and by `hf_low` its bits 0–4 equal `recoverLow5 flip4 o`. Let `g' = a_w.toNat / 128 < 2^57`, and `g(sel) = sel.toNat + 2·g'`. Then `g(sel) / 2 = g'`, `g(sel).testBit 0 = sel` and `cosetBase flip4 o g' = a_w`, by `BitVec.eq_of_getLsbD_eq` and `omega`.
   - **Four cases.** Let `e0 = a_w`, `e1 = e0 ^^^ D1`, `e2 = e0 ^^^ D2` and `e3 = e0 ^^^ D3`. With `sel = false` the decoder tries `e0`, then `e1`, then falls back to `e2`. With `sel = true` it tries `e3`, then `e2`, then falls back to `e1`.
     - `(b5, b6) = (0, 0)`, so `w = e0`: take `sel = false`.
     - `(1, 1)`, so `w = e3`: take `sel = true`.
     - `(1, 0)`, so `w = e1`: if `f e0 ≠ o`, take `sel = false`. Otherwise `f e0 = f e1 = o`, so "no three" gives `f e3 ≠ o` and `f e2 ≠ o`; take `sel = true` and reach the fallback `e1`.
     - `(0, 1)`, so `w = e2`: if `f e3 ≠ o`, take `sel = true`. Otherwise "no three" gives `f e0 ≠ o` and `f e1 ≠ o`; take `sel = false` and reach the fallback `e2`.

2. [s2] [LEMMA] exists_cosetPrep_circuit : for all `flip4 u1 u2`, some `cPrep : LUTCircuit (64 + 58) (64 + (64 + 64))` of cost `≤ 400` maps `(o, g)` to `(o, x1, x2)` for every `o` and every `g : Fin (2^58)`.

   ```lean
   lemma exists_cosetPrep_circuit (flip4 : Bool) (u1 u2 : BitVec 57) :
       ∃ cPrep : LUTCircuit (64 + 58) (64 + (64 + 64)),
         cPrep.program.cost affineLUTCost ≤ 400 ∧
         ∀ (o : u64) (g : Fin (2 ^ 58)),
           let a := cosetBase flip4 o (g.val / 2)
           let x1 := if g.val.testBit 0 then a ^^^ (rrefD1 u1 ^^^ rrefD2 u2) else a
           let x2 := x1 ^^^ rrefD1 u1
           let inp := Fin.append (fun i : Fin 64 => o.getLsbD i.val)
             (fun k : Fin 58 => g.val.testBit k.val)
           cPrep.eval affineLUTInterp inp =
             Fin.append (fun i : Fin 64 => o.getLsbD i.val)
               (Fin.append (fun i : Fin 64 => x1.getLsbD i.val)
                 (fun i : Fin 64 => x2.getLsbD i.val))
   ```
   Build a small vector assembler, `circuitOfVec`, that appends one-bit circuits. Evaluation is componentwise and cost is at most `m·B` when each component costs `≤ B`, the same pattern as `lutLayer` / `eval_lutLayer`. The one-bit pieces are `constBit`, `xorBit`, and `notBit` via `xorConstInto true`. Build `x1` bit by bit:
   - `j < 5`: the recovered bit, where bit 4 is `o[4] ^^ flip4`;
   - `j = 5, 6`: the selector `g.testBit 0`;
   - `j ≥ 7`: `g.testBit (j − 6)`, XORed with the selector where `D3` has a 1.
   Each bit costs at most 2, so `x1` costs at most 128. `x2 = x1 ^^^ D1` is a second copy of the `x1` circuit followed by a constant XOR of at most 2 per bit, costing at most `128 + 128`. `o` passes through by free wiring. The total is at most `128 + (128 + 128) = 384 ≤ 400`. Prove evaluation with `Fin.lastCases`, `Fin.append_left` and `Fin.append_right`.

3. [s3] [LEMMA] exists_cosetSelect_circuit : for all `D1 D2 : u64`, some `cFin : LUTCircuit ((64 + 64) + (64 + 64)) 64` of cost `≤ 1000` maps `(o, x1, y1, y2)` to `if y1 = o then x1 else if y2 = o then x1 ^^^ D1 else x1 ^^^ D2`.

   ```lean
   lemma exists_cosetSelect_circuit (D1 D2 : u64) :
       ∃ cFin : LUTCircuit ((64 + 64) + (64 + 64)) 64,
         cFin.program.cost affineLUTCost ≤ 1000 ∧
         ∀ (o x1 y1 y2 : u64),
           let inp := Fin.append
             (Fin.append (fun i : Fin 64 => o.getLsbD i.val) (fun i : Fin 64 => x1.getLsbD i.val))
             (Fin.append (fun i : Fin 64 => y1.getLsbD i.val) (fun i : Fin 64 => y2.getLsbD i.val))
           bvOfFn (cFin.eval affineLUTInterp inp) =
             if y1 = o then x1 else if y2 = o then x1 ^^^ D1 else x1 ^^^ D2
   ```
   - **AND of all inputs:** `andAll n` computes `decide (∀ i, v i)` at cost `n + 1`.
   - **Equality test:** `eqCircuit n` is an XNOR vector (3 per bit) followed by `andAll`, at cost `4n + 1`, which is 257 at `n = 64`. Its output is `decide (u = v)`, by `BitVec.eq_of_getLsbD_eq` and `beq_iff_eq`. Two equality tests cost 514.
   - **Selection:** a per-bit selector on `(x1[j], eq1, eq2)` costs at most 6 and splits into four cases on `(D1[j], D2[j])`. Prove it by `cases` on the three Boolean inputs. 64 selectors cost at most 384.
   - The total is at most `514 + 384 = 898 ≤ 1000`.

   Comparing full 64-bit words makes the circuit correct for every `o`, including `o ∉ Set.range f`.

4. [s4] [ELEM] `digitWidth [2 ^ 58] = 58`, by `Nat.clog_pow` or `decide`. A zero-cost wiring `adaptInputs` turns `inputWires [2 ^ 58] o g` into `Fin.append oBits gBits`, by `inputWires_natAdd` and `digitBits_singleton`.

5. [s5] [ELEM] `evalBoth` passes `(o, x1)` through and appends two copies of the circuit from `hc`, one on `x1` and one on `x2`. It costs at most `2 · 31000 = 62000` and outputs `(o, x1, f x1, f x2)`, by `hc`, `getLsbD_bvOfFn` and `BitVec.eq_of_getLsbD_eq`.

6. [s6] [ELEM] The full circuit is `cFin ∘ evalBoth ∘ cPrep ∘ adaptInputs`, at cost at most `0 + 400 + 62000 + 1000 = 63400 ≤ 65536`. On every `(o, g)` it evaluates to `cosetDecode f flip4 u1 u2 o (g.cast hprod)`, using only circuit lemmas and `hc`. Package it as `ConcreteUFast u64 65536 (2 ^ 58) 64 (cosetDecode …)` with `rs = [2 ^ 58]`.

7. [s7] [ELEM] Using `[s1]` and `Classical.choose`, define `R : GuessInversion f (Fin (2 ^ 58))` with `reconstruct = cosetDecode …` and `witness w = (hcomp w).choose`. Take `Fast := fun N decode => ConcreteUFast u64 65536 N 64 decode`, so that `DecorationCostClass Fast 65536` holds by `rfl`, and `N := 2 ^ 58`. The positivity and real-bound side goals close by `norm_num` and `Nat.cast_pow`, and `HaveToGuessXTimes` is `⟨R, hfast⟩`.

## 4. Supporting Evidence & Positive Test Cases
`scratch/verify_coset_decoder.py` and `scratch/stage_audit.py`, executable models of the construction:

| Check | Result |
|---|---|
| per-bit selector, all 32 truth-table rows | correct (exhaustive); costs 0, 6, 4, 3 for `(D1[j], D2[j]) = 00, 01, 10, 11` |
| completeness, all 16 collision patterns allowed by `card ≤ 2` | every target recovered (exhaustive) |
| all 6 pairwise 2-way collision patterns | 4/4 coset elements recovered |
| `andAll 64`, `eqCircuit 64`, two equality tests | 65, 257, 514 gates |
| stage costs on 7 sampled `(flip4, u1, u2)` | `[s2]` ≤ 234, `[s3]` ≤ 866, totals 62,526–62,986 |
| full decoder vs `cosetDecode`, bit for bit | match on all sampled cases |

## 5. Adversarial Refutation & Falsification Attempts
- **Three-way collision:** with 3 coset elements sharing an image, `cosetDecode` reaches only 2 of the 3 across both selector values. So `hu` is necessary for this decoder, and `[s1]` must carry it as a hypothesis, which it does.
- **Off-range observations:** an `o ∉ Set.range f` still makes the circuit agree with `cosetDecode`, because `[s3]` compares all 64 bits.
- **Degenerate masks:** `u1 = u2 = 0`, all-ones masks, and alternating masks all keep four distinct bit-(5, 6) tags, so "no three" applies.
- **Guess boundaries:** `g = 0` and `g = 2^58 − 1` decode correctly.
- **Single-bit equality differences** at bits 0, 4, 5, 6 and 63 are detected by `[s3]`.
- No counterexample found.

## 6. Freshness & Anti-Recycling Audit
This is the first plan for this node. `[s1]`–`[s3]` are fresh, and no step cites an unproved sibling. In particular, `hc` and `hu` stay hypotheses; nothing cites `decorationSeed_forward_circuit` or `decorationSeed_triple_collision_bound`.

## 7. Open Risks
- `recoverLow5`, `cosetBase` and `cosetDecode` must be available exactly as defined in Section 3. They exist in the hand-edited root scaffold, not in the graph's recorded root definitions. A prover compiling against the graph will not see them.
- In `[s6]`, `g : Fin [2 ^ 58].prod` must be cast to `Fin (2 ^ 58)` (`hprod`). A mismatch there surfaces as a cast error, not a mathematical one.

## Out-of-band notes (not written by a LEAP agent)
- Rewritten by hand on 2026-12-23 from the hand-written Revision 2 into the LEAP blueprint format. `[s1]`–`[s3]` and their proofs are unchanged. The glue steps, previously unnumbered, are now `[s4]`–`[s7]`. Sections 4–6 were filled in from the script output.
- Revision 2 had already rewritten this plan to use the hand-edited root definitions (`recoverLow5`, `cosetBase`, `cosetDecode`) and the `xorConstInto` API.
