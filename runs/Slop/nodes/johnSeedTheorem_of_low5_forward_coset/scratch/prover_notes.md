# Informal Proof Notes: `johnSeedTheorem_of_low5_forward_coset`

## Mathematical Idea
We construct an explicit `GuessInversion f (Fin (2 ^ 58))` together with an `AffineLUTSpec u64 [2 ^ 58] 64` circuit of total `affineLUTCost` at most `63154 ≤ 65536` that computes its `reconstruct` function on all `(o, g) : u64 × Fin (2 ^ 58)`.

The core ideas are:
1. **Coset covering + pigeonhole fallback (`[s1]`)**: Fix `u1, u2 : BitVec 57` from `hu`, and set `D1 = rrefD1 u1`, `D2 = rrefD2 u2`, `D3 = D1 ^^^ D2`. Every coset `rrefCoset a u1 u2 = {e0, e1, e2, e3}` has pairwise distinct bit-(5, 6) tags `(b5, b6), (!b5, b6), (b5, !b6), (!b5, !b6)`, so all four elements are distinct and by `hu` at most two of them map to `o`. Given `w`, we strip bits 5 and 6 to obtain a canonical coset representative `a_w` with bits 5–6 equal to `(0, 0)`, whose bits 0–4 are uniquely determined by `o = f w` via `hf_low` and whose upper 57 bits `hi = a_w.toNat / 128` form 57 of the 58 guessed bits. The remaining 1 guess bit `sel = g.val.testBit 0` chooses between trying `(e0, e1)` with fallback `e2` (`sel = false`) and trying `(e3, e2)` with fallback `e1` (`sel = true`). Exhaustive 4-way case analysis on `(w.getLsbD 5, w.getLsbD 6)` shows that `w` is always returned for one of the two values of `sel`.
2. **Direct LUT-layer synthesis (`[s2]` and `[s3]`)**: Using `AffineLUTOp.lut` gates directly via a local `lutVec` helper (matching `lutLayer` in `Unranker.lean` but exposing the exact per-gate `lutCost` bound `k * B` when every table satisfies `lutCost (T j) ≤ B`), every bit of `(x1, x2)` in `cPrep` is a 2-input LUT of cost `≤ 2` (for `x1`) or `≤ 3` (for `x2`), and every output bit of `cFin` is a 3-input LUT on `(eq2, eq1, x1[j])` of cost `≤ 5` after two 64-bit equality tests (`lutVec 64` of XNOR `9#4` at cost `3` per bit composed with a 64-input `andAll` tree of cost `65`).

## Detailed Closed Proof

Let `⟨cFwd, hcCost, hcEval⟩ := hc` and `⟨u1, u2, hu⟩ := hu`.
Set `D1 := rrefD1 u1`, `D2 := rrefD2 u2`, `D3 := D1 ^^^ D2`.

### Step 1: Bit identities for `D1`, `D2`, `D3`
For `j : Nat`:
- `D1 = (BitVec.ofNat 64 (1 + 4 * u1.toNat)) <<< 5`.
  By `BitVec.getLsbD_shiftLeft`, `BitVec.getLsbD_ofNat`, and `Nat.testBit_two_pow_mul_add`:
  - For `j < 5`: `D1.getLsbD j = false`.
  - `D1.getLsbD 5 = (1 + 4 * u1.toNat).testBit 0 = (1 : Nat).testBit 0 = true`.
  - `D1.getLsbD 6 = (1 + 4 * u1.toNat).testBit 1 = (1 : Nat).testBit 1 = false`.
- `D2 = (BitVec.ofNat 64 (2 + 4 * u2.toNat)) <<< 5`.
  Similarly:
  - For `j < 5`: `D2.getLsbD j = false`.
  - `D2.getLsbD 5 = false`, `D2.getLsbD 6 = true`.
- Hence for `D3 = D1 ^^^ D2`:
  - For `j < 5`: `D3.getLsbD j = false`.
  - `D3.getLsbD 5 = true`, `D3.getLsbD 6 = true`.

### Step 2: Decoder definitions and bit formulas
Define locally:
- `recoverLow5 (o : u64) : u64 := (o &&& 31#64) ^^^ (if flip4 then 16#64 else 0#64)`
- `cosetBase (o : u64) (hi : Nat) : u64 := recoverLow5 o ||| (BitVec.ofNat 64 hi <<< 7)`
- `cosetDecode (o : u64) (g : Fin (2 ^ 58)) : u64 :=`
  `let a := cosetBase o (g.val / 2)`
  `let x1 := if g.val.testBit 0 then a ^^^ D3 else a`
  `if f x1 = o then x1 else if f (x1 ^^^ D1) = o then x1 ^^^ D1 else x1 ^^^ D2`

Check the bits of `cosetBase o hi` for every `j < 64`:
- For `j < 5`: `(31#64).getLsbD j = true`, `(if flip4 then 16#64 else 0#64).getLsbD j = (decide (j = 4) && flip4)`, and `(BitVec.ofNat 64 hi <<< 7).getLsbD j = false`. Thus `(cosetBase o hi).getLsbD j = o.getLsbD j ^^ (decide (j = 4) && flip4)`.
- For `j = 5` or `j = 6`: `(31#64).getLsbD j = false`, `(if flip4 then 16#64 else 0#64).getLsbD j = false`, and `(BitVec.ofNat 64 hi <<< 7).getLsbD j = false`. Thus `(cosetBase o hi).getLsbD j = false`.
- For `7 ≤ j < 64`: `(31#64).getLsbD j = false` (since `31 < 2 ^ 5 ≤ 2 ^ j`), `(if flip4 then 16#64 else 0#64).getLsbD j = false` (since `16 < 2 ^ 5 ≤ 2 ^ j`), and `(BitVec.ofNat 64 hi <<< 7).getLsbD j = hi.testBit (j - 7)` (since `j < 64` and `j - 7 < 64`). Thus `(cosetBase o hi).getLsbD j = hi.testBit (j - 7)`.

### Step 3: Completeness of `cosetDecode` (`[s1]`)
Fix `w : u64` and let `o := f w`, `b5 := w.getLsbD 5`, `b6 := w.getLsbD 6`.
Define `a := w ^^^ (if b5 then D1 else 0) ^^^ (if b6 then D2 else 0)`.
Let `e0 := a`, `e1 := a ^^^ D1`, `e2 := a ^^^ D2`, `e3 := a ^^^ D3`.

1. **Pairwise distinctness of `e0, e1, e2, e3`**:
   Their `(getLsbD 5, getLsbD 6)` pairs are `(a[5], a[6])`, `(!a[5], a[6])`, `(a[5], !a[6])`, `(!a[5], !a[6])`. Any equality `e_i = e_j` for `i ≠ j` gives `b = !b` on bit 5 or bit 6, a contradiction.
2. **No-three lemma**:
   For any pairwise distinct `p, q, r ∈ rrefCoset a u1 u2` with `f p = o`, `f q = o`, `f r = o`, we have `{p, q, r} ⊆ (rrefCoset a u1 u2).filter (fun x => f x = o)`. Since `({p, q, r} : Finset u64).card = 3`, `Finset.card_le_card` and `hu a o` yield `3 ≤ 2`, contradiction.
3. **Canonical base equals `cosetBase o hi`**:
   - For `j < 5`: `a.getLsbD j = w.getLsbD j = o.getLsbD j ^^ (decide (j = 4) && flip4)` by `hf_low w j hj`.
   - For `j = 5`: `a.getLsbD 5 = b5 ^^ b5 ^^ false = false`.
   - For `j = 6`: `a.getLsbD 6 = b6 ^^ false ^^ b6 = false`.
   - Let `hi := a.toNat / 128`. Since `a.toNat < 2 ^ 64 = 128 * 2 ^ 57`, `hi < 2 ^ 57`.
   - For `7 ≤ j < 64`: `hi.testBit (j - 7) = (a.toNat / 2 ^ 7).testBit (j - 7) = a.toNat.testBit (7 + (j - 7)) = a.toNat.testBit j = a.getLsbD j`.
   - By `BitVec.eq_of_getLsbD_eq`, `cosetBase o hi = a`.
4. **Guess witnesses**:
   Define `g0 : Fin (2 ^ 58) := ⟨2 * hi, by omega⟩` and `g1 : Fin (2 ^ 58) := ⟨1 + 2 * hi, by omega⟩`.
   - `g0.val / 2 = hi`, `g0.val.testBit 0 = false`.
     Hence `cosetDecode o g0 = if f e0 = o then e0 else if f e1 = o then e1 else e2`.
   - `g1.val / 2 = hi`, `g1.val.testBit 0 = true`.
     Using `(a ^^^ D3) ^^^ D1 = a ^^^ D2 = e2` and `(a ^^^ D3) ^^^ D2 = a ^^^ D1 = e1`,
     `cosetDecode o g1 = if f e3 = o then e3 else if f e2 = o then e2 else e1`.
5. **Four cases on `(b5, b6)`**:
   - `(false, false)`: `e0 = w`, so `f e0 = o`. Witness `g0`: `cosetDecode o g0 = e0 = w`.
   - `(true, true)`: `e3 = w`, so `f e3 = o`. Witness `g1`: `cosetDecode o g1 = e3 = w`.
   - `(true, false)`: `e1 = w`, so `f e1 = o`.
     - If `f e0 = o`: by no-three on `{e0, e1, e3}` and `{e0, e1, e2}`, `f e3 ≠ o` and `f e2 ≠ o`. Witness `g1`: `cosetDecode o g1 = e1 = w`.
     - If `f e0 ≠ o`: witness `g0`: `cosetDecode o g0 = e1 = w`.
   - `(false, true)`: `e2 = w`, so `f e2 = o`.
     - If `f e3 = o`: by no-three on `{e0, e2, e3}` and `{e1, e2, e3}`, `f e0 ≠ o` and `f e1 ≠ o`. Witness `g0`: `cosetDecode o g0 = e2 = w`.
     - If `f e3 ≠ o`: witness `g1`: `cosetDecode o g1 = e2 = w`.

### Step 4: Generic `lutVec` helper
Define locally:
- `lut1 {n w : Nat} (sel : Fin w → Fin n) (T : BitVec (2 ^ w)) : LUTCircuit n 1 := ⟨.gate .empty ⟨.lut w T, fun a => .input (sel a)⟩, fun _ => .gate 0⟩`.
  - Cost: `(lut1 sel T).program.cost affineLUTCost = lutCost T`.
  - Eval: `(lut1 sel T).eval affineLUTInterp x 0 = T.getLsbD (bitsToNat (x ∘ sel))`.
- `lutVec {n w : Nat} : (k : Nat) → (Fin k → Fin w → Fin n) → (Fin k → BitVec (2 ^ w)) → LUTCircuit n k` by recursion on `k` (`0 => wiring Fin.elim0`, `k + 1 => (lutVec k ...).append (lut1 ...)`).
  - Eval: `(lutVec k sel T).eval affineLUTInterp x j = (T j).getLsbD (bitsToNat (x ∘ sel j))` (induction on `k` using `eval_append`, `Fin.lastCases`, `Fin.append_left`, `Fin.append_right`).
  - Cost: `(∀ j, lutCost (T j) ≤ B) → (lutVec k sel T).program.cost affineLUTCost ≤ k * B` (induction on `k` using `cost_wiring`, `cost_append`, `Nat.succ_mul`, `omega`).

### Step 5: Preparation circuit `cPrep` (`[s2]`)
Build `cPrep : LUTCircuit (64 + 58) (64 + (64 + 64))` as `oPass.append (x1Circ.append x2Circ)` where:
- `oPass := Circuit.wiring _ (Fin.castAdd 58)` (cost `0`).
- `sel1 : Fin 64 → Fin 2 → Fin (64 + 58)`:
  - `j.val < 5`: both inputs = `Fin.castAdd 58 j` (reads `o[j]`).
  - `j.val = 5 ∨ j.val = 6`: both inputs = `Fin.natAdd 64 ⟨0, by omega⟩` (reads `g[0]`).
  - `7 ≤ j.val`: input 0 = `Fin.natAdd 64 ⟨j.val - 6, by omega⟩` (reads `g[j - 6]`), input 1 = `Fin.natAdd 64 ⟨0, by omega⟩` (reads `g[0]`).
- `T1 : Fin 64 → BitVec 4`:
  - `j.val < 5`: `if j.val = 4 ∧ flip4 then 5#4 else 10#4`.
  - `j.val = 5 ∨ j.val = 6`: `10#4`.
  - `7 ≤ j.val`: `if D3.getLsbD j.val then 6#4 else 10#4`.
- `T2 : Fin 64 → BitVec 4 := fun j => if D1.getLsbD j.val then ~~~(T1 j) else T1 j`.
- `x1Circ := lutVec 64 sel1 T1`, `x2Circ := lutVec 64 sel1 T2`.

Verification:
- `lutCost` of `10#4, 5#4, 6#4` are `0, 2, 1 ≤ 2`, and `lutCost` of `~~~(10#4) = 5#4`, `~~~(5#4) = 10#4`, `~~~(6#4) = 9#4` are `2, 0, 3 ≤ 3` (all discharged by `decide`).
- Therefore `cPrep.program.cost affineLUTCost ≤ 0 + (64 * 2 + 64 * 3) = 320`.
- For any `o : u64`, `g : Fin (2 ^ 58)`, with `inp = Fin.append (fun i => o.getLsbD i.val) (fun k => g.val.testBit k.val)`, `a = cosetBase o (g.val / 2)`, `x1 = if g.val.testBit 0 then a ^^^ D3 else a`, `x2 = x1 ^^^ D1`:
  - Note for `j ≥ 7`: `(g.val / 2).testBit (j - 7) = g.val.testBit (j - 6)` (since `1 + (j - 7) = j - 6`).
  - Checking each range `j < 5`, `j = 5 ∨ j = 6`, `7 ≤ j < 64` (using `D3[j] = false` for `j < 5` and `D3[5] = D3[6] = true`, and `a[5] = a[6] = false`):
    `(T1 j).getLsbD (bitsToNat (inp ∘ sel1 j)) = x1.getLsbD j.val` (each concrete table verified by `cases` on the 2 boolean inputs!).
  - And `(T2 j).getLsbD (bitsToNat (inp ∘ sel1 j)) = x1.getLsbD j.val ^^ D1.getLsbD j.val = x2.getLsbD j.val` (using `BitVec.getLsbD_not` + `bitsToNat_lt`).

### Step 6: Selection circuit `cFin` (`[s3]`)
1. `and2 : LUTCircuit 2 1 := ⟨.gate .empty ⟨.gate .and, pairWires (.input 0) (.input 1)⟩, fun _ => .gate 0⟩`, cost `1`, eval `x 0 && x 1`.
2. `andAll : (k : Nat) → LUTCircuit k 1`:
   - `0`: `⟨.gate .empty ⟨.gate (.const true), Fin.elim0⟩, fun _ => .gate 0⟩`, cost `1`.
   - `k + 1`: `and2.comp (((andAll k).comp (Circuit.wiring _ Fin.castSucc)).append (Circuit.wiring _ (fun _ => Fin.last k)))`.
   - Cost `= k + 1`; eval `(andAll k).eval affineLUTInterp x 0 = decide (∀ i : Fin k, x i = true)`.
3. For `inp = Fin.append (Fin.append oBits x1Bits) (Fin.append y1Bits y2Bits)` (width `N = (64 + 64) + (64 + 64)`):
   - `eq1Circ := (andAll 64).comp (lutVec 64 selEq1 (fun _ => 9#4))` where `selEq1 j` selects `(o[j], y1[j])`.
     Since `lutCost (9#4) = 3`, cost `≤ 64 * 3 + 65 = 257`.
     Eval at `0` = `decide (∀ j : Fin 64, (o.getLsbD j.val == y1.getLsbD j.val) = true) = decide (y1 = o)` (by `BitVec.eq_of_getLsbD_eq` and `beq_iff_eq`).
   - `eq2Circ := (andAll 64).comp (lutVec 64 selEq2 (fun _ => 9#4))` selecting `(o[j], y2[j])`.
     Cost `≤ 257`, eval at `0` = `decide (y2 = o)`.
   - `x1Pass := Circuit.wiring _ (fun i : Fin 64 => Fin.castAdd (64 + 64) (Fin.natAdd 64 i))` (cost `0`).
   - `mid := x1Pass.append (eq1Circ.append eq2Circ) : LUTCircuit N (64 + (1 + 1))` (cost `≤ 514`).
4. `muxCirc := lutVec 64 muxSel muxT : LUTCircuit (64 + (1 + 1)) 64` (with `w = 3`):
   - `muxSel j`: input 0 = `eq2` (`Fin.natAdd 64 (Fin.natAdd 1 0)`), input 1 = `eq1` (`Fin.natAdd 64 (Fin.castAdd 1 0)`), input 2 = `x1[j]` (`Fin.castAdd (1 + 1) j`).
   - `muxT j : BitVec 8 := match D1.getLsbD j.val, D2.getLsbD j.val with | false, false => 240#8 | true, false => 210#8 | false, true => 225#8 | true, true => 195#8`.
   - Each of the 4 tables has `lutCost ≤ 5` (by `decide`), so `muxCirc` has cost `≤ 64 * 5 = 320`.
   - For all booleans `d1, d2, x, e1, e2`, the table entry at `bitsToNat ![e2, e1, x]` equals `if e1 then x else if e2 then x ^^ d1 else x ^^ d2` (by exhaustive `cases`).
   - Therefore `cFin := muxCirc.comp mid` has cost `≤ 514 + 320 = 834`, and `bvOfFn (cFin.eval affineLUTInterp inp) = if y1 = o then x1 else if y2 = o then x1 ^^^ D1 else x1 ^^^ D2`.

### Step 7: Composition and packaging (`[s4]`–`[s7]`)
- `hdw : digitWidth [2 ^ 58] = 58` by `simp [digitWidth, Nat.clog_pow, -Nat.reducePow]`.
- `adaptInputs : LUTCircuit (64 + digitWidth [2 ^ 58]) (64 + 58)` wires `o` and `g` (cost `0`), mapping `inputWires [2 ^ 58] o g` to `Fin.append (fun i => o.getLsbD i.val) (fun k => g.val.testBit k.val)`.
- `evalBoth : LUTCircuit (64 + (64 + 64)) ((64 + 64) + (64 + 64))` passes `(o, x1)` and evaluates two copies of `cFwd` on `x1` and `x2` (cost `≤ 62000`), outputting `(o, x1, f x1, f x2)`.
- `fullCirc := cFin.comp (evalBoth.comp (cPrep.comp adaptInputs))`:
  - Total cost `≤ 0 + 320 + 62000 + 834 = 63154 ≤ 65536`.
  - Evaluates to `cosetDecode o (g.cast hprod)` for every `o : u64`, `g : Fin [2 ^ 58].prod`.
- Construct `R : GuessInversion f (Fin (2 ^ 58))` from `cosetDecode` and Step 3 via `Classical.choose`.
- Construct `ConcreteUFast u64 65536 (2 ^ 58) 64 R.reconstruct` from `fullCirc` with `rs = [2 ^ 58]`.
- Conclude `JohnSeedTheorem u64 u64 f DecorationCostClass 65536 ((2 : ℝ) ^ (58 : ℕ))` with `Fast := fun N decode => ConcreteUFast u64 65536 N 64 decode` and `N := 2 ^ 58`.
