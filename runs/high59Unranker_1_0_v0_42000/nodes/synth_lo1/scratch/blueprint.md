# Blueprint: synth_lo1
Revision: 1

## 1. Statement

```lean
theorem synth_lo1 {n : ℕ} (A0 BLow P2 : (Fin n → Bool) → u64) (δ : BitVec 2) :
    Synthesis gf2Interp (wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n)
      (wordBits fun x =>
        let bTop : BitVec 6 := (BLow x).extractLsb' 58 6 +
          ((A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
        let cTop : BitVec 33 :=
          bTop ++ (BLow x).extractLsb' 37 21 ++ ((BLow x).extractLsb' 31 6 ^^^ bTop)
        let d : u64 :=
          ((P2 x).extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ (P2 x).extractLsb' 0 31
        d ^^^ (d >>> 31)) 1300
```

In words: from the bit functions of three arbitrary 64-bit words `A0 x`, `BLow x`, `P2 x`
(plus the two constant functions), the 64 bit functions of the word
`d ^^^ (d >>> 31)` described in the statement can be produced with at most 1300 extra
GF(2) gates. No hypothesis relates `A0`, `BLow`, `P2`; the statement is a pure sub-circuit
claim valid for every `δ : BitVec 2` (including `δ = 0`). No difference from the formal
signature. (`wordBits`, `constBits`, `shiftSum`, `shiftSumCost` are the root scaffold
definitions; `Synthesis` is `Cslib.Circuits.Synthesis`.)

Calibration. This is pure circuit bookkeeping, comparable to the parent `synth_lo3`'s own
assembly (c1..c7), and easier than it: no arithmetic identity at all is needed, because the
statement's body is already written as the composition of seven word operations
(XOR-with-constant, multiply-by-constant, add, XOR, multiply-by-constant, add, XOR-shift).
Each operation is an existing gadget node (`synth_xorConstWord`, `synth_xorWord` proved;
`synth_mulConst`, `synth_adc` live shared nodes). The only content of this node is seven
gadget applications, their source inclusions (bit re-indexing), two closed constant equations
and one numeric cost bound `1225 ≤ 1300`. It is one solid lemma with no new child.

## 2. Strategy

**Straight-line evaluation by word gadgets.** Introduce the seven intermediate words of the
statement's body in evaluation order, synthesize each with a generic gadget (`Synthesis.comp`
accumulates targets and adds budgets), and observe that the last word is, by zeta/beta
reduction, exactly the target word. The two multiplications by constants are written as
shift-and-add chains: `kMix1 mod 2^6 = 1 − 2^3` and
`kMix2 mod 2^33 = (2^9+2^12+2^16+2^22+2^26+2^28+2^32) − (1+2^2+2^4+2^20+2^24)`, so
`synth_mulConst` costs 36 and 918 gates. Total `6 + 36 + 30 + 6 + 918 + 165 + 64 = 1225`.
There is no crux: the difficulty (adders, constant multipliers) lives entirely in the generic
gadget nodes, which this node uses as dependency edges (statements copied verbatim from
`get_accessible_nodes`; same plan as parent `synth_lo3` blueprint step s3).

## 3. Proof

Notation. `S1 := wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n` (left-associated:
`((wordBits A0 ∪ wordBits BLow) ∪ wordBits P2) ∪ constBits n`). Words (all pointwise in
`x : Fin n → Bool`):

| id | word | type | definition |
|---|---|---|---|
| `AT` | top of A0 | `BitVec 6` | `(A0 x).extractLsb' 58 6` |
| `AH` | | `BitVec 6` | `AT x ^^^ δ.setWidth 6` |
| `U`  | | `BitVec 6` | `AH x * kMix1.setWidth 6` |
| `BT` | `bTop` | `BitVec 6` | `(BLow x).extractLsb' 58 6 + U x` |
| `CM` | | `BitVec 6` | `(BLow x).extractLsb' 31 6 ^^^ BT x` |
| `CT` | `cTop` | `BitVec 33` | `BT x ++ (BLow x).extractLsb' 37 21 ++ CM x` |
| `WZ` | | `BitVec 33` | `CT x * kMix2.setWidth 33` |
| `DT` | | `BitVec 33` | `(P2 x).extractLsb' 31 33 + WZ x` |
| `D`  | `d` | `u64` | `DT x ++ (P2 x).extractLsb' 0 31` |
| `OUT`| target | `u64` | `D x ^^^ (D x >>> 31)` |

Recommended Lean pattern (the one that compiled in the parent `synth_lo3`): introduce each
word as `obtain ⟨AH, hAH⟩ : ∃ W : (Fin n → Bool) → BitVec 6, W = fun x => … := ⟨_, rfl⟩`,
rewrite gadget conclusions with `rw [← hAH] at e1` (or `.mono` with an inclusion), and at the
very end `subst` all equations so the final inclusion is `rfl`/`⟨i, rfl⟩`. Directly writing
the lambdas also works; it only makes the goals larger.

Helpers (all elementary, copied from the parent `synth_lo3` proof which compiled):

- `step : Synthesis gf2Interp S1 S a → Synthesis gf2Interp S' T b → S' ⊆ S1 ∪ S → Synthesis gf2Interp S1 (S ∪ T) (a + b)`,
  `step h1 h2 hS := h1.comp (h2.mono hS subset_rfl le_rfl)` (uses `Synthesis.comp`,
  `Synthesis.mono`, both confirmed by `#check`).
- `hwb : (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S`
  (`rintro _ ⟨i, rfl⟩; exact h i`).
- `hbit : ∀ (W : (Fin n → Bool) → BitVec w) (F) (j : ℕ), (∀ x, F x = (W x).getLsbD j) → F ∈ wordBits W ∪ constBits n`:
  `funext` to `F = fun x => (W x).getLsbD j`; if `j < w` then `Or.inl ⟨⟨j, hj⟩, rfl⟩`, else
  every value is `false` by `BitVec.getLsbD_of_ge` and `F = fun _ => false ∈ constBits n`
  (`Or.inr (Or.inl …)`; `constBits n = {fun _ => false, fun _ => true}`, so
  `fun _ => false` is the `Set.mem_insert` case).
- `hadd0 : ∀ {w} (a b : BitVec w), a + b + (BitVec.ofBool false).setWidth w = a + b`
  by `simp` (or `rw [BitVec.ofBool_false]` then `BitVec.setWidth_zero`, `BitVec.add_zero`;
  note `ofBool_false : ofBool false = 0`, `setWidth_zero : setWidth m 0#n = 0#m`, and
  `add_zero : x + 0#n = x` — all three confirmed by `#check`).

1. [s1] [LEMMA] synth_xorConstWord : XOR of a word with a constant word costs one gate per bit.

```lean
theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w
```
   **Already PROVED node** (status `formal_proved`, statement verbatim from
   `get_accessible_nodes`); re-declare verbatim in the subgoal block (proved nodes are not in
   the header — see `synth_lo3` findings). Edge only, no new work.

2. [s2] [LEMMA] synth_xorWord : bitwise XOR of two words costs one gate per bit.

```lean
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w
```
   **Already PROVED node**, verbatim; edge only.

3. [s3] [LEMMA] synth_mulConst : multiplication by a constant `K = P − Q` given by two shift-sum chains costs both chains plus one subtraction.

```lean
theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w)
```
   **Existing live node** (`synth_mulConst`, sibling, in progress; statement verbatim from
   `get_accessible_nodes`). Dependency edge, not a citation; no second copy is created. Its
   proof route (parent blueprint s2): `shiftSum X p₀ ps = X * shiftSum 1#w p₀ ps` by induction
   on `ps`, each chain step `acc + X <<< p` is a `(w − p)`-bit ripple adder on the high bits
   (`5(w−p)` gates), then one subtraction `A − B = A + ~~~B + 1` (`6w`).

4. [s4] [LEMMA] synth_adc : a `w`-bit ripple-carry adder with carry-in costs `5w` gates.

```lean
theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w)
```
   **Existing live node** (`synth_adc`, in progress; verbatim). Dependency edge. Its own
   blueprint: induction on prefix length with the 5-gate full adder
   (`g1 = b^c, sum = a^g1, maj = (b&c)^(a&g1)`), carries via `BitVec.carry_succ`,
   sum bits via `BitVec.getLsbD_add_add_bool`.

5. [s5] [ELEM] The two constant equations.

   - `hK3 : shiftSum (1#6) 0 [] - shiftSum (1#6) 3 [] = kMix1.setWidth 6`.
     `shiftSum (1#6) 0 [] = 1#6 <<< 0 = 1`, `shiftSum (1#6) 3 [] = 1#6 <<< 3 = 8`,
     `1 − 8 ≡ 57 (mod 64)`; `kMix1 = 0xbf58476d1ce4e5b9`, `0xb9 mod 64 = 0x39 = 57`.
   - `hK4 : shiftSum (1#33) 9 [12, 16, 22, 26, 28, 32] - shiftSum (1#33) 0 [2, 4, 20, 24] = kMix2.setWidth 33`.
     `2^9+2^12+2^16+2^22+2^26+2^28+2^32 = 0x114411200`,
     `1+2^2+2^4+2^20+2^24 = 0x1100015`, difference `0x1133111eb`;
     `kMix2 = 0x94d049bb133111eb`, low 33 bits = `0x1133111eb` (bit 32 is bit 0 of `0x94d049bb`, = 1).
   Both are closed `BitVec` equalities: `by decide` (the parent proved the 64-bit analogues
   `hK1`, `hK2` by `decide`, fast). Fallback: `BitVec.eq_of_toNat_eq` then
   `simp [shiftSum, kMix1, kMix2]` / `norm_num`. Never `native_decide`.
   (Note `shiftSum` is a `List.foldl`; with `ps = []` it is just the seed `X <<< p₀`.)

6. [s6] [ELEM] Chain e1..e7 (source inclusions are bit re-indexings).

   Each line: the gadget instance, the rewrite of its target into the named word, and the
   proof that its sources are in `S1 ∪ (targets so far)`. "`T_k`" denotes the accumulated
   target set after step k; every inclusion is closed by `hwb` + `hbit` + union injections
   (`simp only [Set.mem_union] at hf ⊢; rcases … <;> simp only [h, true_or, or_true]`, the
   pattern used in `synth_lo3`).

   - **e1 (6 gates)**: `synth_xorConstWord AT (δ.setWidth 6)` : sources
     `wordBits AT ∪ constBits n`, target `wordBits AH`. Start the chain with it via
     `(e1).mono hsrc subset_rfl le_rfl` (no `step` needed for the first link, or use
     `step` with `Synthesis.of_subset` of `∅`; simplest: `c1 := e1.mono hsrc1 subset_rfl le_rfl`
     with `hsrc1 : wordBits AT ∪ constBits n ⊆ S1`).
     Inclusion: bit `j < 6` of `AT x` is `(A0 x).getLsbD (58 + j)` by
     `BitVec.getLsbD_extractLsb'` (`decide (j < 6) && (A0 x).getLsbD (58 + j)`); since
     `58 + j < 64` this is `⟨⟨58 + j, _⟩, rfl⟩ ∈ wordBits A0` (or use `hbit A0 _ (58 + j)`,
     which needs no bound). `constBits n ⊆ S1` by `Or.inr`.
   - **e2 (36 gates)**: `synth_mulConst AH (kMix1.setWidth 6) 0 3 [] [] hK3` : sources
     `wordBits AH ∪ constBits n`, target `wordBits U`, cost
     `shiftSumCost 6 [] + shiftSumCost 6 [] + 6 * 6 = 0 + 0 + 36`.
     Inclusion: `wordBits AH ⊆ T_1` directly; `constBits n ⊆ S1`.
   - **e3 (30 gates)**: `synth_adc (fun x => (BLow x).extractLsb' 58 6) U (fun _ => false)`,
     cost `5 * 6`. Its target is `wordBits fun x => BLow' x + U x + (ofBool false).setWidth 6`;
     rewrite to `wordBits BT` by `.mono subset_rfl (by rintro _ ⟨i, rfl⟩; exact ⟨i, by funext x; simp [hadd0]⟩) le_rfl`
     (or `simp only [hadd0] at e3` after `BT` is substituted).
     Sources: bit `j` of `(BLow x).extractLsb' 58 6` is `BLow` bit `58 + j`
     (`hbit BLow _ (58 + j)`); `wordBits U ⊆ T_2`; `{fun _ => false} ⊆ constBits n ⊆ S1`.
   - **e4 (6 gates)**: `synth_xorWord (fun x => (BLow x).extractLsb' 31 6) BT` : target
     `wordBits CM`. Sources: bit `j` is `BLow` bit `31 + j`; `wordBits BT ⊆ T_3`.
   - **e5 (918 gates)**: `synth_mulConst CT (kMix2.setWidth 33) 9 0 [12,16,22,26,28,32] [2,4,20,24] hK4`
     : target `wordBits WZ`, cost
     `shiftSumCost 33 [12,16,22,26,28,32] + shiftSumCost 33 [2,4,20,24] + 6 * 33`
     `= 5·(21+17+11+7+5+1) + 5·(31+29+13+9) + 198 = 310 + 410 + 198 = 918`.
     Source `wordBits CT`: for `j < 33`, by `BitVec.getLsbD_append` twice
     (`CT x = (BT x ++ mid) ++ CM x`, `getLsbD (x ++ y) i = if i < |y| then y.getLsbD i else x.getLsbD (i − |y|)`):
       * `j < 6`: `(CM x).getLsbD j` → `wordBits CM ⊆ T_4`;
       * `6 ≤ j < 27`: `((BLow x).extractLsb' 37 21).getLsbD (j − 6) = (BLow x).getLsbD (37 + (j − 6))`
         → `hbit BLow _ (37 + (j − 6))`, i.e. `BLow` bit `j + 31`;
       * `27 ≤ j < 33`: `(BT x).getLsbD (j − 27)` → `wordBits BT ⊆ T_3`.
     Case split with `by_cases h6 : (j : ℕ) < 6` and `by_cases h27 : (j : ℕ) < 27`, each
     closed by `simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', h6, h27, ↓reduceIte, …]`
     with `omega` side facts (`j - 6 < 21`, etc.).
   - **e6 (165 gates)**: `synth_adc (fun x => (P2 x).extractLsb' 31 33) WZ (fun _ => false)`,
     cost `5 * 33`; rewrite target to `wordBits DT` with `hadd0` as in e3. Sources: bit `j` of
     `(P2 x).extractLsb' 31 33` is `P2` bit `31 + j` (`hbit P2 _ (31 + j)`); `wordBits WZ ⊆ T_5`;
     `fun _ => false ∈ constBits n`.
   - **e7 (64 gates)**: `synth_xorWord D (fun x => D x >>> 31)` : target `wordBits OUT`.
     Sources, for `j < 64`:
       * `D` bit `j` (`getLsbD_append`): `j < 31` → `(P2 x).getLsbD j` (`hbit P2 _ j`, via
         `getLsbD_extractLsb'` with `0 + j`), else `(DT x).getLsbD (j − 31)` → `T_6`
         (`j − 31 < 33`).
       * `(D x >>> 31)` bit `j` = `D` bit `31 + j` (`BitVec.getLsbD_ushiftRight`); since
         `31 + j ≥ 31`, `getLsbD_append` gives `(DT x).getLsbD (31 + j − 31) = (DT x).getLsbD j`;
         this is `hbit DT _ j`: if `j < 33` it is in `wordBits DT ⊆ T_6`, otherwise it is the
         constant `false` (`BitVec.getLsbD_of_ge`), in `constBits n ⊆ S1`.
       So `wordBits D ⊆ S1 ∪ T_6` and `wordBits (D >>> 31) ⊆ S1 ∪ T_6`.

   Chain: `c1 := e1.mono _ _ _` (6), `c2 := step c1 e2 _` (6+36), `c3 := step c2 e3 _`,
   `c4 := step c3 e4 _`, `c5 := step c4 e5 _`, `c6 := step c5 e6 _`, `c7 := step c6 e7 _`.
   Final budget `6 + 36 + 30 + 6 + 918 + 165 + 64 = 1225` (as Lean computes it,
   `6 + (0 + 0 + 6*6) + 5*6 + 6 + (shiftSumCost 33 […] + shiftSumCost 33 […] + 6*33) + 5*33 + 64`).

7. [s7] [ELEM] Close the goal.

   `exact c7.mono subset_rfl hfinal (by norm_num [shiftSumCost])` (or `decide` /
   `simp [shiftSumCost]` for `… ≤ 1300`), where `hfinal : wordBits (target) ⊆ T_7`
   is `rintro _ ⟨i, rfl⟩; exact Or.inr ⟨i, rfl⟩` (the target body is, after `subst`ing the
   word equations, definitionally `OUT x` by zeta/beta: `bTop` is `BT x`, `cTop` is `CT x`,
   `d` is `D x`). If the `let`s block `rfl` in the anonymous constructor, use
   `⟨i, by funext x; rfl⟩` or `⟨i, by funext x; simp only []⟩`. The parent's experience:
   when a `rw` fails on un-beta-reduced lambdas, a direct term (`rfl`/`congrArg`) works.

## 4. Supporting Evidence & Positive Test Cases

Script `scratch/check_lo1.py` (Python, exact integer arithmetic):

- **Constants**: `hK3`: `(1 − 8) mod 64 = 57 = kMix1 mod 64` ✓. `hK4`:
  `(shiftSum 33 9 [12,16,22,26,28,32] − shiftSum 33 0 [2,4,20,24]) mod 2^33 = 0x1133111eb = kMix2 mod 2^33` ✓.
- **Costs**: e2 = 36, e5 = 918, total = 1225 ≤ 1300 ✓ (margin 75).
- **Chain = target**: the gadget-semantics chain (`mulConst` evaluated as
  `shiftSum X p₀ ps − shiftSum X q₀ qs`, adders as `a + b + 0`) equals the statement body on
  200,000 random triples `(A0, BLow, P2)` with random `δ ∈ {0,1,2,3}`, plus all 32 extreme
  inputs (`A0, BLow, P2 ∈ {0, 2^64−1}`, every `δ`): **0 mismatches**. The script also asserts
  the bit-source tables of e5 (`CT` bit `j`) and e7 (`D` bit `j`, `(D >>> 31)` bit `j`)
  bit-by-bit on every sample.
- **Consistency with the parent**: with `a0 = x0 ^^^ x0>>>30`,
  `bLow = (a0 mod 2^58)·kMix1`, `p2 = ((bLow ^^^ bLow>>>27) mod 2^31)·kMix2`, the statement
  body equals `mix64 (x0 ^^^ v0World δ)` on 50,000 random samples (0 mismatches), so this
  node's target is exactly what `synth_lo3` consumes.
- **Lean shapes** (`scratch/probe.lean`, compiled): `BitVec.ofBool_false`,
  `BitVec.setWidth_zero`, `BitVec.add_zero`, `BitVec.getLsbD_append`,
  `BitVec.getLsbD_extractLsb'`, `BitVec.getLsbD_ushiftRight`
  (`(x >>> i).getLsbD j = x.getLsbD (i + j)`), `BitVec.getLsbD_of_ge`, `BitVec.getLsbD_xor`,
  `Synthesis.comp`, `Synthesis.mono`, `Synthesis.trans` all exist with the shapes used above;
  `BT ++ mid ++ CM` elaborates at `BitVec (6 + 21 + 6)` and `DT ++ low` at `BitVec (33 + 31)`,
  matching the statement's ascriptions `BitVec 33` / `u64` definitionally.

## 5. Adversarial Refutation & Falsification Attempts

- **Is the target false for some inputs?** It is a synthesis claim about an explicit
  straight-line program of gadgets; the chain computes exactly the body for all inputs
  (definitional, and confirmed numerically above). No hypothesis on `A0, BLow, P2, δ`
  is needed. `δ = 0` included (tested).
- **Degenerate `n = 0`**: `Fin 0 → Bool` has one element; all words are constants; nothing in
  the gadget statements requires `n > 0`. ✓
- **Width edge cases in gadgets**: `synth_mulConst` at `w = 6` with `ps = qs = []` is a valid
  instance of the generic statement (`shiftSumCost 6 [] = 0`); its `hK` is `hK3` (true). No
  shift amount `≥ w` occurs (max 32 < 33, 3 < 6), though the gadget is generic anyway.
- **Off-by-one in `cTop` bit sources**: `getLsbD_append` puts the *right* operand in the low
  bits. For `(BT ++ mid) ++ CM`: low 6 bits `CM`, next 21 bits `mid`, top 6 bits `BT`. Checked
  bitwise in the script (assertions pass). Mid bit `j − 6` is `BLow` bit `37 + j − 6 = j + 31`.
- **`D >>> 31` reads past 64**: bits `j ≥ 33` of `D >>> 31` are `false`; handled by
  `hbit` (constant `false ∈ constBits n`). ✓
- **Carry-in rewrite**: the adc target contains `(BitVec.ofBool false).setWidth w`; at `w = 6`,
  `33` it is `0`. `ofBool_false` gives `0` (as `OfNat` literal) while `setWidth_zero` expects
  `0#n`; if `rw` mismatches, `simp` (which normalizes `0 = 0#n` via `BitVec.ofNat_eq_ofNat`)
  closes `hadd0`. Fallback: `BitVec.eq_of_toNat_eq; simp`.
- **Budget**: 1225 ≤ 1300 even with each gadget at its stated (not optimized) bound.
- **Gadget dependency risk**: `synth_mulConst` and `synth_adc` are not yet proved; if either
  is refuted the plan breaks, but both are textbook (ripple-carry adder; shift-add
  multiplication) and their peers have numerically verified them (`synth_adc` findings:
  2730-case simulation, 5w gates).

## 6. Freshness & Anti-Recycling Audit

- §5/§6 of context: 0 prior attempts, no retired decompositions. Nothing recycled.
- Children are four **existing** nodes, each re-proposed with its statement copied verbatim
  from `get_accessible_nodes`: `synth_xorConstWord` (PROVED), `synth_xorWord` (PROVED),
  `synth_mulConst` (live sibling, needed by e2/e5), `synth_adc` (live, needed by e3/e6).
  Taking the two live ones as `[LEMMA]` steps is a dependency edge, not a citation of an
  unproved node. No new lemma is introduced.
- The plan is the parent's own step-s3 sketch, confirmed and expanded with bit tables.

## 7. Open Risks

- e7's inclusion for `D >>> 31` bits: requires showing `(D x >>> 31).getLsbD j = (DT x).getLsbD j`
  for all `j` (including `j ≥ 33`, where both sides are `false`: LHS reads `D` bit
  `31 + j ≥ 64`; RHS by `getLsbD_of_ge`). Via `getLsbD_ushiftRight` +
  `getLsbD_append` with `¬ (31 + j < 31)` and `31 + j − 31 = j`, valid for every `j`
  (`getLsbD_append` has no bound hypothesis; for `31 + j ≥ 64` it reads `DT` bit `j ≥ 33`,
  `false`, consistent). So `hbit DT _ j` applies uniformly — no case split needed.
- Final `rfl` through the statement's `let`s: if elaboration of `obtain`-introduced words
  blocks definitional unfolding, `subst` them first (parent pattern). Low risk.
- Elaboration time of `hK4` by `decide` at width 33: the parent's 64-bit `decide` was fast.
