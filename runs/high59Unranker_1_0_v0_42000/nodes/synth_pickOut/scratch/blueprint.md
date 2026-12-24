# Blueprint: synth_pickOut
Revision: 1

## 1. Statement

```lean
theorem synth_pickOut {n : ℕ} (C : (Fin n → Bool) → BitVec 57)
    (m1 m2 m3 t : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ({m1, m2, m3, t} ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))) 80
```

In words: start from any program in which the four Boolean functions `m1, m2, m3, t`, the 57 bit
functions of `C`, and the two constant functions are already available. Then at most 80 more
XOR/AND/const gates make all 59 bit functions of `x ↦ candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))`
available. This is the formal signature exactly; nothing is changed.

Write `S := {m1, m2, m3, t} ∪ wordBits C ∪ constBits n`. It parses as
`({m1, m2, m3, t} ∪ wordBits C) ∪ constBits n`. Write `P x := pick3 (m1 x) (m2 x) (m3 x) (t x)`.

Calibration: an easy, finite engineering lemma, about as hard as a textbook exercise on writing a
2-bit multiplexer as a circuit. 55 of the 59 output bits are bits of `C` and cost nothing. The
other four are two 4-input Boolean functions of `(m1, m2, m3, t)`, each XORed with a constant or
a bit of `C`. A gate-for-gate tree with no sharing costs 52 gates, well under 80. It does not
split into separate claims that deserve their own nodes. Every step below is written out
completely and tagged `[ELEM]`, so there are **no child `[LEMMA]`s**.

## 2. Strategy

Change representation from words to bits. (i) A bit formula for `candidate`: bit `i` is `c[i]`
for `i < 23`, `true ^^ δ₀` at 23, `true ^^ δ₁` at 24, `c[51] ^^ δ₀` at 53, `c[52] ^^ δ₁` at 54, and
`c[i-2]` otherwise. (ii) An explicit XOR/AND formula for the two bits of `pick3`, checked on all
16 inputs by `decide`. (iii) Build each formula as a gate tree from the leaves
`m1, m2, m3, t, fun _ => true` using the Cslib rule `Synthesis.binary`, which needs no sharing.
Collect the four nontrivial bits with `Synthesis.union`, add the free `C` bits with
`Synthesis.of_subset`, and finish with `Synthesis.mono`. The difficulty is evenly spread and
small, so no step is tagged `[CRUX]`.

No `bv_decide` anywhere. The parent's findings say SAT-stage `bv_decide` adds a `_native` axiom
that `submit` rejects. Every BitVec fact here is proved bitwise with `simp only [getLsbD_*]` plus
index case splits, and the Boolean identities use kernel `decide`.

## 3. Proof

All steps are `have`s inside the proof of `synth_pickOut`. The project's own combinators
`synthesis_xor` / `synthesis_and` (in `Minecraft/Computability/Unranker.lean`) are **not
exported**: the `#check` probe gives `Unknown identifier`. So step s3 re-creates them locally.

1. [s1] [ELEM] Source memberships: `m1, m2, m3, t, (fun _ => true)`, `fun x => (C x).getLsbD 51` and `fun x => (C x).getLsbD 52` lie in `S`, and `wordBits C ⊆ S`.

   `{m1, m2, m3, t}` is `insert m1 (insert m2 (insert m3 {t}))`. Membership in `insert a s` is
   definitionally `_ = a ∨ _ ∈ s`, and membership in `{a}` is `_ = a`. So:
   - `hm1 : m1 ∈ S := Or.inl (Or.inl (Or.inl rfl))`
   - `hm2 : m2 ∈ S := Or.inl (Or.inl (Or.inr (Or.inl rfl)))`
   - `hm3 : m3 ∈ S := Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))`
   - `ht : t ∈ S := Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))`
   - `htrue : (fun _ => true) ∈ S := Or.inr (Or.inr rfl)`, since `constBits n = {fun _ => false, fun _ => true}`. The root proof uses this same term for `inputs ∪ constBits`.
   - `hc51 : (fun x => (C x).getLsbD 51) ∈ S := Or.inl (Or.inr ⟨⟨51, by norm_num⟩, rfl⟩)`, because `wordBits C = Set.range fun i : Fin 57 => fun x => (C x).getLsbD i`. `hc52` is the same with 52.
   - `hC : wordBits C ⊆ S := fun _ hf => Or.inl (Or.inr hf)`

   Fallback for any of these: `by simp [wordBits, constBits]`.

2. [s2] [ELEM] Bit formula for `candidate`: for `c : BitVec 57`, `δ : BitVec 2` and `i < 59`, `(candidate c δ).getLsbD i = if i < 23 then c.getLsbD i else if i = 23 then (true ^^ δ.getLsbD 0) else if i = 24 then (true ^^ δ.getLsbD 1) else if i = 53 then (c.getLsbD 51 ^^ δ.getLsbD 0) else if i = 54 then (c.getLsbD 52 ^^ δ.getLsbD 1) else c.getLsbD (i - 2)`.

   Write `candidate c δ = cosetRep c ^^^ v0Target δ` (unfold `candidate`), so by
   `BitVec.getLsbD_xor` bit `i` is `(cosetRep c).getLsbD i ^^ (v0Target δ).getLsbD i`.

   (a) `hrep`, the representative's bits. For `i < 59`,
   `(cosetRep c).getLsbD i = if i < 23 then c.getLsbD i else if i < 25 then true else c.getLsbD (i - 2)`.
   This is word for word the root proof's `hrep` (context.md, lines 74-89), which compiles
   kernel-checked. **Copy it verbatim.** Why it holds: `cosetRep c = (c.setWidth 23).setWidth 59 ||| (3#59 <<< 23) ||| ((c >>> 23).setWidth 59 <<< 25)`.
   - For `i < 23` only the first term contributes, giving `c[i]`.
   - For `i ∈ {23, 24}` only `3 <<< 23` contributes, and `Nat.testBit 3 0 = Nat.testBit 3 1 = true`.
   - For `i ≥ 25` only the last term contributes. It gives `(c >>> 23)[i - 25] = c[23 + (i - 25)] = c[i - 2]`, and `Nat.testBit 3 (i - 23) = false` because `i - 23 ≥ 2`.

   (b) `hv0`, the offset's bits. For `i < 59`,
   `(v0Target δ).getLsbD i = if i = 23 then δ.getLsbD 0 else if i = 24 then δ.getLsbD 1 else if i = 53 then δ.getLsbD 0 else if i = 54 then δ.getLsbD 1 else false`.
   Unfold: `v0Target δ = (δ.setWidth 59 <<< 23) ||| (δ.setWidth 59 <<< 53)`. Then
   `simp only [v0Target, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]`
   leaves
   `(!decide (i < 23) && (decide (i - 23 < 59) && δ.getLsbD (i - 23))) || (!decide (i < 53) && (decide (i - 53 < 59) && δ.getLsbD (i - 53)))`.
   The cases:
   - `i < 23`: both disjuncts are false (`!decide (i < 23) = false`, and `i < 53`). Close with `simp [h23, show i < 53 by omega, show i ≠ 23 by omega, show i ≠ 24 by omega, show i ≠ 53 by omega, show i ≠ 54 by omega]`.
   - `i = 23, 24, 53, 54`: `subst` and `simp`. For example at `i = 53` the left disjunct is `δ.getLsbD 30 = false` (`BitVec.getLsbD_of_ge δ 30 (by norm_num)`) and the right is `δ.getLsbD 0`. The root's `hsurj` closes the analogous `i = 23, 24` goals with `simp [v0Target]`.
   - `25 ≤ i < 53`: the left disjunct has `δ.getLsbD (i - 23)` with `i - 23 ≥ 2`, which is `false` by `BitVec.getLsbD_of_ge δ (i - 23) (by omega)`. The right has `!decide (i < 53) = false`.
   - `55 ≤ i < 59`: `δ.getLsbD (i - 23)` and `δ.getLsbD (i - 53)` are both `false` by `BitVec.getLsbD_of_ge` (`i - 23 ≥ 32`, `i - 53 ≥ 2`).

   Organise these as a `by_cases` chain on `i < 23`, `i = 23`, `i = 24`, `i < 53`, `i = 53`, `i = 54`, as the root does in `hR`/`hsurj`. `interval_cases i <;> simp [...]` is a slower but valid fallback.

   (c) `hcb`: `rw [candidate, BitVec.getLsbD_xor, hrep c i hi, hv0 δ i hi]`, then the same
   `by_cases` chain. In each branch both `if`s collapse:
   - `i < 23`: `c[i] ^^ false = c[i]`.
   - `i = 23`: `true ^^ δ₀`.
   - `i = 24`: `true ^^ δ₁`. Here `24 < 25`.
   - `25 ≤ i`, `i ∉ {53, 54}`: `c[i-2] ^^ false = c[i-2]`.
   - `i = 53`: `c[51] ^^ δ₀`.
   - `i = 54`: `c[52] ^^ δ₁`.

   Close each branch with `simp [the range facts]`. Note that simp rewrites `true ^^ b` to `!b` on
   both sides, which does no harm. Checked numerically on 4.7 million (c, δ, i) triples (Section 4).

3. [s3] [ELEM] Local gate wrappers: for every `f g : (Fin n → Bool) → Bool` and `a b : ℕ`, `Synthesis gf2Interp S {f} a → Synthesis gf2Interp S {g} b → Synthesis gf2Interp S {fun x => f x ^^ g x} (a + b + 1)`, and the same with `&&` (call them `sx` and `sa`).

   `Synthesis.binary` (probe-confirmed) gives
   `Synthesis I s {f} a → Synthesis I s {g} b → ∀ op, Synthesis I s {fun x => I op fun i => if ↑i = 0 then f x else g x} (a + b + 1)`.
   Unfolding `gf2Interp` (`| .xor, x => x 0 ^^ x 1`, `| .and, x => x 0 && x 1`; `@[expose]`)
   and evaluating `↑(0 : Fin 2) = 0` (true) and `↑(1 : Fin 2) = 0` (false) turns the target into
   `fun x => f x ^^ g x` (respectively `&&`). Proof:
   ```lean
   have sx : ∀ {f g : (Fin n → Bool) → Bool} {a b : ℕ},
       Synthesis gf2Interp S {f} a → Synthesis gf2Interp S {g} b →
       Synthesis gf2Interp S {fun x => f x ^^ g x} (a + b + 1) := fun hf hg => by
     simpa [gf2Interp] using Synthesis.binary (I := gf2Interp) hf hg Gf2Op.xor
   ```
   This is exactly the proof of `synthesis_xor` in `Unranker.lean:184-187`, with the `of_mem`
   arguments generalised to arbitrary sub-syntheses. `sa` is the same with `Gf2Op.and` and `&&`.
   Fallback if `simpa` changes the target's shape:
   `(Synthesis.binary (I := gf2Interp) hf hg Gf2Op.xor).mono subset_rfl (by rintro _ rfl; exact Set.mem_singleton_iff.mpr (funext fun x => by simp [gf2Interp])) le_rfl`.

   Leaves, each cost 0 by `Synthesis.of_mem`:
   `L1 := Synthesis.of_mem (I := gf2Interp) hm1 : Synthesis gf2Interp S {m1} 0`, and likewise
   `L2, L3, Lt` from `hm2, hm3, ht`, `LT` from `htrue` (target `{fun _ => true}`), and
   `L51, L52` from `hc51, hc52`.

4. [s4] [ELEM] Bit formulas for `pick3`: for all `a b c d : Bool`, `(pick3 a b c d).getLsbD 0 = ((d && (c && (a ^^ b))) ^^ ((d ^^ true) && (a ^^ ((a ^^ true) && ((b ^^ true) && c)))))` and `(pick3 a b c d).getLsbD 1 = ((d && ((a && b) ^^ (c && (a ^^ b)))) ^^ ((d ^^ true) && ((a ^^ true) && ((b ^^ c) ^^ (b && c)))))`.

   Proof: `decide`. These are closed statements over `Bool⁴`, and `pick3`/`pick` are concrete:
   `List.filter` over `[1, 2, 3] : List (BitVec 2)`, `++ [0]`, `getD`. Fallback:
   `intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl`, or
   `<;> simp [pick3, pick, List.filter]` as the root's `hpc` does.

   Why the formulas are right. `pick3 m1 m2 m3 t` is the first (`t = false`) or second
   (`t = true`) entry of `filter [1,2,3] ++ [0]`, defaulting to 0. So:
   - `t = false`: `δ = 1` if `m1`; else `2` if `m2`; else `3` if `m3`; else `0`. Bit 0 is `m1 ∨ (¬m2 ∧ m3) = m1 ^^ (¬m1 ∧ ¬m2 ∧ m3)` (the two disjuncts are disjoint). Bit 1 is `¬m1 ∧ (m2 ∨ m3)`, and `m2 ∨ m3 = (m2 ^^ m3) ^^ (m2 ∧ m3)`.
   - `t = true`: `δ = 2` if `m1 ∧ m2`; `3` if exactly `m3` and one of `m1, m2` (i.e. `m3 ∧ (m1 ^^ m2)`); otherwise `0`. Bit 0 is `m3 ∧ (m1 ^^ m2)`. Bit 1 is `(m1 ∧ m2) ^^ (m3 ∧ (m1 ^^ m2))` (disjoint).
   - Mux: `if t then f₁ else f₀ = (t ∧ f₁) ^^ ((t ^^ 1) ∧ f₀)`.

   The full 16-row truth table is in Section 4.

5. [s5] [ELEM] `hd0 : Synthesis gf2Interp S {fun x => (pick3 (m1 x) (m2 x) (m3 x) (t x)).getLsbD 0} 11`.

   Gate tree, read off the s4 formula with `a, b, c, d := m1, m2, m3, t`:
   - `F10 := sa L3 (sx L1 L2)`: `m3 && (m1 ^^ m2)`, cost 2.
   - `F00 := sx L1 (sa (sx L1 LT) (sa (sx L2 LT) L3))`: `m1 ^^ ((m1 ^^ true) && ((m2 ^^ true) && m3))`, cost 5.
   - `D0t := sx (sa Lt F10) (sa (sx Lt LT) F00)`: target `{fun x => (t x && (m3 x && (m1 x ^^ m2 x))) ^^ ((t x ^^ true) && (m1 x ^^ ((m1 x ^^ true) && ((m2 x ^^ true) && m3 x)))))}`. Its cost is the numeral expression `(0 + 2 + 1) + ((0 + 0 + 1) + 5 + 1) + 1`, which is 11.

   Then
   `hd0 := D0t.mono subset_rfl (by rintro _ rfl; exact Set.mem_singleton_iff.mpr (funext fun x => hp0 (m1 x) (m2 x) (m3 x) (t x))) (by norm_num)`.
   The target functions agree up to beta-reduction. If `exact` stalls on beta, use
   `funext fun x => by simpa using hp0 (m1 x) (m2 x) (m3 x) (t x)`, or state
   `D0t` with an explicit type ascription first.

6. [s6] [ELEM] `hd1 : Synthesis gf2Interp S {fun x => (pick3 (m1 x) (m2 x) (m3 x) (t x)).getLsbD 1} 13`.

   - `F11 := sx (sa L1 L2) (sa L3 (sx L1 L2))`: `(m1 && m2) ^^ (m3 && (m1 ^^ m2))`, cost 4.
   - `F01 := sa (sx L1 LT) (sx (sx L2 L3) (sa L2 L3))`: `(m1 ^^ true) && ((m2 ^^ m3) ^^ (m2 && m3))`, cost 5.
   - `D1t := sx (sa Lt F11) (sa (sx Lt LT) F01)`, cost `(0 + 4 + 1) + ((0 + 0 + 1) + 5 + 1) + 1 = 13`.

   `hd1` follows from `D1t.mono` with `hp1`, exactly as in s5.

7. [s7] [ELEM] The four nontrivial output bits:

   - `B23 : Synthesis gf2Interp S {fun x => true ^^ (pick3 (m1 x) (m2 x) (m3 x) (t x)).getLsbD 0} 12 := sx LT hd0`
   - `B24 : ... {fun x => true ^^ (pick3 ...).getLsbD 1} 14 := sx LT hd1`
   - `B53 : ... {fun x => (C x).getLsbD 51 ^^ (pick3 ...).getLsbD 0} 12 := sx L51 hd0`
   - `B54 : ... {fun x => (C x).getLsbD 52 ^^ (pick3 ...).getLsbD 1} 14 := sx L52 hd1`

   Each cost is `0 + k + 1` with `k = 11` or `13`. Use the ascribed type, or `.mono subset_rfl subset_rfl (by norm_num)`. Then
   `H4 := ((B23.union B24).union B53).union B54`, with target `(({b23} ∪ {b24}) ∪ {b53}) ∪ {b54}` and cost `12 + 14 + 12 + 14 = 52`.
   `H := (Synthesis.of_subset (I := gf2Interp) hC).union H4`, with target `wordBits C ∪ ((({b23} ∪ {b24}) ∪ {b53}) ∪ {b54})` and cost `0 + 52`.

8. [s8] [ELEM] Target inclusion and conclusion: `wordBits (fun x => candidate (C x) (P x)) ⊆ wordBits C ∪ ((({b23} ∪ {b24}) ∪ {b53}) ∪ {b54})`, hence `exact H.mono subset_rfl htgt (by norm_num)` (52 ≤ 80).

   `rintro _ ⟨⟨i, hi⟩, rfl⟩`. The element is `fun x => (candidate (C x) (P x)).getLsbD i`. Then
   `simp only [Set.mem_union, Set.mem_singleton_iff]`, or pick the `Or` path by hand. Split on
   `i` as in s2:
   - `i < 23`: left disjunct, witness `⟨⟨i, by omega⟩, funext fun x => ?_⟩`. The goal is `(C x).getLsbD i = (candidate (C x) (P x)).getLsbD i`. Close with `rw [hcb _ _ i hi]; simp [h23]`.
   - `i = 23`: `subst`. Equality with `b23`, via `funext fun x => by rw [hcb _ _ 23 (by norm_num)]; simp`. Note `hcb` gives `true ^^ (P x).getLsbD 0` at 23.
   - `i = 24`: equality with `b24`, the same way.
   - `i = 53`: equality with `b53`. `hcb` gives `(C x).getLsbD 51 ^^ (P x).getLsbD 0`.
   - `i = 54`: equality with `b54`.
   - Otherwise (`25 ≤ i < 53` or `55 ≤ i < 59`): left disjunct, witness `⟨⟨i - 2, by omega⟩, funext fun x => by rw [hcb _ _ i hi]; simp [h23, h23', h24', h53', h54']⟩`, where `h23' : i ≠ 23` etc. `hcb` gives `(C x).getLsbD (i - 2)`.

   For the `wordBits C` witness the required equation is `(fun x => (C x).getLsbD j) = (that element)`,
   because `Set.range` membership is `∃ j, f j = y`. Hence the orientation above.

## 4. Supporting Evidence & Positive Test Cases

Script: `scratch/check.py`.

**candidate bit formula (s2).** It was compared against a direct integer model of `cosetRep`
(`lo23 | 3<<23 | (c>>23)<<25`, masked to 59 bits) XOR `v0Target` (`d<<23 | d<<53`). The test
covered 20000 random `c`, plus `c = 0` and `c = 2^57-1`, every `δ ∈ {0,1,2,3}` and every
`i < 59`: **0 mismatches out of 4,720,472**. Spot values:
- `c = 0, δ = 0`: candidate `= 3<<23`. Bits 23 and 24 are 1 (`true ^^ 0`), bits 53 and 54 are 0 (`c[51] ^^ 0 = 0`).
- `c = 0, δ = 3`: candidate `= 3<<53`. Bits 23 and 24 are 0, bits 53 and 54 are 1.

**pick3 formulas (s4), all 16 rows.** `D0` and `D1` are the s4 right-hand sides:

| m1 m2 m3 t | pick3 | bit0 bit1 | D0 D1 |
|---|---|---|---|
| 0 0 0 0 | 0 | 0 0 | 0 0 |
| 0 0 0 1 | 0 | 0 0 | 0 0 |
| 0 0 1 0 | 3 | 1 1 | 1 1 |
| 0 0 1 1 | 0 | 0 0 | 0 0 |
| 0 1 0 0 | 2 | 0 1 | 0 1 |
| 0 1 0 1 | 0 | 0 0 | 0 0 |
| 0 1 1 0 | 2 | 0 1 | 0 1 |
| 0 1 1 1 | 3 | 1 1 | 1 1 |
| 1 0 0 0 | 1 | 1 0 | 1 0 |
| 1 0 0 1 | 0 | 0 0 | 0 0 |
| 1 0 1 0 | 1 | 1 0 | 1 0 |
| 1 0 1 1 | 3 | 1 1 | 1 1 |
| 1 1 0 0 | 1 | 1 0 | 1 0 |
| 1 1 0 1 | 2 | 0 1 | 0 1 |
| 1 1 1 0 | 1 | 1 0 | 1 0 |
| 1 1 1 1 | 2 | 0 1 | 0 1 |

All 16 rows agree. The script models `pick3` by `pick`'s definition: filter `[1,2,3]`, append
`[0]`, then `getD t.toNat 0`.

**Cost table.** Each `sx`/`sa` adds 1. Leaves cost 0.

| object | gates |
|---|---|
| F10 / F00 / D0 | 2 / 5 / 11 |
| F11 / F01 / D1 | 4 / 5 / 13 |
| b23, b53 (each recomputes D0) | 12, 12 |
| b24, b54 (each recomputes D1) | 14, 14 |
| C bits | 0 |
| total | 52 ≤ 80 |

**Lean name checks** (`scratch/probe.lean`, `#check` only). These exist with the shapes used:
`Synthesis.binary`, `Synthesis.of_mem`, `Synthesis.of_subset`, `Synthesis.union`,
`Synthesis.mono`, `Synthesis.trans`, `Synthesis.comp`, `BitVec.getLsbD_xor`, `BitVec.getLsbD_or`,
`BitVec.getLsbD_shiftLeft` (`decide (i < m) && !decide (i < n) && x.getLsbD (i - n)`),
`BitVec.getLsbD_ushiftRight`, `BitVec.getLsbD_setWidth`, `BitVec.getLsbD_ofNat`,
`BitVec.getLsbD_of_ge (x) (i) : w ≤ i → x.getLsbD i = false`, `Set.mem_insert_iff`,
`Set.mem_union`, `candidate`, `cosetRep`, `v0Target`, `pick`. These are unknown:
`synthesis_xor`, `synthesis_and`, `synthesis_mux` and `synthesis_const` (module-private in
`Unranker.lean`, hence s3), and `BitVec.getLsbD_ge`.

Web/literature search: not applicable. The content is a hand-designed 2-bit mux and a BitVec bit
formula, with no named theorem to look up.

## 5. Adversarial Refutation & Falsification Attempts

- **Is the target false?** No. An explicit 52-gate construction exists and every semantic identity it uses was checked exhaustively (pick3) or on millions of samples (candidate).
- **`n = 0`** (no inputs): every function is constant and nothing in the argument uses `n`. The sets and `Synthesis` statements are uniform in `n`.
- **Coincident functions** (for example `m1 = m2`, `t = m1`, or `m3 = fun _ => true`): sets may collapse, but every step only uses memberships and pointwise identities, which still hold. `Synthesis` targets as sets are insensitive to duplicates.
- **Off-by-one in the `candidate` bits.** The candidates were bit 52 vs 53 and `c[i-2]` vs `c[i-25]`. `v0Target` uses `<<< 53`, so its bits are 53 and 54. Those positions in `cosetRep` come from the last term: bit 53 is `c[23 + 28] = c[51]` and bit 54 is `c[52]`. Confirmed numerically (0 mismatches). Reading `c[53]` here instead would be wrong, and the script would catch it.
- **`δ` bits beyond width 2.** `v0Target` at `25 ≤ i < 53` reads `δ.getLsbD (i - 23)` with `i - 23 ∈ [2, 30)`. That is `false` only because `δ : BitVec 2`, and `BitVec.getLsbD_of_ge` supplies exactly this. At `55 ≤ i < 59` both reads (`i - 23 ≥ 32`, `i - 53 ≥ 2`) are out of range. No setWidth truncation subtleties arise: `i - 23 < 59` always holds.
- **`t = true` with a single match.** This is the fallback case: `filter ++ [0] = [δ, 0]` and `getD 1` gives 0. With no match the list is `[0]` and `getD 1 0 = 0` is the default. Both are in the truth table (rows `1 0 0 1`, `0 0 0 1`, …).
- **`simpa` changing shapes in s3.** `Unranker.lean` proves the `of_mem` instance with this exact tactic. If `simp` rewrites something for arbitrary `f, g`, the s3 fallback uses `mono` with a pointwise proof.
- **Axioms.** No `bv_decide` and no `native_decide`. `decide` in s4 is kernel-checked. Nothing cites the `bv_decide`-proved project lemmas (`worldOf_candidate`, …), which the parent's findings forbid.

## 6. Freshness & Anti-Recycling Audit

This is the first attempt on this node: §5 and §6 of the context are empty and there is no
`findings.md` yet. There are no `[LEMMA]` children, so nothing is recycled and no sibling is
depended on. No step cites an unproved node. `hrep` is copied as a local `have` from the root's
kernel-checked proof text, not cited as a declaration.

## 7. Open Risks

- s4 `decide`: if kernel reduction of `pick` (`List.filter` with `BitVec 2` decidable equality) is unexpectedly slow, fall back to `cases` × 4 and `rfl`/`simp [pick3, pick]`. This is low risk; the root's `hpc` already does such case splits.
- s3/s5/s6: the exact syntactic form of synthesized targets (beta-redexes) can make `exact` fail where `funext … simpa` succeeds. This affects only tactic choice, not the mathematics.
- s2 (b)/(c): `simp` might leave `decide`/`Nat.testBit` residue on concrete indices. In that case add `show` facts or use `decide` on the concrete `Nat.testBit 3 k` values, as the root's `hrep` does.
