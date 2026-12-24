# Blueprint: synth_lo3
Revision: 1

## 1. Statement

```lean
theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 12600
```

(`wordBits`, `constBits`, `shiftSum`, `shiftSumCost` are the scaffold definitions of the root
`high59Unranker_1_0_v0`; `mix64`, `kMix1`, `kMix2` are `@[expose]` in `Reference.lean`;
`v0World δ = (δ.setWidth 64 <<< 28) ||| (δ.setWidth 64 <<< 58)` is `@[expose]` in `TwoOfFour.lean`.)

In words: given the 64 bit functions of a word `x₀ = X0 x` and the two constants, the
192 bit functions of `mix64 (x₀ ^^^ v0World δ)` for `δ = 1, 2, 3` can be computed with at most
12600 extra XOR/AND/const gates. No difference from the formal signature.

Calibration. An engineering lemma, comparable to a small verified-hardware exercise: no deep
idea, but three plain `mix64` evaluations cost 3·7305 = 21915 > 12600 gates, so the three
evaluations **must share** their two 64-bit constant multiplications. The proof separates
cleanly into (a) one generic gadget already in the graph (`synth_xorWord`), one generic gadget
from the parent plan (`synth_mulConst`), (b) one per-member sub-circuit with no algebra
(`synth_lo1`), and (c) three pure `BitVec` identities with no circuits (`mul_append_split`,
`xorShr30_v0World_split`, `xorShr27_append_split`). That is six separable claims, which is
the right size: each is either bookkeeping of 4–7 gadget applications, a `toNat` computation,
or a 64-case bit identity.

## 2. Strategy

**V₀-differential sharing via a split multiplication.** `v0World δ` flips world bits
28, 29, 58, 59. In `a = y ^^^ (y >>> 30)` (with `y = x₀ ^^^ v0World δ`) the flips at 28, 29
cancel against the shifted copies of 58, 59, so `a = aHi δ ++ a0[0..58)` where only the top six
bits `aHi δ = a0[58..64) ^^^ δ` depend on `δ` (`a0 = x₀ ^^^ (x₀ >>> 30)`). The key algebraic
fact (`mul_append_split`) is that multiplying `H ++ Lo` by a constant `K` equals the shared
product `P = (0 ++ Lo) * K` with only its top `m` bits corrected by the *small* product
`H * (K mod 2^m)`: `(H ++ Lo) * K = (P[s..s+m) + H * K.setWidth m) ++ P[0..s)`. Applying this
twice (once per `mix64` multiplication, with `m = 6` and `m = 33`) leaves two shared 64-bit
products (3664 + 3449 gates) plus, per `δ`, a 6-bit and a 33-bit product and two small adders
(1225 gates). Total 10916 ≤ 12600 (the stated bounds sum to 11141). Source of the sharing
design: the root blueprint `nodes/high59Unranker_1_0_v0/scratch/blueprint.md` step s12 (from the
user's `task_v0.md`, Stage 2); this revision **simplifies** it: instead of masks
(`&&& m58`, `&&& mC`) and an extra zero-padded `z δ`, every intermediate word is an append,
and both corrections are one application of the single identity `mul_append_split`, so the
root's separate s9/s10 lemmas are not needed here. Costs are unchanged.

The difficulty is **distributed**: there is no `[CRUX]`. The circuit bookkeeping lives in
`synth_lo1` and in this node's assembly; the only arithmetic content is `mul_append_split`;
the two bit identities are mechanical 64-case checks.

## 3. Proof

Notation (all words are functions of the circuit input `x : Fin n → Bool`; write `S0 :=
wordBits X0 ∪ constBits n`). Lean precedences (checked): `<<<`/`>>>` 75, `*` 70, `+`/`-`/`++` 65
(left-assoc), `^^^` 58, `|||` 55; so the parentheses below are needed exactly where written.

| name | definition (pointwise in `x`) | type |
|---|---|---|
| `A0` | `X0 x ^^^ (X0 x >>> 30)` | `u64` |
| `M1` | `0#6 ++ (A0 x).extractLsb' 0 58` | `u64` (= `BitVec (6+58)`) |
| `BLow` | `M1 x * kMix1` | `u64` |
| `CB` | `BLow x ^^^ (BLow x >>> 27)` | `u64` |
| `M2` | `0#33 ++ (CB x).extractLsb' 0 31` | `u64` (= `BitVec (33+31)`) |
| `P2` | `M2 x * kMix2` | `u64` |

1. [s1] [LEMMA] synth_xorWord : bitwise XOR of two words costs one gate per bit.

```lean
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w
```
   **Existing node** (`synth_xorWord`, in progress; statement copied verbatim from
   `get_accessible_nodes`). This is a dependency edge, not a citation. Its own blueprint
   (`nodes/synth_xorWord/scratch/blueprint.md`) proves it by `Synthesis.family` over `Fin w`
   with one `Synthesis.binary … Gf2Op.xor` per bit.

2. [s2] [LEMMA] synth_mulConst : multiplication by a constant `K = P − Q`, with `P` and `Q` given as shift-sum chains, costs both chains plus one subtraction.

```lean
theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w)
```
   Statement verbatim from the root blueprint step s11 (so that `synth_hi3`, which needs the
   same gadget, lands on the same node). Proof sketch (from the root blueprint, re-checked):
   - (a) Algebra: `shiftSum X p₀ ps = X * shiftSum 1#w p₀ ps` by induction on `ps` with the
     `foldl` accumulator generalized, using `X <<< p = X * (1#w <<< p)`
     (`BitVec.shiftLeft_eq_mul_twoPow`) and left distributivity. Hence
     `shiftSum X p₀ ps - shiftSum X q₀ qs = X * (P − Q) = X * K` (`BitVec.mul_sub`, `hK`).
   - (b) Synthesis of one chain in `shiftSumCost w ps` gates, by induction on `ps`
     (accumulator generalized). The seed `X <<< p₀` is free: bit `i` is `false` for `i < p₀`
     and bit `i − p₀` of `X` otherwise. A step `acc ↦ acc + X <<< p` costs `5·(w − p)`:
     if `p ≥ w` the summand is `0` (free); otherwise the low `p` bits of the new accumulator
     are those of `acc`, and the high `w − p` bits are `acc.extractLsb' p (w−p) +
     X.setWidth (w−p)`, a `(w−p)`-bit ripple-carry adder (`synth_adc`, `cin = false`).
   - (c) Both chains (`Synthesis.union`), then one `w`-bit subtraction
     (`A − B = A + ~~~B + 1`: `w` NOT gates by XOR with `true`, then `synth_adc` with
     `cin = true`: `6w`).
   Its planner should take `synth_adc` (below, s5 of `synth_lo1`), the root's s8
   `synth_subWord` and s9 `getLsbD_add_setWidth_shiftLeft` as its own `[LEMMA]`s.

3. [s3] [LEMMA] synth_lo1 : one tested member's `mix64` output from the shared words `A0`, `BLow`, `P2` costs at most 1300 gates.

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
   (Elaboration of the target body checked by a `#check` probe.) No hypothesis on the words:
   this is a pure sub-circuit statement, true for any `A0`, `BLow`, `P2`, `δ`.

   Proof sketch. Write `S1 := wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n` and the
   step rule (as in the root proof)
   `step : Synthesis gf2Interp S1 S a → Synthesis gf2Interp S' T b → S' ⊆ S1 ∪ S → Synthesis gf2Interp S1 (S ∪ T) (a + b)`,
   `step h1 h2 hS := h1.comp (h2.mono hS subset_rfl le_rfl)`. Words (pointwise in `x`):

| step | word | definition | gadget | gates |
|---|---|---|---|---|
| e1 | `AH : BitVec 6` | `(A0 x).extractLsb' 58 6 ^^^ δ.setWidth 6` | `synth_xorConstWord` (A := `fun x => (A0 x).extractLsb' 58 6`, K := `δ.setWidth 6`) | 6 |
| e2 | `U : BitVec 6` | `AH x * kMix1.setWidth 6` | `synth_mulConst` (w=6, `p₀=0, ps=[], q₀=3, qs=[]`) | 0+0+36 |
| e3 | `BT : BitVec 6` | `(BLow x).extractLsb' 58 6 + U x` | `synth_adc` (cin := `fun _ => false`) | 30 |
| e4 | `CM : BitVec 6` | `(BLow x).extractLsb' 31 6 ^^^ BT x` | `synth_xorWord` | 6 |
| e5 | `WZ : BitVec 33` | `CT x * kMix2.setWidth 33`, `CT x := BT x ++ (BLow x).extractLsb' 37 21 ++ CM x` | `synth_mulConst` (w=33, `p₀=9, ps=[12,16,22,26,28,32], q₀=0, qs=[2,4,20,24]`) | 310+410+198 = 918 |
| e6 | `DT : BitVec 33` | `(P2 x).extractLsb' 31 33 + WZ x` | `synth_adc` (cin := `fun _ => false`) | 165 |
| e7 | `OUT : u64` | `D x ^^^ (D x >>> 31)`, `D x := DT x ++ (P2 x).extractLsb' 0 31` | `synth_xorWord` | 64 |

   Total `6 + 36 + 30 + 6 + 918 + 165 + 64 = 1225 ≤ 1300`. Exact costs:
   `shiftSumCost 6 [] = 0`; `shiftSumCost 33 [12,16,22,26,28,32] = 5·(21+17+11+7+5+1) = 310`,
   `shiftSumCost 33 [2,4,20,24] = 5·(31+29+13+9) = 410`, `+ 6·33 = 198`: `918`.
   The constant equations (closed `BitVec` computations; `decide`, fallback
   `BitVec.eq_of_toNat_eq` + `simp [shiftSum, kMix1, kMix2]`/`norm_num`; never `native_decide`):
   - hK3 : `shiftSum (1#6) 0 [] - shiftSum (1#6) 3 [] = kMix1.setWidth 6` (`1 − 8 ≡ 57 = 0x39 (mod 64)`, and `kMix1 mod 64 = 0x39`).
   - hK4 : `shiftSum (1#33) 9 [12,16,22,26,28,32] - shiftSum (1#33) 0 [2,4,20,24] = kMix2.setWidth 33` (`= 0x1133111eb`).

   Dependencies (take as `[LEMMA]` steps with these exact statements): `synth_xorWord` (s1
   above, existing node), `synth_xorConstWord` (existing node:
   `theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) : Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w`),
   `synth_mulConst` (s2 above), and `synth_adc` (root blueprint s6, verbatim):
```lean
theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w)
```
   (`synth_adc` proof, for its own node: induction on the prefix length `k ≤ w` producing the
   carries `c_0..c_k` and sum bits `0..k−1` in `5k` gates, using
   `BitVec.getLsbD_add_add_bool`, `BitVec.carry_zero`, `BitVec.carry_succ` and
   `atLeastTwo a b c = (a && b) ^^ ((a ^^ b) && c)`; see root blueprint s6.)

   Source inclusions of each step (all "every bit is a bit of an earlier word or a constant").
   Use two helpers:
   - `hwb : (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ S) → wordBits W ⊆ S`
     (`rintro _ ⟨i, rfl⟩; exact h i`).
   - `hbit : ∀ (W : (Fin n → Bool) → BitVec w) (j : ℕ), (fun x => (W x).getLsbD j) ∈ wordBits W ∪ constBits n`:
     if `j < w` it is `Or.inl ⟨⟨j, hj⟩, rfl⟩`; otherwise `funext` + `BitVec.getLsbD_of_ge`
     makes it `fun _ => false`, which is `Or.inr (Or.inl rfl)`.
   Then each bit function is rewritten by `funext x; simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, …]` into one of these:
   - e1: bit `j < 6` of `(A0 x).extractLsb' 58 6` is `(A0 x).getLsbD (58 + j)` (`58 + j < 64`).
   - e3: bit `j` of `(BLow x).extractLsb' 58 6` is `BLow` bit `58 + j`; `U` bits are targets of
     e2; `{fun _ => false} ⊆ constBits n` (`Or.inl rfl`).
   - e4: bit `j` of `(BLow x).extractLsb' 31 6` is `BLow` bit `31 + j`; `BT` from e3.
   - e5: bit `j < 33` of `CT x` (`getLsbD_append`, left-assoc `(BT ++ mid) ++ CM`):
     `j < 6` → `CM` bit `j`; `6 ≤ j < 27` → `BLow` bit `37 + (j − 6)`; `27 ≤ j < 33` →
     `BT` bit `j − 27`.
   - e6: bit `j < 33` of `(P2 x).extractLsb' 31 33` is `P2` bit `31 + j` (`< 64`).
   - e7: bit `j < 64` of `D x`: `j < 31` → `P2` bit `j`; else `DT` bit `j − 31`. Bit `j` of
     `D x >>> 31` is bit `31 + j` of `D x`: `DT` bit `j` if `31 + j < 64`, else `false`.
   - Target rewrite in e3/e6: `A + B + (BitVec.ofBool false).setWidth w = A + B` by
     `BitVec.ofBool_false`, `BitVec.setWidth_zero`, `BitVec.add_zero` (inclusion
     `rintro _ ⟨i, rfl⟩; exact ⟨i, by funext x; simp⟩`).
   - Final target: the statement's `wordBits fun x => let bTop := …; …; d ^^^ (d >>> 31)` is
     definitionally (zeta/beta) `wordBits OUT`; close with
     `(chain).mono subset_rfl (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩) (by norm_num [shiftSumCost])`
     (or `decide` for the numeric bound `… ≤ 1300`).

4. [s4] [LEMMA] mul_append_split : multiplying `H ++ Lo` by `K` is the shared product of `0 ++ Lo` with its top `m` bits corrected by `H * (K mod 2^m)`.

```lean
theorem mul_append_split {m s : ℕ} (H : BitVec m) (Lo : BitVec s) (K : BitVec (m + s)) :
    (H ++ Lo) * K =
      (((0#m ++ Lo) * K).extractLsb' s m + H * K.setWidth m) ++ ((0#m ++ Lo) * K).extractLsb' 0 s
```
   (Elaboration checked by `#check`.) Proof by `BitVec.eq_of_toNat_eq`. Write
   `h = H.toNat < 2^m`, `l = Lo.toNat < 2^s`, `k = K.toNat`.
   - Normal form (`BitVec.toNat_mul`, `toNat_append`, `toNat_add`, `extractLsb'_toNat`,
     `toNat_setWidth`, `toNat_zero`, `Nat.shiftRight_eq_div_pow`, `Nat.zero_shiftLeft`,
     `Nat.zero_or`; and `a <<< s ||| b = a * 2^s + b` for `b < 2^s` by
     `← Nat.shiftLeft_add_eq_or_of_lt` and `Nat.shiftLeft_eq`; the bounds are `Lo.isLt` on the
     left and `Nat.mod_lt _ (Nat.two_pow_pos s)` on the right). With `P := (l * k) % 2^(m+s)`
     (the `toNat` of `(0#m ++ Lo) * K`, since `(0#m ++ Lo).toNat = l`), the goal becomes
     `((h * 2^s + l) * k) % 2^(m+s) = ((P / 2^s % 2^m + h * (k % 2^m) % 2^m) % 2^m) * 2^s + P % 2^s`.
   - Let `q := l*k / 2^s`, `r := l*k % 2^s`, so `l*k = 2^s * q + r` (`Nat.div_add_mod`),
     `r < 2^s`.
     - (a) `P % 2^s = r`: `Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : s ≤ m + s))`.
     - (b) `P / 2^s = q % 2^m`: rewrite `2^(m+s) = 2^s * 2^m` (`Nat.pow_add`, `Nat.mul_comm`),
       then `Nat.mod_mul_right_div_self (l*k) (2^s) (2^m)`.
     - (c) `(q % 2^m + h*(k % 2^m) % 2^m) % 2^m = (q + h*k) % 2^m`: `Nat.mul_mod`, `Nat.mod_mod`,
       `Nat.add_mod` (both sides reduce to `(q % 2^m + (h % 2^m)*(k % 2^m) % 2^m) % 2^m`).
     - (d) `(h * 2^s + l) * k = (q + h*k) * 2^s + r`: expand, substitute `l*k = 2^s*q + r`,
       `ring`.
     - (e) `((q + h*k) * 2^s + r) % (2^s * 2^m) = r + 2^s * ((q + h*k) % 2^m)`: `Nat.mod_mul`
       (`x % (a*b) = x % a + a * (x / a % b)`) with `x % 2^s = r`
       (`Nat.add_mul_mod_self_right` after commuting, `Nat.mod_eq_of_lt`) and
       `x / 2^s = q + h*k` (`Nat.add_mul_div_right`, `Nat.div_eq_of_lt` for `r / 2^s = 0`).
     - Combine (a)–(e); commute the product.
   Degenerate widths: `m = 0` or `s = 0` are covered by the same `Nat` argument
   (`2^0 = 1`); Section 4 tests widths 0..11.

5. [s5] [LEMMA] xorShr30_v0World_split : the first xorshift of `x₀ ^^^ v0World δ` differs from that of `x₀` only in its top six bits, by `δ`.

```lean
theorem xorShr30_v0World_split (x0 : u64) (δ : BitVec 2) :
    ((x0 ^^^ v0World δ) ^^^ ((x0 ^^^ v0World δ) >>> 30) : u64) =
      ((x0 ^^^ (x0 >>> 30)).extractLsb' 58 6 ^^^ δ.setWidth 6) ++
        (x0 ^^^ (x0 >>> 30)).extractLsb' 0 58
```
   Bitwise (`BitVec.eq_of_getLsbD_eq`, `i < 64`; no `bv_decide`, see Section 7). Let
   `v := v0World δ`; for `j < 64`, `v[j] = δ[j−28]` if `28 ≤ j` (first summand) or
   `δ[j−58]` if `58 ≤ j`, where `δ[k] = false` for `k ≥ 2` (`BitVec.getLsbD_of_ge`). So
   `v[28] = v[58] = δ₀`, `v[29] = v[59] = δ₁`, all other `v[j] = false`, and `v[j] = false`
   for `j ≥ 64`.
   - LHS bit `i` = `x0[i] ^ v[i] ^ x0[30+i] ^ v[30+i]` (`getLsbD_xor`, `getLsbD_ushiftRight`;
     indices `≥ 64` read `false`).
   - RHS bit `i` (`getLsbD_append`, `getLsbD_extractLsb'`, `getLsbD_setWidth`): for `i < 58`,
     `x0[i] ^ x0[30+i]`; for `58 ≤ i < 64`, `x0[i] ^ x0[30+i] ^ δ[i−58]`.
   - So it suffices that `v[i] ^ v[30+i]` is `false` for `i < 58` and `δ[i−58]` for `i ≥ 58`:
     - `i = 28`: `δ₀ ^ v[58] = δ₀ ^ δ₀ = false`; `i = 29`: `δ₁ ^ δ₁ = false`.
     - `i < 58`, `i ∉ {28, 29}`: `v[i] = false`, and `30 + i ∈ {58, 59}` only for
       `i ∈ {28, 29}`, so `v[30+i] = false`.
     - `58 ≤ i < 64`: `v[i] = δ[i−58]` (the first summand reads `δ[i−28]`, `i − 28 ≥ 30`, so
       `false`), and `30 + i ≥ 88`, so `v[30+i] = false`.
   Lean route: unfold `v0World`; `simp only [getLsbD_xor, getLsbD_or, getLsbD_shiftLeft,
   getLsbD_setWidth, getLsbD_ushiftRight, getLsbD_append, getLsbD_extractLsb']`; then either
   `interval_cases i` or the root-style range split `by_cases h28 : i < 28` … with `omega`
   side facts (the root's `hcand` proof is a worked example of exactly this shape), finishing
   each case with `simp [BitVec.getLsbD_of_ge]` and, for leftover Bool goals such as
   `(a ^^ d ^^ (b ^^ d)) = (a ^^ b)`, `generalize … = a; cases a <;> cases d <;> rfl` (or
   first split `δ` into its four values with
   `have : ∀ δ : BitVec 2, δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 := by decide`).

6. [s6] [LEMMA] xorShr27_append_split : the second xorshift of a word whose top six bits were replaced is the shared xorshift on bits 0..30 and a cheap 33-bit word above.

```lean
theorem xorShr27_append_split (bTop : BitVec 6) (bLow : u64) :
    (((bTop ++ bLow.extractLsb' 0 58) ^^^ ((bTop ++ bLow.extractLsb' 0 58) >>> 27)) : u64) =
      (bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)) ++
        (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31
```
   Bitwise, `i < 64`. With `b := bTop ++ bLow.extractLsb' 0 58`, `b[j] = bLow[j]` for
   `j < 58`, `bTop[j − 58]` for `58 ≤ j < 64`, `false` for `j ≥ 64`. LHS bit `i` =
   `b[i] ^ b[27 + i]`. RHS bit `i`: for `i < 31`, `bLow[i] ^ bLow[27+i]`; for
   `k := i − 31 < 33`, the 33-bit word `(bTop ++ mid21) ++ cMid` at `k`: `k < 6` →
   `bLow[31+k] ^ bTop[k]`; `6 ≤ k < 27` → `bLow[37 + (k−6)] = bLow[i]`; `27 ≤ k` →
   `bTop[k − 27] = bTop[i − 58]`.
   - `i < 31`: `27 + i < 58`, so LHS = `bLow[i] ^ bLow[27+i]` ✓.
   - `31 ≤ i < 37`: `27 + i ∈ [58, 64)`, LHS = `bLow[i] ^ bTop[i − 31]` = RHS ✓.
   - `37 ≤ i < 58`: `27 + i ≥ 64`, LHS = `bLow[i]` = RHS ✓.
   - `58 ≤ i < 64`: LHS = `bTop[i − 58] ^ false` = RHS ✓.
   Same Lean route as s5 (four `by_cases` ranges with `omega` index facts, or
   `interval_cases i`), no `δ`.

7. [s7] [ELEM] The sharing identity `hC6`, proved inline from s4, s5, s6:

```lean
have hC6 : ∀ (x0 : u64) (δ : BitVec 2),
    mix64 (x0 ^^^ v0World δ) =
      (let a0 : u64 := x0 ^^^ (x0 >>> 30)
       let bLow : u64 := (0#6 ++ a0.extractLsb' 0 58) * kMix1
       let P2 : u64 := (0#33 ++ (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31) * kMix2
       let bTop : BitVec 6 :=
         bLow.extractLsb' 58 6 + (a0.extractLsb' 58 6 ^^^ δ.setWidth 6) * kMix1.setWidth 6
       let cTop : BitVec 33 :=
         bTop ++ bLow.extractLsb' 37 21 ++ (bLow.extractLsb' 31 6 ^^^ bTop)
       let d : u64 := (P2.extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ P2.extractLsb' 0 31
       d ^^^ (d >>> 31))
```
   (Elaboration checked.) Proof: `intro x0 δ`, then name `a0`, `aHi := a0.extractLsb' 58 6 ^^^ δ.setWidth 6`,
   `aLo := a0.extractLsb' 0 58`, `bLow`, `bTop`, `cTop`, `cLo := (bLow ^^^ (bLow >>> 27)).extractLsb' 0 31`
   and state the four facts **at type `u64` with ascriptions**, so that they match the
   unfolded `mix64` syntactically:
   - `h1 : (x0 ^^^ v0World δ) ^^^ ((x0 ^^^ v0World δ) >>> 30) = (aHi ++ aLo : u64)` — `xorShr30_v0World_split x0 δ`.
   - `h2 : ((aHi ++ aLo : u64) * kMix1 : u64) = (bTop ++ bLow.extractLsb' 0 58 : u64)` — `mul_append_split aHi aLo kMix1` (accepted by `exact`: `BitVec (6+58)` and `BitVec 64` are defeq, and the right side is literally `bTop ++ P.extractLsb' 0 58` with `P = (0#6 ++ aLo) * kMix1 = bLow`).
   - `h3 : ((bTop ++ bLow.extractLsb' 0 58 : u64) ^^^ ((bTop ++ bLow.extractLsb' 0 58 : u64) >>> 27)) = (cTop ++ cLo : u64)` — `xorShr27_append_split bTop bLow`.
   - `h4 : ((cTop ++ cLo : u64) * kMix2 : u64) = ((P2.extractLsb' 31 33 + cTop * kMix2.setWidth 33) ++ P2.extractLsb' 0 31 : u64)` — `mul_append_split cTop cLo kMix2` (here `P2 = (0#33 ++ cLo) * kMix2` literally).
   Then `show` / `simp only [mix64]` unfolds `mix64 y` to
   `((((y ^^^ y >>> 30) * kMix1) ^^^ ((y ^^^ y >>> 30) * kMix1) >>> 27) * kMix2) ^^^ (…) >>> 31`
   and `rw [h1, h2, h3, h4]` (each rewrites every occurrence) closes the goal up to the
   `let`s on the right (`rfl`/`simp only []` zeta). If `rw` balks at the width defeq, use
   `calc` with `congrArg (fun t => …) h1` etc., or prove the whole thing as
   `by simp only [mix64]; rw [h1]; erw [h2, h3, h4]`. Every step is a rewrite with a proved
   equation; no new mathematics.

8. [s8] [ELEM] Assembly of `synth_lo3`.

   Step rule `step` as in s3 but with `S0`. Chain (`Synthesis.comp`-based, every earlier wire
   kept):
   - c1: `A0` by `synth_xorWord X0 (fun x => X0 x >>> 30)`, 64 gates. Sources:
     `wordBits X0 ⊆ S0`; bit `j` of `X0 x >>> 30` is `X0` bit `30 + j` (`getLsbD_ushiftRight`),
     a source bit if `30 + j < 64` and `fun _ => false ∈ constBits n` otherwise (helper
     `hbit`).
   - c2: `BLow` by `synth_mulConst M1 kMix1 0 [11,16,18,24,29,32,43,46] 3 [6,9,13,21,26,34,36,39,51,53,55,62] hK1`,
     3664 gates. Sources: bit `j` of `M1 x = 0#6 ++ (A0 x).extractLsb' 0 58` is `A0` bit `j`
     for `j < 58` and `false` for `58 ≤ j < 64`.
   - c3: `CB` by `synth_xorWord BLow (fun x => BLow x >>> 27)`, 64 gates (sources as c1).
   - c4: `P2` by `synth_mulConst M2 kMix2 9 [12,16,22,26,28,41,43,46,52,56,58,60,63] 0 [2,4,20,24,32,34,38,54] hK2`,
     3449 gates. Sources: bit `j` of `M2 x` is `CB` bit `j` for `j < 31`, else `false`.
   - c5, c6, c7: `synth_lo1 A0 BLow P2 δ` for `δ = 1, 2, 3` (pass `A0`, `BLow`, `P2` as the
     lambdas of the notation table), 1300 gates each. Sources
     `wordBits A0 ∪ wordBits BLow ∪ wordBits P2 ∪ constBits n ⊆ S0 ∪ (accumulated targets)`
     (pure `Set.mem_union` bookkeeping, as in the root's `c5`–`c10`).
   - Final: `c7.mono subset_rfl htarget hcost`, where
     - `hcost : 64 + (shiftSumCost 64 [...] + shiftSumCost 64 [...] + 6*64) + 64 + (…) + 1300 + 1300 + 1300 ≤ 12600`
       by `norm_num [shiftSumCost]` or `decide` (the value is 11141);
     - `htarget`: each `wordBits (fun x => mix64 (X0 x ^^^ v0World δ))` is contained in the
       `synth_lo1` target for `δ`: `rintro _ ⟨i, rfl⟩; exact Or.inr ⟨i, funext fun x => (congrArg (fun v : u64 => v.getLsbD i) (hC6 (X0 x) δ)).symm⟩`
       (the `exact` is up to beta/zeta defeq between `hC6`'s `let`s and the instantiated
       `synth_lo1` body), combined with `Set.union_subset` and the right union injections.
   - Constant equations (closed `BitVec` computations, `decide`; fallback
     `BitVec.eq_of_toNat_eq` + `simp [shiftSum, kMix1, kMix2]`; **not** `native_decide`):
     - hK1 : `shiftSum (1#64) 0 [11,16,18,24,29,32,43,46] - shiftSum (1#64) 3 [6,9,13,21,26,34,36,39,51,53,55,62] = kMix1`
     - hK2 : `shiftSum (1#64) 9 [12,16,22,26,28,41,43,46,52,56,58,60,63] - shiftSum (1#64) 0 [2,4,20,24,32,34,38,54] = kMix2`

   Total `64 + 3664 + 64 + 3449 + 3·1300 = 11141 ≤ 12600`.

## 4. Supporting Evidence & Positive Test Cases

`scratch/check_lo3.py` (output reproduced):

```
failures out of 100000 : {'C6': 0, 'C7': 0, 'C8': 0, 'C9': 0}
kMix1/64: K=0xbf58476d1ce4e5b9 chain=0xbf58476d1ce4e5b9 ok=True cost=3664
kMix2/64: K=0x94d049bb133111eb chain=0x94d049bb133111eb ok=True cost=3449
kMix2/33: K=0x1133111eb chain=0x1133111eb ok=True cost=918
kMix1/6: K=0x39 chain=0x39 ok=True cost=36
per-delta 1225 shared 7241 total 10916 with per-delta bound 1300: 11141
```
- C6 = `hC6` (s7): `mix64 (x0 ^^^ v0World δ)` equals the shared formula on 100,000 samples,
  all `δ ∈ {0,1,2,3}` (so `synth_lo1` and `hC6` hold for every `δ`, not only 1..3), the first
  64 samples being edge words `0`, `2^64−1`, `2^63`, `2^58`, `2^28+2^29`, `3·2^58` xor small
  values.
- C7 = `mul_append_split` (s4): random widths `m, s ∈ [0, 11]` (including `m = 0`, `s = 0`),
  random `H, Lo, K`: 100,000/100,000.
- C8 = s5, C9 = s6: independent random `x0, δ` resp. `bTop, bLow`: 100,000/100,000 each.
- NAF chains and gadget costs: all four `hK` equations hold exactly; costs 3664, 3449, 918, 36.

**Worked small case of `mul_append_split`** (`m = 2`, `s = 3`, `H = 10₂ = 2`, `Lo = 101₂ = 5`,
`K = 10111₂ = 23`, width 5). LHS: `(2·8 + 5)·23 = 483 ≡ 483 − 15·32 = 3 (mod 32)`.
RHS: `P = 5·23 mod 32 = 115 mod 32 = 19 = 10011₂`; `P[3..5) = 10₂ = 2`; `K mod 4 = 3`;
`H·3 mod 4 = 6 mod 4 = 2`; top `= (2 + 2) mod 4 = 0`; low `= P mod 8 = 3`; RHS `= 0·8 + 3 = 3` ✓.

**Worked bit case of s5** (`δ = 3`, `x0 = 0`): `v0World 3` has bits 28, 29, 58, 59 set;
`y ^^^ (y >>> 30)` has bits 28, 29 (from `y`) xor bits 28, 29 (from `y>>>30`, i.e. `y[58..59]`)
= cancelled, and bits 58, 59 = `δ` placed at 58: `3 << 58`. RHS: `a0 = 0`, `aHi = 0 ^^^ 3 = 3`,
`3 ++ 0 = 3 << 58` ✓.

**Lean shapes confirmed by `#check` (`scratch/probe.lean`).** `BitVec.toNat_append`,
`getLsbD_append`, `extractLsb'_toNat`, `getLsbD_extractLsb'`, `getLsbD_ushiftRight`,
`getLsbD_of_ge`, `getLsbD_setWidth`, `getLsbD_shiftLeft`, `getLsbD_or`, `getLsbD_xor`,
`toNat_mul`, `toNat_add`, `toNat_setWidth`, `eq_of_toNat_eq`, `eq_of_getLsbD_eq`,
`setWidth_mul`, `ofBool_false`, `setWidth_zero`, `add_zero`, `toNat_zero`, `toNat_shiftLeft`,
`isLt`; `Nat.shiftLeft_add_eq_or_of_lt`, `Nat.shiftLeft_eq`, `Nat.mod_mul_right_div_self`,
`Nat.add_mul_div_right`, `Nat.add_mul_mod_self_right`, `Nat.mul_mod`, `Nat.add_mod`,
`Nat.mod_mul`, `Nat.pow_add`, `Nat.div_add_mod`, `Nat.mod_mod_of_dvd`, `Nat.pow_dvd_pow`,
`Nat.div_eq_of_lt`, `Nat.two_pow_pos`, `Nat.mod_lt`. The statements of s4, s5, s6, s7's
`hC6` and the `synth_lo1` target body all elaborate, including the `BitVec (6+58)` /
`BitVec 64` and `BitVec (33+31)` / `BitVec 64` identifications. All new names
(`mul_append_split`, `xorShr30_v0World_split`, `xorShr27_append_split`, `synth_lo1`,
`synth_adc`, `synth_mulConst`) are currently free (`Unknown identifier`). Not found:
`BitVec.getLsbD_ge`, `BitVec.zero_append` (use `getLsbD_of_ge`; `0#m ++ Lo` is handled through
`toNat_append` + `toNat_zero`).

## 5. Adversarial Refutation & Falsification Attempts

- **`δ = 0`** (`pick` never tests it, but `synth_lo1`/`hC6` are stated for all `δ`): C6 holds
  for `δ = 0` too (included in the 100,000 samples); with `δ = 0`, `aHi = a0[58..64)` and the
  formula is just the shared evaluation of `mix64 x0`.
- **Unpinned bits.** Unlike `synth_hi3`, nothing here needs `x0[28..29] = 0`: the samples use
  unconstrained `x0`, including `x0` with bits 28, 29 set. No hypothesis is missing.
- **Wrong split point.** If the first split used 59 low bits (`aHi : BitVec 5`), bit 58 of `a`
  would differ between members and the low product would not be shared; s5 is exact only
  at 58 (`v[58]` is flipped, `v[57]` never is). If the second split used `cLo` of 32 bits,
  bit 31 of `c` contains `bTop[0]` (31 + 27 = 58), so `cLo` would depend on `δ`; 31 is the
  largest correct split. Both checked by the bit analysis in s5/s6.
- **`mul_append_split` with the multiplier not reduced.** Replacing `K.setWidth m` by `K` is
  ill-typed; replacing `H * K.setWidth m` by `(H.setWidth (m+s) * K).extractLsb' 0 m` is
  equivalent (`setWidth_mul`) but not what is stated; the stated form is tested at widths
  0..11 including `m = 0` (correction word of width 0) and `s = 0` (`P` = whole product).
- **Widths of appends.** `bTop ++ mid21 ++ cMid` is `BitVec (6 + 21 + 6) = BitVec 33` and
  `(dTop : BitVec 33) ++ (lo : BitVec 31)` is `BitVec 64`; the probe elaborated these
  ascriptions.
- **Free operations are free.** Extracts, appends with zero words, and shifts only select
  existing bit functions or the constant `false`; this is what the `hbit` helper certifies.
  `true` is never needed here (no NOT gates in this node; the subtraction inside
  `synth_mulConst` takes `true` from `constBits n`, which is in its sources).
- **Budget.** Sum of bounds 11141 vs 12600; even if `synth_lo1` had to be stated at its exact
  1225 the total is 10916. A no-sharing design costs 21915 (refuted as a route).
- **Axiom trap.** `bv_decide` that reaches its SAT stage emits `_native` axioms that
  `state_manager_bin submit` rejects (root findings), and so does `native_decide`. Every step
  here has a non-`bv_decide` proof route (s4 `toNat`, s5/s6 bitwise case splits, constants by
  `decide`).

## 6. Freshness & Anti-Recycling Audit

First decomposition of this node (§5: 0 attempts; §6, §9 empty; no `findings.md` existed for
this node or any sibling except the root's, which I read). No subgoal recycles a failed or
retired subgoal.

Dependencies on unproved nodes, taken as `[LEMMA]` steps (edges, not citations):
- s1 `synth_xorWord` — existing sibling node, statement copied verbatim from
  `get_accessible_nodes`.
- `synth_xorConstWord` — existing sibling node; needed only by s3 `synth_lo1`, statement
  copied verbatim into s3's sketch for that node's planner.
- s2 `synth_mulConst` and `synth_adc` (inside s3) — no node yet; statements verbatim from the
  root blueprint s11/s6, so that `synth_hi3` (which needs the same gadgets) shares the nodes.
New, fresh lemmas: s3 `synth_lo1`, s4 `mul_append_split`, s5 `xorShr30_v0World_split`,
s6 `xorShr27_append_split`. No step cites an unproved node; s7 and s8 use only s1–s6 and
Cslib's `Synthesis.comp`/`mono`/`of_subset`.

Massive-simplification evidence per child:
- s3: one member's sub-circuit, 7 gadget applications, no algebra, no `mix64` (vs. the
  goal's 3 members + shared stage + the sharing identity).
- s4: a single `Nat` modular identity in 3 variables; no circuits, no constants.
- s5, s6: multiplication-free bit identities, decidable per bit index (64 cases each).
- s2: generic gadget, independent of `mix64` entirely (and shared with `synth_hi3`).

## 7. Open Risks

- **s7 rewriting across `BitVec (6+58)` vs `BitVec 64`.** `rw` matches up to reducible defeq;
  the Nat literal `6+58 = 64` is usually accepted, but if not, the plan states `h1`–`h4` with
  `u64` ascriptions (proved by `exact` of the generic lemma, which is checked up to full
  defeq), so the rewrite targets are syntactically identical to the unfolded `mix64`.
- **`decide` on 64-bit `hK1`, `hK2`.** Kernel evaluation of `List.foldl` with `BitVec`
  shifts/adds should be fast (GMP `Nat`). Fallback: `BitVec.eq_of_toNat_eq` and
  `simp [shiftSum, kMix1, kMix2]` / `norm_num`. Never `native_decide` (axiom).
- **s5/s6 case splits.** 64 bit positions, each a short `simp`; if `interval_cases` is slow,
  use the four/seven-range `by_cases` split with `omega` side facts as in the root's `hcand`.
- **Set bookkeeping in s3/s8** is long but uniform (`hbit`, `hwb`, `Set.mem_union`). The
  only subtle inclusion is the final target one in s8, handled by `exact` up to beta/zeta.
- **`synth_mulConst` itself** (s2) is the largest gadget; its correctness and cost were
  checked numerically by the root planner (5 instances, 2000 random `X` each) and here (the
  four instances used). Its own decomposition (needs `synth_adc`, `synth_subWord`, and the
  root's s9) is that node's planner's job.
