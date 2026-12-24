# Blueprint: synth_hi3
Revision: 1

## 1. Statement

```lean
theorem synth_hi3 {n : ℕ} (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 ((X0 x ^^^ v0World 1) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 2) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 3) + kGolden))) 21900
```

In words: starting from the 64 bit functions of a word `x0 = X0 x` (whose bits 28 and 29 are
always zero) plus the two constants, the 3·64 bit functions of `mix64 ((x0 ^^^ v0World δ) + kGolden)`
for `δ = 1, 2, 3` can be built with at most 21900 further XOR/AND/const gates. No difference
from the formal signature.

Calibration. This is a bounded circuit-construction lemma, the parent's `[CRUX]` (s13). The
naive construction (three independent `mix64 (y + kGolden)`) costs about 23,067 gates and does
**not** fit, so the proof must share the first `kMix1` multiplication across the three members.
Mathematically it is one carry identity (the only place `hpin` and `δ ≠ 0` matter), one
bitwise xorshift identity, two generic BitVec algebra facts, and a long but mechanical chain of
`Synthesis.comp` steps. Comparable to a verified-hardware exercise; harder than any single
Mathlib lemma, much easier than the root. It splits into **seven new child lemmas** (three of
them shared generic gadgets the sibling `synth_lo3` will also want) plus two cited proved
gadgets, with the assembly done in this node.

## 2. Strategy

**`V₀`-differential sharing of the first multiplication** (design from the parent blueprint,
s13, itself from the user's `task_v0.md`, Stage 2; re-derived and re-verified here, with the
two "masks" replaced by explicit appends so every identity is bitwise or `toNat` arithmetic and
nothing needs `bv_decide`).

With `x0[28..29] = 0` and `δ ≠ 0`, the sum `X δ = (x0 ^^^ v0World δ) + kGolden` agrees, for all
three `δ`, with one shared 59-bit sum `S` on bits `0..27` and `30..57`; only bits `28..29`
(`X28 δ = S[28..29] + (δ−1)`, never overflowing) and `58..63` (`XHi δ`, a 6-bit add with carry-in
`S[58]`) depend on `δ` (**carry identity**, child `h1`, the crux). Then
`X ^^^ (X >>> 30) = P + Q δ`, where `P` (shared) lives on bits `[0,28) ∪ [34,58)` and
`Q δ = z' δ · 2^28` lives on `[28,34) ∪ [58,64)` (**xorshift split**, child `h2`). So
`(X ^^^ X >>> 30) · kMix1 = P·kMix1 + (z' δ · kMix1 mod 2^36)·2^28` (distributivity + s10), and
by s9 the product is `BTop δ ++ BM[0..27]` with `BM = P·kMix1` computed once. The last two
`mix64` rounds are a generic gadget (`h3`, `synth_mixTail`) applied per `δ`.

The difficulty is concentrated in `h1` (`[CRUX]`); `h2`, s9, s10 are bit-/`toNat`-level
routine, `h3` and the gadgets s6/s11 are generic, and the assembly in this node is bookkeeping.

## 3. Proof

Notation, pointwise in the circuit input `x` (all `fun x => …` word functions). Write
`x0 := X0 x`, `G := kGolden.toNat = 0x9e3779b97f4a7c15`. Numerically
`G = 39·2^58 + 148760293·2^30 + 3·2^28 + 256539669`
(`gH = 39 = kGolden.extractLsb' 58 6`, `gMid = 0x8dde6e5`, bits 28..29 = `3`, `gL = 0xf4a7c15`).

**The design (every word, its formula, the gadget building it, and its stated cost).**

| word | formula (Lean) | gadget | cost |
|---|---|---|---|
| `x1lo : BitVec 58` | `x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)` | free | 0 |
| `S : BitVec 59` | `x1lo.setWidth 59 + (kGolden.setWidth 58).setWidth 59` | e3 (from s6, w=59) | 295 |
| `Plo : BitVec 28` | `S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28` | s4, w=28 | 28 |
| `P : u64` | `0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++ Plo))` | free | 0 |
| `BM : u64` | `P * kMix1` | s11 (kMix1/64) | 3664 |
| per δ: `X28 : BitVec 2` | `S.extractLsb' 28 2 + (δ - 1)` | e3 (w=2) | 10 |
| `xh : BitVec 6` | `x0.extractLsb' 58 6 ^^^ δ.setWidth 6` | s5, w=6 | 6 |
| `XHi : BitVec 6` | `xh + kGolden.extractLsb' 58 6 + (BitVec.ofBool (S.getLsbD 58)).setWidth 6` | s6, w=6, `cin = S[58]` | 30 |
| `AMid : BitVec 6` | `(S.extractLsb' 30 4 ++ X28) ^^^ XHi` | s4, w=6 | 6 |
| `z' : BitVec 36` | `XHi ++ (0#24 ++ AMid)` | free | 0 |
| `wz' : BitVec 36` | `z' * kMix1.setWidth 36` | s11 (kMix1/36) | 1181 |
| `BTop : BitVec 36` | `BM.extractLsb' 28 36 + wz'` | e3 (w=36) | 180 |
| `B : u64` | `BTop ++ BM.extractLsb' 0 28` | free | 0 |
| `H : u64` | `(B ^^^ (B >>> 27)) * kMix2 ^^^ ((B ^^^ (B >>> 27)) * kMix2) >>> 31` | h3 | 3577 |

Shared: `295 + 28 + 3664 = 3987`. Per δ: `10 + 6 + 30 + 6 + 1181 + 180 + 3577 = 4990`.
Total `3987 + 3·4990 = 18957 ≤ 21900` (slack 2943). Precedence (checked by `#check`): `++` is
`infixl:65` like `+`, `*` is 70, `<<<`/`>>>` 75, `^^^` 58, so every append operand above is
parenthesised exactly as written.

### Child lemmas and citations

1. [s4] [CITE] synth_xorWord : bitwise XOR of two words costs one gate per bit (node `synth_xorWord`, **FORMAL_PROVED**).

```lean
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w
```

2. [s5] [CITE] synth_xorConstWord : XOR with a constant word costs at most one gate per bit (node `synth_xorConstWord`, **FORMAL_PROVED**).

```lean
theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w
```

3. [s6] [LEMMA] synth_adc : a ripple-carry adder with carry-in costs five gates per bit.

```lean
theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w)
```
   (Statement copied verbatim from the parent blueprint s6, so `synth_lo3` and this node share
   one node.) Proof sketch. `a_j x = (A x).getLsbD j`, `b_j x = (B x).getLsbD j`,
   `c_j x = BitVec.carry j (A x) (B x) (cin x)`. Core lemmas (checked in the parent):
   `BitVec.getLsbD_add_add_bool : i < w → (x + y + setWidth w (ofBool c)).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ carry i x y c))`,
   `BitVec.carry_zero : carry 0 x y c = c`,
   `BitVec.carry_succ : carry (i+1) x y c = atLeastTwo (x.getLsbD i) (y.getLsbD i) (carry i x y c)`.
   Induction on `k ≤ w`: `Synthesis src ({c_j | j ≤ k} ∪ {sum_j | j < k}) (5k)`. Base `c_0 = cin ∈ src`.
   Step (5 gates): `t = a_k ^^ b_k`, `sum_k = t ^^ c_k`, `u = a_k && b_k`, `v = t && c_k`,
   `c_{k+1} = u ^^ v` using `atLeastTwo a b c = (a && b) ^^ ((a ^^ b) && c)` (8 cases, `decide`).
   Restrict to sum bits by `Synthesis.mono`. `w = 0`: `BitVec 0` target set is empty.
   Massively easier than the goal: a generic 1-bit-slice induction, no constants.

4. [s9] [LEMMA] getLsbD_add_setWidth_shiftLeft : adding a word shifted up by `s` leaves the low `s` bits alone and adds into the high part.

```lean
theorem getLsbD_add_setWidth_shiftLeft {w m s : ℕ} (M : BitVec w) (Y : BitVec m)
    (hsm : s + m = w) (i : ℕ) :
    (M + (Y.setWidth w <<< s)).getLsbD i =
      if i < s then M.getLsbD i else (M.extractLsb' s m + Y).getLsbD (i - s)
```
   (Verbatim parent s9.) Proof sketch in `Nat`: `(Y.setWidth w <<< s).toNat = Y.toNat·2^s`
   (`< 2^w` as `Y.toNat < 2^m`, `w = s+m`). For `i < s`: `testBit ((M + Y·2^s) % 2^w) i =
   testBit M i` because adding a multiple of `2^s` does not change the residue mod `2^s`
   (`Nat.testBit` of `% 2^s`, `Nat.add_mul_mod_self_right`). For `s ≤ i < w`:
   `((M + Y·2^s) % 2^(s+m)) / 2^s = (M/2^s + Y) % 2^m` (`Nat.add_mul_div_right`,
   `Nat.mod_mul_right_div_self`) and `(M.extractLsb' s m).toNat = (M / 2^s) % 2^m`
   (`BitVec.extractLsb'_toNat`); take `testBit` at `i - s`. For `i ≥ w`, both sides are
   `false` (`BitVec.getLsbD_of_ge`; on the right `i - s ≥ m`). Worked case `w=4,s=2,m=2,
   M=1011₂,Y=11₂` in Section 4.

5. [s10] [LEMMA] setWidth_shiftLeft_mul : multiplying a word that lives in the top `m` bits only needs the low `m` bits of the multiplier.

```lean
theorem setWidth_shiftLeft_mul {w m s : ℕ} (h : BitVec m) (K : BitVec w) (hsm : s + m = w) :
    (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s
```
   (Verbatim parent s10.) Proof sketch: `BitVec.eq_of_toNat_eq`; left side
   `(h·2^s·K) % 2^(s+m) = ((h·K) % 2^m)·2^s` (`Nat.mul_mod_mul_right` after commuting); right
   side `(((h·(K % 2^m)) % 2^m)·2^s) % 2^w` and `(h·(K % 2^m)) % 2^m = (h·K) % 2^m`
   (`Nat.mul_mod`), with `(·)·2^s < 2^w`. Worked case `w=8,s=5,m=3,h=5,K=43` in Section 4.

6. [s11] [LEMMA] synth_mulConst : multiplication by a constant `K = P − Q`, with `P` and `Q` given as shift-sum chains, costs both chains plus one subtraction.

```lean
theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w)
```
   (Verbatim parent s11; its proof is the parent's: (a) `shiftSum X p₀ ps = X * shiftSum 1#w p₀ ps`
   by generalizing the `foldl` accumulator with `X <<< p = X * (1#w <<< p)`
   (`BitVec.shiftLeft_eq_mul_twoPow`), so the difference is `X * K` (`BitVec.mul_sub`, `hK`);
   (b) the chain `acc ↦ acc + X <<< p` costs `5(w−p)` via s9 + s6 (cin false) on the top
   `w − p` bits, free if `p ≥ w`; (c) both chains by `Synthesis.union`, then subtraction
   `A − B = A + ~~~B + 1` = s5 with `allOnes` (`w`) + s6 with `cin = true` (`5w`).) Its own
   children (s6, s9, parent s8 `synth_subWord`) are its planner's business.

   Instances used here (each `hK` verified exactly in Python, Section 4):

| use | `K` | `w` | `p₀`, `ps` | `q₀`, `qs` | cost |
|---|---|---|---|---|---|
| `BM` | `kMix1` | 64 | `0`, `[11,16,18,24,29,32,43,46]` | `3`, `[6,9,13,21,26,34,36,39,51,53,55,62]` | 3664 |
| `wz'` | `kMix1.setWidth 36` (`0xd1ce4e5b9`) | 36 | `0`, `[11,16,18,24,29,32]` | `3`, `[6,9,13,21,26,34]` | 1181 |
| in h3 | `kMix2` | 64 | `9`, `[12,16,22,26,28,41,43,46,52,56,58,60,63]` | `0`, `[2,4,20,24,32,34,38,54]` | 3449 |

   `hK` is a closed `BitVec` computation: `by decide` (kernel `Nat` arithmetic is GMP-backed);
   fallback `BitVec.eq_of_toNat_eq` + `simp [shiftSum]` + `norm_num [kMix1]`. Both closed
   propositions elaborate (`scratch/probe.lean`, lines 72–75).

7. [h1] [LEMMA] [CRUX] hi_add_kGolden_split : with `x0[28..29] = 0` and `δ ≠ 0`, `(x0 ^^^ v0World δ) + kGolden` is assembled from the shared sum `S`, a 2-bit field `S[28..29] + (δ−1)` and a 6-bit top field with carry-in `S[58]`.

```lean
theorem hi_add_kGolden_split (x0 : u64) (δ : BitVec 2) (S : BitVec 59)
    (hpin : x0.extractLsb' 28 2 = 0) (hδ : δ ≠ 0)
    (hS : S = (x0.extractLsb' 30 28 ++ (1#2 ++ x0.extractLsb' 0 28)).setWidth 59 +
          (kGolden.setWidth 58).setWidth 59) :
    (x0 ^^^ v0World δ) + kGolden =
      (((x0.extractLsb' 58 6 ^^^ δ.setWidth 6) + kGolden.extractLsb' 58 6 +
          (BitVec.ofBool (S.getLsbD 58)).setWidth 6) ++
        (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ - 1)) ++ S.extractLsb' 0 28)))
```
   (Elaborates: `scratch/probe2.lean`.) Proof, two parts.

   **(h1.a) Field decomposition of `y := x0 ^^^ v0World δ` (bitwise; the only use of `hpin`).**
   Claim: `y = (x0.extractLsb' 58 6 ^^^ δ.setWidth 6) ++ (x0.extractLsb' 30 28 ++ (δ ++ x0.extractLsb' 0 28))`.
   First get `x0.getLsbD 28 = false` and `x0.getLsbD 29 = false` from `hpin` via
   `congrArg (·.getLsbD 0)` / `(·.getLsbD 1)` and `BitVec.getLsbD_extractLsb'`,
   `BitVec.getLsbD_zero`. Then `BitVec.eq_of_getLsbD_eq`, `i < 64`, unfold `v0World`
   (`(δ.setWidth 64 <<< 28) ||| (δ.setWidth 64 <<< 58)`), simp with `getLsbD_xor`, `getLsbD_or`,
   `getLsbD_shiftLeft`, `getLsbD_setWidth`, `getLsbD_append`, `getLsbD_extractLsb'`, and split:
   - `i < 28`: left `x0[i] ^^ (false || false)`; right (`i < 58`, `i < 30`, `i < 28`) `x0[0+i]`.
   - `28 ≤ i < 30`: left `x0[i] ^^ (δ[i−28] || false) = false ^^ δ[i−28]`; right `δ[i−28]`.
   - `30 ≤ i < 58`: left `x0[i] ^^ (δ[i−28] || false)` with `i−28 ≥ 2` so `δ[i−28] = false`
     (`getLsbD_of_ge`); right `(x0.extractLsb' 30 28)[i−30] = x0[30+(i−30)]`.
   - `58 ≤ i < 64`: left `x0[i] ^^ (false || δ[i−58])` (`δ[i−28] = false` as `i − 28 ≥ 30`);
     right `x0[58+(i−58)] ^^ (decide (i−58 < 6) && δ[i−58])`.

   **(h1.b) Carry identity in free fields (pure arithmetic; the only use of `δ ≠ 0`).** After
   rewriting with (h1.a) and `hS`, generalize `H6 := x0.extractLsb' 58 6 ^^^ δ.setWidth 6`,
   `M := x0.extractLsb' 30 28`, `L := x0.extractLsb' 0 28` (the same terms occur on both sides).
   Goal, with `S = (M ++ (1#2 ++ L)).setWidth 59 + (kGolden.setWidth 58).setWidth 59`:
   `(H6 ++ (M ++ (δ ++ L))) + kGolden = (H6 + kGolden.extractLsb' 58 6 + (ofBool S[58]).setWidth 6) ++ (S.extractLsb' 30 28 ++ ((S.extractLsb' 28 2 + (δ−1)) ++ S.extractLsb' 0 28))`.
   Prove by `BitVec.eq_of_toNat_eq`. Let `h = H6.toNat < 64`, `m = M.toNat < 2^28`,
   `l = L.toNat < 2^28`, `d = δ.toNat ∈ {1,2,3}` (`d ≠ 0` from `hδ` via `BitVec.toNat_eq`,
   `d < 4` from `isLt`). `toNat` normal form: `toNat_append` gives `a <<< k ||| b`; turn it into
   `a·2^k + b` with `Nat.shiftLeft_add_eq_or_of_lt (b < 2^k)` reversed and `Nat.shiftLeft_eq`
   (exactly the pattern of the root's proved `hJbits`); `toNat_add`, `toNat_setWidth`,
   `extractLsb'_toNat` (`>>> s % 2^m`, then `Nat.shiftRight_eq_div_pow`), `toNat_sub`
   (`(δ − 1).toNat = (4 − 1 + d) % 4`), `toNat_ofBool`, and for the bit
   `(S.getLsbD 58).toNat = S.toNat / 2^58 % 2` (`← BitVec.testBit_toNat`,
   `Nat.testBit_eq_decide_div_mod_eq`, case on the parity, as the root's `h63`). Then the
   statement is linear arithmetic with `/`, `%` by numerals, closed by `omega` (if needed,
   `rcases` δ into `1, 2, 3` first so `d` is a numeral). The underlying computation, written
   out so a manual proof is possible:
   - `x1 := (M ++ (1#2 ++ L)).toNat = m·2^30 + 2^28 + l < 2^58`; `(kGolden.setWidth 58).toNat
     = G mod 2^58 = gMid·2^30 + 3·2^28 + gL`. So `S.toNat = x1 + G mod 2^58` (no wrap, `< 2^59`).
   - Put `T := l + gL < 2^29` and `c₀ := T / 2^28 ∈ {0,1}`. Since `2^28 + 3·2^28 = 2^30`:
     `S = (m + gMid + 1)·2^30 + T`. Hence `S mod 2^28 = T mod 2^28`, `S[28..29] = c₀`,
     `S[30..57] = (m + gMid + 1) mod 2^28`, `S[58] = (m + gMid + 1) / 2^28`.
   - Left side before reduction mod 2^64:
     `h·2^58 + m·2^30 + d·2^28 + l + G = (h + 39)·2^58 + (m + gMid)·2^30 + (d + 3)·2^28 + T`
     `= (h + 39)·2^58 + (m + gMid + 1)·2^30 + (d − 1 + c₀)·2^28 + (T mod 2^28)` (uses `d ≥ 1`),
     and `d − 1 + c₀ ≤ 3`, so this 2-bit field does not overflow and equals
     `(S.extractLsb' 28 2 + (δ − 1)).toNat = (c₀ + d − 1) mod 4`.
   - `(m + gMid + 1)·2^30 = S[58]·2^58 + S[30..57]·2^30`, so the left side mod `2^64` is
     `((h + 39 + S[58]) mod 64)·2^58 + S[30..57]·2^30 + (c₀ + d − 1)·2^28 + S mod 2^28`,
     which is the right side's `toNat` (`XHi.toNat = (h + 39 + S[58]) mod 64`).
   Why `δ ≠ 0` matters: for `d = 0` the field `d + 3 + c₀` may be `3 < 4`, no carry into bit 30,
   and `S[30..]` is off by one (numerically 192/4000 failures, Section 5).

8. [h2] [LEMMA] hi_xorshift30_split : the xorshift-30 of the assembled sum splits into a shared part `P` (bits `[0,28) ∪ [34,58)`) plus a per-member part `z'·2^28` (bits `[28,34) ∪ [58,64)`).

```lean
theorem hi_xorshift30_split (S : BitVec 59) (X28 : BitVec 2) (XHi : BitVec 6) :
    (XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) ^^^
        ((XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))) >>> 30) =
      (0#6 ++ (S.extractLsb' 34 24 ++ (0#6 ++ (S.extractLsb' 0 28 ^^^ S.extractLsb' 30 28)))) +
        ((XHi ++ (0#24 ++ ((S.extractLsb' 30 4 ++ X28) ^^^ XHi)) : BitVec 36).setWidth 64 <<< 28)
```
   (Elaborates: `scratch/probe2.lean`.) Proof. Call the summands `P` and `Q`, and `X` the
   assembled word. (i) `P &&& Q = 0`: `eq_of_getLsbD_eq`; `P[i] = false` for `i ∈ [28,34) ∪
   [58,64)` (the `0#6` blocks), `Q[i] = false` for `i < 28` (`!decide (i < 28)`) and for
   `i ∈ [34,58)` (the `0#24` block at `z'` positions `6..29`). (ii) Rewrite with
   `BitVec.add_eq_or_of_and_eq_zero P Q (i)` (checked: `x &&& y = 0#w → x + y = x ||| y`).
   (iii) `eq_of_getLsbD_eq`, `getLsbD_xor`, `getLsbD_ushiftRight` (`(X >>> 30)[i] = X[30+i]`),
   `getLsbD_or`, `getLsbD_append`, `getLsbD_extractLsb'`, `getLsbD_setWidth`,
   `getLsbD_shiftLeft`, `getLsbD_zero`, and split. `X` has bits: `i<28: S[i]`;
   `28≤i<30: X28[i−28]`; `30≤i<58: S[i]`; `58≤i<64: XHi[i−58]`; `≥64: false`.
   - `i < 28`: `S[i] ^^ S[30+i]` (as `30 ≤ 30+i < 58`) = `P[i]`; `Q[i] = false`.
   - `28 ≤ i < 30`: `X28[i−28] ^^ XHi[i−28]` (`30+i ∈ {58,59}`); `P[i] = false`;
     `Q[i] = z'[i−28] = AMid[i−28] = X28[i−28] ^^ XHi[i−28]` (`i−28 < 2`).
   - `30 ≤ i < 34`: `S[i] ^^ XHi[i−28]` (`30+i ∈ [60,64)`); `Q[i] = AMid[i−28] =
     S[30+(i−30)] ^^ XHi[i−28]`.
   - `34 ≤ i < 58`: `S[i] ^^ false` (`30+i ≥ 64`); `P[i] = S[34+(i−34)]`; `Q[i] = false`.
   - `58 ≤ i < 64`: `XHi[i−58] ^^ false`; `P[i] = false`; `Q[i] = z'[i−28] = XHi[i−28−30]`.

9. [h3] [LEMMA] synth_mixTail : the last two rounds of `mix64` (xorshift 27, times `kMix2`, xorshift 31) cost at most 3577 gates.

```lean
theorem synth_mixTail {n : ℕ} (B : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits B ∪ constBits n)
      (wordBits fun x => (B x ^^^ (B x >>> 27)) * kMix2 ^^^
        ((B x ^^^ (B x >>> 27)) * kMix2) >>> 31) 3577
```
   (With `wordBits` unfolded the statement elaborates: `scratch/probe.lean`.) Proof sketch:
   (1) `C = B ^^^ (B >>> 27)` by `synth_xorWord B (fun x => B x >>> 27)` (64), sources by
   `wordBits (B >>> 27) ⊆ wordBits B ∪ constBits n` (bit `i` is `B[27+i]` if `27+i < 64`,
   else `fun _ => false`; `getLsbD_ushiftRight`, `getLsbD_of_ge`). (2) `D = C * kMix2` by s11
   with the kMix2 row (3449). (3) `D ^^^ (D >>> 31)` by `synth_xorWord` (64), same inclusion
   pattern. Chain with `Synthesis.trans`/`comp` and `mono`; cost `64 + 3449 + 64 = 3577`
   (`shiftSumCost` evaluates by `norm_num [shiftSumCost]` or `decide`). Depends on s4 (cite)
   and s11 (`[LEMMA]`, verbatim).

### Assembly in this node (all `[ELEM]`, given the children)

10. [e1] [ELEM] Membership helpers.
   - `hwb : (∀ i : Fin w, (fun x => (W x).getLsbD i) ∈ T) → wordBits W ⊆ T` (`rintro _ ⟨i, rfl⟩`).
   - `hconst : wordBits (fun _ => K) ⊆ constBits n`: bit `i` is `fun _ => K.getLsbD i`;
     `cases K.getLsbD i` gives `fun _ => false` or `fun _ => true`.
   - For every "free" word in the table (`x1lo.setWidth 59`, `S.extractLsb' a b`, `P`, `z'`,
     `S.extractLsb' 30 4 ++ X28`, `BM.extractLsb' 28 36`, `B`, `B >>> 27`, …): each bit is a
     bit of an earlier word or a constant. Proof per bit: `funext x` +
     `simp [getLsbD_append, getLsbD_extractLsb', getLsbD_setWidth, getLsbD_ushiftRight, i.isLt]`
     with an `i`-range split, exactly like the root's `hraw`/`hR`. Constant bits:
     `(1#2).getLsbD 0 = true`, `(1#2).getLsbD 1 = false`, `0#k` bits false, out-of-range bits
     `getLsbD_of_ge`.
   Engineering advice: introduce each word function opaquely,
   `obtain ⟨S, hS⟩ : ∃ S : (Fin n → Bool) → BitVec 59, S = fun x => … := ⟨_, rfl⟩`, so
   `wordBits S` stays small; unfold `hS` only inside the bit-membership proofs.

11. [e2] [ELEM] Step rule (as in the root): with `Reach T c := Synthesis gf2Interp Src T c`,
   `Reach T a → Synthesis gf2Interp S' T' b → S' ⊆ Src ∪ T → Reach (T ∪ T') (a + b)`, proved
   by `Synthesis.comp h1 (h2.mono hS subset_rfl le_rfl)`.

12. [e3] [ELEM] `synth_add` (adder without carry-in) from s6:
   `Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x + B x) (5 * w)`.
   `(synth_adc A B (fun _ => false)).mono hs ht le_rfl`, with `hs`: `{fun _ => false} ⊆ constBits n`;
   `ht`: the two word functions are equal, `funext x; simp [BitVec.ofBool_false,
   BitVec.setWidth_zero, BitVec.add_zero]` (`ofBool false = 0`, `setWidth m 0#n = 0#m`,
   `x + 0#n = x`, all checked; `BitVec.ofNat_eq_ofNat` if `0` vs `0#1` is in the way).

13. [e4] [ELEM] Shared stage, `Src0 := wordBits X0 ∪ constBits n`:
   - S: e3 with `A = fun x => (x1lo x).setWidth 59`, `B = fun _ => (kGolden.setWidth 58).setWidth 59`.
     Sources: bits of `A` are `X0` bits (`i < 28`, `30 ≤ i < 58`), `true` (`i = 28`), `false`
     (`i = 29`, `i = 58`); `B` by `hconst`. Cost 295.
   - Plo: `synth_xorWord (fun x => (S x).extractLsb' 0 28) (fun x => (S x).extractLsb' 30 28)`,
     sources in `wordBits S`. Cost 28.
   - BM: `synth_mulConst P kMix1 0 3 [11,16,18,24,29,32,43,46] [6,9,13,21,26,34,36,39,51,53,55,62] (by decide)`;
     bits of `P`: `i < 28` Plo, `28..33` false, `34..57` `S[i]`, `58..63` false. Cost 3664.
   Result: `Synthesis gf2Interp Src0 (wordBits S ∪ wordBits Plo ∪ wordBits BM) 3987`.

14. [e5] [ELEM] Per-member stage. For every `δ : BitVec 2` with `δ ≠ 0`:
   `Synthesis gf2Interp (Src0 ∪ (wordBits S ∪ wordBits Plo ∪ wordBits BM)) (wordBits fun x => mix64 ((X0 x ^^^ v0World δ) + kGolden)) 4990`.
   Chain with e2 (now `Src := Src0 ∪ shared`), each source inclusion by e1:
   - X28: e3, `A = fun x => (S x).extractLsb' 28 2` (bits `S[28+i]`), `B = fun _ => δ - 1` (`hconst`). 10.
   - xh: `synth_xorConstWord (fun x => (X0 x).extractLsb' 58 6) (δ.setWidth 6)`. 6.
   - XHi: `synth_adc xh (fun _ => kGolden.extractLsb' 58 6) (fun x => (S x).getLsbD 58)`; the
     carry-in is the member `⟨⟨58, by norm_num⟩, rfl⟩` of `wordBits S`. 30.
   - AMid: `synth_xorWord (fun x => (S x).extractLsb' 30 4 ++ X28 x) XHi`. 6.
   - wz': `synth_mulConst z' (kMix1.setWidth 36) 0 3 [11,16,18,24,29,32] [6,9,13,21,26,34] (by decide)`;
     bits of `z'`: `i < 6` AMid, `6..29` false, `30..35` XHi. 1181.
   - BTop: e3 with `A = fun x => (BM x).extractLsb' 28 36`, `B = wz'`. 180.
   - H: `synth_mixTail B` with `B = fun x => BTop x ++ (BM x).extractLsb' 0 28`
     (bits `i < 28` BM, else BTop). 3577.
   - Target rewrite: `wordBits (fun x => mixTail-expr (B x)) = wordBits (fun x => mix64 (…))` by
     `congrArg wordBits (funext fun x => (e6 (X0 x) δ (hpin x) hδ …).symm)`.
   Sum `10 + 6 + 30 + 6 + 1181 + 180 + 3577 = 4990`.

15. [e6] [ELEM] First-product algebra, for one `x0` with `hpin`, `δ ≠ 0`, and `S`, `BM`, … the
   table's formulas at `x0`. Let `X = (x0 ^^^ v0World δ) + kGolden`.
   - `mix64 X = (A' ^^^ (A' >>> 27)) * kMix2 ^^^ ((A' ^^^ (A' >>> 27)) * kMix2) >>> 31` with
     `A' = (X ^^^ (X >>> 30)) * kMix1`: **`rfl`** (checked by `#check (rfl : mix64 y = …)`).
   - `X = XHi ++ (S.extractLsb' 30 28 ++ (X28 ++ S.extractLsb' 0 28))`: h1 with `hS := rfl`.
   - `X ^^^ (X >>> 30) = P + (z'.setWidth 64 <<< 28)`: rewrite, then h2 at `(S, X28, XHi)`.
   - `(P + Q) * kMix1 = P * kMix1 + Q * kMix1 = BM + Q * kMix1`: `BitVec.add_mul` (checked).
   - `Q * kMix1 = (z' * kMix1.setWidth 36).setWidth 64 <<< 28 = wz'.setWidth 64 <<< 28`:
     s10 with `m = 36`, `s = 28`, `hsm : 28 + 36 = 64` by `rfl`.
   - `BM + (wz'.setWidth 64 <<< 28) = BTop ++ BM.extractLsb' 0 28`: `eq_of_getLsbD_eq`, rewrite
     with s9 (`M = BM`, `Y = wz'`, `hsm` by `rfl`) and `getLsbD_append`; for `i < 28` both are
     `BM[i]` (`getLsbD_extractLsb'`, `0 + i = i`), otherwise both are
     `(BM.extractLsb' 28 36 + wz')[i − 28]`.
   Hence `A' = B` and `mix64 X = mixTail-expr B`.

16. [e7] [ELEM] Final assembly: e4, then e2 three times with e5 at `δ = 1, 2, 3`
   (`hδ` by `decide`; source inclusions are `Set.union` reshuffles, as the root's `c5..c10`),
   giving cost `3987 + 3·4990 = 18957`; conclude with
   `Synthesis.mono … subset_rfl (target inclusion) (by norm_num)` to reach `21900`. Every
   `shiftSumCost` term evaluates by `simp [shiftSumCost]`/`norm_num`/`decide`.

## 4. Supporting Evidence & Positive Test Cases

All numbers printed by `scratch/check_hi.py` (pure Python mirror of the Lean expressions:
`a ++ b = a·2^|b| + b`, `extractLsb' s w v = (v >> s) mod 2^w`).

| check | samples | result |
|---|---|---|
| `mix64 y = mixTail((y ^^^ y>>>30)·kMix1)` | 2000 | OK (and `rfl` in Lean) |
| whole design: `((X ^^^ X>>>30)·kMix1) = B` and `H = mix64 X`, random pinned `x0`, `δ ∈ {1,2,3}` | 60,000 | OK |
| same at edge `x0`: `0`, all-ones-but-pinned, `2^28−1`, `2^58−1` (pinned), top bit set, `2^30`, `mask28 << 30` | 21 | OK |
| h1 (h1.a and the full carry identity) | 50,000 | OK |
| h2 in free `S, X28, XHi`: `P &&& Q = 0` and `X ^^^ X>>>30 = P ||| Q = P + Q` | 50,000 | OK |
| s10 at `(m,s,w) = (36,28,64)`, `K = kMix1`; s9 at `(w,m,s) = (64,36,28)` | 20,000 | OK |
| `hK` kMix1/64, kMix2/64, kMix1/36 exact; `shiftSum X … − shiftSum X … = X·K` | 3 exact + 6000 random | OK |
| costs | — | 3664, 3449, 1181; mixTail 3577; per-δ 4990; shared 3987; **total 18957 ≤ 21900** |

Worked small case of the carry identity, with fields `h = 0`, `m = 0`, `l = 0`, `δ = 2`
(`d = 2`): `T = gL = 256539669 < 2^28`, `c₀ = 0`; `S = (0 + gMid + 1)·2^30 + gL`, so
`S[28..29] = 0`, `X28 = 0 + 1 = 1`, `S[58] = (gMid + 1) / 2^28 = 0`,
`XHi = (0 + 39 + 0) mod 64 = 39`. Left side: `2·2^28 + G = 39·2^58 + gMid·2^30 + 5·2^28 + gL
= 39·2^58 + (gMid + 1)·2^30 + 1·2^28 + gL`. Right side: `39·2^58 + (gMid+1)·2^30 + 1·2^28 + gL`. Equal.
With `l = 2^28 − 1` instead: `T = 2^28 − 1 + gL ≥ 2^28`, `c₀ = 1`, `X28 = 1 + 1 = 2`, and the
left side's 28-bit field is `d − 1 + c₀ = 2`. Equal.

Worked case of s9 (`w=4, s=2, m=2, M=1011₂, Y=11₂`): `M + 1100₂ = 0111₂ (mod 16)`; low bits
`11 = M`'s; high `10₂ + 11₂ = 01₂ (mod 4)` = bits 2..3 of `0111₂`. Of s10 (`w=8,s=5,m=3,h=5,
K=43`): `5·32·43 mod 256 = 224 = ((5·3) mod 8)·32`.

Lean API confirmed by `#check` (`scratch/probe.lean`, `scratch/probe2.lean`, no errors except
the deliberately-guessed `BitVec.getLsbD_ge`, which does not exist; use `getLsbD_of_ge`):
`BitVec.add_eq_or_of_and_eq_zero`, `BitVec.add_mul`, `BitVec.mul_add`, `BitVec.ofBool_false`,
`BitVec.setWidth_zero`, `BitVec.add_zero`, `BitVec.toNat_append`, `BitVec.getLsbD_append`,
`BitVec.extractLsb'_toNat`, `BitVec.toNat_setWidth`, `BitVec.toNat_sub`, `BitVec.toNat_ofBool`,
`BitVec.getLsbD_ushiftRight`, `BitVec.getLsbD_shiftLeft`, `BitVec.getLsbD_extractLsb'`,
`BitVec.getLsbD_setWidth`, `BitVec.getLsbD_xor`, `BitVec.getLsbD_and`, `BitVec.getLsbD_zero`,
`BitVec.getLsbD_ofNat`, `BitVec.getLsbD_ofBool`, `BitVec.getLsbD_of_ge`, `BitVec.testBit_toNat`,
`Nat.testBit_eq_decide_div_mod_eq`, `Nat.shiftLeft_add_eq_or_of_lt`, `BitVec.eq_of_toNat_eq`,
`BitVec.toNat_eq`, `BitVec.toNat_add`, `BitVec.toNat_mul`, `BitVec.isLt`, `BitVec.ofNat_eq_ofNat`.
Statements of h1, h2, s9, s10, and (with `wordBits` unfolded) h3 and s6 all elaborate; the
three `hK` propositions elaborate; `++` has the same precedence as `+` and binds tighter than
`^^^` (checked).

## 5. Adversarial Refutation & Falsification Attempts

- **`δ = 0`** (pinned `x0`): the design's `H` differs from `mix64` in **192/4000** samples. So
  `hδ : δ ≠ 0` is needed in h1 and e5; the goal only uses `δ = 1, 2, 3`.
- **Unpinned `x0`** (`x0[28..29] ∈ {1,2,3}`, every `δ ∈ {1,2,3}`): 2000/2000 failures each
  (the design hard-codes field `x1[28..29] = 1`). So `hpin` must be (and is) a hypothesis of
  h1; the goal supplies it pointwise (`hpin x`). The parent also showed the sharing itself
  fails without the pin (2000/2000 for some `δ`).
- **Overflow of the 2-bit field**: max `d − 1 + c₀ = 2 + 1 = 3 < 4`, so `X28` never wraps
  (the identity is exact, not modular, at bits 28..29). Checked across 50,000 samples plus the
  extreme `l = 2^28 − 1` edge.
- **Carry into bit 58** is `S[58] = (m + gMid + 1) / 2^28`; it is `1` e.g. for `m = 2^28 − 1`
  (edge case `mask28 << 30` tested) — handled by the `cin` input of XHi's adder.
- **Wrap at bit 64**: `XHi` is computed mod 64, matching `+` in `u64`; edge `x0` with top bits
  all ones tested.
- **h2 overlap**: `P &&& Q = 0` verified on 50,000 free samples; the supports are disjoint
  by construction (`P` zero blocks at `[28,34)`, `[58,64)`; `Q` zero below 28 and on `[34,58)`).
- **s10 width condition**: used only at `28 + 36 = 64`; the parent showed it fails without
  `s + m = w`.
- **Budget robustness**: sum of stated bounds 18957 vs 21900 (2943 slack). The no-sharing
  alternative costs 23,067 > 21900, so sharing is necessary; the design here is the cheapest
  of the ones considered and needs no cost assumption beyond the children's stated bounds.
- **`bv_decide` ban (parent findings)**: no step uses `bv_decide`, `native_decide`, or any
  imported `bv_decide`-proved lemma (`cosetRep_x0_pinned`, `worldOf_candidate`, …). h1 is
  `toNat`+`omega`, h2/h1.a/e6 are `getLsbD` case splits, `hK` is kernel `decide` on closed
  terms (no SAT).

## 6. Freshness & Anti-Recycling Audit

First plan for this node (§5: 0 attempts; §6, §9 empty; no `findings.md` anywhere besides
the root's). No retired subgoal exists to recycle.
- Cited, proved: `synth_xorWord`, `synth_xorConstWord` (both `[PROVED]` in
  `get_accessible_nodes`, statements copied from there).
- `[LEMMA]` dependencies on not-yet-existing nodes, statements **verbatim from the parent
  blueprint** so that the sibling `synth_lo3` (which needs the same gadgets) gets the same
  nodes: `synth_adc` (s6), `getLsbD_add_setWidth_shiftLeft` (s9), `setWidth_shiftLeft_mul`
  (s10), `synth_mulConst` (s11). These are dependencies, not citations.
- New, node-specific: `hi_add_kGolden_split` (h1), `hi_xorshift30_split` (h2),
  `synth_mixTail` (h3). None restates the goal: h1/h2 are single-word identities, h3 is a
  generic 2-round gadget with no hypotheses.
- Deviation from the parent's s13 sketch (documented, not a recycle): masks `m58`/`mA` replaced
  by explicit appends, `x1` folded into the free word `x1lo`, the `ABase` xorshift reduced to a
  28-bit XOR (`Plo`), and the parent's `bv_decide` steps H1/H2 replaced by hand-provable h1/h2.

## 7. Open Risks

- **h1's `omega` size.** The `toNat` normal form has ~8 div/mod-by-numeral subterms and
  constants near `2^64`. The root's `hJbits` (same flavour: append, signExtend, sub, 2^63) did
  close with `split_ifs <;> simp_all <;> omega`. Fallbacks: case on `δ` (3 numerals); or follow
  the manual derivation in step 7 (prove `S.toNat = (m + gMid + 1)·2^30 + T` first, then the
  fields).
- **Dependent widths.** Appends have types like `BitVec (6 + (28 + (2 + 28)))`; Lean unified
  them with `BitVec 64` in every probe, but `rw` with s10 may need the `( … : BitVec 36)`
  ascription (already in h2's statement) or `show`/`erw`.
- **`hK` by `decide`.** Kernel evaluation of `List.foldl` over `BitVec` shifts/adds should be
  fast; if `decide` hits `maxRecDepth`, use `BitVec.eq_of_toNat_eq` and `norm_num [shiftSum]`.
- **Bookkeeping volume in e4/e5** (about 10 source inclusions, each a bit-range split). The
  costs have 2943 gates of slack, so a prover may use an equivalent, simpler assembly (e.g.
  s4 on full 64-bit words) without changing any child.
- **Sharing with `synth_lo3`.** If `synth_lo3`'s planner states s6/s9/s10/s11 differently, the
  graph gets two versions; correctness is unaffected, only duplicated effort.
