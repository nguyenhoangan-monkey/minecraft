# Blueprint: prefix27
Revision: 1

## 1. Statement

The root theorem is the conjunction of five claims from the note "Minecraft seed recovery from state
observations" (`/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/prefix27/problem.lean`):

1. **LowBitPropagation.** (a) For `r ≤ 37` and `a, a' : u64`: if `a ≡ a' (mod 2^27)` and
   `mixTail a ≡ mixTail a' (mod 2^r)`, then `a ≡ a' (mod 2^(27+r))`. (b) For every `r` and `c, c'`,
   `c ≡ c' (mod 2^r) ⟺ c·M2 ≡ c'·M2 (mod 2^r)` (`setWidth r` is "mod 2^r", including `r > 64`, where it
   is zero extension, so the claim becomes injectivity of `· * M2`).
2. **PaperEnumeration.** (a) For every seed `s`, the prefix pair `((aLo s) mod 2^27, (aHi s) mod 2^27)` is
   accepted by the carry automaton `carryRun` (the automaton's set is nonempty after 27 bits).
   (b) `paperAccepted.card = 42235816407968`.
3. **ExactPrefixCount.** The image of `s ↦ ((aLo s) mod 2^27, (aHi s) mod 2^27)` over all `2^64` seeds has
   `32093389114384` elements.
4. **ExampleLowBitsPinned.** For every `y`, the set of `(d mod 2^10, D mod 2^10)` over all
   `(d, D)` with `observe (J d, J D) = y` has at most 2 elements.
5. **ExampleEndToEnd.** For every seed `s`, the seeds `s'` with the same observation produce at most
   `2 · 32093389114384` pairs `((aLo s') mod 2^37, (aHi s') mod 2^37)`.

No change to the formal statement. Two environment constraints shape the plan:
- The problem's imports (`Minecraft.Reference`, `Mathlib.Data.FinEnum`, `Mathlib.Data.Fintype.Prod`) do
  **not** provide `Finset.sum`, `Finset.card_filter` or `Fintype.sum_*` (probed: unknown constants). All
  counting is done with cardinality lemmas and list folds.
- `bv_decide` and `native_decide` are rejected by the submit gate. Every computation must be kernel-checked:
  `decide +kernel` (equivalently `decide (config := { kernel := true })`; it adds no axiom), `rfl`, or a
  certificate.

**Calibration.** Each conjunct alone is a solid but standard formalization: (1) is a textbook "odd
multipliers are invertible mod 2^k" plus a xorshift inversion; (4) is a GF(2) rank computation that becomes
an explicit 19-row certificate; (5) is cardinality bookkeeping. The real work is (2)-(3): counting the
accepted words of a 27-step automaton over a 2^54 alphabet-word space and identifying the 2^64-seed image
with an automaton language. The difficulty is comparable to a substantial Mathlib-level development (a
verified subset construction plus a verified dynamic program), not to a contest problem. I expect it to
split into about eight genuinely separable claims, which is what the plan does: two for (1), four for
(2)-(3), one for (4), one for (5), plus elementary glue at the root.

## 2. Strategy

Three ideas carry everything.

**(i) A 64-bit → 27-bit reduction (step s4).** Write `x = s ⊕ S`, `X = x + G`. The prefix pair depends on
`x` only through `xl = x mod 2^27`, `xh = ⌊x/2^30⌋ mod 2^27` and the carry `c` into bit 30 of `x + G`:
`prefix(s) = prefixMap xl xh c := (xl ⊕ xh, (xl + Gl) ⊕ (xh + Gh + c))` with `Gl = G mod 2^27`,
`Gh = ⌊G/2^30⌋ mod 2^27` (arithmetic mod 2^27). Because bits 27..29 of `G` are `111`, a carry into bit 27
forces `c = 1`, and conversely every `(xl, xh, c)` with `c = 1 ∨ carry27(xl, Gl) = 0` is realized by
`x = xl + 2^27·c + 2^30·xh`. So the seed image is exactly the `prefixMap`-image of the *valid* triples.

**(ii) The automaton is the subset construction of that 27-bit adder pair (step s5).** Running
`carryStep` from the singleton `{(false, g)}` keeps exactly the carry pairs
`(carry_n(xl, Gl, 0), carry_n(xh, Gh, g))` over all `(xl, xh)` that reproduce the first `n` bits of `(a, A)`.
Since `carryStep` distributes over `∪`, `carryRun = R_false ∪ R_true` (`R_g := carryRunFrom {(false,g)}`).
Hence paper acceptance is `R_false ∪ R_true ≠ ∅`, and occurrence is
`R_true ≠ ∅ ∨ (false, _) ∈ R_false`. This is precisely the note's footnote explanation of the overcount.

**(iii) Counting = a verified dynamic program over the pair state `(R_false, R_true)` (steps s8-s9).** A
generic lemma turns "number of `(a, A) ∈ BitVec N × BitVec N` whose automaton state satisfies `P`" into a
list fold over a merged state table; the table for our automaton has at most 9 entries per level, so its
two weighted counts are evaluated by the kernel.

The remaining conjuncts use (iv) a GF(2) **decoder certificate** (step s13): 19 explicit parity masks
express the low bits of `d`, `D` (all but the single shared ambiguity `d₀`, with `d₀ ⊕ D₀` known) as parities
of the observed bits; linearity reduces the identity to the 128 unit vectors, checked by the kernel.

The difficulty is **distributed** (no `[CRUX]` tag): s5 (subset-construction semantics with witness
extraction), s8 (generic DP), s9 (kernel feasibility) and s13 (linear certificate) are comparable, mutually
independent pieces. No external source was used: the note is the user's own and a web search
(query "SplitMix64 xoroshiro128++ Minecraft seed recovery carry automaton…") found nothing on this
technique; every mechanism here was derived and checked locally (§4).

## 3. Proof

### 3.0 Shared definitions (the root prover places these verbatim before the subgoal block)

```lean
/-- `carryRun` started from an arbitrary set of carry pairs. -/
def carryRunFrom (K₀ : Finset (Bool × Bool)) (a A : BitVec 27) : Nat → Finset (Bool × Bool)
  | 0 => K₀
  | n + 1 => carryStep n (carryRunFrom K₀ a A n) (a.getLsbD n, A.getLsbD n)

/-- The prefix pair produced by `xl = x mod 2²⁷`, the bits `xh` of `x` at positions 30..56, and the carry
`c` into bit 30 of `x + G`. -/
def prefixMap (xl xh : BitVec 27) (c : Bool) : BitVec 27 × BitVec 27 :=
  (xl ^^^ xh,
   (xl + kGolden.setWidth 27) ^^^
     (xh + (kGolden >>> 30).setWidth 27 + (BitVec.ofBool c).setWidth 27))

/-- A deterministic automaton reading the bit pairs `(aᵢ, Aᵢ)`, `i = 0, 1, …`, of two `N`-bit words. -/
def autRun {S : Type} (δ : Nat → S → Bool × Bool → S) (s₀ : S) {N : Nat} (a A : BitVec N) :
    Nat → S
  | 0 => s₀
  | n + 1 => δ n (autRun δ s₀ a A n) (a.getLsbD n, A.getLsbD n)

/-- Add `c` to the count of state `s` in an association list. -/
def addEntry {S : Type} [DecidableEq S] (s : S) (c : Nat) : List (S × Nat) → List (S × Nat)
  | [] => [(s, c)]
  | e :: L => if e.1 = s then (e.1, e.2 + c) :: L else e :: addEntry s c L

/-- One level of the dynamic program: every entry `(s, c)` sends `c` to each of its four successors. -/
def dpStep {S : Type} [DecidableEq S] (δ : Nat → S → Bool × Bool → S) (n : Nat) :
    List (S × Nat) → List (S × Nat)
  | [] => []
  | e :: L =>
    addEntry (δ n e.1 (false, false)) e.2 <| addEntry (δ n e.1 (false, true)) e.2 <|
      addEntry (δ n e.1 (true, false)) e.2 <| addEntry (δ n e.1 (true, true)) e.2 <|
        dpStep δ n L

def dpTable {S : Type} [DecidableEq S] (δ : Nat → S → Bool × Bool → S) (s₀ : S) :
    Nat → List (S × Nat)
  | 0 => [(s₀, 1)]
  | n + 1 => dpStep δ n (dpTable δ s₀ n)

/-- Total count of the entries whose state satisfies `P`. -/
def wcount {S : Type} (P : S → Bool) : List (S × Nat) → Nat
  | [] => 0
  | e :: L => (if P e.1 then e.2 else 0) + wcount P L

/-- The pair automaton `(R_false, R_true)`. -/
def pairStep (n : Nat) (s : Finset (Bool × Bool) × Finset (Bool × Bool)) (aA : Bool × Bool) :
    Finset (Bool × Bool) × Finset (Bool × Bool) :=
  (carryStep n s.1 aA, carryStep n s.2 aA)

def pairStart : Finset (Bool × Bool) × Finset (Bool × Bool) := ({(false, false)}, {(false, true)})

def paperB (s : Finset (Bool × Bool) × Finset (Bool × Bool)) : Bool :=
  decide (s.1.Nonempty ∨ s.2.Nonempty)

def exactB (s : Finset (Bool × Bool) × Finset (Bool × Bool)) : Bool :=
  decide (s.2.Nonempty ∨ (false, false) ∈ s.1 ∨ (false, true) ∈ s.1)

/-- Parity of the set bits of a 64-bit word. -/
def parity64 (x : u64) : Bool := (List.range 64).foldr (fun i b => x.getLsbD i ^^ b) false

/-- A GF(2)-linear decoder: entry `(p, wl, wh)` sets bit `p` to `parity (wl &&& y.1) ⊕ parity (wh &&& y.2)`. -/
def decode (ms : List (Nat × u64 × u64)) (y : u64 × u64) : u64 :=
  ms.foldr (fun e acc =>
    (if parity64 (e.2.1 &&& y.1) ^^ parity64 (e.2.2 &&& y.2) then BitVec.twoPow 64 e.1 else 0) ^^^ acc) 0

def decLoMasks : List (Nat × u64 × u64) :=
  [(1, 0x0005000000020000, 0x0280200000005000), (2, 0x0008000000040000, 0x0400400000008000),
   (3, 0x0010000000080000, 0x0800800000010000), (4, 0x0020000000100000, 0x1001000000020000),
   (5, 0x0040000000200000, 0x2002000010040000), (6, 0x0080000000400000, 0x4004000020080000),
   (7, 0x0100000000800000, 0x8008000040100000), (8, 0x0200000001000000, 0x0010000080200001),
   (9, 0x0400000002000000, 0x0020000100400002)]

def decHiMasks : List (Nat × u64 × u64) :=
  [(0, 0x0000000000000000, 0x0800000014000000), (1, 0x0005000000020000, 0x1280200028005000),
   (2, 0x0008000000040000, 0x2400400040008000), (3, 0x0010000000080000, 0x4800800080010000),
   (4, 0x0020000000100000, 0x9001000100020000), (5, 0x0040000000200000, 0x2002000210040001),
   (6, 0x0080000000400000, 0x4004000420080002), (7, 0x0100000000800000, 0x8008000840100004),
   (8, 0x0200000001000000, 0x0010001080200009), (9, 0x0400000002000000, 0x0020002100400012)]
```

Notation used below: `Gl := kGolden.setWidth 27`, `Gh := (kGolden >>> 30).setWidth 27`,
`R_g(a, A, n) := carryRunFrom {(false, g)} a A n`, `prefix s := ((aLo s).setWidth 27, (aHi s).setWidth 27)`.
Useful exact core shapes (probed):
`getLsbD_add : i < w → (x + y).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ carry i x y false))`,
`getLsbD_add_add_bool : i < w → (x + y + setWidth w (ofBool c)).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ carry i x y c))`,
`carry_succ : carry (i+1) x y c = (x.getLsbD i).atLeastTwo (y.getLsbD i) (carry i x y c)`,
`carry_zero : carry 0 x y c = c`, `Bool.atLeastTwo a b c = (a && b || a && c || b && c)` (reducible, so
`carryOut x g k = Bool.atLeastTwo x g k` holds by `rfl`), `getLsbD_ushiftRight : (x >>> i).getLsbD j = x.getLsbD (i + j)`,
`getLsbD_setWidth : (setWidth m x).getLsbD i = (decide (i < m) && x.getLsbD i)`,
`getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`,
`getLsbD_cons : (cons b x).getLsbD i = if i = n then b else x.getLsbD i`, `cons_msb_setWidth`, `msb_cons`,
`setWidth_cons`, `setWidth_xor`, `setWidth_add (h : i ≤ w)`, `setWidth_mul (h : i ≤ w)`, `eq_of_getLsbD_eq`,
`of_length_zero : x = 0#0` (for `x : BitVec 0`), `Finset.card_equiv`, `Finset.card_union_of_disjoint`,
`Finset.card_map`, `Finset.card_image_of_injOn`, `Finset.card_image_le`, `Finset.card_product`,
`Finset.card_le_card`, `Finset.card_le_two`, `Finset.union_product`, `Finset.filter_union`,
`Finset.image_union`, `Finset.insert_eq`, `Finset.union_nonempty`, `Finset.filter_congr`.

### 3.1 LowBitPropagation

1. [s1] [LEMMA] mul_setWidth_iff_of_mul_eq_one : `theorem mul_setWidth_iff_of_mul_eq_one (m m' : u64) (hm : m * m' = 1) (r : Nat) (c c' : u64) : c.setWidth r = c'.setWidth r ↔ (c * m).setWidth r = (c' * m).setWidth r`

   *Proof sketch.* Forward lemma `F` (for an arbitrary multiplier `m`): `c.setWidth r = c'.setWidth r →
   (c * m).setWidth r = (c' * m).setWidth r`. Case `r ≤ 64`: rewrite both sides with
   `BitVec.setWidth_mul _ _ hr` (`(x * y).setWidth r = x.setWidth r * y.setWidth r`) and then with the
   hypothesis. Case `r > 64`: from `congrArg BitVec.toNat h` and `toNat_setWidth`, `c.toNat % 2^r =
   c'.toNat % 2^r`; both mods are the identity since `c.toNat < 2^64 ≤ 2^r` (`isLt`,
   `Nat.pow_le_pow_right`, `Nat.mod_eq_of_lt`), so `c = c'` (`eq_of_toNat_eq`) and the goal is `rfl`.
   Backward: apply `F` with multiplier `m'` to `c * m`, `c' * m`, getting
   `(c * m * m').setWidth r = (c' * m * m').setWidth r`, and simplify `c * m * m' = c * (m * m') = c * 1 = c`
   (`BitVec.mul_assoc`, `hm`, `BitVec.mul_one`; normalize `1` vs `1#64` with `BitVec.ofNat_eq_ofNat` if
   needed). No hypothesis on `r` is needed.

2. [s2] [LEMMA] xorShift27_setWidth_propagate : `theorem xorShift27_setWidth_propagate (r : Nat) (b b' : u64) (h27 : b.setWidth 27 = b'.setWidth 27) (hr : (xorShift 27 b).setWidth r = (xorShift 27 b').setWidth r) : b.setWidth (27 + r) = b'.setWidth (27 + r)`

   *Proof sketch.* It suffices (`eq_of_getLsbD_eq`, `getLsbD_setWidth`) to show
   `∀ i < 27 + r, b.getLsbD i = b'.getLsbD i`; prove it by `Nat.strong_induction_on i`.
   If `i < 27`: apply `congrArg (·.getLsbD i)` to `h27`; `getLsbD_setWidth` gives
   `(decide (i < 27) && b.getLsbD i) = (decide (i < 27) && b'.getLsbD i)`, so the bits agree.
   If `27 ≤ i`: put `j := i - 27`, so `j < r` and `j < i`. From `hr` at bit `j`:
   `(xorShift 27 b).getLsbD j = (xorShift 27 b').getLsbD j`; unfolding `xorShift` with `getLsbD_xor` and
   `getLsbD_ushiftRight` this is `(b.getLsbD j ^^ b.getLsbD (27 + j)) = (b'.getLsbD j ^^ b'.getLsbD (27 + j))`.
   The induction hypothesis at `j` gives `b.getLsbD j = b'.getLsbD j`; cancel it (`Bool.xor_right_inj`)
   and use `27 + j = i`. No bound `r ≤ 37` is needed: for indices `≥ 64` both sides are `false`
   (this generality is free, and verified numerically for `r ∈ {38, 40, 50, 64, 90}` in §5).

3. [s3] [ELEM] LowBitPropagation from s1 and s2.

   Constants: `hM1 : kMix1 * 0x96DE1B173F119089#64 = 1` and `hM2 : kMix2 * 0x319642B2D24D8EC3#64 = 1`, both
   by `decide +kernel` (or `rfl`; `BitVec.mul` is `ofNat 64 (x.toNat * y.toNat)`, evaluated with GMP).
   Part (b): `fun r c c' => mul_setWidth_iff_of_mul_eq_one kMix2 _ hM2 r c c'`.
   Part (a): `intro r _ a a' h27 hr`. `mixTail a = xorShift 27 (a * kMix1) * kMix2` by `rfl`. Put
   `b := a * kMix1`, `b' := a' * kMix1`.
   - `hc : (xorShift 27 b).setWidth r = (xorShift 27 b').setWidth r := (s1 kMix2 _ hM2 r _ _).mpr hr`;
   - `hb : b.setWidth 27 = b'.setWidth 27 := (s1 kMix1 _ hM1 27 a a').mp h27`;
   - `hb' : b.setWidth (27 + r) = b'.setWidth (27 + r) := s2 r b b' hb hc`;
   - conclude with `(s1 kMix1 _ hM1 (27 + r) a a').mpr hb'`.

### 3.2 The 64-bit → 27-bit reduction and the automaton semantics

4. [s4] [LEMMA] seedPrefix_image_eq : `theorem seedPrefix_image_eq : (Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)) = ((Finset.univ : Finset (BitVec 27 × BitVec 27 × Bool)).filter fun t => t.2.2 = true ∨ BitVec.carry 27 t.1 (kGolden.setWidth 27) false = false).image fun t => prefixMap t.1 t.2.1 t.2.2`

   *Proof sketch.* Core identity (prove first, for an arbitrary `x : u64`):
   `(K) ((xorShift 30 x).setWidth 27, (xorShift 30 (x + kGolden)).setWidth 27) =
        prefixMap (x.setWidth 27) ((x >>> 30).setWidth 27) (BitVec.carry 30 x kGolden false)`.
   - First component: `BitVec.setWidth_xor`.
   - Second component: `setWidth_xor` splits it into `(x + G).setWidth 27 ^^^ ((x + G) >>> 30).setWidth 27`.
     `(x + G).setWidth 27 = x.setWidth 27 + G.setWidth 27` is `setWidth_add _ _ (by omega)`. For the high
     part prove `((x + G) >>> 30).setWidth 27 = (x >>> 30).setWidth 27 + (G >>> 30).setWidth 27 +
     (BitVec.ofBool c).setWidth 27` with `c = carry 30 x G false` by `eq_of_toNat_eq`: with
     `n := x.toNat < 2^64`, `g := kGolden.toNat = 11400714819323198485`, the left side is
     `((n + g) % 2^64 / 2^30) % 2^27` (`toNat_setWidth`, `toNat_ushiftRight`, `Nat.shiftRight_eq_div_pow`,
     `toNat_add`), the right side is `((n / 2^30 % 2^27 + g / 2^30 % 2^27) % 2^27 + c.toNat % 2^27) % 2^27`
     (`toNat_add`, `toNat_setWidth`, `toNat_ofBool`), and `c = decide (n % 2^30 + g % 2^30 ≥ 2^30)` by
     unfolding `BitVec.carry`. After `cases` on that decide, `omega` closes it (all divisions and moduli are
     by numerals). *Alternative bitwise route:* by `eq_of_getLsbD_eq`, bit `i < 27` of the left side is
     `x_{30+i} ⊕ G_{30+i} ⊕ carry (30+i) x G false` (`getLsbD_ushiftRight`, `getLsbD_add`) and of the right
     side is `xh_i ⊕ Gh_i ⊕ carry i xh Gh c` (`getLsbD_add_add_bool`); `carry (30+i) x G false = carry i xh Gh c`
     by induction on `i` using `carry_succ`, `carry_zero` and `xh_j = x_{30+j}`, `Gh_j = G_{30+j}`.

   `⊆`: for a seed `s` let `x := s ^^^ kSilver`; `aLo s = xorShift 30 x` and
   `aHi s = xorShift 30 (x + kGolden)` by `rfl`, so (K) gives `prefix s = prefixMap xl xh c` with
   `xl = x.setWidth 27`, `xh = (x >>> 30).setWidth 27`, `c = carry 30 x G false`. Validity: if `c = false`
   then `carry 27 xl Gl false = false`. Indeed `carry 27 xl Gl false = decide (n % 2^27 + g % 2^27 ≥ 2^27)`
   (`toNat_setWidth`, `Nat.mod_mod`), `g % 2^30 = g % 2^27 + 7·2^27` (numeral fact: bits 27..29 of `G` are
   `111`), and `n % 2^30 ≥ n % 2^27`; so `n % 2^27 + g % 2^27 ≥ 2^27` would give
   `n % 2^30 + g % 2^30 ≥ 2^30`, i.e. `c = true`. `omega` after unfolding.

   `⊇`: given `(xl, xh, c)` valid, put `N := xl.toNat + 2^27 * c.toNat + 2^30 * xh.toNat` (so
   `N < 2^57`), `x := BitVec.ofNat 64 N`, `s := x ^^^ kSilver`; then `s ^^^ kSilver = x`
   (`xor_assoc`, `xor_self`, `xor_zero`) and `x.toNat = N` (`toNat_ofNat`, `Nat.mod_eq_of_lt`). By `toNat`
   + `omega`: `x.setWidth 27 = xl` (`N % 2^27 = xl.toNat`), `(x >>> 30).setWidth 27 = xh`
   (`N / 2^30 % 2^27 = xh.toNat`, using `xl.toNat + 2^27 c < 2^30`), and `carry 30 x G false = c`
   (`N % 2^30 = xl.toNat + 2^27 c`; if `c = 1` the sum with `g % 2^30 = g % 2^27 + 7·2^27` is `≥ 2^30`; if
   `c = 0` validity gives `xl.toNat + g % 2^27 < 2^27`, hence the sum is `< 2^30`). Then (K) gives
   `prefix s = prefixMap xl xh c`, so the triple's image lies in the left side (`mem_image_of_mem`).

5. [s5] [LEMMA] mem_carryRunFrom_iff : `theorem mem_carryRunFrom_iff (g : Bool) (a A : BitVec 27) (n : Nat) (hn : n ≤ 27) (t : Bool × Bool) : t ∈ carryRunFrom {(false, g)} a A n ↔ ∃ xl xh : BitVec 27, (∀ i < n, a.getLsbD i = (prefixMap xl xh g).1.getLsbD i ∧ A.getLsbD i = (prefixMap xl xh g).2.getLsbD i) ∧ t = (BitVec.carry n xl (kGolden.setWidth 27) false, BitVec.carry n xh ((kGolden >>> 30).setWidth 27) g)`

   *Proof sketch.* Helper facts (all short):
   - (H1) `t ∈ carryStep i K aA ↔ ∃ k ∈ K, ∃ xb, (carryTransition i k xb).1 = aA ∧ (carryTransition i k xb).2 = t`
     — `simp [carryStep, Finset.mem_image, Finset.mem_filter, Finset.mem_product]`.
   - (H2) bit formulas, for `i < 27`: `(prefixMap xl xh g).1.getLsbD i = (xl.getLsbD i ^^ xh.getLsbD i)` and
     `(prefixMap xl xh g).2.getLsbD i = ((xl.getLsbD i ^^ (kGolden.getLsbD i ^^ carry i xl Gl false)) ^^
     (xh.getLsbD i ^^ (kGolden.getLsbD (i + 30) ^^ carry i xh Gh g)))` — `getLsbD_xor`, `getLsbD_add`,
     `getLsbD_add_add_bool`, and `Gl.getLsbD i = kGolden.getLsbD i`, `Gh.getLsbD i = kGolden.getLsbD (30 + i)`
     (`getLsbD_setWidth`, `getLsbD_ushiftRight`, `i < 27`).
   - (H3) `carry` sees only lower bits: `(∀ j < i, x.getLsbD j = x'.getLsbD j) → carry i x y c = carry i x' y c`
     — induction on `i` with `carry_zero`, `carry_succ`.
   - (H4) bit replacement: `setBit x n b := x ^^^ (if x.getLsbD n = b then 0 else BitVec.twoPow 27 n)`
     satisfies, for `n < 27`, `(setBit x n b).getLsbD i = if i = n then b else x.getLsbD i`
     (`getLsbD_xor`, `getLsbD_twoPow`, case split).
   - `carryOut x g k = Bool.atLeastTwo x g k` by `rfl`.

   Induction on `n` (the hypothesis `n ≤ 27` gives `n < 27` in the step).
   - `n = 0`: `carryRunFrom _ _ _ 0 = {(false, g)}`; the right side reduces (vacuous agreement,
     `carry_zero`) to `t = (false, g)`; take `xl = xh = 0` for `→`. `Finset.mem_singleton`.
   - `←`, step `n → n+1`: given `xl, xh` agreeing below `n+1` and `t = (carry (n+1) …, carry (n+1) …)`, the
     pair `k := (carry n xl Gl false, carry n xh Gh g)` lies in `R_g(n)` by the IH (agreement below `n`).
     Take `xb := (xl.getLsbD n, xh.getLsbD n)` in (H1): the emitted pair is
     `(xl_n ⊕ xh_n, (xl_n ⊕ G_n ⊕ k.1) ⊕ (xh_n ⊕ G_{n+30} ⊕ k.2))`, which by (H2) is
     `((prefixMap xl xh g).1_n, (prefixMap xl xh g).2_n) = (a_n, A_n)`; the next pair is
     `(carryOut xl_n G_n k.1, carryOut xh_n G_{n+30} k.2) = t` by `carry_succ`.
   - `→`, step: from `t ∈ carryStep n (R_g n) (a_n, A_n)`, (H1) gives `k ∈ R_g n` and `xb` with matching
     emission and next pair `t`. The IH gives `xl, xh` agreeing below `n` with
     `k = (carry n xl Gl false, carry n xh Gh g)`. Put `xl' := setBit xl n xb.1`, `xh' := setBit xh n xb.2`.
     By (H4) the bits below `n` are unchanged, so by (H3) `carry j xl' Gl false = carry j xl Gl false` for
     all `j ≤ n` (same for `xh'`), and by (H2) the agreement at every `i < n` survives. At `i = n`, (H2) and
     the emission equation give `a_n` and `A_n`. Finally `carry (n+1) xl' Gl false =
     atLeastTwo xb.1 G_n k.1 = (carryTransition n k xb).2.1 = t.1` by `carry_succ`, and likewise `t.2`.

6. [s6] [ELEM] Union and bridge facts.

   (a) `carryStep_union : carryStep i (K ∪ K') aA = carryStep i K aA ∪ carryStep i K' aA` —
   `unfold carryStep; rw [Finset.union_product, Finset.filter_union, Finset.image_union]`.
   (b) `carryRun_eq_union : carryRun a A n = carryRunFrom {(false,false)} a A n ∪ carryRunFrom {(false,true)} a A n`
   — induction on `n`. Base: `{(false,false), (false,true)} = {(false,false)} ∪ {(false,true)}` is
   `Finset.insert_eq _ _`. Step: unfold `carryRun`, `carryRunFrom`, rewrite with the IH and (a).
   (c) `autRun_pairStep : autRun pairStep pairStart a A n = (carryRunFrom {(false,false)} a A n, carryRunFrom {(false,true)} a A n)`
   for `a A : BitVec 27` — induction on `n`: base `rfl`; step `simp only [autRun, carryRunFrom, pairStep, ih]`.

7. [s7] [ELEM] Completeness, `∀ s, prefix s ∈ paperAccepted`.

   Fix `s`; `prefix s ∈ univ.image prefix` (`mem_image_of_mem`, `mem_univ`); rewrite with s4 and obtain
   `⟨(xl, xh, c), -, hpm : prefixMap xl xh c = prefix s⟩` (`Finset.mem_image`). Apply s5 (`←`) with
   `g := c`, `n := 27`, witnesses `xl, xh`: the agreement for `i < 27` holds because
   `prefixMap xl xh c = prefix s` (rewrite `← hpm`), and `t := (carry 27 xl Gl false, carry 27 xh Gh c)`, so
   `t ∈ R_c(prefix s, 27)`. By s6(b), `carryRun … 27 = R_false ∪ R_true ⊇ R_c` (`cases c`;
   `Finset.mem_union_left/right`), hence nonempty; finish with `Finset.mem_filter`, `mem_univ`.

### 3.3 Counting

8. [s8] [LEMMA] card_filter_autRun : `theorem card_filter_autRun {S : Type} [DecidableEq S] (δ : Nat → S → Bool × Bool → S) (s₀ : S) (P : S → Bool) (N : Nat) : (Finset.univ.filter fun p : BitVec N × BitVec N => P (autRun δ s₀ p.1 p.2 N) = true).card = wcount P (dpTable δ s₀ N)`

   *Proof sketch.* Induction on `N`, generalizing `P`.
   - (D1) `wcount P (addEntry s c L) = (if P s then c else 0) + wcount P L` — induction on `L`; in the
     matching case `e.1 = s` and `(if P e.1 then e.2 + c else 0) = (if P s then c else 0) + (if P e.1 then e.2 else 0)`.
   - (D2) `wcount P (dpStep δ n L) = wcount (fun s => P (δ n s (false,false))) L + wcount (fun s => P (δ n s (false,true))) L
     + wcount (fun s => P (δ n s (true,false))) L + wcount (fun s => P (δ n s (true,true))) L` — induction on
     `L` with (D1), then `omega`/`ring_nf` on naturals.
   - (D3) for `a A : BitVec N`, `b B : Bool`: `∀ n ≤ N, autRun δ s₀ (BitVec.cons b a) (BitVec.cons B A) n = autRun δ s₀ a A n`
     (induction on `n`; for `n < N`, `getLsbD_cons` gives `(cons b a).getLsbD n = a.getLsbD n`), hence
     `autRun δ s₀ (cons b a) (cons B A) (N+1) = δ N (autRun δ s₀ a A N) (b, B)` (`getLsbD_cons` at `i = N`).
   - (D4) the equivalence `e : Bool × Bool × (BitVec N × BitVec N) ≃ BitVec (N+1) × BitVec (N+1)`,
     `e (b, B, a, A) = (cons b a, cons B A)`, inverse `(x, X) ↦ (x.msb, X.msb, x.setWidth N, X.setWidth N)`;
     `left_inv` by `msb_cons`, `setWidth_cons`; `right_inv` by `cons_msb_setWidth`.
   - (D5) for a fintype `Y` and decidable `Q : Bool × Y → Prop`:
     `(univ.filter Q).card = (univ.filter fun y => Q (false, y)).card + (univ.filter fun y => Q (true, y)).card`
     — write `univ.filter Q` as the union of the `Finset.map`s of the two fibres under the embeddings
     `y ↦ (false, y)`, `y ↦ (true, y)`; they are disjoint (first coordinates differ);
     `card_union_of_disjoint`, `card_map`.
   - Base `N = 0`: every `p : BitVec 0 × BitVec 0` equals `(0#0, 0#0)` (`of_length_zero`), so `univ` has
     card 1 (`Finset.card_eq_one`), `autRun … 0 = s₀`, and the filter is `univ` or `∅` according to `P s₀`;
     the right side is `(if P s₀ then 1 else 0) + 0`.
   - Step: by `Finset.card_equiv e.symm` (membership: `Q (e (e.symm p)) = Q p`) and (D3), the left side at
     `N+1` is the card of `{(b, B, a, A) | P (δ N (autRun δ s₀ a A N) (b, B)) = true}`; (D5) twice splits it
     into four cards `{(a, A) | P_σ (autRun δ s₀ a A N) = true}` with `P_σ s := P (δ N s σ)`,
     `σ = (false,false), (false,true), (true,false), (true,true)`; the IH for each `P_σ` and (D2) for
     `L = dpTable δ s₀ N` finish (`dpTable (N+1) = dpStep δ N (dpTable N)` by definition).

9. [s9] [LEMMA] dpTable_pair_values : `theorem dpTable_pair_values : wcount paperB (dpTable pairStep pairStart 27) = 42235816407968 ∧ wcount exactB (dpTable pairStep pairStart 27) = 32093389114384`

   *Proof sketch.* A closed computation: the table has at most 9 entries at every level (§4, Table 2), so
   the whole evaluation is about `27 × 9 × 4 × 2 ≈ 2000` calls of `carryStep` on sets of size `≤ 4` plus
   `≈ 9000` equality tests of pairs of such sets. First try `constructor <;> decide +kernel` (no axioms
   beyond the standard ones; GMP-accelerated `Nat` arithmetic for the 14-digit counts). If the kernel is too
   slow on `Finset` (Multiset quotients), use the fallback: encode `K : Finset (Bool × Bool)` by its four
   membership bits `enc K : Bool × Bool × Bool × Bool` (injective: `Finset.ext` over the four elements of
   `Bool × Bool`), define `codeStep i (e) aA` by the same `∃ k ∈ K, ∃ xb, …` formula as (H1) of s5 written as
   a `Bool` expression over the 4 × 4 combinations, prove `enc (carryStep i K aA) = codeStep i (enc K) aA`
   (by (H1) and `Finset.mem_*`, or by `decide +kernel` over the 16 sets × 4 letters × the 4 values of
   `(G_i, G_{i+30})`), prove that `List.map (Prod.map (enc × enc) id)` commutes with `addEntry`, `dpStep`,
   `dpTable` for an injective encoding, transport `paperB`/`exactB` to codes, and evaluate the code table
   with `decide +kernel`. A third option is a certificate: state the 28 tables explicitly and check each
   `dpStep` level separately with `decide +kernel`.

10. [s10] [ELEM] `paperAccepted.card = 42235816407968`.

    `have : paperAccepted = univ.filter fun p => paperB (autRun pairStep pairStart p.1 p.2 27) = true` by
    `Finset.filter_congr`: for each `p`, rewrite with s6(c), s6(b), unfold `paperB`, `decide_eq_true_iff`,
    and `Finset.union_nonempty` (`(R_f ∪ R_t).Nonempty ↔ R_f.Nonempty ∨ R_t.Nonempty`). Then
    `rw [this, card_filter_autRun, dpTable_pair_values.1]`.

11. [s11] [ELEM] Exact set, as a root-local `have` in exactly this form (its left side is verbatim the
    expression inside `ExactPrefixCount`, so s12 can `rw` with it):
    `(Finset.univ.image fun s : u64 => ((aLo s).setWidth 27, (aHi s).setWidth 27)) = Finset.univ.filter fun p : BitVec 27 × BitVec 27 => exactB (autRun pairStep pairStart p.1 p.2 27) = true`.

    Rewrite the left side with s4; `ext ⟨a, A⟩`; simp with `Finset.mem_image`, `Finset.mem_filter`,
    `mem_univ`, s6(c), `exactB`, `decide_eq_true_iff`. Two helpers from s5 at `n = 27`:
    (W←) `prefixMap xl xh g = (a, A) → (carry 27 xl Gl false, carry 27 xh Gh g) ∈ R_g(a, A, 27)` (agreement
    from the equation by `congrArg`);
    (W→) `t ∈ R_g(a, A, 27) → ∃ xl xh, prefixMap xl xh g = (a, A) ∧ t = (carry 27 xl Gl false, carry 27 xh Gh g)`
    (agreement for all `i < 27` turns into equality by `Prod.ext` and `eq_of_getLsbD_eq`, in the symmetric form).
    - `→`: from `⟨(xl, xh, c), hv, hpm⟩`. If `c = true`, (W←) gives an element of `R_true`, so
      `R_true.Nonempty`. If `c = false`, `hv` forces `carry 27 xl Gl false = false`, and (W←) gives
      `(false, k) ∈ R_false` with `k = carry 27 xh Gh false`; `cases k` gives `(false,false) ∈ R_false` or
      `(false,true) ∈ R_false`.
    - `←`: if `t ∈ R_true`, (W→) gives `(xl, xh)` with `prefixMap xl xh true = (a, A)`, and the triple
      `(xl, xh, true)` is valid (`Or.inl rfl`). If `(false, k) ∈ R_false` (`k = false` or `true`), (W→) gives
      `(xl, xh)` with `prefixMap xl xh false = (a, A)` and `(false, k) = (carry 27 xl Gl false, _)`, so
      `carry 27 xl Gl false = false` (first projection), and `(xl, xh, false)` is valid (`Or.inr`).

12. [s12] [ELEM] ExactPrefixCount: `unfold ExactPrefixCount; rw [s11, card_filter_autRun, dpTable_pair_values.2]`.

### 3.4 The example observation

13. [s13] [LEMMA] decode_observe : `theorem decode_observe (d D : u64) : d &&& 0x3FE = decode decLoMasks (observe (xorShift 31 d, xorShift 31 D)) ∧ (D ^^^ (d &&& 1)) &&& 0x3FF = decode decHiMasks (observe (xorShift 31 d, xorShift 31 D))`

    *What it says.* Writing `Φ(d, D) := observe (J d, J D)`: bits 1..9 of `d` and bits 1..9 of `D` are
    parities of observed bits, and so is `d₀ ⊕ D₀`; only `d₀` is not determined. The masks are the solution
    of `wᵀ Q = e_p (+ e_{d₀})` for the 64×128 GF(2) matrix `Q` of `Φ` (rank 64; the kernel of `Φ` projects
    onto the low 10+10 bits as `{0, (1,1)}`), computed in `scratch/cert.py`.

    *Proof sketch (linearity + 128 kernel evaluations).*
    - (L1) `Φ` is additive: `Φ (d ^^^ d') (D ^^^ D') = (Φ(d,D).1 ^^^ Φ(d',D').1, Φ(d,D).2 ^^^ Φ(d',D').2)`.
      Use `stateUpdate st = (rotl st.1 49 ^^^ h ^^^ (h <<< 21), rotl h 28)` with `h = st.2 ^^^ st.1` (holds by
      `rfl`, checked in the read-only `Checks.lean`), `xorShift k (x ^^^ y) = xorShift k x ^^^ xorShift k y`
      (`ushiftRight_xor_distrib`, xor AC), `(x ^^^ y) <<< 21 = …` (`shiftLeft_xor_distrib`),
      `rotl (x ^^^ y) r = rotl x r ^^^ rotl y r` for `r ∈ {28, 49}` (by `eq_of_getLsbD_eq`:
      `(rotl x r).getLsbD i = if i < r then x.getLsbD (64 - r + i) else x.getLsbD (i - r)` for `i < 64`, from
      `getLsbD_or`, `getLsbD_shiftLeft`, `getLsbD_ushiftRight`, and `getLsbD_of_ge` for the out-of-range
      disjunct), and `(x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m)` (by `eq_of_getLsbD_eq` with `getLsbD_and`,
      `getLsbD_xor`, `Bool.and_xor_distrib_right`).
    - (L2) `parity64 (x ^^^ y) = (parity64 x ^^ parity64 y)` (induction over the list `List.range 64` with
      `getLsbD_xor` and Bool xor AC), hence `decode ms (y ^^^ y') = decode ms y ^^^ decode ms y'`
      componentwise (induction on `ms`; `(if b ^^ b' then t else 0) = (if b then t else 0) ^^^ (if b' then t else 0)`).
    - (L3) generic extension: if `F : u64 → u64` satisfies `F (x ^^^ y) = F x ^^^ F y` and
      `F (BitVec.twoPow 64 k) = 0` for all `k < 64`, then `F x = 0`. Proof: `F 0 = 0` (`F 0 = F 0 ^^^ F 0`);
      put `x_n := (x.setWidth n).setWidth 64`; `x_0 = 0`, `x_64 = x` (`setWidth_eq`),
      `x_{n+1} = x_n ^^^ (if x.getLsbD n then twoPow 64 n else 0)` for `n < 64` (`eq_of_getLsbD_eq`,
      `getLsbD_setWidth`, `getLsbD_twoPow`); induction on `n`.
    - Apply (L3) to the four functions `d ↦ Δⱼ(d, 0)`, `D ↦ Δⱼ(0, D)` (`j = 1, 2`), where
      `Δ₁(d, D) := (d &&& 0x3FE) ^^^ decode decLoMasks (Φ(d, D))` and
      `Δ₂(d, D) := ((D ^^^ (d &&& 1)) &&& 0x3FF) ^^^ decode decHiMasks (Φ(d, D))`; each is additive by
      (L1), (L2) and the and/xor distributivity above. The 4 × 64 unit-vector hypotheses are closed
      computations: `∀ k < 64, Δ₁ (twoPow 64 k) 0 = 0 ∧ Δ₁ 0 (twoPow 64 k) = 0 ∧ Δ₂ … ∧ Δ₂ …` by
      `decide +kernel` (each instance evaluates one xoroshiro step on a literal and 38 parities of 64 bits).
      Finally `Δⱼ(d, D) = Δⱼ(d, 0) ^^^ Δⱼ(0, D) = 0` and `BitVec.xor_eq_zero_iff` give the two equations.

14. [s14] [ELEM] ExampleLowBitsPinned from s13.

    Fix `y`; put `q₁ := decode decLoMasks y`, `q₂ := decode decHiMasks y`,
    `F e := ((q₁ ^^^ e).setWidth 10, (q₂ ^^^ e).setWidth 10)`. Show the image is contained in
    `({0, 1} : Finset u64).image F`; then its card is `≤ ({0,1}.image F).card ≤ ({0,1} : Finset u64).card ≤ 2`
    (`card_le_card`, `card_image_le`, `card_le_two`). For an element coming from `(d, D)` with
    `observe (xorShift 31 d, xorShift 31 D) = y`, s13 gives `h₁ : d &&& 0x3FE = q₁` and
    `h₂ : (D ^^^ (d &&& 1)) &&& 0x3FF = q₂`. Witness `e := d &&& 1`:
    - `e ∈ {0, 1}`: `cases h0 : d.getLsbD 0`; then `d &&& 1 = 0` resp. `= 1` by `eq_of_getLsbD_eq`,
      `getLsbD_and`, `getLsbD_one` (bit `i` of `1#64` is `decide (i = 0)`).
    - `F e = (d.setWidth 10, D.setWidth 10)`: `Prod.ext`, each by `eq_of_getLsbD_eq` + `getLsbD_setWidth`;
      after rewriting `q₁ ← h₁`, `q₂ ← h₂` and `getLsbD_xor`, `getLsbD_and`, the bit identities are, for `i < 10`,
      `((dᵢ && L_i) ^^ (dᵢ && O_i)) = dᵢ` and `(((Dᵢ ^^ (dᵢ && O_i)) && H_i) ^^ (dᵢ && O_i)) = Dᵢ` with
      `L = 0x3FE`, `O = 1`, `H = 0x3FF`; both hold by `revert`ing the Bool atoms and `decide` over `i < 10`.

### 3.5 End to end and assembly

15. [s15] [LEMMA] endToEnd_of_parts : `theorem endToEnd_of_parts (hLB : LowBitPropagation) (hE : ExactPrefixCount) (hP : ExampleLowBitsPinned) : ExampleEndToEnd`

    *Proof sketch.* Fix `s`, `y := observe (xSetSeed s)`, `T := univ.filter (observe (xSetSeed ·) = y)`,
    `g s' := ((aLo s').setWidth 37, (aHi s').setWidth 37)`,
    `h s' := (((aLo s').setWidth 27, (aHi s').setWidth 27), ((mixTail (aLo s')).setWidth 10, (mixTail (aHi s')).setWidth 10))`,
    `k s' := (h s', g s')`.
    - `(T.image g).card ≤ (T.image k).card`: `T.image g = (T.image k).image Prod.snd` (`Finset.image_image`)
      and `card_image_le`.
    - `(T.image k).card = (T.image h).card`: `Prod.fst` is injective on `T.image k` because `h s₁ = h s₂`
      implies `g s₁ = g s₂` — apply `hLB.1 10 (by norm_num)` to `aLo s₁, aLo s₂` and to `aHi s₁, aHi s₂`
      (`27 + 10` and `37` agree definitionally); then `card_image_of_injOn` and `image_image`.
    - `T.image h ⊆ P ×ˢ E_y` with `P := univ.image prefix` and
      `E_y := (univ.filter fun dD => observe (xorShift 31 dD.1, xorShift 31 dD.2) = y).image fun dD => (dD.1.setWidth 10, dD.2.setWidth 10)`:
      the first coordinate is in `P` by `mem_image_of_mem`; for the second use
      `dD := (mixTail (aLo s'), mixTail (aHi s'))` and
      `xSetSeed s' = (xorShift 31 (mixTail (aLo s')), xorShift 31 (mixTail (aHi s')))` (`rfl`).
    - `card (P ×ˢ E_y) = card P * card E_y ≤ 32093389114384 * 2` (`card_product`, `hE`, `hP y`,
      `Nat.mul_le_mul_left`), and `32093389114384 * 2 = 2 * 32093389114384` (`mul_comm`).

16. [s16] [ELEM] Assembly: `exact ⟨s3, ⟨s7, s10⟩, s12, s14, endToEnd_of_parts s3 s12 s14⟩`.

## 4. Supporting Evidence & Positive Test Cases

All scripts are in `/Users/nguyenhoangan/Documents/GitHub/minecraft/runs/prefix27/nodes/prefix27/scratch/`.

**Table 1: constants.** `kMix1 · 0x96DE1B173F119089 ≡ 1` and `kMix2 · 0x319642B2D24D8EC3 ≡ 1 (mod 2^64)`
(`verify_plan.py`). Bits 27..29 of `G` are `0b111`, and `G mod 2^30 = G mod 2^27 + 7·2^27`
(`adversarial.py`). The values of `(G_i, G_{i+30})` for `i = 0..26` are
`11,00,11,00,10,01,01,01,00,01,11,10,10,11,11,01,01,10,01,11,01,00,11,01,10,10,10`.

**Table 2: the dynamic program** (`dp_states.py`, `dp_tables.py`, and `verify_plan.py`, which runs the
exact `addEntry`/`dpStep`/`dpTable`/`wcount` of §3.0). Reachable pair states per level `1..27`:
`3, 6, 8, 8, 8, 9, 9, …, 9` (max 9; 30 distinct over all levels; 15 distinct component sets). Small levels,
with the pair state written `R_false | R_true` (carry pairs as two bits):

| level | state | count | paper | exact |
|---|---|---|---|---|
| 0 | `{00} \| {01}` | 1 | yes | yes |
| 1 | `{00,11} \| {}` | 1 | yes | yes |
| 1 | `{01,10} \| {}` | 1 | yes | yes |
| 1 | `{} \| {01,11}` | 2 | yes | yes |
| 2 | `{00,01,10} \| {}` | 3 | yes | yes |
| 2 | `{00,11} \| {}` | 1 | yes | yes |
| 2 | `{} \| {00,01}` | 4 | yes | yes |
| 2 | `{} \| {00,11}` | 2 | yes | yes |
| 2 | `{} \| {01,10}` | 2 | yes | yes |
| 2 | `{} \| {}` | 4 | no | no |

Level 1 sanity check by hand (bit 0, `G_0 = G_30 = 1`): from `k = (0,0)` with `xb = (x₀, x₃₀)` the emission
is `(x₀⊕x₃₀, (x₀⊕1)⊕(x₃₀⊕1)) = (x₀⊕x₃₀, x₀⊕x₃₀)`, so only letters `00`, `11` occur from `R_false`;
`aA = 00` gives next carries `{(0,0),(1,1)}`, `aA = 11` gives `{(1,0),(0,1)}`. From `k = (0,1)` the emission is
`(x₀⊕x₃₀, x₀⊕x₃₀⊕1)`, i.e. letters `01`, `10`, each with next set `{(0,1),(1,1)}`. That is exactly the
level-1 rows (counts 1, 1, 2), and the four letters each appear once (total `4 = 4^1`).

Level 27 (all 9 states):

| `R_false \| R_true` | count | paper | exact |
|---|---|---|---|
| `{00,10,11} \| {}` | 4818247560056 | yes | yes |
| `{01,10} \| {}` | 511459619592 | yes | yes |
| `{10,11} \| {}` | 1440600061376 | yes | no |
| `{10} \| {}` | 8701827232208 | yes | no |
| `{} \| {00,10,11}` | 8334599623608 | yes | yes |
| `{} \| {01,10}` | 884722308808 | yes | yes |
| `{} \| {10,11}` | 2491948394432 | yes | yes |
| `{} \| {10}` | 15052411607888 | yes | yes |
| `{} \| {}` | 17972162693074016 | no | no |

Column sums: total `4^27 = 18014398509481984`; paper `42235816407968`; exact `32093389114384` — matching the
problem's constants (and the independent read-only `fsm.py`). The single-state DP on `carryRun` itself gives
the same paper count with 5 states per level.

**Generic DP lemma (s8).** On 200 random automata (1–5 states, width `N ≤ 5`, random predicate), brute
force over all `4^N` word pairs equals `wcount P (dpTable δ 0 N)` in every case (`verify_plan.py`).

**64 → 27 reduction (s4).** 50,000 random seeds: `prefix s = prefixMap xl xh c` with the triple valid;
50,000 random valid triples: the constructed seed `x = xl + 2^27 c + 2^30 xh`, `s = x ⊕ S` has
`prefix s = prefixMap xl xh c` and `carry30(x) = c`. Zero failures. The four `(c, carry27)` combinations
give `carry30 = c ∨ carry27`, exactly as used in the `⊇` direction.

**Automaton semantics (s5).** `←`: 3,000 random `(xl, xh, g)` at `n ∈ {0, 1, 13, 27}`, carries always in
`R_g`. `→`: 9,473 instances `(g, a, A, n, t ∈ R_g)` on accepted pairs; the witness extraction implemented
exactly as in the proof (bit replacement at position `n`) always reproduces the low `n` bits and the
carries `t`. Zero failures. `carryRun = R_false ∪ R_true` on 3,000 random `(a, A, n)`.

**Decoder (s13).** `decode_observe` in exactly the §3.0 form holds on all 128 unit vectors and on 100,000
random `(d, D)`; additivity of `Φ` on 2,000 random pairs; all masks lie inside `loMask`/`hiMask`
(`decoder_check.py`). `cert.py`: rank `Q = 64`, `dim ker Q = 64`, kernel projections onto the low 10+10 bits
are `{(0,0), (1,1)}`; 18 of the 20 low single-bit functionals lie in the row space, and `d₀ ⊕ D₀` does.

**LowBitPropagation (s1-s3).** 20,000 random instances each of part (a), of the xorshift lemma, and of part
(b) for `r ∈ {0, 1, 5, 10, 37, 63, 64, 65, 100}`: zero failures.

## 5. Adversarial Refutation & Falsification Attempts

- **Is the overcount real, and does the plan see it?** `(a, A) = (0x6f09523, 0x6af2251)` is paper-accepted
  (`R_false = {(1,0)}`, `R_true = ∅`), so `exactB` is false. Exhaustive scan of all `2^27` `xl` (with
  `xh = a ⊕ xl`) and both `c`: 0 valid preimages, 512 invalid ones (all with `c = 0`, `carry27 = 1`). This is
  the footnote mechanism, and it confirms s4 and s11 jointly on a hard instance (`exhaust_pair.py`).
- **Boundary `n = 0` in s5:** `R_g(0) = {(false, g)}` and the right side gives `t = (carry 0 …, carry 0 …) = (false, g)`. OK.
- **`n = 27` in s5 and `27 + r` in s2:** the step `n → n+1` only occurs for `n < 27`, so the replaced bit is
  in range; `hn` is needed (for `n > 27` the automaton reads `getLsbD` beyond width 27, which is `false`, and
  the stated equivalence is not intended).
- **`r = 0`:** `setWidth 0` makes every hypothesis trivially true; s1 is `True ↔ True`; LowBitPropagation (a)
  becomes `h27 → h27`. **`r = 37`:** `27 + r = 64`, bits up to 63; s2 is proved for every `r`, so no edge.
  **`r > 64` in part (b):** `setWidth r` is injective, handled by the `r > 64` case of s1; tested at
  `r ∈ {65, 100}`.
- **Is s2 secretly false without `r ≤ 37`?** Tested `r ∈ {38, 40, 50, 64, 90}` (where the conclusion says
  `b = b'`): 0 counterexamples, consistent with `xorShift 27` being a bijection.
- **Is the bound 2 in ExampleLowBitsPinned achieved (i.e. is the certificate not too strong)?** A kernel
  vector with low projection `(1, 1)` exists; for random `(d, D)` the pairs `(0x99, 0x237)` and
  `(0x98, 0x236)` share an observation. So the decoder must leave `d₀` free, as it does; claiming more
  would be false.
- **Does `decode` depend on unobserved bits?** All masks are subsets of `loMask`/`hiMask`, so the decoder
  reads only `observe`'s output.
- **Empty fibres in ExampleLowBitsPinned:** if no `(d, D)` maps to `y` the image is empty, `0 ≤ 2`; the
  proof's inclusion is vacuous.
- **Base case of s8 (`N = 0`):** `BitVec 0 × BitVec 0` has exactly one element (`of_length_zero`), so the
  left side is `if P s₀ then 1 else 0` and the right side is `wcount P [(s₀, 1)] = (if P s₀ then 1 else 0) + 0`.
- **Merging in `addEntry`:** correctness of s8 never uses distinctness of keys (only (D1), a weighted-sum
  identity), so duplicate keys could not break it; the merge only keeps the kernel computation small.
- **Kernel feasibility of s9:** the table has at most 9 entries per level; the risk is the constant factor
  of `Finset` reduction in the kernel, for which s9's sketch gives two fallbacks (bit-vector encoding of
  states, or per-level certificates). Not a falsity risk.
- **Hidden import gap:** `Finset.sum` is absent, so s8 is stated and proved with cardinalities; all
  cited names in §3 were confirmed with `#check` against the problem's exact imports.

## 6. Freshness & Anti-Recycling Audit

This is the first decomposition of the root (Proof Attempts 0, Decomposition Attempts 0; §6 and §9 of the
briefing are empty; `get_accessible_nodes` returns no nodes). No subgoal recycles a failed or retired one,
and no step cites an unproved node from another branch. All eight `[LEMMA]` children (s1, s2, s4, s5, s8,
s9, s13, s15) are new, depend only on the problem file and the §3.0 definitions, and are mutually
independent (none cites another), so all eight can be dispatched at once.

Massive simplification, per child:
- s1: one algebraic fact about multiplication by an invertible constant; no automaton, no counting.
- s2: a 64-bit strong induction on bit positions.
- s4: an arithmetic identity on `toNat` (or a carry-chain induction); no counting, no automaton.
- s5: automaton semantics by induction on `n ≤ 27`; no counting and no 64-bit seeds.
- s8: generic combinatorics, independent of every problem constant.
- s9: a closed kernel computation of two numbers.
- s13: a GF(2)-linear identity reduced to 128 concrete evaluations.
- s15: cardinality bookkeeping that takes the three hard conjuncts as hypotheses.
Each is strictly smaller than the root, which needs all of them plus the glue s3, s6, s7, s10-s12, s14.

## 7. Open Risks

- **s9 (kernel cost).** `decide +kernel` on `Finset`-valued states may be slow because of Multiset
  quotients and `List.dedup`. Falsifier: a kernel timeout. Mitigation in the sketch (encoding or
  per-level certificates); the numbers themselves are triple-checked (two independent Python DPs and the
  read-only `fsm.py`).
- **s13 (additivity of `rotl` and of `observe`).** `rotl` is written with `|||`, not `^^^`; additivity holds
  only because the two shifted parts have disjoint support, which the bitwise lemma for `rotl` handles.
  Falsifier: a bit index where both disjuncts can be true; there is none for `0 < r < 64`. The
  `decide +kernel` unit checks evaluate `next64` through the `StateM` monad; if that unfolding is slow,
  rewrite `stateUpdate` to its explicit form first (it is `rfl`).
- **s8 (equivalence bookkeeping).** The bijection `Bool × Bool × (BitVec N)² ≃ (BitVec (N+1))²` and the
  four-way card split are routine but fiddly; the argument is verified by brute force on 200 random automata.
- **s4 (`omega` on large literals).** The identities involve `kGolden.toNat ≈ 1.1·10^19` and divisions by
  `2^27`, `2^30`, `2^64`; if `omega` struggles, the bitwise route (carry-chain induction) in the sketch
  avoids large-number reasoning entirely.
- **Glue (s7, s10, s11).** Relies on `Finset.filter_congr` with different decidability instances and on
  `27 + 10 ≡ 37` definitionally in s15; both are standard.
