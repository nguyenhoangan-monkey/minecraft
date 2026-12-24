# Blueprint: high59Unranker_1_0_v0
Revision: 1

## 1. Statement

`theorem high59Unranker_1_0_v0 : NoV0Triple → High59Unranker 1 0 42000`

In words: assuming no observation has three consistent members in one `V₀` coset, there is a
`LUTCircuit (64 + digitWidth [2^57, 2]) 59` of `affineLUTCost` at most 42000 that, on input
`(decorationSeed w 1 0, g)` for a suitable guess `g` among `2^58`, outputs `w.extractLsb' 5 59`.

`TwoOfFour.lean` already proves the reduction `high59Unranker_of_twoOfFour` (public, checked by
`#check`):

```
high59Unranker_of_twoOfFour {budget} (circ : LUTCircuit (64 + digitWidth [2 ^ 57, 2]) 59)
  (hcost : circ.program.cost affineLUTCost ≤ budget)
  (hspec : ∀ o g, BitVec.ofFnLE (circ.eval affineLUTInterp (inputWires [2 ^ 57, 2] o g)) =
                  twoOfFour o (guessCoset g) (guessSel g))
  (htri : NoV0Triple) : High59Unranker 1 0 budget
```

So what remains is to **build an explicit circuit for `twoOfFour` that costs at most 42000 and
prove it correct**. `NoV0Triple` is passed straight through and is never used anywhere else.

Calibration. This is an engineering theorem, not a deep one. Every mathematical idea is
elementary: ripple-carry adders, shift-and-add constant multiplication in non-adjacent form,
and three algebraic sharing identities for SplitMix's `mix64` under a 2-bit XOR offset. The
difficulty is volume and keeping the costs exact. A naive circuit (three independent
`decorationSeed` evaluations, about 48k gates) does not fit. The budget is met only by sharing
the two `mix64` computations across the three tested coset members, and the shared design
(simulated at gate level below) costs 35,457 gates. That is harder than any single Mathlib
lemma and comparable in scope to a verified-hardware exercise. It splits naturally into
about 16 separately provable claims: a circuit-to-circuit bridge, the semantic reduction, six
generic word gadgets, two generic BitVec algebra lemmas, four sub-circuit stages and one
assembly. None of them is the goal renamed.

## 2. Strategy

Work in Cslib's **`Synthesis gf2Interp`** calculus (`Cslib.Circuits.Synthesis`): a statement
"`targets` can be computed from `sources` with at most `c` extra XOR/AND/const gates, keeping
everything already built". Sharing is automatic (`Synthesis.comp` keeps every earlier wire) and
costs add. Words are handled as families of bit functions (`wordBits`). Shifts, rotations,
extractions, appends and masking with constants are free, because their bits are existing bit
functions or constants. A word-level `Synthesis` bound for `fastTwoOfFour` (an equivalent,
sharing-friendly form of `twoOfFour`) is turned into a GF(2) circuit by
`Synthesis.exists_circuit_outputs`, and then into an affine-LUT circuit of no larger cost by a
one-to-one gate translation.

The budget is met by the **`V₀`-differential sharing**: the three tested members differ only in
world bits 28, 29, 58, 59. So the first `mix64` input differs only in bits 58..59, and its
first product differs only in bits 58..63. The second product is then one shared 64-bit
multiplication plus a cheap 33-bit correction per member. Because `x₀[28..29] = 0`, adding
`kGolden` always carries into bit 30 for `δ ∈ {1,2,3}`, so the second `mix64` shares its first
product in the same way (36-bit corrections). Source of the sharing design: the user's
`task_v0.md` (Stage 2). The constant multipliers use non-adjacent form (NAF), see
<https://en.wikipedia.org/wiki/Non-adjacent_form>. Both were re-verified locally (Sections 4-5).

The difficulty is **distributed**. The `[CRUX]` tag sits on the `H` stage (s13), which is the
largest sub-circuit (about 19k gates) and needs the only identity that depends on hypotheses
(the carry into bit 30). The `L` stage (s12) uses the same techniques without that hypothesis.

## 3. Proof

0. [s0] [ELEM] Shared definitions. Add the following block verbatim after the problem header
   (it was elaborated in pieces by `#check` probes; all names are currently free).

```lean
/-! ## Word-level synthesis vocabulary -/

/-- The bit functions of a word-valued function of the circuit inputs. -/
def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i

/-- The two constant Boolean functions of the inputs. -/
def constBits (n : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {fun _ => false, fun _ => true}

/-- `X <<< p₀ + X <<< p₁ + ⋯ + X <<< pₖ`, summed left to right: one shift-and-add chain. -/
def shiftSum {w : ℕ} (X : BitVec w) (p₀ : ℕ) (ps : List ℕ) : BitVec w :=
  ps.foldl (fun acc p => acc + (X <<< p)) (X <<< p₀)

/-- Gates of a shift-and-add chain: adding `X <<< p` only touches bits `p, …, w - 1`. -/
def shiftSumCost (w : ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => 5 * (w - p)).sum

/-! ## The function the circuit computes -/

/-- One `next64` output from the state `(lo, hi)`. -/
def xoroOut (lo hi : u64) : u64 :=
  rotl (lo + hi) 17 + lo

/-- Bits `1..59` of the first `nextLongJ ||| 1` from the Xoroshiro state `(lo, hi)`: bits
`0..30` are bits `33..63` of the second output, bits `31..58` are bits `32..59` of the first
output minus the sign bit of the second. -/
def multHi59 (lo hi : u64) : BitVec 59 :=
  let r1 := xoroOut lo hi
  let h := hi ^^^ lo
  let r2 := xoroOut (rotl lo 49 ^^^ h ^^^ (h <<< 21)) (rotl h 28)
  (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++ r2.extractLsb' 33 31

/-- SplitMix input `x₀ = world ^^^ kSilver` of the coset representative. -/
def x0Of (o : u64) (c : BitVec 57) : u64 :=
  worldOf o (cosetRep c) ^^^ kSilver

/-- The consistency test of member `δ` of coset `c`, written through `mix64` and `multHi59`. -/
def matchBit (o : u64) (c : BitVec 57) (δ : BitVec 2) : Bool :=
  multHi59 (mix64 (x0Of o c ^^^ v0World δ)) (mix64 ((x0Of o c ^^^ v0World δ) + kGolden)) ==
    (candidate c δ ^^^ o.extractLsb' 5 59)

/-- `pick` only ever reads its predicate at `1, 2, 3`. -/
def pick3 (m1 m2 m3 t : Bool) : BitVec 2 :=
  pick (fun δ => if δ = 1 then m1 else if δ = 2 then m2 else m3) t

/-- What the circuit outputs. -/
def fastTwoOfFour (o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  candidate c (pick3 (matchBit o c 1) (matchBit o c 2) (matchBit o c 3) t)

/-! ## Input decoding -/

abbrev nIn : ℕ := 64 + digitWidth [2 ^ 57, 2]

def obsOf (x : Fin nIn → Bool) : u64 :=
  BitVec.ofFnLE fun i : Fin 64 => x (Fin.castAdd (digitWidth [2 ^ 57, 2]) i)

def cosetOf (x : Fin nIn → Bool) : BitVec 57 :=
  BitVec.ofFnLE fun i : Fin 57 =>
    x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
      (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm i)))

def selOf (x : Fin nIn → Bool) : Bool :=
  x (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 57))
    (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (Nat.clog_pow 2 1 Nat.one_lt_two).symm⟩ :
      Fin (digitWidth [2]))))
```

   Precedence note (checked): `<<<`/`>>>` bind at 75, `*` at 70, `+`/`-` at 65, `&&&` at 60,
   `^^^` at 58, `|||` at 55, `==` at 50. So `x ^^^ x >>> 30 = x ^^^ (x >>> 30)`, and the
   parentheses around `(… ^^^ v0World δ) + kGolden` are required.

1. [s1] [LEMMA] gf2Circuit_to_lutCircuit : every GF(2) circuit has an affine-LUT circuit with the same evaluation and LUT cost at most its size.

```lean
theorem gf2Circuit_to_lutCircuit {n m : ℕ} (d : Gf2Circuit n m) :
    ∃ c : LUTCircuit n m, c.eval affineLUTInterp = d.eval gf2Interp ∧
      c.program.cost affineLUTCost ≤ d.size
```
   Proof sketch: define `mapProg : Program gf2Sig n g → Program affineLUTSig n g` by structural
   recursion, sending `.gate p ⟨op, wires⟩` to `.gate (mapProg p) ⟨.gate op, wires⟩`. This is
   well typed because `affineLUTSig.Arity (.gate op) = gf2Sig.Arity op` by definition. By
   induction on the program, (a) `(mapProg p).trace affineLUTInterp x = p.trace gf2Interp x`
   (both evaluate `gf2Interp op` on the same argument wires, since
   `affineLUTInterp (.gate op) = gf2Interp op` by definition), and (b)
   `(mapProg p).cost affineLUTCost = g` (`Program.cost_gate`, `affineLUTCost (.gate _) = 1`).
   Take `c := ⟨mapProg d.program, d.outputs⟩`. Then `Circuit.eval` agrees by (a), and the
   cost equals `d.size` by (b).

2. [s2] [LEMMA] decode_inputWires : the decoders read back the observation, coset and selector from `inputWires`.

```lean
theorem decode_inputWires (o : u64) (g : Fin [2 ^ 57, 2].prod) :
    obsOf (inputWires [2 ^ 57, 2] o g) = o ∧
      cosetOf (inputWires [2 ^ 57, 2] o g) = guessCoset g ∧
      selOf (inputWires [2 ^ 57, 2] o g) = guessSel g
```
   Proof sketch: for each word use `BitVec.eq_of_getLsbD_eq`, then `BitVec.getLsbD_ofFnLE`.
   (1) The observation comes from `inputWires_castAdd` (the `RawBits u64 64` instance is
   `⟨id⟩`, so `toBits o = o`). (2) The coset comes from `inputWires_guessCoset` at index
   `Fin.cast _ i`, whose value is `↑i`. (3) The selector comes from `inputWires_guessSel`. All
   three lemmas are public (checked).

3. [s3] [LEMMA] fastTwoOfFour_eq_twoOfFour : the sharing-friendly function equals `twoOfFour`.

```lean
theorem fastTwoOfFour_eq_twoOfFour (o : u64) (c : BitVec 57) (t : Bool) :
    fastTwoOfFour o c t = twoOfFour o c t
```
   Proof sketch. Two ingredients:
   - (3a) `pick p t = pick3 (p 1) (p 2) (p 3) t` for every `p`. Unfold `pick`/`pick3`, then
     `List.filter_congr` on `[1, 2, 3]`: for `δ = 1` the `if` gives `p 1`; for `δ = 2` the
     first test is false (`(2 : BitVec 2) ≠ 1` by `decide`) and the second gives `p 2`; same
     for `δ = 3`.
   - (3b) **consistency identity** (the real content; recommend it as its own `[LEMMA]`):
     for all `o : u64`, `x : BitVec 59`, with `s := worldOf o x ^^^ kSilver`,
     `consistent o x = (multHi59 (mix64 s) (mix64 (s + kGolden)) == x ^^^ o.extractLsb' 5 59)`.

     Route. Do *not* go through `Reduction10`: `mixedParityNormMultipliers` and `multAHi59`
     are `public def` without `@[expose]`, so their bodies are probably not visible, and
     `low5_1_0` and `worldOf_high59` are module-private (`#check` reports unknown identifier).
     Unfold the exposed `Reference` definitions instead:
     - (i) `xSetSeed w = (mix64 s, mix64 (s + kGolden))` by `rfl`.
     - (ii) `decorationSeed w 1 0 = 16 * A ^^^ w` with `A := (nextLongJ.run (xSetSeed w)).1 ||| 1`.
       Use `change` to the `match` form exactly as in `Reduction10.hmult_gen`, then
       `16 * 1 * A + 16 * 0 * B = 16 * A` by `simp` (`mul_one`, `mul_zero`, `add_zero`).
     - (iii) `(nextLongJ.run (lo, hi)).1 = (hi32.signExtend 64 <<< 32) + lo32.signExtend 64`,
       where `hi32 = ((xoroOut lo hi) >>> 32).truncate 32` and
       `lo32 = ((xoroOut lo' hi') >>> 32).truncate 32`, with `h = hi ^^^ lo`,
       `lo' = rotl lo 49 ^^^ h ^^^ (h <<< 21)` and `hi' = rotl h 28`. This holds by `rfl`
       after `next64.run (lo, hi) = (xoroOut lo hi, (lo', hi'))` (`rfl`, as in
       `Reduction10.hnext64_run`).
     - (iv) A `bv_decide` identity in two free `u64` variables `r1, r2` (no multiplication):
       `((((r1 >>> 32).truncate 32).signExtend 64 <<< 32) + ((r2 >>> 32).truncate 32).signExtend 64 ||| 1).extractLsb' 1 59
        = (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++ r2.extractLsb' 33 31`.
     - (v) Rewrite `16 * y = y <<< 4` (`BitVec.shiftLeft_eq_mul_twoPow` and
       `twoPow 64 4 = 16`, `decide`). Then a `bv_decide` identity in free `B : u64`, `o : u64`,
       `x : BitVec 59` (unfold `worldOf`):
       `(((B ||| 1) <<< 4) ^^^ worldOf o x == o) = ((B ||| 1).extractLsb' 1 59 == x ^^^ o.extractLsb' 5 59)`.
       Low bits: `(16·A)[0..3] = 0` and `(16·A)[4] = A[0] = 1`, while
       `worldOf o x` has low bits `o[0..4] ^^^ 16`, so the low 5 bits always match. High
       bits: `world[5..63] = x`.
     - Combine (i)-(v) with `consistent o x = (decorationSeed (worldOf o x) 1 0 == o)`.

   Then `twoOfFour o c t = candidate c (pick3 (consistent o (candidate c 1)) … t)` by (3a).
   Each `consistent o (candidate c δ) = matchBit o c δ` by (3b) and `worldOf_candidate`
   (public): `worldOf o (candidate c δ) ^^^ kSilver = (worldOf o (cosetRep c) ^^^ v0World δ) ^^^ kSilver
   = x0Of o c ^^^ v0World δ` (XOR commutativity and associativity). Note that (3b) holds for
   every `δ`, so no case split is needed.

4. [s4] [LEMMA] synth_xorWord : bitwise XOR of two words costs one gate per bit.

```lean
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w
```
   Proof sketch: `wordBits (A ^^^ B)` is by definition `Set.range f` with
   `f i = fun x => (A x ^^^ B x).getLsbD i`. Apply `Synthesis.family f (fun _ => 1)`. For each
   `i`, `Synthesis.gate Gf2Op.xor (args := ![fun x => (A x).getLsbD i, fun x => (B x).getLsbD i])`;
   both arguments are in the sources (`⟨i, rfl⟩`). The produced function
   `fun x => gf2Interp .xor (fun j => args j x)` is `fun x => (A x).getLsbD i ^^ (B x).getLsbD i`,
   which is `f i` by `BitVec.getLsbD_xor` (`funext`). The cost is `∑ i : Fin w, 1 = w`.

5. [s5] [LEMMA] synth_xorConstWord : XOR with a constant word costs at most one gate per bit.

```lean
theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w
```
   Proof sketch: `Synthesis.family` with `cost i = if K.getLsbD i then 1 else 0`. If the bit
   of `K` is `true`, one XOR gate takes `fun x => (A x).getLsbD i` and `fun _ => true`
   (in `constBits`). Otherwise the bit function is `fun x => (A x).getLsbD i` itself
   (`Synthesis.of_mem`, cost 0). Finish with `Synthesis.mono`, since `∑ cost ≤ w`. The
   special case `K = BitVec.allOnes w` is complement (`BitVec.xor_allOnes`).

6. [s6] [LEMMA] synth_adc : a ripple-carry adder with carry-in costs five gates per bit.

```lean
theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w)
```
   Proof sketch. Write `a_j x = (A x).getLsbD j`, `b_j x = (B x).getLsbD j` and
   `c_j x = BitVec.carry j (A x) (B x) (cin x)`. Core lemmas (checked):
   `BitVec.getLsbD_add_add_bool : i < w → (x + y + setWidth w (ofBool c)).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ carry i x y c))`,
   `BitVec.carry_zero : carry 0 x y c = c`, and
   `BitVec.carry_succ : carry (i+1) x y c = atLeastTwo (x.getLsbD i) (y.getLsbD i) (carry i x y c)`.
   By induction on `k ≤ w`, prove
   `Synthesis s ({c_j | j ≤ k} ∪ {sum bit j | j < k}) (5 * k)`, where `s` is the source set.
   - Base: `c_0 = cin ∈ s`.
   - Step `k → k+1` (`k < w`), five gates: `t = a_k ^^ b_k`, `sum_k = t ^^ c_k`,
     `u = a_k && b_k`, `v = t && c_k`, `c_{k+1} = u ^^ v`. The last uses the identity
     `atLeastTwo a b c = (a && b) ^^ ((a ^^ b) && c)` (8 cases, `decide`). Chain with
     `Synthesis.comp`/`trans` and `Synthesis.gate`.

   Finally restrict to the sum bits (`Synthesis.mono`). The adder `A + B` is the case
   `cin = fun _ => false` (`BitVec.ofBool_false`, `setWidth` of `0`, `BitVec.add_zero`).

7. [s7] [LEMMA] synth_eqWord : an equality test on `w`-bit words costs at most `3w` gates.

```lean
theorem synth_eqWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) {fun x => A x == B x} (3 * w)
```
   Proof sketch: `(A x == B x) = decide (∀ i : Fin w, (A x).getLsbD i = (B x).getLsbD i)`
   (`beq_iff_eq`, `BitVec.eq_of_getLsbD_eq`). Then `e_i = (a_i ^^ b_i) ^^ true` costs 2 gates
   (`true ∈ constBits`), and the AND chain `acc_{k+1} = acc_k && e_k` costs `w - 1` gates
   (induction on the prefix length). For `w = 0` the result is the constant `true`, which is
   already a source. Total `3w - 1 ≤ 3w`.

8. [s8] [LEMMA] synth_subWord : subtraction costs six gates per bit.

```lean
theorem synth_subWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x - B x) (6 * w)
```
   Proof sketch: `A - B = A + ~~~B + (BitVec.ofBool true).setWidth w`
   (`BitVec.sub_eq_add_neg`, `BitVec.neg_eq_not_add`, `setWidth w (ofBool true) = 1#w`,
   which is true also at `w = 0`). Use s5 with `K = allOnes` (`w` gates) for `~~~B`, then s6
   with `cin = fun _ => true` (`5w` gates), composed by `Synthesis.trans`. This needs s5 and
   s6 as `[LEMMA]` dependencies (copy their statements verbatim).

9. [s9] [LEMMA] getLsbD_add_setWidth_shiftLeft : adding a word shifted up by `s` leaves the low `s` bits alone and adds into the high part.

```lean
theorem getLsbD_add_setWidth_shiftLeft {w m s : ℕ} (M : BitVec w) (Y : BitVec m)
    (hsm : s + m = w) (i : ℕ) :
    (M + (Y.setWidth w <<< s)).getLsbD i =
      if i < s then M.getLsbD i else (M.extractLsb' s m + Y).getLsbD (i - s)
```
   Proof sketch, with `Nat` arithmetic: `(Y.setWidth w <<< s).toNat = Y.toNat * 2^s`
   (`< 2^w` because `Y.toNat < 2^m` and `w = s + m`).
   - For `i < s`: `testBit ((M + Y·2^s) % 2^w) i = testBit (M % 2^s) i`, because adding a
     multiple of `2^s` does not change the residue mod `2^s`.
   - For `i ≥ s`: `((M + Y·2^s) % 2^(s+m)) / 2^s = (M / 2^s + Y) % 2^m`
     (`Nat.add_mul_div_right`, `Nat.mod_mul_right_div_self`), and
     `(M.extractLsb' s m).toNat = (M / 2^s) % 2^m`. Then `Nat.testBit` at `i - s`.
   - For `i ≥ w` both sides are `false` (out of range).

10. [s10] [LEMMA] setWidth_shiftLeft_mul : multiplying a word that lives in the top `m` bits only needs the low `m` bits of the multiplier.

```lean
theorem setWidth_shiftLeft_mul {w m s : ℕ} (h : BitVec m) (K : BitVec w) (hsm : s + m = w) :
    (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s
```
   Proof sketch: `BitVec.eq_of_toNat_eq`. The left side is
   `(h·2^s·K) % 2^(s+m) = ((h·K) % 2^m)·2^s` (`Nat.mul_mod_mul_right` after commuting). The
   right side is `(((h·(K % 2^m)) % 2^m)·2^s) % 2^w`, and `(h·(K % 2^m)) % 2^m = (h·K) % 2^m`
   (`Nat.mul_mod`), with `((·) % 2^m)·2^s < 2^w`. Without `s + m = w` it is false (Section 5).

11. [s11] [LEMMA] synth_mulConst : multiplication by a constant `K = P − Q`, with `P` and `Q` given as shift-sum chains, costs both chains plus one subtraction.

```lean
theorem synth_mulConst {n w : ℕ} (X : (Fin n → Bool) → BitVec w) (K : BitVec w)
    (p₀ q₀ : ℕ) (ps qs : List ℕ)
    (hK : shiftSum (1#w) p₀ ps - shiftSum (1#w) q₀ qs = K) :
    Synthesis gf2Interp (wordBits X ∪ constBits n) (wordBits fun x => X x * K)
      (shiftSumCost w ps + shiftSumCost w qs + 6 * w)
```
   Proof sketch. Dependencies: s6, s8, s9 (take them as `[LEMMA]` steps, statements
   verbatim). Two parts.
   - (a) Algebra: `shiftSum X p₀ ps = X * shiftSum 1#w p₀ ps`. Generalize the `foldl`
     accumulator, using `X <<< p = X * (1#w <<< p)` (`BitVec.shiftLeft_eq_mul_twoPow`). So
     `shiftSum X p₀ ps - shiftSum X q₀ qs = X * (P - Q) = X * K` (`mul_sub`, `hK`).
   - (b) Chain synthesis `Synthesis (wordBits X ∪ constBits n) (wordBits (shiftSum X p₀ ps)) (shiftSumCost w ps)`,
     by induction over `ps` with the accumulator generalized. The start `X <<< p₀` is free:
     bit `i` is `false` for `i < p₀` and bit `i - p₀` of `X` otherwise. A step
     `acc ↦ acc + X <<< p` costs `5 * (w - p)`.
     - If `p ≥ w`, then `X <<< p = 0` and the step is free.
     - If `p ≤ w`, then `X <<< p = (X.setWidth (w - p)).setWidth w <<< p` (bit identity).
       By s9 every bit of the new accumulator is either a bit of `acc` (`i < p`) or a bit of
       `acc.extractLsb' p (w - p) + X.setWidth (w - p)`. That sum costs `5 * (w - p)` by s6
       with `cin = fun _ => false`, and its operands' bits are bits of `acc`, of `X`, or
       constants.

   Do both chains (`Synthesis.union`), then subtract with s8 (`6 * w`).

   Instances used by s12-s13, each verified in Python (`hK` and the chain value):

| constant | `w` | `p₀`, `ps` | `q₀`, `qs` | cost |
|---|---|---|---|---|
| `kMix1` | 64 | `0`, `[11,16,18,24,29,32,43,46]` | `3`, `[6,9,13,21,26,34,36,39,51,53,55,62]` | 3664 |
| `kMix2` | 64 | `9`, `[12,16,22,26,28,41,43,46,52,56,58,60,63]` | `0`, `[2,4,20,24,32,34,38,54]` | 3449 |
| `kMix2.setWidth 33` (`0x1133111eb`) | 33 | `9`, `[12,16,22,26,28,32]` | `0`, `[2,4,20,24]` | 918 |
| `kMix1.setWidth 36` (`0xd1ce4e5b9`) | 36 | `0`, `[11,16,18,24,29,32]` | `3`, `[6,9,13,21,26,34]` | 1181 |
| `kMix1.setWidth 6` (`0x39`) | 6 | `0`, `[]` | `3`, `[]` | 36 |

   `hK` for each instance is a closed `BitVec` computation, provable by `decide`. If the
   kernel balks at it, compare `toNat` with `norm_num`. These are NAF digit strings: `P`
   holds the `+1` digits and `Q` the `−1` digits.

12. [s12] [LEMMA] synth_lo3 : the three first `mix64` outputs `mix64 (x₀ ^^^ v0World δ)` for `δ = 1, 2, 3` cost at most 12600 gates together.

```lean
theorem synth_lo3 {n : ℕ} (X0 : (Fin n → Bool) → u64) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 (X0 x ^^^ v0World 1)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 2)) ∪
        wordBits (fun x => mix64 (X0 x ^^^ v0World 3))) 12600
```
   Design. All words below are pointwise in `x`; write `x0 = X0 x`. Masks:
   `m58 = (1#64 <<< 58) - 1` and `mC = ~~~((63#64 <<< 31) ||| (63#64 <<< 58))`.

| word | definition | gadget | gates |
|---|---|---|---|
| `a0` | `x0 ^^^ (x0 >>> 30)` | s4 | 64 |
| `bLow` | `(a0 &&& m58) * kMix1` | s11 (kMix1/64) | 3664 |
| `cBase` | `bLow ^^^ (bLow >>> 27)` | s4 | 64 |
| `dMask` | `(cBase &&& mC) * kMix2` | s11 (kMix2/64) | 3449 |
| per δ: `aHi δ : BitVec 6` | `a0.extractLsb' 58 6 ^^^ δ.setWidth 6` | s5 | 6 |
| `u δ : BitVec 6` | `aHi δ * kMix1.setWidth 6` | s11 (w=6) | 36 |
| `bTop δ : BitVec 6` | `bLow.extractLsb' 58 6 + u δ` | s6 (cin false) | 30 |
| `cMid δ : BitVec 6` | `bLow.extractLsb' 31 6 ^^^ bTop δ` | s4 | 6 |
| `z δ : BitVec 33` | `bTop δ ++ (0#21 ++ cMid δ)` | free | 0 |
| `wz δ : BitVec 33` | `z δ * kMix2.setWidth 33` | s11 (w=33) | 918 |
| `dTop δ : BitVec 33` | `dMask.extractLsb' 31 33 + wz δ` | s6 | 165 |
| `d δ : u64` | `dTop δ ++ dMask.extractLsb' 0 31` | free | 0 |
| `L δ` | `d δ ^^^ (d δ >>> 31)` | s4 | 64 |

   Total `64 + 3664 + 64 + 3449 + 3·(6+36+30+6+918+165+64) = 10916 ≤ 12600`.

   Algebra (for **every** `x0` and `δ`, no hypothesis). Write `y = x0 ^^^ v0World δ`;
   `mix64 y` unfolds by `rfl` into `a = y ^^^ (y >>> 30)`, `b = a * kMix1`,
   `c = b ^^^ (b >>> 27)`, `d = c * kMix2`, and result `d ^^^ (d >>> 31)`.
   - (L1, `bv_decide`, multiplication-free): `y ^^^ (y >>> 30) = (a0 &&& m58) + ((aHi δ).setWidth 64 <<< 58)`.
   - (L2) `((a0 &&& m58) + (aHi.setWidth 64 <<< 58)) * kMix1 = bLow + ((u δ).setWidth 64 <<< 58)`
     (right distributivity and s10 with `m = 6`, `s = 58`).
   - (L3) `bLow + (u.setWidth 64 <<< 58) = bTop δ ++ bLow.extractLsb' 0 58` (s9 bitwise, then
     extensionality).
   - (L4, `bv_decide` in free variables `bTop : BitVec 6`, `bLow : u64`): with
     `b = bTop ++ bLow.extractLsb' 0 58`,
     `b ^^^ (b >>> 27) = (cBase &&& mC) + ((z δ).setWidth 64 <<< 31)`.
   - (L5) Distributivity and s10 (`m = 33`, `s = 31`), then (L6) s9 gives
     `c * kMix2 = d δ`. Hence `L δ = mix64 (x0 ^^^ v0World δ)`.

   Every intermediate word's bits are bits of earlier words or constants, so each gadget's
   source condition is an inclusion. Dependencies: s4, s5, s6, s9, s10, s11.

13. [s13] [LEMMA] [CRUX] synth_hi3 : if `x₀[28..29] = 0`, the three second `mix64` outputs `mix64 ((x₀ ^^^ v0World δ) + kGolden)` for `δ = 1, 2, 3` cost at most 21900 gates together.

```lean
theorem synth_hi3 {n : ℕ} (X0 : (Fin n → Bool) → u64)
    (hpin : ∀ x, (X0 x).extractLsb' 28 2 = 0) :
    Synthesis gf2Interp (wordBits X0 ∪ constBits n)
      (wordBits (fun x => mix64 ((X0 x ^^^ v0World 1) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 2) + kGolden)) ∪
        wordBits (fun x => mix64 ((X0 x ^^^ v0World 3) + kGolden))) 21900
```
   Design. Masks: `m58` as above, `mA = ~~~((63#64 <<< 28) ||| (63#64 <<< 58))`.

| word | definition | gadget | gates |
|---|---|---|---|
| `x1` | `x0 ^^^ (1#64 <<< 28)` | s5 | 64 |
| `S : BitVec 59` | `(x1 &&& m58).setWidth 59 + (kGolden &&& m58).setWidth 59` | s6 (cin false) | 295 |
| `ABase` | `S.setWidth 64 ^^^ (S.setWidth 64 >>> 30)` | s4 | 64 |
| `BMask` | `(ABase &&& mA) * kMix1` | s11 (kMix1/64) | 3664 |
| per δ: `X28 δ : BitVec 2` | `S.extractLsb' 28 2 + (δ - 1)` | s6 | 10 |
| `xh δ : BitVec 6` | `x0.extractLsb' 58 6 ^^^ δ.setWidth 6` | s5 | 6 |
| `XHi δ : BitVec 6` | `xh δ + kGolden.extractLsb' 58 6 + (BitVec.ofBool (S.getLsbD 58)).setWidth 6` | s6 (cin = `S[58]`) | 30 |
| `AMid δ : BitVec 6` | `(S.extractLsb' 30 4 ++ X28 δ) ^^^ XHi δ` | s4 | 6 |
| `z' δ : BitVec 36` | `XHi δ ++ (0#24 ++ AMid δ)` | free | 0 |
| `wz' δ : BitVec 36` | `z' δ * kMix1.setWidth 36` | s11 (w=36) | 1181 |
| `BTop δ : BitVec 36` | `BMask.extractLsb' 28 36 + wz' δ` | s6 | 180 |
| `B δ : u64` | `BTop δ ++ BMask.extractLsb' 0 28` | free | 0 |
| `C δ` | `B δ ^^^ (B δ >>> 27)` | s4 | 64 |
| `D δ` | `C δ * kMix2` | s11 (kMix2/64) | 3449 |
| `H δ` | `D δ ^^^ (D δ >>> 31)` | s4 | 64 |

   Total `64 + 295 + 64 + 3664 + 3·(10+6+30+6+1181+180+64+3449+64) = 19057 ≤ 21900`.

   Algebra, for `x0` with `x0.extractLsb' 28 2 = 0` and `δ ∈ {1, 2, 3}`:
   - (H1, carry identity; `bv_decide`, one call per `δ`, adders only)
     `(x0 ^^^ v0World δ) + kGolden = XHi δ ++ S.extractLsb' 30 28 ++ X28 δ ++ S.extractLsb' 0 28`
     (= `X δ`). Why it holds: `S` adds the low 58 bits of `x(1)` and of `kGolden`. At bits
     28..29 the summands are `δ` and `kGolden[28..29] = 3`, and since `δ ≥ 1` the carry into
     bit 30 is `1` for every `δ`. So bits 30..57 and the carry `S[58]` into bit 58 are shared,
     and bits 28..29 are `S[28..29] + δ − 1`. The hypothesis is necessary (Section 5).
   - (H2, `bv_decide` in free `S : BitVec 59`, `X28 : BitVec 2`, `XHi : BitVec 6`):
     `X ^^^ (X >>> 30) = (ABase &&& mA) + ((z' δ).setWidth 64 <<< 28)`.
   - (H3) Distributivity and s10 (`m = 36`, `s = 28`): `… * kMix1 = BMask + ((wz' δ).setWidth 64 <<< 28)`.
   - (H4) s9 gives `= B δ`. Then `H δ = mix64 ((x0 ^^^ v0World δ) + kGolden)` by unfolding
     `mix64`.

   Dependencies: s4, s5, s6, s9, s10, s11.

14. [s14] [LEMMA] synth_matchBit : the consistency test `multHi59 lo hi == T` costs at most 2150 gates.

```lean
theorem synth_matchBit {n : ℕ} (LO HI : (Fin n → Bool) → u64) (T : (Fin n → Bool) → BitVec 59) :
    Synthesis gf2Interp (wordBits LO ∪ wordBits HI ∪ wordBits T ∪ constBits n)
      {fun x => multHi59 (LO x) (HI x) == T x} 2150
```
   Design, following the definition of `multHi59` literally:
   - `s1 = LO + HI` (s6, 320)
   - `r1 = rotl s1 17 + LO` (s6, 320; `rotl` is free: each bit of `rotl v r` is a bit of `v`
     for `0 < r < 64`)
   - `h = HI ^^^ LO` (s4, 64)
   - `e = rotl LO 49 ^^^ h` (s4, 64)
   - `lo' = e ^^^ (h <<< 21)` (s4, 64)
   - `s2 = lo' + rotl h 28` (s6, 320)
   - `r2 = rotl s2 17 + lo'` (s6, 320)
   - `hiAdj = r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28` (s8, 168;
     the subtrahend's bits are `r2[63]` and constants)
   - `out = hiAdj ++ r2.extractLsb' 33 31` (free)
   - equality with `T` (s7, 177)

   Total `1280 + 192 + 168 + 177 = 1817 ≤ 2150`. Dependencies: s4, s6, s7, s8.

15. [s15] [LEMMA] synth_pickOut : the 2-of-4 output stage costs at most 80 gates.

```lean
theorem synth_pickOut {n : ℕ} (C : (Fin n → Bool) → BitVec 57) (m1 m2 m3 t : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp ({m1, m2, m3, t} ∪ wordBits C ∪ constBits n)
      (wordBits fun x => candidate (C x) (pick3 (m1 x) (m2 x) (m3 x) (t x))) 80
```
   Design. Bit formulas (all 16 cases checked in Python; in Lean `decide` after case splits):
   - `pick3 m1 m2 m3 t` has bit 0 equal to `if t then m3 && (m1 ^^ m2) else m1 || (!m2 && m3)`.
   - Bit 1 is `if t then (m1 && m2) || (m3 && (m1 ^^ m2)) else !m1 && (m2 || m3)`.

   Gates: `x12 = m1^m2`, `t1b0 = m3 & x12`, `t1b1 = (m1 & m2) ^ t1b0` (4);
   `t0b0 = m1 | (m3 ^ (m2 & m3))` (5, using `a | b = a ^ b ^ (a & b)`);
   `y = m2 | m3`, `t0b1 = y ^ (m1 & y)` (5); each mux `f0 ^ (t & (f0 ^ f1))` (3 each, 6).
   `candidate c δ = cosetRep c ^^^ v0Target δ` has bits `c[0..22]`, then `!δ₀`, `!δ₁` at
   23, 24, then `c[i-2]` at 25..58, except bit 53 = `c[51] ^ δ₀` and bit 54 = `c[52] ^ δ₁`.
   That is 4 more gates (NOT by XOR with `true`). Total 24 ≤ 80. No dependencies.

16. [s16] [LEMMA] synth_fastTwoOfFour : the whole circuit, as a synthesis bound on the 59 output bits from the input wires.

```lean
theorem synth_fastTwoOfFour :
    Synthesis gf2Interp (inputs nIn)
      (wordBits fun x => fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)) 42000
```
   Proof sketch, an assembly. Dependencies: s4, s5, s12, s13, s14, s15 (take them as
   `[LEMMA]` steps with verbatim statements). For `x : Fin nIn → Bool` let `O = obsOf x`,
   `C = cosetOf x`, `t = selOf x`, `R = cosetRep C`, and:
   - `rawW = (R.setWidth 64 <<< 5) ||| (O.setWidth 5).setWidth 64`
   - `X0 = x0Of O C`, which equals `rawW ^^^ (kSilver ^^^ 16#64)` (`bv_decide` after
     unfolding `worldOf`)
   - `LOδ = mix64 (X0 ^^^ v0World δ)`, `HIδ = mix64 ((X0 ^^^ v0World δ) + kGolden)`
   - `TB = R ^^^ O.extractLsb' 5 59`, `Tδ = TB ^^^ v0Target δ` (equals
     `candidate C δ ^^^ O.extractLsb' 5 59` by unfolding `candidate`, XOR assoc/comm)
   - `Mδ = (multHi59 LOδ HIδ == Tδ)`, which is `matchBit O C δ` (unfold `matchBit`)
   - output `candidate C (pick3 M1 M2 M3 t) = fastTwoOfFour O C t` (definitional)

   Free inclusions: `wordBits obsOf ⊆ inputs nIn`, `wordBits cosetOf ⊆ inputs nIn` and
   `selOf ∈ inputs nIn` (`BitVec.getLsbD_ofFnLE`); `wordBits R`, `wordBits rawW` and
   `wordBits (O.extractLsb' 5 59)` are all `⊆ inputs nIn ∪ constBits nIn`.

   Chain, using `Synthesis.comp`/`trans` and enlarging sources with `Synthesis.mono`. A
   convenient pattern: `Reach S c := Synthesis gf2Interp (inputs nIn) S c`, with the step
   rule `Reach S a → Synthesis gf2Interp S' T b → S' ⊆ inputs nIn ∪ S → Reach (S ∪ T) (a + b)`.
   - (1) Constants: two `Synthesis.gate (Gf2Op.const b)`, 2 gates.
   - (2) `X0` by s5 on `rawW`, `K = kSilver ^^^ 16#64`: 64.
   - (3) s12 on `X0`: 12600.
   - (4) s13 on `X0`, with `hpin` from `cosetRep_x0_pinned` (public): 21900.
   - (5) `TB` by s4: 59.
   - (6) `Tδ` by s5, three times: 177.
   - (7) s14 three times: 6450.
   - (8) s15 with `m_δ = Mδ`, `t = selOf`, `C = cosetOf`: 80.

   Total `2 + 64 + 12600 + 21900 + 59 + 177 + 6450 + 80 = 41332 ≤ 42000`.

17. [s17] [ELEM] Root assembly. Given s1, s2, s3 and s16:
   - `intro htri`.
   - `obtain ⟨d, hd, hsize⟩ := Synthesis.exists_circuit_outputs (f := fun j x => (fastTwoOfFour (obsOf x) (cosetOf x) (selOf x)).getLsbD j) synth_fastTwoOfFour`
     (`wordBits W` is by definition `Set.range` of exactly this `f`). This gives
     `d : Gf2Circuit nIn 59`, `hd : ∀ x, d.eval gf2Interp x = fun j => (F x).getLsbD j` and
     `hsize : d.size ≤ 42000`.
   - `obtain ⟨c, hc, hcost⟩ := gf2Circuit_to_lutCircuit d`.
   - `exact high59Unranker_of_twoOfFour c (hcost.trans hsize) hspec htri`, where `hspec o g`
     is: rewrite `hc`, `hd`; `BitVec.ofFnLE (fun j => V.getLsbD j) = V`
     (`BitVec.eq_of_getLsbD_eq` with `BitVec.getLsbD_ofFnLE`); `decode_inputWires o g`
     turns `F (inputWires …)` into `fastTwoOfFour o (guessCoset g) (guessSel g)`; then
     `fastTwoOfFour_eq_twoOfFour`.

   (`nIn` is an `abbrev` for `64 + digitWidth [2 ^ 57, 2]`, so `c` has the type the
   reduction expects.)

## 4. Supporting Evidence & Positive Test Cases

All scripts are in `scratch/`, and every number below was printed by them.

**Gate-level simulation (`scratch/gate_sim.py`).** This is a bit-sliced simulator of exactly
the circuit above. Only XOR/AND gates create wires; shifts, rotates, extracts, appends and
masks only reorder wires or insert the two constant wires. It ran on 64 samples (32 built
from real worlds, where the true member is consistent, and 32 random).

| stage | gates (simulated) | lemma bound | slack |
|---|---|---|---|
| constants | 2 | 2 | 0 |
| X0 | 34 | 64 | 30 |
| L (s12) | 10902 | 12600 | 1698 |
| H (s13) | 18980 | 21900 | 2920 |
| T words | 67 | 236 | 169 |
| N, each δ (s14) | 1816 | 2150 | 334 |
| MX (s15) | 24 | 80 | 56 |
| **total** | **35457** | **41332 (sum of bounds)** | **6543 to 42000** |

Output equals `twoOfFour` on **64/64** samples.

**Constant decompositions (`scratch/check_generic.py`).** For all five `(K, w)` rows of s11,
`shiftSum 1 p₀ ps − shiftSum 1 q₀ qs = K` holds exactly, and
`shiftSum X p₀ ps − shiftSum X q₀ qs = X·K` holds on 2000 random `X` each. The costs are
3664, 3449, 918, 1181 and 36, as tabulated. The NAF digits come from the standard recurrence
"digit `2 − (k mod 4)` when `k` is odd".

**Identity checks (`scratch/check_identities.py`, `scratch/check_steps.py`).**

| identity | samples | result |
|---|---|---|
| L sharing: `loFast x0 δ = mix64 (x0 ^^^ v0World δ)`, all `x0`, all `δ ∈ {0..3}` | 80,000 | OK |
| H sharing: `hiFast x0 δ = mix64 ((x0 ^^^ v0World δ)+kGolden)`, pinned `x0`, `δ ∈ {1,2,3}` | 60,000 | OK |
| H1 carry identity (pinned, `δ ∈ {1,2,3}`) | 110,000 | OK |
| L1, L4, H2 with all free variables independent | 50,000 each | OK |
| CI (iv) nextLongJ bit identity, random `r1, r2` | 50,000 | OK |
| CI (v) low/high-bit split of `(16·A ^^^ worldOf o x) = o` (half consistent) | 50,000 | OK |
| s3b consistency identity: 4000 consistent (from real worlds) + 4000 random | 8,000 | OK (4000 positives) |
| `x0Of` pinned bits, `x0Of = rawW ^^^ (kSilver ^^^ 16)`, `worldOf_candidate` | 20,000 | OK |
| `pick3` = `pick` and the explicit mux bit formulas | 16/16 (exhaustive) | OK |
| `fastTwoOfFour = twoOfFour` (random cosets and the true coset of real worlds, both `t`) | 1,200 | OK |
| s9 (SA) on random widths `m, s ≤ 12` | 20,000 | OK |
| s10 (HW) on random widths `m, s ≤ 12` | 20,000 | OK |
| `A − B = A + ~~~B + 1`, widths 0..16 | 5,000 | OK |
| `atLeastTwo a b c = (a∧b) ⊕ ((a⊕b)∧c)` | 8/8 | OK |

**Small worked case of s9 (`w = 4`, `s = 2`, `m = 2`).** Take `M = 1011₂` and `Y = 11₂`.
Then `Y.setWidth 4 <<< 2 = 1100₂` and `M + 1100₂ = 10111₂ mod 16 = 0111₂`. The low 2 bits
are `11`, which are `M`'s. The high part is `M.extractLsb' 2 2 + Y = 10₂ + 11₂ = 01₂ mod 4`,
which matches bits `2..3` of `0111₂` (`01`). Correct.

**Small worked case of s10 (`w = 8`, `s = 5`, `m = 3`, `h = 101₂ = 5`, `K = 0x2B = 43`).**
The left side is `(5·32·43) mod 256 = 6880 mod 256 = 224`. The right side is
`((5·(43 mod 8)) mod 8)·32 = ((5·3) mod 8)·32 = 7·32 = 224`. Correct.

**Lean API confirmed by `#check` (`scratch/probe.lean`):**
- From Cslib: `Synthesis` and its `comp`, `trans`, `union`, `mono`, `gate`, `family`,
  `binary`, `nullary`, `of_subset` and `exists_circuit_outputs`; `inputs`;
  `Circuit.Computes` (`∀ x, c.eval I x = f x`); `Program.cost_gate`.
- From core `BitVec`: `carry_succ`, `carry_zero`, `getLsbD_add_add_bool`, `getLsbD_add`,
  `sub_eq_add_neg`, `neg_eq_not_add`, `shiftLeft_eq_mul_twoPow`, `getLsbD_ofFnLE`,
  `getLsbD_extractLsb'`, `getLsbD_append`, `getLsbD_shiftLeft`, `getLsbD_ushiftRight`,
  `getLsbD_setWidth`, `xor_allOnes`, `ofBool_false`, `toNat_mul`, `toNat_add`.
- Other library lemmas: `Nat.mul_mod_mul_right`, `Nat.clog_pow`, `List.filter_congr`,
  `beq_iff_eq`.
- From this project: `high59Unranker_of_twoOfFour`, `inputWires_guessCoset`,
  `inputWires_guessSel`, `inputWires_castAdd`, `worldOf_candidate`, `cosetRep_x0_pinned`,
  `worldOf_getLsbD_low`.
- The `obsOf`/`cosetOf`/`selOf` bodies, `pick3`, the s6 and s15 statement shapes, s1's
  conjunction and s10's equation all elaborate.
- `worldOf_high59` and `low5_1_0` are **not** accessible (module-private).

## 5. Adversarial Refutation & Falsification Attempts

- **H sharing without the pinned bits.** With `x0[28..29] ≠ 0` the H formula fails for
  `δ = 2` (2000/2000 failures when `x0[28..29] = 1` or `3`, 101/2000 when it is `2`) and for
  `δ = 3` (86/2000, 0/2000, 73/2000). So `hpin` must stay in s13, and the root supplies it
  from `cosetRep_x0_pinned`. For `δ = 0` the formula fails in 85/2000 cases even when pinned,
  which is why s13 only claims `δ = 1, 2, 3` (`pick` never tests `δ = 0`).
- **s10 without `s + m = w`.** With `(m, s, w) = (3, 2, 8)` it fails in 1514/2000 samples,
  so the hypothesis is necessary and is in the statement.
- **Boundary widths.**
  - s6, s7 and s8 at `w = 0`: `BitVec 0` has one element, so `5·0 = 0` gates suffice for
    s6. For s7, `A == B` is the constant `true`, already a source. For s8,
    `setWidth 0 (ofBool true) = 0 = 1#0`.
  - s11 with a position `p ≥ w`: `X <<< p = 0` and the cost term `5·(w − p) = 0`, so the
    claim stays true.
  - s9 with `i ≥ w`: both sides are `false`.
- **Free operations really are free.** The gate simulator gives the free operations no way
  to create gates. A hidden gate would have made the outputs wrong or pushed counts over
  the bounds; neither happened. `rotl v r` for `r ∈ {17, 28, 49}` is a bit permutation of
  `v` (`(v <<< r) ||| (v >>> (64 − r))` with disjoint supports).
- **Budget robustness.**
  - The sum of the stated lemma bounds (41332) is already below 42000. Every stage bound
    has 300 to 2900 gates of slack over its explicit design.
  - Alternatives, under the same gadget bounds:
    - no L sharing: L = 3·(192 + 3664 + 3449) = 21,915, total 46,643 > 42,000. **L
      sharing is necessary.**
    - no H sharing: H ≈ 23,067 (three plain `mix64 (x + kGolden)`), total about 39.7k. That
      fits 42,000 but not the allocation above, and leaves almost no slack for the other
      stages. The plan keeps H sharing, and s13's bound 21,900 forces it.
    - plain binary instead of NAF chains: the six 64-bit multiplications cost 29,460
      instead of 21,124, total 43,962 > 42,000. **NAF (P − Q chains) is necessary.**
- **Visibility traps.** `decorationSeed_1_0_norm` and `high59_eq_obs_xor_multAHi59` are
  stated through `mixedParityNormMultipliers`/`multAHi59`, which are `public def` without
  `@[expose]` and so are likely opaque to importers. s3 therefore avoids them and unfolds
  the `@[expose]` definitions in `Reference.lean` directly.
- **`NoV0Triple` is never needed beyond the reduction.** No claim here depends on it, so
  nothing can break if it is hard to prove; it is a hypothesis of the root only.

## 6. Freshness & Anti-Recycling Audit

This is the first decomposition of this node: §5 shows 0 proof attempts and 0 decomposition
attempts, §6 and §9 are empty, no `findings.md` existed anywhere, and
`get_accessible_nodes` returned no nodes. No step recycles a retired or failed subgoal, and
no step cites an unproved node.

Sibling dependencies within this plan are dependencies, not citations, and the children must
declare them as their own `[LEMMA]` steps with the statements copied verbatim from this file:
- s8 needs s5 and s6.
- s11 needs s6, s8 and s9.
- s12 and s13 each need s4, s5, s6, s9, s10 and s11.
- s14 needs s4, s6, s7 and s8.
- s16 needs s4, s5, s12, s13, s14 and s15.

The DAG is acyclic: gadgets and algebra lemmas, then stages, then assembly, then the root.
Only s1, s2, s3 and s16 are used directly by the root step s17.

## 7. Open Risks

- **s3 (iii) unfolding of the `StateM` code.** `Reduction10` shows `change`/`rfl` works for
  `next64.run` and `nextLongJ.run`, but those proofs are private. The child must redo them.
  If `rfl` is slow, use `simp only [nextLongJ, next64, StateT.run, bind, get, set, pure]`.
- **`bv_decide` scale.**
  - H1 is a 64-bit adder identity with one hypothesis, and L1, L4 and H2 are pure
    XOR/shift identities. All are small for `bv_decide`.
  - CI (iv) has one 64-bit add and one 28-bit subtract.
  - No step asks `bv_decide` to handle a 64-bit multiplication (the AGENTS.md rule):
    multiplications are handled by s10/s11 algebra.
- **`decide` on the `hK` constants (s11 instances).** Kernel evaluation of `foldl` with
  `BitVec` shifts and additions should be fast (GMP-accelerated `Nat`). The fallback is
  `BitVec.eq_of_toNat_eq` with `norm_num`/`simp` arithmetic.
- **Set bookkeeping in s12, s13 and s16.** Many `wordBits` inclusions are needed.
  - Each one is "bit `i` of the new word is bit `j` of an old word, or a constant". Prove
    it with `funext` and the `getLsbD_*` simp set.
  - Using `++` (append) for the assembled words (`b δ`, `d δ`, `z δ`, `B δ`, `X δ`) keeps
    these inclusions trivial (`BitVec.getLsbD_append`).
  - If a child finds a different but equivalent assembly convenient, the stated costs
    still have slack.
- **`selOf`/`cosetOf` index casts (s2).** `inputWires_guessSel` quantifies over any
  `j : Fin (digitWidth [2])`, so the chosen `⟨0, _⟩` is fine. For `cosetOf`, the
  `Fin.cast` index has value `↑i`; `Fin.coe_cast` closes it.
