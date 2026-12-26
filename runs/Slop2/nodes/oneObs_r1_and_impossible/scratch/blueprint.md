# Blueprint: oneObs_r1_and_impossible
Revision: 1

## 1. Statement

Formal target (verbatim from context §2):
```lean
theorem oneObs_r1_and_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (isXor_o : Bool) (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hval : ∀ w : u64, w.getLsbD b.val = (f w && g w)) : False
```

Plain mathematics. Write `o_i(w) := (obs w).getLsbD i`, `w_j := w.getLsbD j`. The seed bit
`w_b` (b ≥ 5) is claimed to equal `f(w) ∧ g(w)` for every `w`, where `f` is one of: an obs bit
`o_i`; the obs gate `o_p ∘ o_q` (∘ = AND or XOR according to `isXor_o`); a seed bit `w_m` with
`m ≠ b`; or `w_a ⊕ Y₀` with `Y₀ ∈ {o_{i₀}, o_p ∘ o_q}`. We derive a contradiction. Since
`w_b = f ∧ g` implies `w_b → f`, it suffices to show `f` is not `true` on all of
`T_b := B_1 ∪ {2^b}`, where `B_1 := { u_r := allOnes ⊕ ofNat r : r < 32 }` (every `u_r` has all
bits ≥ 5 set, so `(u_r)_b = true`). `g` is never inspected.

Hypotheses not used: `hb` is used (for B_1), `ha` is used (case 4), `hab` is used (case 4,
p = q). `hobs` fields used: `pair_00_B1`, `pair_11_B1`, `pair_01_B1` only.

Calibration: this is a textbook-exercise-level case analysis, on par with the private helper
`highBit_ne_bit_and` in `Minecraft/Decoration/Example_1_0.lean` repeated four times. It is
"one solid lemma" with no genuinely separable mathematical claims; all steps are `[ELEM]` and the
plan has no children. The sibling `oneObs_r0_extra_wire_and_forcing` (same flavour, also
all-`[ELEM]`) is of comparable difficulty.

## 2. Strategy

Monotonicity of AND: `w_b = f ∧ g` forces `f(w) = true` at every `w` with `w_b = true`. Test
points: the 32 points of `B_1` (where every bit ≥ 5 is `true`, in particular bits `a` and `b`)
and the single point `2^b` (where only bit `b` is set). Each of the four shapes of `f` is
falsified at one of these points by a pair witness of `DecObsProps11` on `B_1`
(`pair_00_B1` kills obs-only shapes, `pair_11_B1` / `pair_01_B1` kill `w_a ⊕ Y₀` because there
`w_a = true`, so `f = ¬Y₀`), or by `2^b` (kills seed-bit shapes `w_m`, `m ≠ b`, and the
degenerate `w_a ⊕ (o_p ⊕ o_p) = w_a`). Source: parent blueprint
`nodes/card57_oneObs_impossible/scratch/blueprint.md`, step s4, verified line by line here.

## 3. Proof

Notation inside the proof: for `r : Fin 32`, `u r := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`
(this is literally the term appearing in the `pair_*_B1` fields, so rewriting matches
syntactically), and `e := BitVec.twoPow 64 b.val`.

1. [s1] [ELEM] B1_high : for every `r : Fin 32` and every natural `j` with `5 ≤ j` and `j < 64`, `(u r).getLsbD j = true`.

   Proof. `BitVec.getLsbD_xor` rewrites the bit to
   `(BitVec.allOnes 64).getLsbD j ^^ (BitVec.ofNat 64 r.val).getLsbD j`.
   `BitVec.getLsbD_allOnes` turns the first factor into `decide (j < 64)`, which is `true` by
   `decide_eq_true hj64`. `BitVec.getLsbD_ofNat` turns the second into
   `decide (j < 64) && r.val.testBit j`; `r.val < 32 = 2^5 ≤ 2^j`
   (`Nat.pow_le_pow_right (by norm_num) h5j`) gives `r.val < 2^j`, so
   `Nat.testBit_lt_two_pow` makes `r.val.testBit j = false`, then `Bool.and_false`. Result
   `true ^^ false = true` (`Bool.xor_false`). (This is a local copy of the private
   `allOnes_xor_ofNat_getLsbD_true` from `Example_1_0.lean` with `e = 5`; `omega`/`simp` can
   close the arithmetic side conditions.) Apply it with `j = b.val` (side conditions `hb`,
   `b.isLt`) and `j = a.val` (`ha`, `a.isLt`).

2. [s2] [ELEM] twoPow_bits : `e.getLsbD b.val = true`, and for every `m : Fin 64` with `m ≠ b`, `e.getLsbD m.val = false`.

   Proof. `BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`.
   For `j = b.val`: `decide (b.val < 64) = true` (by `b.isLt`) and `decide (b.val = b.val) = true`.
   For `j = m.val`: `b.val ≠ m.val` from `Fin.val_ne_of_ne (Ne.symm hmb)`, so the second
   `decide` is `false`, then `Bool.and_false`. (`simp [BitVec.getLsbD_twoPow, b.isLt,
   Fin.val_ne_of_ne ...]` closes both; local copies of private `twoPow_getLsbD_self` /
   `twoPow_getLsbD_ne`.)

3. [s3] [ELEM] f_true_on_Tb : `(∀ r : Fin 32, f (u r) = true)` and `f e = true`.

   Proof. For any `w` with `w.getLsbD b.val = true`, `hval w` gives `true = (f w && g w)`,
   hence `(f w && g w) = true`, and `Bool.and_eq_true` yields `f w = true` (first component).
   Apply with `w = u r` (bit b true by s1) and `w = e` (bit b true by s2).

4. [s4] [ELEM] case analysis on `hf` (four disjuncts), each closed against s3:

   (4.1) `f w = o_i(w)` for all `w`. Take `⟨r, h0, -⟩ := hobs.pair_00_B1 i i`, so
   `(obs (u r)).getLsbD i.val = false`. Then `f (u r) = false` by the hypothesis, contradicting
   `f (u r) = true` (s3). (`Bool.noConfusion`, or `simp_all`.)

   (4.2) `f w = boolBin isXor_o (o_p w) (o_q w)` for all `w`. Take
   `⟨r, hp0, hq0⟩ := hobs.pair_00_B1 p q` (no `p ≠ q` needed). Then
   `f (u r) = boolBin isXor_o false false`. `cases isXor_o` and unfold `boolBin`
   (`if true then (false ^^ false) else _ = false`, `if false then _ else (false && false) =
   false`; `simp [boolBin]` or `rfl` after `cases`). So `f (u r) = false`, contradicting s3.

   (4.3) `∃ m, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w, f w = w_m`. Then `f e = e.getLsbD m.val = false` by s2
   (`hmb : m ≠ b`), contradicting `f e = true` (s3). (`5 ≤ m.val` is not needed.)

   (4.4) `f w = (w_a ^^ Y₀ w)` for all `w`. First derive
   **(Y0B1)**: `∀ r : Fin 32, Y₀ (u r) = false`. Indeed `f (u r) = true` (s3) and
   `(u r)_a = true` (s1 with `j = a.val`), so `true = (true ^^ Y₀ (u r)) = !Y₀ (u r)`
   (`Bool.true_xor`), hence `Y₀ (u r) = false` (`cases Y₀ (u r)` / `simp_all`).
   Now split `hY₀`:

   - (4.4a) `Y₀ w = o_{i₀}(w)`. `⟨r, h1, -⟩ := hobs.pair_11_B1 i₀ i₀` gives
     `(obs (u r)).getLsbD i₀.val = true`, so `Y₀ (u r) = true`, contradicting (Y0B1).
   - (4.4b) `Y₀ w = boolBin isXor_o (o_p w) (o_q w)`. `cases isXor_o`:
     - `isXor_o = false` (AND): `⟨r, hp1, hq1⟩ := hobs.pair_11_B1 p q`; then
       `Y₀ (u r) = (true && true) = true`, contradicting (Y0B1).
     - `isXor_o = true` (XOR): `by_cases hpq : p = q`.
       - `p = q` (subst): `Y₀ w = (o_p w ^^ o_p w) = false` for all `w` (`Bool.xor_self`), so
         `f w = (w_a ^^ false) = w_a` (`Bool.xor_false`). At `e`: `f e = e.getLsbD a.val = false`
         by s2 with `m = a` (`hab : a ≠ b`), contradicting `f e = true` (s3).
       - `p ≠ q`: `⟨r, hp0, hq1⟩ := hobs.pair_01_B1 p q hpq` gives `o_p (u r) = false`,
         `o_q (u r) = true`, so `Y₀ (u r) = (false ^^ true) = true`, contradicting (Y0B1).

   All branches closed; the theorem is proved. Note: in (4.2)/(4.4b) the same `isXor_o`
   appears in `hf` and `hY₀`, but we only ever destruct it inside one branch, so no
   interaction issue arises. `cases isXor_o` must be done after `rcases hY₀`, or equivalently
   `rcases` first then `cases`; either order works because the goal is `False`.

## 4. Supporting Evidence & Positive Test Cases

`scratch/check_bits.py` (run, output reproduced):
```
B1 high-bit failures: 0        # all r<32, j in 5..63: bit j of (2^64-1) xor r is 1
twoPow failures: 0             # all b,j in 0..63: bit j of 2^b is [j = b]
boolBin(.,0,0): [0, 0]         # boolBin isXor false false = false for both ops
xor(0,1): 1  and(1,1): 1       # witness values used in 4.4b
Y0 0 f 1 consistent with f=1: True
Y0 1 f 0 consistent with f=1: False   # at B1: f = 1 xor Y0 = 1 forces Y0 = 0
```
Concrete instance: r = 3, u r = 0xFFFF_FFFF_FFFF_FFFC; bits 0,1 = 0, bits 2..63 = 1; for
b = 7 bit 7 = 1. e = 2^7 = 0x80; bit 7 = 1, bit 5 = 0, bit 9 = 0.

`#check` probe (`scratch/probe.lean`, valid) confirmed exact shapes:
- `BitVec.getLsbD_xor : (x ^^^ y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i)`
- `BitVec.getLsbD_allOnes : (allOnes v).getLsbD i = decide (i < v)`
- `BitVec.getLsbD_ofNat (n x i) : (ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`
- `BitVec.getLsbD_twoPow (i j) : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`
- `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false`
- `Nat.pow_le_pow_right : n > 0 → i ≤ j → n ^ i ≤ n ^ j`
- `Fin.val_ne_of_ne`, `Bool.xor_self`, `Bool.xor_false`, `Bool.true_xor`, `Bool.and_false`,
  `Bool.false_and`, `Bool.true_and`, `Bool.and_eq_true`, `decide_eq_true`, `Fin.isLt`.

DecObsProps11 field shapes (from the scaffold): `pair_00_B1 i j : ∃ r : Fin 32, o_i(u r) = false
∧ o_j(u r) = false` (no `i ≠ j`); `pair_11_B1 i j` similarly with `true ∧ true` (no `i ≠ j`);
`pair_01_B1 i j (h : i ≠ j) : ∃ r, o_i(u r) = false ∧ o_j(u r) = true`. The parent's
`verify_oneObs.py` confirmed all three hold for `decorationObs 1 1` with 0 failures (they are
hypotheses here anyway).

## 5. Adversarial Refutation & Falsification Attempts

- **p = q in 4.2**: `pair_00_B1 p p` is legal (no distinctness hypothesis), gives
  `o_p = false`, `boolBin _ false false = false`. Fine.
- **p = q in 4.4b, AND**: `pair_11_B1 p p` legal, gives `o_p = true`, `true && true = true`.
  Fine.
- **p = q in 4.4b, XOR**: `pair_01_B1` needs `p ≠ q`, unavailable; this is exactly why the
  `2^b` test is needed: `Y₀ ≡ 0` so `f = w_a`, and `(2^b)_a = false` since `a ≠ b`. Without
  `hab` this branch would genuinely fail (f = w_b, g = w_b satisfies `hval`), so `hab` is
  essential and present.
- **m = a in 4.3**: allowed; still `m ≠ b`, so `(2^b)_m = false`. Fine.
- **Could f = w_a ⊕ o_{i₀} survive on B_1 if `o_{i₀}` is a low bit (i₀ < 5)?** On B_1,
  `o_{i₀} = w_{i₀}` for i₀ < 5 (low_lt5), and `pair_11_B1 i₀ i₀` still provides an r with
  that bit true (e.g. r with bit i₀ = 0). The field is universally quantified over all
  `i₀ : Fin 64`, so no special case is needed.
- **Is `hval` satisfiable at all in some branch (would mean the theorem is false)?** In every
  branch we exhibited a specific point in `T_b` where `w_b = true` and `f = false`, which
  directly contradicts `hval` at that point. So no model exists; the target is true given the
  hypotheses.
- **Width / range side conditions**: `b.val < 64`, `a.val < 64` from `Fin.isLt`; `5 ≤ b.val`
  from `hb`, `5 ≤ a.val` from `ha`. `r.val < 32` from `r.isLt`. All present.

## 6. Freshness & Anti-Recycling Audit

No `[LEMMA]` children are proposed, so there is nothing to recycle; §6 of context lists no
retired decompositions and §9 is empty. No step cites any unproved node. The proof uses only
the hypotheses of the target and core `BitVec`/`Nat`/`Bool` lemmas verified by the probe.
Private helpers from `Example_1_0.lean` (`allOnes_xor_ofNat_getLsbD_true`,
`twoPow_getLsbD_self`, `twoPow_getLsbD_ne`) are NOT importable (that file is a `module` with
non-public lemmas); s1/s2 re-derive them inline (each 2–3 rewrites). The prover may state them
as local `have`s or as private helper lemmas in the definitions block.

## 7. Open Risks

- `boolBin` unfolding: `boolBin` is a plain `def` with an `if`; after `cases isXor_o`,
  `simp only [boolBin]` / `rfl` / `decide`-free `simp [boolBin]` must reduce `if true then …`.
  Low risk (sibling nodes already do this).
- `hval` orientation: `hval w : w.getLsbD b.val = (f w && g w)`; rewriting the LHS to `true`
  requires `rw [s1-fact] at this` with the exact term `(u r).getLsbD b.val`. If `simp` normalises
  `allOnes ^^^ ofNat` into `~~~ofNat` first, the s1 rewrite would not fire — prefer `rw` with
  the explicit s1 fact before any `simp`.
- Nothing mathematical is open.
