# Blueprint: card57_obs_and_highBit
Revision: 1

## 1. Statement
Let `obs : u64 → u64` satisfy `DecObsProps obs`. For every observation bit index `i : Fin 64`, every
high state bit index `x : Fin 64` with `4 ≤ x`, and every Boolean function `Y : u64 → Bool`, it is
**not** the case that `(obs w)_i ∧ Y(w) = w_x` for all `w : u64`.

This is exactly the formal signature (no change):
```lean
theorem card57_obs_and_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val
```

Calibration: a one-witness exercise. An identity `o_i ∧ Y = w_x` forces `w_x ⇒ o_i`, so a single
state `w` with `w_x = 1` and `o_i(w) = 0` refutes it; `DecObsProps.not_one_B1_16` supplies exactly such a
`w` (all-ones above bit 3). It is one short `[ELEM]` proof plus a three-lemma bit computation — zero
separable claims, so **no children**. Comparable to a textbook "specialize the universal at a witness"
exercise.

## 2. Strategy
Specialize the hypothesised identity at the witness `w := allOnes 64 ^^^ ofNat 64 r` where `r : Fin 16`
comes from `hobs.not_one_B1_16 i`, i.e. `(obs w)_i = false`. Then the left side is `false && Y w = false`,
while every bit of `w` at position `4 ≤ x < 64` is `1` (since `r < 16 = 2^4 ≤ 2^x` has no bit `x`), so the
right side is `true`. `false = true` is absurd. This is the sketch already given in the parent's step
`[s1]` (`nodes/mixed_regime_card57_impossible/scratch/blueprint.md`, line 90, fact BF3), confirmed here.
No `[CRUX]`: the whole proof is one elementary step.

## 3. Proof

1. [s1] [ELEM] Introduce `i x hx Y h` with `h : ∀ w, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val`; goal `False`.

2. [s2] [CITE] DecObsProps.not_one_B1_16 : `∀ i : Fin 64, ∃ r : Fin 16, (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false`.

   `obtain ⟨r, hr⟩ := hobs.not_one_B1_16 i`. Put `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`.
   (Structure field; `#check @DecObsProps.not_one_B1_16` confirmed this exact shape.)

3. [s3] [ELEM] Bit fact BF3: `w.getLsbD x.val = true`.

   Computation, all three rewrite lemmas confirmed by `#check`:
   - `BitVec.getLsbD_xor : (x ^^^ y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i)` gives
     `w.getLsbD x = ((allOnes 64).getLsbD x ^^ (ofNat 64 r).getLsbD x)`.
   - `BitVec.getLsbD_allOnes : (allOnes v).getLsbD i = decide (i < v)`; with `x.isLt : x.val < 64`
     this is `true`.
   - `BitVec.getLsbD_ofNat : (ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`; and
     `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false` applied with
     `r.val < 16 = 2^4 ≤ 2^x.val`; the inequality `2^4 ≤ 2^x.val` is
     `Nat.pow_le_pow_right (by norm_num : 2 > 0) hx`, and `r.val < 16` is `r.isLt`
     (so `r.val < 2^x.val` by `lt_of_lt_of_le`, after `norm_num`/`show (16:ℕ) = 2^4`).
     Hence `(ofNat 64 r).getLsbD x = (true && false) = false`.
   - Total: `true ^^ false = true`.
   Lean shape suggestion:
   ```
   have hlt : r.val < 2 ^ x.val :=
     lt_of_lt_of_le r.isLt (by simpa using Nat.pow_le_pow_right (by norm_num : 2 > 0) hx)
   have hw : w.getLsbD x.val = true := by
     simp [w, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, x.isLt,
       Nat.testBit_lt_two_pow hlt]
   ```
   (`Nat.pow_le_pow_right` gives `2^4 ≤ 2^x`; `2^4` may need `norm_num` to become `16`. If `simpa`
   is fussy, `calc r.val < 16 := r.isLt; _ = 2^4 := by norm_num; _ ≤ 2^x.val := Nat.pow_le_pow_right (by norm_num) hx`.)
   A fallback that avoids arithmetic: `omega`-free `decide` is NOT recommended (1024 cases on 64-bit
   vectors); use the rewrite route.

4. [s4] [ELEM] Close. `have := h w`; rewrite with `hr` (`(obs w).getLsbD i.val = false`),
   `Bool.false_and` (`(false && b) = false`), and `hw`: it becomes `false = true`, closed by
   `simp`/`Bool.false_ne_true`/`cases`. Concretely `simp [hr, hw] at this` (note `hr` is stated about
   `obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 ↑r)`, so either keep `w` as a `let`/`set` that unfolds, or
   specialize `h (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)` directly to keep the terms syntactically equal).

## 4. Supporting Evidence & Positive Test Cases
- `scratch/test_cases.py`: for all `r ∈ [0,16)` and `x ∈ [4,64)`, bit `x` of `(2^64−1) XOR r` is 1 —
  zero failures over 16·60 = 960 cases. This is BF3.
- Worked instance: `r = 5 = 0b0101`, `w = 0xFFFF…FFFA`. Bits 0..3 of `w` are `0,1,0,1`; bits 4..63 all 1.
  So for `x = 4`: `w_4 = 1`. If `o_i(w) = 0` (as `not_one_B1_16` guarantees for its chosen `r`), then
  `o_i(w) ∧ Y(w) = 0 ≠ 1 = w_x`.
- The parent's `scratch/test_cases.py` additionally confirmed on the real `decorationObs 1 0` table that
  `not_one_B1_16` holds (the field is proved, node `decorationSeed_empirical_props` is `FORMAL_PROVED`).
- `#check` probe (`scratch/probe.lean`, against `Minecraft.Slop`): `BitVec.getLsbD_xor`,
  `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`, `Nat.pow_le_pow_right`,
  `DecObsProps.not_one_B1_16`, `Bool.false_and` all exist with the shapes quoted above.
  (`Nat.testBit_eq_false_of_lt` does NOT exist; do not use it.)

## 5. Adversarial Refutation & Falsification Attempts
- **Why `4 ≤ x` is necessary.** For `x < 4`, bit `x` of `allOnes ^^^ r` varies with `r` (script prints
  the alternating patterns), so the witness fails; indeed `DecObsProps.low_lt4` says `o_x = w_x` for
  `x < 4`, so `Y ≡ true`, `i = x` makes the identity true. The hypothesis `hx` is genuinely used, only
  in s3.
- **`x = 63` (top bit).** `x.val < 64` makes `getLsbD_allOnes` give `true`; `2^63 > 15`. Fine.
- **`x = 4` (boundary).** `2^4 = 16 > r` for all `r < 16`. Fine.
- **Arbitrary `Y`.** `Y` is never inspected: `false && _ = false`. No case split on `Y` needed.
- **`i` arbitrary, including `i < 4` or `i = 4`.** `not_one_B1_16` is quantified over all `i : Fin 64`, so
  no special case. (For `i < 4`, `o_i = w_i` on this family, and the field just picks an `r` with `r_i = 0`.)
- Attempted to find any `obs` satisfying `DecObsProps` and the identity: impossible by the 4-line
  argument above, which uses only one field.

## 6. Freshness & Anti-Recycling Audit
No `[LEMMA]` steps; no children proposed. §6 of the context lists no retired decompositions. No unproved
sibling (`card57_obs_eq_highBits`, etc.) is cited. The only cited facts are a structure field of the
hypothesis `hobs` and core BitVec/Nat lemmas verified by `#check`.

## 7. Open Risks
- Only formalization friction in s3: the form of `2^4` vs `16` in `Nat.pow_le_pow_right`, and keeping the
  witness term syntactically identical between `hr` and `h w` in s4. Both have explicit fallbacks above.
