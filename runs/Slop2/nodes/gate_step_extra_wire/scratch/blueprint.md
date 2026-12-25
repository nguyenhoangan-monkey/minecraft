# Blueprint: gate_step_extra_wire
Revision: 1

## 1. Statement

Formal target (verbatim, briefing §2):
```lean
theorem gate_step_extra_wire {obs : u64 → u64} (hobs : DecObsProps11 obs) {D : ℕ}
    (U : u64 → Fin D → Bool) (K : Finset (Fin D)) (Gs : Finset (Fin 64)) (t : Fin 64)
    (ht : 5 ≤ t.val) (hGs : ∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ t)
    (hK : ∀ j ∈ K, ∃ s : u64 → Bool,
      (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
      s (BitVec.twoPow 64 t.val) = false ∧
      (∃ ε : Bool, ∀ r : Fin 32,
        s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
      ((∀ w : u64, U w j = s w) ∨
        ∃ i : Fin 64, ∀ w : u64, U w j = (s w ^^ (obs w).getLsbD i.val)))
    (isXor : Bool) (f f' : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f w = U w j))
    (hf' : (∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
      (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val) ∨
      (∃ j : Fin D, ∀ w : u64, f' w = U w j))
    (hobsUse : ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val)) ∨
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val)))
    (hval : ∀ w : u64, w.getLsbD t.val = boolBin isXor (f w) (f' w)) :
    ∃ α : Fin D, α ∉ K ∧
      ((∃ i : Fin 64, ∀ w : u64, U w α = (w.getLsbD t.val ^^ (obs w).getLsbD i.val)) ∨
       (∃ g ∈ Gs, ∀ w : u64, U w α = (w.getLsbD t.val ^^ w.getLsbD g.val)))
```
`boolBin isXor x y := if isXor then (x ^^ y) else (x && y)` and `DecObsProps11` are from the
`[START_DEFINITIONS]` block of `nodes/decoration_seed_1_1_3_2pow58_impossible/proof_scaffold.lean`.
Only the fields `pair_pattern_lo` and `pair_pattern_hi` of `DecObsProps11` are used.

Plain mathematics. Notation: `o_i(w) := (obs w).getLsbD i`, `w_k := w.getLsbD k`,
lower seeds `ℓ_r := BitVec.ofNat 64 r`, upper seeds `υ_r := allOnes ^^^ BitVec.ofNat 64 r`
(`r < 32`), and `2^t := BitVec.twoPow 64 t`. A function `h : u64 → Bool` is **t-known** if there is
`s : u64 → Bool` with
- (KL) `s(ℓ_r) = false` for all `r < 32`,
- (KT) `s(2^t) = false`,
- (KU) some `ε` with `s(υ_r) = ε` for all `r < 32`,
- (KF) `h = s` pointwise, or `h = s ⊕ o_i` pointwise for some `i`.

The claim: a gate computing `w_t` (`t ≥ 5`) as AND/XOR of two arguments, each an obs bit, an
earlier output bit `w_g` (`g ∈ Gs`) or a digit `U · j`, with at least one argument an obs bit or
earlier output, and with every digit in `K` t-known, must be an XOR with a digit `α ∉ K`, and
then `U α = w_t ⊕ (the other argument)`.

Calibration. This is one solid lemma, of the size of `gate0_extra_wire` in
`Minecraft/Decoration/Example_1_0.lean` (line 1530) together with its two helpers
`obs_and_ne_highBit` and `obs_xor_ne_bits`. It splits naturally into two independent exclusion
lemmas (AND with a known argument; XOR of two known arguments) and a short case analysis.
Two children plus glue is the right size.

## 2. Strategy

Every obs bit and every earlier output bit `w_g` is t-known, and so is every digit in `K`.
Test points kill any gate built from known wires: the seed `2^t` (where `w_t = 1` but every
`s` vanishes), the lower seeds (where `w_t = 0` and every `s` vanishes, so obs parts must cancel,
which `pair_pattern_lo` forbids), and the upper seeds (where `w_t = 1` and `s` is constant `ε`, so
`pair_pattern_hi` finds `o_i = ε` and the AND argument vanishes). Hence AND with a known argument
never equals `w_t` (lemma s3), and XOR of two known arguments never does (lemma s4). By
`hobsUse` one argument is an obs bit or earlier output, hence known; so the gate is an XOR and
the other argument is a digit outside `K`, which is the required `α`. The difficulty is distributed
over s3 and s4; no single crux. Source: the parent blueprint
`nodes/regime_card56_impossible/scratch/blueprint.md` step s3 ("unified exclusion"), re-derived and
re-checked here.

## 3. Proof

Throughout, write `KNOWN t h` for the following Lean proposition (it is exactly the shape of the
`hK` certificate, with `U · j` replaced by `h`):
```lean
∃ s : u64 → Bool,
  (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
  s (BitVec.twoPow 64 t.val) = false ∧
  (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
  ((∀ w : u64, h w = s w) ∨ ∃ i : Fin 64, ∀ w : u64, h w = (s w ^^ (obs w).getLsbD i.val))
```
`KNOWN` is notation for this blueprint only. Do not add it as a `def` to the shared definitions
block; the child statements below spell it out.

**Partner index.** For `i : Fin 64` there is `i' : Fin 64` with `i ≠ i'`:
`by_cases hi : i = 0; · exact ⟨1, by rw [hi]; decide⟩; · exact ⟨0, hi⟩`.

1. [s1] [ELEM] Seed facts: for `k : Fin 64` with `5 ≤ k.val` and `r : Fin 32`, (SF1) `(ℓ_r)_k = false`; (SF2) `(υ_r)_k = true`; for any `k ≠ t`, (SF3) `(2^t)_k = false`; and (SF4) `(2^t)_t = true`.

   These exact proofs already compile in the parent assembly
   (`nodes/regime_card56_impossible`, items SF1–SF3):
   - SF1: `hr : r.val < 2 ^ k.val := lt_of_lt_of_le r.isLt (le_trans (by norm_num : 32 ≤ 2 ^ 5)
     (Nat.pow_le_pow_right (by norm_num) hk))`, then
     `rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hr, Bool.and_false]`.
     (`BitVec.getLsbD_ofNat : (BitVec.ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`.)
   - SF2: `rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, SF1 k hk r]; simp [k.isLt]`
     (`true ^^ false = true`, since `decide (k < 64) = true`).
   - SF3: `have hval : t.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hkt)`, then
     `rw [BitVec.getLsbD_twoPow]; simp [hval]`.
     (`BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`.)
   - SF4: `rw [BitVec.getLsbD_twoPow]; simp [t.isLt]`.
   Each child lemma below re-derives the SF facts it needs locally (they are four one-liners).

2. [s2] [ELEM] Known certificates: (K1) every obs bit `f = o_i` is `KNOWN t f`; (K2) every earlier output `f = w_g` with `g ∈ Gs` is `KNOWN t f`; (K3) every `f` with `∀ w, f w = U w j` and `j ∈ K` is `KNOWN t f`.

   - K1: `s := fun _ => false`. KL, KT trivial (`rfl`); KU with `ε := false` (`fun _ => rfl`);
     KF: right disjunct `⟨i, fun w => by rw [hfi w, Bool.false_xor]⟩` where
     `hfi : ∀ w, f w = (obs w).getLsbD i.val`.
   - K2: `s := fun w => w.getLsbD g.val`, with `hGs g hg = ⟨hg5, hgt⟩`. KL is SF1 at `g`
     (`hg5`). KT is SF3 at `k := g` (`hgt : g ≠ t`). KU with `ε := true` is SF2 at `g`.
     KF: left disjunct `hfg : ∀ w, f w = w.getLsbD g.val`.
   - K3: `obtain ⟨s, hL, hT, hU, hF⟩ := hK j hj`. Keep `s, hL, hT, hU`. KF: if
     `hF = Or.inl e` then `Or.inl (fun w => (hfj w).trans (e w))`; if `hF = Or.inr ⟨i, e⟩` then
     `Or.inr ⟨i, fun w => (hfj w).trans (e w)⟩`, where `hfj : ∀ w, f w = U w j`.

3. [s3] [LEMMA] gse_known_and_false : if `h` is t-known (`t ≥ 5`), then no `h'` satisfies `∀ w, w_t = (h w && h' w)`.

   Lean statement for the scaffold:
   ```lean
   lemma gse_known_and_false {obs : u64 → u64} (hobs : DecObsProps11 obs) (t : Fin 64)
       (ht : 5 ≤ t.val) (h h' : u64 → Bool)
       (hh : ∃ s : u64 → Bool,
         (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
         s (BitVec.twoPow 64 t.val) = false ∧
         (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
         ((∀ w : u64, h w = s w) ∨
           ∃ i : Fin 64, ∀ w : u64, h w = (s w ^^ (obs w).getLsbD i.val)))
       (hval : ∀ w : u64, w.getLsbD t.val = (h w && h' w)) : False
   ```
   **Proof (complete).** `obtain ⟨s, -, hT, ⟨ε, hU⟩, hF⟩ := hh` (KL is not needed).
   - Case `hF = Or.inl e` (`h = s`). Take `w := BitVec.twoPow 64 t.val`. Then `hval w` reads
     `(2^t)_t = (h w && h' w)`. Rewrite LHS by SF4 to `true`, `h w` by `e w` and `hT` to
     `false`; `Bool.false_and` gives `true = false`. Contradiction (`Bool.noConfusion` / `simp`).
   - Case `hF = Or.inr ⟨i, e⟩` (`h = s ⊕ o_i`). Choose a partner `i' ≠ i`. Obtain
     `⟨r, hri, -⟩ := hobs.pair_pattern_hi i i' ε ε (Ne.symm hi')` (or `hi'` depending on
     orientation; the field needs `i ≠ i'`), so `o_i(υ_r) = ε`. Take
     `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`. `hval w`: LHS is `true` by SF2 at `t`
     (`ht`). `h w = s w ^^ o_i(w) = ε ^^ ε = false` (`e w`, `hU r`, `hri`, `Bool.xor_self`), so
     RHS is `false && h' w = false`. `true = false`. Contradiction.

   **Simplification evidence.** No circuit, no `U`, no `Gs`, no case split on the gate: one
   function, two test points, one `DecObsProps11` field. Validity is checked in §4 (toy model,
   witness points named here never fail).

4. [s4] [LEMMA] gse_known_xor_false : if `h` and `h'` are both t-known (`t ≥ 5`), then `∀ w, w_t = (h w ^^ h' w)` is false.

   Lean statement for the scaffold:
   ```lean
   lemma gse_known_xor_false {obs : u64 → u64} (hobs : DecObsProps11 obs) (t : Fin 64)
       (ht : 5 ≤ t.val) (h h' : u64 → Bool)
       (hh : ∃ s : u64 → Bool,
         (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
         s (BitVec.twoPow 64 t.val) = false ∧
         (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
         ((∀ w : u64, h w = s w) ∨
           ∃ i : Fin 64, ∀ w : u64, h w = (s w ^^ (obs w).getLsbD i.val)))
       (hh' : ∃ s : u64 → Bool,
         (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
         s (BitVec.twoPow 64 t.val) = false ∧
         (∃ ε : Bool, ∀ r : Fin 32, s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
         ((∀ w : u64, h' w = s w) ∨
           ∃ i : Fin 64, ∀ w : u64, h' w = (s w ^^ (obs w).getLsbD i.val)))
       (hval : ∀ w : u64, w.getLsbD t.val = (h w ^^ h' w)) : False
   ```
   **Proof (complete).** `obtain ⟨s, hL, hT, -, hF⟩ := hh` and
   `obtain ⟨s', hL', hT', -, hF'⟩ := hh'` (KU is not needed). Write `ℓ_r := BitVec.ofNat 64 r.val`.
   On `ℓ_r` the LHS is `false` (SF1 at `t`), and `s ℓ_r = s' ℓ_r = false` (`hL r`, `hL' r`).
   At `2^t` the LHS is `true` (SF4) and `s = s' = false` (`hT`, `hT'`). Four cases:
   - (a) `hF = Or.inl e`, `hF' = Or.inl e'`. `hval (2^t)`: `true = (false ^^ false) = false`.
   - (b) `hF = Or.inr ⟨i, e⟩`, `hF' = Or.inl e'`. Partner `i' ≠ i`;
     `⟨r, hri, -⟩ := hobs.pair_pattern_lo i i' true true _` gives `o_i(ℓ_r) = true`.
     `hval ℓ_r`: `false = ((false ^^ true) ^^ false) = true`.
   - (c) `hF = Or.inl e`, `hF' = Or.inr ⟨k, e'⟩`. Symmetric: partner `k' ≠ k`,
     `pair_pattern_lo k k' true true _` gives `o_k(ℓ_r) = true`;
     `hval ℓ_r`: `false = (false ^^ (false ^^ true)) = true`.
   - (d) `hF = Or.inr ⟨i, e⟩`, `hF' = Or.inr ⟨k, e'⟩`. `by_cases hik : i = k`.
     - `i = k` (`subst`): `hval (2^t)`: `true = ((false ^^ x) ^^ (false ^^ x))` with
       `x := o_i(2^t)`; this is `x ^^ x = false` (`Bool.false_xor`, `Bool.xor_self`).
     - `i ≠ k`: `⟨r, hri, hrk⟩ := hobs.pair_pattern_lo i k true false hik` gives
       `o_i(ℓ_r) = true`, `o_k(ℓ_r) = false`.
       `hval ℓ_r`: `false = ((false ^^ true) ^^ (false ^^ false)) = true`.
   In every case the rewritten `hval` is `true = false` or `false = true`; close with `simp at`
   or `Bool.noConfusion`. (A robust pattern: `have := hval w; rw [e w, e' w, hL r, hL' r, hri] at
   this; simp at this` with SF rewritten first.)

   **Simplification evidence.** Again no circuit, no `U`, no `K`, no `Gs`: two functions,
   test points `2^t` and `ℓ_r`, one `DecObsProps11` field, a 4-way (5-way) case split each closed
   by one evaluation. Independent of s3, so both are dispatched in parallel.

5. [s5] [ELEM] Core claim (one argument is an obs bit or an earlier output). For `a b : u64 → Bool` with `ha : (∃ i, ∀ w, a w = o_i w) ∨ (∃ g ∈ Gs, ∀ w, a w = w_g) ∨ (∃ j, ∀ w, a w = U w j)`, `hb : (∃ i, ∀ w, b w = o_i w) ∨ (∃ g ∈ Gs, ∀ w, b w = w_g)` and `hab : ∀ w, w_t = boolBin isXor (a w) (b w)`, the goal's conclusion holds.

   State it as a local `have core : ∀ a b : u64 → Bool, (…ha…) → (…hb…) → (∀ w, …) → goal`.
   Proof:
   - `KNOWN t b`: from `hb` by K1 (obs branch) or K2 (gate branch).
   - `cases isXor`.
     - `isXor = false`: `hab w : w_t = (a w && b w)` (`boolBin`, `if false` reduces by
       `simp [boolBin]` / `rfl`). Apply s3 with `h := b`, `h' := a`, `hh := KNOWN t b` and
       `hval := fun w => (hab w).trans (Bool.and_comm _ _)`. `False.elim`.
     - `isXor = true`: `hab w : w_t = (a w ^^ b w)`. Case on `ha`:
       - obs branch: `KNOWN t a` by K1; s4 with `h := a`, `h' := b`. Contradiction.
       - gate branch: `KNOWN t a` by K2; s4. Contradiction.
       - digit branch `⟨j, hj⟩` (`∀ w, a w = U w j`): `by_cases hjK : j ∈ K`.
         - `j ∈ K`: `KNOWN t a` by K3; s4. Contradiction.
         - `j ∉ K`: return `α := j`, `hjK`. Bool identity: from `x = (y ^^ z)` get
           `y = (x ^^ z)` (`revert x y z; decide`, the same as `bool_xor_eq_left` in
           `Example_1_0.lean` line 54; prove inline since that file is not imported). So
           `U w j = a w = (w_t ^^ b w)`. If `hb` is the obs branch `⟨i, hbi⟩`, rewrite
           `b w = o_i w`: left disjunct with `i`. If `hb` is the gate branch `⟨g, hg, hbg⟩`:
           right disjunct with `g, hg`.

6. [s6] [ELEM] Swap and finish: by `hobsUse`, apply s5 to `(f, f')` or to `(f', f)`.

   `rcases hobsUse with hfo | hf'o`.
   - `hf'o` (the second argument is obs/gate): `core f f' hf hf'o hval`.
   - `hfo` (the first argument is obs/gate): `core f' f hf' hfo (fun w => ...)` where the
     function proves `w_t = boolBin isXor (f' w) (f w)` from `hval w` by
     `rw [hval w]; cases isXor <;> simp [boolBin, Bool.and_comm, Bool.xor_comm]`.

## 4. Supporting Evidence & Positive Test Cases

### 4.1 Toy model of the witness points (`scratch/toy_check.py`)
Model: 6-bit seeds, "high" threshold `H = 3` (plays the role of 5), lower seeds `r < 8`, upper
seeds `63 ^ r`, 4 obs bits, each a random function of `w`, resampled until `pair_pattern_lo`
and `pair_pattern_hi` hold for every ordered pair. A t-known wire is `s ⊕ [o_i]` with `s` **any**
function satisfying KL/KT/KU (random off the constrained points), `λ ∈ {none, o_0..o_3}`.
For each case the script evaluates `hval` only at the exact witness point named in s3/s4:
- AND (s3): `2^t` if `λ = none`, else the `pair_pattern_hi i i' ε ε` upper seed.
- XOR (s4): `2^t` in cases (a) and (d, `i = k`); the `pair_pattern_lo` lower seed in (b), (c),
  (d, `i ≠ k`).

Result: `cases 36000 fails 0` (30 random `obs`, `t ∈ {3,4,5}`, 200 random pairs per `t`).

### 4.2 Hand check of each evaluation
| Case | point | LHS `w_t` | RHS |
|---|---|---|---|
| s3, `h = s` | `2^t` | 1 | `0 ∧ h' = 0` |
| s3, `h = s⊕o_i` | `υ_r`, `o_i = ε` | 1 | `(ε⊕ε) ∧ h' = 0` |
| s4 (a) | `2^t` | 1 | `0 ⊕ 0 = 0` |
| s4 (b) | `ℓ_r`, `o_i = 1` | 0 | `(0⊕1) ⊕ 0 = 1` |
| s4 (c) | `ℓ_r`, `o_k = 1` | 0 | `0 ⊕ (0⊕1) = 1` |
| s4 (d) `i = k` | `2^t` | 1 | `(0⊕x) ⊕ (0⊕x) = 0` |
| s4 (d) `i ≠ k` | `ℓ_r`, `o_i=1,o_k=0` | 0 | `(0⊕1) ⊕ (0⊕0) = 1` |

Every row has LHS ≠ RHS.

### 4.3 Certificates (s2)
- `o_i` with `s ≡ 0`: KL/KT trivially, KU with `ε = 0`.
- `w_g`, `g ≥ 5`, `g ≠ t`: `(ℓ_r)_g = 0` since `r < 32 ≤ 2^g`; `(2^t)_g = 0` since `g ≠ t`;
  `(υ_r)_g = 1` since `(ℓ_r)_g = 0` and `allOnes_g = 1`. E.g. `g = 7`, `t = 5`, `r = 31`:
  `31 = 0b11111` has bit 7 clear, `2^5` has bit 7 clear, `~31` has bit 7 set.

### 4.4 Positive instance of the conclusion
`t = 5`, `Gs = ∅`, `K = ∅`, `D = 1`, `U w 0 := w_5 ⊕ o_0(w)`, `f = o_0`, `f' = U · 0`,
`isXor = true`: `f ⊕ f' = o_0 ⊕ w_5 ⊕ o_0 = w_5`, so `hval` holds, and the conclusion holds with
`α = 0`, `i = 0`. Shows the hypotheses are satisfiable and the conclusion is the right shape.

### 4.5 Library shapes (probe `scratch/probe.lean`, compiled, no errors)
`BitVec.getLsbD_twoPow`, `BitVec.getLsbD_ofNat`, `BitVec.getLsbD_xor`,
`BitVec.getLsbD_allOnes`, `Nat.testBit_lt_two_pow`, `Bool.xor_comm`, `Bool.and_comm`,
`Bool.xor_self`, `Bool.xor_false`, `Bool.false_xor`, `Bool.xor_assoc`, `Bool.and_false`,
`Bool.false_and`, all with the shapes quoted in s1.

## 5. Adversarial Refutation & Falsification Attempts

1. **`D = 0`.** Then the digit branches of `hf, hf'` are empty (`Fin 0`), every argument is
   known, and s3/s4 give `False`, so the goal holds vacuously. No issue.
2. **`f = f'` (same wire twice).** If obs/gate, s3 (AND) or s4 (XOR, both known) applies. Fine.
3. **Both arguments obs/gate.** `hobsUse` picks one; the other is handled in s5 by K1/K2 and s4.
4. **Free digit under AND.** s3 needs only the known argument `b`; the free digit is `h'`.
   Covered.
5. **Could `KNOWN` include `w_t` itself?** Only if `s(2^t) = 1`; KT forbids it. With KT dropped,
   `w_t = w_t ∧ w_t` would be a counterexample, so KT is essential and present in `hK`.
6. **Obs bit `i < 5`.** `pair_pattern_lo/hi` are stated for all `i ≠ j`; `low5` is not used.
7. **`i = i'` in the pattern fields.** Never: the partner is chosen with `i' ≠ i`; in s4 (d)
   the `i = k` case uses `2^t` instead of a pattern field.
8. **Gate wire `g = t`.** Excluded by `hGs`; it is used exactly in K2's KT (SF3 at `g ≠ t`).
9. **`t < 5`.** Excluded by `ht`. It is needed in SF1/SF2 at `t` (LHS values on lower and upper
   seeds).
10. **Orientation of the conclusion.** The goal has `U w α = (w_t ^^ o_i)`, not
    `(o_i ^^ w_t)`; s5 derives exactly `U w j = (w_t ^^ b w)` and rewrites `b w`, matching.

No counterexample. The target is true.

## 6. Freshness & Anti-Recycling Audit
- Briefing §5/§6: 0 prior attempts, no retired decompositions. Nothing recycled.
- `findings.md` read: parent `nodes/regime_card56_impossible/findings.md` (no refutation of
  this claim; reviewer re-derived it). This node had no `findings.md` before.
- Accessible nodes: `mixed_radix_bounds` (proved, irrelevant), siblings `card56_final_count`,
  `card56_structure`, `mixed_gate_semantics` (in progress, not cited, not needed).
- The children `gse_known_and_false`, `gse_known_xor_false` are new names and new statements.

## 7. Open Risks
- s5's `cases isXor` must reduce `boolBin false x y` to `x && y`; `simp only [boolBin]` plus
  `Bool.false_eq_true, if_false` / `↓reduceIte` handles it. Low risk.
- In s3/s4 the `pair_pattern_*` fields return `r : Fin 32`; the witness point must be stated as
  `BitVec.ofNat 64 r.val` (resp. `allOnes ^^^ ofNat r.val`) to match `hL r` / `hU r` syntactically.
  Low risk.
- Rewriting `hval w` after `obtain` may hit motive issues if `h` is a lambda; use
  `have := hval w; rw [e w] at this` (rewriting the specialized equation), not `simp` on `hval`.
