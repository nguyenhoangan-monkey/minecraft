# Blueprint: card57_gate1_extra
Revision: 1

## 1. Statement
Notation: `w_x := w.getLsbD x.val`, `O_i(w) := (obs w).getLsbD i.val`, `U_j(w) := U w j`.
The "descriptor" `e : Option (Fin 64 ⊕ Fin D)` names a Boolean signal through `V`:
`V w none = w_a`, `V w (some (inl i)) = O_i(w)`, `V w (some (inr j)) = U_j(w)`.

Hypotheses: `a, b ≥ 4`, `a ≠ b`;
- `hAnd`: for all `i`, all `x ≥ 4`, all `Y`, NOT `∀ w, (O_i(w) && Y w) = w_x`;
- `hTwo`: for all `i`, `p, q ≥ 4`, `p ≠ q`, NOT `∀ w, O_i(w) = w_p ^^ w_q`;
- `hJ`: each `j ∈ J` has `U_j = w_m` (pointwise) for some `m ≥ 4`, `m ≠ b`;
- `hobsUse`: one of `d, d'` is `none` or an `inl` (obs) descriptor;
- `hguessUse`: one of `d, d'` is `none` or an `inr` (guess) descriptor;
- `hval`: `∀ w, w_b = if isXor then V w d ^^ V w d' else V w d && V w d'`.

Goal: `∃ α₁ ∉ J, (∃ i₁, ∀ w, U_α₁(w) = w_b ^^ O_i₁(w)) ∨ (∀ w, U_α₁(w) = w_b ^^ w_a)`.
No difference from the formal signature.

Calibration: same nature as the already-planned sibling `card57_gate0_extra` (one-input case split
plus xor cancellation), just with 3×3 descriptor shapes × 2 gate types = 18 leaf cases instead of 2.
Every leaf is a one-line Boolean contradiction or a witness. One solid `[ELEM]` lemma; zero
separable claims, no `[LEMMA]` children, no crux. The only extra ingredient over the sibling is a
concrete probe word `w0 := BitVec.twoPow 64 b.val` (bit `b` set, all other bits clear) to kill the
cases where `hAnd`/`hTwo` do not apply.

## 2. Strategy
Split on the shapes of `d`, `d'` (each `none | inl i | inr j`) and on `isXor`. The two "use"
hypotheses exclude (inr,inr) [no obs and no none] and (inl,inl) in a way that matters [no guess and
no none]. AND gates die: an `inl` operand gives an `hAnd` instance (x = b); otherwise a `none`
operand means `w_b = w_a && X`, false at `w0`. XOR gates: a `none` paired with `none`/`inr j ∈ J`
is false at `w0`; `none` with `inl i` gives `O_i = w_a ^^ w_b` (hTwo); `inl i` with `inr j ∈ J`
gives `O_i = w_b ^^ w_m` (hTwo, `m ≠ b`); `none`/`inl i` with `inr j ∉ J` gives the witness
`α₁ = j` (right / left disjunct).

## 3. Proof

0. [s0] [ELEM] Probe word facts. Let `w0 : u64 := BitVec.twoPow 64 b.val`.
   - `hw0b : w0.getLsbD b.val = true`
   - `hw0z : ∀ m : Fin 64, m ≠ b → w0.getLsbD m.val = false`
   Proof: `BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`
   (confirmed by `#check`). For `hw0b`: `decide (b.val < 64) = true` by `b.isLt`, `decide (b.val = b.val) = true`.
   For `hw0z`: `decide (b.val = m.val) = false` since `b.val ≠ m.val` (from `Fin.val_ne_of_ne`
   applied to `m ≠ b`, symmetrized, or `fun h => hmb (Fin.ext h.symm)`). `simp [BitVec.getLsbD_twoPow, ...]`.
   Consequence used repeatedly: `w0_a = false` (from `hab.symm : b ≠ a`... precisely `hw0z a hab`,
   since `hab : a ≠ b`).

1. [s1] [ELEM] Case split. `rcases d with _ | (i | j) <;> rcases d' with _ | (i' | j') <;> cases isXor`,
   then rewrite `hval` with `hVnone`, `hVobs`, `hVguess` (`simp only [hVnone, hVobs, hVguess,
   Bool.false_eq_true, ↓reduceIte] at hval` or keep `hval w` and rewrite pointwise). This gives
   18 goals; in each, `hval : ∀ w, w_b = X(w) ∘ Y(w)` with `X, Y ∈ {w_a, O_i, U_j}`.
   `hobsUse`/`hguessUse` become disjunctions of equalities between `Option`/`Sum` constructors,
   decidable by `simp` (`Option.some_ne_none`, `reduceCtorEq`, `Sum.inl.injEq` etc.).

2. [s2] [ELEM] Excluded shapes (both gate types).
   - `(inr j, inr j')`: every disjunct of `hobsUse` is false (`some (inr _) ≠ none`,
     `some (inr _) ≠ some (inl _)`), so `simp at hobsUse` closes it.
   - `(inl i, inl i')`: every disjunct of `hguessUse` is false; `simp at hguessUse` closes it.
   That removes 4 of the 18 goals.

3. [s3] [ELEM] AND gate (`isXor = false`), remaining 7 shapes, all contradictory (`exfalso`).
   - Some operand is `inl i` — shapes `(inl i, none)`, `(inl i, inr j)`: `hval w : w_b = (O_i(w) && V w d')`;
     `exact hAnd i b hb (fun w => V w d') (fun w => (hval w).symm)` (after hVnone/hVguess
     rewriting the `Y` is `fun w => w_a` resp. `fun w => U w j`; any `Y` works).
     Shapes `(none, inl i)`, `(inr j, inl i)`: `hval w : w_b = (X(w) && O_i(w))`; use
     `Bool.and_comm` to get `(O_i(w) && X(w)) = w_b` and apply `hAnd i b hb (fun w => X w)`.
   - No `inl` operand, some operand `none` — shapes `(none, none)`, `(none, inr j)`, `(inr j, none)`:
     `hval w0 : w0_b = (w0_a && X)` or `(X && w0_a)`. Rewrite `hw0b`, `hw0z a hab`:
     `true = (false && X) = false`, resp. `true = (X && false) = false`; contradiction by `simp`
     (`Bool.false_and`, `Bool.and_false`).

4. [s4] [ELEM] XOR gate (`isXor = true`), remaining 7 shapes.
   - `(none, none)`: `hval w0 : true = (false ^^ false)`, i.e. `true = false`. Contradiction.
   - `(none, inl i)`: `hval w : w_b = w_a ^^ O_i(w)`, so `O_i(w) = w_a ^^ w_b` (xor cancellation,
     truth table §4). `exfalso; exact hTwo i a b ha hb hab (fun w => …)`.
     `(inl i, none)`: `w_b = O_i ^^ w_a`, so again `O_i = w_a ^^ w_b`; same call.
   - `(none, inr j)`: `w_b = w_a ^^ U_j`.
     * If `j ∉ J`: `U_j(w) = w_b ^^ w_a` (cancellation). `exact ⟨j, hj, Or.inr (fun w => …)⟩`.
     * If `j ∈ J`: `obtain ⟨m, hm4, hmb, hmw⟩ := hJ j hj`. At `w0`:
       `hval w0 : w0_b = w0_a ^^ U w0 j`, rewrite `hmw w0`, `hw0b`, `hw0z a hab`, `hw0z m hmb`:
       `true = false ^^ false`. Contradiction. (Works whether or not `m = a`.)
     `(inr j, none)`: `w_b = U_j ^^ w_a`; same two sub-cases (`U_j = w_b ^^ w_a`; at `w0`
     `true = false ^^ false`).
   - `(inl i, inr j)`: `w_b = O_i ^^ U_j`.
     * If `j ∉ J`: `U_j(w) = w_b ^^ O_i(w)`. `exact ⟨j, hj, Or.inl ⟨i, fun w => …⟩⟩`.
     * If `j ∈ J`: `obtain ⟨m, hm4, hmb, hmw⟩ := hJ j hj`; then `O_i(w) = w_b ^^ U_j(w) = w_b ^^ w_m`.
       `exfalso; exact hTwo i b m hb hm4 (fun h => hmb h.symm) (fun w => …)` — note `hTwo` wants
       `b ≠ m`, obtained from `hmb : m ≠ b` as `Ne.symm hmb`.
     `(inr j, inl i)`: `w_b = U_j ^^ O_i`; identical sub-cases with `i₁ = i`, `α₁ = j`.
   Each "…" is a 3-variable Boolean identity: `rw [hval w]` (or `have h := hval w`), then
   `cases` on the involved Booleans (`revert h; cases w.getLsbD _ <;> cases (obs w).getLsbD _ <;>
   cases U w j <;> simp`), or `simp [Bool.xor_comm, Bool.xor_assoc, Bool.xor_self]`.
   When the third variable is `w_m` via `hmw w`, rewrite `hmw w` first.

All 18 goals are closed: 4 by s2, 7 by s3, 7 by s4.

Implementation remark (optional for the prover): the leaf goals after `rcases` contain `V w d`
already reduced by `hVnone/hVobs/hVguess`; it can be cleaner to first derive the three pointwise
rewrite facts as `simp` lemmas and `simp only [...] at hval` once before splitting on `isXor`.

## 4. Supporting Evidence & Positive Test Cases
`scratch/test_cases.py` (passes) checks:
- XOR rearrangement for all 8 rows: whenever `b = x ^^ y`, both `y = b ^^ x` and `x = b ^^ y`.
  Consistent rows (b,x,y): (F,F,F), (T,F,T), (T,T,F), (F,T,T).
- Probe word: at `w0`, `w0_b = T`, `w0_a = F`, `w0_m = F` (m ≠ b). AND with a `w_a` operand gives
  RHS `F` (both orders, both values of the other operand) ≠ `T`; XOR `(none,none)` and
  `(none, inr j∈J)` give RHS `F ^^ F = F ≠ T`.
- `BitVec.getLsbD_twoPow` shape confirmed by `#check`:
  `(BitVec.twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`.
- Binder orders: `hAnd i x hx Y` with `x = b`; `hTwo i p q hp hq hpq` with `(p,q) = (a,b)` (hab)
  or `(b,m)` (Ne.symm hmb).

Leaf table (✗ = contradiction, W = witness):

| d \ d'  | none | inl i' | inr j' |
|---|---|---|---|
| none   | AND ✗ w0; XOR ✗ w0 | AND ✗ hAnd; XOR ✗ hTwo(a,b) | AND ✗ w0; XOR W(right) or ✗ w0 |
| inl i  | AND ✗ hAnd; XOR ✗ hTwo(a,b) | ✗ hguessUse | AND ✗ hAnd; XOR W(left) or ✗ hTwo(b,m) |
| inr j  | AND ✗ w0; XOR W(right) or ✗ w0 | AND ✗ hAnd; XOR W(left) or ✗ hTwo(b,m) | ✗ hobsUse |

## 5. Adversarial Refutation & Falsification Attempts
- `(none, inr j∈J)` XOR with `m = a`: `w_b = w_a ^^ w_a = false`; still killed by `w0` (`w0_b = T`).
  `hJ` does not give `m ≠ a` here, so we deliberately avoid `hTwo` and use `w0`. OK.
- `(inl i, inr j∈J)` XOR: needs `m ≠ b` for `hTwo` — provided by `hJ`. If `m = b` were allowed,
  `O_i = 0` constant would not be excluded; not our case.
- `(inl i, inl i')` with XOR would yield `w_b = O_i ^^ O_i'` (excluded by pair lemma, not available
  here) — but `hguessUse` already rules this shape out, so no extra hypothesis is needed. Checked:
  all four disjuncts of `hguessUse` are constructor mismatches.
- `(none, none)`: allowed by both use-hypotheses; killed by `w0` for both gate types (`a ≠ b`).
- `D = 0`: `inr j` cases are vacuous (`Fin 0` empty) — `rcases` still produces them with `j : Fin 0`,
  and the general argument works anyway.
- Could the goal be false? Only in leaf cases where a witness is required; there the witness is
  produced from `hval` directly. No counterexample.

## 6. Freshness & Anti-Recycling Audit
Fresh node, no prior attempts or decompositions (§5/§6 empty). No `[LEMMA]` children. No sibling
citations: `hAnd`, `hTwo`, `hJ` are hypotheses of the target. Approach mirrors the planned sibling
`card57_gate0_extra` (not cited, only stylistically similar).

## 7. Open Risks
- Syntactic only: the 18-goal `rcases … <;> cases isXor` fan-out; the prover may prefer to handle
  `hobsUse`/`hguessUse` exclusions first via `simp at hobsUse hguessUse` to prune goals. Reducing
  `if true = true` / `if false = true` in `hval` needs `↓reduceIte`/`Bool.false_eq_true`.
- `hw0z` needs `b.val ≠ m.val` from `m ≠ b`; use `fun h => hmb (Fin.ext h.symm)` (decide on
  `b.val = m.val` in `getLsbD_twoPow` has `i = b.val`, `j = m.val`).
