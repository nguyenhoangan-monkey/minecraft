# Blueprint: card57_gate0_extra
Revision: 1

## 1. Statement
Write `O(w) := (obs w).getLsbD i`, `A(w) := w.getLsbD a`, `U_j(w) := U w j`. Hypotheses:
- `hAnd`: for every obs-bit index `i`, every high position `x ≥ 4` and every `Y : u64 → Bool`,
  the identity `∀ w, (O_i(w) && Y w) = w_x` fails.
- `hTwo`: for every `i` and distinct high positions `p ≠ q` (both `≥ 4`), the identity
  `∀ w, O_i(w) = w_p ^^ w_q` fails.
- `hJ`: every `j ∈ J` has `U_j = w_m` (pointwise in `w`) for some `m ≥ 4`, `m ≠ a`.
- `hval`: `∀ w, A(w) = if isXor then O(w) ^^ U_j(w) else O(w) && U_j(w)`, with `a ≥ 4`.

Goal: `∃ i₀ α₀, α₀ ∉ J ∧ ∀ w, U w α₀ = A(w) ^^ (obs w).getLsbD i₀`.
No difference from the formal signature.

Calibration: this is a pure case split plus Boolean xor cancellation — a "one solid ELEM"
lemma, easier than any textbook exercise. It breaks into zero separable claims; the plan has no
`[LEMMA]` children and no crux.

## 2. Strategy
Case on `isXor`. AND case: `hval` is exactly an instance of the forbidden identity in `hAnd`
(with `x = a`, `Y = fun w => U w j`), contradiction. XOR case: rearrange `A = O ^^ U_j` to
`U_j = A ^^ O`; if `j ∉ J` take `i₀ = i`, `α₀ = j`; if `j ∈ J` then `U_j = w_m` with `m ≥ 4`,
`m ≠ a`, so `O = A ^^ w_m = w_a ^^ w_m`, which is forbidden by `hTwo` with `p = a`, `q = m`.

## 3. Proof

1. [s1] [ELEM] Case split `cases isXor` (Bool: `false` = AND gate, `true` = XOR gate).

   After `cases`, `hval` becomes (by `if_neg`/`if_pos` on `false = true` / `true = true`,
   i.e. `simp only [Bool.false_eq_true, if_false, if_true]` or `simp at hval` / `↓reduceIte`):
   - `isXor = false`: `hval : ∀ w, w.getLsbD a.val = ((obs w).getLsbD i.val && U w j)`.
   - `isXor = true`:  `hval : ∀ w, w.getLsbD a.val = ((obs w).getLsbD i.val ^^ U w j)`.

2. [s2] [ELEM] AND case (`isXor = false`) is contradictory.

   `exfalso; exact hAnd i a ha (fun w => U w j) (fun w => (hval w).symm)`.
   Here `hAnd i a ha Y : ¬ ∀ w, ((obs w).getLsbD i.val && Y w) = w.getLsbD a.val`, and
   `(hval w).symm : ((obs w).getLsbD i.val && U w j) = w.getLsbD a.val` is exactly the
   instance with `Y = fun w => U w j` (beta-reduces definitionally).

3. [s3] [ELEM] XOR rearrangement (`isXor = true`): for all `w`,
   `U w j = (w.getLsbD a.val ^^ (obs w).getLsbD i.val)` and
   `(obs w).getLsbD i.val = (w.getLsbD a.val ^^ U w j)`.

   Pure Boolean fact: from `A = O ^^ U` we get `A ^^ O = (O ^^ U) ^^ O = U` and
   `A ^^ U = (O ^^ U) ^^ U = O`. In Lean: `rw [hval w]` then
   `cases (obs w).getLsbD i.val <;> cases U w j <;> rfl` (or `simp` / `decide` after
   generalizing the two Booleans), or algebraically via `Bool.xor_assoc`, `Bool.xor_comm`,
   `Bool.xor_self`, `Bool.xor_false` (all confirmed by `#check`, shapes:
   `Bool.xor_assoc : (x ^^ y ^^ z) = (x ^^ (y ^^ z))`, `Bool.xor_self : (x ^^ x) = false`,
   `Bool.xor_false : (x ^^ false) = x`, `Bool.xor_comm : (x ^^ y) = (y ^^ x)`).
   Safest: `have h := hval w; revert h; cases w.getLsbD a.val <;> cases (obs w).getLsbD i.val <;>
   cases U w j <;> simp` (8 truth-table rows; see §4).

4. [s4] [ELEM] XOR case, sub-case `j ∉ J`: witness.

   `exact ⟨i, j, hjJ, fun w => (s3 first identity) w⟩`.

5. [s5] [ELEM] XOR case, sub-case `j ∈ J`: contradiction via `hTwo`.

   `obtain ⟨m, hm4, hma, hmw⟩ := hJ j hjJ`, so `hmw : ∀ w, U w j = w.getLsbD m.val`.
   Then for all `w`: `(obs w).getLsbD i.val = (w.getLsbD a.val ^^ U w j)` (s3 second identity)
   `= (w.getLsbD a.val ^^ w.getLsbD m.val)` (rewrite with `hmw w`).
   `exfalso; exact hTwo i a m ha hm4 (Ne.symm hma) (fun w => by rw [s3second w, hmw w])`.
   Note `hma : m ≠ a`, and `hTwo` wants `p ≠ q` with `p = a`, `q = m`, i.e. `a ≠ m` = `hma.symm`.

Combine: `by_cases hjJ : j ∈ J` inside the `true` branch selects s4 or s5. All cases closed.

## 4. Supporting Evidence & Positive Test Cases
Truth table of the xor rearrangement (`scratch/test_cases.py`, all rows where `A = O ^^ U`):

| A | O | U | A^^O | A^^U |
|---|---|---|------|------|
| F | F | F | F (=U) | F (=O) |
| F | T | T | T (=U) | T (=O) |
| T | F | T | T (=U) | F (=O) |
| T | T | F | F (=U) | T (=O) |

All four consistent rows satisfy `U = A ^^ O` and `O = A ^^ U`; script asserts pass.
Argument-order check: `hAnd i a ha Y` matches binder order `(i x : Fin 64) (4 ≤ x.val) (Y)`;
`hTwo i a m ha hm4 hne` matches `(i p q) (4 ≤ p) (4 ≤ q) (p ≠ q)`.

## 5. Adversarial Refutation & Falsification Attempts
- Could the goal be false when `j ∈ J` in the XOR case? Only if `obs_i = w_a ^^ w_m` is
  realizable, which `hTwo` forbids since `a ≠ m` (from `hJ`'s `m ≠ a`) and both `≥ 4`. The
  `m ≠ a` hypothesis is load-bearing: without it, `m = a` gives `obs_i = w_a ^^ w_a = false`
  constant, not excluded by `hTwo`. It is present, so no gap.
- AND case with `U_j` arbitrary: `hAnd` quantifies over all `Y`, so no restriction on `j ∈ J`
  needed. Covered.
- `D = 0`: then `Fin D` is empty, but `j : Fin D` is given, so the case is vacuous; no issue.
- Witness `α₀ = j ∉ J` uses the given `j` directly; no choice needed.
No counterexample found; the statement is a direct consequence of the hypotheses.

## 6. Freshness & Anti-Recycling Audit
No `[LEMMA]` children; no prior decomposition attempts (§5/§6 empty). No sibling citations:
`hAnd`/`hTwo` are hypotheses of the target, not external lemmas.

## 7. Open Risks
- Only syntactic risk: reducing `if true = true then … else …` in `hval` after `cases isXor`.
  `simp only [if_true, if_false, Bool.false_eq_true, ↓reduceIte] at hval` or plain
  `simp only [↓reduceIte] at hval` handles it; alternatively work with `hval w` and `simp`.
