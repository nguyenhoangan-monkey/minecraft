# Blueprint: card57_close
Revision: 1

## 1. Statement
Notation: `w_p := w.getLsbD p`, `O_i(w) := (obs w).getLsbD i`. We are given:
- hOne: no observation bit equals one high (index ≥ 4) bit of w, for all w.
- hPair: no XOR of two observation bits equals `w_a ⊕ w_b` with distinct high a, b.
- hB1: for every i there is r < 16 with `O_i(allOnes ⊕ r) = false`.
- J ⊆ Fin D, |J| ≥ 57, and each j ∈ J has `U w j = w_{m_j}` for some m_j ≥ 4.
- α₀ ∉ J with `U w α₀ = w_a ⊕ O_{i₀}(w)` (a ≥ 4).
- α₁ ∉ J with either `U w α₁ = w_b ⊕ O_{i₁}(w)` or `U w α₁ = w_b ⊕ w_a` (b ≥ 4, a ≠ b).
- hforce: `D ≤ 58`, or: for every w, if `U w j = true` for all j ∈ J, then `U w e = false` for all e ∉ J.

Goal: False. This is the formal signature exactly as given.

Calibration: an easy closing lemma, much simpler than the sibling lemmas already
proved (e.g. `card57_gate0_extra`). It splits on `hforce`. One branch is a
counting argument (57 + 2 > 58). The other evaluates at one specific w. There is
no hard separable claim, so every step is `[ELEM]` with its full proof written
below. The proof should be about 30–40 lines of Lean.

## 2. Strategy
Case on `hforce`.
(A) `D ≤ 58`: first, α₀ ≠ α₁. If they were equal, the two formulas for `U w α₀` would
give either `O_{i₀} ⊕ O_{i₁} = w_a ⊕ w_b` (contradicting hPair) or `O_{i₀} = w_b`
(contradicting hOne). Then `insert α₀ (insert α₁ J)` has card `|J| + 2 ≥ 59`, and this
is a Finset of `Fin D`, so its card is at most D ≤ 58. Contradiction.
(B) Forcing: take r from `hB1 i₀` and set `w := allOnes ⊕ ofNat r`. Every bit of w at
an index ≥ 4 is 1, so `U w j = true` for every j ∈ J. Forcing then gives
`U w α₀ = false`, i.e. `true ⊕ O_{i₀}(w) = false`, so `O_{i₀}(w) = true`. This contradicts
the choice of r. Branch (B) never uses α₁.

## 3. Proof

1. [s1] [ELEM] Case split on `hforce` with `rcases hforce with hD | hF`.

2. [s2] [ELEM] (Branch A) Claim `α₀ ≠ α₁`. Assume `heq : α₀ = α₁` and `subst` it, so every
   statement about α₁ is now about α₀. Case on `h1`:
   - `Or.inl ⟨i₁, h1'⟩`: for every w, `h0 w` and `h1' w` give
     `w_a ⊕ O_{i₀}(w) = U w α₀ = w_b ⊕ O_{i₁}(w)`. Apply
     `hPair i₀ i₁ a b ha hb hab` to the function `fun w => ...`, which must prove
     `O_{i₀}(w) ⊕ O_{i₁}(w) = w_a ⊕ w_b`. Proof of that: let `e := (h0 w).symm.trans (h1' w)`,
     so `e : (w_a ^^ O_{i₀}) = (w_b ^^ O_{i₁})`. Generalize the four Bools and
     check all 16 cases (`revert e; cases w_a <;> cases O_{i₀} <;> cases w_b <;> cases O_{i₁} <;> decide`,
     or `simp` with `Bool.xor` lemmas). Identity: if x⊕y = z⊕t then y⊕t = x⊕z.
     This is checked in §4.
   - `Or.inr h1'`: `e : (w_a ^^ O_{i₀}) = (w_b ^^ w_a)` for every w. Then
     `O_{i₀}(w) = w_b`, by the 8-case Bool check (x⊕y = z⊕x ⟹ y = z). Apply
     `hOne i₀ b hb` to `fun w => ...`.

3. [s3] [ELEM] (Branch A, counting) Use `classical`. Let `S := insert α₀ (insert α₁ J)`.
   - `Finset.card_insert_of_notMem hα₁ : (insert α₁ J).card = J.card + 1`.
   - `α₀ ∉ insert α₁ J`: by `Finset.mem_insert`, membership means `α₀ = α₁` (excluded by s2)
     or `α₀ ∈ J` (excluded by `hα₀`).
   - Therefore `S.card = J.card + 2` by `Finset.card_insert_of_notMem` again.
   - `Finset.card_le_univ S : S.card ≤ Fintype.card (Fin D)`, and `Fintype.card_fin D`
     rewrites this to `S.card ≤ D`.
   - Now `57 ≤ J.card`, `S.card = J.card + 2`, `S.card ≤ D`, `D ≤ 58`. `omega` closes it.

4. [s4] [ELEM] (Branch B, choosing the witness) `obtain ⟨r, hr⟩ := hB1 i₀`. Set
   `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`, so
   `hr : (obs w).getLsbD i₀.val = false`.

5. [s5] [ELEM] (Branch B, high bits of w) Claim: for every `p : Fin 64` with `4 ≤ p.val`,
   `w.getLsbD p.val = true`. Proof:
   `BitVec.getLsbD_xor` gives `w.getLsbD p = (allOnes 64).getLsbD p ^^ (ofNat 64 r).getLsbD p`.
   `BitVec.getLsbD_allOnes` rewrites the first term to `decide (p < 64) = true`, using `p.isLt`.
   `BitVec.getLsbD_ofNat` rewrites the second to `decide (p < 64) && r.testBit p`, and
   `Nat.testBit_lt_two_pow` makes `r.testBit p = false`. Its hypothesis is `r.val < 2^p.val`:
   `r.val < 16 = 2^4 ≤ 2^p.val`, by `r.isLt` and `Nat.pow_le_pow_right (by norm_num) hp`.
   So the bit is `true ^^ false = true`.
   (Expected tactic: `simp [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, p.isLt, Nat.testBit_lt_two_pow hlt]`.)

6. [s6] [ELEM] (Branch B, applying the forcing) For every j ∈ J, take `⟨m, hm4, hmw⟩ := hJ j hj`.
   Then `U w j = w.getLsbD m.val = true` by `hmw w` and s5 applied to m. So
   `hF w (fun j hj => ...) α₀ hα₀ : U w α₀ = false`. Rewrite with `h0 w` to get
   `(w.getLsbD a.val ^^ (obs w).getLsbD i₀.val) = false`. s5 applied to a gives
   `w.getLsbD a.val = true`, so `(true ^^ (obs w).getLsbD i₀.val) = false`. Rewrite with
   `hr` to get `(true ^^ false) = false`, i.e. `true = false`. Contradiction
   (`simp_all` or `rw [...] at h; exact absurd h (by decide)`).

## 4. Supporting Evidence & Positive Test Cases
- Mathlib names, checked with a `#check` probe in `scratch/probe.lean`; all exist with these shapes:
  - `BitVec.getLsbD_xor : (x ^^^ y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i)`
  - `BitVec.getLsbD_allOnes : (allOnes v).getLsbD i = decide (i < v)`
  - `BitVec.getLsbD_ofNat n x i : (ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`
  - `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false`
  - `Finset.card_le_univ s : s.card ≤ Fintype.card α`
  - `Finset.card_insert_of_notMem : a ∉ s → (insert a s).card = s.card + 1`
  - `Fintype.card_fin`, `Finset.mem_insert`.
- `scratch/test_cases.py` passes all of these checks:
  - The 16-row truth table for s2(i): x⊕y = z⊕t ⟹ y⊕t = x⊕z.
  - The 8-row table for s2(ii): x⊕y = z⊕x ⟹ y = z.
  - For all r ∈ {0..15}: every bit of (2^64−1) ⊕ r at positions 4..63 is 1 (s5).
  - s6: 1 ⊕ o = 0 ⟹ o = 1.
- Counting in branch A: |J| ≥ 57 and two extra distinct indices give at least 59 > 58 ≥ D.

## 5. Adversarial Refutation & Falsification Attempts
- Could α₀ = α₁? s2 rules this out, using hPair (first disjunct of h1) or hOne (second
  disjunct). Both hypotheses are available in the exact form needed. hPair needs
  `a ≠ b`, `4 ≤ a`, `4 ≤ b`, and all three are hypotheses. hOne needs `4 ≤ b`, which is `hb`.
- Could a high bit of w fail to be 1? Only if `r.testBit p` were true for some p ≥ 4,
  which needs r ≥ 16. But r : Fin 16. Checked for all 16 values.
- Does branch B need the m_j to differ from a? No. All high bits of w are 1, so it does not
  matter whether m_j = a.
- D = 0 or a small D: J ⊆ Fin D with |J| ≥ 57 already forces D ≥ 57. No degenerate case
  breaks the counting, which uses only `card_le_univ`.
- Branch B with D ≤ 58 also true: rcases takes whichever disjunct is given, and both
  branches are closed independently.
- Hypotheses not used: `α₁` in branch B, and `hJcard` in branch B. This is harmless.

## 6. Freshness & Anti-Recycling Audit
No `[LEMMA]` children are proposed. Nothing is recycled. No unproved sibling is cited.
No §6 decomposition history exists for this node.

## 7. Open Risks
- s5's `simp` call may need `Nat.testBit_lt_two_pow` instantiated with an explicit `hlt`.
  The fallback is to rewrite step by step with the listed lemmas.
- s2's Bool case analysis: the Bools are `getLsbD` applications. Use `generalize` or
  `cases h : w.getLsbD a.val`, or `revert e; cases ... <;> simp`, to avoid dependency issues.
  `Bool.xor` facts such as `Bool.xor_left_comm` and `Bool.xor_self` also work.
