# Blueprint: oneObs_r1_xor_linear_impossible
Revision: 1

## 1. Statement

Exactly the formal target (no change):

```lean
theorem oneObs_r1_xor_linear_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hg : <same four branches for g>)
    (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)) : False
```

Plain mathematics. Write `o_i(w) := (obs w).getLsbD i` and `w_k := w.getLsbD k`. Each of `f`, `g`
is one of: an observation bit `o_i`; `o_p ⊕ o_q`; a high seed bit `w_m` with `m ≥ 5`, `m ≠ b`;
or `w_a ⊕ Y₀` where `Y₀ ∈ {o_{i₀}, o_p ⊕ o_q}`. The claim is that the high seed bit `w_b`
(`b ≥ 5`, `b ≠ a`) is never `f ⊕ g` for all `w`. Every candidate is GF(2)-affine (in fact linear)
in the 64 observation bits plus at most two high seed bits other than `w_b`, using at most 4
observation bits in total.

Calibration. This is a single solid lemma, of the same size and shape as
`obs_affine_ne_bit` / `obs_pair_xor_ne_highBits` in `Minecraft/Decoration/Example_1_0.lean`
(lines ~1280-1390): one call to `hobs.lin_indep` on the 64 test seeds `seed64`, followed by one
evaluation at `w = 2^b`. The only extra work over those templates is a 5-way normal-form case split
for each wire. It is much easier than its parent `card57_oneObs_impossible` (no circuits, no
`hforce1`, no pair witnesses). I expect no genuinely separable hard claims, so the plan is a short
chain of elementary local helper lemmas and no `[LEMMA]` children, as was done for the proved
sibling `oneObs_r0_extra_wire_and_forcing`.

## 2. Strategy

Linear normal form plus one `lin_indep` call. Put every wire in the form
`h(w) = ⟨M, obs w⟩ ⊕ (e ∧ w_m)` where `M : u64` has Hamming weight `≤ 2`, `e : Bool`, and
`5 ≤ m`, `m ≠ b`. XOR the two forms for `f` and `g`. That gives
`w_b = ⟨M₁ ⊕ M₂, obs w⟩ ⊕ (e₁ ∧ w_{m₁}) ⊕ (e₂ ∧ w_{m₂})` with `wt(M₁ ⊕ M₂) ≤ 4`.
On every test seed `seed64 r`, all high bits (`≥ 5`) equal `v_r := [32 ≤ r]`. So the identity turns
into a GF(2) relation `⟨M, obs(seed64 r)⟩ ⊕ 0 ⊕ (χ ∧ v_r) = 0` with `χ := ¬(e₁ ⊕ e₂)` and total
weight `≤ 4 + 0 + 1 ≤ 6`. `hobs.lin_indep` then forces `M = 0`, so `w_b = (e₁ ∧ w_{m₁}) ⊕ (e₂ ∧ w_{m₂})` for every `w`.
At `w = 2^b` the left side is `true` and the right side is `false`, since `m₁, m₂ ≠ b`.
Note that the argument does not need `χ = true` (odd numbers of high bits are fine) and does not
need distinct observation indices (`p = q` makes `M = 0` early, which is harmless).

Source: this adapts the parent blueprint `nodes/card57_oneObs_impossible/scratch/blueprint.md`, step s5.
The `(L, T)`-list bookkeeping there is replaced by a direct `(M, e, m)` normal form, which avoids
`obsMask`/`foldr` induction. The `lin_indep` pattern follows `obs_affine_ne_bit` in
`Minecraft/Decoration/Example_1_0.lean`.

## 3. Proof

Notation: `wt M := (Finset.univ.filter (fun t : Fin 64 => M.getLsbD t.val = true)).card`. This is
the exact expression in `hobs.lin_indep`. Do NOT introduce a new `def` for it; write it out, or use
a local `notation`/`let` only if convenient.

Every helper below is a local `lemma` in the prover's file, with its full proof given.
Example_1_0.lean is a `module` whose helpers are not importable, so copy the proofs instead of citing them.

1. [s1] [ELEM] wt_twoPow_le : `∀ i : Fin 64, (Finset.univ.filter (fun t : Fin 64 => (BitVec.twoPow 64 i.val).getLsbD t.val = true)).card ≤ 1`.

   Proof. The filter is a subset of `{i}`. If `t` is in the filter, then
   `BitVec.getLsbD_twoPow` rewrites the condition to `decide (i.val < 64) && decide (i.val = t.val) = true`.
   So `i.val = t.val` and `t = i` (`Fin.ext`). Conclude with `Finset.card_le_card` and `Finset.card_singleton`.
   Lean: `calc _ ≤ ({i} : Finset (Fin 64)).card := Finset.card_le_card (by intro t ht; simp [BitVec.getLsbD_twoPow] at ht ⊢; omega / exact (Fin.ext ht).symm) _ = 1 := Finset.card_singleton i`.

2. [s2] [ELEM] wt_twoPow_xor_twoPow_le : `∀ p q : Fin 64, (Finset.univ.filter (fun t : Fin 64 => (BitVec.twoPow 64 p.val ^^^ BitVec.twoPow 64 q.val).getLsbD t.val = true)).card ≤ 2`.

   Proof. The filter is a subset of `{p, q}`. If `t ≠ p` and `t ≠ q`, then by `BitVec.getLsbD_xor`
   and `BitVec.getLsbD_twoPow` both summands are `false` (`decide (p.val = t.val) = false`
   because `p.val ≠ t.val`). Their XOR is `false`, which contradicts membership. Conclude with
   `Finset.card_le_card` and `Finset.card_le_two : ({a, b} : Finset α).card ≤ 2` (confirmed by probe).

3. [s3] [ELEM] wt_xor_le : `∀ M₁ M₂ : u64, (Finset.univ.filter (fun t : Fin 64 => (M₁ ^^^ M₂).getLsbD t.val = true)).card ≤ (Finset.univ.filter (fun t : Fin 64 => M₁.getLsbD t.val = true)).card + (Finset.univ.filter (fun t : Fin 64 => M₂.getLsbD t.val = true)).card`.

   Proof. The left filter is a subset of the union of the two right filters. If
   `(M₁ ^^^ M₂).getLsbD t = (M₁.getLsbD t ^^ M₂.getLsbD t) = true` (`BitVec.getLsbD_xor`), then
   one of the two bits is `true`: if both were `false`, the XOR would be `false`. Use `Finset.mem_union`,
   `Finset.mem_filter`, and a `cases` on the two Bools. Then
   `(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)`.
   (`Finset.card_union_le` was confirmed by probe; it needs `DecidableEq (Fin 64)`, which is automatic.)

4. [s4] [ELEM] seed64_getLsbD_hi : `∀ (r : Fin 64) (k : ℕ), 5 ≤ k → k < 64 → (seed64 r).getLsbD k = decide (32 ≤ r.val)`.

   Proof (verbatim from Example_1_0.lean lines 452-459). `unfold seed64; split_ifs with h`.
   - Case `r.val < 32`. `(BitVec.ofNat 64 r.val).getLsbD k = (decide (k < 64) && r.val.testBit k)`
     (`BitVec.getLsbD_ofNat`). Since `r.val < 32 = 2^5 ≤ 2^k` (`Nat.pow_le_pow_right`),
     `Nat.testBit_lt_two_pow` gives `false`. The RHS is `decide (32 ≤ r.val) = false` by `omega`.
   - Case `32 ≤ r.val`. `(allOnes ^^^ ofNat 64 (r.val - 32)).getLsbD k = (decide (k < 64) ^^ false) = true`
     (`BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`, and the previous bullet with `r.val - 32 < 32`).
     The RHS is `true`.

5. [s5] [ELEM] wire_normal_form : for `obs`, `a b : Fin 64` with `5 ≤ a.val`, `a ≠ b`,
   `p q : Fin 64`, `Y₀` satisfying `hY₀`, and any `h : u64 → Bool` satisfying the four-branch
   hypothesis (literally the shape of `hf`, with `h` in place of `f`):
   `∃ (M : u64) (e : Bool) (m : Fin 64), (Finset.univ.filter (fun t : Fin 64 => M.getLsbD t.val = true)).card ≤ 2 ∧ 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = (gf2InnerProduct M (obs w) ^^ (e && w.getLsbD m.val))`.

   Proof. Write `rcases hh with ⟨i, hi⟩ | hpq | ⟨m, hm5, hmb, hm⟩ | haY`. Choose the following
   witnesses. Every equality comes from `gf2Dot_unit (obs w) i : gf2InnerProduct (BitVec.twoPow 64 i.val) (obs w) = (obs w).getLsbD i.val`,
   `gf2Dot_xor`, `gf2Dot_zero`, and pure Bool algebra (all checked by truth table in §4, K3).

   | branch | `M` | `e` | `m` | weight proof | value identity |
   |---|---|---|---|---|---|
   | `h = o_i` | `twoPow 64 i` | `false` | `a` | s1 (`≤ 1 ≤ 2`) | `o_i = o_i ⊕ (false ∧ w_a)`: `gf2Dot_unit`, `Bool.false_and`, `Bool.xor_false` |
   | `h = o_p ⊕ o_q` | `twoPow 64 p ^^^ twoPow 64 q` | `false` | `a` | s2 | `gf2Dot_xor`, `gf2Dot_unit` twice, `Bool.false_and`, `Bool.xor_false` |
   | `h = w_m` (`5 ≤ m`, `m ≠ b`) | `0#64` | `true` | `m` | filter is empty (`BitVec.getLsbD_zero`), so `card = 0 ≤ 2` (`simp`) | `w_m = false ⊕ (true ∧ w_m)`: `gf2Dot_zero`, `Bool.true_and`, `Bool.false_xor` |
   | `h = w_a ⊕ Y₀`, `Y₀ = o_{i₀}` | `twoPow 64 i₀` | `true` | `a` | s1 | `w_a ⊕ o_{i₀} = o_{i₀} ⊕ (true ∧ w_a)`: `gf2Dot_unit`, `Bool.true_and`, `Bool.xor_comm` |
   | `h = w_a ⊕ Y₀`, `Y₀ = o_p ⊕ o_q` | `twoPow 64 p ^^^ twoPow 64 q` | `true` | `a` | s2 | `w_a ⊕ (o_p ⊕ o_q) = (o_p ⊕ o_q) ⊕ (true ∧ w_a)`: `gf2Dot_xor`, `gf2Dot_unit`, `Bool.true_and`, `Bool.xor_comm` |

   For the last two rows, first `rcases hY₀ with ⟨i₀, hi₀⟩ | hY`. Then rewrite `haY w`, `hi₀ w` / `hY w`.
   In the `e = false` rows, `m := a` is admissible because `5 ≤ a.val` (`ha`) and `a ≠ b` (`hab`),
   and its value never matters because `false && _ = false`.
   A robust way to close each value identity: after rewriting the `gf2Dot_*` lemmas, `generalize`
   the 2-3 Bool atoms and `revert ...; decide`, or just `simp [Bool.xor_comm]` / `cases` the atoms.

6. [s6] [ELEM] [CRUX] mask_two_highBits_ne_bit : for `obs` with `hobs : DecObsProps11 obs`,
   `b : Fin 64` with `5 ≤ b.val`, `M : u64` with `wt M ≤ 4`, `e₁ e₂ : Bool`, and
   `m₁ m₂ : Fin 64` with `5 ≤ m₁.val`, `5 ≤ m₂.val`, `m₁ ≠ b`, `m₂ ≠ b`:
   `¬ ∀ w : u64, w.getLsbD b.val = (gf2InnerProduct M (obs w) ^^ ((e₁ && w.getLsbD m₁.val) ^^ (e₂ && w.getLsbD m₂.val)))`.

   Proof. Assume `H` is the universally quantified identity.
   - (6a) Seed relation. Fix `r : Fin 64` and put `v := decide (32 ≤ r.val)`. By s4 (with `b.isLt`,
     `m₁.isLt`, `m₂.isLt`), `(seed64 r).getLsbD b.val = v`, `(seed64 r).getLsbD m₁.val = v`, and
     `(seed64 r).getLsbD m₂.val = v`. So `H (seed64 r)` reads `v = (X ^^ ((e₁ && v) ^^ (e₂ && v)))`
     with `X := gf2InnerProduct M (obs (seed64 r))`. The pure Bool fact (K1, truth table in §4)
     `∀ X v e₁ e₂ : Bool, v = (X ^^ ((e₁ && v) ^^ (e₂ && v))) → ((X ^^ false) ^^ ((!(e₁ ^^ e₂)) && v)) = false`
     (`by decide`) gives the relation
     `(gf2InnerProduct M (obs (seed64 r)) ^^ false ^^ ((!(e₁ ^^ e₂)) && decide (32 ≤ r.val))) = false`.
     `^^` is left-associative, so this is literally the shape `hobs.lin_indep` requires with
     `c1 := false`, `chi := !(e₁ ^^ e₂)`.
   - (6b) Weight. `wt M + false.toNat + (!(e₁ ^^ e₂)).toNat ≤ 4 + 0 + 1 ≤ 6`
     (`Bool.toNat_false`, `Bool.toNat_le`; `omega`).
   - (6c) `(hobs.lin_indep M false (!(e₁ ^^ e₂)) hweight hrel).1 : M = 0`.
   - (6d) Evaluate at `2^b`. Substitute `M = 0` into `H (BitVec.twoPow 64 b.val)`.
     LHS: `(twoPow 64 b).getLsbD b.val = (decide (b.val < 64) && decide (b.val = b.val)) = true` (`BitVec.getLsbD_twoPow`, `b.isLt`).
     RHS: `gf2InnerProduct 0 _ = false` (`gf2Dot_zero`; `0` vs `0#64` are the same term up to `OfNat`,
     use `simp` if `rw` does not fire). `(twoPow 64 b).getLsbD m_k.val = (true && decide (b.val = m_k.val)) = false`
     because `b.val ≠ m_k.val` (from `m_k ≠ b` via `Fin.val_ne_of_ne`/`Fin.ext`). So the RHS is
     `false ^^ ((e₁ && false) ^^ (e₂ && false)) = false`. `true = false` is a contradiction.
     Lean: `simp [BitVec.getLsbD_twoPow, b.isLt, Fin.val_ne_of_ne hm₁b.symm, Fin.val_ne_of_ne hm₂b.symm] at h2b`
     or the exact template `twoPow_getLsbD_self` / `twoPow_getLsbD_ne` from Example_1_0.lean lines 89-99.

7. [s7] [ELEM] Main proof.
   - `obtain ⟨M₁, e₁, m₁, hw₁, hm₁5, hm₁b, hf'⟩ := wire_normal_form ha hab p q Y₀ hY₀ f hf`.
   - `obtain ⟨M₂, e₂, m₂, hw₂, hm₂5, hm₂b, hg'⟩ := wire_normal_form ha hab p q Y₀ hY₀ g hg`.
   - Weight: `wt (M₁ ^^^ M₂) ≤ wt M₁ + wt M₂ ≤ 2 + 2 = 4` (s3, `omega`).
   - Identity: for every `w`, `w.getLsbD b.val = (gf2InnerProduct (M₁ ^^^ M₂) (obs w) ^^ ((e₁ && w.getLsbD m₁.val) ^^ (e₂ && w.getLsbD m₂.val)))`.
     Proof: `rw [hval w, hf' w, hg' w, gf2Dot_xor]`, then the Bool fact (K2)
     `∀ A₁ A₂ y₁ y₂ : Bool, ((A₁ ^^ y₁) ^^ (A₂ ^^ y₂)) = ((A₁ ^^ A₂) ^^ (y₁ ^^ y₂))` (`by decide`).
   - Apply s6 with `M := M₁ ^^^ M₂` to get `False`.

## 4. Supporting Evidence & Positive Test Cases

All Bool identities were checked by exhaustive truth table in `scratch/check_bool.py`
(output: `all checks passed, K1 failures: 0`):

- K1 (seed relation, s6a): all 16 assignments of `(X, v, e₁, e₂)`. Whenever
  `v = X ⊕ ((e₁∧v) ⊕ (e₂∧v))`, `X ⊕ 0 ⊕ (¬(e₁⊕e₂) ∧ v) = 0`. Derivation:
  `X = v ⊕ ((e₁⊕e₂)∧v) = v ∧ ¬(e₁⊕e₂)`, and XOR-ing with the same term gives `0`. Table for `v = 1`:

  | e₁ | e₂ | forced X | χ = ¬(e₁⊕e₂) | X ⊕ (χ∧v) |
  |---|---|---|---|---|
  | 0 | 0 | 1 | 1 | 0 |
  | 0 | 1 | 0 | 0 | 0 |
  | 1 | 0 | 0 | 0 | 0 |
  | 1 | 1 | 1 | 1 | 0 |

  For `v = 0`: forced `X = 0` and `χ ∧ v = 0`.
- K2 (combination, s7): all 16 assignments.
- K3 (normal-form value identities, s5): all 32 assignments of `(o_i, o_p, o_q, w_m, w_a)` for all 5 rows.
- K4 (evaluation at `2^b`, s6d): `0 ⊕ ((e₁∧0) ⊕ (e₂∧0)) = 0` for all `e₁, e₂`.
- K5 (weights, s2/s3): `popcount(2^p ⊕ 2^q) ≤ 2` for all 4096 pairs (`= 0` when `p = q`), and
  `popcount(M₁⊕M₂) ≤ popcount M₁ + popcount M₂` on 10^4 random 64-bit pairs.
- K6 (s4): bit `k ≥ 5` of `seed64 r` equals `[r ≥ 32]` for all 64 × 59 pairs `(r, k)`.

Worked instance. `f = o_3`, `g = w_a ⊕ (o_7 ⊕ o_9)`. Normal forms: `(2^3, false, a)` and
`(2^7 ⊕ 2^9, true, a)`. Combined: `M = 2^3 ⊕ 2^7 ⊕ 2^9` (weight 3), `e₁ ⊕ e₂ = 1`, so `χ = 0`.
The relation on seeds is `⟨M, obs(seed64 r)⟩ = 0` for all `r`, which has weight `3 ≤ 6`, so `M = 0`.
But `M ≠ 0`, so `lin_indep` already contradicts it here. In the general argument we do not need to
know `M ≠ 0`: we just conclude `M = 0` and finish at `2^b`.

Worked degenerate instance. `f = g = w_m` (`m ≠ b`): `M = 0`, `e₁ = e₂ = 1`, `χ = 1`. The relation on
seeds `0 ⊕ 0 ⊕ (1 ∧ v_r) = 0` fails at `r = 32`, so `lin_indep` gives `M = 0` (and `chi = false`,
which is already absurd). Either way, step 6d also closes it: at `2^b`, `1 = (1∧0) ⊕ (1∧0) = 0`.

Mathlib/project names confirmed by `#check` probe (`scratch/probe.lean`, all resolved):
`BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`,
`BitVec.getLsbD_xor`, `BitVec.getLsbD_zero`, `BitVec.getLsbD_ofNat`, `BitVec.getLsbD_allOnes`,
`Nat.testBit_lt_two_pow`, `Finset.card_union_le`, `Finset.card_le_card`, `Finset.card_le_two`,
`Finset.card_singleton`, `Finset.card_insert_le`, `gf2Dot_zero`, `gf2Dot_xor`,
`gf2Dot_unit : gf2InnerProduct (BitVec.twoPow n ↑idx) v = v.getLsbD ↑idx`, `Bool.xor_comm`,
`Bool.xor_assoc` (which shows `^^` is left-associative), and `Bool.toNat_le`.

## 5. Adversarial Refutation & Falsification Attempts

1. `p = q`. `o_p ⊕ o_p = 0`. In s5 the mask is `twoPow p ^^^ twoPow p = 0`, with weight `0 ≤ 2`, and
   the identity still holds, so nothing needs `p ≠ q`. Avoided.
2. Odd number of high bits (`e₁ ⊕ e₂ = 1`, e.g. `f = o_i`, `g = w_m`). Then `χ = false`, and
   `lin_indep` alone cannot contradict `χ`. The plan uses only the first conjunct `M = 0` and
   finishes at `2^b`. Avoided.
3. `f = g` (same wire twice). `M₁ ^^^ M₁ = 0` and `e₁ ⊕ e₁ = 0`, so `χ = 1`. The `2^b` evaluation
   gives `1 = 0`. Avoided.
4. `m₁ = m₂` (e.g. `f = w_a ⊕ o_i`, `g = w_a ⊕ o_j`, or `f = w_m`, `g = w_m`). The high parts cancel
   pointwise. s6 never assumes `m₁ ≠ m₂`, and at `2^b` both are `0`. Avoided.
5. `m = a` in the branch `w_m`. Allowed by the hypothesis (`m ≠ b` only). It is covered: `a ≥ 5`, `a ≠ b`.
6. Weight bound. The worst case is 2 + 2 observation bits plus `χ = 1`, total `5 ≤ 6`. The budget is fine.
   (A third `o` bit would still fit, but it never occurs.)
7. Could `b` coincide with a test-seed low bit? No: `hb : 5 ≤ b.val`, so s4 applies to `b`. Without
   `hb` the seed relation would involve `o_b`-like low bits. `hb` is used exactly in step 6a.
8. Is `hab` needed? Yes, in s5 (`m := a` must satisfy `m ≠ b`). Without it, `f = w_a ⊕ 0` with `a = b`
   would be a genuine counterexample: `w_b = w_b ⊕ 0`. This hypothesis is in the target.
9. Is `lin_indep` applied with the exact Lean shape? The target shape is
   `(gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false`, which
   parses as `((G ^^ c1) ^^ (chi && v)) = false`. K1 produces exactly `((X ^^ false) ^^ ((!(e₁ ^^ e₂)) && v)) = false`. Matches.

No counterexample was found. The proof is purely deductive from `lin_indep`, `gf2Dot_*`, and Bool algebra.

## 6. Freshness & Anti-Recycling Audit

- §5/§6 of context.md: 0 prior proof or decomposition attempts, and no retired subgoals.
- No `[LEMMA]` children are proposed, so nothing is recycled. No unproved sibling is cited: the
  siblings `oneObs_r1_and_impossible` and `oneObs_r1_xor_obsAnd_impossible` are unrelated and unused.
- The only external results used are public `gf2Dot_zero/xor/unit` (Minecraft.Computability.CircuitIR),
  the scaffold's `DecObsProps11`/`seed64`, and core `BitVec`/`Finset` lemmas confirmed by probe.

## 7. Open Risks

- s5 is the longest step: 5 branches, each needs a mask weight bound and a Bool identity. The risk is
  only tactic friction (e.g. `rw [gf2Dot_unit]` needing the exact form
  `BitVec.twoPow 64 i.val` with `i : Fin 64`). `gf2Dot_unit (obs w) i` produces exactly that form.
- s6d: `M = 0` arrives as `M = 0`, not `0#64`. `gf2Dot_zero` is stated for `0#m`. If `rw` fails,
  use `subst`, then `simp` (`gf2Dot_zero` is `@[simp]`), or `show gf2InnerProduct (0#64) _ = _`.
- s1/s2: proving filter subset goals with `BitVec.getLsbD_twoPow` produces `decide (i.val = t.val)`.
  Close it with `Fin.ext`/`omega` after `simp`.
