# Blueprint: oneObs_r1_xor_obsAnd_impossible
Revision: 1

## 1. Statement

Formal target (verbatim from context §2):
```lean
theorem oneObs_r1_xor_obsAnd_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
    {a b : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (p q : Fin 64) (Y₀ : u64 → Bool)
    (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
      (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)))
    (f g : u64 → Bool)
    (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
      (∀ w : u64, f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
      (∀ w : u64, f w = (w.getLsbD a.val ^^ Y₀ w)))
    (hg : <same four branches for g>)
    (hval : ∀ w : u64, w.getLsbD b.val = (f w ^^ g w)) : False
```

Plain mathematics. Write `o_i(w) := (obs w).getLsbD i` and `w_k := w.getLsbD k`.
Assume `Y₀ ∈ {o_{i₀}, o_p ∧ o_q}` and that each of `f`, `g` is one of
`o_i`, `o_p ∧ o_q`, `w_m` (with `m ≥ 5`, `m ≠ b`), or `w_a ⊕ Y₀`, where `a, b ≥ 5` and `a ≠ b`.
Then the identity `w_b = f(w) ⊕ g(w)` for all `w` is impossible. Same statement as the formal one, no change.

The proof only looks at the **test set** `T_b := B₀ ∪ {2^b}`, where
`B₀ := {BitVec.ofNat 64 r | r : Fin 32}`. On `T_b` every seed bit at a position `k ≥ 5`, `k ≠ b`
is `0`, so every allowed wire collapses to `0`, `o_i`, or `o_p ∧ o_q`. A 3×3 case table then
finishes using only `hobs.pair_11_B0`, `hobs.pair_01_B0` and the self-cancellation `x ⊕ x = 0` at `2^b`.

Calibration: about as hard as one finite-case exercise, comparable to the private
`card58_*` helper lemmas in `Minecraft/Decoration/Example_1_0.lean`, and much easier than its parent
`card57_oneObs_impossible`. I see two separable claims. (i) A bitvector collapse lemma that only
evaluates bits of `ofNat r` and `twoPow b` and never uses `obs` properties. (ii) A pure
`DecObsProps11` case table that never touches seed bits. The glue is a few lines. So the plan is
two `[LEMMA]` children plus elementary glue.

## 2. Strategy

Restrict everything to the test set `T_b = B₀ ∪ {2^b}`. On `T_b`, `w_k = 0` for every `k ≥ 5` with
`k ≠ b`: on `B₀` because `r < 32 = 2^5 ≤ 2^k`, and at `2^b` because `k ≠ b`. In particular `w_a = 0`
and `w_m = 0` there. So on `T_b` each wire `h ∈ {f, g}` equals one of
**Z** = `0`, **O i** = `o_i`, or **A** = `o_p ∧ o_q`, with the same `(p, q)` for every occurrence of A
(`s1`). Meanwhile `hval` says `f ⊕ g = 0` on `B₀` (since `b ≥ 5`) and `f ⊕ g = 1` at `2^b`.

Every pair of forms is refuted (`s2`):
- if the pair is the same twice (Z,Z / A,A / O i,O i) or `p = q = l` for (O l, A), then `f ⊕ g ≡ 0`
  pointwise, which contradicts the value at `2^b`;
- otherwise `f ⊕ g` is a nonzero function of the obs bits, and `pair_11_B0` / `pair_01_B0` give a
  point of `B₀` where it equals `1`.

The table lemma `s2` is stated for an arbitrary extra point `t` in place of `2^b`, so it is purely
about `obs`. The difficulty is spread over `s1` (bit evaluation) and `s2` (pair-witness case table), so
no step is tagged `[CRUX]`. Source: this is step s6 of the parent blueprint
`nodes/card57_oneObs_impossible/scratch/blueprint.md`, checked here and split into its two independent
halves.

## 3. Proof

Notation shared by the steps: for `t : u64`, write
`InT t w :≡ (∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t`. This is **not** a new Lean definition.
Both lemma statements spell the disjunction out inline.

Bit facts used throughout (each one line from the `#check`-verified lemmas):
- **(F1)** For `r : Fin 32` and `k : ℕ` with `5 ≤ k`: `(BitVec.ofNat 64 r.val).getLsbD k = false`.
  Proof: `BitVec.getLsbD_ofNat 64 r.val k : … = (decide (k < 64) && r.val.testBit k)`, and
  `Nat.testBit_lt_two_pow` applies because `r.val < 32 = 2^5 ≤ 2^k` (`Nat.pow_le_pow_right`).
  This gives `… && false = false` (`Bool.and_false`). It is the same as the
  `ofNat_getLsbD_false_of_lt_two_pow` helper in Example_1_0.lean, which is private there, so it is
  re-proved locally.
- **(F2)** For `k : Fin 64`: `(BitVec.twoPow 64 k.val).getLsbD k.val = true`. Proof:
  `BitVec.getLsbD_twoPow k k = (decide (k < 64) && decide (k = k))`, closed by `simp [k.isLt]`.
- **(F3)** For `k m : Fin 64` with `m ≠ k`: `(BitVec.twoPow 64 k.val).getLsbD m.val = false`.
  Proof: `BitVec.getLsbD_twoPow`, then `simp [Fin.val_ne_of_ne h.symm]`.

1. [s1] [LEMMA] obsAnd_wire_collapse : for any obs, `a b : Fin 64` with `5 ≤ a.val` and `a ≠ b`, `p q : Fin 64`, `Y₀` satisfying `hY₀`, and a wire `h` in one of the four branches, `h` restricted to `B₀ ∪ {2^b}` is identically `false`, or equals some `o_i`, or equals `o_p ∧ o_q`.

   Exact Lean statement:
   ```lean
   theorem obsAnd_wire_collapse {obs : u64 → u64} {a b : Fin 64} (ha : 5 ≤ a.val) (hab : a ≠ b)
       (p q : Fin 64) (Y₀ : u64 → Bool)
       (hY₀ : (∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
         (∀ w : u64, Y₀ w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)))
       (h : u64 → Bool)
       (hh : (∃ i : Fin 64, ∀ w : u64, h w = (obs w).getLsbD i.val) ∨
         (∀ w : u64, h w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, h w = w.getLsbD m.val) ∨
         (∀ w : u64, h w = (w.getLsbD a.val ^^ Y₀ w))) :
       (∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = BitVec.twoPow 64 b.val) →
           h w = false) ∨
       (∃ i : Fin 64, ∀ w : u64,
           ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = BitVec.twoPow 64 b.val) →
           h w = (obs w).getLsbD i.val) ∨
       (∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = BitVec.twoPow 64 b.val) →
           h w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val))
   ```
   (No `DecObsProps11` and no `hb` needed.)

   **Proof.**
   - *Key sub-claim (K)*: for every `k : Fin 64` with `5 ≤ k.val` and `k ≠ b`, and every `w` with
     `InT (2^b) w`, `w.getLsbD k.val = false`. Case `w = ofNat 64 r.val`: by (F1) with `5 ≤ k.val`.
     Case `w = twoPow 64 b.val`: by (F3) with `m := k`, `k ≠ b`.
   - Branch 1 (`h = o_i`): take the second disjunct with this `i`. The equation holds for all `w`,
     so in particular on `InT`.
   - Branch 2 (`h = o_p ∧ o_q`): take the third disjunct. It holds for all `w`.
   - Branch 3 (`h = w_m`, `5 ≤ m`, `m ≠ b`): take the first disjunct. For `w ∈ InT`,
     `h w = w.getLsbD m.val = false` by (K).
   - Branch 4 (`h = w_a ⊕ Y₀`): (K) with `k := a` (needs `ha` and `hab`) gives `w_a = false` on
     `InT`, so `h w = false ^^ Y₀ w = Y₀ w` (`Bool.false_xor`). Then case on `hY₀`:
     - `Y₀ = o_{i₀}`: second disjunct with `i := i₀`.
     - `Y₀ = o_p ∧ o_q`: third disjunct.

   **Why massively easier than the target:** a single wire and no `obs` axioms. Each branch is one
   rewrite plus the bit facts (F1)/(F3). No case split depends on a second wire.

2. [s2] [LEMMA] obsAnd_xor_table_impossible : for obs satisfying `DecObsProps11`, `p q : Fin 64`, any point `t : u64`, and wires `f g` each of which on `B₀ ∪ {t}` is `false`, some `o_i`, or `o_p ∧ o_q`, it is impossible that `f ⊕ g = false` on all of `B₀` and `f t ⊕ g t = true`.

   Exact Lean statement:
   ```lean
   theorem obsAnd_xor_table_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
       (p q : Fin 64) (t : u64) (f g : u64 → Bool)
       (hf : (∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) → f w = false) ∨
         (∃ i : Fin 64, ∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) →
           f w = (obs w).getLsbD i.val) ∨
         (∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) →
           f w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)))
       (hg : (∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) → g w = false) ∨
         (∃ i : Fin 64, ∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) →
           g w = (obs w).getLsbD i.val) ∨
         (∀ w : u64, ((∃ r : Fin 32, w = BitVec.ofNat 64 r.val) ∨ w = t) →
           g w = ((obs w).getLsbD p.val && (obs w).getLsbD q.val)))
       (hB0 : ∀ r : Fin 32,
         (f (BitVec.ofNat 64 r.val) ^^ g (BitVec.ofNat 64 r.val)) = false)
       (ht : (f t ^^ g t) = true) : False
   ```

   **Proof.** Write `x_r := BitVec.ofNat 64 r.val`. Membership facts: `InT t x_r` holds by
   `Or.inl ⟨r, rfl⟩`, and `InT t t` holds by `Or.inr rfl`. So every hypothesis can be specialised
   at `x_r` and at `t`. `rcases hf` and `rcases hg` give 9 cases. Symmetric pairs are handled the same
   way, with `Bool.xor_comm` used to swap `f ⊕ g`. Alternatively, first prove an auxiliary symmetric
   statement and apply it twice; either is fine.
   - **(Z, Z)**: `ht` becomes `false ^^ false = true`, which is false.
   - **(A, A)**: at `t`, `f t = g t = (o_p t ∧ o_q t)`, so `ht` becomes `x ^^ x = true`, false by `Bool.xor_self`.
   - **(Z, O i)** and **(O i, Z)**: `hobs.pair_11_B0 i i` gives `r : Fin 32` with
     `o_i(x_r) = true`. Then `hB0 r` becomes `false ^^ true = false` (resp. `true ^^ false = false`), which is false.
   - **(Z, A)** and **(A, Z)**: `hobs.pair_11_B0 p q` gives `r` with `o_p(x_r) = o_q(x_r) = true`.
     Then `hB0 r` becomes `false ^^ (true && true) = false`, which is false.
   - **(O i, O j)**: split on `i = j`.
     - `i = j` (`subst`): at `t`, `ht` becomes `o_i t ^^ o_i t = true`, false by `Bool.xor_self`.
     - `i ≠ j`: `hobs.pair_01_B0 i j hij` gives `r` with `o_i(x_r) = false` and `o_j(x_r) = true`.
       `hB0 r` becomes `false ^^ true = false`, which is false.
   - **(O l, A)** and **(A, O l)**. Here `f ⊕ g = o_l ⊕ (o_p ∧ o_q)` on `InT`, up to `Bool.xor_comm`.
     - `p ≠ l`: `hobs.pair_01_B0 p l hpl` gives `r` with `o_p(x_r) = false` and `o_l(x_r) = true`.
       `hB0 r` becomes `true ^^ (false && o_q) = false`, i.e. `true = false`, which is false.
     - `p = l`, `q ≠ l`: `hobs.pair_01_B0 q l hql` gives `r` with `o_q(x_r) = false` and `o_l(x_r) = true`.
       `hB0 r` becomes `true ^^ (o_p && false) = false`, which is false.
     - `p = l`, `q = l` (substitute both): at `t`, `ht` becomes `o_l t ^^ (o_l t && o_l t) = true`.
       By `Bool.and_self` and `Bool.xor_self` the left side is `false`, which is false.
     (The equality splits are on `Fin 64`, which has decidable equality, so `by_cases` works directly.)

   Every closing step is a ground Boolean identity once the specialised equations are rewritten in.
   `simp_all` or `revert … ; decide` on the remaining Bool variables closes each leaf.

   **Why massively easier than the target:** no seed-bit reasoning, no `a`, `b` or `Y₀`. It is a
   3×3 table of pair-witness lookups, using only two fields of `DecObsProps11`.

3. [s3] [ELEM] Glue: derive `hB0` and `ht` from `hval`, collapse `f` and `g` with `s1`, and close with `s2` at `t := BitVec.twoPow 64 b.val`.

   - `hf' := obsAnd_wire_collapse ha hab p q Y₀ hY₀ f hf` and
     `hg' := obsAnd_wire_collapse ha hab p q Y₀ hY₀ g hg`. Their types are exactly the `hf`/`hg` of
     `s2` with `t := BitVec.twoPow 64 b.val`.
   - `hB0 : ∀ r : Fin 32, (f x_r ^^ g x_r) = false`: from `hval x_r`, we get `x_r.getLsbD b.val = (f x_r ^^ g x_r)`,
     and the left side is `false` by (F1) with `k := b.val`, `5 ≤ b.val` (`hb`). Rewrite and take `.symm`.
   - `ht : (f (twoPow 64 b.val) ^^ g (twoPow 64 b.val)) = true`: from `hval (twoPow 64 b.val)` and (F2) with `k := b`.
   - `exact obsAnd_xor_table_impossible hobs p q (BitVec.twoPow 64 b.val) f g hf' hg' hB0 ht`.

## 4. Supporting Evidence & Positive Test Cases

- **Lemma existence** (`scratch/probe.lean`, `#check` only, compiled VALID):
  `BitVec.getLsbD_ofNat : (BitVec.ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`;
  `BitVec.getLsbD_twoPow : (BitVec.twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`;
  `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false`;
  `Nat.pow_le_pow_right : n > 0 → i ≤ j → n ^ i ≤ n ^ j`; `Fin.val_ne_of_ne`; `Bool.xor_self`;
  `Bool.xor_false`; `Bool.false_xor`; `Bool.xor_comm`; `Bool.false_and`; `Bool.and_false`;
  `Bool.and_self`; `Fin.isLt`; `Fin.ext`.
- **Bit-fact instances.** (F1) at `r = 31`, `k = 5`: `31 = 0b11111`, so bit 5 is `0` ✓. At `r = 0`, any `k`: `0` ✓.
  (F2)/(F3) at `b = 5`: `twoPow 64 5 = 0x20`; bit 5 = 1, bit 6 = 0, bit 4 = 0 ✓.
  Note (K) is used only for `k ≥ 5`, so bit 4 of `2^b` never matters.
- **Boolean identities** (`scratch/check_cases.py`, truth tables, all pass):
  `x ⊕ x = 0`; `(x ∧ x) ⊕ x = 0` (the `p = q = l` leaf); `¬x_p ∧ x_l ⇒ (x_p ∧ x_q) ⊕ x_l = 1`;
  `¬x_q ∧ x_l ⇒ (x_p ∧ x_q) ⊕ x_l = 1`.
- **Model check of s2** (`scratch/check_cases.py`). This abstracts `obs` to 3 coordinates on 6 `B₀`
  points plus one extra point `t`. Over 20 000 random obs tables, those satisfying `pair_11_B0` and
  `pair_01_B0` on all coordinate pairs admit **0** pairs `(f, g)` of forms {Z, O i, A(p,q)} with
  `f ⊕ g = 0` on `B₀` and `= 1` at `t`. All `(p, q)` and all equality patterns, including `p = q`
  and `p = q = l`, are covered.
- **Concrete witnesses on the real `decorationObs 1 1`.** These come from the parent's
  `nodes/card57_oneObs_impossible/scratch/verify_oneObs.py` (Xoroshiro reference). For `(p,q,l)=(5,6,7)`:
  `pair_11_B0 5 6` at `r = 2`, `pair_01_B0 5 7` at `r = 1`. For `(63,62,0)`: `pair_01_B0 63 0` at
  `r = 3`. All `64^3` triples except `p = q = l` have a `B₀` witness for `(o_p∧o_q)⊕o_l = 1`. Not needed
  for the proof (which takes `hobs` as a hypothesis), but this confirms the hypotheses are consistent.

## 5. Adversarial Refutation & Falsification Attempts

1. **Drop `pair_01_B0`** (control in `check_cases.py`): 24 420 satisfying configurations appear, for
   example `(O i, O j)` with `o_i = o_j` on `B₀` but differing at `t`. So `pair_01_B0` really is used,
   and the case split on `i = j` and on `p = l` / `q = l` is necessary, not cosmetic.
2. **Degenerate `p = q`** (the obs gate is `o_p ∧ o_p = o_p`): the A-form then coincides with O p.
   All A-cases use `pair_11_B0 p q` (no `p ≠ q` needed) or `pair_01_B0 p l` / `q l` guarded by the
   explicit `≠` split, so there is no gap.
3. **Degenerate `p = q = l`**: `(o_l ∧ o_l) ⊕ o_l ≡ 0` on all of `B₀`, so it cannot be refuted on
   `B₀`. It is refuted at `t = 2^b` by self-cancellation. This is why `t` is included in the test set.
4. **Same wire twice (`f = g`)**: covered by (Z,Z), (A,A) and (O i,O i) with `i = j`, all refuted at `t`.
5. **`m = a` in branch 3**: allowed (`m ≠ b` only). (K) still gives `w_m = 0`, fine.
   **`i₀`, `i`, `j` < 5 or ≥ 5**: obs indices are unrestricted. The proof never evaluates obs bits
   symbolically, it only uses pair witnesses, so the size of the index does not matter.
6. **Is `hb` really needed?** It is used only in the glue for `hB0` (`x_r`'s bit `b` is `0`). Without it,
   `b < 5` would make `w_b = o_b` on `B₀` by `low_lt5`, and the argument would not apply. So `hb`
   belongs in the glue, and `s1` does not take it.
7. **Is `hab` needed in s1?** Yes. Branch 4 needs `w_a = 0` at `2^b`. If `a = b`, then
   `f = w_b ⊕ Y₀`, `g = Y₀` satisfies `hval` trivially. So the hypothesis is essential and it is in the
   `s1` statement.
8. **Shared `(p, q)`**: the A-form uses the same `(p, q)` in `f`, `g` and `Y₀`. This matches the target
   signature, which uses one `p q` throughout. `s1` outputs A with that same `(p, q)`, and `s2` takes
   one `(p, q)`.

No counterexample was found.

## 6. Freshness & Anti-Recycling Audit

- Context §5/§6: 0 prior proof attempts and 0 prior decompositions on this node, so nothing is retired.
- §7: own `findings.md` was empty. Sibling nodes `oneObs_r1_and_impossible` and
  `oneObs_r1_xor_linear_impossible` have no findings. Parent findings record no refuted claims touching this step.
- `obsAnd_wire_collapse` and `obsAnd_xor_table_impossible` are fresh names and fresh statements. Neither
  cites or depends on any unproved node. The only citations are the `#check`-verified core lemmas in §4.
- `[AUDIT]` anti-procrastination: neither child is the target renamed. `s1` lacks `hobs`, `hval` and the
  second wire. `s2` lacks seed bits, `a`, `b` and `Y₀`.
- `[AUDIT]` hypothesis completeness: `s1` carries `ha`, `hab`, `hY₀` and `hh`. `s2` carries `hobs`, the
  form disjunctions, `hB0` and `ht`. The membership predicate is spelled out inline in both, so no
  hidden definitions are needed.

## 7. Open Risks

- **Low mathematical risk.** The main formalization friction is the 9-leaf `rcases` in `s2`, plus the
  `Fin 64` equality splits. If the leaves are long, the prover may add a private symmetric helper
  (for example "Z vs X", "O vs A") inside the `s2` node. That is allowed and does not change the statement.
- `x_r` membership: the prover must specialise `∀ w, InT t w → …` with `⟨r, rfl⟩`. The disjunct is
  written as `w = BitVec.ofNat 64 r.val` (with `w` on the left) precisely so that `rfl` works.
- If `simp` normalises `(obs w).getLsbD i.val` differently in hypotheses and goal (for example by
  coercion unfolding), use `simp only [...]` with the specialised equations followed by `decide`.
  This is cosmetic.
