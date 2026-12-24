# Blueprint: synth_eqWord
Revision: 1

## 1. Statement

```lean
theorem synth_eqWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) {fun x => A x == B x} (3 * w)
```

Let `s := wordBits A ∪ wordBits B ∪ constBits n` (the bit functions `x ↦ (A x).getLsbD i`,
`x ↦ (B x).getLsbD i` for `i < w`, and the two constant functions). Claim: starting from any
program in which all of `s` is available, at most `3w` extra XOR/AND/const gates make the
Boolean function `x ↦ (A x == B x)` available. No difference from the formal signature.

Calibration: this is the textbook "equality comparator" (w XNORs and an AND tree), the same
difficulty level as the already-proved sibling `synth_xorWord` (one `Synthesis.family` over
bits) plus one list induction to identify a `foldr` of ANDs with `BitVec` equality. It is one
solid elementary lemma; I expect **zero** genuinely separable children. All steps are `[ELEM]`
or `[CITE]`, with every Lean ingredient confirmed by a `#check` probe (§4).

Circuit: `e_i = (a_i ⊕ b_i) ⊕ 1` (2 gates each, `1 ∈ constBits`), then
`acc = e_0 ∧ (e_1 ∧ (… ∧ (e_{w-1} ∧ 1)))` (1 AND gate per bit, seed `1` is free).
Total exactly `2w + w = 3w`.

## 2. Strategy

Use the Cslib combinator `Synthesis.foldr` with `op := (· && ·)`, `combineCost := 1`,
indices `List.finRange w`, per-index function `e i`, per-index cost `2`, and seed the
constant `true` (cost 0, it is in `constBits n`). Its cost formula is
`(map (fun _ => 2 + 1) (finRange w)).sum + 0 = 3w`. The only mathematics is the identity
`(A x == B x) = foldr (fun i acc => e i x && acc) true (finRange w)`, which is
`BitVec` extensionality (`BitVec.eq_of_getLsbD_eq`) plus `foldr && = List.all`
(`List.all_eq_true`). No reduction, no crux: the whole thing is elementary.

## 3. Proof

Notation (inside the proof): `s := wordBits A ∪ wordBits B ∪ constBits n`, and for `i : Fin w`

```
e i : (Fin n → Bool) → Bool
e i := fun x => ((A x).getLsbD i ^^ (B x).getLsbD i) ^^ true
```

Membership facts (all by unfolding the unions; `wordBits W = Set.range fun i => fun x => (W x).getLsbD i`,
`constBits n = {fun _ => false, fun _ => true}`):
- `ha i : (fun x => (A x).getLsbD i) ∈ s` — `Or.inl (Or.inl ⟨i, rfl⟩)`.
- `hb i : (fun x => (B x).getLsbD i) ∈ s` — `Or.inl (Or.inr ⟨i, rfl⟩)`.
- `ht : (fun _ => true) ∈ s` — `Or.inr (Or.inr rfl)` (exactly as `htrue` in the root proof:
  `Or.inr (Or.inr rfl)` for `inputs ∪ constBits`; here the left part is a two-fold union, so
  the term is `Or.inr (Or.inr rfl)` at the outermost `∪`).

1. [s1] [ELEM] hxor : for every `i : Fin w`,
   `Synthesis gf2Interp s {fun x => (A x).getLsbD i ^^ (B x).getLsbD i} 1`.

   `Synthesis.binary (I := gf2Interp) (Synthesis.of_mem (ha i)) (Synthesis.of_mem (hb i)) Gf2Op.xor`
   has target `{fun x => gf2Interp Gf2Op.xor (fun j => if ↑j = 0 then (A x).getLsbD i else (B x).getLsbD i)}`
   and cost `0 + 0 + 1`. Apply `.mono subset_rfl ?_ (by simp)` (or `le_rfl` after `0+0+1`
   reduces; `by norm_num` is safe) with the target inclusion
   `rintro f rfl; funext x; simp [gf2Interp]` — `gf2Interp .xor x = x 0 ^^ x 1`, and the
   selector `if (0:Fin 2).val = 0` / `if (1:Fin 2).val = 0` reduce by simp. This is verbatim
   the per-bit pattern already compiled in `synth_xorConstWord`/`synth_xorWord`.

2. [s2] [ELEM] he : for every `i : Fin w`, `Synthesis gf2Interp s {e i} 2`.

   `Synthesis.binary (I := gf2Interp) (hxor i) (Synthesis.of_mem ht) Gf2Op.xor` has cost
   `1 + 0 + 1 = 2` and target
   `{fun x => gf2Interp Gf2Op.xor (fun j => if ↑j = 0 then ((A x).getLsbD i ^^ (B x).getLsbD i) else true)}`;
   `.mono subset_rfl (by rintro f rfl; funext x; simp [gf2Interp, e]) le_rfl` (if `simp`
   normalises `b ^^ true` to `!b` on one side, it does so on both; alternatively define
   `e i` already as the normal form simp produces — any definition of `e i` works as long as
   s2 and s4 agree on it).

3. [s3] [ELEM] hand : for all `f g : (Fin n → Bool) → Bool`,
   `Synthesis gf2Interp {f, g} {fun x => f x && g x} 1`.

   `Synthesis.binary (I := gf2Interp) (Synthesis.of_mem (Set.mem_insert f {g}))
     (Synthesis.of_mem (Set.mem_insert_of_mem f rfl)) Gf2Op.and` (cost `0+0+1`), then
   `.mono subset_rfl (by rintro h rfl; funext x; simp [gf2Interp]) (by norm_num)`.
   (`gf2Interp .and x = x 0 && x 1`.) The `hop` hypothesis of `Synthesis.foldr` is stated
   with `op (f x) (g x)` for `op := fun a b => a && b`; it is the same set up to beta, so
   state `hand` with `(fun a b : Bool => a && b) (f x) (g x)` or let `exact`/`simpa` unify.

4. [s4] [CITE] Synthesis.foldr : given `hop`, a list `indices`, `hseed : Synthesis I s {seed} a`
   and `∀ i ∈ indices, Synthesis I s {f i} (cost i)`, one gets
   `Synthesis I s {fun x => List.foldr (fun i acc => op (f i x) acc) (seed x) indices}
      ((List.map (fun i => cost i + combineCost) indices).sum + a)`.

   (Probe-confirmed shape, §4.) Instantiate:
   `Synthesis.foldr (I := gf2Interp) (s := s) (fun a b => a && b) 1 hand (List.finRange w)
     (f := e) (cost := fun _ => 2) (seed := fun _ => true) (Synthesis.of_mem ht)
     (fun i _ => he i)`.
   Result `hF : Synthesis gf2Interp s
     {fun x => List.foldr (fun i acc => e i x && acc) true (List.finRange w)}
     ((List.map (fun _ => 2 + 1) (List.finRange w)).sum + 0)`.

5. [s5] [ELEM] hcost : `(List.map (fun _ : Fin w => 2 + 1) (List.finRange w)).sum + 0 = 3 * w`
   (or `≤`, which is all `mono` needs).

   `List.map_const' : map (fun _ => b) l = replicate l.length b`,
   `List.length_finRange : (finRange w).length = w`,
   `List.sum_replicate : (replicate n a).sum = n • a`, `smul_eq_mul`; giving `w * 3`, then
   `Nat.mul_comm` / `omega`. Suggested: `by simp [List.map_const', List.sum_replicate]; omega`
   (if simp already closes it, drop `omega`; `by simp [Nat.mul_comm]` is the alternative).

6. [s6] [ELEM] hfold : for every `x` and every list `l : List (Fin w)`,
   `List.foldr (fun i acc => e i x && acc) true l = l.all (fun i => e i x)`.

   Induction on `l`: nil — both sides `true` (`List.foldr_nil`, `List.all_nil`);
   cons `i :: l` — `List.foldr_cons`, `List.all_cons`, and the IH: `e i x && foldr … l =
   e i x && l.all …`. (`simp [List.all_cons, ih]` or `rfl`-level after `simp only`.)
   In current Lean core this may even be closable by `simp` / `rfl` directly
   (`List.all` is a `foldr`-style recursion), but the 2-line induction is the guaranteed route.

7. [s7] [ELEM] he_iff : for every `x` and `i : Fin w`,
   `e i x = true ↔ (A x).getLsbD i = (B x).getLsbD i`.

   Generalize `(A x).getLsbD i = p`, `(B x).getLsbD i = q`; `cases p <;> cases q <;> decide`
   (four Boolean cases: `(p ^^ q) ^^ true = true ↔ p = q`). If `e` was defined in simp
   normal form, the same 4-case check applies.

8. [s8] [ELEM] hfun : `(fun x => A x == B x) = fun x => List.foldr (fun i acc => e i x && acc) true (List.finRange w)`.

   `funext x`, rewrite the right side with `hfold x (List.finRange w)`, then
   `Bool.eq_iff_iff` turns the goal into
   `(A x == B x) = true ↔ (List.finRange w).all (fun i => e i x) = true`.
   Rewrite the left with `beq_iff_eq` (BitVec has `LawfulBEq`) and the right with
   `List.all_eq_true`; goal: `A x = B x ↔ ∀ i ∈ List.finRange w, e i x = true`.
   - (→) `intro h i _; rw [he_iff, h]`.
   - (←) `intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj;
     exact (he_iff x ⟨j, hj⟩).mp (h ⟨j, hj⟩ (List.mem_finRange _))`
     (the `getLsbD` at `(⟨j,hj⟩ : Fin w)` coerces to `j` definitionally).

   Edge case `w = 0`: `finRange 0 = []`, the right side is `true`, and `A x == B x = true`
   because `BitVec 0` has one element; the argument above covers it uniformly (the (←)
   direction is vacuous via `BitVec.eq_of_getLsbD_eq` with no `j < 0`).

9. [s9] [ELEM] Conclude: `rw [hfun]` (or `hfun ▸`) and
   `exact hF.mono subset_rfl subset_rfl hcost.le` (with `hcost` oriented as `… ≤ 3 * w`).
   Since `{f}` targets must match syntactically up to defeq, the most robust form is
   `refine hF.mono subset_rfl ?_ ?_` with target goal
   `{fun x => A x == B x} ⊆ {fun x => List.foldr …}` closed by
   `rw [Set.singleton_subset_iff, Set.mem_singleton_iff, hfun]`, and cost goal by s5.

Alternative (not needed, recorded for the prover): `Synthesis.finset_fold` with
`op := (· && ·)` over `Finset.univ : Finset (Fin w)` also works (probe confirmed
`Std.Commutative`/`Std.Associative` instances for `fun a b : Bool => a && b`), giving cost
`∑ i, (2 + 1) + 0 = 3w`, but then the link uses `Finset.fold` lemmas, which are clumsier
than the list induction. Prefer `foldr`.

## 4. Supporting Evidence & Positive Test Cases

**Mathlib/Cslib probe** (`scratch/probe.lean`, all `#check`, compiled cleanly with the
problem's imports):
- `Synthesis.foldr` — exact shape quoted in s4 (op, combineCost, hop, indices, hseed, h;
  cost `(List.map (fun i => cost i + combineCost) indices).sum + a`).
- `Synthesis.binary : Synthesis I s {f} a → Synthesis I s {g} b → ∀ op, Synthesis I s
  {fun x => I op fun i => if ↑i = 0 then f x else g x} (a + b + 1)`.
- `Synthesis.of_mem`, `Synthesis.mono (h) (hs : s ⊆ s') (ht : t' ⊆ t) (hab : a ≤ b)`,
  `Synthesis.family`, `Synthesis.finset_fold`.
- `List.all_eq_true : l.all p = true ↔ ∀ x ∈ l, p x = true`; `List.mem_finRange (x : Fin n) :
  x ∈ List.finRange n`; `List.length_finRange`; `List.map_const'`; `List.sum_replicate`;
  `List.all_cons : (a :: l).all f = (f a && l.all f)`; `List.all_nil`; `List.foldr_cons`.
- `BitVec.eq_of_getLsbD_eq : (∀ i < w, x.getLsbD i = y.getLsbD i) → x = y`;
  `beq_iff_eq`; `Bool.eq_iff_iff`; `BitVec.getLsbD_xor`.
- `gf2Interp` (Minecraft/Computability/Unranker.lean, `@[expose]`):
  `.const b ↦ b`, `.xor ↦ x 0 ^^ x 1`, `.and ↦ x 0 && x 1`; `Gf2Op.and` exists.

**Exhaustive simulation** (`scratch/check_eq.py`) of exactly this circuit
(`e_i = (a_i ⊕ b_i) ⊕ 1`, `acc = foldr (e_i ∧ ·) true`):

| w | pairs (a,b) | mismatches vs `a == b` | gates | budget 3w |
|---|---|---|---|---|
| 0 | 1   | 0 | 0  | 0  |
| 1 | 4   | 0 | 3  | 3  |
| 2 | 16  | 0 | 6  | 6  |
| 3 | 64  | 0 | 9  | 9  |
| 4 | 256 | 0 | 12 | 12 |

Hand check w = 1: `a=b=0`: `e=(0⊕0)⊕1=1`, `acc=1∧1=1` ✓; `a=0,b=1`: `e=0`, `acc=0` ✓.
Hand check w = 2, `a=(1,0)`, `b=(1,1)`: `e_0=1`, `e_1=0`, `acc = e_0 ∧ (e_1 ∧ 1) = 0` ✓.

Cost accounting in the formal calculus: s1 = 0+0+1 = 1; s2 = 1+0+1 = 2; s3 = 1; foldr cost
`Σ_{i<w}(2+1) + 0 = 3w`. The bound is exact, so no slack is needed and none is lost.

## 5. Adversarial Refutation & Falsification Attempts

- **w = 0.** Budget is 0. Target `fun x => A x == B x` with `A x, B x : BitVec 0` is
  `fun _ => true` ∈ `constBits n`. foldr over `[]` returns the seed `true` at cost
  `0 + 0 = 0`. ✓ (Simulation row w=0.)
- **n = 0.** No inputs; `x` ranges over the single function `Fin 0 → Bool`. Nothing in the
  argument uses `n`. ✓
- **Constant-true seed availability.** `fun _ => true` is literally an element of
  `constBits n = {fun _ => false, fun _ => true}`, hence of `s`. ✓ (If the seed were not a
  source, w = 0 would be impossible at cost 0 — it is, so fine.)
- **Could the target set be a *different* lambda than foldr's?** Only up to `hfun`; s9
  handles it via `Set.singleton_subset_iff` + `hfun`, not via defeq. ✓
- **Cost of `binary` with `of_mem`:** `of_mem` is cost 0, so `binary` costs exactly `+1`;
  `0 + 0 + 1` and `1 + 0 + 1` are numerals that `norm_num`/`le_rfl` close. ✓
- **foldr's `hop` quantifies over all `f g`** with source set `{f, g}` — the AND gate
  reads exactly those two, satisfied by `Set.mem_insert`/`Set.mem_insert_of_mem … rfl`. ✓
- **Axiom hygiene** (root finding: no `bv_decide` reaching SAT, no citing bv_decide-proved
  project lemmas). This plan uses only Cslib `Synthesis.*`, core `List`/`BitVec`/`Bool`
  lemmas, `simp`, `decide` on 4 Boolean cases. ✓
- **Attempted counterexample to `he_iff`:** `(p ^^ q) ^^ true = true ↔ p = q` — truth table
  (0,0)→1/T, (0,1)→0/F, (1,0)→0/F, (1,1)→1/T. ✓
No counterexample found; the statement is true.

## 6. Freshness & Anti-Recycling Audit

No prior attempts on this node (§5/§6 of context empty). No `[LEMMA]` children are proposed,
so nothing is recycled and no unproved sibling is cited. The statement is the parent
`synth_matchBit`'s stage-9 gadget, copied verbatim from the root blueprint s7. §10 lemmas
(`synth_xorWord`, `synth_xorConstWord`) are not needed: their per-bit pattern is reproduced
inline in s1/s2 because the output here is a single wire, not a word (using
`synth_xorConstWord` on `A ^^^ B` would need the intermediate word in the source set and a
`Synthesis.trans`, which is also fine — an acceptable alternative for s1–s2 is
`(synth_xorWord A B).trans` then `synth_xorConstWord (A ^^^ B) (allOnes w)` giving the word
of `e i`'s at cost `2w`, then foldr over its bits with cost `w`; same total).

## 7. Open Risks

- s2/s7 normal form: `simp [gf2Interp]` might rewrite `b ^^ true` to `!b`; whichever form
  appears, define `e i` to match and adjust the 4-case `decide` in s7. Low risk.
- s4 elaboration: `Synthesis.foldr` has implicit `f`, `cost`, `seed`; pass them by name
  (`(f := e) (cost := fun _ => 2) (seed := fun _ => true)`) to avoid unification failure
  against the `op (f i x) acc` pattern. Low risk.
- s5 exact simp output (`w • 3` vs `w * 3` vs `3 * w`): finish with `omega` or `Nat.mul_comm`.
