# Blueprint: synth_xorConstWord
Revision: 1

## 1. Statement

For a word-valued function of the circuit inputs `A : (Fin n → Bool) → BitVec w` and a fixed
word `K : BitVec w`, starting from any program in which every bit function of `A`
(`x ↦ (A x).getLsbD i`, `i < w`) and both constant functions `x ↦ false`, `x ↦ true` are
available, one can make every bit function of `x ↦ A x ^^^ K` available with at most `w`
additional GF(2) gates.

Formally (unchanged from the briefing):
```lean
theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w
```
with
* `wordBits W = Set.range fun i : Fin w => fun x => (W x).getLsbD i`,
* `constBits n = {fun _ => false, fun _ => true}`,
* `gf2Interp .xor x = x 0 ^^ x 1` (arity 2).

Calibration: this is a one-gate-per-output bookkeeping lemma, comparable to (and strictly
easier than) its sibling `synth_xorWord` — the only difference is that the second XOR operand
is a constant wire instead of a bit of a second word. It is a single solid `[ELEM]` proof: one
application of `Synthesis.family` over `Fin w`, one `Synthesis.gate` (or `Synthesis.binary`)
per bit, and a cost identity `∑ i : Fin w, 1 = w`. No children are warranted.

## 2. Strategy

Bit `i` of `A x ^^^ K` is `(A x).getLsbD i ^^ K.getLsbD i` (`BitVec.getLsbD_xor`). The
function `x ↦ K.getLsbD i` is constant, hence one of the two members of `constBits n`
(case on the Boolean `K.getLsbD i`). So every target bit is a single XOR gate applied to two
source functions: cost 1 per bit, uniformly in `i` (no case split on whether `K` has a 1 there —
when `K.getLsbD i = false` we still spend a gate, which is within budget). `Synthesis.family`
over the index type `Fin w` combines the `w` one-gate syntheses into one of cost
`∑ i : Fin w, 1 = w`, whose target set `Set.range f` is exactly `wordBits fun x => A x ^^^ K`
once `f i` is identified with the target bit function.

## 3. Proof

Notation: `S := wordBits A ∪ constBits n`. For `i : Fin w` put
* `a i : (Fin n → Bool) → Bool := fun x => (A x).getLsbD i`,
* `k i : (Fin n → Bool) → Bool := fun _ => K.getLsbD i`,
* `t i : (Fin n → Bool) → Bool := fun x => (A x ^^^ K).getLsbD i`.

So `wordBits fun x => A x ^^^ K = Set.range t` **by definition** (`rfl` / `unfold wordBits`).

1. [s1] [ELEM] `a i ∈ S` for every `i : Fin w`.

   `a i ∈ wordBits A` because `wordBits A = Set.range (fun i x => (A x).getLsbD i)` and `a i`
   is the value at `i`: witness `⟨i, rfl⟩`. Then `Set.mem_union_left` (Lean: `Or.inl ⟨i, rfl⟩`).

2. [s2] [ELEM] `k i ∈ S` for every `i : Fin w`.

   `constBits n = {fun _ => false, fun _ => true}`, i.e. membership is
   `f = (fun _ => false) ∨ f = (fun _ => true)` (`Set.mem_insert_iff`, `Set.mem_singleton_iff`).
   Case on `b := K.getLsbD i` (Lean: `cases h : K.getLsbD i`, or `generalize`):
   * `b = false`: `k i = fun _ => false`, first disjunct, `rfl`.
   * `b = true`: `k i = fun _ => true`, second disjunct, `rfl`.
   Then `Set.mem_union_right` (Lean: `Or.inr (Or.inl rfl)` / `Or.inr (Or.inr rfl)`, exactly as
   the parent proof writes `htrue : (fun _ => true) ∈ inputs nIn ∪ constBits nIn :=
   Or.inr (Or.inr rfl)`). Simplest Lean form:
   `Or.inr (by cases K.getLsbD i <;> simp [constBits])` — or, after `rcases`, the explicit
   terms above.

3. [s3] [CITE] `Cslib.Circuits.Synthesis.gate` (confirmed by `#check`):
   `(op : σ.Op) (args : Fin (σ.Arity op) → (Fin n → U) → U) → (∀ i, args i ∈ s) →
   Synthesis I s {fun x => I op fun i => args i x} 1`.

   Apply with `op := Gf2Op.xor`, `args := fun j : Fin (gf2Sig.Arity .xor) =>
   if j.val = 0 then a i else k i`. The membership hypothesis: for each `j`, split the `if`;
   both branches are in `S` by s1 and s2 (Lean: `fun j => by split <;> [exact s1; exact s2]`,
   or `by split <;> simp [...]`). Result, for each `i`:
   `Synthesis gf2Interp S {fun x => gf2Interp .xor (fun j => args j x)} 1`.

   Equivalent alternative (also confirmed): `Synthesis.binary (Synthesis.of_mem s1)
   (Synthesis.of_mem s2) Gf2Op.xor`, which yields the same target set with cost `0 + 0 + 1`;
   rewrite the cost with `Nat.zero_add` / `by simpa using`.

4. [s4] [ELEM] Identify the gate's function with `t i`:
   `(fun x => gf2Interp .xor (fun j => if j.val = 0 then a i x else k i x)) = t i`.

   `funext x`. Left side unfolds (`gf2Interp` is `@[expose] public`, so `simp only [gf2Interp]`
   or `show` / `rfl` reduces the match on `.xor`) to
   `(if (0 : Fin 2).val = 0 then a i x else k i x) ^^ (if (1 : Fin 2).val = 0 then a i x else k i x)`
   `= a i x ^^ k i x = (A x).getLsbD i ^^ K.getLsbD i`.
   Right side: `(A x ^^^ K).getLsbD i = (A x).getLsbD i ^^ K.getLsbD i` by
   `BitVec.getLsbD_xor` (confirmed: `(x ^^^ y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i)`).
   Lean: `funext x; simp [gf2Interp, BitVec.getLsbD_xor]` (the `if`s on `Fin 2` literals are
   decided by `simp`). Hence from s3, `hbit i : Synthesis gf2Interp S {t i} 1` (rewrite the
   singleton with this equation, e.g. `have := ...; rwa [s4] at this`, or
   `(gate ..).mono subset_rfl (by rw [s4]) le_rfl`, or `simpa [gf2Interp] using`).

5. [s5] [CITE] `Cslib.Circuits.Synthesis.family` (confirmed by `#check`):
   `[Fintype ι] (f : ι → (Fin n → U) → U) (cost : ι → ℕ) →
   (∀ i, Synthesis I s {f i} (cost i)) → Synthesis I s (Set.range f) (∑ i, cost i)`.

   Apply with `ι := Fin w`, `f := t`, `cost := fun _ => 1`, and `hbit` from s4. Result:
   `Synthesis gf2Interp S (Set.range t) (∑ _i : Fin w, 1)`.

6. [s6] [ELEM] Cost and target identification, then close.

   `∑ _i : Fin w, (1 : ℕ) = w`: `Finset.sum_const` gives `Finset.univ.card • 1`,
   `Finset.card_fin w` (or `Finset.card_univ` + `Fintype.card_fin`) gives `w • 1`,
   `smul_eq_mul, mul_one` gives `w`. Lean: `by simp`.
   Target: `Set.range t = wordBits fun x => A x ^^^ K` holds by `rfl` (definition of
   `wordBits`).
   Close with `Synthesis.mono` (confirmed:
   `Synthesis I s t a → s ⊆ s' → t' ⊆ t → a ≤ b → Synthesis I s' t' b`) using
   `subset_rfl`, `subset_rfl` (or `fun f hf => hf` after `unfold wordBits`), and
   `(by simp : ∑ _i : Fin w, 1 ≤ w)` — or `simpa [wordBits] using` the s5 term.

Suggested Lean skeleton (for the prover; not a verified proof):
```lean
theorem synth_xorConstWord {n w : ℕ} (A : (Fin n → Bool) → BitVec w) (K : BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w := by
  have ha : ∀ i : Fin w, (fun x => (A x).getLsbD i) ∈ wordBits A ∪ constBits n :=
    fun i => Or.inl ⟨i, rfl⟩
  have hk : ∀ i : Fin w, (fun _ : Fin n → Bool => K.getLsbD i) ∈ wordBits A ∪ constBits n := by
    intro i
    right
    cases K.getLsbD i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ constBits n)
      {fun x => (A x ^^^ K).getLsbD i} 1 := by
    intro i
    have h := Synthesis.binary (I := gf2Interp) (Synthesis.of_mem (ha i))
      (Synthesis.of_mem (hk i)) Gf2Op.xor
    simpa [gf2Interp, BitVec.getLsbD_xor] using h
  have h := Synthesis.family (fun (i : Fin w) x => (A x ^^^ K).getLsbD i) (fun _ => 1) hbit
  simpa [wordBits] using h
```
(If `simpa` normalizes the two sides differently, use the `mono` form of s6 with an explicit
`funext x; simp [gf2Interp, BitVec.getLsbD_xor]` for the singleton.)

## 4. Supporting Evidence & Positive Test Cases

Truth table of the per-bit claim `(a ^^ b)` with `b = K.getLsbD i`:

| `(A x).getLsbD i` | `K.getLsbD i` | `(A x ^^^ K).getLsbD i` | gate `xor(a, k)` output |
|---|---|---|---|
| false | false | false | false |
| true  | false | true  | true  |
| false | true  | true  | true  |
| true  | true  | false | false |

Concrete instance `w = 2`, `K = 0b10` (`K.getLsbD 0 = false`, `K.getLsbD 1 = true`),
`A x = 0b11`: `A x ^^^ K = 0b01`. Bit 0: `xor(1, const false) = 1` ✓; bit 1:
`xor(1, const true) = 0` ✓. Gates used: 2 = `w` ✓ (constant wires are sources, not built).

Cost identity: `∑ _ : Fin 0, 1 = 0`, `∑ _ : Fin 1, 1 = 1`, `∑ _ : Fin 59, 1 = 59`,
`∑ _ : Fin 64, 1 = 64` — matching the parent's uses with `w = 64` (hX0) and `w = 59` (hT).

Parent usage check: the parent calls `synth_xorConstWord A K` with budget `w` and then
`.mono subset_rfl ?_ le_rfl`, needing exactly the statement as given; sources are
`wordBits A ∪ constBits n`, and the parent supplies `constBits` via its `c0` step (2 gates for
the two constants). Our proof never requires constants beyond `constBits n`.

Library names confirmed by the `#check` probe (`scratch/probe.lean`, compiled with the
scaffold's imports, no errors): `Synthesis.family`, `Synthesis.gate`, `Synthesis.mono`,
`Synthesis.of_mem`, `gf2Interp`, `Gf2Op.xor`, `BitVec.getLsbD_xor`, `Finset.sum_const`,
`Finset.card_fin`, `Finset.card_univ`, `Fintype.card_fin`, and the definitional shape
`gf2Interp Gf2Op.xor = fun x => x 0 ^^ x 1` typechecks. `Synthesis.binary` is in the same
Cslib file (`.lake/packages/cslib/Cslib/Computability/Circuit/Synthesis.lean`) with signature
`(hf : Synthesis I s {f} a) (hg : Synthesis I s {g} b) (op) :
Synthesis I s {fun x => I op (fun i => if i.val = 0 then f x else g x)} (a + b + 1)`.

Note: `synthesis_xor` in `Minecraft/Computability/Unranker.lean` is **not** `public`, so it is
not importable from the scaffold; do not rely on it. Use `Synthesis.gate`/`Synthesis.binary`.

## 5. Adversarial Refutation & Falsification Attempts

* `w = 0`: `wordBits` of a `BitVec 0`-valued function is `Set.range` over `Fin 0`, i.e. empty;
  family over `Fin 0` gives cost `0 = w`. Holds (trivially; `of_subset` would also do).
* `n = 0`: inputs are functions on `Fin 0 → Bool` (one point); nothing in the argument uses
  inputs. Holds.
* `K = 0`: every target bit equals a source bit; we still spend one gate per bit, total `w`,
  within budget. Holds.
* `K = allOnes`: every bit needs `xor(a, const true)`; `fun _ => true ∈ constBits n`. Holds.
* Could the target set require more than `w` *distinct* gates? No: `Synthesis` is an upper
  bound and `family` sums per-index budgets, so collisions only help.
* Could `constBits` not contain the needed constant? Only two Boolean constants exist, both
  in `constBits n`. No gap.
* Arity: `gf2Sig.Arity .xor = 2` reduces definitionally (it is an `abbrev` signature with a
  match), so `Fin (gf2Sig.Arity .xor)` indices `0, 1` behave as `Fin 2`; `Synthesis.binary`
  avoids writing a `![…]` vector at all.

No counterexample; the statement is true.

## 6. Freshness & Anti-Recycling Audit

No prior attempts or retired decompositions (§5, §6 empty). The plan has no `[LEMMA]` steps,
cites no sibling node (in particular not `synth_xorWord`), and uses only Cslib/Mathlib results
confirmed by `#check`. No findings files existed for this node or its siblings.

## 7. Open Risks

* s4/s6 `simpa` normalization: `simp` may rewrite `x ^^ true` to `!x` or `x ^^ false` to `x`
  only when the constant is known; here `K.getLsbD i` is opaque so both sides normalize to the
  same `(A x).getLsbD i ^^ K.getLsbD i`. If `simpa` mis-matches, fall back to the explicit
  `mono` + `funext` form described in s4/s6.
* `Synthesis.binary`'s target uses `if i.val = 0`; with `i : Fin (gf2Sig.Arity .xor)`, `simp`
  must evaluate `(1 : Fin 2).val = 0` to `False` — it does via `Fin.val_one`/`decide`; if not,
  add `Fin.isValue` or prove the singleton equality by `funext x; rfl`-style `show`.
