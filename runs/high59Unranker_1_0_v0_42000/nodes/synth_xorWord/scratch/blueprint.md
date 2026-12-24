# Blueprint: synth_xorWord
Revision: 1

## 1. Statement

```lean
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w
```

with (scaffold definitions block of the parent `high59Unranker_1_0_v0`)

```lean
def wordBits {n w : ℕ} (W : (Fin n → Bool) → BitVec w) : Set ((Fin n → Bool) → Bool) :=
  Set.range fun i : Fin w => fun x => (W x).getLsbD i
```

In words: if every bit function of the words `A` and `B` is available, then all `w` bit
functions of the word `A ^^^ B` can be produced with at most `w` extra GF(2) gates — one
`xor` gate per bit position `i`, computing `(A x).getLsbD i ^^ (B x).getLsbD i`.
No difference from the formal signature.

Calibration: this is a one-paragraph exercise — strictly easier than the repo's own
`synthesis_lut`, essentially `Synthesis.family` applied to `w` copies of a single gate. It is
"one solid [ELEM]"; it should produce zero children.

## 2. Strategy

Bitwise decomposition. `wordBits (A ^^^ B)` is by definition `Set.range f` with
`f i = fun x => (A x ^^^ B x).getLsbD i`. Cslib's `Synthesis.family` synthesizes a finite
`Set.range f` with cost `∑ i, cost i`, given a single-target synthesis for each `f i`. For each
`i` the target is one `Gf2Op.xor` gate applied to the two available sources
`fun x => (A x).getLsbD i ∈ wordBits A` and `fun x => (B x).getLsbD i ∈ wordBits B`, cost 1,
using `BitVec.getLsbD_xor`. Sum of `w` ones is `w`. No lemma children: the whole proof is
elementary.

## 3. Proof

1. [s1] [ELEM] Per-bit gate: for every `i : Fin w`,
   `Synthesis gf2Interp (wordBits A ∪ wordBits B) {fun x => (A x ^^^ B x).getLsbD i} 1`.

   Let `S := wordBits A ∪ wordBits B`, `a_i := fun x => (A x).getLsbD i`,
   `b_i := fun x => (B x).getLsbD i`.
   - `a_i ∈ S` is `Or.inl ⟨i, rfl⟩` (`wordBits A = Set.range (fun i => fun x => (A x).getLsbD i)`,
     so `a_i` is the image of `i`; membership in a union is `Or.inl`).
   - `b_i ∈ S` is `Or.inr ⟨i, rfl⟩`.
   - `Synthesis.of_mem ha : Synthesis gf2Interp S {a_i} 0`, same for `b_i`.
   - `Synthesis.binary (I := gf2Interp) (Synthesis.of_mem ha) (Synthesis.of_mem hb) Gf2Op.xor`
     (verified shape, see §4) gives
     `Synthesis gf2Interp S {fun x => gf2Interp Gf2Op.xor (fun j => if ↑j = 0 then a_i x else b_i x)} (0 + 0 + 1)`.
   - Rewrite the target function: `gf2Interp` is `@[expose] public def` with
     `gf2Interp .xor v = v 0 ^^ v 1`. At `j = 0` the `if` is `a_i x`; at `j = 1`, `(1 : Fin 2).val = 1 ≠ 0`
     so it is `b_i x`. So the function is `fun x => (A x).getLsbD i ^^ (B x).getLsbD i`,
     which equals `fun x => (A x ^^^ B x).getLsbD i` by `BitVec.getLsbD_xor`
     (`(x ^^^ y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i)`). And `0 + 0 + 1 = 1`.
   - Lean: `simpa [gf2Interp, BitVec.getLsbD_xor] using hg`. This is exactly how the repo's
     (module-private, hence not citable) `synthesis_xor` in `Minecraft/Computability/Unranker.lean:185`
     is proved (`simpa [gf2Interp] using Synthesis.binary ... Gf2Op.xor`), so the simp set is known
     to close this shape. Fallback if `simpa` normal forms disagree:
     `have heq : (fun x => (A x ^^^ B x).getLsbD i) = fun x => gf2Interp Gf2Op.xor (fun j => if (j : ℕ) = 0 then (A x).getLsbD i else (B x).getLsbD i) := by funext x; simp [gf2Interp]`,
     then `rw [heq]; exact hg` (the budget `0 + 0 + 1` reduces to `1` definitionally; or use
     `hg.mono subset_rfl subset_rfl (by omega)`).

2. [s2] [CITE] Synthesis.family : `∀ [Fintype ι] (f : ι → (Fin n → U) → U) (cost : ι → ℕ), (∀ i, Synthesis I s {f i} (cost i)) → Synthesis I s (Set.range f) (∑ i, cost i)`.

   Apply with `ι := Fin w`, `I := gf2Interp`, `s := wordBits A ∪ wordBits B`,
   `f := fun i : Fin w => fun x => (A x ^^^ B x).getLsbD i`, `cost := fun _ => 1`, hypothesis = s1.
   Result: `Synthesis gf2Interp S (Set.range f) (∑ i : Fin w, 1)`.

3. [s3] [ELEM] Close the goal.
   - `Set.range f` is definitionally `wordBits (fun x => A x ^^^ B x)` (unfold `wordBits`; the
     lambda is literally the same after beta).
   - `∑ i : Fin w, (1 : ℕ) = w`: `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`,
     `smul_eq_mul`, `mul_one` — `simp` closes it.
   - Lean: `exact (Synthesis.family _ (fun _ => 1) h).mono subset_rfl subset_rfl (by simp)`
     (the `subset_rfl` for targets is accepted up to unfolding the plain `def wordBits`; if the
     elaborator refuses, use `(by intro f hf; simpa [wordBits] using hf)` or
     `simpa [wordBits] using Synthesis.family ...`).

   Degenerate case `w = 0`: `Fin 0` is empty, `wordBits` of a `BitVec 0`-valued function is
   `∅`, the sum is `0`, and `Synthesis.family` handles it uniformly (no special case needed).

Suggested complete proof (for the prover; exact tactic details may need minor adjustment):

```lean
theorem synth_xorWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B) (wordBits fun x => A x ^^^ B x) w := by
  -- s1: one xor gate per bit position
  have hbit : ∀ i : Fin w, Synthesis gf2Interp (wordBits A ∪ wordBits B)
      {fun x => (A x ^^^ B x).getLsbD i} 1 := by
    intro i
    have hA : (fun x => (A x).getLsbD i) ∈ wordBits A ∪ wordBits B := Or.inl ⟨i, rfl⟩
    have hB : (fun x => (B x).getLsbD i) ∈ wordBits A ∪ wordBits B := Or.inr ⟨i, rfl⟩
    simpa [gf2Interp, BitVec.getLsbD_xor] using
      Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hA) (Synthesis.of_mem hB) Gf2Op.xor
  -- s2 + s3: all bits at once, cost ∑ 1 = w
  exact (Synthesis.family (fun i : Fin w => fun x => (A x ^^^ B x).getLsbD i)
    (fun _ => 1) hbit).mono subset_rfl subset_rfl (by simp)
```

## 4. Supporting Evidence & Positive Test Cases

- `#check` probe (`scratch/probe.lean`, compiled with the problem's imports) confirmed shapes:
  - `Synthesis.family : ∀ … [Fintype ι] (f : ι → (Fin n → U) → U) (cost : ι → ℕ), (∀ i, Synthesis I s {f i} (cost i)) → Synthesis I s (Set.range f) (∑ i, cost i)`
  - `Synthesis.binary : Synthesis I s {f} a → Synthesis I s {g} b → ∀ op, Synthesis I s {fun x => I op fun i => if ↑i = 0 then f x else g x} (a + b + 1)`
  - `Synthesis.of_mem : f ∈ s → Synthesis I s {f} 0`
  - `Synthesis.mono : Synthesis I s t a → s ⊆ s' → t' ⊆ t → a ≤ b → Synthesis I s' t' b`
  - `BitVec.getLsbD_xor : (x ^^^ y).getLsbD i = (x.getLsbD i ^^ y.getLsbD i)`
  - `gf2Interp : Interpretation gf2Sig Bool`, `Gf2Op.xor : Gf2Op` exist and are visible.
  - `synthesis_xor` is **unknown** from the problem file (it is non-public in a `module` file),
    so the plan rebuilds it from `Synthesis.binary` instead of citing it.
- Truth table of the gate step: for `(a, b) ∈ {(0,0),(0,1),(1,0),(1,1)}`,
  `gf2Interp .xor ![a,b] = a ^^ b = 0,1,1,0` = bit of `A ^^^ B`.
- `scratch/check_xor.py`: for `w = 0..4`, `n = 0..2` and sample word functions, the per-bit
  identity `bit_i(A) ⊕ bit_i(B) = bit_i(A ⊕ B)` holds on every input and the gate count is exactly `w`.
  Output: `ok: per-bit xor identity and gate count = w for w in 0..4`.

## 5. Adversarial Refutation & Falsification Attempts

- `w = 0`: target set empty, budget 0; `Synthesis.family` over `Fin 0` gives sum `0`. Holds.
- `n = 0`: functions on the single empty input; nothing changes in the argument. Holds.
- `A = B`: target bits are constant `false`; still produced by an xor gate of two available
  sources at cost 1 per bit (we do not need it to be cheaper). Holds.
- Could duplicates break the cost count? `Synthesis.family` bounds the cost by the sum, never
  requires distinctness of `f i`; duplicates only make it an over-estimate. Holds.
- Could `Fin.val` of `1 : Fin (gf2Sig.Arity .xor)` fail to reduce? `gf2Sig` is an `abbrev`, arity of
  `.xor` is literally `2`; the repo's `synthesis_xor` proof closes the identical shape with `simp [gf2Interp]`.
- No counterexample: the statement is true.

## 6. Freshness & Anti-Recycling Audit

No prior attempts or retired decompositions (§5/§6 of context empty). No children proposed.
No unproved sibling (`synth_xorConstWord`, `synth_lo3`, …) is cited. Only Cslib lemmas
(`Synthesis.family`, `Synthesis.binary`, `Synthesis.of_mem`, `Synthesis.mono`) and Lean core
`BitVec.getLsbD_xor` are used, all probe-confirmed.

## 7. Open Risks

- s1's `simpa` might leave a residual goal if simp's normal form of the `if ↑j = 0` application
  differs; the fallback (`funext x; simp [gf2Interp]` then `rw`) is given.
- s3's `subset_rfl` on targets relies on unfolding `wordBits`; fallback `simpa [wordBits]` given.
These are tactic-level, not mathematical, risks.
