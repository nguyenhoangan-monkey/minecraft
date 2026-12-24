# Blueprint: synth_subWord
Revision: 1

## 1. Statement

For every `n w : ℕ` and word-valued functions `A B : (Fin n → Bool) → BitVec w`, starting from any
program on which all bits of `A`, all bits of `B` and both constant functions are available, one can
add at most `6 * w` GF(2) gates so that every bit `x ↦ (A x - B x).getLsbD i` (`i < w`) becomes
available:

```lean
theorem synth_subWord {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ constBits n) (wordBits fun x => A x - B x) (6 * w)
```

Identical to the formal signature; no change. This is the statement of root blueprint step s8
(`nodes/high59Unranker_1_0_v0/scratch/blueprint.md`, step 8), used by `synth_matchBit` stage `st8`
at `w = 28`.

Calibration: a textbook reduction (two's-complement subtraction = add the complement with carry-in
1). Given the adder gadget `synth_adc`, it is one algebraic identity plus a two-stage composition —
comparable to a single short lemma. The only real circuit content (the carry chain) lives in the
already-existing node `synth_adc`, which is taken as a dependency, not re-proved.

## 2. Strategy

Two's complement: `A - B = A + ~~~B + 1`, i.e.
`A - B = A + (B ^^^ allOnes w) + (BitVec.ofBool true).setWidth w`.
Stage 1 builds the bits of `NB x := B x ^^^ BitVec.allOnes w` with the proved gadget
`synth_xorConstWord` (`w` gates). Stage 2 runs the ripple-carry adder `synth_adc` on `A`, `NB`
with carry-in `cin := fun _ => true` (`5 * w` gates); the carry-in constant is already a source
because `fun _ => true ∈ constBits n`. Compose with `Synthesis.trans` and weaken `w + 5 * w ≤ 6 * w`.
This is a genuine reduction (subtraction ⟶ addition with carry-in), so a single `[LEMMA]` child is
the right shape; that child is the shared node `synth_adc`, whose statement is copied verbatim.

## 3. Proof

Notation: `s := wordBits A ∪ wordBits B ∪ constBits n`,
`NB : (Fin n → Bool) → BitVec w := fun x => B x ^^^ BitVec.allOnes w`.
Recall `constBits n = {fun _ => false, fun _ => true}`, `wordBits W = Set.range fun i : Fin w => fun x => (W x).getLsbD i`.

1. [s1] [ELEM] sub_eq_add_not_add_one : for all `a b : BitVec w`,
   `a - b = a + (b ^^^ BitVec.allOnes w) + (BitVec.ofBool true).setWidth w`.

   Proof (all lemma names checked by `#check` probe, see §4):
   - `BitVec.xor_allOnes : x ^^^ allOnes w = ~~~x` rewrites the middle summand to `~~~b`.
   - `BitVec.sub_eq_add_neg : x - y = x + -y` and `BitVec.neg_eq_not_add : -x = ~~~x + 1#w` turn the
     left side into `a + (~~~b + 1#w)`; `BitVec.add_assoc : x + y + z = x + (y + z)` (rewrite
     right-to-left, or rewrite the right side left-to-right) aligns it with `a + ~~~b + _`.
   - Remaining: `(BitVec.ofBool true).setWidth w = 1#w`. By `BitVec.eq_of_toNat_eq`, compare
     `toNat`: left is `(ofBool true).toNat % 2^w = Bool.toNat true % 2^w = 1 % 2^w`
     (`BitVec.toNat_setWidth`, `BitVec.toNat_ofBool`); right is `1 % 2^w` (`BitVec.toNat_ofNat`).
     Equal. This holds also at `w = 0` (both sides are `0 % 1 = 0`), so no case split is needed.
   A `simp [BitVec.toNat_setWidth, BitVec.toNat_ofBool, BitVec.toNat_ofNat]` after
   `apply BitVec.eq_of_toNat_eq` should close the last goal; alternatively
   `rw [BitVec.ofBool_true]` then `BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt` is NOT usable at
   `w = 0` — prefer the `toNat` route. Do NOT use `bv_decide` (refused axioms per root findings).

2. [s2] [CITE] synth_xorConstWord (proved node, §10) :
   `Synthesis gf2Interp (wordBits A ∪ constBits n) (wordBits fun x => A x ^^^ K) w`.

   Instantiate with `A := B`, `K := BitVec.allOnes w`:
   `h1₀ : Synthesis gf2Interp (wordBits B ∪ constBits n) (wordBits NB) w`.
   Enlarge the sources with `Synthesis.mono`:
   `h1 : Synthesis gf2Interp s (wordBits NB) w`, using
   `wordBits B ∪ constBits n ⊆ s` (an element of `wordBits B` is in the middle component, an element of
   `constBits n` in the right component; `Set.union_subset_union_left`/a two-case `rcases` with
   `simp only [Set.mem_union, h, true_or, or_true]` — avoid `tauto`, which timed out in the sibling).
   Target inclusion `subset_rfl`, budget `le_rfl`.

3. [s3] [LEMMA] synth_adc : (shared node, statement copied verbatim from the graph)

   ```lean
   theorem synth_adc {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool) :
       Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
         (wordBits fun x => A x + B x + (BitVec.ofBool (cin x)).setWidth w) (5 * w)
   ```

   This node already exists (status IN_PROGRESS, created by root step s6, also a child of
   `synth_matchBit`); proposing it here adds an edge, not a copy. Proof route for that node
   (owned elsewhere, summarized for completeness): ripple-carry adder by induction on the bit
   index `i`, carry `c₀ = cin`, `sᵢ = aᵢ ⊕ bᵢ ⊕ cᵢ`, `cᵢ₊₁ = (aᵢ ∧ bᵢ) ⊕ (cᵢ ∧ (aᵢ ⊕ bᵢ))`,
   five GF(2) gates per bit (xor, xor, and, and, xor), with the arithmetic fact
   `(A + B + cin).getLsbD i = aᵢ ⊕ bᵢ ⊕ carryᵢ` from `BitVec` add bit-blasting
   (`BitVec.getLsbD_add` / `BitVec.carry`).

   Use it with `A := A`, `B := NB`, `cin := fun _ => true`:
   `h2₀ : Synthesis gf2Interp (wordBits A ∪ wordBits NB ∪ {fun _ => true})
          (wordBits fun x => A x + NB x + (BitVec.ofBool true).setWidth w) (5 * w)`.
   (`(fun _ => true) x` beta-reduces to `true`; if the elaborated form shows
   `BitVec.ofBool ((fun _ => true) x)`, it is definitionally `BitVec.ofBool true`, so `rw`/`show`
   handles it.)

4. [s4] [ELEM] Rewrite the target function and fit the sources.

   - `hfun : (fun x => A x - B x) = fun x => A x + NB x + (BitVec.ofBool true).setWidth w`
     by `funext x; exact s1 (A x) (B x)` (unfold `NB`).
   - `h2 : Synthesis gf2Interp (s ∪ wordBits NB) (wordBits fun x => A x - B x) (5 * w)` from `h2₀`
     by `rw [hfun]` on the goal (or rewrite the target set) and `Synthesis.mono` with source
     inclusion `wordBits A ∪ wordBits NB ∪ {fun _ => true} ⊆ s ∪ wordBits NB`:
       * `f ∈ wordBits A` ⟹ `f ∈ s` (left-left component) ⟹ left of the outer union;
       * `f ∈ wordBits NB` ⟹ right of the outer union;
       * `f = fun _ => true` ⟹ `f ∈ constBits n` (proof `Or.inr rfl`, as `constBits n` is a
         two-element `insert`) ⟹ `f ∈ s` ⟹ left of the outer union.
     Target inclusion `subset_rfl`, budget `le_rfl`.

5. [s5] [ELEM] Compose: `Synthesis.trans h1 h2 : Synthesis gf2Interp s (wordBits fun x => A x - B x) (w + 5 * w)`
   (`Synthesis.trans : Synthesis I s t a → Synthesis I (s ∪ t) t₁ b → Synthesis I s t₁ (a + b)`,
   with `t := wordBits NB`), then `Synthesis.mono` with `subset_rfl`, `subset_rfl` and
   `w + 5 * w ≤ 6 * w` (`by omega`). This is exactly the goal.

## 4. Supporting Evidence & Positive Test Cases

- `scratch/check.py`: exhaustive check of `(a - b) mod 2^w = (a + (b xor (2^w-1)) + (1 mod 2^w)) mod 2^w`
  for all `w ∈ {0,…,8}` and all `a, b < 2^w`: 87381 cases, 0 mismatches. Includes `w = 0`
  (where `(ofBool true).setWidth 0 = 0#0`) and `w = 1`.
- Hand cases: `w = 1`, `a = 0, b = 1`: `0 - 1 = 1 (mod 2)`; `0 + (1 xor 1) + 1 = 1`. ✓.
  `w = 3`, `a = 2, b = 5`: `2 - 5 = -3 ≡ 5`; `2 + (5 xor 7) + 1 = 2 + 2 + 1 = 5`. ✓.
- Budget: `w + 5w = 6w` exactly, for every `w` (e.g. `w = 28` used by `synth_matchBit`: 168).
- `#check` probe (`scratch/probe.lean`, compiled OK): `BitVec.sub_eq_add_neg : x - y = x + -y`,
  `BitVec.neg_eq_not_add : -x = ~~~x + 1#w`, `BitVec.xor_allOnes : x ^^^ allOnes w = ~~~x`,
  `BitVec.add_assoc`, `BitVec.ofBool_true`, `BitVec.toNat_setWidth : (setWidth i x).toNat = x.toNat % 2^i`,
  `BitVec.toNat_ofBool`, `BitVec.toNat_ofNat`, `BitVec.eq_of_toNat_eq`,
  `Synthesis.trans`, `Synthesis.comp`, `Synthesis.mono` — all exist with the shapes used above.

## 5. Adversarial Refutation & Falsification Attempts

- `w = 0`: `BitVec 0` has one element; target `wordBits` is empty; budget 0. Both gadgets cost 0.
  The identity s1 holds (all values `0#0`). No special case needed. ✓
- `n = 0`: no inputs; `constBits 0` still contains both constant functions, so `fun _ => true` is
  still a source. ✓
- Carry-in source: `synth_adc` needs `{cin}` among its sources; `cin = fun _ => true` must be
  syntactically the element of `constBits n` — it is (`constBits n = {fun _ => false, fun _ => true}`).
- Could one try `cin = false` and `-B` instead? `-B` is not a gadget output; the complement-plus-one
  route is the only one fitting the budget `6w` with the given gadgets. Not needed.
- Dependency risk: `synth_adc` is not yet proved. If its budget `5 * w` were false, this node's
  budget would still be fine mathematically (5 gates/bit full adder is standard and was simulated
  in `nodes/synth_matchBit/scratch/check.py`), but its statement is fixed by the graph and copied
  verbatim.

## 6. Freshness & Anti-Recycling Audit

No prior attempts or retired decompositions on this node (§5/§6 of context empty). The only
`[LEMMA]` is `synth_adc`, a live node owned elsewhere, taken as a dependency (edge) with its exact
graph statement — this is not a citation of an unproved node and not recycling. `synth_xorConstWord`
is `FORMAL_PROVED` (§10) and is cited.

## 7. Open Risks

- s1's last subgoal `(BitVec.ofBool true).setWidth w = 1#w`: `simp` might normalize `ofBool true`
  to `1#1` first (`ofBool_true` is `@[simp]`); the `toNat` route still closes it
  (`(1#1).toNat = 1 % 2 = 1`, then `1 % 2^w`). If `simp` leaves `1 % 2 % 2^w = 1 % 2^w`, finish with
  `Nat.mod_mod_of_dvd`/`omega`-free `norm_num`/`decide`-free `simp`.
- Elaboration of `(BitVec.ofBool ((fun _ => true) x)).setWidth w` in `synth_adc`'s target: may need
  `simp only []` / `show` to beta-reduce before matching `hfun`.
