# Blueprint: wire_class_facts
Revision: 1

## 1. Statement

Let `c : Gf2Circuit (64 + D) 64` (= `Cslib.Circuits.Circuit gf2Sig (64 + D) 64`, fields `size`,
`program`, `outputs : Fin 64 → Wire (64 + D) size`). Write `supp w := c.program.wireSupport w`
(a `Finset (Fin (64 + D))`), and for a wire `w`

* `O(w)  :≡ ∃ i ∈ supp w, i.val < 64`   (this is `wireUsesObs c w`, an `abbrev`),
* `Gu(w) :≡ ∃ i ∈ supp w, 64 ≤ i.val`   (this is `wireUsesGuess c w`, an `abbrev`).

The gate classes are the filters of `Finset.univ : Finset (Fin c.size)` by the four sign patterns of
`(O(.gate r), Gu(.gate r))`: `G_const = (¬O ∧ ¬Gu)`, `G_obs = (O ∧ ¬Gu)`, `G_guess = (¬O ∧ Gu)`,
`G_mix = (O ∧ Gu)`. The output classes are the filters of `Finset.univ : Finset (Fin 64)` by
`(O(c.outputs k), Gu(c.outputs k))`: `S_obs = (O ∧ ¬Gu)`, `S_guess = (¬O ∧ Gu)`, `S_mix = (O ∧ Gu)`.

Claim (exactly the formal statement, six conjuncts):

1. every `k ∈ S_mix` has `c.outputs k = .gate r` for some `r ∈ G_mix`;
2. every `k ∈ S_guess` has `c.outputs k = .input (Fin.natAdd 64 j)` for some `j : Fin D`, or
   `c.outputs k = .gate r` with `r ∈ G_guess`;
3. every `k ∈ S_obs` has `c.outputs k = .input (Fin.castAdd D i)` for some `i : Fin 64`, or
   `c.outputs k = .gate r` with `r ∈ G_obs`;
4. `|G_const| + |G_obs| + |G_guess| + |G_mix| = c.size`;
5. if every output wire has nonempty support then `|S_obs| + |S_guess| + |S_mix| = 64`;
6. if `c.outputs` is injective, `R ⊆ G_mix`, and no `r ∈ R` is an output gate, then
   `|S_mix| + |R| ≤ |G_mix|`.

No deviation from the formal signature.

**Calibration.** This is pure bookkeeping over two Boolean predicates — a textbook exercise in
`Finset.filter` partitions plus one injection count, comparable to a single Mathlib lemma such as
`Finset.card_filter_add_card_filter_not` applied twice. It uses *nothing* about how gate supports
are computed: the only semantic fact needed is `wireSupport (.input idx) = {idx}`
(`Cslib.Circuits.Program.wireSupport_input`, confirmed by probe). I expect zero genuinely separable
hard claims; the plan is all `[ELEM]`/`[CITE]` with one optional generic helper (the four-way filter
partition) that the prover should put in the definitions block and reuse for conjuncts 4 and 5.

## 2. Strategy

Case on the constructor of the output wire. An input wire `.input idx` has support `{idx}`, so it
satisfies `O` iff `idx < 64` and `Gu` iff `64 ≤ idx`; hence it is never mixed, and in the obs/guess
cases it is a `castAdd`/`natAdd` embedding of `idx`. A gate wire `.gate r` in an output class
satisfies literally the defining predicate of the matching gate class. Counting: two nested
`card_filter_add_card_filter_not` splits partition any finset into the four sign classes; for
outputs the `(¬O ∧ ¬Gu)` class is empty under nonemptiness since every index is `< 64` or `≥ 64`.
Conjunct 6: `c.outputs` injects `S_mix` into the image `.gate '' (G_mix \ R)`, whose cardinality is
`|G_mix| - |R|`. No crux; difficulty is negligible and evenly spread.

## 3. Proof

Throughout, `open Cslib.Circuits` is NOT available in the scaffold (no `open` allowed), so write
`Cslib.Circuits.Wire.input`, `Cslib.Circuits.Wire.gate`, `Cslib.Circuits.Program.wireSupport_input`
in full (the target statement uses dot-notation `.input`/`.gate`, which elaborates against the
expected type `Cslib.Circuits.Wire (64 + D) c.size`).

1. [s0] [ELEM] four_way_card (recommended helper in `-- [START_DEFINITIONS]`): for any type `α`,
   `s : Finset α`, predicates `p q : α → Prop` with `DecidablePred` instances,
   `(s.filter (fun x => ¬p x ∧ ¬q x)).card + (s.filter (fun x => p x ∧ ¬q x)).card +
    (s.filter (fun x => ¬p x ∧ q x)).card + (s.filter (fun x => p x ∧ q x)).card = s.card`.

   Proof. `Finset.card_filter_add_card_filter_not p` on `s`:
   `|s.filter p| + |s.filter ¬p| = |s|`. Apply it again with predicate `q` to the finset
   `s.filter p`: `|(s.filter p).filter q| + |(s.filter p).filter ¬q| = |s.filter p|`, and to
   `s.filter ¬p`: `|(s.filter ¬p).filter q| + |(s.filter ¬p).filter ¬q| = |s.filter ¬p|`.
   Rewrite each double filter with `Finset.filter_filter`
   (`filter q (filter p s) = s.filter (fun a => p a ∧ q a)`), obtaining exactly the four filters
   of the statement. `omega` combines the three equations. (Checked shapes:
   `Finset.card_filter_add_card_filter_not : (filter p s).card + {a ∈ s | ¬p a}.card = s.card`,
   `Finset.filter_filter : filter q (filter p s) = {a ∈ s | p a ∧ q a}`.)
   If the decidability instances of the definitions do not syntactically match those of the helper
   when it is applied, close with `convert four_way_card _ _ _ using 2` or `simp only [...]`; the
   instances are propositionally equal (`Decidable` is a subsingleton), so `convert` closes them.

2. [s1] [ELEM] Input-wire class facts. For `idx : Fin (64 + D)`:
   `supp (.input idx) = {idx}` by `Cslib.Circuits.Program.wireSupport_input`. Hence
   `O(.input idx) ↔ idx.val < 64` and `Gu(.input idx) ↔ 64 ≤ idx.val`
   (rewrite, then `Finset.mem_singleton`: the witness `i` equals `idx`). In particular
   `O(.input idx) ∧ Gu(.input idx)` is false (`idx.val < 64` and `64 ≤ idx.val`, `omega`).

3. [s2] [ELEM] Conjunct 1. Let `k ∈ S_mix`; by `Finset.mem_filter`, `O(c.outputs k) ∧ Gu(c.outputs k)`.
   Case `hok : c.outputs k = .input idx`: by s1 both predicates give `idx.val < 64` and
   `64 ≤ idx.val`, contradiction. Case `hok : c.outputs k = .gate r`: take this `r`; `r ∈ G_mix`
   because `G_mix = univ.filter (fun r => O(.gate r) ∧ Gu(.gate r))` and after rewriting `hok` the
   membership hypothesis is exactly that predicate (`Finset.mem_filter`, `Finset.mem_univ`).
   (Proof pattern: `cases hok : c.outputs k with | input idx => ... | gate r => ...`, as already
   used in the grandparent glue for `hSguess_input`.)

4. [s3] [ELEM] Conjunct 2. Let `k ∈ S_guess`: `¬O(c.outputs k) ∧ Gu(c.outputs k)`.
   Case `.input idx`: from `Gu` obtain `i ∈ {idx}` with `64 ≤ i.val`, so `i = idx` and
   `64 ≤ idx.val`; also `idx.val < 64 + D`. Left disjunct with `j := ⟨idx.val - 64, by omega⟩ : Fin D`.
   Then `c.outputs k = .input idx = .input (Fin.natAdd 64 j)`: congruence and `Fin.ext`, using
   `Fin.val_natAdd : (Fin.natAdd n i).val = n + i.val`, so the value is `64 + (idx.val - 64) = idx.val`
   (`omega` with `64 ≤ idx.val`).
   Case `.gate r`: right disjunct with this `r`; `r ∈ G_guess` because the membership predicate of
   `G_guess` at `r` is `¬O(.gate r) ∧ Gu(.gate r)`, which is the hypothesis after rewriting `hok`.

5. [s4] [ELEM] Conjunct 3. Let `k ∈ S_obs`: `O(c.outputs k) ∧ ¬Gu(c.outputs k)`.
   Case `.input idx`: from `O` get `idx.val < 64`. Left disjunct with
   `i := ⟨idx.val, by omega⟩ : Fin 64`; `Fin.castAdd D i` has value `idx.val`
   (`Fin.val_castAdd`), so `.input idx = .input (Fin.castAdd D i)` by `Fin.ext`.
   Case `.gate r`: right disjunct, `r ∈ G_obs` by the same membership unfolding.

6. [s5] [ELEM] Conjunct 4. Unfold `G_const, G_obs, G_guess, G_mix`; apply s0 with
   `s = Finset.univ : Finset (Fin c.size)`, `p r := O(.gate r)`, `q r := Gu(.gate r)`; the right side
   is `Finset.univ.card = c.size` by `Finset.card_fin` (`Finset.card_univ` + `Fintype.card_fin`).
   The order of summands in s0 is chosen to match the goal (const, obs, guess, mix) literally.

7. [s6] [ELEM] Conjunct 5. Assume `hne : ∀ k, (supp (c.outputs k)).Nonempty`.
   Apply s0 with `s = Finset.univ : Finset (Fin 64)`, `p k := O(c.outputs k)`, `q k := Gu(c.outputs k)`:
   `|F₀| + |S_obs| + |S_guess| + |S_mix| = 64`, where `F₀ := univ.filter (fun k => ¬O ∧ ¬Gu)` and
   `Finset.card_fin 64` gives the right side. Show `F₀ = ∅` via `Finset.filter_eq_empty_iff`
   (or `Finset.filter_false_of_mem`): for any `k`, `hne k` gives `i ∈ supp (c.outputs k)`; if
   `i.val < 64` then `O(c.outputs k)` holds with witness `i`, else `64 ≤ i.val` and `Gu` holds with
   witness `i`; either way `¬O ∧ ¬Gu` fails. So `|F₀| = 0` and `omega` (or `simp`) gives the claim.

8. [s7] [ELEM] Conjunct 6. Assume `hinj : Function.Injective c.outputs`, `hR : R ⊆ G_mix`,
   `hRout : ∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r`. Use `classical` for `DecidableEq` (already an
   instance: `DecidableEq (Cslib.Circuits.Wire _ _)` was confirmed by probe; `Fin` has one).
   Let `T := (G_mix \ R).image Cslib.Circuits.Wire.gate : Finset (Wire (64+D) c.size)`.
   (a) `Set.MapsTo c.outputs S_mix T`: for `k ∈ S_mix`, conjunct 1 (s2) gives `r ∈ G_mix` with
       `c.outputs k = .gate r`; `r ∉ R` since otherwise `hRout r _ k` contradicts that equation; so
       `r ∈ G_mix \ R` (`Finset.mem_sdiff`) and `c.outputs k ∈ T` (`Finset.mem_image`, witness `r`).
   (b) `Set.InjOn c.outputs S_mix` from `hinj.injOn` (or directly `fun a _ b _ h => hinj h`).
   (c) `Finset.card_le_card_of_injOn c.outputs (a) (b) : |S_mix| ≤ |T|`.
   (d) `|T| = |G_mix \ R|` by `Finset.card_image_of_injective _ (fun a b h => Cslib.Circuits.Wire.gate.inj h)`.
   (e) `|G_mix \ R| = |G_mix| - |R|` by `Finset.card_sdiff_of_subset hR`; and `|R| ≤ |G_mix|` by
       `Finset.card_le_card hR`.
   (f) `omega` on (c)-(e): `|S_mix| ≤ |G_mix| - |R|` with `|R| ≤ |G_mix|` gives
       `|S_mix| + |R| ≤ |G_mix|`.
   (Note: this avoids choosing a gate per output, so no default element of `Fin c.size` is needed
   when `c.size = 0`.)

9. [s8] [ELEM] Assemble: `refine ⟨s2, s3, s4, s5, s6, s7⟩`.

### Verified Mathlib/Cslib names (all by `#check` probe in `scratch/probe.lean`)
`Cslib.Circuits.Program.wireSupport_input : program.wireSupport (Wire.input input) = {input}`;
`Cslib.Circuits.Wire.gate.inj`, `Cslib.Circuits.Wire.input.inj`;
`Finset.card_filter_add_card_filter_not`, `Finset.filter_filter`, `Finset.filter_eq_empty_iff`,
`Finset.filter_false_of_mem`, `Finset.card_fin`, `Finset.card_univ`, `Fintype.card_fin`,
`Finset.card_le_card_of_injOn (f) : Set.MapsTo f s t → Set.InjOn f s → s.card ≤ t.card`,
`Finset.card_image_of_injective`, `Finset.card_sdiff_of_subset : s ⊆ t → (t \ s).card = t.card - s.card`,
`Finset.card_le_card`, `Finset.mem_sdiff`, `Finset.mem_image`, `Fin.val_natAdd`, `Fin.val_castAdd`
(`Fin.coe_natAdd`/`Fin.coe_castAdd` are deprecated aliases). `Finset.filter_card_add_filter_neg_card_eq_card`
and `Finset.card_disjoint_union` do NOT exist in this Mathlib.

## 4. Supporting Evidence & Positive Test Cases

* `scratch/test_cases.py`: an abstract model where 64 is shrunk to `N0 = 4` observed inputs, `D ∈ {0..3}`
  guess inputs, `size ∈ {0..4}` gates with *arbitrary* support subsets (the theorem uses nothing about
  how gate supports arise), outputs random wires (half of the runs injective). All six conjuncts,
  including conjunct 6 for every subset `R` of hidden mixed gates, hold on 20000 random circuits
  ("all 20000 random circuits pass").
* Hand instance: `D = 1`, `size = 1`, gate 0 with support `{0, 64}` (mixed). Outputs:
  `out 0 = gate 0`, `out 1 = input 64`, `out 2..63 = input 1..62`. Then `S_mix = {0}`
  (gate 0 ∈ G_mix ✓), `S_guess = {1}` (`input 64 = input (natAdd 64 0)` ✓), `S_obs = {2..63}`
  (each `input (castAdd 1 i)` ✓), gate count `0+0+0+1 = 1` ✓, output count `62+1+1 = 64` ✓,
  conjunct 6: outputs injective, only `R = ∅` allowed (gate 0 is an output), `1 + 0 ≤ 1` ✓.
* Hand instance for conjunct 6 with `R ≠ ∅`: `size = 2`, both gates mixed, only gate 1 an output:
  `S_mix = {k₁}`, `R = {0}` allowed, `1 + 1 ≤ 2` ✓ (tight).
* Index arithmetic: `idx = 64` → `j = 0`, `natAdd 64 0 = 64` ✓; `idx = 64 + D - 1` → `j = D - 1 < D` ✓;
  `idx = 63` → `i = 63 < 64`, `castAdd D 63 = 63` ✓.

## 5. Adversarial Refutation & Falsification Attempts

* **Empty-support outputs** (constant output gate, or the hypothetical case of a gate with empty support):
  such an output is in none of `S_obs, S_guess, S_mix`; conjuncts 1-3 are vacuous for it, conjunct 5 has
  the nonemptiness hypothesis precisely to exclude it. Without the hypothesis conjunct 5 is false
  (e.g. an output wired to a constant gate), which is why the hypothesis is there. ✓
* **`c.size = 0`**: `G_*` all empty, conjunct 4 reads `0 = 0`; `S_mix` must be empty since mixed outputs
  are gates (conjunct 1) and there are none; conjunct 6 reads `0 + 0 ≤ 0`. The plan for s7 uses an
  image, not a choice function, so no inhabitant of `Fin 0` is needed. ✓
* **`D = 0`**: guess predicate `64 ≤ idx` is impossible on input wires (`idx < 64`); conjunct 2's left
  disjunct ranges over `Fin 0`, but by s3 that case is excluded since `64 ≤ idx.val < 64 + 0` is false —
  actually s3 constructs `j : Fin 0` with `idx.val - 64 < 0`, impossible, which is consistent because
  that case's hypotheses are contradictory (`omega` derives the bound `idx.val - 64 < D` from
  `64 ≤ idx.val < 64 + D`, and for `D = 0` the hypotheses themselves are inconsistent). ✓
* **Non-injective outputs in conjunct 6**: two outputs on the same mixed gate would make `|S_mix| = 2 > |G_mix| = 1`;
  this is excluded by the injectivity hypothesis, which the statement carries. ✓
* **`R` containing an output gate**: would break the count (e.g. `G_mix = {0}`, output on 0, `R = {0}` gives
  `1 + 1 ≤ 1` false); excluded by `hRout`. ✓
* **Mixed output being an input**: impossible since an input's support is a singleton; checked in s1. ✓

No counterexample found; the random model check covers degenerate sizes 0 and D = 0.

## 6. Freshness & Anti-Recycling Audit

First planning of this node (0 prior attempts, no §6 history, no subtree). No `[LEMMA]` children are
proposed; the only helper (s0) is a generic Finset identity proved inline in the definitions block. No
sibling node is cited. The statement is copied from the parent blueprint step s2 and the parent's
proof scaffold verbatim; the parent glue uses conjuncts 4, 5, 6 exactly as stated (with `R = ∅`,
`R = {r}`, `R = {r₀, r₁}`).

## 7. Open Risks

* **Decidability-instance mismatch** when applying s0 to the definitions' filters (the filters in
  `G_*`/`S_*` were elaborated with instances derived from `Finset.decidableDexistsFinset` for the
  `abbrev`s). Mitigation: `convert ... using 2`, or skip the helper and do the two
  `card_filter_add_card_filter_not` splits directly on the unfolded goal followed by
  `simp only [Finset.filter_filter]` and `omega`.
* `cases hok : c.outputs k` may need the membership hypothesis rewritten (`rw [hok] at hmem`) before
  unfolding the `abbrev`s; the grandparent glue (`hSguess_input`) already demonstrates this pattern
  compiling in this environment.
* `simp` lemma for `Fin.natAdd` value: use `Fin.val_natAdd` (not deprecated `Fin.coe_natAdd`).
