# Blueprint: card56_structure
Revision: 1

## 1. Statement

Formal target (verbatim, briefing §2):
```lean
theorem card56_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) :
    c.size = 3 ∧ G_mix c = Finset.univ ∧ S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
    (∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    ∃ J : Finset (Fin D), J.card = 56 ∧
      (∀ j ∈ J, ∃ k ∈ S_guess c, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
      (∀ k ∈ S_guess c, ∃ j ∈ J, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))
```
Definitions (`wireUsesObs`, `wireUsesGuess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`) are the
`[START_DEFINITIONS]` block of `nodes/decoration_seed_1_1_3_2pow58_impossible/proof_scaffold.lean`:
- `wireUsesObs c v := ∃ i ∈ c.program.wireSupport v, i.val < 64` (abbrev),
- `wireUsesGuess c v := ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val` (abbrev),
- `G_mix c := univ.filter (fun r => wireUsesObs c (.gate r) ∧ wireUsesGuess c (.gate r))`,
- `S_obs c := univ.filter (fun k => wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k))`,
- `S_guess c := univ.filter (fun k => ¬wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))`,
- `S_mix c := univ.filter (fun k => wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))`.

Plain mathematics: an injective-output circuit with ≤ 3 gates whose 64 outputs split as
(obs-only ⊆ {0..4}) + (56 guess-only) + (mixed, at most |G_mix|) must have exactly 3 gates, all
mixed, `S_obs = {0..4}`, each gate is the output wire of some mixed output, and the 56 guess-only
outputs are 56 *distinct* digit input wires `input (natAdd 64 j)`, `j ∈ J`.

Calibration. This is pure finset cardinality on output classes: no semantics, no `obs`, no `rs`.
It is the conjunction of three compiled `(1,0)` lemmas in `Minecraft/Decoration/Example_1_0.lean`
(`mix_outputs_onto_gates` 2218-2240, `S_guess_output_shape` 2002-2016, `guessInIndices_card_eq`
2157-2176) plus an `omega` count. Comparable to an easy textbook pigeonhole exercise. I expect
**zero genuinely separable hard claims**; every step is written out below to bedrock and tagged
`[ELEM]`. (Example_1_0.lean is not imported by the Slop2 scaffold, so the helpers must be re-proved
inline / as private local helpers; their proofs are reproduced below.)

## 2. Strategy

Counting forces `|S_obs| = 5`, `|S_mix| = |G_mix| = c.size = 3`. Then (a) `S_obs = {0..4}` and
`G_mix = univ` by "subset with ≥ card is equal"; (b) an input wire has singleton support so it
cannot be both obs- and guess-using: mixed outputs are gates, and an injective image of 3 mixed
outputs inside the 3 gate wires fills them; (c) since every gate is mixed, a guess-only output
cannot be a gate (a gate uses obs), so it is a guess input `input (natAdd 64 j)`; `J` is the set of
such `j`, in bijection with `S_guess` by output injectivity. No crux: the difficulty is trivial and
distributed. Source: adapted from `Example_1_0.lean` lemmas named above (repository code).

## 3. Proof

Throughout, `classical` is available (the goal is a `Prop`; `J` is built with a classical
`Finset.filter`). Abbreviate `Wire := Cslib.Circuits.Wire (64 + D) c.size`.

**Helper facts H1/H2** (inline `have`s or `private` local lemmas with node-specific names, e.g.
`card56s_wireUsesObs_input`):
- H1: `wireUsesObs c (.input idx) ↔ idx.val < 64`.
- H2: `wireUsesGuess c (.input idx) ↔ 64 ≤ idx.val`.
Proof of both: `simp [wireUsesObs, wireUsesGuess, Cslib.Circuits.Program.wireSupport_input]`
(support of `.input idx` is `{idx}`; checked by `#check`:
`Program.wireSupport_input : program.wireSupport (Wire.input input) = {input}`). Unfolded: `∃ i ∈ {idx}, P i ↔ P idx`.

**Membership unfolding.** `k ∈ S_mix c ↔ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k)`
etc., by `Finset.mem_filter` + `Finset.mem_univ` (`simp [S_mix, S_guess, S_obs, G_mix]`).

1. [s1] [ELEM] Counting: `(S_obs c).card = 5`, `(S_mix c).card = 3`, `(G_mix c).card = 3`, `c.size = 3`.

   - `hO : (S_obs c).card ≤ 5`: `Finset.card_le_card hobsSub` gives
     `(S_obs c).card ≤ ({0,1,2,3,4} : Finset (Fin 64)).card`, and the RHS is `5` by `decide`
     (or `rfl`; it is the parent's `(by decide)` exactly).
   - `hG : (G_mix c).card ≤ c.size`: `Finset.card_le_univ (G_mix c)` gives
     `≤ Fintype.card (Fin c.size)`, rewrite with `Fintype.card_fin`.
   - With `hsum`, `hcard56`, `hmixle`, `hsize`: `S_obs + S_mix = 8`, `S_mix ≤ G_mix ≤ size ≤ 3`,
     `S_obs ≤ 5`. Hence `S_obs ≥ 5`, so `S_obs = 5`, `S_mix = 3`, then `3 ≤ G_mix ≤ size ≤ 3`.
     `omega` closes all four equalities (§4.1 lists the unique solution).

2. [s2] [ELEM] `c.size = 3` — from s1.

3. [s3] [ELEM] `G_mix c = Finset.univ`.

   `Finset.eq_univ_of_card (G_mix c) (by rw [Fintype.card_fin]; omega)` — the needed equation is
   `(G_mix c).card = c.size`, both `3` by s1.

4. [s4] [ELEM] `S_obs c = {0,1,2,3,4}`.

   `Finset.eq_of_subset_of_card_le hobsSub h` where `h : ({0,1,2,3,4}).card ≤ (S_obs c).card`,
   i.e. `5 ≤ 5` (rewrite the literal card by `decide`, then `omega` with s1).
   Signature confirmed: `Finset.eq_of_subset_of_card_le : s ⊆ t → t.card ≤ s.card → s = t`.

5. [s5] [ELEM] Mixed outputs are gates: `∀ k ∈ S_mix c, ∃ r, c.outputs k = .gate r`.

   Take `k ∈ S_mix c`, so `hO' : wireUsesObs c (c.outputs k)` and `hG' : wireUsesGuess c (c.outputs k)`.
   `cases hok : c.outputs k with`
   - `| input idx`: rewrite `hok` into `hO'`, `hG'`; H1 gives `idx.val < 64`, H2 gives
     `64 ≤ idx.val`; `omega` contradiction.
   - `| gate r`: return `⟨r, rfl⟩`.

6. [s6] [ELEM] Every gate is a mixed output: `∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = .gate r`.

   (Template: `mix_outputs_onto_gates`, Example_1_0.lean 2218-2240.)
   - `T : Finset Wire := (S_mix c).image c.outputs`;
     `Gs : Finset Wire := (Finset.univ : Finset (Fin c.size)).image Wire.gate`
     (`DecidableEq Wire` instance exists — probed).
   - `T ⊆ Gs`: an element of `T` is `c.outputs k` with `k ∈ S_mix`; by s5 it is `.gate r`, and
     `.gate r ∈ Gs` via `Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩` (after rewriting).
   - `T.card = (S_mix c).card = 3`: `Finset.card_image_of_injective _ hinj`.
   - `Gs.card = c.size`: `Finset.card_image_of_injective _ (fun _ _ h => Wire.gate.inj h)`,
     `Finset.card_univ`, `Fintype.card_fin`.
   - `T = Gs`: `Finset.eq_of_subset_of_card_le hsub (by omega)` (needs `Gs.card ≤ T.card`, i.e.
     `c.size ≤ 3 = |S_mix|`).
   - For `r`: `.gate r ∈ Gs` (mem_image of `r ∈ univ`), so `.gate r ∈ T`; `Finset.mem_image.mp`
     gives `k ∈ S_mix c` with `c.outputs k = .gate r`.

7. [s7] [ELEM] Guess-only outputs are digit inputs:
   `hdig : ∀ k ∈ S_guess c, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)`.

   (Template: `S_guess_output_shape`, Example_1_0.lean 2002-2016, with the `G_guess` branch
   killed.) Take `k ∈ S_guess c`: `hnO : ¬wireUsesObs c (c.outputs k)`, `hG' : wireUsesGuess c (c.outputs k)`.
   `cases hok : c.outputs k with`
   - `| gate r`: by s3, `r ∈ G_mix c` (rewrite `G_mix c = univ`, `Finset.mem_univ`), so by
     `Finset.mem_filter` `wireUsesObs c (.gate r)`. With `hok` this contradicts `hnO`.
   - `| input idx`: H2 on `hG'` gives `64 ≤ idx.val`; `idx.isLt : idx.val < 64 + D`. Put
     `j := ⟨idx.val - 64, by omega⟩ : Fin D`. Then `Fin.natAdd 64 j = idx` by
     `Fin.ext (by simp [Fin.val_natAdd]; omega)` (`Fin.val_natAdd : ↑(Fin.natAdd n i) = n + ↑i`,
     so the value is `64 + (idx - 64) = idx`). Return `⟨j, by rw [this]⟩` (i.e. `congrArg` on
     `.input`).

8. [s8] [ELEM] Define `J` and its two membership clauses.

   `J := Finset.univ.filter (fun j : Fin D => ∃ k ∈ S_guess c, c.outputs k = .input (Fin.natAdd 64 j))`.
   - Clause 1 (`∀ j ∈ J, ∃ k ∈ S_guess c, …`): `(Finset.mem_filter.mp hj).2`.
   - Clause 2 (`∀ k ∈ S_guess c, ∃ j ∈ J, …`): from `hdig k hk = ⟨j, hj⟩`; `j ∈ J` by
     `Finset.mem_filter.mpr ⟨Finset.mem_univ j, k, hk, hj⟩`; return `⟨j, hjJ, hj⟩`.

9. [s9] [ELEM] `J.card = 56`.

   (Template: `guessInIndices_card_eq`, Example_1_0.lean 2157-2176.) Show
   `(S_guess c).card = J.card` by
   `Finset.card_bij (fun k hk => (hdig k hk).choose)` with:
   - *maps to*: `Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, (hdig k hk).choose_spec⟩`.
   - *injective*: if `(hdig k₁ hk₁).choose = (hdig k₂ hk₂).choose` then
     `c.outputs k₁ = .input (natAdd 64 (choose₁)) = .input (natAdd 64 (choose₂)) = c.outputs k₂`
     (rewrite with the two `choose_spec`s and the equality), so `k₁ = k₂` by `hinj`.
   - *surjective*: for `j ∈ J`, obtain `⟨_, k, hk, hkj⟩ := Finset.mem_filter.mp hj`. Then
     `.input (natAdd 64 (hdig k hk).choose) = c.outputs k = .input (natAdd 64 j)`, so by
     `Wire.input.inj` `natAdd 64 choose = natAdd 64 j`; take `congrArg Fin.val`, simplify with
     `Fin.val_natAdd` to `64 + choose = 64 + j`, and conclude `choose = j` by `Fin.ext (by omega)`.
     Return `⟨k, hk, that⟩`.
   Then `J.card = (S_guess c).card = 56` by `hcard56`.
   (Alternative, equally fine: `J := (S_guess c).image (fun k => if h : k ∈ S_guess c then (hdig k h).choose else 0)`
   is awkward because `Fin D` may be empty; prefer the filter + `card_bij` route above.)

10. [s10] [ELEM] Assemble: `exact ⟨s2, s3, s4, s6, J, s9, clause1, clause2⟩`.

## 4. Supporting Evidence & Positive Test Cases

### 4.1 Counting (`scratch/count_check.py`)
Enumerating all `(size, |G_mix|, |S_mix|, |S_obs|)` with `size ≤ 3`, `|S_mix| ≤ |G_mix| ≤ size`,
`|S_obs| ≤ 5`, `|S_obs| + 56 + |S_mix| = 64`: **unique solution `(3, 3, 3, 5)`**.

| `|S_obs|` | `|S_mix|` needed | feasible? |
|---|---|---|
| 5 | 3 | yes (forces `|G_mix| = c.size = 3`) |
| 4 | 4 | no (`4 > 3`) |
| ≤ 3 | ≥ 5 | no |

### 4.2 Mathlib / Cslib names (all confirmed by `#check` probe, `scratch/probe.lean`)
- `Cslib.Circuits.Program.wireSupport_input : program.wireSupport (Wire.input input) = {input}`
- `Cslib.Circuits.Wire.gate.inj`, `Cslib.Circuits.Wire.input.inj`
- `Finset.eq_of_subset_of_card_le : s ⊆ t → t.card ≤ s.card → s = t`
- `Finset.eq_univ_of_card (s) : s.card = Fintype.card α → s = univ`
- `Finset.card_bij`, `Finset.card_image_of_injective`, `Finset.card_le_card`, `Finset.card_le_univ`
- `Fin.natAdd : (n : ℕ) → Fin m → Fin (n + m)`, `Fin.val_natAdd : ↑(Fin.natAdd n i) = n + ↑i`
- `DecidableEq (Cslib.Circuits.Wire n m)` instance exists.
- `Gf2Circuit n m` is reducible to `Cslib.Circuits.Circuit gf2Sig n m`; `c.outputs : Fin 64 → Wire (64+D) c.size`.

### 4.3 Worked instance
Take a circuit with 3 gates `g0,g1,g2`, each reading one obs input and one digit input; outputs
0..4 = obs inputs 0..4, outputs 5,6,7 = `gate 0,1,2`, outputs 8..63 = digit inputs
`natAdd 64 j` for `j = 0..55` (D = 59, digits 56..58 read by gates). Then `S_obs = {0..4}`,
`S_mix = {5,6,7}`, `G_mix = univ`, `S_guess = {8..63}`, `J = {0..55}`, `|J| = 56`. All conclusions
hold, so the hypotheses are satisfiable and the statement is not vacuous in general.

## 5. Adversarial Refutation & Falsification Attempts

1. **`D < 56`.** Then 56 guess-only outputs would need 56 distinct digit inputs (s7 + `hinj`),
   impossible; the hypotheses are inconsistent and the proof never needs `D ≥ 56` (s9's bijection
   simply exists vacuously-consistently). Nothing in the proof divides by or indexes with `D`
   except `j := ⟨idx - 64, _⟩`, whose bound comes from `idx.isLt`. ✓
2. **Output equal to a `const` gate / gate with empty support.** Such a gate is not in `G_mix`; but
   s3 says `G_mix = univ`, so every gate has obs and guess support — no special case needed in s7.
   In s5 a mixed output is a gate whatever its op. ✓
3. **Two outputs pointing to the same gate.** Excluded by `hinj`; used in s6 (`card_image_of_injective`). ✓
4. **Guess-only output that is a gate in `G_guess`.** Would be the second branch of the `(1,0)`
   template; killed because `G_guess ⊆ complement of G_mix = ∅` (s7, gate case). ✓
5. **`c.size = 0`?** Counting gives `c.size = 3`; `size = 0` forces `|S_mix| = 0`, `|S_obs| = 8 > 5`. ✓
6. **Literal card `({0,1,2,3,4} : Finset (Fin 64)).card = 5`.** `decide` works (the parent assembly
   uses exactly this `by decide`). ✓

No counterexample; the statement is a straightforward consequence of the definitions.

## 6. Freshness & Anti-Recycling Audit
- §5/§6 of briefing: 0 prior attempts, 0 retired decompositions. Nothing recycled.
- No `[LEMMA]` children; no citation of unproved nodes. Siblings `mixed_gate_semantics`,
  `gate_step_extra_wire`, `card56_final_count` are not used.
- Helpers copied from `Example_1_0.lean` are repository code reused as templates (that file is not
  imported here). **Give any extracted helper a node-specific or `private` name** (e.g.
  `card56s_wireUsesObs_input`) to avoid clashes with siblings copying the same helpers.

## 7. Open Risks
- `simp` unfolding of `wireUsesObs`/`wireUsesGuess` (abbrevs over `∃ i ∈ wireSupport v, …`) after
  `cases hok : c.outputs k`: if `rw [hok] at h` fails because `h` was stated via the filter
  predicate, first `simp only [S_mix, Finset.mem_filter, Finset.mem_univ, true_and] at hk`, then
  `rw [hok] at hk`. Template in Example_1_0.lean 2002-2016 shows the exact pattern.
- In s9, `Finset.card_bij`'s argument order is `(i) (hi : maps-to) (i_inj) (i_surj)` (probed).
