# Blueprint: card57_output_structure
Revision: 1

## 1. Statement

Target (verbatim, briefing §2):

```lean
theorem card57_output_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64) (hsize : c.size = 3)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGguess : (G_guess c).card = 0) :
    (∀ r : Fin c.size, ∃ x : Fin 64, 4 ≤ x.val ∧
        c.outputs x = Cslib.Circuits.Wire.gate r ∧
        wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
        wireUsesGuess c (Cslib.Circuits.Wire.gate r)) ∧
    (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧
        c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
    57 ≤ (guessInIndices c).card
```

Definitions used (all from the shared definitions block of the root scaffold
`nodes/decoration_seed_3_2pow58_impossible/proof_scaffold.lean`, lines 48-86):
- `wireUsesObs c v := ∃ i ∈ c.program.wireSupport v, i.val < 64` (an `abbrev`),
  `wireUsesGuess c v := ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val` (an `abbrev`).
- `S_obs c = univ.filter (fun k => wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k))`,
  `S_guess c = univ.filter (fun k => ¬wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))`,
  `S_mix c = univ.filter (fun k => wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))`.
- `G_guess c = univ.filter (fun r => ¬wireUsesObs c (.gate r) ∧ wireUsesGuess c (.gate r))`.
- `guessInIndices c = univ.filter (fun j : Fin D => ∃ k : Fin 64, c.outputs k = .input (Fin.natAdd 64 j))`.
- `Gf2Circuit n m = Cslib.Circuits.Circuit gf2Sig n m` (reducible); `c.outputs : Fin 64 → Wire (64+D) c.size`.

In words: a 64-output circuit with exactly 3 gates, in which outputs 0..3 are the obs-only ones,
57 outputs are guess-only, 3 are mixed and no gate is guess-only. Then (1) each of the 3 gates is
literally the output wire of some bit `x ≥ 4`, and is mixed; (2) each guess input that is copied to
an output is copied to an output bit `m ≥ 4`; (3) at least 57 guess inputs are copied to outputs.

Calibration: this is pure finite bookkeeping — comparable to a Mathlib-style exercise on
`Finset.card_image_of_injective` + `Finset.eq_of_subset_of_card_le` (a pigeonhole "injection between
equal-size finite sets is onto"). It is easier than one step of the parent. It breaks into two
genuinely separable counting claims (Part 1 onto-ness, Part 3 the cardinality bound) plus three
short elementary facts, so a 2-child plan is the right size. The parent's integration code
(`hSguess_input` and `hJcard` in context §3) already contains compiling Lean for most of Part 3.

## 2. Strategy

Two observations do all the work. (A) An input wire `.input ι` has support `{ι}`
(`Program.wireSupport_input`), so it uses obs iff `ι < 64` and uses guess iff `64 ≤ ι`; it is never
mixed, never both. (B) Any output bit whose wire uses a guess input is not in `S_obs c = {0,1,2,3}`,
so its index is `≥ 4`. With (A), the 3 mixed outputs are gate wires; the outputs are injective, so
`S_mix.image outputs` is a 3-element subset of the 3-element set `{gate r}` and hence equal to it
(pigeonhole, child s3). With (A) and `G_guess = ∅`, every guess-only output is a guess input wire, so
`S_guess.image outputs ⊆ guessInIndices.image (input ∘ natAdd 64)`, giving `57 ≤ |guessInIndices|`
(child s6). No crux: the difficulty is distributed and small.

## 3. Proof

Throughout, write `W := Cslib.Circuits.Wire (64 + D) c.size`, `gate := Cslib.Circuits.Wire.gate`,
`input := Cslib.Circuits.Wire.input`. Work under `classical` if any decidability instance is
needed (`DecidableEq W` exists by `deriving`, confirmed by probe).

1. [s1] [ELEM] input_not_mixed : for every `ι : Fin (64 + D)`, `wireUsesObs c (input ι) ↔ ι.val < 64` and `wireUsesGuess c (input ι) ↔ 64 ≤ ι.val`; consequently `¬ (wireUsesObs c (input ι) ∧ wireUsesGuess c (input ι))`.

   Proof. Unfold the `abbrev`s: `wireUsesObs c (input ι) = ∃ i ∈ c.program.wireSupport (input ι), i.val < 64`.
   Rewrite with `Cslib.Circuits.Program.wireSupport_input c.program ι : c.program.wireSupport (input ι) = {ι}`
   and `Finset.mem_singleton`; `∃ i, i = ι ∧ i.val < 64` is `ι.val < 64` (`exists_eq_left`). Same
   for guess. If both held, `ι.val < 64` and `64 ≤ ι.val`, `omega`. In Lean it suffices to state the
   last consequence as a local `have`:
   `have hin : ∀ ι, wireUsesObs c (input ι) → wireUsesGuess c (input ι) → False := by
     rintro ι ⟨i, hi, hlt⟩ ⟨i', hi', hge⟩; rw [Program.wireSupport_input, Finset.mem_singleton] at hi hi'; subst hi; subst hi'; omega`.

2. [s2] [ELEM] guess_index_ge_four : for every `k : Fin 64`, `wireUsesGuess c (c.outputs k) → 4 ≤ k.val`.

   Proof. Suppose `hg : wireUsesGuess c (c.outputs k)`. Then `k ∉ S_obs c`: membership unfolds
   (`S_obs`, `Finset.mem_filter`) to `k ∈ univ ∧ wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k)`,
   whose last conjunct contradicts `hg`. Rewrite with `hobsSet`: `k ∉ ({0,1,2,3} : Finset (Fin 64))`.
   Conclude with the closed fact `∀ k : Fin 64, k ∉ ({0,1,2,3} : Finset (Fin 64)) → 4 ≤ k.val`,
   which `decide` proves (64 cases; checked to compile in this environment, see §4). Alternative:
   `simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at h` then `omega`
   (the literals `(0 : Fin 64).val … (3 : Fin 64).val` reduce by `simp` to `0 … 3`).

3. [s3] [LEMMA] card57_mix_outputs_onto_gates : if the outputs are injective, every mixed output is a gate wire, and `c.size ≤ (S_mix c).card`, then every gate is the output wire of some mixed output bit.

   ```lean
   theorem card57_mix_outputs_onto_gates {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs)
       (hmixGate : ∀ k ∈ S_mix c, ∃ r : Fin c.size, c.outputs k = Cslib.Circuits.Wire.gate r)
       (hcard : c.size ≤ (S_mix c).card) :
       ∀ r : Fin c.size, ∃ x ∈ S_mix c, c.outputs x = Cslib.Circuits.Wire.gate r
   ```
   Proof sketch (pigeonhole via images). Let `T := (S_mix c).image c.outputs : Finset W` and
   `Gs := (Finset.univ : Finset (Fin c.size)).image Cslib.Circuits.Wire.gate : Finset W`.
   - `T ⊆ Gs`: by `Finset.image_subset_iff`, for `k ∈ S_mix c`, `hmixGate k hk` gives `r` with
     `c.outputs k = gate r`; `gate r ∈ Gs` by `Finset.mem_image` with witness `r ∈ univ`.
   - `T.card = (S_mix c).card` by `Finset.card_image_of_injective _ hinj`.
   - `Gs.card = c.size`: `Finset.card_image_of_injective _ (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)`,
     then `Finset.card_univ`, `Fintype.card_fin`.
   - Hence `Gs.card = c.size ≤ (S_mix c).card = T.card`, and `Finset.eq_of_subset_of_card_le hsub hle : T = Gs`.
   - Given `r`, `gate r ∈ Gs` (`Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩`), so `gate r ∈ T`
     after rewriting `T = Gs` backwards; `Finset.mem_image.mp` gives `x ∈ S_mix c` with
     `c.outputs x = gate r`. Done.
   Why separate: it is the only genuinely counting step of Part 1 and is a pure Finset statement
   (no `hobsSet`, no supports), so its prover needs nothing about circuits beyond `Wire.gate.inj`.

4. [s4] [ELEM] mix_outputs_are_gates : `∀ k ∈ S_mix c, ∃ r : Fin c.size, c.outputs k = gate r`.

   Proof. `k ∈ S_mix c` gives (`Finset.mem_filter`) `hO : wireUsesObs c (c.outputs k)` and
   `hG : wireUsesGuess c (c.outputs k)`. `cases h : c.outputs k with`
   - `gate r` ⇒ `⟨r, rfl⟩` (i.e. `exact ⟨r, rfl⟩` after the `cases` substitution).
   - `input ι` ⇒ rewrite `h` in `hO, hG`; s1 gives `False`.
   (Equivalently this is the first conjunct of the proved lemma `wire_class_facts`, but that name is
   not in scope in the scaffold header, so prove it inline — it is 5 lines.)

5. [s5] [ELEM] Part 1 assembly. Apply s3 with `hinj`, `hmixGate := s4`, and
   `hcard : c.size ≤ (S_mix c).card` (from `hsize`, `hmixCard`, `omega`). For `r : Fin c.size` this yields
   `x ∈ S_mix c` with `hx : c.outputs x = gate r`. From `Finset.mem_filter` on `x ∈ S_mix c`:
   `wireUsesObs c (c.outputs x) ∧ wireUsesGuess c (c.outputs x)`; rewriting `hx` gives the two
   support conjuncts for `gate r`. `4 ≤ x.val` is s2 applied to the guess conjunct (before rewriting).
   Return `⟨x, h4, hx, hO, hG⟩`.

6. [s6] [ELEM] Part 2. Let `j ∈ guessInIndices c`. By `Finset.mem_filter`, obtain `m` with
   `hm : c.outputs m = input (Fin.natAdd 64 j)`. Then `wireUsesGuess c (c.outputs m)`: rewrite `hm`, witness
   `Fin.natAdd 64 j`, membership by `Program.wireSupport_input` + `Finset.mem_singleton` (`rfl`), and
   `64 ≤ (Fin.natAdd 64 j).val` by `Fin.val_natAdd` (`= 64 + j.val`) and `omega`/`Nat.le_add_right`.
   s2 gives `4 ≤ m.val`. Return `⟨m, h4, hm⟩`.

7. [s7] [ELEM] guess_outputs_are_guess_inputs : `∀ k ∈ S_guess c, ∃ j : Fin D, c.outputs k = input (Fin.natAdd 64 j)`.

   Proof (this is verbatim the parent's compiling `hSguess_input`, context §3 lines 87-111, with
   `digitWidth rs` replaced by `D`). From `k ∈ S_guess c`: `hnO : ¬wireUsesObs c (c.outputs k)`,
   `hG : wireUsesGuess c (c.outputs k)`. `cases hok : c.outputs k with`
   - `gate r`: then `r ∈ G_guess c` (`Finset.mem_filter`, `⟨mem_univ r, hnO, hG⟩` after rewriting `hok`),
     but `G_guess c = ∅` by `Finset.card_eq_zero.mp hGguess`; `Finset.notMem_empty r` gives `False`.
   - `input ι`: `hG` becomes `∃ i ∈ {ι}, 64 ≤ i.val`, so `64 ≤ ι.val` (`Program.wireSupport_input`,
     `Finset.mem_singleton`, `subst`). Take `j := ⟨ι.val - 64, by omega⟩` (bound: `ι.val < 64 + D`).
     `input ι = input (Fin.natAdd 64 j)` by `congr 1; apply Fin.ext; simp [Fin.natAdd]; omega`
     (`(Fin.natAdd 64 j).val = 64 + (ι.val - 64) = ι.val` since `64 ≤ ι.val`).

8. [s8] [LEMMA] card57_guess_outputs_card_le : if outputs are injective and every guess-only output is a guess input wire, then `(S_guess c).card ≤ (guessInIndices c).card`.

   ```lean
   theorem card57_guess_outputs_card_le {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs)
       (hguessIn : ∀ k ∈ S_guess c, ∃ j : Fin D,
         c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) :
       (S_guess c).card ≤ (guessInIndices c).card
   ```
   Proof sketch (choice-free, via images). Let
   `φ : Fin D → W := fun j => Cslib.Circuits.Wire.input (Fin.natAdd 64 j)`.
   - `hsub : (S_guess c).image c.outputs ⊆ (guessInIndices c).image φ`: by `Finset.image_subset_iff`,
     for `k ∈ S_guess c` take `j` from `hguessIn k hk`; `j ∈ guessInIndices c` by `Finset.mem_filter`
     with `⟨Finset.mem_univ j, k, hj⟩`; then `Finset.mem_image.mpr ⟨j, hjmem, hj.symm⟩`.
   - Chain: `(S_guess c).card = ((S_guess c).image c.outputs).card` (`(Finset.card_image_of_injective _ hinj).symm`)
     `≤ ((guessInIndices c).image φ).card` (`Finset.card_le_card hsub`)
     `≤ (guessInIndices c).card` (`Finset.card_image_le`).
   This avoids `Classical.choose` and any default element of `Fin D` (which may be empty).
   (A `Finset.card_bij` proof as in the parent's `hJcard` also works and even gives equality, but
   only `≤` is needed and the image proof is shorter.)

9. [s9] [ELEM] Part 3 and final assembly. `57 = (S_guess c).card ≤ (guessInIndices c).card` by
   `hguessCard ▸ card57_guess_outputs_card_le c hinj s7`. Return `⟨Part1 (s5), Part2 (s6), Part3⟩`
   via `refine ⟨?_, ?_, ?_⟩`.

## 4. Supporting Evidence & Positive Test Cases

- **Lean name/shape probes** (`scratch/probe.lean`, compiled clean against the scaffold imports):
  `Finset.eq_of_subset_of_card_le : s ⊆ t → t.card ≤ s.card → s = t`;
  `Finset.card_image_of_injective (s) : Injective f → (s.image f).card = s.card`;
  `Finset.card_image_le : (s.image f).card ≤ s.card`; `Finset.card_le_card : s ⊆ t → s.card ≤ t.card`;
  `Finset.image_subset_iff : s.image f ⊆ t ↔ ∀ x ∈ s, f x ∈ t`; `Finset.mem_image`;
  `Finset.mem_filter`; `Finset.card_eq_zero : s.card = 0 ↔ s = ∅`; `Finset.notMem_empty`;
  `Finset.card_univ`; `Fintype.card_fin`; `Fin.val_natAdd : (Fin.natAdd n i).val = n + i.val`;
  `Fin.val_castAdd`; `Fin.ext_iff`; `Cslib.Circuits.Program.wireSupport_input :
  program.wireSupport (Wire.input input) = {input}`; `Cslib.Circuits.Wire.gate.inj`,
  `Cslib.Circuits.Wire.input.inj`; `Cslib.Circuits.Circuit.outputs : Fin outputCount → Wire inputCount self.size`;
  `Gf2Circuit n m := Cslib.Circuits.Circuit gf2Sig n m` (reducible); `DecidableEq (Wire 5 3)` synthesizes.
  The closed fact of s2, `∀ k : Fin 64, k ∉ ({0,1,2,3} : Finset (Fin 64)) → 4 ≤ k.val`, was confirmed to
  close by `decide` in the same probe compile.
- **Scaled-down model check** (`scratch/test_cases.py`): abstract circuits with `N` outputs, `D` guess
  inputs, `s` gates with arbitrary supports, obs threshold `T` (the analogue of `{0,1,2,3}`), random
  injective outputs; filtered to those satisfying the scaled hypotheses
  (`S_obs = {0..T-1}`, `|S_guess| = N-T-s`, `|S_mix| = s`, `G_guess = ∅`) and checked all three
  conclusions. Results (all assertions pass):

  | (N, D, T, s) | satisfying instances checked |
  |---|---|
  | (5, 3, 1, 2) | 549 |
  | (6, 4, 2, 2) | 287 |
  | (6, 3, 1, 3) | 37 |
  | (7, 5, 2, 3) | 22 |
  | (4, 2, 1, 1) | 3718 |

- **Hand instance of s3.** `c.size = 3`, `S_mix = {10, 20, 30}`, outputs `10 ↦ gate 2, 20 ↦ gate 0,
  30 ↦ gate 1`: `T = {gate 2, gate 0, gate 1} = Gs`, so gate 1 is hit by `x = 30`. If instead two mixed
  outputs went to the same gate, injectivity fails; if one went to an input, s4 fails. So all three
  hypotheses of s3 are used.
- **Hand instance of s8.** `S_guess = {5, 6}`, outputs `5 ↦ input 64+0`, `6 ↦ input 64+3`, `D = 4`:
  `guessInIndices ⊇ {0, 3}` so card `≥ 2`. Extra copies (another output `↦ input 64+1` from a non-guess
  class) can only enlarge `guessInIndices`; inequality not equality is what is claimed.

## 5. Adversarial Refutation & Falsification Attempts

1. **Could an input wire be mixed?** No: support is a singleton `{ι}`, and `ι.val < 64` and
   `64 ≤ ι.val` are exclusive. This is the only fact separating "mixed output" from "gate output".
2. **Could the same guess input be copied to two outputs, breaking the count?** Injectivity of
   `c.outputs` forbids two outputs with the same wire; in s8 the image of `S_guess` under `outputs`
   has full cardinality 57, and it sits inside the image of `guessInIndices`, whose card is at most
   `|guessInIndices|`. No double counting.
3. **`D = 0` or `D < 57`.** Then `guessInIndices c` has at most `D < 57` elements, so the conclusion
   `57 ≤ |guessInIndices|` would be false — but then the hypotheses are inconsistent (no input wire
   has index `≥ 64`, so `S_guess` would have to consist of gate wires, which `G_guess = ∅` rules
   out — s7 produces `j : Fin D`, impossible for `D = 0`). The proof never needs a default element of
   `Fin D` (s7 builds `j` from an actual `ι`; s8 is choice-free), so `D = 0` causes no formal issue.
4. **Output index 4.** `S_obs = {0,1,2,3}` so bit 4 is not obs-only; s2 only claims `4 ≤ k`, which
   includes 4. Correct.
5. **`hsize` necessity.** If `c.size > |S_mix|`, some gate is not an output and Part 1 fails; s3 takes
   `c.size ≤ (S_mix c).card`, which is exactly `3 ≤ 3` here.
6. **Constant gates / gates with empty support.** Part 1 does not need to know gate shapes: a gate
   that is the output of a mixed bit is mixed by definition (`wireUsesObs/Guess` of the same wire).
7. **Obs-only outputs that are gates.** Irrelevant: Part 1 counts only `S_mix`, Part 3 only `S_guess`.
8. **Proof-graph scope.** `wire_class_facts` (proved elsewhere) contains s4 and a weak form of s7,
   but proved peers are not in scope in the scaffold header (briefing environment note); s4 and s7
   are inlined (5 and ~20 lines; s7 is copied from compiling code in the parent integration).

## 6. Freshness & Anti-Recycling Audit

- Revision 1; §5/§6/§9 of the briefing are empty (0 attempts, no retired subgoals); no own
  `findings.md` existed. Nothing to recycle.
- Children `card57_mix_outputs_onto_gates` and `card57_guess_outputs_card_le` are fresh names;
  checked against `get_accessible_nodes` (no node with these names or this content; the closest is
  `wire_class_facts`, which proves different facts: the gate/input classification, not onto-ness or
  the guessInIndices bound). They are mutually independent and cite no sibling: each takes what it
  needs (`hmixGate`, `hguessIn`) as an explicit hypothesis, discharged in this node by s4 / s7.
- No unproved sibling is cited.

## 7. Open Risks

- **s2 via `decide`:** confirmed to compile; if the shape after rewriting `hobsSet` differs (e.g. the
  `Finset` literal elaborates with a different `insert` instance), the `simp only [Finset.mem_insert,
  Finset.mem_singleton, not_or, Fin.ext_iff]` + `omega` fallback applies.
- **s7 `Fin.ext` arithmetic**: `simp [Fin.natAdd]` then `omega` is the exact sequence used by the
  parent integration code that compiles; should be stable.
- **`DecidableEq W` for `Finset.image`**: the derived instance exists; if instance mismatch appears in
  `Finset.mem_image` rewriting, open `classical` at the start.
