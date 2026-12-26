# Blueprint: card57_oneObs_circuit_extract
Revision: 1

## 1. Statement

Formal target (verbatim from §2 of the briefing; it is step `s1` of the approved parent
blueprint `nodes/card57_oneObs_impossible/scratch/blueprint.md`):

```lean
theorem card57_oneObs_circuit_extract {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGo1 : (G_obs c).card = 1) :
    (guessInIndices c).card = 57 ∧
    ∃ (a b : Fin 64) (isXor_o : Bool) (p q : Fin 64) (isXor₀ : Bool)
      (α₀ : Fin (digitWidth rs)) (Y₀ : u64 → Bool) (isXor₁ : Bool) (f g : u64 → Bool),
      5 ≤ a.val ∧ 5 ≤ b.val ∧ a ≠ b ∧
      (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
        ∀ w : u64, W.digit w j = w.getLsbD m.val) ∧
      ((∃ i₀ : Fin 64, ∀ w : u64, Y₀ w = (obs w).getLsbD i₀.val) ∨
        (∀ w : u64, Y₀ w = boolBin isXor_o ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧
      (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ (W.digit w α₀) (Y₀ w)) ∧
      (∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (f w) (g w)) ∧
      (<4-way disjunction for f>) ∧ (<4-way disjunction for g>)
```

In plain mathematics. A GF(2) circuit `c` with at most 3 gates (each `const b`, `xor` or
`and` of two earlier wires) over the inputs `obs w` (indices `< 64`) and the guess digits
(indices `64 + j`) reproduces `w` bit by bit for the chosen guess `W.guess w`
(`W.eval_eq`). The outputs are injective; the obs-only outputs are exactly bits `0..4`;
57 outputs are guess-only; 2 outputs are mixed; exactly one gate is obs-only. Then:

* exactly 57 guess digits are copied verbatim to outputs (`|guessInIndices c| = 57`);
* the two mixed gates `r₀ < r₁` are output at seed bits `a` (`c.outputs a = .gate r₀`) and
  `b` (`c.outputs b = .gate r₁`), with `a, b ≥ 5` and `a ≠ b`;
* each copied digit `j ∈ J := guessInIndices c` equals a seed bit `w_m` with `m ≥ 5`,
  `m ≠ a, b`;
* the obs-only gate `r_o` computes `boolBin isXor_o o_p o_q` (two obs inputs, `p = q` allowed);
* `r₀` computes `boolBin isXor₀ (digit α₀) Y₀` with `Y₀ ∈ {o_{i₀}, r_o}`;
* `r₁` computes `boolBin isXor₁ f g` where each of `f, g` is an obs bit `o_i`, or `r_o`,
  or a seed bit `w_m` (`m ≥ 5`, `m ≠ b`), or a guess digit outside `J`.

No difference from the formal signature. No `DecObsProps11`, no `hforce1`, no `hnonconst`
is involved.

**Calibration.** This is "one solid structural lemma": pure bookkeeping about supports of a
3-line straight-line program. The closest comparison is the topology block of the already
**proved and compiled** sibling `card57_oneConst_impossible`
(`nodes/card57_oneConst_impossible/proof_scaffold.lean`, `[START_PROOF]` section, the parts
labelled "Evaluating the inverting circuit", "Topology", "Output classes", "The guess inputs
copied to outputs", and the `cls0`/`hxy` part of `main`), which proves the analogous facts for
the `|G_const| = 1` configuration in roughly 250 lines, first try. Our target is of the same
size and difficulty, strictly easier than the parent. There are **no genuinely separable
mathematical claims needing their own node**: every step below is an elementary case split
on a wire constructor or a finite-set cardinality count, each with a compiled template.
Therefore the plan has **zero `[LEMMA]` children**; all steps are `[ELEM]`/`[CITE]` and are
proved inline (as local `have`s, exactly as the sibling did).

## 2. Strategy

Classify every wire by its *support class* (does its syntactic support contain an index
`< 64`, an index `≥ 64`). The cardinality hypotheses force the gate classes to be
`G_const = G_guess = ∅`, `G_obs = {r_o}`, `G_mix = {r₀, r₁}` with `r₀ < r₁`. Then each
gate's two argument wires (which only reference strictly earlier gates) can be classified
by a three-way constructor split (obs input / guess input / earlier gate), where the
earlier gate is pinned down by elimination among the four classes. Traces are read off
with `W.tr` rewrite lemmas (`tr_out`, `tr_obs`, `tr_guess`). The difficulty is evenly
distributed, routine, and there is no `[CRUX]`.

## 3. Proof

Conventions. Write `D := digitWidth rs`, `J := guessInIndices c`. `W.tr w v` is
`c.program.trace gf2Interp (W.env w) v`. In Lean no `open` is available in the scaffold, so
constructors are written `Cslib.Circuits.Wire.input`, `Cslib.Circuits.Wire.gate` (dot
notation `.input`/`.gate` works where the expected type is known). Start the proof with
`classical`. All named helper facts below are local `have`s inside the proof (the sibling
template does exactly this; the definitions block may stay empty).

1. [s1] [ELEM] Trace rewrite facts `tr_out`, `tr_obs`, `tr_guess`.

   * `tr_out : ∀ w (k : Fin 64), W.tr w (c.outputs k) = w.getLsbD k.val`.
     Proof: apply `congrArg (fun bv : u64 => bv.getLsbD k.val)` to `W.eval_eq w`; the left
     side is `(BitVec.ofFnLE (c.eval gf2Interp (W.env w))).getLsbD k.val`, which by
     `BitVec.getLsbD_ofFnLE` and `k.isLt` (`↓reduceDIte`) is `c.eval gf2Interp (W.env w) k`,
     definitionally `W.tr w (c.outputs k)`. (Template: sibling, `tr_out`; also
     `InvWitness.tr_output` in `Minecraft/Decoration/Example_1_0.lean`.)
   * `tr_obs : ∀ w (i : Fin 64), W.tr w (.input (Fin.castAdd D i)) = (obs w).getLsbD i.val`.
     Proof: `rw [InvWitness.tr, Cslib.Circuits.Program.trace_input, InvWitness.env,
     inputWires_castAdd]; rfl` (the `RawBits u64 64` instance has `toBits = id`).
   * `tr_guess : ∀ w (j : Fin D), W.tr w (.input (Fin.natAdd 64 j)) = W.digit w j`.
     Proof: `rw [InvWitness.tr, Cslib.Circuits.Program.trace_input, InvWitness.env,
     inputWires_natAdd]`.
   * Derived: `tr_gate_out : c.outputs k = .gate r → ∀ w, W.tr w (.gate r) = w.getLsbD k.val`
     (rewrite `← h`, then `tr_out`), and
     `digit_out : c.outputs k = .input (Fin.natAdd 64 j) → ∀ w, W.digit w j = w.getLsbD k.val`
     (`rw [← tr_guess, ← h, tr_out]`).

2. [s2] [ELEM] Gate-structure facts `gate_lt` and `gate_cases`.

   * `gate_lt : ∀ {n g} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) a (j : Fin g),
     (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r`.
     Proof by induction on `p` (cases `empty` — `r.elim0`; `gate q line ih` —
     `Fin.lastCases` on `r`, using `Cslib.Circuits.Program.lines_gate_last`,
     `Cslib.Circuits.Program.lines_gate_castSucc`,
     `Cslib.Circuits.Wire.Renaming.castSucc_apply`, `Wire.castSucc` simp, and
     `Fin.castSucc_lt_last` / `Fin.castSucc_lt_castSucc_iff`). Copy verbatim from the sibling's
     `gate_lt` (it compiles in this exact environment).
   * `gate_cases : ∀ r : Fin c.size, (wireUsesObs c (.gate r) ∨ wireUsesGuess c (.gate r)) →
     ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire (64 + D) c.size),
       (∀ k, v = .gate k → k < r) ∧ (∀ k, v' = .gate k → k < r) ∧
       c.program.wireSupport (.gate r) = c.program.wireSupport v ∪ c.program.wireSupport v' ∧
       ∀ w : u64, W.tr w (.gate r) = boolBin isXor (W.tr w v) (W.tr w v')`.
     Proof: (i) `c.program.wireSupport (.gate r) = univ.biUnion (fun a => wireSupport
     ((c.program.lines r).wires a))` and `W.tr w (.gate r) = gf2Interp (lines r).op (fun a =>
     W.tr w ((lines r).wires a))`, both by `show c.program.eval _ _ r = _;
     rw [← Cslib.Circuits.Program.lines_eval]; rfl`. (ii) Take a support element `t` from the
     hypothesis (either disjunct gives `t ∈ wireSupport (.gate r)`). (iii) `generalize
     c.program.lines r = L`, destructure `L = ⟨op, ws⟩`, `cases op`:
     `const b` — arity 0, so the biUnion is over `Fin 0`, `t` cannot exist (`Fin.elim0`);
     `xor` — `⟨true, ws 0, ws 1, …⟩`; `and` — `⟨false, ws 0, ws 1, …⟩`; the union identity
     is `biUnion over Fin 2 = ws 0 ∪ ws 1` (match on `⟨0,_⟩`/`⟨1,_⟩`), and
     `gf2Interp .xor x = x 0 ^^ x 1 = boolBin true …`, `gf2Interp .and x = x 0 && x 1 =
     boolBin false …` by `rfl`. Copy from the sibling's `gate_cases` (there the hypothesis is
     only `wireUsesObs`; here we need it only with `wireUsesObs`, too — every gate we apply it
     to (`r_o`, `r₀`, `r₁`) uses obs — so the sibling's exact statement suffices).
   * Small support facts:
     `wuo_input : wireUsesObs c (.input idx) ↔ idx.val < 64` and
     `wug_input : wireUsesGuess c (.input idx) ↔ 64 ≤ idx.val`, both
     `simp [wireUsesObs/wireUsesGuess, Cslib.Circuits.Program.wireSupport_input]`.
     Support monotonicity under a gate: if `wireSupport (.gate r) = S v ∪ S v'` then
     `wireUsesObs (.gate r) ↔ wireUsesObs v ∨ wireUsesObs v'` and likewise for guess (unfold
     the `∃ i ∈ …` and `Finset.mem_union`; template `wireUsesObs_union_iff` in
     `Example_1_0.lean`). Only the directions "v uses X → gate r uses X" and "gate r uses X →
     v uses X ∨ v' uses X" are needed.

3. [s3] [ELEM] Gate and output class counts.

   * `hmixsub : (S_mix c).image c.outputs ⊆ (G_mix c).image (Cslib.Circuits.Wire.gate
     (inputCount := 64 + D))`. For `k ∈ S_mix c`, case on `c.outputs k`: `input idx` would need
     `idx.val < 64` and `64 ≤ idx.val` (`wuo_input`, `wug_input`, `omega`); `gate r` gives
     `r ∈ G_mix c` by `Finset.mem_filter`.
   * `hmixLe : (S_mix c).card ≤ (G_mix c).card` from `Finset.card_le_card hmixsub`,
     `Finset.card_image_of_injective _ hinj`, and `Finset.card_image_of_injective _
     (fun _ _ h => Cslib.Circuits.Wire.gate.inj h)`.
   * `hgateCard : |G_const| + |G_obs| + |G_guess| + |G_mix| = c.size`, by three applications
     of `Finset.card_filter_add_card_filter_not`, `Finset.filter_filter`, `Finset.card_univ`,
     `Fintype.card_fin`, `unfold G_const G_obs G_guess G_mix`, `omega` (verbatim from the
     sibling / from `regime_card57_impossible`'s glue in the briefing).
   * Arithmetic: `2 = |S_mix| ≤ |G_mix|`, `|G_obs| = 1`, sum `= c.size ≤ 3` ⇒ `omega` gives
     `|G_mix| = 2`, `|G_const| = 0`, `|G_guess| = 0` (`c.size = 3` is not needed later).
     Hence `G_const c = ∅` and `G_guess c = ∅` by `Finset.card_eq_zero`.
   * `honto : ∀ r ∈ G_mix c, ∃ x ∈ S_mix c, c.outputs x = .gate r`: by
     `Finset.eq_of_subset_of_card_le hmixsub` (both images have card 2) the two images are
     equal; `Finset.mem_image_of_mem` and `Finset.mem_image`.
   * `r_o`: `Finset.card_eq_one.mp hGo1` gives `r_o` with `G_obs c = {r_o}`.

4. [s4] [ELEM] Output-class facts and the bijection `|J| = 57` (first conjunct).

   * `hL5 : k ∈ ({0,1,2,3,4} : Finset (Fin 64)) ↔ k.val < 5` (`simp only [Finset.mem_insert,
     Finset.mem_singleton, Fin.ext_iff]; omega`), hence
     `high_of_not_obs : k ∉ S_obs c → 5 ≤ k.val` (rewrite with `hobsEq`).
   * `mix_not_obs : k ∈ S_mix c → k ∉ S_obs c` (mixed uses guess, obs-only does not);
     `guess_not_obs : k ∈ S_guess c → k ∉ S_obs c`; `guess_not_mix : k ∈ S_guess c →
     k ∉ S_mix c` (guess-only does not use obs).
   * `hSin : ∀ k ∈ S_guess c, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)`:
     case on `c.outputs k`; `input idx` has `¬ idx.val < 64`, take
     `j := ⟨idx.val - 64, by omega⟩` and `Fin.ext (by simp [Fin.natAdd]; omega)`;
     `gate r` gives `r ∈ G_guess c = ∅`, contradiction.
   * `hJin : ∀ j ∈ J, ∃ m ∈ S_guess c, c.outputs m = .input (Fin.natAdd 64 j)`: from the
     filter definition of `guessInIndices` get `k` with `c.outputs k = .input (natAdd 64 j)`;
     its support is `{natAdd 64 j}` with value `64 + j ≥ 64`, so `k ∈ S_guess c`
     (`wuo_input`, `wug_input`, `Fin.val_natAdd`, `omega`).
   * `hJcard : J.card = 57`: `rw [← h57]`, then `Finset.card_bij` from `S_guess c` to `J`
     with `i k hk := (hSin k hk).choose`: maps into `J` (witness `k`); injective by `hinj`
     (both outputs equal `.input (natAdd 64 (same j))`); surjective via `hJin` and
     `Cslib.Circuits.Wire.input.inj` + `Fin.val_natAdd` + `omega`. Verbatim from the sibling.
   * `hJ0 : ∀ j ∈ J, ∃ m ∈ S_guess c, ∀ w, W.digit w j = w.getLsbD m.val` (from `hJin` and
     `digit_out`).

5. [s5] [ELEM] Naming `r₀ < r₁`, `a`, `b`, and reduction to a `main` claim.

   From `Finset.card_eq_two.mp` get `u ≠ v` with `G_mix c = {u, v}`. State
   `main : ∀ r₀ r₁ : Fin c.size, r₀ < r₁ → G_mix c = {r₀, r₁} → <the ∃-part of the goal>`.
   Close the goal by `refine ⟨hJcard, ?_⟩` and `rcases lt_or_gt_of_ne huv with h | h`:
   `main u v h hG` or `main v u h (hG.trans (Finset.pair_comm u v))`.

   Inside `main` (steps s6–s9), with `r₀ < r₁`, `G_mix c = {r₀, r₁}`:
   * `hr₀ : r₀ ∈ G_mix c`, `hr₁ : r₁ ∈ G_mix c` (`Finset.mem_insert_self`,
     `Finset.mem_insert_of_mem (Finset.mem_singleton_self _)`).
   * `honto` gives `a ∈ S_mix c` with `c.outputs a = .gate r₀` and `b ∈ S_mix c` with
     `c.outputs b = .gate r₁`.
   * `a ≠ b`: if `a = b` then `.gate r₀ = .gate r₁`, so `r₀ = r₁` (`Wire.gate.inj`),
     contradicting `ne_of_lt`.
   * `5 ≤ a.val`, `5 ≤ b.val`: `high_of_not_obs` and `mix_not_obs`.
   * `tr_a : ∀ w, W.tr w (.gate r₀) = w.getLsbD a.val`, `tr_b : ∀ w, W.tr w (.gate r₁) =
     w.getLsbD b.val` (`tr_gate_out`).
   * **hJ conjunct**: for `j ∈ J`, `hJ0` gives `m ∈ S_guess c` with digit `= w_m`; then
     `5 ≤ m.val` (`high_of_not_obs`, `guess_not_obs`); `m ≠ a` (else `a ∈ S_guess ∩ S_mix`,
     contradicting `guess_not_mix`); `m ≠ b` likewise. Call this `hJm`.
   * **Gate-class elimination facts** (used in s6–s8):
     `nogate_const : ∀ k, k ∉ G_const c` and `nogate_guess : ∀ k, k ∉ G_guess c` (both sets
     are `∅`); `obs_eq : ∀ k ∈ G_obs c, k = r_o` (`Finset.mem_singleton`);
     `mix_eq : ∀ k ∈ G_mix c, k = r₀ ∨ k = r₁` (`Finset.mem_insert`, `Finset.mem_singleton`).
     Consequently, for every gate `k`, exactly by `by_cases ho : wireUsesObs c (.gate k)` and
     `by_cases hg : wireUsesGuess c (.gate k)`:
       - `ho ∧ hg` ⇒ `k ∈ G_mix` ⇒ `k = r₀ ∨ k = r₁`;
       - `ho ∧ ¬hg` ⇒ `k ∈ G_obs` ⇒ `k = r_o`;
       - `¬ho ∧ hg` ⇒ `k ∈ G_guess = ∅`, contradiction;
       - `¬ho ∧ ¬hg` ⇒ `k ∈ G_const = ∅`, contradiction.
     Call this four-way fact `gate_class : ∀ k, (k ∈ G_mix c ∧ (k = r₀ ∨ k = r₁)) ∨
     (k = r_o ∧ wireUsesObs c (.gate k) ∧ ¬ wireUsesGuess c (.gate k))`.

6. [s6] [ELEM] Shape of the obs-only gate `r_o`.

   `r_o ∈ G_obs c` gives `hro_obs : wireUsesObs c (.gate r_o)` and
   `hro_ng : ¬ wireUsesGuess c (.gate r_o)`. Apply `gate_cases r_o` to get
   `isXor_o, v, v', hv, hv', hsupp_o, hev_o`.

   Claim `cls_o : ∀ z ∈ {v, v'}, ∃ i : Fin 64, z = .input (Fin.castAdd D i)`. Fix such `z`
   (with `hz : ∀ k, z = .gate k → k < r_o` and `wireSupport z ⊆ wireSupport (.gate r_o)`
   from `hsupp_o`). Case on `z`:
   * `z = .input ι`, `ι.val < 64`: take `i := ⟨ι.val, hι⟩`, and `z = .input (castAdd D i)` by
     `congrArg Cslib.Circuits.Wire.input (Fin.ext rfl)`.
   * `z = .input ι`, `64 ≤ ι.val`: `ι ∈ wireSupport z ⊆ wireSupport (.gate r_o)`, so
     `wireUsesGuess c (.gate r_o)`, contradicting `hro_ng`.
   * `z = .gate k`: `k < r_o` by `hz`. By `gate_class k`: if `k ∈ G_mix` then
     `wireUsesGuess c (.gate k)` gives a support element `≥ 64` of `.gate k`, which lies in
     `wireSupport (.gate r_o)` (subset via `hsupp_o`), contradicting `hro_ng`; if `k = r_o`
     then `r_o < r_o`, contradicting `lt_irrefl`.

   So `v = .input (castAdd D p)`, `v' = .input (castAdd D q)` for some `p q : Fin 64` (no
   requirement `p ≠ q`), and with `tr_obs`:
   `hro : ∀ w, W.tr w (.gate r_o) = boolBin isXor_o ((obs w).getLsbD p.val)
   ((obs w).getLsbD q.val)`.
   This holds for every position `r_o.val ∈ {0,1,2}`; nothing assumes `r_o.val = 0`.

7. [s7] [ELEM] Shape of the earliest mixed gate `r₀`.

   `hm0 : wireUsesObs c (.gate r₀) ∧ wireUsesGuess c (.gate r₀)` from `hr₀`. Apply
   `gate_cases r₀` to get `isXor₀, x, y, hx, hy, hsupp₀, hev₀`. Set
   `hev : ∀ w, w.getLsbD a.val = boolBin isXor₀ (W.tr w x) (W.tr w y)`
   (`rw [← tr_a w]; exact hev₀ w`).

   Earlier-gate fact `before0 : ∀ k < r₀, k = r_o ∧ ¬ wireUsesGuess c (.gate k)`: by
   `gate_class k`, `k ∈ G_mix` would give `k = r₀` (contradicts `k < r₀`) or `k = r₁`
   (contradicts `k < r₀ < r₁`, `lt_asymm`); so `k = r_o` with the non-guess property.

   Three-way classifier `cls0 : ∀ z, (∀ k, z = .gate k → k < r₀) →`
   * (O) `∃ i, z = .input (castAdd D i) ∧ ∀ t ∈ wireSupport z, t.val < 64`, or
   * (G) `∃ j, z = .input (natAdd 64 j) ∧ ∀ t ∈ wireSupport z, 64 ≤ t.val`, or
   * (R) `z = .gate r_o ∧ ∀ t ∈ wireSupport z, t.val < 64`.
   Proof: case on `z`; inputs by `ι.val < 64` or not (support `{ι}` via
   `Cslib.Circuits.Program.wireSupport_input`, `Finset.mem_singleton`); `gate k` by `before0`
   (support elements `t` of `.gate r_o` satisfy `t.val < 64` because `¬ wireUsesGuess`, i.e.
   `¬ 64 ≤ t.val`).

   From `hm0` get `t` with `t.val < 64`, `t ∈ S x ∪ S y` and `t'` with `64 ≤ t'.val`,
   `t' ∈ S x ∪ S y` (rewrite `hsupp₀`, `Finset.mem_union`). Now the 3 × 3 table on
   `(cls0 x hx, cls0 y hy)`:

   | x \ y | O | G | R |
   |---|---|---|---|
   | O | no `t'` (both supports `< 64`) | **case A** | no `t'` |
   | G | **case B** | no `t` (both `≥ 64`) | **case C** |
   | R | no `t'` | **case D** | no `t'` |

   Contradictory cells: `t'` lies in `S x` or `S y`, each of whose elements is `< 64`,
   contradicting `64 ≤ t'.val` (`omega`); or `t` lies in a support of elements `≥ 64`.
   Surviving cells, producing `(α₀, Y₀, hY₀, hval₀)`; we always take `Y₀ := fun w => W.tr w z`
   for the non-guess wire `z`:
   * **A** (`x = o_i`, `y = guess j'`): `α₀ := j'`, `Y₀ := fun w => (obs w).getLsbD i.val`,
     `hY₀ := Or.inl ⟨i, fun _ => rfl⟩`, `hval₀ w`: `rw [hev w, hx_eq, hy_eq, tr_obs,
     tr_guess, boolBin_comm]`.
   * **B** (`x = guess j`, `y = o_i`): `α₀ := j`, `Y₀ := o_i`, no commutation.
   * **C** (`x = guess j`, `y = gate r_o`): `α₀ := j`, `Y₀ := fun w => boolBin isXor_o
     ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)`, `hY₀ := Or.inr (fun _ => rfl)`,
     `hval₀ w`: `rw [hev w, hx_eq, hy_eq, tr_guess, hro]`.
   * **D** (`x = gate r_o`, `y = guess j`): as C plus `boolBin_comm`.
   Here `boolBin_comm : ∀ isXor x y, boolBin isXor x y = boolBin isXor y x` is a local
   `have` (`cases isXor <;> simp [boolBin, Bool.xor_comm, Bool.and_comm]`).
   To keep the existential witness uniform, it is convenient to first prove
   `hr0shape : ∃ (α₀ : Fin D) (Y₀ : u64 → Bool), hY₀-statement ∧ hval₀-statement` by the
   table, then `obtain` it.

8. [s8] [ELEM] Shape of the second mixed gate `r₁`.

   `hm1 := (Finset.mem_filter.mp hr₁).2`; apply `gate_cases r₁ hm1.1` (or `Or.inl hm1.1`) to
   get `isXor₁, u, v, hu, hv, -, hev₁`. Put `f := fun w => W.tr w u`, `g := fun w => W.tr w v`.
   Then `hval₁ : ∀ w, w.getLsbD b.val = boolBin isXor₁ (f w) (g w)` by
   `rw [← tr_b w]; exact hev₁ w`.

   Classifier `cls1 : ∀ z, (∀ k, z = .gate k → k < r₁) → Disj(fun w => W.tr w z)` where
   `Disj h` is the 4-way disjunction of the goal (with `p q isXor_o` from s6, and `b`).
   Case on `z`:
   * `.input ι`, `ι.val < 64`: disjunct 1 with `i := ⟨ι.val, hι⟩`; the trace is
     `(obs w).getLsbD ι.val` by rewriting `ι = Fin.castAdd D i` (`Fin.ext rfl`) and `tr_obs`.
   * `.input ι`, `64 ≤ ι.val`: let `j := ⟨ι.val - 64, by omega⟩`, `ι = Fin.natAdd 64 j`
     (`Fin.ext (by simp [Fin.natAdd]; omega)`), trace `= W.digit w j` (`tr_guess`).
     `by_cases hj : j ∈ J`:
       - yes: `hJm j hj` gives `m` with `5 ≤ m.val`, `m ≠ b` and digit `= w_m`: disjunct 3.
       - no: disjunct 4 with this `j`.
   * `.gate k`, `k < r₁`: `gate_class k`:
       - `k = r₀` (from `k ∈ G_mix`, `k ≠ r₁` because `k < r₁`): trace `= w_a` (`tr_a`);
         disjunct 3 with `m := a` (`5 ≤ a.val` and `a ≠ b` from s5).
       - `k = r₁`: contradicts `k < r₁`.
       - `k = r_o`: trace by `hro`: disjunct 2.
   Then `hf := cls1 u hu`, `hg := cls1 v hv`.

9. [s9] [ELEM] Assemble the existential.

   `exact ⟨a, b, isXor_o, p, q, isXor₀, α₀, Y₀, isXor₁, f, g, ha5, hb5, hab, hJm, hY₀,
   hval₀, hval₁, hf, hg⟩`. (The order of conjuncts matches the goal exactly:
   `5 ≤ a`, `5 ≤ b`, `a ≠ b`, hJ, hY₀, hval₀, hval₁, hf, hg.)

## 4. Supporting Evidence & Positive Test Cases

**4.1 Exhaustive skeleton enumeration** (`scratch/enum_skeletons.py`). All straight-line
programs with ≤ 3 gates over abstract inputs `{O1, O2, G1, G2}` (each gate: `const`, or
`xor`/`and` of two wires among inputs and strictly earlier gates — the exact Cslib `Program`
semantics), with support classes computed syntactically. Filter: `|G_obs| = 1`,
`|G_mix| ≥ 2`. Result:

| quantity | value |
|---|---|
| programs passing filter | 19 072 |
| violations of any claim below | **0** |
| placement `(r_o; r₀, r₁) = (0; 1, 2)` | 8 832 |
| placement `(1; 0, 2)` | 5 888 |
| placement `(2; 0, 1)` | 4 352 |
| `r₀` reads gate `r_o` / does not | 2 944 / 16 128 |
| `r₁` reads gate `r₀` / does not | 9 344 / 9 728 |

Claims checked on every program: size `= 3`, `G_const = G_guess = ∅`, `|G_mix| = 2`;
`r_o` = binary gate of two obs inputs; `r₀ = min G_mix` = binary gate of (guess input,
obs input or `r_o`) in some order; `r₁` = binary gate whose wires are inputs, `r_o` or `r₀`.
All three placements of `r_o` occur, confirming s6 must not assume `r_o.val = 0`; both
`r₀`-reads-`r_o` (case C/D of s7) and `r₁`-reads-`r₀` (the `m := a` branch of s8) occur.

**4.2 Concrete instance** (placement `(1; 0, 2)`): gate 0 `= xor(G_{α₀}, O_3)`, gate 1 `=
and(O_7, O_7)`, gate 2 `= xor(gate 0, gate 1)`, outputs `a ↦ gate 0`, `b ↦ gate 2`. Then
`r_o = 1` (`isXor_o = false, p = q = 7`), `r₀ = 0` (case B, `Y₀ = o_3`, `isXor₀ = true`),
`r₁ = 2` with `f = W.tr (gate 0) = w_a` (disjunct 3, `m = a`) and `g = r_o` (disjunct 2).
Every field of the conclusion is produced by the corresponding step.

**4.3 Cardinality arithmetic.** `|G_const| + 1 + |G_guess| + |G_mix| = size ≤ 3`,
`|G_mix| ≥ 2` ⇒ `|G_const| + |G_guess| ≤ 0` and `|G_mix| ≤ 2`; so `(|G_const|, |G_guess|,
|G_mix|) = (0, 0, 2)`, size `= 3`. Only solution; checked by `omega` in the sibling.

**4.4 Compiled template.** Every Lean idiom named in s1–s4 and the `cls0`/`hxy` table of s7
appears in the compiled `[START_PROOF]` block of
`nodes/card57_oneConst_impossible/proof_scaffold.lean` (status PROVED). `#check` probe
(`scratch/probe.lean`, compiled VALID) confirmed: `Finset.card_eq_one`, `Finset.card_eq_two`,
`Finset.pair_comm`, `Finset.card_bij`, `Finset.eq_of_subset_of_card_le`,
`Finset.card_image_of_injective`, `Finset.card_filter_add_card_filter_not`,
`Finset.card_eq_zero`, `Finset.notMem_empty`, `Finset.mem_image_of_mem`,
`Cslib.Circuits.Program.trace_input`, `Cslib.Circuits.Program.wireSupport_input`,
`Cslib.Circuits.Program.lines_eval`, `Cslib.Circuits.Program.lines_gate_last`,
`Cslib.Circuits.Program.lines_gate_castSucc`, `Cslib.Circuits.Wire.Renaming.castSucc_apply`,
`Cslib.Circuits.Wire.gate.inj`, `Cslib.Circuits.Wire.input.inj`, `BitVec.getLsbD_ofFnLE`,
`inputWires_castAdd`, `inputWires_natAdd`, `Fin.val_natAdd`, `Fin.val_castAdd`,
`lt_or_gt_of_ne`.

## 5. Adversarial Refutation & Falsification Attempts

1. **`r_o` not at position 0.** Attack: a proof assuming no gate precedes `r_o`. Placement
   `(2; 0, 1)` has two gates before `r_o`. Resolution: s6 eliminates any earlier gate `k` via
   `gate_class` (mixed ⇒ `r_o` would use guess; obs-only ⇒ `k = r_o < r_o`). Enumeration:
   0 violations in 4 352 such programs.
2. **`r_o` reading another gate.** Could `r_o = xor(O_p, gate k)` with `k` a const gate?
   Excluded because `G_const = ∅` (s3). Note `hnonconst` is not assumed; we never need it,
   since we only classify *gates* (via counting) and output wires in `S_*` classes.
3. **`r₀` reading two guess inputs or a guess input twice.** Then its support has no index
   `< 64`, contradicting `wireUsesObs (.gate r₀)` — the (G,G) cell. `r₀ = xor(G_j, G_j)`
   likewise.
4. **`r₀` reading `r₁`.** Impossible: wires of `r₀` reference only gates `< r₀ < r₁`.
5. **`r₁` reading `r₀` vs `r_o` vs itself.** Gate `k < r₁` classified completely by
   `gate_class`; `k = r₁` refuted by irreflexivity. Both `r₀` and `r_o` branches realised in
   enumeration.
6. **Guess input of `r₁` inside `J` mapped to `m = b`.** `m` is an output whose wire is an
   input, `b`'s wire is the gate `r₁`; and `m ∈ S_guess`, `b ∈ S_mix` are disjoint. So
   `m ≠ b` holds; same for `m ≠ a`.
7. **`f = g` (same wire twice) or `p = q`.** The conclusion never asserts distinctness of
   `f, g` or of `p, q`; s6/s8 produce them independently for each wire, so degenerate inputs
   are fine.
8. **`D` small (e.g. `D < 57`).** Then `|J| = 57 ≤ D` would fail; but `|J| = |S_guess| = 57`
   is *derived* by the bijection, so hypotheses with `D < 57` are simply inconsistent and the
   proof never needs a bound on `D`.
9. **Swapped order of `G_mix`.** `Finset.card_eq_two` returns an unordered pair; handled by
   `lt_or_gt_of_ne` and `Finset.pair_comm` in s5.
10. **Output index `b` vs gate `r₁` identification.** `honto` relies on the two images
    having equal card 2: `|image outputs S_mix| = 2` (injective) and `|image gate G_mix| = 2`
    (`gate.inj`). Verified by the arithmetic in 4.3.

No counterexample found; the statement is true as written.

## 6. Freshness & Anti-Recycling Audit

* §5/§6 of the briefing: 0 prior proof attempts, 0 prior decompositions, no retired subgoals.
* This plan proposes **no `[LEMMA]` children**; nothing can recycle a failed subgoal.
* No step cites an unproved node. Siblings `oneObs_r0_extra_wire_and_forcing`,
  `oneObs_r1_*` are neither cited nor needed. The proved sibling
  `card57_oneConst_impossible` is used only as a *source-code template* (copying idioms of
  local `have`s), not cited as a lemma.
* `[CITE]`-level names are all Mathlib/Cslib/repo-public names confirmed by the probe.

## 7. Open Risks

* **Length, not mathematics.** The proof is ~250–300 lines in one declaration. If
  elaboration is slow, the prover may lift `gate_lt` and `gate_cases` into the definitions
  block as standalone lemmas (fully qualified names, no `open`), which is allowed and not a
  decomposition.
* **`gate_cases` hypothesis shape.** The sibling's `gate_cases` takes only
  `wireUsesObs c (.gate r)`; all three applications here (`r_o`, `r₀`, `r₁`) have that
  hypothesis, so no change is needed.
* **`Y₀` witness typing in s7.** If producing `Y₀` inside a 9-way `rcases` is awkward, use
  the intermediate `hr0shape : ∃ α₀ Y₀, hY₀ ∧ hval₀` and close each surviving cell with an
  anonymous constructor; contradictory cells by `exfalso` + `omega`/support membership.
* **`Fin` coercions** (`Fin.castAdd`, `Fin.natAdd`, `⟨ι.val - 64, _⟩`): exact idioms exist
  in the sibling's `hSin`/`cls0`.
