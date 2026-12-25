# Blueprint: output_class_card_bounds
Revision: 1

## 1. Statement

Let `c : Gf2Circuit (64 + D) 64`. For a wire `v` write
`O(v) := wireUsesObs c v` (some support index `< 64`) and `G(v) := wireUsesGuess c v`
(some support index `≥ 64`), where the support is the syntactic `c.program.wireSupport v`.
The output classes are `S_obs = {k | O(out k) ∧ ¬G(out k)}`, `S_guess = {k | ¬O ∧ G}`,
`S_mix = {k | O ∧ G}` (subsets of `Fin 64`), and the gate classes `G_const = {r | ¬O(gate r) ∧ ¬G(gate r)}`,
`G_obs`, `G_guess`, `G_mix` analogously (subsets of `Fin c.size`). Put
`T := (S_obs c).filter (fun k => 4 ≤ k.val)`.

Hypotheses: `hinj` (outputs injective), `hne` (every output has nonempty support), `hlow` (an
output equal to an obs input `input i`, `i.val < 64`, sits at a bit `k.val < 4`).

Claim (exactly the formal signature, no deviation): the six conjuncts
1. `|S_obs| + |S_guess| + |S_mix| = 64`;
2. `|S_mix| ≤ |G_mix|`;
3. `|T| ≤ |G_obs|`;
4. `|S_obs| ≤ 4 + |T|`;
5. every `k ∈ T` has `c.outputs k = gate r` for some `r ∈ G_obs c`;
6. `|G_const| + |G_obs| + |G_guess| + |G_mix| = c.size`.

Calibration. This is pure Finset bookkeeping, comparable to a textbook exercise on partitions of
a finite set by two predicates plus "an injection gives a cardinality bound". There is no
semantic content (no `obs`, no evaluation). It breaks into two separable facts — the wire-shape /
partition facts (already a node of the graph, `wire_class_facts`) and a generic injection-count
lemma — plus `omega`-level glue. Easier than any of the sibling nodes.

## 2. Strategy

Every needed shape and counting fact about the classes, except the ones that involve `hlow` and
the bit threshold 4, is already the statement of the graph node `wire_class_facts` (in phase
`formal`, all-ELEM blueprint, proved by casing on the output wire and two nested
`card_filter_add_card_filter_not` splits). We take it as a `[LEMMA]` dependency (DAG edge, copied
verbatim) rather than re-deriving it. The two facts specific to this node are:
(a) an obs-only output at a bit `≥ 4` cannot be an obs input wire (that is `hlow`), so by the
obs-shape clause of `wire_class_facts` it is a `G_obs` gate; and (b) such outputs inject into
`G_obs` through `Wire.gate` (generic Finset lemma, s2). The bound `|S_obs| ≤ 4 + |T|` is the
filter split of `S_obs` at bit 4, the low part living inside `{k : Fin 64 | k < 4}` of card 4.
The difficulty is distributed and small; there is no `[CRUX]`.

No external source is used (no web result is relevant to this bookkeeping).

## 3. Proof

1. [s1] [LEMMA] wire_class_facts : shapes and counts of output and gate classes (existing node, statement copied verbatim from `get_node_report`).

   ```lean
   theorem wire_class_facts {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
       (∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r) ∧
       (∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
           ∃ r ∈ G_guess c, c.outputs k = .gate r) ∧
       (∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
           ∃ r ∈ G_obs c, c.outputs k = .gate r) ∧
       (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size ∧
       ((∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) →
           (S_obs c).card + (S_guess c).card + (S_mix c).card = 64) ∧
       (Function.Injective c.outputs → ∀ R : Finset (Fin c.size), R ⊆ G_mix c →
           (∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) →
           (S_mix c).card + R.card ≤ (G_mix c).card)
   ```

   This node already exists in the graph (status `formal_statement`, under
   `mixed_regime_card58_impossible`); naming it here adds an edge, not a copy.
   *Proof sketch (for completeness; its own blueprint has the details).*
   - Shapes: case on `c.outputs k`. `input i`: `wireSupport_input` gives support `{i}`, so `O ↔ i < 64`
     and `G ↔ 64 ≤ i`; hence an `S_mix` output cannot be an input (both would hold); an `S_obs` input
     has `i < 64`, i.e. `i = Fin.castAdd D ⟨i, _⟩`; an `S_guess` input has `64 ≤ i`, i.e.
     `i = Fin.natAdd 64 ⟨i - 64, _⟩`. `gate r`: the class predicate on `out k = gate r` is literally
     the filter predicate of the matching gate class, so `r` is in it.
   - Gate count: the four gate filters over `univ : Finset (Fin c.size)` partition it:
     `card_filter_add_card_filter_not` on predicate `O(gate ·)`, then on `G(gate ·)` inside each part
     (with `filter_filter`), and `card_univ`, `Fintype.card_fin`.
   - Output count: same split over `univ : Finset (Fin 64)`; the `¬O ∧ ¬G` part is empty because a
     nonempty support contains some `i`, and `i < 64` gives `O`, `64 ≤ i` gives `G`.
   - Mixed bound: `c.outputs` maps `S_mix` injectively into `(G_mix \ R).image Wire.gate` (shape
     clause plus the `R`-avoidance hypothesis), so `|S_mix| ≤ |G_mix| - |R|`.

2. [s2] [LEMMA] card_le_card_of_forall_exists_eq : if two injective maps into a common type satisfy that every image point of `S` under `f` is an image point of `G` under `g`, then `|S| ≤ |G|`.

   ```lean
   theorem card_le_card_of_forall_exists_eq {α β γ : Type*} {f : α → γ} {g : β → γ}
       (hf : Function.Injective f) (hg : Function.Injective g) (S : Finset α) (G : Finset β)
       (h : ∀ a ∈ S, ∃ b ∈ G, f a = g b) : S.card ≤ G.card
   ```

   *Proof.* `classical`. Chain
   `S.card = (S.image f).card ≤ (G.image g).card = G.card`:
   - first equality: `(Finset.card_image_of_injective S hf).symm`;
   - inequality: `Finset.card_le_card` applied to `S.image f ⊆ G.image g`: for `y ∈ S.image f`,
     `Finset.mem_image` gives `a ∈ S` with `f a = y`; `h a` gives `b ∈ G` with `f a = g b`; so
     `y = g b ∈ G.image g` by `Finset.mem_image.mpr ⟨b, hb, (hab.symm.trans hy)⟩`
     (orientation: need `g b = y`, which is `hab.symm ▸ hy`);
   - last equality: `Finset.card_image_of_injective G hg`.
   No Mathlib lemma with exactly this shape was found (loogle on
   `Finset.card _ ≤ Finset.card _, Finset.image` returns only `card_image_le`,
   `image_eq_iff_bijOn_of_card`); `Finset.card_le_card_of_injOn` would need a map `α → β`, which
   does not exist here without choice and nonemptiness, so the image route is the clean one.

3. [s3] [ELEM] Unpack s1 at `c`: `obtain ⟨hmixShape, -, hobsShape, hG, hsum, hmixBound⟩ := wire_class_facts c`.

4. [s4] [ELEM] Conjunct 1 is `hsum hne`.

5. [s5] [ELEM] Conjunct 6 is `hG`.

6. [s6] [ELEM] Conjunct 2: `have h := hmixBound hinj ∅ (Finset.empty_subset _) (fun r hr => absurd hr (Finset.notMem_empty r))`; this reads `(S_mix c).card + (∅ : Finset (Fin c.size)).card ≤ (G_mix c).card`; rewrite `Finset.card_empty` (or `simpa using h`) to get `(S_mix c).card ≤ (G_mix c).card`.

7. [s7] [ELEM] Conjunct 5 (`hTgate`): every `k ∈ T` is an output of a `G_obs` gate.

   Let `k ∈ T`. `Finset.mem_filter` gives `hkS : k ∈ S_obs c` and `hk4 : 4 ≤ k.val`.
   `hobsShape k hkS` gives two cases.
   - `⟨i, hi⟩` with `hi : c.outputs k = .input (Fin.castAdd D i)`. Then
     `hlow k (Fin.castAdd D i) hi (by simp [Fin.val_castAdd]; exact i.isLt)` — the side goal is
     `(Fin.castAdd D i).val < 64`, i.e. `i.val < 64` by `Fin.val_castAdd` (`Fin.coe_castAdd` is the
     deprecated alias) — gives `k.val < 4`, contradicting `hk4` (`omega`). So this case is `exfalso`.
   - `⟨r, hr, hout⟩`: this is exactly the goal `∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r`.

8. [s8] [ELEM] Conjunct 3: `card_le_card_of_forall_exists_eq hinj (fun a b h => Cslib.Circuits.Wire.gate.inj h) T (G_obs c) hTgate`, with `f := c.outputs`, `g := Cslib.Circuits.Wire.gate` (type `Fin c.size → Cslib.Circuits.Wire (64 + D) c.size`). The hypothesis shape `∀ a ∈ S, ∃ b ∈ G, f a = g b` matches s7's conclusion literally (`c.outputs k = Wire.gate r`). If unification of `g` is not automatic, pass it explicitly: `(g := Cslib.Circuits.Wire.gate)`.

9. [s9] [ELEM] Conjunct 4: `|S_obs| ≤ 4 + |T|`.

   - `Finset.card_filter_add_card_filter_not (s := S_obs c) (fun k : Fin 64 => 4 ≤ k.val)` :
     `|T| + |(S_obs c).filter (fun k => ¬ 4 ≤ k.val)| = |S_obs c|`.
   - `(S_obs c).filter (fun k => ¬ 4 ≤ k.val) ⊆ Finset.univ.filter (fun k : Fin 64 => k.val < 4)`:
     for `k` in the left, `Finset.mem_filter` gives `¬ 4 ≤ k.val`, hence `k.val < 4` (`omega` or
     `not_le.mp`), and `k ∈ univ`.
   - `(Finset.univ.filter (fun k : Fin 64 => k.val < 4)).card = 4`: `Fin.card_filter_val_lt`
     (`{i | ↑i < m}.card = min n m`, instantiate `n := 64`, `m := 4`, then `min 64 4 = 4` by
     `norm_num`/`rfl`), or simply `decide`.
   - `Finset.card_le_card` on the subset gives the low part `≤ 4`; `omega` closes
     `|S_obs| ≤ 4 + |T|`.

10. [s10] [ELEM] Assemble `⟨s4, s6, s8, s9, s7, s5⟩` in the order of the goal: conj 1, 2, 3, 4, 5, 6.

## 4. Supporting Evidence & Positive Test Cases

**4.1 Random model check.** `scratch/check_counts.py` models wires exactly as in the definitions:
inputs `0..63` obs, `64..64+D-1` guess (`D ∈ [55,64]`), gates `const` (empty support) or binary
over earlier wires (support = union), `c.size ∈ [0,6]`; outputs an injective assignment of
64 distinct wires with nonempty support satisfying `hlow`. Over 11,909 generated circuits all six
conjuncts hold (`checked 11909 random circuits: ALL SIX CONJUNCTS HOLD`).

**4.2 Hand example (all conjuncts tight).** `D = 58`, `c.size = 3`: gate 0 = `const 1` (G_const),
gate 1 = `xor(input 4, gate 0)` (G_obs, support `{4}`), gate 2 = `and(input 5, input 64)` (G_mix).
Outputs: bits 0-3 = `input 0..3` (allowed by `hlow`), bit 4 = `gate 1`, bit 5 = `gate 2`,
bits 6-63 = `input 64..121` (58 guess inputs). Then `S_obs = {0,1,2,3,4}` (5), `S_guess` = 58,
`S_mix = {5}` (1): sum 64 ✓. `|S_mix| = 1 ≤ |G_mix| = 1` ✓. `T = {4}`, `|T| = 1 ≤ |G_obs| = 1` ✓.
`|S_obs| = 5 ≤ 4 + 1` ✓ (tight). bit 4 = `gate 1`, `1 ∈ G_obs` ✓. Gate classes `1+1+0+1 = 3` ✓.
This is exactly the parent's regime 1a configuration.

**4.3 Edge `c.size = 0`.** No gates: all `G_*` empty, sum `0 = c.size` ✓. Outputs are distinct
input wires; by `hlow` bits `≥ 4` are guess inputs, so `T = ∅` (conj 5 vacuous), `S_mix = ∅`
(an input is never mixed), `|S_obs| ≤ 4` ✓; this needs `D ≥ 60`, otherwise the hypotheses are
unsatisfiable (and the claim vacuous). Consistent with the model check.

**4.4 Name verification.** `scratch/probe.lean` (`#check` only, `import Minecraft.Slop`) confirms:
`Finset.card_filter_add_card_filter_not`, `Finset.card_image_of_injective`, `Finset.card_le_card`,
`Finset.mem_image`, `Finset.mem_filter`, `Finset.card_empty`, `Finset.empty_subset`,
`Finset.notMem_empty`, `Fin.card_filter_val_lt` (`{i | ↑i < 4}.card = min 64 4`),
`Fin.val_castAdd` (via the deprecation hint of `Fin.coe_castAdd : ↑(Fin.castAdd m i) = ↑i`),
`Cslib.Circuits.Wire.gate.inj`, `Cslib.Circuits.Program.wireSupport_input`, `not_le`, and
`DecidableEq (Cslib.Circuits.Wire n g)` (instance found). The statements of s1 (verbatim), s2 and
the target all elaborate.

**4.5 Why each `[LEMMA]` is much easier than the parent (audit 1B).** s1 is a fact about the class
definitions only (no `hlow`, no bit threshold); it is already a node with an all-ELEM blueprint. s2
is a three-line generic Finset fact with no circuits at all. The target's remaining content (s3-s10)
is glue of a few lines each.

## 5. Adversarial Refutation & Falsification Attempts

1. **Drop `hlow`.** Output bit 10 = `input 7` (obs input): then `10 ∈ T` but `out 10` is not a gate,
   so conj 5 fails, and with many such outputs conj 3/4 fail. Hence `hlow` is genuinely needed, and
   it is used exactly in s7. ✓ (plan uses it)
2. **Drop `hinj`.** Two outputs `5, 6` both equal to the single `G_mix` gate: `|S_mix| = 2 > 1`. So
   `hinj` is needed for conj 2/3; used in s6 and s8. ✓
3. **Drop `hne`.** An output equal to a `const` gate is in none of `S_obs/S_guess/S_mix`, breaking
   conj 1. Used in s4. ✓
4. **Bit 4 exactly.** `T` uses `4 ≤ k.val`, `hlow` gives `k.val < 4`: an obs-input output at bit 4
   is excluded by `hlow` — the thresholds match (`¬(k < 4)` iff `4 ≤ k`). ✓
5. **Input wire `Fin.castAdd D i` vs raw `input i'` with `i' < 64`.** s1's obs-shape clause states
   the input as `Fin.castAdd D i`; `hlow` takes any `i : Fin (64 + D)`, so we feed
   `Fin.castAdd D i` whose value is `i.val < 64`. No conversion needed. ✓
6. **Decidability instances.** s9's `card_filter_add_card_filter_not` uses the filter predicate
   `fun k => 4 ≤ k.val`, which is syntactically the one in `T` (and in the goal), with the standard
   `Nat.decLe` instance; the `¬` part uses `instDecidableNot`. If a mismatch appears, `convert` or
   `Finset.filter_congr_decidable` fixes it. Low risk.
7. **`c.size = 0` and empty sets in s2.** s2 has no nonemptiness assumption and the image proof
   does not need one (`S = ∅` gives `0 ≤ |G|`; `S ≠ ∅` forces `G ≠ ∅` through `h`). ✓
8. **Counterexample search to the whole statement.** 4.1 random check: none.

## 6. Freshness & Anti-Recycling Audit

- First planning pass on this node: no §5 attempts, no §6 retired decompositions, no §9 ledger, no
  prior `findings.md`.
- s1 `wire_class_facts` is an existing, live (not failed) node of another branch; it is taken as a
  `[LEMMA]` dependency with its statement copied verbatim from `get_node_report` — a DAG edge, not a
  citation and not recycling. Steps s6 and s7 need it (and s4, s5).
- s2 is fresh and generic. Nothing is cited that is not proved; the only Mathlib/Cslib names used
  were confirmed by `#check`.

## 7. Open Risks

- **Dependency on `wire_class_facts`.** If that node's statement is revised, this node must be
  replanned; if it fails, the fallback is to prove its needed clauses inline (sketch in s1). Its
  content is pure bookkeeping, so failure is unlikely.
- **Dot-notation `.gate`/`.input` in s1's statement** elaborates to `Cslib.Circuits.Wire.gate` /
  `.input` (confirmed in the probe output), so its conclusion matches this target's
  `Cslib.Circuits.Wire.gate r` syntactically.
- **s8 unification of `g`.** If Lean cannot infer `g` from `hTgate`, give `(g := Cslib.Circuits.Wire.gate)`
  and `(f := c.outputs)` explicitly.
