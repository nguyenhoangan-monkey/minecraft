# Blueprint: card57_gf2_gate_cases
Revision: 1

## 1. Statement

Let `p : Program gf2Sig n g` be a Cslib straight-line program over the gf2 signature
(`Gf2Op.const b` of arity 0, `Gf2Op.xor`, `Gf2Op.and` of arity 2; `gf2Interp (const b) _ = b`,
`gf2Interp xor y = y 0 ^^ y 1`, `gf2Interp and y = y 0 && y 1`), and `r : Fin g` a gate. Then either

* (constant) `p.wireSupport (gate r) = ∅` and `x ↦ p.trace gf2Interp x (gate r)` is constant, or
* (binary) there are `isXor : Bool` and wires `v v' : Wire n g`, each either an input or a gate
  with index `< r`, such that `wireSupport (gate r) = wireSupport v ∪ wireSupport v'` and for all
  `x`, `trace x (gate r) = trace x v ^^ trace x v'` (if `isXor`) or `trace x v && trace x v'`.

The statement is exactly the formal signature in §2 of the briefing; nothing is changed.

Calibration: this is a definitional "unfold one gate" fact about straight-line programs, comparable
to a routine Mathlib API lemma (e.g. `Program.trace_congr` in the same Cslib file, which is a
~20-line induction). It is not a theorem with a mathematical idea; the only real content is the
*ordering* fact (arguments of gate `r` only reference gates `< r`), which needs an induction over
the program because Cslib's widened `Program.lines` forgets the index bound. I expect two small
separable pieces (the ordering induction and the one-gate unfolding identity) plus an inline case
split on the operation.

## 2. Strategy

Use Cslib's widened line `L := p.lines r : Line gf2Sig n g` (the line of gate `r` with its wires
cast into the final namespace). Three facts about `L` suffice: (order) every gate wire read by `L`
has index `< r` — proved by induction on `p` using `lines_gate_last` / `lines_gate_castSucc`;
(value) `p.trace i x (gate r) = i L.op (fun a => p.trace i x (L.wires a))` for *every*
interpretation `i` — this is `Program.lines_eval` after unfolding `Line.eval` and `Program.trace`;
(support) the value identity specialised to `supportInterpretation`, since `wireSupport` is
literally a trace. Then case on `L.op`: `const b` gives the constant branch (arity 0, so the
support is an empty `biUnion`), `xor`/`and` give the binary branch with `v := L.wires 0`,
`v' := L.wires 1`. This follows the parent blueprint's s4 sketch
(`nodes/mixed_regime_card57_impossible/scratch/blueprint.md`, step s4), which I confirm.
The difficulty is distributed and small; no step is tagged `[CRUX]`.

## 3. Proof

Notation: `Wire`, `Line`, `Program`, `supportInterpretation` are in namespace `Cslib.Circuits`.
All names below were confirmed by a `#check` probe (`scratch/probe.lean`, compiled clean against
`import Minecraft.Slop`):
* `Program.lines : Program σ n g → Fin g → Line σ n g`
* `Program.lines_gate_last : (q.gate line).lines (Fin.last g) = line.mapWires Wire.Renaming.castSucc.apply`
* `Program.lines_gate_castSucc : (q.gate line).lines r'.castSucc = (q.lines r').mapWires Wire.Renaming.castSucc.apply`
* `Program.lines_eval : (p.lines r).eval i x (p.eval i x) = p.eval i x r`
* `Program.trace_gateWire : p.trace i x (Wire.gate r) = p.gateFunction i r x`,
  `Program.gateFunction_apply : p.gateFunction i r x = p.eval i x r`
* `Line.eval line i x gates := i line.op (Wire.elim x gates ∘ line.wires)` (definition),
  `Program.trace p i x := Wire.elim x (p.eval i x)` (definition),
  `Program.wireSupport p := p.trace (supportInterpretation σ n) (fun t => {t})` (definition),
  `supportInterpretation σ n _ s := Finset.univ.biUnion s` (definition)
* `Line.mapWires_wires : (line.mapWires f).wires a = f (line.wires a)`, `Line.mapWires_op` (rfl)
* `Wire.Renaming.castSucc_apply : Wire.Renaming.castSucc.apply w = w.castSucc`
* `Wire.castSucc_input : (input i).castSucc = input i`, `Wire.castSucc_gate : (gate j).castSucc = gate j.castSucc`
* `Wire.gate.inj`, `Fin.lastCases`, `Fin.val_last`, `Fin.val_castSucc`, `Fin.exists_fin_two`,
  `Finset.mem_biUnion`, `Finset.univ_eq_empty`, `Finset.biUnion_empty`.
* `gf2Sig.Arity Gf2Op.xor` reduces to `2`, `gf2Sig.Arity (Gf2Op.const b)` to `0` (`#reduce`);
  `x 0` elaborates for `x : Fin (gf2Sig.Arity Gf2Op.xor) → Bool`.

1. [s1] [LEMMA] program_lines_wire_lt : for every signature `σ`, `p : Program σ n g`, `r : Fin g`, `a : Fin (σ.Arity (p.lines r).op)` and `k : Fin g`, if `(p.lines r).wires a = Wire.gate k` then `k.val < r.val`.

   Lean shape:
   ```lean
   theorem program_lines_wire_lt {σ : Cslib.Circuits.Signature} {n g : ℕ}
       (p : Cslib.Circuits.Program σ n g) (r : Fin g)
       (a : Fin (σ.Arity (p.lines r).op)) (k : Fin g)
       (h : (p.lines r).wires a = Cslib.Circuits.Wire.gate k) : k.val < r.val
   ```
   Proof sketch (induction on `p`, generalizing `r a k h`; best to state the motive as
   `∀ r (a : Fin (σ.Arity (p.lines r).op)) k, (p.lines r).wires a = .gate k → k.val < r.val`
   so that the `rw` below rewrites `a`'s type and `wires a` together):
   * `empty`: `r : Fin 0`, `exact r.elim0`.
   * `gate q line ih` (gate count `g + 1`): split `r` with `Fin.lastCases` (or
     `induction r using Fin.lastCases`).
     - `r = Fin.last g`: `rw [Program.lines_gate_last]`; intro `a k h`. Now
       `h : (line.mapWires Wire.Renaming.castSucc.apply).wires a = .gate k`; by definition of
       `mapWires` (or `Line.mapWires_wires`, the op is `rfl`-equal so `a` is also an argument of
       `line`) `h` is `change`-able to `Wire.Renaming.castSucc.apply (line.wires a) = .gate k`;
       `rw [Wire.Renaming.castSucc_apply] at h`. Case on `line.wires a`
       (`cases hw : line.wires a`, then `rw [hw] at h`):
       `input i`: `Wire.castSucc_input` turns `h` into `input i = gate k`, constructor clash
       (`cases h` / `Wire.noConfusion`). `gate j` (`j : Fin g`): `Wire.castSucc_gate` gives
       `gate j.castSucc = gate k`, so `k = j.castSucc` (`Wire.gate.inj`), and
       `k.val = j.val < g = (Fin.last g).val` (`Fin.val_castSucc`, `Fin.val_last`, `j.isLt`; `omega`).
     - `r = r'.castSucc` (`r' : Fin g`): `rw [Program.lines_gate_castSucc]`; intro `a k h`;
       likewise `h : Wire.Renaming.castSucc.apply ((q.lines r').wires a) = .gate k`, rewrite
       with `castSucc_apply`; case on `(q.lines r').wires a`: `input` clashes as before;
       `gate j` with `hw : (q.lines r').wires a = .gate j` gives `k = j.castSucc` and
       `ih r' a j hw : j.val < r'.val`, so `k.val = j.val < r'.val = (r'.castSucc).val`
       (`Fin.val_castSucc`).

   Why separate and much easier than the parent: it is a pure syntactic ordering fact about
   Cslib programs with no interpretation, no Boolean algebra and no support sets; one
   structural induction with two cases.

2. [s2] [LEMMA] program_trace_gate_lines : for every signature `σ`, carrier `U`, interpretation `i : Interpretation σ U`, program `p : Program σ n g`, input `x : Fin n → U` and gate `r : Fin g`, `p.trace i x (Wire.gate r) = i (p.lines r).op (fun a => p.trace i x ((p.lines r).wires a))`.

   Lean shape:
   ```lean
   theorem program_trace_gate_lines {σ : Cslib.Circuits.Signature} {U : Type*} {n g : ℕ}
       (i : Cslib.Circuits.Interpretation σ U) (p : Cslib.Circuits.Program σ n g)
       (x : Fin n → U) (r : Fin g) :
       p.trace i x (Cslib.Circuits.Wire.gate r) =
         i (p.lines r).op (fun a => p.trace i x ((p.lines r).wires a))
   ```
   Proof: the left side is `p.eval i x r` (`Program.trace_gateWire`, `Program.gateFunction_apply`,
   or just `rfl` since `trace = Wire.elim x (p.eval i x)` and `Wire.elim _ gs (gate r) = gs r`).
   `(Program.lines_eval p i x r).symm : p.eval i x r = (p.lines r).eval i x (p.eval i x)`, and by
   the definition of `Line.eval` the right side is
   `i (p.lines r).op (Wire.elim x (p.eval i x) ∘ (p.lines r).wires)`, which is definitionally
   `i (p.lines r).op (fun a => p.trace i x ((p.lines r).wires a))` (unfold `Program.trace`,
   `Function.comp`). So `exact (p.lines_eval i x r).symm` should close it up to defeq; if
   elaboration refuses, `unfold Cslib.Circuits.Line.eval at this` / `simp only [Program.trace,
   Function.comp_def]` first.

   Why separate: generic one-line unfolding of an existing Cslib lemma, used twice (value with
   `gf2Interp` and support with `supportInterpretation`); naming it keeps the main proof readable.

3. [s3] [ELEM] Support identity. Specialise s2 to `i := supportInterpretation gf2Sig n`,
   `x := fun t => {t}`: the left side is by definition `p.wireSupport (Wire.gate r)` and the right
   side is `supportInterpretation gf2Sig n L.op (fun a => p.wireSupport (L.wires a))
   = Finset.univ.biUnion (fun a => p.wireSupport (L.wires a))` (definition of
   `supportInterpretation`). Hence
   `hs : p.wireSupport (.gate r) = Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a))`
   is `program_trace_gate_lines (supportInterpretation gf2Sig n) p (fun t => {t}) r` (use
   `have hs : ... := program_trace_gate_lines ...` with the stated type; defeq check only).
   Also set `hv : ∀ x, p.trace gf2Interp x (.gate r) = gf2Interp (p.lines r).op (fun a => p.trace gf2Interp x ((p.lines r).wires a))`
   `:= fun x => program_trace_gate_lines gf2Interp p x r` and
   `ho : ∀ a k, (p.lines r).wires a = .gate k → k.val < r.val := program_lines_wire_lt p r`.

4. [s4] [ELEM] Case split on the operation. `generalize p.lines r = L at hv hs ho` (the goal does
   not mention `p.lines r`), then `obtain ⟨op, ws⟩ := L` and `cases op` with `| const b | xor | and`.
   After this, `ws : Fin (gf2Sig.Arity op) → Wire n g`.
   * `const b`: `left`. Support: `rw [hs]`; the index type `Fin (gf2Sig.Arity (.const b))` is
     definitionally `Fin 0`, so `ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
     Finset.notMem_empty, iff_false]; rintro ⟨a, _⟩; exact Fin.elim0 a` (alternatively
     `Finset.univ_eq_empty` then `Finset.biUnion_empty`). Value: `⟨b, fun x => (hv x).trans rfl⟩`,
     since `gf2Interp (.const b) _` reduces to `b` by the defining match.
   * `xor`: `right`; `refine ⟨true, ws 0, ws 1, ho 0, ho 1, ?_, ?_⟩`.
     Support: `rw [hs]; ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
     Finset.mem_union]`; goal `(∃ a, t ∈ supp (ws a)) ↔ t ∈ supp (ws 0) ∨ t ∈ supp (ws 1)`.
     The index type is definitionally `Fin 2`, so `Fin.exists_fin_two` applies (use `exact
     Fin.exists_fin_two` or, if `simp` will not see the `Fin 2`, prove both directions by hand:
     `→`: `rintro ⟨a, ha⟩; fin_cases a` (or `match a with | ⟨0,_⟩ | ⟨1,_⟩`) giving the two
     disjuncts; `←`: `rintro (h | h)` and give `⟨0, h⟩`, `⟨1, h⟩`).
     Value: `fun x => (hv x).trans rfl`, since `gf2Interp .xor y = y 0 ^^ y 1` by definition and
     `if true then A else B` reduces to `A` (`ite` on `instDecidableTrue`); `simp [gf2Interp]` as
     a fallback.
   * `and`: identical with `isXor := false`, `gf2Interp .and y = y 0 && y 1`, and
     `if false then A else B` reducing to `B`.

## 4. Supporting Evidence & Positive Test Cases

`scratch/test_cases.py` re-implements Cslib's gf2 `Program`, `trace` (sequential evaluation) and
`wireSupport` (syntactic union of argument supports, inputs `{i}`) and enumerates **every**
program with `(n, g)` in `{(0,1),(0,2),(1,1),(1,2),(2,1),(2,2),(1,3),(2,3)}`, checking for every
gate `r` that the disjunction holds **with exactly the witnesses the blueprint picks**
(`const` lines satisfy the constant branch; `xor`/`and` lines satisfy the binary branch with
`v, v'` = the line's own argument wires, the `< r` bound, support union and value identity):

| (n, g) | gates checked | result |
|---|---|---|
| (0,1) | 2 | all pass |
| (0,2) | 16 | all pass |
| (1,1) | 4 | all pass |
| (1,2) | 80 | all pass |
| (2,1) | 10 | all pass |
| (2,2) | 400 | all pass |
| (1,3) | 2400 | all pass |
| (2,3) | 20400 | all pass |

Hand instance: `n = 1`, program `[g0 := xor(in0, in0), g1 := and(g0, in0)]`. Gate 0: `v = v' = in0`,
support `{0} ∪ {0} = {0}` (support is syntactic, so not `∅` even though the value is constantly
`false`), value `x0 ^^ x0`; binary branch holds. Gate 1: `v = gate 0` with `0 < 1`, `v' = in0`,
support `{0}`, value `(x0 ^^ x0) && x0`. Gate `r = 0` can never reference a gate (`k < 0`
impossible), matching the parent's use (`hvlt k rfl : k.val < 0`).

Probe (`scratch/probe.lean`): all 29 `#check`/`#reduce` lines compile; shapes recorded in §3.

## 5. Adversarial Refutation & Falsification Attempts

* **Constant gate whose arguments...** const has arity 0, no arguments: support is an empty
  `biUnion`, value is `b` for every `x`. No issue.
* **Binary gate with empty support** (e.g. `xor(g0, g0)` where `g0 = const true`): the statement
  does not force the constant branch; the binary branch still holds (`∅ = ∅ ∪ ∅`). Fine.
* **Binary gate with constant value but nonempty support** (`xor(in0, in0)`): the constant branch
  fails (support `{0} ≠ ∅`) but the binary branch holds. This is why the plan picks the branch by
  the *operation*, not by the value.
* **`v = v'`**: allowed; nothing requires distinctness.
* **`g = 0`**: `r : Fin 0` is empty, statement vacuous (handled by `empty` case of s1; s2 needs
  no case split).
* **Index bound off-by-one**: in s1 last case `k = j.castSucc`, `j : Fin g`, so `k.val = j.val < g
  = (Fin.last g).val`; strict, as needed. In the castSucc case `(r'.castSucc).val = r'.val`, and
  IH gives strict `<`. The test script checks the strict bound `u[1] < r`.
* **Dependent-type pitfall** (not a falsity, a formalization risk): `a : Fin (σ.Arity (p.lines r).op)`
  changes type under `rw [lines_gate_last]`. Mitigated by keeping `a` universally quantified in the
  induction motive so `rw` abstracts both occurrences at once, and by `change` (the `op` of a
  `mapWires` line is `rfl`-equal to the original).
* **Decidable-equality instance mismatch in `biUnion`/`∪`**: both the Cslib definition and the
  goal use the canonical `instDecidableEqFin`; `Finset.ext` with `simp` membership lemmas is
  instance-agnostic anyway.

No counterexample found; the statement is a definitional consequence of the Cslib semantics.

## 6. Freshness & Anti-Recycling Audit

This node has no prior attempts and no retired decompositions (§5/§6 of the briefing empty, no
`findings.md` existed). s1 and s2 are new, generic Cslib facts; neither duplicates any §10 lemma
nor any accessible node (checked `get_accessible_nodes`: no node about `Program.lines` ordering or
gate unfolding). No step cites an unproved sibling.

## 7. Open Risks

* s2: `exact (p.lines_eval i x r).symm` relies on defeq of `Wire.elim x (p.eval i x) ∘ L.wires`
  with `fun a => p.trace i x (L.wires a)`; this is `rfl` (definitions are `@[expose]`), but if
  `exact` times out on unification, unfold `Line.eval`/`Program.trace` explicitly.
* s4: `simp` may not recognise `Fin (gf2Sig.Arity Gf2Op.xor)` as `Fin 2` for `Fin.exists_fin_two`;
  the manual two-direction proof is given as the fallback.
* s1: `cases` on `line.wires a` where `a`'s type mentions `line.op` is fine (no dependency of the
  scrutinee's type on itself); use `cases hw : ...` to keep the equation for the IH.
