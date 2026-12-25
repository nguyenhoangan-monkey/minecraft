# Blueprint: mixed_gate_semantics
Revision: 1

## 1. Statement

Formal target (verbatim from the briefing, §2):
```lean
theorem mixed_gate_semantics {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (G : u64 → Fin rs.prod)
    (hG : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (G w))) = w)
    (out : Fin c.size → Fin 64)
    (hout : ∀ r : Fin c.size, c.outputs (out r) = Cslib.Circuits.Wire.gate r)
    (r : Fin c.size) (hr : r ∈ G_mix c) :
    ∃ (isXor : Bool) (f f' : u64 → Bool),
      (∀ w : u64, w.getLsbD (out r).val = boolBin isXor (f w) (f' w)) ∧
      (ARG f) ∧ (ARG f') ∧ (OBSUSE f ∨ OBSUSE f')
```
where, for `h : u64 → Bool`,
- `OBSUSE h := (∃ i : Fin 64, ∀ w, h w = (obs w).getLsbD i) ∨ (∃ q : Fin c.size, q.val < r.val ∧ ∀ w, h w = w.getLsbD (out q))`,
- `ARG h := OBSUSE h ∨ (∃ j : Fin (digitWidth rs), ∀ w, h w = digitBits rs (G w) j)`
  (with the exact right-nested association of the formal statement:
  `A ∨ (B ∨ C)` where `A` = obs bit, `B` = earlier gate, `C` = digit).

Definitions (`boolBin`, `wireUsesObs`, `wireUsesGuess`, `G_mix`) are those of the immutable
context block of `nodes/regime_card56_impossible/proof_scaffold.lean`. No `open` is allowed in
the scaffold, so every Cslib name must be written fully qualified
(`Cslib.Circuits.Wire`, `Cslib.Circuits.Program`, `Cslib.Circuits.Line`, ...).

Plain mathematics. Put `x_w := inputWires rs (obs w) (G w) : Fin (64 + D) → Bool`
(`D = digitWidth rs`) and `tr_w(v) := c.program.trace gf2Interp x_w v`. Gate `r` uses an obs
input (that is what `r ∈ G_mix c` gives; the guess half is not needed). A gate that uses any
input is not a constant, so it is `xor` or `and` of two wires `v, v'` that are inputs or
*earlier* gates. Evaluating: `w_{out r} = tr_w(gate r) = boolBin isXor (tr_w v) (tr_w v')`. Each
argument is an obs input (value `o_i(w)`), a digit input (value `d_j(w)`), or an earlier gate
`q < r` whose value is, because `gate q` is output `out q` of an inverting circuit,
`w_{out q}`. Since the support of `gate r` is the union of the supports of `v, v'`, one of `v, v'`
uses an obs input, and a digit input does not, so that argument is an obs input or an earlier
gate.

Calibration. This is a bookkeeping lemma, comparable to `gate1_mixed_decomp` +
`Gate1Decomp.eval_eq` in `Minecraft/Decoration/Example_1_0.lean` (lines 2692-2732), which do the
same thing for the single case `r = 1`; the general `r` changes only that an earlier gate is
some `q < r` instead of exactly gate 0. It contains one genuinely separable claim: the purely
syntactic fact "a gate with obs support is a binary xor/and of two earlier wires, one of which
has obs support" (requires an induction on the program for the topological order). Everything
else is evaluation bookkeeping. So: one `[LEMMA]` child plus elementary glue.

## 2. Strategy

Genuine reduction: the semantic statement about an inverting circuit is traded for a purely
syntactic statement about the GF(2) program (child s1: gate `r` is `boolBin isXor v v'` with
`v, v'` inputs or earlier gates, and `wireUsesObs v ∨ wireUsesObs v'`), which mentions no `obs`,
no `rs`, no `G`, no `hG`. What remains here is a three-way case split on the shape of a wire
(`input ι`, `ι < 64`; `input ι`, `64 ≤ ι`; `gate q`) and three one-line evaluation rewrites
(`Program.trace_input` + `inputWires_castAdd`/`inputWires_natAdd`; `hout q` + `hG w` via
`BitVec.getLsbD_ofFnLE`). The child's proof is a direct port of compiled code in
`Minecraft/Decoration/Example_1_0.lean` (`program_wire_gate_lt`, `program_trace_gate`,
`program_wireSupport_gate`, `gf2_gate_cases`, `wireUsesObs_union_iff`, lines 1934-1945 and
2285-2386). No literature is involved; all sources are this repository.

## 3. Proof

Notation: `D := digitWidth rs`; `x_w := inputWires rs (obs w) (G w)`;
`tr_w v := c.program.trace gf2Interp x_w v`. `Wire` means `Cslib.Circuits.Wire (64 + D) c.size`.

Facts verified by `#check` probe in this node (`scratch/probe.lean`, all compiled):
- `Cslib.Circuits.Program.trace_input : program.trace I x (Wire.input s) = x s` (rfl lemma).
- `inputWires_castAdd : inputWires rs o g (Fin.castAdd (digitWidth rs) i) = (RawBits.toBits o).getLsbD ↑i`.
- `inputWires_natAdd : inputWires rs o g (Fin.natAdd w j) = digitBits rs g j`.
- `(RawBits.toBits o).getLsbD i = o.getLsbD i` for `o : u64` holds by `rfl`.
- `c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)` holds by `rfl`.
- `c.program.trace gf2Interp x (Wire.gate r) = c.program.eval gf2Interp x r` holds by `rfl`.
- `BitVec.getLsbD_ofFnLE : (BitVec.ofFnLE f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false`.
- `Cslib.Circuits.Program.wireSupport_input : program.wireSupport (Wire.input i) = {i}`.
- `Cslib.Circuits.Program.lines_eval`, `Program.lines_gate_last`, `Program.lines_gate_castSucc`,
  `Wire.Renaming.castSucc_apply`, `Wire.castSucc`, `Wire.gate.inj`, `Fin.lastCases`,
  `Fin.castSucc_lt_last`, `Fin.castSucc_lt_castSucc_iff`, `Fin.val_castAdd`, `Fin.val_natAdd`,
  `Finset.notMem_empty`, `Gf2Op.const/xor/and`, `gf2Sig` (arity `0/2/2`), `gf2Interp`
  (`const b ↦ b`, `xor ↦ x 0 ^^ x 1`, `and ↦ x 0 && x 1`): all exist with these shapes.

---

1. [s1] [LEMMA] [CRUX] mgs_gate_binary_decomp : in a GF(2) circuit over `64 + D` inputs, a gate `r` that uses an obs input is `boolBin isXor v v'` of two wires `v, v'`, each an input or a gate of index `< r`, at least one of which uses an obs input.

   Lean statement for the scaffold (subgoal block):
   ```lean
   lemma mgs_gate_binary_decomp {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
       (hr : wireUsesObs c (Cslib.Circuits.Wire.gate r)) :
       ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire (64 + D) c.size),
         (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
         (∀ k : Fin c.size, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
         (wireUsesObs c v ∨ wireUsesObs c v') ∧
         ∀ x : Fin (64 + D) → Bool,
           c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
             boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v')
   ```

   **Proof sketch (complete; port of compiled code).** Write `p := c.program`,
   `L := p.lines r : Line gf2Sig (64+D) c.size` (`Cslib.Circuits.Program.lines`).
   - (a) *Topological order* (`program_wire_gate_lt`, Example_1_0 lines 2285-2320): for every
     program `p : Program gf2Sig n g`, every `r : Fin g`, every argument index `a` and every
     `j : Fin g`, `(p.lines r).wires a = Wire.gate j → j < r`. Proof: generalize `g`, induct on
     `p`. `empty`: `r : Fin 0` is absurd (`r.elim0`). `gate q line` (so `g+1` gates): split `r`
     with `Fin.lastCases`.
     - `r = Fin.last g`: `Program.lines_gate_last` gives
       `lines (last g) = line.mapWires Wire.Renaming.castSucc.apply`, so
       `wires a = (line.wires a).castSucc` (`Wire.Renaming.castSucc_apply`, `Line.mapWires_wires`).
       Case `line.wires a`: `input _` ↦ `castSucc` is again an `input`, not a `gate` (`simp
       [Wire.castSucc]` closes); `gate j'` ↦ `j = j'.castSucc < Fin.last g`
       (`Fin.castSucc_lt_last`).
     - `r = r'.castSucc`: `Program.lines_gate_castSucc` gives
       `lines r'.castSucc = (q.lines r').mapWires castSucc.apply`; same case split, and in the
       `gate j'` case `j = j'.castSucc`, `j' < r'` by the induction hypothesis, hence
       `j'.castSucc < r'.castSucc` (`Fin.castSucc_lt_castSucc_iff`).
     The template avoids dependent-rewrite trouble by stating
     `∀ l, l = line.mapWires … → ∀ a j, l.wires a = gate j → …` and instantiating with the
     `lines_gate_*` equation; copy that device verbatim.
   - (b) *Gate evaluation* (`program_trace_gate`, line 2323):
     `p.trace gf2Interp x (gate r) = gf2Interp L.op (fun a => p.trace gf2Interp x (L.wires a))`.
     Proof: `show p.eval gf2Interp x r = _; rw [← Program.lines_eval]; rfl`.
   - (c) *Gate support* (`program_wireSupport_gate`, line 2329):
     `p.wireSupport (gate r) = Finset.univ.biUnion (fun a => p.wireSupport (L.wires a))`.
     Proof: `show p.eval _ _ r = _; rw [← Program.lines_eval]; rfl` (`wireSupport` is
     `trace (supportInterpretation σ n) (fun i => {i})`, whose line rule is the biUnion).
   - (d) *Case on `L.op`* (`gf2_gate_cases`, lines 2335-2369): `generalize p.lines r = L` in
     (a)-(c) (after specialising (a) to `p, r`), `obtain ⟨op, ws⟩ := L`, `cases op`:
     - `const b`: arity 0, so the biUnion in (c) is over `Fin 0`, i.e. `p.wireSupport (gate r) = ∅`.
       Then `hr = ⟨i, hi, _⟩` gives `i ∈ ∅`, contradiction (`Finset.notMem_empty`).
     - `xor`: take `isXor := true`, `v := ws 0`, `v' := ws 1`. Topological clauses from (a) at
       `a = 0, 1` (`k < r` as `Fin` gives `k.val < r.val`, `Fin.lt_def`/definitional). Trace
       clause: (b) and `gf2Interp xor y = y 0 ^^ y 1 = boolBin true (y 0) (y 1)`, both `rfl`
       (`fun x => (hv x).trans rfl`). Support: over `Fin 2`, `t ∈ univ.biUnion (supp ∘ ws) ↔
       t ∈ supp (ws 0) ∪ supp (ws 1)` (the `hbi2` lemma of the template: match `a` on
       `⟨0,_⟩ | ⟨1,_⟩`).
     - `and`: identical with `isXor := false` (`boolBin false y0 y1 = y0 && y1`, `rfl`).
   - (e) *Obs use* (`wireUsesObs_union_iff`, lines 1934-1945): from
     `wireSupport (gate r) = wireSupport v ∪ wireSupport v'` and
     `hr : ∃ i ∈ wireSupport (gate r), i.val < 64`, `Finset.mem_union` gives
     `wireUsesObs c v ∨ wireUsesObs c v'`.

   The formalizer may put (a)-(c) and (e) as helper lemmas in `[START_DEFINITIONS]` (with
   node-specific names, e.g. prefixed `mgs_`, to avoid clashes with siblings that copy the same
   helpers) and must write `Cslib.Circuits.` in front of every `Program`/`Wire`/`Line` name.

   **Simplification evidence.** No `obs`, `rs`, `G`, `hG`, `out`, `hout`, no evaluation under a
   specific input, no BitVec: a statement about one line of a syntax tree. It is the union of
   four compiled lemmas of Example_1_0.lean. The parent target additionally needs the input-shape
   case split and the circuit-inversion rewrite (s2, s3 below).

2. [s2] [ELEM] Wire semantics: for each `u ∈ {v, v'}` with the topological clause
   `hu : ∀ k, u = gate k → k.val < r.val`, put `F_u w := tr_w u`. Then
   `ARG F_u`, and `wireUsesObs c u → OBSUSE F_u`.

   Full proof. Case on `u` (`cases u with | input ι | gate q`):
   - **`u = Wire.input ι`, `ι.val < 64`.** Put `i : Fin 64 := ⟨ι.val, h⟩`. Then
     `ι = Fin.castAdd D i` (`Fin.ext`; `Fin.val_castAdd`, i.e. `simp`). For all `w`:
     `F_u w = x_w ι` (`Program.trace_input`) `= inputWires rs (obs w) (G w) (Fin.castAdd D i)`
     `= (RawBits.toBits (obs w)).getLsbD i` (`inputWires_castAdd`) `= (obs w).getLsbD i` (`rfl`).
     So `OBSUSE F_u` holds through its first disjunct, and hence `ARG F_u` through
     `Or.inl (Or.inl ·)` — careful with association: `ARG = A ∨ (B ∨ C)` and `OBSUSE = A ∨ B`;
     here `A` holds, so `ARG` by `Or.inl ⟨i, _⟩` and `OBSUSE` by `Or.inl ⟨i, _⟩`.
     (Template: `InvWitness.tr_obs`, line 1830; `inputWires_obs_bit`, line 1856.)
   - **`u = Wire.input ι`, `64 ≤ ι.val`.** Put `j : Fin D := ⟨ι.val - 64, by omega⟩`
     (`ι.isLt : ι.val < 64 + D`). Then `ι = Fin.natAdd 64 j` (`Fin.ext`; `Fin.val_natAdd`;
     `omega`). For all `w`: `F_u w = x_w ι = digitBits rs (G w) j` (`Program.trace_input`,
     `inputWires_natAdd`). So `ARG F_u` by `Or.inr (Or.inr ⟨j, _⟩)`. And
     `wireUsesObs c u` is false: `wireSupport (input ι) = {ι}` (`Program.wireSupport_input`),
     so `wireUsesObs c u ↔ ι.val < 64`, contradicting `64 ≤ ι.val`. So the implication holds
     vacuously. (Template: `inputIndex_obs_or_guess` line 1875, `not_wireUsesObs_natAdd` line
     1916, `InvWitness.tr_guess` line 1837.)
   - **`u = Wire.gate q`.** `hu q rfl : q.val < r.val`. For all `w`:
     `F_u w = tr_w (gate q) = tr_w (c.outputs (out q))` (rewrite `← hout q`)
     `= c.eval gf2Interp x_w (out q)` (`rfl`)
     `= w.getLsbD (out q).val`, the last step being
     `have hbit := congrArg (fun bv : u64 => bv.getLsbD (out q).val) (hG w)`;
     `simp only [BitVec.getLsbD_ofFnLE, (out q).isLt, ↓reduceDIte] at hbit; exact hbit`
     (exactly the parent's compiled `T1`, and `InvWitness.tr_output`, line 1822).
     So `OBSUSE F_u` by `Or.inr ⟨q, hu q rfl, _⟩` and `ARG F_u` by `Or.inr (Or.inl ⟨q, _, _⟩)`.
     The implication `wireUsesObs c u → OBSUSE F_u` holds unconditionally.

   Recommended packaging: one local `have classify : ∀ u : Wire, (∀ k, u = gate k → k.val < r.val) →
   ARG (fun w => tr_w u) ∧ (wireUsesObs c u → OBSUSE (fun w => tr_w u))`, proved by the case
   split above (`by_cases h : ι.val < 64` inside the `input` case), then applied to `v` and `v'`.

3. [s3] [ELEM] Assembly.

   1. `obtain ⟨hO, -⟩ := Finset.mem_filter.mp hr` (`G_mix` is a `filter` over `univ`; `hO :
      wireUsesObs c (Wire.gate r)`).
   2. `obtain ⟨isXor, v, v', hv, hv', hobsVV, htr⟩ := mgs_gate_binary_decomp c r hO`.
   3. Take `isXor`, `f := fun w => tr_w v`, `f' := fun w => tr_w v'`.
   4. Value clause: for `w : u64`,
      `w.getLsbD (out r).val = tr_w (c.outputs (out r))` (T1 argument of s2's gate case, applied
      at `k = out r`: `congrArg (·.getLsbD (out r).val) (hG w)` + `BitVec.getLsbD_ofFnLE` +
      `(out r).isLt`) `= tr_w (gate r)` (`hout r`) `= boolBin isXor (tr_w v) (tr_w v')` (`htr x_w`).
      Write it as `(T1 w (out r)).symm.trans (by rw [hout r]; exact htr _)` or with `rw`.
   5. `ARG f`, `ARG f'`: `(classify v hv).1`, `(classify v' hv').1`.
   6. Obs-use clause `OBSUSE f ∨ OBSUSE f'`:
      `hobsVV.imp (classify v hv).2 (classify v' hv').2`.

   To avoid restating `T1` twice, prove once at the top:
   `have T1 : ∀ (w : u64) (k : Fin 64), c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (c.outputs k) = w.getLsbD k.val`
   (proof as in the parent scaffold, which compiled), and use it in s2 (gate case, `k = out q`)
   and s3.4 (`k = out r`).

## 4. Supporting Evidence & Positive Test Cases

**4.1 Definitional checks (compiled, `scratch/probe.lean`).** All `rfl` facts listed in §3 were
elaborated by Lean in this node: `c.eval = trace ∘ outputs`, `trace (gate r) = eval r`,
`RawBits.toBits` on `u64` is the identity for `getLsbD`. The gf2 signature has arities
`const ↦ 0`, `xor ↦ 2`, `and ↦ 2`, and `gf2Interp` is `b`, `x0 ^^ x1`, `x0 && x1`, matching
`boolBin true/false` definitionally.

**4.2 Worked example, `r = 0`.** Take `D = 1` (`rs = [2]`, `digitWidth = 1`), a circuit with one
gate, line 0 = `xor (input 3) (input 64)`, `outputs 7 = gate 0`, other outputs inputs. If it
inverts, then for every `w`: `w_7 = tr_w(gate 0) = x_w 3 ^^ x_w 64 = o_3(w) ^^ d_0(G w)`.
Lemma output: `isXor = true`, `f = o_3` (first disjunct, `i = 3`), `f' = d_0` (third disjunct,
`j = ⟨64-64,_⟩ = 0`), obs-use via `f`. The earlier-gate disjunct is never produced since there is
no `q < 0` — consistent with the topological clause (s1(a)) being vacuous at `r = 0`.

**4.3 Worked example, `r = 2`, earlier gate.** Line 2 = `and (gate 0) (input 70)`,
`outputs 9 = gate 2`, `outputs 7 = gate 0` (`out 0 = 7`, `out 2 = 9`). Then
`w_9 = tr_w(gate 0) && d_6(G w) = w_7 && d_6(G w)`. Output: `isXor = false`, `f = w_7` (second
disjunct, `q = 0 < 2`), `f' = d_6` (`j = 6`), obs-use via `f`'s second disjunct. Note that the
lemma does not need gate 0 to actually use obs: the obs-use clause for `f` only asserts the
*shape* "obs bit or earlier gate", which is what the statement asks for.

**4.4 Obs-use through a gate.** If `hr` holds because only `gate 0` (an argument) has obs support
and the other argument is a digit, s1(e) returns `wireUsesObs (gate 0)`, s2's gate case returns
the second disjunct; correct.

## 5. Adversarial Refutation & Falsification Attempts

1. **Constant gate in `G_mix`?** `const b` has arity 0, so `wireSupport (gate r) = ∅`, and
   `wireUsesObs (gate r)` is false. So `hr` excludes it; s1(d) derives the contradiction. Not a
   counterexample.
2. **Both arguments digits.** Then the support of `gate r` is contained in `{ι ≥ 64}`, so
   `wireUsesObs (gate r)` fails, contradicting `hr`. The lemma's obs-use clause is therefore
   satisfiable; s1(e) produces it.
3. **`v = v'`** (e.g. `xor u u`, which is constant `false`, or `and u u = u`). Allowed by the
   statement (nothing requires `f ≠ f'`); the proof never uses distinctness.
4. **Argument is a gate `q ≥ r`?** Impossible by s1(a): programs are built by appending lines
   whose wires are `castSucc`-lifted, so a line only references strictly earlier gates. The
   statement requires `q.val < r.val`, which s1(a) delivers.
5. **Output bit `out r` itself among the arguments?** It would require `gate r` reading
   `gate r`, excluded by 4.
6. **Does the gate case need `out q` to be an output of a *mixed* gate?** No: `hout` covers every
   gate, so every `q` has `c.outputs (out q) = gate q`, and the inversion `hG` gives its value.
   The hypothesis is used exactly there.
7. **`r = 0`.** Earlier-gate case is vacuous; obs-use must then come from an obs input, which the
   proof gives automatically (a gate argument cannot occur). No special handling.
8. **`D = 0`.** The digit case cannot occur (`ι.val < 64 + 0` forces `ι.val < 64`); `j : Fin 0`
   is never constructed. The `omega` for `ι.val - 64 < D` only runs under `64 ≤ ι.val`, where
   `ι.isLt` gives it.
9. **Association of disjunctions.** Checked against the formal statement: the argument clause is
   `A ∨ (B ∨ C)` and the obs-use clause is `(A ∨ B) ∨ (A' ∨ B')`. s3.6's `Or.imp` matches the
   outer disjunction, and s2's `OBSUSE` is `A ∨ B`. No mismatch.

No counterexample. The statement is a faithful description of one GF(2) gate.

## 6. Freshness & Anti-Recycling Audit
- §5/§6 of the briefing: 0 prior attempts, 0 retired decompositions; nothing recycled.
- §9: no live decomposition. Own `findings.md` did not exist before this revision.
- Accessible peers (`get_accessible_nodes`): `mixed_radix_bounds` (proved, not needed),
  siblings `card56_structure`, `card56_final_count`, `gate_step_extra_wire` (in progress). None
  states the gate decomposition; no step cites any of them.
- The child name `mgs_gate_binary_decomp` is node-specific and matches no accessible node.
- Example_1_0.lean lemmas are compiled repository code used as templates, not graph nodes.

## 7. Open Risks
- **s1(a) dependent rewriting.** The `Fin.lastCases` induction must rewrite
  `(p.gate line).lines (Fin.last g)`; the template's `∀ l, l = … → …` device handles the
  dependent type. If `Line.mapWires_wires` is not simp-normal in the current Cslib, use
  `change Wire.Renaming.castSucc.apply (line.wires a) = _ at h` as the template does.
- **s1(d) `generalize`.** `generalize p.lines r = L at hs hv ho` must catch all three hypotheses;
  if it fails because `p.lines r` appears under a binder of different form, state (a)-(c) as
  functions of an arbitrary line `L` with `L = p.lines r` and `subst`.
- **Fully qualified names.** No `open Cslib.Circuits` is allowed in the scaffold; every
  `Wire`, `Program`, `Line` must be prefixed. Purely syntactic risk.
- **s2 `Fin.castAdd` equation.** `ι = Fin.castAdd D ⟨ι.val, h⟩` is `Fin.ext rfl` (since
  `Fin.val_castAdd` is definitional); if `rfl` fails use `Fin.ext (by simp)`.
