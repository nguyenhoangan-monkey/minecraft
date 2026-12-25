# Findings: card57_gf2_gate_cases

- [Rev 1, informal] The target is a definitional consequence of Cslib semantics. Verified on every
  gf2 program with (n,g) up to (2,3) (scratch/test_cases.py) with the witnesses v, v' = the gate's
  own argument wires. Plan: `Program.lines` + `Program.lines_eval` for value and support (support
  is a trace under `supportInterpretation`), plus an induction on the program for the ordering
  fact (`lines_gate_last`/`lines_gate_castSucc`), then `cases` on the op.
- Pitfall: support is syntactic, so `xor(in0, in0)` has support {0} but constant value; the branch
  must be chosen by the operation, never by the value.
- [Formal, proved directly] Proof compiles with no subgoals (axioms: propext, Classical.choice,
  Quot.sound). Divergence: blueprint steps s1 (ordering induction) and s2 (gate unfolding) were
  realized inline as `have hord` / `have hs` / `have hv` instead of child lemmas; no [CRUX] existed.
  Reusable tactic facts: `show p.eval _ _ r = _; rw [← Cslib.Circuits.Program.lines_eval]; rfl`
  proves both the support identity (`wireSupport (gate r) = univ.biUnion (wireSupport ∘ L.wires)`)
  and the value identity; after `generalize p.lines r = L` and `obtain ⟨op, ws⟩ := L; cases op`,
  `ws 0`, `ws 1` elaborate and `match a with | ⟨0,_⟩ | ⟨1,_⟩` splits `Fin (gf2Sig.Arity .xor)`.
