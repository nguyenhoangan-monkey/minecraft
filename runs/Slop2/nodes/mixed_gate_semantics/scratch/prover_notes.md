# Prover notes: mixed_gate_semantics

Idea: structural decomposition of one GF(2) gate (representation by the program line), then
evaluation bookkeeping. Proved directly (no child): the blueprint's child s1 is a port of compiled
code and fits inline as local `have`s.

1. Topological order: for any program p : Program gf2Sig n g, (p.lines r).wires a = gate j -> j < r.
   Induction on p (empty: r : Fin 0 absurd; gate q line: Fin.lastCases on r, lines_gate_last /
   lines_gate_castSucc, wires are castSucc-lifted; input stays input, gate j' becomes gate j'.castSucc).
2. trace (gate r) = gf2Interp L.op (trace ∘ L.wires), wireSupport (gate r) = biUnion over args
   (both by lines_eval, rfl).
3. Case L.op: const -> support empty -> contradicts wireUsesObs (gate r) (from r ∈ G_mix).
   xor/and -> boolBin true/false (ws 0) (ws 1); support = supp ws0 ∪ supp ws1, so one of the args
   uses obs.
4. Classify each argument u (topologically earlier):
   - input ι, ι<64: value (obs w).getLsbD ι (trace_input, inputWires_castAdd, rfl). obs-use A.
   - input ι, ι≥64: value digitBits rs (G w) ⟨ι-64⟩ (inputWires_natAdd). Does not use obs
     (support {ι}), so obs-use implication vacuous.
   - gate q, q<r: value trace (outputs (out q)) = w.getLsbD (out q) by hG. obs-use B.
5. Value of out r: w.getLsbD (out r) = trace (outputs (out r)) = trace (gate r) = boolBin ....
Closed.
