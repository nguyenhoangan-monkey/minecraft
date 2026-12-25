# Prover notes: card57_gf2_gate_cases

Idea: unfold one gate (representation via the widened line `L := p.lines r`).

1. Order: every gate wire `gate k` read by `L` has `k < r`. Induction on the program `p`:
   empty — `r : Fin 0` impossible. `gate q line` — split `r` by `Fin.lastCases`.
   r = last: `L = line.mapWires castSucc`, so `L.wires a = (line.wires a).castSucc`; an input
   stays an input (clash with gate), a gate `j : Fin g` becomes `gate j.castSucc`, and
   `j.castSucc < last g`. r = r'.castSucc: `L = (q.lines r').mapWires castSucc`, so a gate wire
   is `gate j.castSucc` with `(q.lines r').wires a = gate j`; IH gives `j < r'`, hence
   `j.castSucc < r'.castSucc`.
2. Value: `p.trace i x (gate r) = p.eval i x r = (p.lines r).eval i x (p.eval i x)`
   (`lines_eval`) `= i L.op (trace i x ∘ L.wires)` by definition, for any interpretation `i`.
3. Support: `wireSupport` is trace under `supportInterpretation` (a biUnion over argument
   indices), so `wireSupport (gate r) = univ.biUnion (fun a => wireSupport (L.wires a))`.
4. Case on `L.op`:
   - const b: arity 0, biUnion over empty `Fin 0` is ∅; value is `b` for all x. Left branch.
   - xor: arity 2; `v = L.wires 0`, `v' = L.wires 1`; union over Fin 2 is the binary union;
     value `trace v ^^ trace v'`; isXor = true. Right branch.
   - and: same with isXor = false.
Closed.
