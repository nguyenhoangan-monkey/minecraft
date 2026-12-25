# Prover notes: circuitInverts_basic

Idea: "a function reading only certain inputs cannot distinguish situations" (trace_congr) + pigeonhole
(Fintype.card_le_of_surjective). Follows blueprint verbatim.

(OUT) From hinv: for each w there is g with c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k
for all k : Fin 64 (getLsbD of ofFnLE at k < 64).

(1) Injective: outputs k1 = outputs k2. w = twoPow 64 k1, g from OUT. Bit k1 of w is true,
bit k2 is decide(k1 = k2). eval at k is trace at outputs k, so the two evals coincide; hence
k1 = k2.

(2) Nonempty support: suppose support of outputs k is empty. trace_congr with vacuous hypothesis:
the trace at outputs k is the same for every input assignment. With w=0 (bit false) and
w=allOnes (bit true) we get false = true.

(3) Capacity: S = S_guess c. For k ∈ S every support index i has 64 ≤ i, and for such i
inputWires rs o g i = digitBits rs g (i-64) independent of o (inputWires_natAdd).
So eval at k on inputWires rs (obs w) g equals eval on inputWires rs 0 g.
Ψ g := fun k : S => eval (inputWires rs 0 g) k. Surjective: given f, w := ofFnLE (pattern),
g from OUT; Ψ g k = eval(inputWires (obs w) g) k = w.getLsbD k = f k.
card (S → Bool) = 2^|S| ≤ card (Fin rs.prod) = rs.prod.
