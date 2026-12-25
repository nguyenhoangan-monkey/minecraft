# Prover notes: obsInput_output_lt_four

Idea: single-witness evaluation. Output k copies obs bit i, so for every w and its inverting
guess g, w_k = (obs w)_i.

Proof. Suppose 4 <= k. By not_zero_B0_16 at i' = <i, hi>, pick r < 16 with
(obs (ofNat r))_i = true. Let w = ofNat 64 r, and g with ofFnLE (eval (inputWires (obs w) g)) = w.
Bit k of the left side: eval at k = trace (outputs k) = trace (input i) = inputWires(..) i
= (obs w)_i (since i < 64, Fin.append left part) = true.
Bit k of the right side: (ofNat 64 r)_k = testBit r k = false since r < 16 = 2^4 <= 2^k.
So true = false. Contradiction.
