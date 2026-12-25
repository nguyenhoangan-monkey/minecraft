#!/usr/bin/env python3
"""Positive test cases and adversarial falsification checks for card58_guessOnly_zero_on_S_guess."""
import itertools

def eval_circuit(gates, inputs):
    """gates: list of (op, a, b) where op in ('xor', 'and', 'const0', 'const1').
    inputs: list of bools of length n_in.
    Returns trace of length n_in + len(gates)."""
    trace = list(inputs)
    for op, a, b in gates:
        if op == 'xor':
            trace.append(trace[a] ^ trace[b])
        elif op == 'and':
            trace.append(trace[a] and trace[b])
        elif op == 'const0':
            trace.append(False)
        elif op == 'const1':
            trace.append(True)
    return trace

# Positive test 1: D = 2, 1-gate and 2-gate guess-only surjective circuits with G_const = empty
# Inputs: 0, 1 (guess inputs). Gate 2: xor(0, 1). Outputs: [0, 2].
gates_ex1 = [('xor', 0, 1)]
outputs_ex1 = [0, 2]
print("Example 1 (D=2, 1 gate g0 = x0 ^ x1, outputs = [x0, g0]):")
for x in itertools.product([False, True], repeat=2):
    tr = eval_circuit(gates_ex1, x)
    out = tuple(tr[o] for o in outputs_ex1)
    print(f"  x={tuple(int(b) for b in x)} -> trace={tuple(int(b) for b in tr)}, out={tuple(int(b) for b in out)}")
    if out == (False, False):
        assert x == (False, False) and all(not b for b in tr)

# Positive test 2: D = 3, 2-gate nonlinear surjective circuit with G_const = empty
# g0 = x0 & x1, g1 = g0 ^ x2, outputs = [x0, x1, g1]
gates_ex2 = [('and', 0, 1), ('xor', 3, 2)]
outputs_ex2 = [0, 1, 4]
print("\nExample 2 (D=3, 2 gates g0 = x0 & x1, g1 = g0 ^ x2, outputs = [x0, x1, g1]):")
outs2 = set()
for x in itertools.product([False, True], repeat=3):
    tr = eval_circuit(gates_ex2, x)
    out = tuple(tr[o] for o in outputs_ex2)
    outs2.add(out)
    if out == (False, False, False):
        assert x == (False, False, False) and all(not b for b in tr)
print(f"  Image size = {len(outs2)} / 8 (surjective: {len(outs2) == 8}), unique zero preimage verified.")

# Falsification check 1: Drop G_const = empty (allow const1 gate)
# D = 1, g0 = const1, g1 = x0 ^ g0 = !x0, output = [g1]
gates_cf1 = [('const1', 0, 0), ('xor', 0, 1)]
outputs_cf1 = [2]
tr_cf1 = eval_circuit(gates_cf1, [True])
print(f"\nCounterexample when G_const != empty: x=(1,) -> trace={tuple(int(b) for b in tr_cf1)}, out=({int(tr_cf1[2])},)")
assert tr_cf1[2] is False and True in tr_cf1

# Falsification check 2: Drop |S_guess| = D (take |S_guess| = 1 < D = 2)
# D = 2, outputs = [x0], so x=(0, 1) gives out=(0,) with x1=1 != 0.
tr_cf2 = eval_circuit([], [False, True])
print(f"Counterexample when |S_guess| < D: x=(0, 1) -> out=({int(tr_cf2[0])},), x1=1 != 0")
assert tr_cf2[0] is False and tr_cf2[1] is True
print("\nALL CHECKS PASSED.")
