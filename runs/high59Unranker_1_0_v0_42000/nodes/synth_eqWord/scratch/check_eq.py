"""Simulate the planned equality circuit: e_i = (a_i xor b_i) xor true (2 gates),
acc = foldr (e_i && acc) true over i = 0..w-1 (1 AND gate per i). Exhaustive for w <= 4."""
import itertools

def circuit(a, b):
    gates = 0
    e = []
    for ai, bi in zip(a, b):
        d = ai ^ bi; gates += 1
        e.append(d ^ True); gates += 1
    acc = True  # seed: constant wire, 0 gates
    for ei in reversed(e):  # foldr over finRange w
        acc = ei and acc; gates += 1
    return acc, gates

for w in range(0, 5):
    bad = 0
    maxg = 0
    for a in itertools.product([False, True], repeat=w):
        for b in itertools.product([False, True], repeat=w):
            r, g = circuit(a, b)
            maxg = max(maxg, g)
            if r != (a == b):
                bad += 1
    print(f"w={w}: pairs={4**w} mismatches={bad} gates={maxg} budget={3*w}")
