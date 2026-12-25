"""Random model check of wire_class_facts.

Abstraction: inputs 0..(N0+D-1) with "obs" = index < N0 (N0 plays the role of 64,
shrunk to 4), gates 0..size-1 each with an arbitrary support subset of inputs
(the theorem uses nothing about how gate supports are computed), outputs are
wires. Checks all six conjuncts on many random circuits.
"""
import itertools, random

N0 = 4  # stands in for 64

def supp(w, gsupp):
    kind, i = w
    return {i} if kind == 'in' else gsupp[i]

def uses_obs(s): return any(i < N0 for i in s)
def uses_guess(s): return any(i >= N0 for i in s)

def check(D, size, gsupp, outs):
    G = {(a, b): [r for r in range(size) if uses_obs(gsupp[r]) == a and uses_guess(gsupp[r]) == b]
         for a in (0, 1) for b in (0, 1)}
    G = {k: v for k, v in G.items()}
    Gc, Go, Gg, Gm = G[(False, False)], G[(True, False)], G[(False, True)], G[(True, True)]
    S = lambda a, b: [k for k in range(N0) if uses_obs(supp(outs[k], gsupp)) == a and uses_guess(supp(outs[k], gsupp)) == b]
    So, Sg, Sm = S(True, False), S(False, True), S(True, True)
    # 1
    for k in Sm:
        assert outs[k][0] == 'g' and outs[k][1] in Gm
    # 2
    for k in Sg:
        w = outs[k]
        assert (w[0] == 'in' and w[1] >= N0) or (w[0] == 'g' and w[1] in Gg)
    # 3
    for k in So:
        w = outs[k]
        assert (w[0] == 'in' and w[1] < N0) or (w[0] == 'g' and w[1] in Go)
    # 4
    assert len(Gc) + len(Go) + len(Gg) + len(Gm) == size
    # 5
    if all(supp(outs[k], gsupp) for k in range(N0)):
        assert len(So) + len(Sg) + len(Sm) == N0
    # 6
    if len(set(outs)) == N0:
        hidden = [r for r in Gm if ('g', r) not in outs]
        for m in range(len(hidden) + 1):
            for R in itertools.combinations(hidden, m):
                assert len(Sm) + len(R) <= len(Gm)
    return True

random.seed(1)
count = 0
for _ in range(20000):
    D = random.randint(0, 3)
    size = random.randint(0, 4)
    n_in = N0 + D
    gsupp = [set(i for i in range(n_in) if random.random() < 0.3) for _ in range(size)]
    wires = [('in', i) for i in range(n_in)] + [('g', r) for r in range(size)]
    outs = [random.choice(wires) for _ in range(N0)]
    if random.random() < 0.5 and len(wires) >= N0:
        outs = random.sample(wires, N0)  # injective outputs
    check(D, size, gsupp, outs)
    count += 1
print("all", count, "random circuits pass")
