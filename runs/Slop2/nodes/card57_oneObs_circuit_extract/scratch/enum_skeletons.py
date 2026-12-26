"""Exhaustive enumeration of all GF(2) programs with at most 3 gates over abstract
input wires (2 obs inputs O1,O2 and 2 guess inputs G1,G2), mirroring the Cslib
`Program` semantics: gate r is either `const b` (empty support) or a binary
xor/and of two wires, each an input or an earlier gate (k < r).

We filter on the topology hypotheses of `card57_oneObs_circuit_extract` that are
purely about gates: |G_obs| = 1, and |G_mix| >= 2 (which follows from
|S_mix| = 2 <= |G_mix|), with size <= 3; and check every structural claim the
blueprint relies on.
"""
from itertools import product

INPUTS = ["O1", "O2", "G1", "G2"]


def supp_of(wire, gate_supp):
    kind, x = wire
    if kind == "in":
        return {x}
    return gate_supp[x]


def uses_obs(s):
    return any(t.startswith("O") for t in s)


def uses_guess(s):
    return any(t.startswith("G") for t in s)


def gate_options(r):
    wires = [("in", x) for x in INPUTS] + [("gate", k) for k in range(r)]
    opts = [("const", None, None)]
    for op in ("xor", "and"):
        for u in wires:
            for v in wires:
                opts.append((op, u, v))
    return opts


def programs(size):
    def rec(r, acc):
        if r == size:
            yield list(acc)
            return
        for g in gate_options(r):
            acc.append(g)
            yield from rec(r + 1, acc)
            acc.pop()
    yield from rec(0, [])


stats = {"checked": 0, "violations": 0}
for size in range(0, 4):
    for prog in programs(size):
        gs = []
        for (op, u, v) in prog:
            if op == "const":
                gs.append(set())
            else:
                gs.append(supp_of(u, gs) | supp_of(v, gs))
        cls = []
        for s in gs:
            cls.append((uses_obs(s), uses_guess(s)))
        G_obs = [r for r, c in enumerate(cls) if c == (True, False)]
        G_mix = [r for r, c in enumerate(cls) if c == (True, True)]
        G_const = [r for r, c in enumerate(cls) if c == (False, False)]
        G_guess = [r for r, c in enumerate(cls) if c == (False, True)]
        if len(G_obs) != 1 or len(G_mix) < 2:
            continue
        stats["checked"] += 1
        bad = []
        if size != 3 or G_const or G_guess or len(G_mix) != 2:
            bad.append("counts")
        ro = G_obs[0]
        r0, r1 = sorted(G_mix)
        # r_o reads two obs inputs
        op, u, v = prog[ro]
        if op == "const" or not (u[0] == "in" and u[1].startswith("O")
                                 and v[0] == "in" and v[1].startswith("O")):
            bad.append("r_o shape")
        # r0 reads (guess input, obs input or gate r_o) in some order
        op, u, v = prog[r0]

        def is_g(w):
            return w[0] == "in" and w[1].startswith("G")

        def is_y(w):
            return (w[0] == "in" and w[1].startswith("O")) or w == ("gate", ro)
        if op == "const" or not ((is_g(u) and is_y(v)) or (is_g(v) and is_y(u))):
            bad.append("r0 shape")
        # r1 reads wires in {obs input, gate r_o, guess input, gate r0}
        op, u, v = prog[r1]

        def ok1(w):
            return w[0] == "in" or w in (("gate", ro), ("gate", r0))
        if op == "const" or not (ok1(u) and ok1(v)):
            bad.append("r1 shape")
        if bad:
            stats["violations"] += 1
            print("VIOLATION", prog, bad)

print(stats)
