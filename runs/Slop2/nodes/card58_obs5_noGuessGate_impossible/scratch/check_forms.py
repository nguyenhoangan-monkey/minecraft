#!/usr/bin/env python3
"""
Completeness check for the structural lemma (s3) of card58_obs5_noGuessGate_impossible.

Symbolic model: 5 observation symbols o0..o4 and 3 guess symbols w0..w2 (independent Boolean
variables).  Enumerate EVERY GF(2) circuit with exactly 3 gates (const0, const1, xor, and), whose
gates read inputs or strictly earlier gates.  Prefixes give all circuits with 1 or 2 gates.
Discard circuits that have a guess-only gate (G_guess must be empty).  For every gate in G_mix
(uses an obs symbol AND a guess symbol) check that its truth table lies in F1 u F2 u F3, the
families produced by the blueprint's structural lemma (Shape5 is the five-shape family of s2).
"""
import itertools

NO, NW = 5, 3
NV = NO + NW
NA = 1 << NV
FULL = (1 << NA) - 1

def var(k):
    t = 0
    for a in range(NA):
        if (a >> k) & 1:
            t |= 1 << a
    return t

O = [var(k) for k in range(NO)]
W = [var(NO + k) for k in range(NW)]
ZERO, ONE = 0, FULL

def bb(x, a, b):
    return (a ^ b) if x else (a & b)

# ---------------- Shape5 ----------------
shape5 = set()
for i, p, q in itertools.product(range(NO), repeat=3):
    for e1, e2, e3, c0 in itertools.product([0, 1], repeat=4):
        t = (O[i] if e1 else 0) ^ (O[p] if e2 else 0) ^ (O[q] if e3 else 0) ^ (FULL if c0 else 0)
        shape5.add(t)
    shape5.add(O[i] & O[p])
    shape5.add(O[i] & (O[p] ^ O[q]))
    shape5.add(O[i] & O[p] & O[q])
    shape5.add((O[p] & O[q]) ^ O[i])

F = set()
# ---------------- F1 ----------------
for Y in shape5:
    for m in range(NW):
        for x in (0, 1):
            F.add(bb(x, Y, W[m]))
n1 = len(F)
# ---------------- F2 ----------------
for xo, p, q in itertools.product((0, 1), range(NO), range(NO)):
    O0 = bb(xo, O[p], O[q])
    for Y1 in [O[i] for i in range(NO)] + [O0]:
        for m1 in range(NW):
            for x1 in (0, 1):
                g = bb(x1, Y1, W[m1])
                for z in O + W + [ZERO, ONE, O0, g]:
                    for x in (0, 1):
                        F.add(bb(x, g, z))
# ---------------- F3 ----------------
for x0, i0, m0 in itertools.product((0, 1), range(NO), range(NW)):
    g0 = bb(x0, O[i0], W[m0])
    ops = O + W + [g0]
    for u1, v1 in itertools.product(ops, repeat=2):
        for x1 in (0, 1):
            g1 = bb(x1, u1, v1)
            for z in ops + [g1]:
                for x in (0, 1):
                    F.add(bb(x, g1, z))
print("family sizes: F1 =", n1, " F1uF2uF3 =", len(F))

OBSMASK = (1 << NO) - 1
GMASK = ((1 << NW) - 1) << NO

def gate_opts(nw):
    opts = [("c", 0), ("c", 1)]
    for a in range(nw):
        for b in range(a, nw):
            opts.append(("x", a, b))
            opts.append(("a", a, b))
    return opts

inputs_tt = O + W
inputs_sup = [1 << k for k in range(NV)]

checked = 0
bad = []
circuits = 0
for g0 in gate_opts(NV):
    for g1 in gate_opts(NV + 1):
        for g2 in gate_opts(NV + 2):
            circuits += 1
            tts = list(inputs_tt)
            sups = list(inputs_sup)
            okG = True
            for gate in (g0, g1, g2):
                if gate[0] == "c":
                    tts.append(FULL if gate[1] else 0)
                    sups.append(0)
                else:
                    a, b = gate[1], gate[2]
                    tts.append(tts[a] ^ tts[b] if gate[0] == "x" else tts[a] & tts[b])
                    s = sups[a] | sups[b]
                    sups.append(s)
                    if (s & GMASK) and not (s & OBSMASK):
                        okG = False
                        break
            if not okG:
                continue
            for r in range(3):
                s = sups[NV + r]
                if (s & GMASK) and (s & OBSMASK):
                    checked += 1
                    if tts[NV + r] not in F:
                        bad.append(((g0, g1, g2), r))
print("circuits enumerated:", circuits, " mixed gates checked:", checked, " NOT covered:", len(bad))
for b_ in bad[:20]:
    print("  uncovered:", b_)
