#!/usr/bin/env python3
"""Evidence for obsGates_three_high_card_le_one (blueprint Revision 1).

Part 1 (semantic, real observation): every GF(2) program with <= 3 gates whose gates are all
constant or obs-only, evaluated on the 64 seeds of Slop.lean, has at most one gate whose column
equals the column of some w_k with k >= 4, *with distinct bits*: on the seeds the column of w_k is
HI for every k >= 5 and W4 for k = 4, so two high outputs need one gate = HI and another gate
in {HI, W4}.  The search is exact (no sampling): gate 0 is const or (o_i op o_j); gate 1 / gate 2
range over const and op of any two earlier wires.

Part 2 (structural, abstract inputs): every program with exactly 3 gates over abstract inputs
{o0,o1,u0} (obs, obs, guess), all gate ops (const 0/1, xor, and of any earlier wires).  Whenever
there are kappa < r1 < r2 with kappa in G_const and r1, r2 in G_obs, check the facts the glue uses:
kappa = 0, r1 = 1, r2 = 2, line 0 is a `const` op, and every gate argument of r2 is 0 or 1.
"""
import re, itertools

src = open('/Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Slop.lean').read()
block = src[src.index('def obsTable'):src.index('def dualRows')]
obsTable = [int(h, 16) for h in re.findall(r'0x([0-9a-f]+)#64', block)]
assert len(obsTable) == 64
M = (1 << 64) - 1
def seed64(r): return r if r < 32 else M ^ (r - 32)
def bit(x, i): return (x >> i) & 1
col = [sum(bit(obsTable[r], i) << r for r in range(64)) for i in range(64)]
wcol = [sum(bit(seed64(r), k) << r for r in range(64)) for k in range(64)]
HI = wcol[5]
assert all(wcol[k] == HI for k in range(5, 64))
W4 = wcol[4]
TARGET = {HI, W4}

print("=== Part 1: real observation, all const/obs-only programs with <= 3 gates ===")
obs = list(dict.fromkeys(col))           # distinct obs columns
consts = [0, M]
def ops(vals):
    out = set(consts)
    for a in vals:
        for b in vals:
            out.add(a ^ b); out.add(a & b)
    return out
# gate 0
g0 = ops(obs)
hits0 = g0 & TARGET
print("gate-0 columns:", len(g0), " hitting HI/W4:", len(hits0))
assert not hits0
# gate 1: pairs not involving c0 are gate-0 forms (never hit); only pairs with c0 matter
hit_pairs = []
for c0 in g0:
    cand = {c0 ^ o for o in obs} | {c0 & o for o in obs} | {0, c0} | set(consts)
    for c1 in cand & TARGET:
        hit_pairs.append((c0, c1))
print("(gate0, gate1) pairs with gate1 hitting:", [(hex(a), 'W4' if b == W4 else 'HI') for a, b in hit_pairs])
assert hit_pairs == [(M, W4)]
# a high pair needs gates 1 and 2 to hit (gate 0 never hits); gate 1 hit forces (c0,c1) = (1, W4)
c0, c1 = M, W4
g2 = ops(obs + [c0, c1])
print("gate-2 columns given (const 1, w4):", len(g2), " equal to HI:", HI in g2, " equal to W4:", W4 in g2)
assert HI not in g2
print("Part 1 OK: no 3-gate const/obs-only program has two high outputs with distinct bits on the seeds")

print("=== Part 2: structural audit over abstract inputs {o0, o1, u0} ===")
NIN = 3                                   # inputs 0,1 obs (<64), input 2 guess (>=64)
def wires(ngates):
    return [('in', i) for i in range(NIN)] + [('g', j) for j in range(ngates)]
def lines_for(r):
    L = [('const', b, ()) for b in (0, 1)]
    for op in ('xor', 'and'):
        for a in wires(r):
            for b in wires(r):
                L.append((op, None, (a, b)))
    return L
checked = 0
for l0 in lines_for(0):
    for l1 in lines_for(1):
        for l2 in lines_for(2):
            prog = [l0, l1, l2]
            sup = []
            for (op, b, args) in prog:
                s = set()
                for (kind, idx) in args:
                    s |= {idx} if kind == 'in' else sup[idx]
                sup.append(s)
            isconst = [len(s) == 0 for s in sup]
            isobs = [len(s) > 0 and 2 not in s for s in sup]
            for kap, r1, r2 in itertools.combinations(range(3), 3):
                if isconst[kap] and isobs[r1] and isobs[r2]:
                    checked += 1
                    assert (kap, r1, r2) == (0, 1, 2)
                    assert prog[0][0] == 'const'
                    for (kind, idx) in prog[2][2]:
                        if kind == 'g':
                            assert idx in (0, 1)
print("configurations checked:", checked, " violations: 0")
print("ALL CHECKS PASSED")
