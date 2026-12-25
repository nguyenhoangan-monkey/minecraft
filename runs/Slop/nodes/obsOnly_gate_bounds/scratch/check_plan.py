#!/usr/bin/env python3
"""Evidence for the obsOnly_gate_bounds blueprint (Revision 1).

Part A: the DecObsProps fields used by the plan hold for obsTable (the 64 seeds of Slop.lean).
Part B: exhaustive enumeration of every gate form allowed by lemmas s4 (cone <= 1 helper gate)
        and s5 (args among obs bits / w_4 / constants) on the 64 seeds: none equals a
        w_k column for k >= 5, and w_4 appears only for forms that read a const gate.
Part C: exhaustive check of the counting step s7 (final arithmetic).
Part D: brute-force structural audit over all GF(2) programs with <= 3 gates on abstract
        inputs {o0..o3, u0, u1}: every G_obs gate satisfying the s4 smallness hypothesis
        computes a function in the class killed by the E-lemmas (const-free if no G_const
        gate precedes it).
"""
import re, itertools, sys

src = open('/Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Slop.lean').read()
block = src[src.index('def obsTable'):src.index('def dualRows')]
obsTable = [int(h, 16) for h in re.findall(r'0x([0-9a-f]+)#64', block)]
assert len(obsTable) == 64
M64 = (1 << 64) - 1

def seed64(r):
    return r if r < 32 else M64 ^ (r - 32)

def bit(x, i):
    return (x >> i) & 1

# column of obs bit i over the 64 seeds (bit r of the column = bit i of obs(seed64 r))
col = [sum(bit(obsTable[r], i) << r for r in range(64)) for i in range(64)]
ONE = M64
HI = sum(1 << r for r in range(32, 64))
wcol = [sum(bit(seed64(r), k) << r for r in range(64)) for k in range(64)]
for k in range(5, 64):
    assert wcol[k] == HI, k          # seed fact Sd: bit k>=5 of seed64 r is [32 <= r]
W4 = wcol[4]

print("=== Part A: DecObsProps fields used ===")
# low_lt4 / low_eq4 on seeds
for r in range(64):
    for j in range(4):
        assert bit(obsTable[r], j) == bit(seed64(r), j)
    assert bit(obsTable[r], 4) == 1 - bit(seed64(r), 4)
assert W4 == col[4] ^ ONE
print("low_lt4/low_eq4 on seeds: OK")
# not_one_B1_16: for each i some r<16 with obs(allOnes^r)_i = 0  (seed index 32+r)
B1_16 = sum(1 << (32 + r) for r in range(16))
assert all((col[i] & B1_16) != B1_16 for i in range(64))
print("not_one_B1_16: OK (64/64)")
# pair_not_imp_hi / pair_not_imp_w4
assert all(((col[l] ^ HI) & ~col[i] & M64) != 0 for l in range(64) for i in range(64))
assert all(((col[l] ^ W4) & ~col[i] & M64) != 0 for l in range(64) for i in range(64))
print("pair_not_imp_hi, pair_not_imp_w4: OK (4096/4096 each)")
# lin_indep up to mask weight 6 via meet-in-the-middle (stronger than the <= 6 total needed)
from collections import defaultdict
half = defaultdict(list)
for sz in range(0, 4):
    for S in itertools.combinations(range(64), sz):
        v = 0
        for i in S:
            v ^= col[i]
        half[v].append(frozenset(S))
bad = []
for v, lst in half.items():
    # pure mask dependency: two different subsets with equal xor
    for a, b in itertools.combinations(lst, 2):
        if a ^ b:
            bad.append(('mask', sorted(a ^ b)))
    for t in (ONE, HI, ONE ^ HI):
        for b in half.get(v ^ t, []):
            for a in lst:
                bad.append((hex(t), sorted(a ^ b)))
print("lin_indep (mask weight <= 6, any c1/chi): violations =", len(bad))
assert not bad

print("\n=== Part B: gate forms on seeds ===")
AND = lambda a, b: a & b
XOR = lambda a, b: a ^ b
ops = [('xor', XOR), ('and', AND)]
targets_hi = {HI}
# s4: helper s in {const0, const1, o_i op o_j}; r = X op Y, X,Y in {o_l} U {s}
inputs_only = set()
for (_, f) in ops:
    for i in range(64):
        for j in range(64):
            inputs_only.add(f(col[i], col[j]))
assert HI not in inputs_only and W4 not in inputs_only
print("r = o_i op o_j : never w_k (k>=4) [", len(inputs_only), "columns ]")
helpers_const = [0, ONE]
helpers_obs = set()
for (_, f) in ops:
    for i in range(64):
        for j in range(64):
            helpers_obs.add(f(col[i], col[j]))
hits_constfree = 0
for s in helpers_obs:
    for (_, f) in ops:
        if f(s, s) in (HI, W4):
            hits_constfree += 1
        for l in range(64):
            if f(s, col[l]) in (HI, W4):
                hits_constfree += 1
print("const-free 2-gate cones hitting w_4 or w_k(k>=5):", hits_constfree)
assert hits_constfree == 0
hits_hi_const = 0
w4_const_forms = []
for s in helpers_const:
    for (nm, f) in ops:
        if f(s, s) == HI:
            hits_hi_const += 1
        if f(s, s) == W4:
            w4_const_forms.append((nm, 'const', s == ONE, 'self'))
        for l in range(64):
            v = f(s, col[l])
            if v == HI:
                hits_hi_const += 1
            if v == W4:
                w4_const_forms.append((nm, 'const', int(s == ONE), 'o_%d' % l))
print("const-using 2-gate cones hitting w_k(k>=5):", hits_hi_const)
assert hits_hi_const == 0
print("const-using 2-gate cones hitting w_4:", w4_const_forms)
assert w4_const_forms == [('xor', 'const', 1, 'o_4')]
# s5: r2 = X op Y with X,Y in {o_i, const0, const1, W4}
atoms = [col[i] for i in range(64)] + [0, ONE, W4]
hits = sum(1 for (_, f) in ops for a in atoms for b in atoms if f(a, b) == HI)
print("s5 forms (args in obs bits / consts / w_4) hitting w_k(k>=5):", hits)
assert hits == 0

print("\n=== Part C: counting step s7 ===")
count = 0
for nc, no, ng, nm in itertools.product(range(4), repeat=4):
    size = nc + no + ng + nm
    if size > 3:
        continue
    for T in range(0, 65):
        if T > no:
            continue
        for Sobs in range(0, 65):
            if Sobs > 4 + T:
                continue
            for Sg in range(0, 59):
                Sm = 64 - Sobs - Sg
                if Sm < 0 or Sm > nm:
                    continue
                # classification facts (s4/s5 via s7 bookkeeping):
                if nc + no >= 3 and T > 1:
                    continue
                if nc + no <= 2 and T > 0:
                    # every k in T is 4 and nc >= 1  ->  T <= 1, nc >= 1
                    if T > 1 or nc < 1:
                        continue
                count += 1
                ok1a = (Sg == 58 and Sobs == 5 and T == 1 and nc == 1 and no == 1 and ng == 0 and nm == 1 and Sm == 1)
                ok1b = (Sg == 58 and T == 0 and nm >= 2)
                ok2 = (T == 0 and Sobs == 4 and Sg == 57 and Sm == 3 and nm == 3 and nc == 0 and no == 0 and ng == 0)
                assert ok1a or ok1b or ok2, (nc, no, ng, nm, T, Sobs, Sg, Sm)
print("surviving numeric configurations:", count, "- all satisfy the target disjunction")

print("\n=== Part D: structural audit of all <=3-gate programs ===")
NO, NU = 4, 2
NIN = NO + NU
envs = list(itertools.product((0, 1), repeat=NO))
def tt_of_input(i):
    return tuple(e[i] for e in envs) if i < NO else None
def affine_set(max_w, allow_const):
    S = set()
    for w in range(max_w + 1):
        for M in itertools.combinations_with_replacement(range(NO), w):
            for c in ((0, 1) if allow_const else (0,)):
                S.add(tuple((sum(e[i] for i in M) + c) % 2 for e in envs))
    return S
AFF0 = affine_set(3, False)
AFF1 = affine_set(3, True)
def implies_var(t):
    return any(all(e[x] == 1 for e, v in zip(envs, t) if v == 1) for x in range(NO))
ANDXOR = set(tuple((e[x] & e[y]) ^ e[z] for e in envs) for x in range(NO) for y in range(NO) for z in range(NO))
CONSTS = {tuple(0 for _ in envs), tuple(1 for _ in envs)}
def killed_constfree(t):
    return t in AFF0 or implies_var(t) or t in ANDXOR
def killed_const(t):
    return killed_constfree(t) or t in AFF1 or t in CONSTS

def gate_choices(g):
    ch = [('c', 0, None, None), ('c', 1, None, None)]
    wires = [('i', i) for i in range(NIN)] + [('g', j) for j in range(g)]
    for op in ('x', 'a'):
        for a in wires:
            for b in wires:
                ch.append((op, None, a, b))
    return ch

checked = 0
violations = 0
for size in range(1, 4):
    for prog in itertools.product(*[gate_choices(g) for g in range(size)]):
        sup = []
        tts = []
        for (op, c, a, b) in prog:
            if op == 'c':
                sup.append(frozenset()); tts.append(tuple(c for _ in envs))
                continue
            def S(w):
                return frozenset([w[1]]) if w[0] == 'i' else sup[w[1]]
            def T_(w):
                if w[0] == 'i':
                    return tt_of_input(w[1])
                return tts[w[1]]
            sup.append(S(a) | S(b))
            ta, tb = T_(a), T_(b)
            if ta is None or tb is None:
                tts.append(None)
            else:
                f = (lambda x, y: x ^ y) if op == 'x' else (lambda x, y: x & y)
                tts.append(tuple(f(x, y) for x, y in zip(ta, tb)))
        uses_obs = [any(i < NO for i in s) for s in sup]
        uses_guess = [any(i >= NO for i in s) for s in sup]
        Gc = {r for r in range(size) if not uses_obs[r] and not uses_guess[r]}
        Go = {r for r in range(size) if uses_obs[r] and not uses_guess[r]}
        for r in Go:
            small = len([s for s in (Gc | Go) if s < r]) <= 1
            if not small:
                continue
            checked += 1
            t = tts[r]
            assert t is not None
            has_const_below = any(s < r for s in Gc)
            ok = killed_const(t) if has_const_below else killed_constfree(t)
            if not ok:
                violations += 1
                print("VIOLATION", prog, r)
print("G_obs gates satisfying the s4 smallness hypothesis checked:", checked, "violations:", violations)
assert violations == 0
print("\nALL CHECKS PASSED")
