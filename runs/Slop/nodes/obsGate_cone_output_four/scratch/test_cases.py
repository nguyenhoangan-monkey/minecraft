#!/usr/bin/env python3
"""Evidence for the obsGate_cone_output_four blueprint.

Part A (structural, abstract): every GF(2) program with <= 3 gates over 4 obs inputs and
  1 guess input.  For every gate r that is obs-only and satisfies
  hsmall (#{s < r : s const-or-obs-only} <= 1), check the exact disjunction of the
  shape lemma `obsGate_small_cone_shapes`:
    (S-aff) f = XOR_{i in L} o_i  XOR b  with |L| <= 3 and (b = 1 -> some G_const gate s < r)
    (S-and) f <= o_i for some obs input i   (equivalently f = o_i && Y for Y := f)
    (S-ax)  f = (o_i & o_j) ^ o_l
  Also checks the intermediate lemma `obsFree_gate_cases` (every argument of a guess-free
  gate is an obs input or an earlier const/obs-only gate) -- trivially by construction.
Part B (semantic, real table): on the 64 seeds of Minecraft/Slop.lean, the forms killed by
  E1/E2/E3 never equal a column w_k, k >= 4, except E1's allowed exception (k = 4, b = 1).
"""
import itertools, re

# ---------------- Part A ----------------
NO, NG = 4, 1
N = NO + NG
NX = 1 << N
FULL = (1 << NX) - 1

def var_tt(i):
    return sum(1 << x for x in range(NX) if (x >> i) & 1)

VT = [var_tt(i) for i in range(N)]

def affine_tt(L, b):
    t = FULL if b else 0
    for i in L:
        t ^= VT[i]
    return t

AFF = {}
for size in range(0, 4):
    for L in itertools.product(range(NO), repeat=size):
        for b in (0, 1):
            AFF.setdefault(affine_tt(L, b), set()).add(b)
AX = set()
for i, j, l in itertools.product(range(NO), repeat=3):
    AX.add((VT[i] & VT[j]) ^ VT[l])

def ok_shape(f, const_before):
    if f in AFF:
        bs = AFF[f]
        if 0 in bs or const_before:
            return 'aff'
    for i in range(NO):
        if f & ~VT[i] & FULL == 0:
            return 'and'
    if f in AX:
        return 'ax'
    return None

def lines_for(g):
    nw = N + g
    out = [('c', 0), ('c', 1)]
    for a in range(nw):
        for b2 in range(nw):
            out.append(('x', a, b2))
            out.append(('a', a, b2))
    return out

checked = 0
viol = 0
counts = {'aff': 0, 'and': 0, 'ax': 0}
for size in range(1, 4):
    for prog in itertools.product(*[lines_for(g) for g in range(size)]):
        tt = list(VT)
        sup = [frozenset([i]) for i in range(N)]
        for ln in prog:
            if ln[0] == 'c':
                tt.append(FULL if ln[1] else 0)
                sup.append(frozenset())
            else:
                a, b2 = ln[1], ln[2]
                tt.append((tt[a] ^ tt[b2]) if ln[0] == 'x' else (tt[a] & tt[b2]))
                sup.append(sup[a] | sup[b2])
        gs = sup[N:]
        is_obs = lambda s: any(i < NO for i in s)
        is_guess = lambda s: any(i >= NO for i in s)
        cls = ['const' if not is_obs(s) and not is_guess(s) else
               'obs' if is_obs(s) and not is_guess(s) else 'other' for s in gs]
        for r in range(size):
            if cls[r] != 'obs':
                continue
            F = [s for s in range(r) if cls[s] in ('const', 'obs')]
            if len(F) > 1:
                continue
            const_before = any(cls[s] == 'const' for s in range(r))
            checked += 1
            res = ok_shape(tt[N + r], const_before)
            if res is None:
                viol += 1
                print('VIOLATION', prog, r)
            else:
                counts[res] += 1
print(f"Part A: checked {checked} (program, obs gate) pairs with hsmall; violations = {viol}")
print("  first matching shape counts:", counts)
assert viol == 0

# ---------------- Part B ----------------
src = open('/Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Slop.lean').read()
block = src[src.index('def obsTable'):src.index('def dualRows')]
obsTable = [int(h, 16) for h in re.findall(r'0x([0-9a-f]+)#64', block)]
assert len(obsTable) == 64
M64 = (1 << 64) - 1
def seed64(r): return r if r < 32 else M64 ^ (r - 32)
def bit(x, i): return (x >> i) & 1
col = [sum(bit(obsTable[r], i) << r for r in range(64)) for i in range(64)]
wcol = [sum(bit(seed64(r), k) << r for r in range(64)) for k in range(64)]
HI = sum(1 << r for r in range(32, 64))
assert all(wcol[k] == HI for k in range(5, 64))   # (Sd)
W4 = wcol[4]
assert W4 == col[4] ^ M64                           # low_eq4 on seeds
targets = {HI: 'hi', W4: 'w4'}

# E1: affine forms, |L| <= 3 (and <= 4 for the general statement, via meet in the middle)
hits = []
xs = {}
for size in range(0, 3):
    for L in itertools.combinations(range(64), size):
        v = 0
        for i in L: v ^= col[i]
        xs.setdefault(v, []).append(L)
for v1, L1s in xs.items():
    for b in (0, 1):
        for t, name in targets.items():
            need = v1 ^ t ^ (M64 if b else 0)
            if need in xs:
                for L1 in L1s:
                    for L2 in xs[need]:
                        S = set(L1) ^ set(L2)
                        if len(S) <= 4:
                            hits.append((name, b, tuple(sorted(S))))
hits = sorted(set(hits))
print("Part B/E1: affine (|L|<=4, distinct indices after cancellation) hitting w_k, k>=4:", hits)
assert all(name == 'w4' and b == 1 for name, b, _ in hits)

# E2: o_i && Y = w_k impossible: need a seed with w_k = 1 and o_i = 0
assert all((HI & ~col[i] & M64) != 0 and (W4 & ~col[i] & M64) != 0 for i in range(64))
print("Part B/E2: for every i there is a seed with w_k = 1, o_i = 0 (k>=5 and k=4): OK")

# E3: (o_i & o_j) ^ o_l never a target
bad = [(i, j, l) for i in range(64) for j in range(64) for l in range(64)
       if ((col[i] & col[j]) ^ col[l]) in targets]
print("Part B/E3: (o_i&o_j)^o_l hitting w_k, k>=4:", len(bad))
assert not bad
print("ALL CHECKS PASSED")
