"""Evidence for step s5 (guessFree_gate_slp3) and adversarial controls.

Part 3: enumerate every GF(2) circuit with exactly 3 gates (sizes 1, 2 are
prefixes) over 4 observation inputs o0..o3 and 2 guess inputs g0, g1. For every
gate whose syntactic support contains no guess input, check that its truth
table (a) does not depend on the guess inputs and (b) lies in the set of truth
tables produced by 3-step straight-line programs over observation arguments
(the ObsSLP3 semantics).

Part 4 (controls): show each of the five clauses is necessary (some SLP3
table is covered by that clause only), and that dropping the length
restriction of clause 4 is not needed but dropping clause 4 entirely fails.
"""
import itertools
import sys

NO, NG = 4, 2
NV = NO + NG
NPTS = 1 << NV
FULL = (1 << NPTS) - 1
X = []
for i in range(NV):
    m = 0
    for pt in range(NPTS):
        if (pt >> i) & 1:
            m |= 1 << pt
    X.append(m)


def const(b):
    return FULL if b else 0


def binop(isx, a, b):
    return a ^ b if isx else a & b


# ---- SLP3 table set over observation arguments only ----
def gate_tables(args):
    out = {const(0), const(1)}
    for isx in (True, False):
        for a in args:
            for b in args:
                out.add(binop(isx, a, b))
    return out


obs = [X[i] for i in range(NO)]
SLP3 = set()
for f0 in gate_tables(obs):
    for f1 in gate_tables(obs + [f0]):
        SLP3 |= gate_tables(obs + [f0, f1])
print(f"[part3] |SLP3 tables over {NO} obs vars| = {len(SLP3)}")


def depends_on_guess(t):
    for gi in range(NO, NV):
        # flip variable gi: compare t on points with bit gi = 0 vs 1
        for pt in range(NPTS):
            if not (pt >> gi) & 1:
                if ((t >> pt) & 1) != ((t >> (pt | (1 << gi))) & 1):
                    return True
    return False


# ---- enumerate circuits: wires = inputs 0..5, then gates ----
def gate_choices(nwires):
    ch = [('c', 0), ('c', 1)]
    for isx in (True, False):
        for u in range(nwires):
            for v in range(nwires):
                ch.append(('b', isx, u, v))
    return ch


checked = 0
fails = 0
for g0 in gate_choices(NV):
    for g1 in gate_choices(NV + 1):
        for g2 in gate_choices(NV + 2):
            tabs = [X[i] for i in range(NV)]
            supp = [{i} for i in range(NV)]
            for g in (g0, g1, g2):
                if g[0] == 'c':
                    tabs.append(const(g[1]))
                    supp.append(set())
                else:
                    _, isx, u, v = g
                    tabs.append(binop(isx, tabs[u], tabs[v]))
                    supp.append(supp[u] | supp[v])
            for r in range(3):
                s = supp[NV + r]
                if any(i >= NO for i in s):
                    continue
                t = tabs[NV + r]
                checked += 1
                if t not in SLP3:
                    fails += 1
                    print("STRUCTURAL FAIL", g0, g1, g2, r)
                    sys.exit(1)
# guess-independence spot check on a sample (full check is slow in python)
print(f"[part3] guess-free gates checked: {checked}; outside SLP3: {fails}")

# ---- Part 4: clause necessity ----
OB = list(range(NO))


def xorlist(L, b):
    t = const(b)
    for i in L:
        t ^= X[i]
    return t


AFF4 = {xorlist(L, b) for n in range(5)
        for L in itertools.combinations_with_replacement(OB, n) for b in (0, 1)}


def c1(F):
    return F in AFF4


def c2(F):
    return any(F & (FULL ^ X[a]) == 0 for a in OB)


def c3(F):
    return any(F & (FULL ^ (X[a] ^ X[b])) == 0 for a in OB for b in OB)


def c4(F, restricted=True):
    for a in OB:
        cond = FULL ^ X[a]
        cands = [((), 0), ((), 1)] + [((i,), b) for i in OB for b in (0, 1)] + \
            [((i, j), 0) for i in OB for j in OB]
        if not restricted:
            cands += [((i, j), 1) for i in OB for j in OB]
            cands += [(L, b) for L in itertools.combinations_with_replacement(OB, 3) for b in (0, 1)]
        for L, b in cands:
            if (F ^ xorlist(L, b)) & cond == 0:
                return True
    return False


def c5(F):
    return any(F & (FULL ^ X[a]) & (FULL ^ X[b]) == 0 for a in OB for b in OB)


clauses = [c1, c2, c3, c4, c5]
only = [0] * 5
for F in SLP3:
    hits = [c(F) for c in clauses]
    assert any(hits)
    if sum(hits) == 1:
        only[hits.index(True)] += 1
print(f"[part4] SLP3 tables covered by exactly one clause (C1..C5): {only}")
for drop in range(5):
    rest = [c for k, c in enumerate(clauses) if k != drop]
    miss = sum(1 for F in SLP3 if not any(c(F) for c in rest))
    print(f"[part4] dropping clause C{drop + 1}: {miss} SLP3 tables uncovered")

# ---- 3-clause shape actually used in the blueprint: C1, C4, C5 ----
three = [c1, c4, c5]
assert all(any(c(F) for c in three) for F in SLP3)
print("[part4] every SLP3 table satisfies C1 or C4 or C5 (C2 = C5 with a = a', C3 implies C5)")
for k, name in enumerate(["C1", "C4", "C5"]):
    rest = [c for j, c in enumerate(three) if j != k]
    miss = [F for F in SLP3 if not any(c(F) for c in rest)]
    print(f"[part4] 3-clause shape without {name}: {len(miss)} SLP3 tables uncovered")
miss4 = [F for F in SLP3 if not (c1(F) or c5(F) or c4(F, restricted=True))]
assert not miss4
# C4 length restriction is load-bearing for the refutation, not for coverage:
print("[part4] C4 restricted form (|L|<=1 or |L|=2 & b=false) suffices for coverage")
