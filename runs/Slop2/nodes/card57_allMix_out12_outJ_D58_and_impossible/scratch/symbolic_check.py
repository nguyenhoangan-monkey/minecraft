#!/usr/bin/env python3
"""Symbolic (obs-independent) check of the three pure lemmas s2, s3, s4.

The only facts about obs used are the DecObsProps11 pair fields: at a B0 point
(BitVec.ofNat 64 r, r < 32) every bit >= 5 of w is 0, at a B1 point
(allOnes ^^^ ofNat r) every bit >= 5 is 1, and pair_xy_B0/B1 give such a point
where two chosen obs bits take prescribed values (01 needs distinct indices).
At 2^a, 2^b, 2^a ^^^ 2^b the high bits are known and every obs bit is unknown.

A case is "refuted at point P" iff for EVERY value of the unknown obs bits and
EVERY value of U(P) the hypotheses fail at P.  Obs indices range over IDX = 0..3
which realises every equality pattern among the (at most 4) symbolic indices;
i0 is fixed to 0 w.l.o.g.
"""
import itertools

IDX = range(4)
I0 = 0
HIGH = ['a', 'b', 'm', 'm2']


def points(xor_labels_needed=True):
    pts = []
    for kind in ('B0', 'B1'):
        for p in IDX:
            for q in IDX:
                for typ in ('11', '00', '01'):
                    if typ == '01' and p == q:
                        continue
                    pts.append((kind, typ, p, q))
    for S in (('a',), ('b',), ('a', 'b')):
        pts.append(('T', S))
    return pts


def assignments(pt):
    """Yield (o, h) for every completion of the unknown bits at pt."""
    if pt[0] == 'T':
        h = {l: (l in pt[1]) for l in HIGH}
        for o in itertools.product([False, True], repeat=len(IDX)):
            yield o, h
    else:
        kind, typ, p, q = pt
        hv = kind == 'B1'
        h = {l: hv for l in HIGH}
        vp, vq = {'11': (True, True), '00': (False, False), '01': (False, True)}[typ]
        for o in itertools.product([False, True], repeat=len(IDX)):
            if o[p] == vp and o[q] == vq:
                yield o, h


def refuted_at(hyp, pt):
    for o, h in assignments(pt):
        for U in (False, True):
            if hyp(o, h, U):
                return False
    return True


def find_refutation(hyp):
    for pt in points():
        if refuted_at(hyp, pt):
            return pt
    return None


def boolBin(X, x, y):
    return (x != y) if X else (x and y)


def wire(cls, o, h, U):
    t = cls[0]
    if t == 'O':
        return o[cls[1]]
    if t == 'M':
        return h[cls[1]]
    if t == 'A':
        return U
    if t == 'G0':
        return o[I0] and U
    raise ValueError(cls)


def check_s2():
    fs = [('O', i) for i in IDX] + [('G0',)]
    gs = [('O', j) for j in IDX] + [('M', 'm2'), ('A',), ('G0',)]
    n = 0
    for f in fs:
        for g in gs:
            for X in (False, True):
                n += 1
                heq = lambda o, h, U, f=f, g=g, X=X: h['a'] == boolBin(X, wire(f, o, h, U), wire(g, o, h, U))
                surv_alpha = X and f[0] == 'O' and g[0] == 'A'
                surv_beta = X and f[0] == 'G0' and g[0] == 'M'
                if surv_alpha or surv_beta:
                    # algebraic implication must hold for all bit values
                    for o in itertools.product([False, True], repeat=len(IDX)):
                        for ha in (False, True):
                            for hm in (False, True):
                                h = {'a': ha, 'b': False, 'm': False, 'm2': hm}
                                for U in (False, True):
                                    if heq(o, h, U):
                                        if surv_alpha:
                                            assert U == (ha != o[f[1]]), (f, g)
                                        else:
                                            assert (o[I0] and U) == (ha != hm), (f, g)
                    print(f"s2 {'XOR' if X else 'AND'} f={f} g={g}: SURVIVOR -> {'alpha' if surv_alpha else 'beta'} (implication verified)")
                else:
                    pt = find_refutation(heq)
                    assert pt is not None, ('s2 unrefuted', f, g, X)
                    print(f"s2 {'XOR' if X else 'AND'} f={f} g={g}: refuted at {pt}")
    return n


def check_s3():
    # hU : U = w_a xor o_{i1}; M class: label 'a' (gate 1 output) or 'm2' (m != b, m != a)
    n = 0
    for i1 in (0, 1):  # i1 = i0 or i1 != i0
        cls = [('O', i) for i in IDX] + [('M', 'a'), ('M', 'm2'), ('A',), ('G0',)]
        for f in cls:
            for g in cls:
                for X in (False, True):
                    n += 1
                    hyp = (lambda o, h, U, f=f, g=g, X=X, i1=i1:
                           U == (h['a'] != o[i1]) and
                           h['b'] == boolBin(X, wire(f, o, h, U), wire(g, o, h, U)))
                    pt = find_refutation(hyp)
                    assert pt is not None, ('s3 unrefuted', i1, f, g, X)
    print(f"s3: all {n} (i1-pattern, f, g, X) cases refuted")
    return n


def check_s4():
    # hbeta : (o_{i0} && U) = w_a xor w_m ; M class labels 'm' or 'm2' (m' != a, b)
    n = 0
    cls = [('O', i) for i in IDX] + [('M', 'm'), ('M', 'm2'), ('M', 'a'), ('A',), ('G0',)]
    for f in cls:
        for g in cls:
            for X in (False, True):
                n += 1
                hyp = (lambda o, h, U, f=f, g=g, X=X:
                       (o[I0] and U) == (h['a'] != h['m']) and
                       h['b'] == boolBin(X, wire(f, o, h, U), wire(g, o, h, U)))
                pt = find_refutation(hyp)
                assert pt is not None, ('s4 unrefuted', f, g, X)
    print(f"s4: all {n} (f, g, X) cases refuted (('M','a') is the gate-1 wire w_a)")
    return n


def negative_controls():
    """The mixing hypothesis of gate 1 is necessary: (M, A) XOR and (A, A) AND survive."""
    for (f, g, X) in ((('M', 'm2'), ('A',), True), (('A',), ('A',), False)):
        heq = lambda o, h, U, f=f, g=g, X=X: h['a'] == boolBin(X, wire(f, o, h, U), wire(g, o, h, U))
        assert find_refutation(heq) is None
        print(f"control: gate-1 pair f={f} g={g} {'XOR' if X else 'AND'} is NOT refutable pointwise (needs mix hypothesis)")
    # s4 needs m != a in the M class: with m' = a the one-A XOR case (M a, A) is just G1
    # and is still refuted; but dropping 'm' >= 5 breaks the B0 argument -- not modelled here.


if __name__ == '__main__':
    check_s2()
    check_s3()
    check_s4()
    negative_controls()
    print('ALL SYMBOLIC CHECKS PASSED')
