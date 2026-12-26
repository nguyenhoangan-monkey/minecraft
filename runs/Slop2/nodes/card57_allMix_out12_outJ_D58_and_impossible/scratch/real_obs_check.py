#!/usr/bin/env python3
"""Whole-target check on the bit-exact decorationObs(1,1).

Test set T = B0 ++ B1 ++ [2^a, 2^b, 2^a ^ 2^b].  U = digit alpha0 is an ARBITRARY
function of w, so a configuration is realisable on T iff at every test word some
value u of U satisfies both gate equations (w_a = gate1, w_b = gate2).  Gate 0 is
o_{i0} && U.  Gate-1 inputs: o_i, w_m (one representative m >= 5, m != a, b; all
such m agree on T), U, gate0, with the mixing constraint (some input uses obs).
Gate-2 inputs: those plus gate1 (= w_a), with NO mixing constraint (stronger).
"""
import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from obsmodel import decorationObs11, MASK64, bit

def run(a, b, i0s):
    m = next(k for k in range(5, 64) if k not in (a, b))
    T = list(range(32)) + [MASK64 ^ r for r in range(32)] + [1 << a, 1 << b, (1 << a) | (1 << b)]
    OBS = [decorationObs11(w) for w in T]
    N = len(T); FULL = (1 << N) - 1
    fn = lambda f: sum(f(t) << t for t in range(N))
    wa = fn(lambda t: bit(T[t], a)); wb = fn(lambda t: bit(T[t], b)); wm = fn(lambda t: bit(T[t], m))
    o = [fn(lambda t, i=i: bit(OBS[t], i)) for i in range(64)]
    bad = 0
    for i0 in i0s:
        res = []
        for u in (0, FULL):
            g0 = o[i0] & u
            w1 = [('O', i, o[i]) for i in range(64)] + [('M', None, wm), ('A', None, u), ('G0', None, g0)]
            w2 = w1 + [('G1', None, wa)]
            res.append((w1, w2))
        # gate-1 configs
        g1 = {}
        n1 = len(res[0][0])
        for x in range(n1):
            for y in range(x, n1):
                if res[0][0][x][0] not in ('O', 'G0') and res[0][0][y][0] not in ('O', 'G0'):
                    continue
                for X in (0, 1):
                    s = []
                    for k in (0, 1):
                        f, g = res[k][0][x][2], res[k][0][y][2]
                        val = (f ^ g) if X else (f & g)
                        s.append(~(wa ^ val) & FULL)
                    if s[0] | s[1] == FULL:
                        g1[(x, y, X)] = tuple(s)
        n2 = len(res[0][1])
        g2 = {}
        for x in range(n2):
            for y in range(x, n2):
                for X in (0, 1):
                    s = []
                    for k in (0, 1):
                        f, g = res[k][1][x][2], res[k][1][y][2]
                        val = (f ^ g) if X else (f & g)
                        s.append(~(wb ^ val) & FULL)
                    if s[0] | s[1] == FULL:
                        g2[(x, y, X)] = tuple(s)
        for k1, s1 in g1.items():
            for k2, s2 in g2.items():
                if (s1[0] & s2[0]) | (s1[1] & s2[1]) == FULL:
                    bad += 1
                    print('REALISABLE', a, b, i0, k1, k2)
        print(f'a={a} b={b} i0={i0}: gate1 survivors on T={len(g1)}, gate2 survivors (alone)={len(g2)}', flush=True)
    return bad

if __name__ == '__main__':
    total = 0
    for (a, b) in [(5, 6), (63, 5), (40, 33)]:
        total += run(a, b, range(0, 64, 9))
    print('TOTAL REALISABLE', total)
