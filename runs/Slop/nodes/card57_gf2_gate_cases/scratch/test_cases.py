"""Mirror of Cslib Program / trace / wireSupport for gf2Sig, used to sanity-check
the statement of card57_gf2_gate_cases on all small programs.

A wire is ('in', i) or ('g', j).  A line is ('const', b, ()) or (op, (w0, w1)) with
op in {'xor','and'}; line number r may only read gates j < r (topological order).
"""
import itertools

def wires(n, r):
    return [('in', i) for i in range(n)] + [('g', j) for j in range(r)]

def lines(n, r):
    out = [('const', False, ()), ('const', True, ())]
    for op in ('xor', 'and'):
        for a in wires(n, r):
            for b in wires(n, r):
                out.append((op, None, (a, b)))
    return out

def programs(n, g):
    if g == 0:
        yield []
        return
    for p in programs(n, g - 1):
        for l in lines(n, g - 1):
            yield p + [l]

def trace(p, x, w):
    vals = []
    for (op, b, ws) in p:
        get = lambda v: x[v[1]] if v[0] == 'in' else vals[v[1]]
        if op == 'const': vals.append(b)
        elif op == 'xor': vals.append(get(ws[0]) ^ get(ws[1]))
        else: vals.append(get(ws[0]) and get(ws[1]))
    return x[w[1]] if w[0] == 'in' else vals[w[1]]

def support(p, w):
    sup = []
    for (op, b, ws) in p:
        s = set()
        for v in ws:
            s |= ({v[1]} if v[0] == 'in' else sup[v[1]])
        sup.append(s)
    return {w[1]} if w[0] == 'in' else sup[w[1]]

def check(n, g):
    cnt = 0
    for p in programs(n, g):
        for r in range(g):
            cnt += 1
            xs = list(itertools.product([False, True], repeat=n))
            vals = [trace(p, x, ('g', r)) for x in xs]
            sr = support(p, ('g', r))
            left = (sr == set()) and len(set(vals)) == 1
            right = False
            # the witness the blueprint picks: v, v' = the line's own argument wires
            op, b, ws = p[r]
            if op != 'const':
                v, v2 = ws
                ok_lt = all(not (u[0] == 'g' and not u[1] < r) for u in (v, v2))
                ok_sup = sr == support(p, v) | support(p, v2)
                ok_val = all(trace(p, x, ('g', r)) ==
                             ((trace(p, x, v) ^ trace(p, x, v2)) if op == 'xor'
                              else (trace(p, x, v) and trace(p, x, v2))) for x in xs)
                right = ok_lt and ok_sup and ok_val
            else:
                assert left, (p, r)
            assert left or right, (p, r)
    return cnt

for n, g in [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (2, 3)]:
    print(n, g, 'gates checked:', check(n, g))
