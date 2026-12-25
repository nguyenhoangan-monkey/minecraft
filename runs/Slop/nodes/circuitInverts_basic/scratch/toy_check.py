"""Toy-scale check of circuitInverts_basic.

Model: word width n (instead of 64), obs : {0..2^n-1} -> {0..2^n-1}, radix list rs,
digitWidth = sum clog2 r, digitBits as in Unranker.lean (most significant radix first,
each digit little-endian), inputs = n obs bits ++ digit bits.  Circuits: up to G gates,
each const 0/1, xor or and of two earlier wires.  Outputs: any n wires.
For every inverting circuit we check: outputs injective, supports nonempty,
2^|S_guess| <= prod rs.  We also count how many inverting circuits exist (positive evidence).
"""
import itertools, math, random

def clog2(r):
    return 0 if r <= 1 else (r - 1).bit_length()

def digit_bits(rs, g):
    # digitBits (r :: rs) g = append (bits of g / prod rs, width clog r) (digitBits rs (g mod prod rs))
    out = []
    for idx, r in enumerate(rs):
        rest = math.prod(rs[idx + 1:])
        d = g // rest
        out += [(d >> i) & 1 for i in range(clog2(r))]
        g = g % rest
    return out

def run(n, obs, rs, G, rng=None, sample=None):
    N = math.prod(rs)
    D = sum(clog2(r) for r in rs)
    nin = n + D
    words = list(range(2 ** n))
    # input assignments per (w, g)
    xs = {(w, g): [(obs[w] >> i) & 1 for i in range(n)] + digit_bits(rs, g)
          for w in words for g in range(N)}
    stats = dict(inverting=0, checked=0, max_sguess=0)
    def gate_choices(nwires):
        ch = [('c', 0), ('c', 1)]
        for a in range(nwires):
            for b in range(a, nwires):
                ch.append(('x', a, b)); ch.append(('a', a, b))
        return ch
    progs = [[]]
    for gi in range(G):
        new = []
        for p in progs:
            for ch in gate_choices(nin + len(p)):
                new.append(p + [ch])
        progs += [q for q in new if len(q) == gi + 1]
    for p in progs:
        nw = nin + len(p)
        # supports
        supp = [frozenset([i]) for i in range(nin)]
        for ch in p:
            supp.append(frozenset() if ch[0] == 'c' else supp[ch[1]] | supp[ch[2]])
        # values
        vals = {}
        for key, x in xs.items():
            v = list(x)
            for ch in p:
                if ch[0] == 'c': v.append(ch[1])
                elif ch[0] == 'x': v.append(v[ch[1]] ^ v[ch[2]])
                else: v.append(v[ch[1]] & v[ch[2]])
            vals[key] = v
        out_iter = itertools.product(range(nw), repeat=n)
        for outs in out_iter:
            stats['checked'] += 1
            inv = all(any(all(vals[(w, g)][outs[k]] == ((w >> k) & 1) for k in range(n))
                          for g in range(N)) for w in words)
            if not inv:
                continue
            stats['inverting'] += 1
            assert len(set(outs)) == n, ('not injective', p, outs)
            assert all(len(supp[o]) > 0 for o in outs), ('empty support', p, outs)
            sg = [k for k in range(n)
                  if not any(i < n for i in supp[outs[k]]) and any(i >= n for i in supp[outs[k]])]
            stats['max_sguess'] = max(stats['max_sguess'], len(sg))
            assert 2 ** len(sg) <= N, ('capacity', p, outs, sg, N)
    return stats

if __name__ == '__main__':
    rng = random.Random(1)
    n = 3
    configs = [
        ([8], 'identity', list(range(8))),
        ([8], 'zero', [0] * 8),
        ([3, 3], 'zero', [0] * 8),
        ([5], 'random', [rng.randrange(8) for _ in range(8)]),
        ([2, 4], 'perm', rng.sample(range(8), 8)),
        ([2, 2], 'perm-xor', [w ^ 5 for w in range(8)]),
        ([16], 'zero', [0] * 8),
    ]
    for rs, name, obs in configs:
        st = run(n, obs, rs, G=1)
        print(f"n={n} rs={rs} obs={name}: circuits*outputs checked={st['checked']}, "
              f"inverting={st['inverting']}, max|S_guess|={st['max_sguess']}, N={math.prod(rs)}")
    # two gates, smaller instance
    for rs, name, obs in [([4], 'perm', [3, 0, 2, 1]), ([2, 2], 'zero', [0] * 4), ([3], 'id', [0, 1, 2, 3])]:
        st = run(2, obs, rs, G=2)
        print(f"n=2 rs={rs} obs={name} G=2: checked={st['checked']}, inverting={st['inverting']}, "
              f"max|S_guess|={st['max_sguess']}, N={math.prod(rs)}")
    print("ALL ASSERTIONS PASSED")
