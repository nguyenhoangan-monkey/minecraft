"""Exhaustive symbolic check of the case table of card58_gate01_table (blueprint s5).

Abstract model.  Positions of w that matter: a, m0 (gate-0 guess wire), and the guess
wires of gate 1, each a position m with m >= 4, m != a; distinct guess wires j may share
the same m (we enumerate all equality patterns).  Obs bits o_i are free Booleans; distinct
obs indices may coincide (enumerated too).

Descriptors: ('none',) = gate 0, ('obs', k) = o_{i_k}, ('guess', k) = U_{j_k} = w_{m_k}.
For every configuration allowed by hobsUse/hguessUse we check that one of the four
closing mechanisms applies:
  TP   : at w = twoPow a (w_a = 1, every other high bit 0), the relation fails for ALL obs values;
  B0   : at w with all high bits 0 (B0[:16]), the relation forces some o_i = 0 for ALL values of
         the other obs bits  ->  contradicts hB0 i;
  AND  : isXor = false and one argument is an obs wire o_i: the relation is literally
         w_a = o_i && Y  (hAnd);
  PAIR : relation is pointwise equivalent to o_i0 ^ o_i1 = w_a ^ w_m0 with i0, i1 obs indices
         (hPair, needs a != m0, both >= 4).
"""
import itertools

def configs():
    descs = [('none',), ('obs', 1), ('obs', 2), ('guess', 1), ('guess', 2)]
    for x0 in (False, True):
        for x1 in (False, True):
            for d in descs:
                for dp in descs:
                    obsUse = d[0] in ('none', 'obs') or dp[0] in ('none', 'obs')
                    guessUse = d[0] in ('none', 'guess') or dp[0] in ('none', 'guess')
                    if not (obsUse and guessUse):
                        continue
                    yield x0, x1, d, dp

def setpartitions(labels):
    """all ways to identify labels (equality patterns)"""
    labels = list(labels)
    if not labels:
        yield {}
        return
    first, rest = labels[0], labels[1:]
    for p in setpartitions(rest):
        classes = sorted(set(p.values()))
        for cls in classes + [max(classes, default=-1) + 1]:
            q = dict(p); q[first] = cls
            yield q

def run():
    stats = {}
    total = 0
    for x0, x1, d, dp in configs():
        # obs labels: 'i0' (gate 0), 'o1', 'o2' ; guess positions: 'm0', 'g1', 'g2'
        for op in setpartitions(['i0', 'o1', 'o2']):
            for gp in setpartitions(['m0', 'g1', 'g2']):
                total += 1
                nobs = max(op.values()) + 1
                npos = max(gp.values()) + 1  # high positions other than a
                def val(desc, o, wa, wm):
                    if desc[0] == 'none':
                        u = wm[gp['m0']]; oi = o[op['i0']]
                        return (oi ^ u) if x0 else (oi & u)
                    if desc[0] == 'obs':
                        return o[op['o%d' % desc[1]]]
                    return wm[gp['g%d' % desc[1]]]
                def rel(o, wa, wm):
                    A, B = val(d, o, wa, wm), val(dp, o, wa, wm)
                    rhs = (A ^ B) if x1 else (A & B)
                    return wa == rhs
                allo = list(itertools.product([0, 1], repeat=nobs))
                allw = list(itertools.product([0, 1], repeat=npos))
                mech = None
                # TP
                if all(not rel(o, 1, (0,) * npos) for o in allo):
                    mech = 'TP'
                # B0
                if mech is None:
                    for k in range(nobs):
                        if all(o[k] == 0 for o in allo if rel(o, 0, (0,) * npos)):
                            mech = 'B0'; break
                # AND
                if mech is None and not x1 and ('obs' in (d[0], dp[0])):
                    mech = 'AND'
                # PAIR
                if mech is None and x0 and x1:
                    obsdesc = [t for t in (d, dp) if t[0] == 'obs']
                    if {d[0], dp[0]} == {'none', 'obs'}:
                        i1 = op['o%d' % obsdesc[0][1]]
                        ok = all(rel(o, wa, wm) == ((o[op['i0']] ^ o[i1]) == (wa ^ wm[gp['m0']]))
                                 for o in allo for wa in (0, 1) for wm in allw)
                        if ok:
                            mech = 'PAIR'
                if mech is None:
                    print('UNCLOSED', x0, x1, d, dp, op, gp)
                    return
                stats[mech] = stats.get(mech, 0) + 1
    print('configurations x equality patterns checked:', total)
    print('closed by mechanism:', stats)

def bitfacts():
    # T1: twoPow 64 a bits ; T2: ofNat 64 r bits >= 4 vanish for r < 16
    ok1 = all(((1 << a) >> k & 1) == (1 if a == k else 0) for a in range(64) for k in range(64))
    ok2 = all((r >> k) & 1 == 0 for r in range(16) for k in range(4, 64))
    print('T1 (twoPow bits) =', ok1, ' T2 (B0[:16] high bits zero) =', ok2)

if __name__ == '__main__':
    run()
    bitfacts()
