"""Abstract exhaustive check of the case table in blueprint.md (card57_allMix_out12_inJ_impossible).

Every refutation in the blueprint evaluates the gate equation at ONE test word of one of
the following kinds, using only the information listed:
  B0(r)  : every seed bit t >= 5 is 0; obs bits at the two indices named by the
           pair property are fixed (pair_11_B0 / pair_00_B0 / pair_01_B0); all other
           obs bits are FREE (arbitrary).
  B1(r)  : every seed bit t >= 5 is 1; same for pair_11_B1 / pair_00_B1 / pair_01_B1.
  P_a    : 2^a: seed bit a = 1, every other seed bit 0; ALL obs bits FREE.
  P_b    : 2^b: seed bit b = 1, every other seed bit 0; ALL obs bits FREE.
The check: for each case, the equation is FALSE for EVERY assignment of the free bits
and for every allowed coincidence pattern among the symbolic indices.

Seed-bit symbols: a, b, m0, m (all >= 5; a != b; m0, m not in {a, b}; m = m0 allowed).
Obs-index symbols: i0, i1, i, p, q (any coincidences allowed unless a by_cases guard says otherwise).
"""
import itertools

def bb(x, a_, b_):
    return (a_ ^ b_) if x else (a_ & b_)

SEEDS = ['a', 'b', 'm0', 'm']

def seed_bits(kind):
    if kind[0] == 'B0':
        return {s: 0 for s in SEEDS}
    if kind[0] == 'B1':
        return {s: 1 for s in SEEDS}
    if kind[0] == 'Pa':
        return {'a': 1, 'b': 0, 'm0': 0, 'm': 0}
    if kind[0] == 'Pb':
        return {'a': 0, 'b': 1, 'm0': 0, 'm': 0}
    raise ValueError

def obs_assignments(kind, names, eqclass):
    """Yield dicts name->bit. eqclass maps name -> representative (coincidences).
    kind = (family, pairtype, x, y): pair fixes obs[x]=..., obs[y]=..."""
    reps = sorted(set(eqclass[n] for n in names))
    fixed = {}
    if kind[0] in ('B0', 'B1'):
        _, pt, x, y = kind
        vx, vy = {'11': (1, 1), '00': (0, 0), '01': (0, 1)}[pt]
        rx, ry = eqclass[x], eqclass[y]
        if pt == '01' and rx == ry:
            return None  # pair_01 needs x != y: caller must guard
        if rx == ry and vx != vy:
            return None
        fixed[rx] = vx
        fixed[ry] = vy
    free = [r for r in reps if r not in fixed]
    out = []
    for bits in itertools.product([0, 1], repeat=len(free)):
        d = dict(fixed)
        d.update(zip(free, bits))
        out.append({n: d[eqclass[n]] for n in names})
    return out

def partitions(names):
    names = list(names)
    if not names:
        yield {}
        return
    first, rest = names[0], names[1:]
    for p in partitions(rest):
        # put first in an existing block or new block
        reps = sorted(set(p.values()))
        for r in reps:
            q = dict(p); q[first] = r
            yield q
        q = dict(p); q[first] = first
        yield q

def check(label, names, eq, kind_of, guard=lambda e: True, mvar=True):
    """eq(o, s) -> bool equation (True means equation holds). Must be False always."""
    cnt = 0
    for eqc in partitions(names):
        if not guard(eqc):
            continue
        for m_is_m0 in ([False, True] if mvar else [False]):
            kind = kind_of(eqc)
            s = seed_bits(kind)
            if m_is_m0:
                s['m'] = s['m0']
            assigns = obs_assignments(kind, names, eqc)
            assert assigns is not None, (label, eqc)
            for o in assigns:
                assert not eq(o, s), (label, eqc, o, s)
                cnt += 1
    print(f"PASS {label:55s} ({cnt} assignments)")

# ---------------- Step A: gate 1 = boolBin X1 P V,  w_a = gate 1 ----------------
def g0(X0, o, s):
    return bb(X0, o['i0'], s['m0'])

for X0 in (0, 1):
    # AND, P = O i1
    check(f"A AND P=O i1 (X0={X0})", ['i1', 'i0', 'i'],
          lambda o, s: s['a'] == (o['i1'] & 0) if False else s['a'] == (o['i1'] & o['i']),
          lambda e: ('B1', '00', 'i1', 'i1'))
    # AND, P = G0 ; V arbitrary -> model V by free obs bit 'i' (V value irrelevant)
    if X0 == 0:
        check("A AND P=G0 (X0=0)", ['i0', 'i'],
              lambda o, s: s['a'] == (g0(0, o, s) & o['i']),
              lambda e: ('B1', '00', 'i0', 'i0'))
    else:
        check("A AND P=G0 (X0=1)", ['i0', 'i'],
              lambda o, s: s['a'] == (g0(1, o, s) & o['i']),
              lambda e: ('B1', '11', 'i0', 'i0'))

# XOR cases
check("A XOR (O i1, O i), i1=i", ['i1', 'i'],
      lambda o, s: s['a'] == (o['i1'] ^ o['i']), lambda e: ('Pa',),
      guard=lambda e: e['i1'] == e['i'])
check("A XOR (O i1, O i), i1!=i", ['i1', 'i'],
      lambda o, s: s['a'] == (o['i1'] ^ o['i']), lambda e: ('B0', '01', 'i1', 'i'),
      guard=lambda e: e['i1'] != e['i'])
check("A XOR (O i1, M m)", ['i1'],
      lambda o, s: s['a'] == (o['i1'] ^ s['m']), lambda e: ('B0', '11', 'i1', 'i1'))
for X0 in (0, 1):
    for order in ('OG', 'GO'):
        def eqf(o, s, X0=X0, order=order):
            return s['a'] == ((o['i1'] ^ g0(X0, o, s)) if order == 'OG' else (g0(X0, o, s) ^ o['i1']))
        if X0 == 0:
            check(f"A XOR ({order}) X0=0", ['i1', 'i0'], eqf, lambda e: ('B0', '11', 'i1', 'i1'))
        else:
            check(f"A XOR ({order}) X0=1, i1=i0", ['i1', 'i0'], eqf, lambda e: ('Pa',),
                  guard=lambda e: e['i1'] == e['i0'])
            check(f"A XOR ({order}) X0=1, i1!=i0", ['i1', 'i0'], eqf,
                  lambda e: ('B0', '01', 'i1', 'i0'), guard=lambda e: e['i1'] != e['i0'])
check("A XOR (G0, M m) X0=0", ['i0'], lambda o, s: s['a'] == (g0(0, o, s) ^ s['m']), lambda e: ('Pa',))
check("A XOR (G0, M m) X0=1", ['i0'], lambda o, s: s['a'] == (g0(1, o, s) ^ s['m']),
      lambda e: ('B0', '11', 'i0', 'i0'))
for X0 in (0, 1):
    check(f"A XOR (G0, G0) X0={X0}", ['i0'], lambda o, s, X0=X0: s['a'] == (g0(X0, o, s) ^ g0(X0, o, s)),
          lambda e: ('Pa',))

# ---------------- Step C(i): forcing branch. On B1: digit(alpha1)=0, so w_a = p ----------------
check("C(i) p = o_i1", ['i1'], lambda o, s: o['i1'] == 1, lambda e: ('B1', '00', 'i1', 'i1'))
check("C(i) p = g0, X0=0", ['i0'], lambda o, s: g0(0, o, s) == 1, lambda e: ('B1', '00', 'i0', 'i0'))
check("C(i) p = g0, X0=1", ['i0'], lambda o, s: g0(1, o, s) == 1, lambda e: ('B1', '11', 'i0', 'i0'))

# ---------------- Step C(ii): classification on S_b = B0 u {2^b} ----------------
# verify each wire value restricted to S_b equals the claimed shape, at B0 and at P_b
def on_Sb(kind):
    return seed_bits(kind)
for kind in (('B0', None), ('Pb',)):
    s = on_Sb(kind)
    assert s['a'] == 0 and s['m'] == 0 and s['m0'] == 0
    for X0 in (0, 1):
        for oi0 in (0, 1):
            for oi1 in (0, 1):
                gv = bb(X0, oi0, s['m0'])
                assert gv == (0 if X0 == 0 else oi0)
                # alpha1 = w_a ^ p
                assert (s['a'] ^ oi1) == oi1
                assert (s['a'] ^ gv) == (0 if X0 == 0 else oi0)
print("PASS C(ii) wire classification on S_b (all wires are 0 or o_q)")

# Gate 2: w_b = boolBin X2 x y with x,y in {0, o_p}/{0, o_q}
for X2 in (0, 1):
    check(f"C(ii) G2 (0,0) X2={X2}", ['p'], lambda o, s, X2=X2: s['b'] == bb(X2, 0, 0), lambda e: ('Pb',), mvar=False)
    if X2 == 0:
        check("C(ii) G2 (0,o_q) AND", ['q'], lambda o, s: s['b'] == (0 & o['q']), lambda e: ('Pb',), mvar=False)
        check("C(ii) G2 (o_p,0) AND", ['p'], lambda o, s: s['b'] == (o['p'] & 0), lambda e: ('Pb',), mvar=False)
        check("C(ii) G2 (o_p,o_q) AND", ['p', 'q'], lambda o, s: s['b'] == (o['p'] & o['q']),
              lambda e: ('B0', '11', 'p', 'q'), mvar=False)
    else:
        check("C(ii) G2 (0,o_q) XOR", ['q'], lambda o, s: s['b'] == (0 ^ o['q']),
              lambda e: ('B0', '11', 'q', 'q'), mvar=False)
        check("C(ii) G2 (o_p,0) XOR", ['p'], lambda o, s: s['b'] == (o['p'] ^ 0),
              lambda e: ('B0', '11', 'p', 'p'), mvar=False)
        check("C(ii) G2 (o_p,o_q) XOR p=q", ['p', 'q'], lambda o, s: s['b'] == (o['p'] ^ o['q']),
              lambda e: ('Pb',), guard=lambda e: e['p'] == e['q'], mvar=False)
        check("C(ii) G2 (o_p,o_q) XOR p!=q", ['p', 'q'], lambda o, s: s['b'] == (o['p'] ^ o['q']),
              lambda e: ('B0', '01', 'p', 'q'), guard=lambda e: e['p'] != e['q'], mvar=False)
print("ALL CASES PASS")
