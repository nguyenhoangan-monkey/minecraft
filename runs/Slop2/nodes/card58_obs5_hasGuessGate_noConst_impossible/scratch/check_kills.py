"""Abstract model check of the semantic kill lemmas K2 and K3.

Model: only three kinds of test seeds are ever used.
  * the seed 2^b            : bit b = 1, every zero-on-tests function U is 0, obs bits arbitrary
  * lo seeds ofNat r (r<32) : bit b = 0, every U is 0, obs bits must realise every pair pattern
  * hi seeds allOnes^ofNat r: bit b = 1, U arbitrary, obs bits must realise every pair pattern

An identity  w_b = F(obs w, U w)  is refuted as soon as one of these is impossible:
  (T) no obs assignment at 2^b satisfies it,
  (L) the obs vectors satisfying it at a lo seed miss some pattern (i,j,bi,bj) with i != j,
  (H) the obs vectors satisfying it (for some U values) at a hi seed miss some pattern.
pair_pattern_lo / pair_pattern_hi say every pattern IS realised, so (L)/(H) give a contradiction.
We check that every shape/parameter combination falls under (T), (L) or (H).
"""
from itertools import product

IDX = range(4)   # obs indices used by a formula, small enough to cover every equality pattern
AUX = 4          # an extra index, so single-index formulas still have a partner for pair patterns
ALL = list(range(5))

def boolBin(x, a, b):
    return (a ^ b) if x else (a & b)

def refuted(F, nU):
    """F(o, us) -> bool where o is a dict index->bit, us a tuple of U values."""
    vecs = [dict(zip(ALL, bits)) for bits in product([0, 1], repeat=len(ALL))]
    zeros = (0,) * nU
    # (T)
    if not any(F(o, zeros) == 1 for o in vecs):
        return "T"
    # (L)
    good_lo = [o for o in vecs if F(o, zeros) == 0]
    for i in ALL:
        for j in ALL:
            if i == j:
                continue
            for bi, bj in product([0, 1], repeat=2):
                if not any(o[i] == bi and o[j] == bj for o in good_lo):
                    return "L"
    # (H)
    good_hi = [o for o in vecs if any(F(o, us) == 1 for us in product([0, 1], repeat=nU))]
    for i in ALL:
        for j in ALL:
            if i == j:
                continue
            for bi, bj in product([0, 1], repeat=2):
                if not any(o[i] == bi and o[j] == bj for o in good_hi):
                    return "H"
    return None

fails = []
count = 0
# K1: w_b = boolBin x o_i U
for x, i in product([0, 1], IDX):
    count += 1
    r = refuted(lambda o, us: boolBin(x, o[i], us[0]), 1)
    if r is None:
        fails.append(("K1", x, i))
# K2: w_b = boolBin x (boolBin x' o_p o_q) U
for x, xp, p, q in product([0, 1], [0, 1], IDX, IDX):
    count += 1
    r = refuted(lambda o, us: boolBin(x, boolBin(xp, o[p], o[q]), us[0]), 1)
    if r is None:
        fails.append(("K2", x, xp, p, q))
# K3: w_b = boolBin x1 R0 X, R0 = boolBin x0 o_i0 U0, X in {o_l, U1, R0}
for x0, x1, i0, l in product([0, 1], [0, 1], IDX, IDX):
    R0 = lambda o, us: boolBin(x0, o[i0], us[0])
    shapes = {
        "X=o_l": (lambda o, us: boolBin(x1, R0(o, us), o[l]), 1),
        "X=U1": (lambda o, us: boolBin(x1, R0(o, us), us[1]), 2),
        "X=R0": (lambda o, us: boolBin(x1, R0(o, us), R0(o, us)), 1),
    }
    for name, (F, nU) in shapes.items():
        count += 1
        r = refuted(F, nU)
        if r is None:
            fails.append(("K3", name, x0, x1, i0, l))

# Control: shapes the plan must NOT claim (two obs gates, no guess) should survive the model.
controls = []
for x1, xp, p, q, l in product([0, 1], [0, 1], IDX, IDX, IDX):
    F = lambda o, us: boolBin(x1, boolBin(xp, o[p], o[q]), o[l])
    controls.append(refuted(F, 0))
print("shapes checked:", count)
print("unrefuted K-shapes:", fails)
print("control (P op O) shapes surviving the pair-pattern model:", sum(c is None for c in controls))
