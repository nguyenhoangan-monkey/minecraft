#!/usr/bin/env python3
"""
Exhaustive model check of the three semantic children (C1, C2, C3) and of the
lin_indep child (L) of blueprint card58_obsLt5_noGuessGate_impossible (Rev 1).

Model.  A function u64 -> Bool is evaluated on two kinds of test points:
  * the 64 seeds seed64 r (r = 0..63), where obs is known from obsTable11
    (obs(seed64 r) = OBS_TABLE[r]); represented as a 64-bit column mask;
  * the points 2^x for symbolic bit labels x, where w-bits are known exactly
    and obs bit i is known only when i < 5 (low5), else Unknown.
A semantic identity "forall w, L(w) = R(w)" is REFUTED in the model if it fails
on some seed, or at some 2^x where both sides are determined.  Bits >= 5 are
symbolic labels 'H0','H1',... (all behave as [32 <= r] on seeds), low bits are 0..4.
"""
import itertools

OBS_TABLE = [
    0xa7b093feab808800, 0x85f052765e32b1c1, 0xff4313730d9dcc62, 0x736ccb7d7e8c6843,
    0x2e6a36b6793d3444, 0x091f2922fdff7f85, 0xdc7e808089bf2326, 0x4374c503d90300e7,
    0x36b962794f64c488, 0xbe946b917436a709, 0xa0437bb400f8106a, 0x01e793f8011880ab,
    0xc911bc4a6b27370c, 0xc56dd6371458f08d, 0x5e8c79d871d5c9ce, 0x0e407956f71fad4f,
    0x59de1881162451f0, 0xc8f0f26a1f03fe71, 0xfa640f7194df72f2, 0xca11a811d11d6f53,
    0x424e9d2193efe074, 0x3f8008200984dcd5, 0xf2964b94f96d1096, 0x6a848e6b4a16eb97,
    0x75865ae21d468258, 0x5a866b6fe41f3099, 0x86d80a8b1ca8de5a, 0x06b295b2357f131b,
    0xd789af144512dfbc, 0x9899503d364de9bd, 0x8a379409942efade, 0xfe791cea328539bf,
    0x047c8f328c29847f, 0x7c9a31040fd6ef9e, 0xc2d175876a55ff3d, 0x9b481da7e8f78e1c,
    0x465cff9cecc7b0bb, 0x05abec49f791e7da, 0x4f805b8075a0e3d9, 0xb991f682c5371918,
    0x6f5e0941f1ba3337, 0x8a7a0566e34fb376, 0xaa49a43528f8e055, 0x483efee328fcce74,
    0x27bd9e28200d5993, 0x4d64ec363ca0df32, 0x5c8c3796a6f2c871, 0xc02643747a280a70,
    0x748a3353a0d8be8f, 0x1d14c2dd2a858b2e, 0x4329c50e47b906cd, 0x5d3120b7d592cacc,
    0x41e9c91fa9007fab, 0x2c5e65e3a8a51cca, 0xef242f8fe5b3db49, 0xda0f97327e675988,
    0x9e80149f0cc32287, 0xc938f0824f0c84a6, 0xe959d6ac40814c05, 0x2eb31e808e0f8404,
    0x06ab6ce64afa1c23, 0xa62bc97d417672e2, 0xa97ffd06835b10e1, 0xaeb59e2ee1f8a540,
]
ALL = (1 << 64) - 1
HI = ALL ^ ((1 << 32) - 1)
OBS = [sum(((OBS_TABLE[r] >> i) & 1) << r for r in range(64)) for i in range(64)]

def seed64(r):
    return r if r < 32 else ALL ^ (r - 32)

# Sanity: low5 on seeds, and bits >= 5 of seed64 r equal [32 <= r].
for r in range(64):
    s = seed64(r)
    for j in range(5):
        assert (OBS_TABLE[r] >> j) & 1 == (s >> j) & 1, "low5 fails on seeds"
    for k in range(5, 64):
        assert (s >> k) & 1 == (1 if r >= 32 else 0)
print("[PASS] low5 on all 64 seeds; seed bits >= 5 equal [32 <= r].")

# ---- symbolic functions -------------------------------------------------
# A function is (seedmask, used, ev) where used = set of obs indices >= 5 it
# reads and ev(x, asg) evaluates it at the point 2^x given an assignment asg of
# the unknown obs bits (indices >= 5) at that point.
def ob(i):
    if i < 5:
        return (OBS[i], frozenset(), lambda x, asg, i=i: i == x)
    return (OBS[i], frozenset([i]), lambda x, asg, i=i: asg[i])
def bt(k):           # k: int < 5 or label string 'H*'
    if isinstance(k, int):
        return (OBS[k], frozenset(), lambda x, asg, k=k: k == x)
    return (HI, frozenset(), lambda x, asg, k=k: k == x)
def bxor(f, g):
    return (f[0] ^ g[0], f[1] | g[1], lambda x, asg: f[2](x, asg) != g[2](x, asg))
def band(f, g):
    return (f[0] & g[0], f[1] | g[1], lambda x, asg: f[2](x, asg) and g[2](x, asg))
def boolBin(isXor, f, g):
    return bxor(f, g) if isXor else band(f, g)

def refuted(lhs, rhs, points):
    if lhs[0] != rhs[0]:
        return True
    used = sorted(lhs[1] | rhs[1])
    for x in points:
        ok = True   # refuted at 2^x iff lhs != rhs for every assignment of unknown obs bits
        for vals in itertools.product((False, True), repeat=len(used)):
            asg = dict(zip(used, vals))
            if lhs[2](x, asg) == rhs[2](x, asg):
                ok = False
                break
        if ok:
            return True
    return False

# ---- L part 1 (H1): o_i != w_a ^ w_m for a != m --------------------------
cnt = 0
bitsets = [(a, m) for a in list(range(5)) + ['H0'] for m in list(range(5)) + ['H0', 'H1'] if a != m]
for (a, m) in bitsets:
    for i in range(64):
        assert refuted(ob(i), bxor(bt(a), bt(m)), [a, m]), (i, a, m)
        cnt += 1
print(f"[PASS] L.1 (H1) refuted in model: {cnt} cases.")

# ---- L part 2: o_p ^ o_q != w_a ^ w_m, a != m, (a >= 5 or m >= 5) --------
cnt = 0
for (a, m) in [(l, 'H0') for l in range(5)] + [('H0', 'H1')]:
    for p in range(64):
        for q in range(64):
            assert refuted(bxor(ob(p), ob(q)), bxor(bt(a), bt(m)), [a, m]), (p, q, a, m)
            cnt += 1
print(f"[PASS] L.2 refuted in model: {cnt} cases.")
# And the side condition is necessary: both low, {p,q} = {a,m} survives.
assert not refuted(bxor(ob(1), ob(2)), bxor(bt(1), bt(2)), [1, 2])
print("[PASS] L.2 side condition (5 <= a or 5 <= m) is necessary: o_1^o_2 = w_1^w_2 survives.")

# ---- C1: earliest mixed output, 5A ---------------------------------------
cnt = 0
for (a, m) in bitsets:
    pts = [a, m]
    for isXor in (False, True):
        for i in range(64):  # Y = o_i
            Y = ob(i)
            assert refuted(bt(a), boolBin(isXor, bt(m), Y), pts), ("C1-obs", isXor, i, a, m)
            cnt += 1
        if not (a == 'H0' or m in ('H0', 'H1')):
            continue  # side condition 5 <= a or 5 <= m
        for isXp in (False, True):
            for p in range(64):
                for q in range(p, 64):
                    Y = boolBin(isXp, ob(p), ob(q))
                    assert refuted(bt(a), boolBin(isXor, bt(m), Y), pts), ("C1-gate", isXor, isXp, p, q, a, m)
                    cnt += 1
print(f"[PASS] C1 refuted in model: {cnt} cases.")

# ---- C2: gate 1 forcing ---------------------------------------------------
# Sg-elements used: m0, plus at most one more guess bit m' (also try m' = m0).
# Low-bit constraint: at most one element of {a} u Sg is < 5 (that element is u).
survivors = set()
cnt = 0
LOWS = list(range(5))
def configs():
    # (a, m0, mprime) with a != m0, a != mprime, at most one low among distinct values
    labels_a = LOWS + ['H0']
    for a in labels_a:
        for m0 in LOWS + ['H1']:
            if m0 == a: continue
            for mp in LOWS + ['H1', 'H2']:
                if mp == a: continue
                vals = {a, m0, mp}
                if sum(1 for v in vals if isinstance(v, int)) > 1: continue
                yield a, m0, mp
for (a, m0, mp) in configs():
    pts = sorted({a, m0, mp}, key=str)
    for isXor0 in (False, True):
        for i0 in range(64):
            R = boolBin(isXor0, ob(i0), bt(m0))
            # f is the guess-using argument (B_m or R), f' any argument.
            guess_args = [('B', mp, bt(mp)), ('B0', m0, bt(m0)), ('R', None, R)]
            for isXor1 in (False, True):
                for (gk, gp, f) in guess_args:
                    others = [('O', i, ob(i)) for i in range(64)] + guess_args
                    for (ok, op, fp) in others:
                        cnt += 1
                        if not refuted(bt(a), boolBin(isXor1, f, fp), pts):
                            survivors.add((str(a), str(m0), str(mp), isXor0, i0, isXor1, gk, ok, str(op)))
print(f"[INFO] C2 model cases: {cnt}")
bad = [s for s in survivors if not (s[0] in map(str, LOWS) and s[3] is True and str(s[4]) == s[0])]
assert not bad, bad[:10]
print(f"[PASS] C2: every model survivor satisfies a < 5, isXor0 = true, i0 = a. Survivors ({len(survivors)}):")
for s in sorted(survivors)[:12]:
    print("   ", s)

# ---- C3: gate 2 refutation ------------------------------------------------
cnt = 0
for a in LOWS:
    for (b, m0, m) in [('H0', 'H1', 'H2'), ('H0', 'H1', 'H1')]:
        pts = [a, b, m0, m]
        R = bxor(ob(a), bt(m0))
        args = [ob(i) for i in range(64)] + [bt(m), bt(m0), R, bt(a)]
        for isXor2 in (False, True):
            for x in range(len(args)):
                for y in range(x, len(args)):
                    cnt += 1
                    assert refuted(bt(b), boolBin(isXor2, args[x], args[y]), pts), (a, b, isXor2, x, y)
print(f"[PASS] C3 refuted in model: {cnt} cases.")

# ---- Necessity probe for C2's hguess hypothesis ----------------------------
# Without hguess, gate 1 = o_a AND o_a = w_a (a < 5) survives semantically.
assert not refuted(bt(2), band(ob(2), ob(2)), [2])
print("[PASS] C2 hguess is necessary: w_a = o_a & o_a (a < 5) survives without it.")
# Without the at-most-one-low constraint, gate 1 = R ^ o_{m0} with a, m0 < 5 survives
# and m0 < 5 breaks C3's hSg5.
assert not refuted(bt(1), bxor(bxor(ob(1), bt(3)), ob(3)), [1, 3])
print("[PASS] C2 hlow is necessary: a=1, m0=3, gate1 = (o_1 ^ w_3) ^ o_3 = w_1 survives.")
print("ALL CHECKS PASSED")
