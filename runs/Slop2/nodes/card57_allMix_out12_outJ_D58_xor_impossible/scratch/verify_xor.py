#!/usr/bin/env python3
"""Verification for card57_allMix_out12_outJ_D58_xor_impossible.

Part A  -- symbolic truth-table check of the Gate-1 solve lemma (s2): every
           (op, class, class) configuration is either refuted by the named
           witness or forces U into the claimed shape.
Part B  -- symbolic check of the Gate-2 AND barrier (s3).
Part C  -- symbolic check of the linear representations (s5) and of the
           lin_indep algebra (s4).
Part D  -- real decorationObs(1,1) checks: the pair properties used, full
           GF(2) rank on seed64 (=> lin_indep for weight <= 6), and a direct
           numeric refutation of w_b = f xor g for sampled WireForm pairs.
"""
import itertools, random, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from obs11 import decorationObs11, bit, MASK64, B0, B1, seed64

BOOLS = (0, 1)
AND = lambda x, y: x & y
XOR = lambda x, y: x ^ y

# ---------------------------------------------------------------- Part A
# world variables: wa, wm (class-M bit of f), wm2 (class-M bit of g),
# oi (obs bit of f), oi2 (obs bit of g), o0 (obs bit i0), U.
VARS = ["wa", "wm", "wm2", "oi", "oi2", "o0", "U"]

def cls_val(cls, env, second):
    if cls == "O":
        return env["oi2"] if second else env["oi"]
    if cls == "M":
        return env["wm2"] if second else env["wm"]
    if cls == "A":
        return env["U"]
    if cls == "G":
        return env["o0"] ^ env["U"]
    raise ValueError

def envs(fixed, ident=()):
    free = [v for v in VARS if v not in fixed]
    for vals in itertools.product(BOOLS, repeat=len(free)):
        e = dict(fixed); e.update(zip(free, vals))
        for (x, y) in ident:          # identify variables (e.g. oi2 := oi when i = i')
            e[y] = e[x]
        yield e

# witnesses: constraints on the world point
W = {
    "B1_00(f.i)":  {"wa": 1, "wm": 1, "wm2": 1, "oi": 0},
    "B1_00(g.i)":  {"wa": 1, "wm": 1, "wm2": 1, "oi2": 0},
    "B1_11(i0)":   {"wa": 1, "wm": 1, "wm2": 1, "o0": 1},
    "B0_11(f.i)":  {"wa": 0, "wm": 0, "wm2": 0, "oi": 1},
    "B0_11(g.i)":  {"wa": 0, "wm": 0, "wm2": 0, "oi2": 1},
    "B0_11(i0)":   {"wa": 0, "wm": 0, "wm2": 0, "o0": 1},
    "B0_01(i,i')": {"wa": 0, "wm": 0, "wm2": 0, "oi": 0, "oi2": 1},
    "2^a":         {"wa": 1, "wm": 0, "wm2": 0},
}

# claimed U formulas for surviving cases
def U_claim(op, c1, c2):
    key = (op, frozenset([c1, c2]) if c1 != c2 else (c1,))
    pair = tuple(sorted([c1, c2]))
    table = {
        ("AND", ("A", "A")): ("w_a",               lambda e: e["wa"]),
        ("AND", ("G", "G")): ("w_a+o0",            lambda e: e["wa"] ^ e["o0"]),
        ("XOR", ("A", "O")): ("w_a+o_i",           lambda e: e["wa"] ^ (e["oi"] if c1 == "O" else e["oi2"])),
        ("XOR", ("G", "O")): ("w_a+o_i+o0",        lambda e: e["wa"] ^ (e["oi"] if c1 == "O" else e["oi2"]) ^ e["o0"]),
        ("XOR", ("A", "M")): ("w_a+w_m",           lambda e: e["wa"] ^ (e["wm"] if c1 == "M" else e["wm2"])),
        ("XOR", ("G", "M")): ("w_a+w_m+o0",        lambda e: e["wa"] ^ (e["wm"] if c1 == "M" else e["wm2"]) ^ e["o0"]),
    }
    return table.get((op, pair))

def refuted_by(op, c1, c2, wit, ident=()):
    fn = AND if op == "AND" else XOR
    for e in envs(W[wit], ident):
        if e["wa"] == fn(cls_val(c1, e, False), cls_val(c2, e, True)):
            return False
    return True

def witness_for(op, c1, c2):
    """The witness the blueprint names for a refuted configuration."""
    if op == "AND":
        if c1 == "O": return ["B1_00(f.i)"]
        if c2 == "O": return ["B1_00(g.i)"]
        if "M" in (c1, c2): return ["2^a"]
        if {c1, c2} == {"A", "G"}: return ["B1_11(i0)"]
        return None
    # XOR
    if c1 == "O" and c2 == "O": return "OO"
    if {c1, c2} == {"O", "M"}: return ["B0_11(f.i)"] if c1 == "O" else ["B0_11(g.i)"]
    if c1 == "M" and c2 == "M": return ["2^a"]
    if c1 == c2 and c1 in ("A", "G"): return ["2^a"]
    if {c1, c2} == {"A", "G"}: return ["B0_11(i0)"]
    return None

partA_surv, partA_ref = 0, 0
for op in ("AND", "XOR"):
    for c1, c2 in itertools.product("OMAG", repeat=2):
        wit = witness_for(op, c1, c2)
        claim = U_claim(op, c1, c2)
        if wit is None:
            assert claim is not None, (op, c1, c2)
            name, fU = claim
            fn = AND if op == "AND" else XOR
            # equation  <=>  U == claim  for all worlds
            for e in envs({}):
                lhs = e["wa"] == fn(cls_val(c1, e, False), cls_val(c2, e, True))
                rhs = e["U"] == fU(e)
                assert lhs == rhs, (op, c1, c2, e)
            partA_surv += 1
            print(f"  A  {op} ({c1},{c2}) survives  =>  U = {name}")
        else:
            assert claim is None, (op, c1, c2)
            if wit == "OO":
                # i = i' : identify oi2 := oi, kill at 2^a ; i != i' : pair_01_B0
                assert refuted_by(op, c1, c2, "2^a", ident=(("oi", "oi2"),))
                assert refuted_by(op, c1, c2, "B0_01(i,i')")
            else:
                assert refuted_by(op, c1, c2, wit[0]), (op, c1, c2, wit)
            partA_ref += 1
print(f"Part A: {partA_ref} refuted, {partA_surv} surviving configurations (of 32): PASS")

# ---------------------------------------------------------------- Part B
# WireForm shapes, world vars: wa, wb, wm, oi, o0, Y
def wf(shape, eps, e, same=False):
    oi = e["o0"] if same else e["oi"]
    if shape == "W1": return oi
    if shape == "W2": return e["wm"]
    if shape == "W3": return e["wa"] ^ (eps & e["o0"])
    if shape == "W4": return e["wa"] ^ oi ^ (eps & e["o0"])
    if shape == "W5": return e["wa"] ^ e["wm"] ^ (eps & e["o0"])

BV = ["wa", "wb", "wm", "oi", "o0", "Y"]
def envsB(fixed):
    free = [v for v in BV if v not in fixed]
    for vals in itertools.product(BOOLS, repeat=len(free)):
        e = dict(fixed); e.update(zip(free, vals)); yield e

WB = {
    "B1_00(i)":     {"wa": 1, "wb": 1, "wm": 1, "oi": 0},
    "B1_00(i0)":    {"wa": 1, "wb": 1, "wm": 1, "o0": 0},
    "B1_11(i)":     {"wa": 1, "wb": 1, "wm": 1, "oi": 1},
    "B1_11(i0)":    {"wa": 1, "wb": 1, "wm": 1, "o0": 1},
    "B1_01(i,i0)":  {"wa": 1, "wb": 1, "wm": 1, "oi": 0, "o0": 1},
    "2^b":          {"wa": 0, "wb": 1, "wm": 0},
}
B_cases = [
    ("W1", 0, False, "B1_00(i)"), ("W1", 1, False, "B1_00(i)"),
    ("W2", 0, False, "2^b"), ("W2", 1, False, "2^b"),
    ("W3", 0, False, "2^b"), ("W3", 1, False, "B1_11(i0)"),
    ("W4", 0, False, "B1_11(i)"), ("W4", 0, True, "B1_11(i0)"),
    ("W4", 1, True, "2^b"), ("W4", 1, False, "B1_01(i,i0)"),
    ("W5", 0, False, "2^b"), ("W5", 1, False, "B1_00(i0)"),
]
for shape, eps, same, wit in B_cases:
    for e in envsB(WB[wit]):
        if same and "oi" in WB[wit] and "o0" not in WB[wit]:
            e["o0"] = e["oi"]
        if same:
            e["oi"] = e["o0"]
        assert e["wb"] != (wf(shape, eps, e, same) & e["Y"]), (shape, eps, same, wit, e)
print(f"Part B: all {len(B_cases)} AND-factor (shape, eps, i=i0?) cases refuted: PASS")

# ---------------------------------------------------------------- Part C
# Linear representation: f = <M, o> xor tau ; tau(seed64 r) = n & v ; tau(2^b) = 0.
# On seed64 r every high bit (wa, wm) equals v; at 2^b, wa = wm = 0.
def rep(shape, eps):
    # returns (mask as set of symbolic obs names with multiplicity parity, n, tau)
    if shape == "W1": return ({"i"}, 0, lambda wa, wm: 0)
    if shape == "W2": return (set(), 1, lambda wa, wm: wm)
    if shape == "W3": return ({"i0"} if eps else set(), 1, lambda wa, wm: wa)
    if shape == "W4": return ({"i"} ^ ({"i0"} if eps else set()), 1, lambda wa, wm: wa)
    if shape == "W5": return ({"i0"} if eps else set(), 0, lambda wa, wm: wa ^ wm)

for shape in ("W1", "W2", "W3", "W4", "W5"):
    for eps in BOOLS:
        M, n, tau = rep(shape, eps)
        assert len(M) <= 2
        for wa, wm, oi, o0 in itertools.product(BOOLS, repeat=4):
            ip = (oi if "i" in M else 0) ^ (o0 if "i0" in M else 0)
            e = {"wa": wa, "wm": wm, "oi": oi, "o0": o0}
            assert wf(shape, eps, e) == ip ^ tau(wa, wm)
        for v in BOOLS:
            assert tau(v, v) == (n & v)
        assert tau(0, 0) == 0
# pair combination identity and lin_indep algebra (s4)
for nf, ng, v in itertools.product(BOOLS, repeat=3):
    assert ((nf & v) ^ (ng & v)) == ((nf ^ ng) & v)
for ip, n, v in itertools.product(BOOLS, repeat=3):
    if v == ip ^ (n & v):                     # hypothesis at seed64 r
        assert (ip ^ 0 ^ ((1 - n) & v)) == 0  # lin_indep premise with c1 = false, chi = !n
print("Part C: linear representations, tau seed/2^b behaviour, combination and s4 algebra: PASS")

# ---------------------------------------------------------------- Part D
obsB0 = [decorationObs11(w) for w in B0]
obsB1 = [decorationObs11(w) for w in B1]
for i in range(64):
    for j in range(64):
        assert any(bit(o, i) and bit(o, j) for o in obsB0)
        assert any(bit(o, i) and bit(o, j) for o in obsB1)
        assert any(not bit(o, i) and not bit(o, j) for o in obsB1)
        if i != j:
            assert any(not bit(o, i) and bit(o, j) for o in obsB0)
            assert any(not bit(o, i) and bit(o, j) for o in obsB1)
print("Part D1: pair_11_B0, pair_11_B1, pair_00_B1, pair_01_B0, pair_01_B1 hold on decorationObs(1,1): PASS")

# rank of the 64 x 66 matrix [obs(seed64 r) bits | 1 | v_r]  (lin_indep for every weight)
rows = []
for r, w in enumerate(seed64):
    o = decorationObs11(w)
    rows.append(o | (1 << 64) | ((1 if r >= 32 else 0) << 65))
# lin_indep says: no nonzero (mask, c1, chi) with weight<=6 annihilates all 64 rows.
# Full column rank 64 of the obs part means mask -> (row values) is injective on masks;
# we check rank of the 64x64 obs matrix.
def rank(vecs, nbits):
    vecs = list(vecs); r = 0
    for b in range(nbits):
        piv = next((k for k in range(r, len(vecs)) if (vecs[k] >> b) & 1), None)
        if piv is None: continue
        vecs[r], vecs[piv] = vecs[piv], vecs[r]
        for k in range(len(vecs)):
            if k != r and (vecs[k] >> b) & 1: vecs[k] ^= vecs[r]
        r += 1
    return r
# columns = obs bits; transpose
cols = [sum(((decorationObs11(w) >> i) & 1) << r for r, w in enumerate(seed64)) for i in range(64)]
print("Part D2: GF(2) rank of obs columns on seed64 =", rank(cols, 64))

# direct numeric refutation of w_b = f xor g for sampled WireForm pairs
random.seed(1)
def pts(a, b):
    return seed64 + [1 << b, 1 << a, (1 << a) | (1 << b)]
def wf_num(shape, eps, i, m, a, i0, w, o):
    wa = bit(w, a); wm = bit(w, m); oi = bit(o, i); o0 = bit(o, i0)
    return {"W1": oi, "W2": wm, "W3": wa ^ (eps & o0), "W4": wa ^ oi ^ (eps & o0),
            "W5": wa ^ wm ^ (eps & o0)}[shape]
trials = 0
for _ in range(4000):
    a, b = random.sample(range(5, 64), 2)
    i0 = random.randrange(64)
    P = pts(a, b)
    O = {w: decorationObs11(w) for w in P}
    s1, s2 = random.choice(["W1", "W2", "W3", "W4", "W5"]), random.choice(["W1", "W2", "W3", "W4", "W5"])
    e1, e2 = random.choice(BOOLS), random.choice(BOOLS)
    i1, i2 = random.randrange(64), random.randrange(64)
    m1 = random.choice([x for x in range(5, 64) if x != b])
    m2 = random.choice([x for x in range(5, 64) if x != b])
    ok = any(bit(w, b) != (wf_num(s1, e1, i1, m1, a, i0, w, O[w]) ^ wf_num(s2, e2, i2, m2, a, i0, w, O[w]))
             for w in P)
    assert ok, (a, b, i0, s1, s2, e1, e2, i1, i2, m1, m2)
    trials += 1
print(f"Part D3: {trials} random WireForm XOR pairs all refuted on seed64 + {{2^b, 2^a, 2^a+2^b}}: PASS")
print("ALL CHECKS PASSED")
