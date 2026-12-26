"""Numerical evidence for the recovered card-56 proof.

E1  two_pow_card_testBit_le:  2^{#{i<c : bit i of d}} <= d mod 2^c + 1.
E2  digitBits_support_bound on small mixed-radix lists (model of digitBits from
    digitBits_cons_castAdd / digitBits_cons_natAdd: head block = low clog2(r) bits of
    g / prod(tail), tail digits = digits(tail, g mod prod(tail))).
E3  width example rs = [3, 5, 2^54].
E4  Case C seed construction in card56_final_count reproduces every (e1, e2), x in {a, b}.
E5  Toy model of the "known wire" exclusions (andF / xorF) over a random obs table that
    satisfies the pair-pattern fields on lower/upper seeds.
"""
import itertools
import math
import random


def clog2(r):
    return 0 if r <= 1 else (r - 1).bit_length()


def prod(xs):
    p = 1
    for x in xs:
        p *= x
    return p


def digits(rs, g):
    if not rs:
        return []
    r, tail = rs[0], rs[1:]
    P = prod(tail)
    d = g // P
    return [(d >> i) & 1 for i in range(clog2(r))] + digits(tail, g % P)


# E1
bad = 0
for c in range(0, 11):
    for d in range(0, 3000):
        n = sum((d >> i) & 1 for i in range(c))
        if 2 ** n > d % 2 ** c + 1:
            bad += 1
print("E1 violations:", bad)

# E2
bad = 0
checked = 0
for L in range(0, 4):
    for rs in itertools.product(range(1, 10), repeat=L):
        rs = list(rs)
        W = sum(clog2(r) for r in rs)
        for g in range(prod(rs)):
            ds = digits(rs, g)
            assert len(ds) == W
            n = sum(ds)
            checked += 1
            ok1 = 2 ** n <= prod(rs)
            ok2 = (not n < W) or 2 ** n < prod(rs)
            if not (ok1 and ok2):
                bad += 1
print("E2 checked", checked, "violations", bad)

# E3
rs = [3, 5, 2 ** 54]
print("E3 width", sum(clog2(r) for r in rs), "prod < 2^58:", prod(rs) < 2 ** 58,
      "prod/2^54 =", prod(rs) // 2 ** 54)

# E4: w_a = 0, w_b = e1, w_e = (e2 xor e1 if x = b else e2); alpha1 = w_b ^ w_a, alpha2 = w_e ^ w_x
bad = 0
for x in ["a", "b"]:
    for e1 in (0, 1):
        for e2 in (0, 1):
            wa, wb = 0, e1
            we = (e2 ^ e1) if x == "b" else e2
            wx = wa if x == "a" else wb
            if (wb ^ wa, we ^ wx) != (e1, e2):
                bad += 1
print("E4 violations:", bad)

# E5: toy model.  Seeds: 32 lower, 32 upper, plus 2^t.  Bits >= 5: lower 0, upper 1,
# 2^t has only bit t.  obs bits: random table, rejected unless the pair-pattern fields hold
# on lower and upper seeds for the sampled index set.  Known wire = s or s ^ o_i with s
# zero on lower, zero at 2^t, constant on upper (s ranges over all such functions on the
# 65 points).  Claim: no AND(known, arbitrary) and no XOR(known, known) equals w_t.
random.seed(1)
NOBS = 4
pts = [("lo", r) for r in range(32)] + [("hi", r) for r in range(32)] + [("tp", 0)]


def wt(p):
    return 0 if p[0] == "lo" else 1


def pair_ok(tab, kind):
    rows = [tab[(kind, r)] for r in range(32)]
    for i in range(NOBS):
        for j in range(NOBS):
            pats = {(row[i], row[j]) for row in rows}
            need = {(0, 0), (1, 1)} | ({(0, 1), (1, 0)} if i != j else set())
            if not need <= pats:
                return False
    return True


def rand_s():
    eps = random.randint(0, 1)
    return {p: (0 if p[0] in ("lo", "tp") else eps) for p in pts}


trials = 0
bad = 0
while trials < 4000:
    tab = {p: [random.randint(0, 1) for _ in range(NOBS)] for p in pts}
    if not (pair_ok(tab, "lo") and pair_ok(tab, "hi")):
        continue
    trials += 1

    def known():
        s = rand_s()
        i = random.randint(-1, NOBS - 1)
        return {p: s[p] ^ (tab[p][i] if i >= 0 else 0) for p in pts}

    h, h2 = known(), known()
    arb = {p: random.randint(0, 1) for p in pts}
    # make the arbitrary partner as favourable as possible: equal to w_t
    arb_best = {p: wt(p) for p in pts}
    if all((h[p] & arb_best[p]) == wt(p) for p in pts):
        bad += 1
    if all((h[p] ^ h2[p]) == wt(p) for p in pts):
        bad += 1
print("E5 trials", trials, "counterexamples", bad)
