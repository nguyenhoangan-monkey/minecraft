"""Toy-model check of gate_step_extra_wire's exclusion argument.

Model: n-bit seeds, "high" bits are >= H (H=3 plays the role of 5), lower seeds
l_r = r (r < 2^H), upper seeds u_r = allOnes ^ r.  obs has m bits, each a random
function of w, conditioned on pair_pattern_lo / pair_pattern_hi for every pair.
A "known" wire is s ^ [o_i] where s is ANY function with s(l_r)=0, s(2^t)=0,
s(u_r)=eps.  We sample s randomly (random off the constrained points) and check
that the exact witness point named in the blueprint refutes hval.
"""
import itertools
import random

n, H, m = 6, 3, 4
N = 1 << n
ALL = N - 1
low = list(range(1 << H))
up = [ALL ^ r for r in low]
bit = lambda w, k: (w >> k) & 1


def gen_obs():
    while True:
        o = [[random.randint(0, 1) for _ in range(N)] for _ in range(m)]
        ok = True
        for i, j in itertools.permutations(range(m), 2):
            for seeds in (low, up):
                pats = {(o[i][w], o[j][w]) for w in seeds}
                if len(pats) < 4:
                    ok = False
        if ok:
            return o


def partner(i):
    return 1 if i == 0 else 0


def rand_s(t):
    eps = random.randint(0, 1)
    s = [random.randint(0, 1) for _ in range(N)]
    for w in low:
        s[w] = 0
    s[1 << t] = 0
    for w in up:
        s[w] = eps
    return s, eps


def find(o, seeds, i, j, bi, bj):
    for w in seeds:
        if o[i][w] == bi and o[j][w] == bj:
            return w
    raise AssertionError


random.seed(1)
fails = 0
cases = 0
for trial in range(30):
    o = gen_obs()
    for t in range(H, n):
        for _ in range(200):
            s, eps = rand_s(t)
            s2, eps2 = rand_s(t)
            lam = random.choice([None] + list(range(m)))
            lam2 = random.choice([None] + list(range(m)))
            f = [s[w] ^ (o[lam][w] if lam is not None else 0) for w in range(N)]
            f2 = [s2[w] ^ (o[lam2][w] if lam2 is not None else 0) for w in range(N)]
            # AND with f known: blueprint witness
            if lam is None:
                w = 1 << t
            else:
                w = find(o, up, lam, partner(lam), eps, eps)
            cases += 1
            if bit(w, t) == (f[w] & f2[w]):
                fails += 1
            # XOR with both known: blueprint witness
            if lam is None and lam2 is None:
                w = 1 << t
            elif lam is not None and lam2 is None:
                w = find(o, low, lam, partner(lam), 1, 1)
            elif lam is None and lam2 is not None:
                w = find(o, low, lam2, partner(lam2), 1, 1)
            elif lam == lam2:
                w = 1 << t
            else:
                w = find(o, low, lam, lam2, 1, 0)
            cases += 1
            if bit(w, t) == (f[w] ^ f2[w]):
                fails += 1
print("cases", cases, "fails", fails)
