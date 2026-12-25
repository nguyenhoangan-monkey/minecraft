"""Sanity checks for the regime_card56_impossible blueprint.

1. Toy model of the unified exclusion (`known_pair` case of gate_step_extra_wire):
   seeds w in {0,1}^NB, bits >= LOW are "high". Lower seeds: high bits all 0;
   upper seeds: high bits all 1.  obs is a random map satisfying the two
   pair-pattern properties.  We check exhaustively that no AND/XOR of two
   "known" wires (XOR of high bits avoiding t, optionally XOR one obs bit)
   equals w_t on all seeds.
2. Free-wire AND exclusion: U AND f' = w_t is impossible for obs-using f'.
3. Mixed-radix digitBits (exact Lean definition) support bound and the derived
   "+2 all-ones forcing" on small lists.
4. Pigeonhole: surjective P : Fin N -> C with N <= |C| is injective.
"""
import itertools, random

random.seed(1)
NB, LOW, NO = 7, 3, 4          # 7-bit seeds, bits 3..6 high, 4 obs bits
HIGH = list(range(LOW, NB))
SEEDS = list(range(1 << NB))
bit = lambda w, k: (w >> k) & 1
lower = [w for w in SEEDS if all(bit(w, k) == 0 for k in HIGH)]
upper = [w for w in SEEDS if all(bit(w, k) == 1 for k in HIGH)]


def pair_ok(obs, fam):
    for i in range(NO):
        for j in range(NO):
            if i == j:
                continue
            pats = {(obs[w][i], obs[w][j]) for w in fam}
            if len(pats) < 4:
                return False
    return True


tries = 0
while True:
    tries += 1
    obs = {w: [random.randint(0, 1) for _ in range(NO)] for w in SEEDS}
    if pair_ok(obs, lower) and pair_ok(obs, upper):
        break
print(f"[toy] obs found after {tries} tries")

bad = 0
checked = 0
for t in HIGH:
    others = [k for k in HIGH if k != t]
    known = []
    for r in range(len(others) + 1):
        for A in itertools.combinations(others, r):
            for L in [None] + list(range(NO)):
                f = tuple((sum(bit(w, k) for k in A) + (obs[w][L] if L is not None else 0)) % 2
                          for w in SEEDS)
                known.append(f)
    target = tuple(bit(w, t) for w in SEEDS)
    for f in known:
        for g in known:
            checked += 2
            if tuple(a & b for a, b in zip(f, g)) == target:
                bad += 1
            if tuple(a ^ b for a, b in zip(f, g)) == target:
                bad += 1
print(f"[unified exclusion] checked {checked} (f,f',op) triples, counterexamples = {bad}")

# 2. free AND
bad2 = 0
for t in HIGH:
    for fprime in [tuple(obs[w][i] for w in SEEDS) for i in range(NO)] + \
                  [tuple(bit(w, g) for w in SEEDS) for g in HIGH if g != t]:
        # need some w with fprime(w)=0 and w_t=1
        if not any(fprime[w] == 0 and bit(w, t) == 1 for w in SEEDS):
            bad2 += 1
print(f"[free AND] obs-using f' with no witness: {bad2}")


# 3. mixed radix
def clog2(r):
    c = 0
    while (1 << c) < r:
        c += 1
    return c


def prod(rs):
    p = 1
    for r in rs:
        p *= r
    return p


def digit_bits(rs, g):
    if not rs:
        return []
    r, tail = rs[0], rs[1:]
    tp = prod(tail)
    head = [((g // tp) >> i) & 1 for i in range(clog2(r))]
    return head + digit_bits(tail, g % tp)


bad3 = 0
bad4 = 0
cases = 0
for rs in [[3, 5], [3, 3, 3], [5, 5, 5], [3, 5, 7], [1, 3, 5, 1], [3, 3, 3, 3], [6, 5], [7, 9], [3, 11], [2, 3, 5]]:
    N, D = prod(rs), sum(clog2(r) for r in rs)
    for g in range(N):
        tb = sum(digit_bits(rs, g))
        if not (2 ** tb <= N and (tb >= D or 2 ** tb < N)):
            bad3 += 1
    # +2 forcing: M with N <= 2^(M+2), D >= M+3
    for M in range(D + 1):
        if N <= 2 ** (M + 2) and D >= M + 3:
            for J in itertools.combinations(range(D), M):
                for g in range(N):
                    db = digit_bits(rs, g)
                    if all(db[j] for j in J):
                        cases += 1
                        outside = [e for e in range(D) if e not in J and db[e]]
                        if len(outside) >= 2:
                            bad4 += 1
print(f"[mixed radix] support-bound violations = {bad3}; +2-forcing fibers checked = {cases}, violations = {bad4}")

# 4. pigeonhole: random surjections
bad5 = 0
for _ in range(2000):
    C = random.randint(1, 8)
    N = random.randint(1, C)
    P = [random.randrange(C) for _ in range(N)]
    if len(set(P)) == C and len(set(P)) != N:
        bad5 += 1
print(f"[pigeonhole] surjective-but-not-injective with N <= |C|: {bad5}")
