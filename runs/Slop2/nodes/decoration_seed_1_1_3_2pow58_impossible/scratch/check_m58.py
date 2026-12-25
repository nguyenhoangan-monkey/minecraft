#!/usr/bin/env python3
"""
Test ALL 3-gate GF(2) circuits Phi(obs, w_{>=5}) against:
  1. If Phi(o, 0,...,0) is identically 0 -> killed by w = twoPow j*
  2. If Phi(o, 1,...,1) is identically 1 -> killed by w = allOnes ^ twoPow j*
  3. Otherwise, Phi(o, 0) = 0 on W_bot AND Phi(o, 1) = 1 on W_top!
Let's check ALL non-trivial (Phi_0, Phi_1) pairs that arise from <= 3 GF(2) gates!
"""
from itertools import product, combinations, permutations
from verify_dec import decorationSeed

# Build all 3-gate functions of 4 inputs x0, x1, x2, x3
X = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
CONST0, CONST1 = 0x0000, 0xFFFF

def ops_from(wires):
    res = {CONST0, CONST1}
    for a in wires:
        for b in wires:
            res.add(a ^ b)
            res.add(a & b)
    return res

g0_set = ops_from(X)
all_3 = set(X) | g0_set
for g0 in g0_set:
    w1 = X + [g0]
    g1_set = ops_from(w1)
    all_3 |= g1_set
    for g1 in g1_set:
        w2 = w1 + [g1]
        all_3 |= ops_from(w2)

print(f"Total 4-var truth tables computable in <=3 gates: {len(all_3)}")

# For each tt in all_3, and each subset Y of {0,1,2,3} (representing which inputs are w_{>=5} vars,
# while the remaining inputs X_obs are obs vars):
# Compute tt0 (setting all vars in Y to 0) and tt1 (setting all vars in Y to 1), as functions of X_obs.
def restrict(tt, Y_set, val):
    """Set all variables in Y_set to val (0 or 1); return truth table on remaining vars."""
    obs_vars = [i for i in range(4) if i not in Y_set]
    k = len(obs_vars)
    res = 0
    for inp in range(1 << k):
        full = 0
        for idx, v in enumerate(obs_vars):
            if (inp >> idx) & 1:
                full |= (1 << v)
        if val:
            for v in Y_set:
                full |= (1 << v)
        if (tt >> full) & 1:
            res |= (1 << inp)
    return k, res

def tt_str(k, tt):
    c = [(tt >> i) & 1 for i in range(1 << k)]
    for b in range(k):
        for i in range(1 << k):
            if i & (1 << b):
                c[i] ^= c[i ^ (1 << b)]
    terms = []
    for i in range(1 << k):
        if c[i]:
            terms.append("1" if i == 0 else "".join(f"x{b}" for b in range(k) if i & (1 << b)))
    return " ^ ".join(terms) if terms else "0"

# Collect all pairs (k, tt0, tt1) where tt0 != 0 AND tt1 != (1<<(1<<k))-1
# (i.e. NOT killed by the single-seed twoPow / allOnes^twoPow argument!)
# Wait: also deduplicate up to permutation of the k obs vars and dropping unused obs vars!
def shrink_and_canon_pair(k, tt0, tt1):
    # Find vars actually used by tt0 or tt1
    used = []
    for b in range(k):
        mask = 0
        for i in range(1 << k):
            if not (i & (1 << b)):
                mask |= (1 << i)
        if ((tt0 & mask) != ((tt0 >> (1 << b)) & mask)) or ((tt1 & mask) != ((tt1 >> (1 << b)) & mask)):
            used.append(b)
    m = len(used)
    def project(tt):
        out = 0
        for inp in range(1 << m):
            full = 0
            for idx, b in enumerate(used):
                if (inp >> idx) & 1:
                    full |= (1 << b)
            if (tt >> full) & 1:
                out |= (1 << inp)
        return out
    p0, p1 = project(tt0), project(tt1)
    best = (m, p0, p1)
    for perm in permutations(range(m)):
        q0 = q1 = 0
        for inp in range(1 << m):
            ninp = 0
            for i in range(m):
                if (inp >> i) & 1:
                    ninp |= (1 << perm[i])
            if (p0 >> inp) & 1:
                q0 |= (1 << ninp)
            if (p1 >> inp) & 1:
                q1 |= (1 << ninp)
        cand = (m, q0, q1)
        if cand < best:
            best = cand
    return best

surviving_pairs = {}
for tt in all_3:
    for r in range(0, 5):  # r = number of w_{>=5} vars (0 means obs-pure!)
        for Y in combinations(range(4), r):
            k, tt0 = restrict(tt, set(Y), 0)
            _, tt1 = restrict(tt, set(Y), 1)
            full_mask = (1 << (1 << k)) - 1
            if tt0 == 0 or tt1 == full_mask:
                continue  # KILLED by single seed twoPow or allOnes^twoPow!
            key = shrink_and_canon_pair(k, tt0, tt1)
            if key not in surviving_pairs:
                surviving_pairs[key] = (r, tt_str(key[0], key[1]), tt_str(key[0], key[2]))

print(f"\nSurviving (Phi_0, Phi_1) pairs NOT killed by single-seed 0/1 test: {len(surviving_pairs)}")
for (m, p0, p1), (r, s0, s1) in sorted(surviving_pairs.items()):
    # Check how many patterns on {0,1}^m are FORBIDDEN on W_bot (where p0=1) and on W_top (where p1=0)
    forb_bot = [inp for inp in range(1 << m) if (p0 >> inp) & 1]
    forb_top = [inp for inp in range(1 << m) if not ((p1 >> inp) & 1)]
    print(f"  arity={m} (from r={r} w-vars): Phi0=[{s0}] (forbids {len(forb_bot)}/{1<<m} on W_bot), Phi1=[{s1}] (forbids {len(forb_top)}/{1<<m} on W_top)")
