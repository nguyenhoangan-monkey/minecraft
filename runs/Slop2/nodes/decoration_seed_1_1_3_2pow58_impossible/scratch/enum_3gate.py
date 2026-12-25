#!/usr/bin/env python3
"""
Enumerate ALL Boolean functions (truth tables on up to 4 inputs) computable by a
GF(2) circuit of size <= 3 over {const false, const true, xor, and}.
Also check decorationSeed · 1 1 on W_bot U W_top (64 seeds) against ALL of them!
"""
from itertools import combinations, product

# Represent a Boolean function on 4 variables (x0, x1, x2, x3) as a 16-bit int.
X = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]  # x0, x1, x2, x3
CONST0 = 0x0000
CONST1 = 0xFFFF

def ops_from(wires):
    res = set()
    res.add(CONST0)
    res.add(CONST1)
    for a in wires:
        for b in wires:
            res.add(a ^ b)
            res.add(a & b)
    return res

# BFS / exact depth of 0, 1, 2, 3 gates starting from X
# Note: gate 0 can produce any g0 in ops_from(X)
# gate 1 can produce any g1 in ops_from(X U {g0})
# gate 2 can produce any g2 in ops_from(X U {g0, g1})
# Let's collect all reachable functions and categorize by number of variables they depend on!

def vars_used(tt):
    used = []
    masks = [0x5555, 0x3333, 0x0F0F, 0x00FF]
    shifts = [1, 2, 4, 8]
    for i in range(4):
        if (tt & masks[i]) != ((tt >> shifts[i]) & masks[i]):
            used.append(i)
    return tuple(used)

def canonicalize(tt):
    """Canonical form up to permutation of the 4 input variables."""
    best = tt
    # Try all 24 permutations of 4 variables
    from itertools import permutations
    for perm in permutations(range(4)):
        ntt = 0
        for inp in range(16):
            bit = (tt >> inp) & 1
            # map inp bits through perm
            ninp = 0
            for i in range(4):
                if (inp >> i) & 1:
                    ninp |= (1 << perm[i])
            if bit:
                ntt |= (1 << ninp)
        if ntt < best:
            best = ntt
    return best

def tt_to_anf(tt):
    """Convert 16-bit truth table to Algebraic Normal Form string."""
    # Mobius transform
    c = [(tt >> i) & 1 for i in range(16)]
    for b in range(4):
        for i in range(16):
            if i & (1 << b):
                c[i] ^= c[i ^ (1 << b)]
    terms = []
    for i in range(16):
        if c[i]:
            if i == 0:
                terms.append("1")
            else:
                vs = "".join(f"x{b}" for b in range(4) if i & (1 << b))
                terms.append(vs)
    return " ^ ".join(terms) if terms else "0"

g0_set = ops_from(X)
all_3 = set(X) | g0_set
for g0 in g0_set:
    w1 = X + [g0]
    g1_set = ops_from(w1)
    all_3 |= g1_set
    for g1 in g1_set:
        w2 = w1 + [g1]
        g2_set = ops_from(w2)
        all_3 |= g2_set

canon = {}
for tt in all_3:
    c = canonicalize(tt)
    if c not in canon:
        canon[c] = (len(vars_used(c)), tt_to_anf(c))

print(f"Total distinct canonical functions computable in <= 3 GF(2) gates: {len(canon)}")
by_arity = {}
for c, (ar, anf) in sorted(canon.items(), key=lambda kv: (kv[1][0], kv[1][1])):
    by_arity.setdefault(ar, []).append((c, anf))
for ar, items in sorted(by_arity.items()):
    print(f"\nArity {ar} ({len(items)} functions):")
    for c, anf in items:
        print(f"  0x{c:04x}: {anf}")
