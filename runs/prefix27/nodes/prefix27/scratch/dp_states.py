# Pair-state DP for the prefix27 blueprint.
# State = (K0, K1): K_g = carry pairs (k_i, k_{i+30}) reachable when k30 = g.
# Paper acceptance: K0 ∪ K1 nonempty.  Exact acceptance: K1 nonempty or some (False, _) in K0.
G = 0x9E3779B97F4A7C15
def bit(v, i): return (v >> i) & 1
P4 = [(0, 0), (0, 1), (1, 0), (1, 1)]

def trans(i, k, xb):
    gl, gh = bit(G, i), bit(G, i + 30)
    em = (xb[0] ^ xb[1], (xb[0] ^ gl ^ k[0]) ^ (xb[1] ^ gh ^ k[1]))
    carry = lambda x, g, c: (x & g) | (x & c) | (g & c)
    nx = (carry(xb[0], gl, k[0]), carry(xb[1], gh, k[1]))
    return em, nx

def step(i, K, aA):
    return frozenset(trans(i, k, xb)[1] for k in K for xb in P4 if trans(i, k, xb)[0] == aA)

def single():
    counts = {frozenset({(0, 0), (0, 1)}): 1}
    sizes = []
    for i in range(27):
        nxt = {}
        for K, c in counts.items():
            for aA in P4:
                K2 = step(i, K, aA)
                nxt[K2] = nxt.get(K2, 0) + c
        counts = nxt
        sizes.append(len(counts))
    return counts, sizes

def pair():
    counts = {(frozenset({(0, 0)}), frozenset({(0, 1)})): 1}
    sizes = []
    for i in range(27):
        nxt = {}
        for (K0, K1), c in counts.items():
            for aA in P4:
                S = (step(i, K0, aA), step(i, K1, aA))
                nxt[S] = nxt.get(S, 0) + c
        counts = nxt
        sizes.append(len(counts))
    return counts, sizes

cs, ss = single()
print("single-state DP: reachable states per level", ss)
print("total 4^27 =", sum(cs.values()) == 4 ** 27)
paper1 = sum(c for K, c in cs.items() if K)
print("paper count (single DP)", paper1, paper1 == 42235816407968)
cp, sp = pair()
print("pair-state DP: reachable states per level", sp)
print("max states", max(sp), "total", sum(cp.values()) == 4 ** 27)
paper2 = sum(c for (K0, K1), c in cp.items() if K0 | K1)
exact = sum(c for (K0, K1), c in cp.items() if K1 or any(t[0] == 0 for t in K0))
print("paper count (pair DP)", paper2, paper2 == 42235816407968)
print("exact count (pair DP)", exact, exact == 32093389114384)
# distinct (gl, gh) classes over i < 27
print("(G_i, G_{i+30}) for i<27:", [(bit(G, i), bit(G, i + 30)) for i in range(27)])
# all states ever reached
allst = set()
counts = {(frozenset({(0, 0)}), frozenset({(0, 1)})): 1}
for i in range(27):
    nxt = {}
    for (K0, K1), c in counts.items():
        allst.add((K0, K1))
        for aA in P4:
            S = (step(i, K0, aA), step(i, K1, aA))
            nxt[S] = nxt.get(S, 0) + c
    counts = nxt
for k in counts: allst.add(k)
print("distinct pair states over all levels:", len(allst))
print("distinct component sets:", len({K for s in allst for K in s}))
