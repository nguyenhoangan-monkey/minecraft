# Print the DP tables (state -> count) at a few levels, for the blueprint's evidence section.
import importlib.util, sys
spec = importlib.util.spec_from_file_location("d", __file__.replace("dp_tables.py", "dp_states.py"))
G = 0x9E3779B97F4A7C15
def bit(v, i): return (v >> i) & 1
P4 = [(0, 0), (0, 1), (1, 0), (1, 1)]
def trans(i, k, xb):
    gl, gh = bit(G, i), bit(G, i + 30)
    em = (xb[0] ^ xb[1], (xb[0] ^ gl ^ k[0]) ^ (xb[1] ^ gh ^ k[1]))
    carry = lambda x, g, c: (x & g) | (x & c) | (g & c)
    return em, (carry(xb[0], gl, k[0]), carry(xb[1], gh, k[1]))
def step(i, K, aA):
    return frozenset(trans(i, k, xb)[1] for k in K for xb in P4 if trans(i, k, xb)[0] == aA)
def fmt(K):
    return "{" + ",".join("%d%d" % t for t in sorted(K)) + "}"

print("== single-state DP (carryRun), levels 0..3 and 27 ==")
counts = {frozenset({(0, 0), (0, 1)}): 1}
for i in range(28):
    if i <= 3 or i == 27:
        print(i, sorted((fmt(K), c) for K, c in counts.items()))
    if i == 27: break
    nxt = {}
    for K, c in counts.items():
        for aA in P4:
            K2 = step(i, K, aA); nxt[K2] = nxt.get(K2, 0) + c
    counts = nxt

print("== pair-state DP, levels 0..2 and 27 ==")
counts = {(frozenset({(0, 0)}), frozenset({(0, 1)})): 1}
for i in range(28):
    if i <= 2 or i == 27:
        for (K0, K1), c in sorted(counts.items(), key=lambda e: (fmt(e[0][0]), fmt(e[0][1]))):
            pa = bool(K0 | K1); ex = bool(K1) or any(t[0] == 0 for t in K0)
            print("  lvl", i, fmt(K0), fmt(K1), c, "paper" if pa else "", "exact" if ex else "")
    if i == 27: break
    nxt = {}
    for (K0, K1), c in counts.items():
        for aA in P4:
            S = (step(i, K0, aA), step(i, K1, aA)); nxt[S] = nxt.get(S, 0) + c
    counts = nxt
