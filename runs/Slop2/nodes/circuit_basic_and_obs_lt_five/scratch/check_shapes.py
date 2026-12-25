"""Evidence for blueprint circuit_basic_and_obs_lt_five.

Part 1 (semantic, obs-independent): enumerate every 3-step straight-line
program  F0 in GateOver(obs), F1 in GateOver(obs + {F0}),
F2 in GateOver(obs + {F0, F1})  over NV symbolic observation variables and
check
  (a) the blueprint's gate_shapes table   (ShapeA F0, ShapeB F0 F1),
  (b) the blueprint's and-step / xor-step case tables: the clause instance the
      table prescribes really holds pointwise,
  (c) independently, every F2 truth table satisfies ObsShape5 (brute search
      over clause parameters).
Truth tables are NV-bit -> bool functions packed in python ints.

Part 2 (real obs = decorationObs 1 1): sanity check that the DecObsProps11
fields used by the refutation steps hold, and that no ObsShape5 instance
matches w_k (k >= 5) on the 64 seeds seed64 r.
"""
import itertools
import sys

NV = 6
NPTS = 1 << NV
FULL = (1 << NPTS) - 1
X = []
for i in range(NV):
    m = 0
    for pt in range(NPTS):
        if (pt >> i) & 1:
            m |= 1 << pt
    X.append(m)


def tt_const(b):
    return FULL if b else 0


def xorlist(L, b):
    t = tt_const(b)
    for i in L:
        t ^= X[i]
    return t


# ---------------- clause checks (truth-table semantics) -----------------
def zero_on(mask_cond, F):
    """F == 0 wherever mask_cond holds."""
    return F & mask_cond == 0


def eq_on(mask_cond, F, G):
    return (F ^ G) & mask_cond == 0


def clause_holds(cl, F):
    kind = cl[0]
    if kind == 1:
        _, L, b = cl
        return len(L) <= 4 and F == xorlist(L, b)
    if kind == 2:
        _, a = cl
        return zero_on(FULL ^ X[a], F)
    if kind == 3:
        _, a, a2 = cl
        return zero_on(FULL ^ (X[a] ^ X[a2]), F)
    if kind == 4:
        _, a, L, b = cl
        ok_len = len(L) <= 1 or (len(L) == 2 and not b)
        return ok_len and eq_on(FULL ^ X[a], F, xorlist(L, b))
    if kind == 5:
        _, a, a2 = cl
        return zero_on((FULL ^ X[a]) & (FULL ^ X[a2]), F)
    raise ValueError(cl)


# precompute brute-force Shape5 membership sets
AFF4 = set()
for n in range(5):
    for L in itertools.combinations_with_replacement(range(NV), n):
        for b in (0, 1):
            AFF4.add(xorlist(L, b))


def shape5_brute(F):
    """Brute-force ObsShape3 = clause 1 or clause 4 or clause 5."""
    if F in AFF4:
        return True
    for a in range(NV):
        for a2 in range(NV):
            if clause_holds((5, a, a2), F):
                return True
    for a in range(NV):
        cands = [((), 0), ((), 1)] + [((i,), b) for i in range(NV) for b in (0, 1)] + \
                [((i, j), 0) for i in range(NV) for j in range(NV)]
        for L, b in cands:
            if clause_holds((4, a, list(L), b), F):
                return True
    return False


# ---------------- syntax + blueprint tables -----------------------------
# arguments: ('o', i) | ('F0',) | ('F1',)
def ev_arg(arg, f0, f1):
    if arg[0] == 'o':
        return X[arg[1]]
    if arg[0] == 'F0':
        return f0
    return f1


def gates_over(args):
    out = [('const', 0), ('const', 1)]
    for isx in (True, False):
        for u in args:
            for v in args:
                out.append(('bin', isx, u, v))
    return out


def ev_gate(g, f0=None, f1=None):
    if g[0] == 'const':
        return tt_const(g[1])
    _, isx, u, v = g
    a, b = ev_arg(u, f0, f1), ev_arg(v, f0, f1)
    return a ^ b if isx else a & b


def shapeA_of(g):
    """Blueprint s6 part A table."""
    if g[0] == 'const':
        return ('A1', g[1])
    _, isx, u, v = g
    p, q = u[1], v[1]
    return ('A2', p, q) if isx else ('A3', p, q)


def shapeA_holds(sa, F0):
    if sa[0] == 'A1':
        return F0 == tt_const(sa[1])
    if sa[0] == 'A2':
        return F0 == X[sa[1]] ^ X[sa[2]]
    return F0 == X[sa[1]] & X[sa[2]]


def shapeB_of(g):
    """Blueprint s6 part B table."""
    if g[0] == 'const':
        return ('B1', g[1])
    _, isx, u, v = g
    if isx:
        if u[0] == 'o' and v[0] == 'o':
            return ('B2', u[1], v[1])
        if u[0] == 'o':          # o_i ^ F0
            return ('B4', u[1])
        if v[0] == 'o':          # F0 ^ o_j  = o_j ^ F0
            return ('B4', v[1])
        return ('B1', 0)         # F0 ^ F0
    if u[0] == 'o':
        return ('B3', u[1])
    if v[0] == 'o':
        return ('B3', v[1])
    return ('B5',)               # F0 & F0


def shapeB_holds(sb, F0, F1):
    k = sb[0]
    if k == 'B1':
        return F1 == tt_const(sb[1])
    if k == 'B2':
        return F1 == X[sb[1]] ^ X[sb[2]]
    if k == 'B3':
        return zero_on(FULL ^ X[sb[1]], F1)
    if k == 'B4':
        return F1 == X[sb[1]] ^ F0
    return F1 == F0


def shape5_of_A(sa):
    if sa[0] == 'A1':
        return (1, [], sa[1])
    if sa[0] == 'A2':
        return (1, [sa[1], sa[2]], 0)
    return (5, sa[1], sa[1])


def shape5_of_B(sa, sb):
    """Blueprint s7 helper: Shape5 of F1 from ShapeA F0, ShapeB F0 F1."""
    k = sb[0]
    if k == 'B1':
        return (1, [], sb[1])
    if k == 'B2':
        return (1, [sb[1], sb[2]], 0)
    if k == 'B3':
        return (5, sb[1], sb[1])
    if k == 'B4':
        i = sb[1]
        if sa[0] == 'A1':
            return (1, [i], sa[1])
        if sa[0] == 'A2':
            return (1, [i, sa[1], sa[2]], 0)
        return (4, sa[1], [i], 0)
    return shape5_of_A(sa)  # B5


def and_step(sa, sb, u, v):
    """Blueprint s7 table."""
    if u[0] == 'o':
        return (5, u[1], u[1])
    if v[0] == 'o':
        return (5, v[1], v[1])
    if u == v == ('F0',):
        return shape5_of_A(sa)
    if u == v == ('F1',):
        return shape5_of_B(sa, sb)
    # {F0, F1}
    if sa[0] == 'A1':
        if sa[1] == 0:
            return (1, [], 0)
        return shape5_of_B(sa, sb)
    if sa[0] == 'A2':
        return (5, sa[1], sa[2])
    return (5, sa[1], sa[1])


def xor_obs_F0(sa, i):
    if sa[0] == 'A1':
        return (1, [i], sa[1])
    if sa[0] == 'A2':
        return (1, [i, sa[1], sa[2]], 0)
    return (4, sa[1], [i], 0)


def xor_step(sa, sb, u, v):
    """Blueprint s8 table."""
    if u == v and u[0] != 'o':
        return (1, [], 0)
    if u[0] == 'o' and v[0] == 'o':
        return (1, [u[1], v[1]], 0)
    # normalise: put the obs argument first, F0 before F1
    if v[0] == 'o':
        u, v = v, u
    if u[0] != 'o' and u == ('F1',):
        u, v = v, u
    if u[0] == 'o' and v == ('F0',):
        return xor_obs_F0(sa, u[1])
    if u[0] == 'o' and v == ('F1',):
        m = u[1]
        k = sb[0]
        if k == 'B1':
            return (1, [m], sb[1])
        if k == 'B2':
            return (1, [m, sb[1], sb[2]], 0)
        if k == 'B3':
            return (4, sb[1], [m], 0)
        if k == 'B4':
            i = sb[1]
            if sa[0] == 'A1':
                return (1, [m, i], sa[1])
            if sa[0] == 'A2':
                return (1, [m, i, sa[1], sa[2]], 0)
            return (4, sa[1], [m, i], 0)
        return xor_obs_F0(sa, m)  # B5
    # u = F0, v = F1
    assert u == ('F0',) and v == ('F1',), (u, v)
    k = sb[0]
    if k == 'B1':
        b1 = sb[1]
        if sa[0] == 'A1':
            return (1, [], sa[1] ^ b1)
        if sa[0] == 'A2':
            return (1, [sa[1], sa[2]], b1)
        return (4, sa[1], [], b1)
    if k == 'B2':
        i, j = sb[1], sb[2]
        if sa[0] == 'A1':
            return (1, [i, j], sa[1])
        if sa[0] == 'A2':
            return (1, [sa[1], sa[2], i, j], 0)
        return (4, sa[1], [i, j], 0)
    if k == 'B3':
        a = sb[1]
        if sa[0] == 'A1':
            return (4, a, [], sa[1])
        if sa[0] == 'A2':
            return (4, a, [sa[1], sa[2]], 0)
        return (5, a, sa[1])
    if k == 'B4':
        return (1, [sb[1]], 0)
    return (1, [], 0)  # B5


def part1():
    obs_args = [('o', i) for i in range(NV)]
    G0 = gates_over(obs_args)
    G1 = gates_over(obs_args + [('F0',)])
    G2bin = [g for g in gates_over(obs_args + [('F0',), ('F1',)]) if g[0] == 'bin']
    n_prog = 0
    tables = set()
    brute_cache = {}
    counts = {}
    for g0 in G0:
        f0 = ev_gate(g0)
        sa = shapeA_of(g0)
        assert shapeA_holds(sa, f0), (g0, sa)
        for g1 in G1:
            f1 = ev_gate(g1, f0)
            sb = shapeB_of(g1)
            assert shapeB_holds(sb, f0, f1), (g0, g1, sb)
            for g2 in G2bin:
                _, isx, u, v = g2
                f2 = ev_gate(g2, f0, f1)
                cl = xor_step(sa, sb, u, v) if isx else and_step(sa, sb, u, v)
                if not clause_holds(cl, f2):
                    print("TABLE FAILURE", g0, g1, g2, sa, sb, cl)
                    sys.exit(1)
                counts[cl[0]] = counts.get(cl[0], 0) + 1
                n_prog += 1
                tables.add(f2)
    # const final gates: clause 1 with L = []
    for b in (0, 1):
        assert clause_holds((1, [], b), tt_const(b))
        tables.add(tt_const(b))
    bad = [t for t in tables if not shape5_brute(t)]
    print(f"[part1] NV={NV}: |G0|={len(G0)} |G1|={len(G1)} |G2bin|={len(G2bin)}")
    print(f"[part1] binary-final programs checked against blueprint tables: {n_prog}")
    print(f"[part1] clause usage by table: {dict(sorted(counts.items()))}")
    print(f"[part1] distinct F2 truth tables: {len(tables)}; brute-force Shape5 failures: {len(bad)}")
    return len(bad) == 0


# ------------------------- Part 2: real obs ------------------------------
M = (1 << 64) - 1
kSilver = 0x6A09E667F3BCC909
kGolden = 0x9E3779B97F4A7C15
kMix1 = 0xBF58476D1CE4E5B9
kMix2 = 0x94D049BB133111EB


def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & M


def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & M
    x = ((x ^ (x >> 27)) * kMix2) & M
    return x ^ (x >> 31)


def next64(st):
    lo, hi = st
    res = (rotl((lo + hi) & M, 17) + lo) & M
    h = hi ^ lo
    st[0] = rotl(lo, 49) ^ h ^ ((h << 21) & M)
    st[1] = rotl(h, 28)
    return res


def sext32(x):
    return x | (0xFFFFFFFF << 32) if x & 0x80000000 else x


def next_long_j(st):
    hi32 = (next64(st) >> 32) & 0xFFFFFFFF
    lo32 = (next64(st) >> 32) & 0xFFFFFFFF
    return ((sext32(hi32) << 32) & M) + sext32(lo32) & M


def obs(w):
    s = w ^ kSilver
    st = [mix64(s), mix64((s + kGolden) & M)]
    a = next_long_j(st) | 1
    b = next_long_j(st) | 1
    return ((16 * a + 16 * b) & M) ^ w


def seed64(r):
    return r if r < 32 else (M ^ (r - 32))


def bit(x, i):
    return (x >> i) & 1


def part2():
    O = [obs(seed64(r)) for r in range(64)]
    col = [sum(bit(O[r], i) << r for r in range(64)) for i in range(64)]  # col[i] : 64-seed mask
    hi = sum(1 << r for r in range(32, 64))  # w_k on seed64 for every k >= 5
    lo_mask = (1 << 32) - 1
    ALL = (1 << 64) - 1
    ok = True
    # low5
    for r in range(64):
        for j in range(5):
            ok &= bit(O[r], j) == bit(seed64(r), j)
    # w_k on seed64 equals [r >= 32] for k >= 5
    for r in range(64):
        for k in range(5, 64):
            ok &= bit(seed64(r), k) == (1 if r >= 32 else 0)
    # pair_pattern_lo/hi with (false,false), the only instances the refutation uses,
    # plus pair_pattern_lo (true,true) not needed
    for i in range(64):
        for j in range(64):
            if i == j:
                continue
            zlo = ~col[i] & ~col[j] & lo_mask
            zhi = ~col[i] & ~col[j] & (ALL ^ lo_mask)
            ok &= zlo != 0 and zhi != 0
    # pair_not_imp_hi_b and triple_not_imp_hi
    for b in (0, 1):
        for l in range(64):
            lhs = col[l] ^ (ALL if b else 0) ^ hi
            for i in range(64):
                ok &= (lhs & ~col[i] & ALL) != 0
    for c in range(64):
        for d in range(64):
            lhs = col[c] ^ col[d] ^ hi
            for i in range(64):
                ok &= (lhs & ~col[i] & ALL) != 0
    print(f"[part2] DecObsProps11 fields used by s9/s10 hold on decorationObs 1 1: {ok}")
    # Clause 1 via linear algebra: masks m with <m, obs(seed64 r)> ^ b == [r>=32] for all r
    # rows = seeds, solve V m = e ^ b*1 over GF(2)
    rows = [O[r] for r in range(64)]

    def solve(rhs_bits):
        aug = [(rows[r], (rhs_bits >> r) & 1) for r in range(64)]
        piv_cols = []
        rix = 0
        for cc in range(64):
            piv = next((r for r in range(rix, 64) if bit(aug[r][0], cc)), None)
            if piv is None:
                continue
            aug[rix], aug[piv] = aug[piv], aug[rix]
            for r in range(64):
                if r != rix and bit(aug[r][0], cc):
                    aug[r] = (aug[r][0] ^ aug[rix][0], aug[r][1] ^ aug[rix][1])
            piv_cols.append(cc)
            rix += 1
        assert rix == 64, "obs matrix on seed64 not invertible"
        m = 0
        for r, cc in enumerate(piv_cols):
            if aug[r][1]:
                m |= 1 << cc
        return m

    m0 = solve(hi)
    m1 = solve(hi ^ ALL)
    w0, w1 = bin(m0).count("1"), bin(m1).count("1")
    print(f"[part2] unique masks reproducing w_k (k>=5) on seed64: weight {w0} (b=0), {w1} (b=1); need > 4")
    ok &= w0 > 4 and w1 > 4
    # Clauses 2-5 on seed64
    c_ok = True
    for a in range(64):
        c_ok &= (~col[a] & hi & ALL) != 0                      # clause 2
        for a2 in range(64):
            c_ok &= (~(col[a] ^ col[a2]) & hi & ALL) != 0      # clause 3
            c_ok &= (~col[a] & ~col[a2] & hi & ALL) != 0       # clause 5
        cond = ~col[a] & ALL
        cands = [0, ALL] + [col[i] ^ (ALL if b else 0) for i in range(64) for b in (0, 1)]
        for t in cands:
            c_ok &= ((t ^ hi) & cond) != 0                      # clause 4, |L| <= 1
        for i in range(64):
            for j in range(64):
                c_ok &= (((col[i] ^ col[j]) ^ hi) & cond) != 0   # clause 4, |L| = 2, b = 0
    print(f"[part2] clauses 2-5 all fail for w_k (k>=5) on seed64: {c_ok}")
    return ok and c_ok


if __name__ == "__main__":
    r1 = part1()
    r2 = part2()
    print("ALL OK" if (r1 and r2) else "FAILURE")
