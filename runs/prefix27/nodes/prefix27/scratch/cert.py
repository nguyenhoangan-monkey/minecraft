# Linear certificate for ExampleLowBitsPinned.
# z = (d, D) in GF(2)^128 (bit j<64 is d_j, bit 64+j is D_j).
# Phi'(z) = observe(J d, J D) = (lo' & loMask, hi' & hiMask), lo', hi' from one xoroshiro step.
# Goal: find v in GF(2)^20 (low 10 bits of d, low 10 bits of D), a free coordinate f with v_f = 1,
# and for each other low coordinate p a pair of masks (Wlo_p, Whi_p) (subsets of loMask/hiMask)
# such that   z_p XOR (v_p AND z_f)  =  parity(Wlo_p & Phi'(z).lo) XOR parity(Whi_p & Phi'(z).hi)
# for every z.  Both sides are GF(2)-linear in z, so checking the 128 unit vectors suffices.
import random
MASK = (1 << 64) - 1
LO_MASK, HI_MASK = 0x07FD000003FE0001, 0xFEBFE03FFC7FD01F
def rotl(x, r): return ((x << r) | (x >> (64 - r))) & MASK
def J(z): return z ^ (z >> 31)
def T(lo, hi):
    h = hi ^ lo
    return (rotl(lo, 49) ^ h ^ ((h << 21) & MASK), rotl(h, 28))
def phi(d, D):
    lo, hi = T(J(d), J(D))
    return lo & LO_MASK, hi & HI_MASK
def par(x): return bin(x).count("1") & 1

# Observed output coordinates: ('lo', j) for j in loMask, ('hi', j) for j in hiMask.
obs = [('lo', j) for j in range(64) if LO_MASK >> j & 1] + [('hi', j) for j in range(64) if HI_MASK >> j & 1]
# Row r of Q as a 128-bit integer over inputs.
def unit(k): return (1 << k, 0) if k < 64 else (0, 1 << (k - 64))
cols = [phi(*unit(k)) for k in range(128)]
rows = []
for (w, j) in obs:
    r = 0
    for k in range(128):
        v = cols[k][0] if w == 'lo' else cols[k][1]
        if v >> j & 1: r |= 1 << k
    rows.append(r)
# Gaussian elimination tracking combinations (combo = bitmask over the 64 observed rows).
basis = {}  # pivot -> (row, combo)
for idx, r in enumerate(rows):
    c = 1 << idx
    while r:
        p = r.bit_length() - 1
        if p in basis:
            r ^= basis[p][0]; c ^= basis[p][1]
        else:
            basis[p] = (r, c); break
print("rank Q =", len(basis))
def express(t):
    c = 0
    while t:
        p = t.bit_length() - 1
        if p not in basis: return None
        t ^= basis[p][0]; c ^= basis[p][1]
    return c
low = list(range(10)) + [64 + j for j in range(10)]
# Kernel projection: find which low functionals are NOT in the row space.
inrow = {k: express(1 << k) is not None for k in low}
print("low coords whose single-bit functional is in rowspace:", sum(inrow.values()), "of 20")
# Find v: compute ker Q projected to low coords via the null space.
# Simpler: v is the unique nonzero vector annihilated by all low functionals in the row space.
# Search for f and v_p by trying functionals e_p + e_f.
cands = [k for k in low if not inrow[k]]
print("low coords not individually determined:", cands)
f = cands[0]
v = {f: 1}
for p in low:
    if p == f: continue
    if inrow[p]: v[p] = 0
    else:
        assert express((1 << p) | (1 << f)) is not None
        v[p] = 1
print("free coordinate f =", f, " v support =", [p for p in low if v[p]])
cert = {}
for p in low:
    if p == f: continue
    t = (1 << p) | ((1 << f) if v[p] else 0)
    c = express(t)
    assert c is not None
    wlo = whi = 0
    for idx, (w, j) in enumerate(obs):
        if c >> idx & 1:
            if w == 'lo': wlo |= 1 << j
            else: whi |= 1 << j
    cert[p] = (wlo, whi)
def name(k): return ("d%d" % k) if k < 64 else ("D%d" % (k - 64))
vd = sum(1 << k for k in low if k < 64 and v[k]); vD = sum(1 << (k - 64) for k in low if k >= 64 and v[k])
print("v = (d-part 0x%03x, D-part 0x%03x)" % (vd, vD), "f =", name(f))
for p in low:
    if p == f: continue
    print("  %-4s  v_p=%d  Wlo=0x%016x  Whi=0x%016x" % (name(p), v[p], cert[p][0], cert[p][1]))
# Verify on unit vectors and random vectors.
def zbit(d, D, k): return (d >> k & 1) if k < 64 else (D >> (k - 64) & 1)
def check(d, D):
    lo, hi = phi(d, D)
    for p in low:
        if p == f: continue
        lhs = zbit(d, D, p) ^ (v[p] & zbit(d, D, f))
        rhs = par(cert[p][0] & lo) ^ par(cert[p][1] & hi)
        if lhs != rhs: return False
    return True
assert all(check(*unit(k)) for k in range(128))
random.seed(7)
assert all(check(random.getrandbits(64), random.getrandbits(64)) for _ in range(20000))
print("certificate verified on 128 unit vectors and 20000 random (d, D)")
# Masks must lie inside the observed bits.
assert all((wl & ~LO_MASK) == 0 and (wh & ~HI_MASK) == 0 for wl, wh in cert.values())
# Brute-force-ish check of the conclusion: kernel vectors project into {0, v}.
# Kernel of Q: sample by solving for random kernel elements.
piv = {}
for r in rows:
    for p_, pr in piv.items():
        if r >> p_ & 1: r ^= pr
    if r:
        p_ = r.bit_length() - 1
        for q in list(piv):
            if piv[q] >> p_ & 1: piv[q] ^= r
        piv[p_] = r
free = [j for j in range(128) if j not in piv]
kern = []
for fr in free:
    vec = 1 << fr
    for p_, pr in piv.items():
        if pr >> fr & 1: vec |= 1 << p_
    kern.append(vec)
projs = set()
for vec in kern:
    pd = vec & 0x3FF; pD = (vec >> 64) & 0x3FF
    projs.add((pd, pD))
print("dim ker =", len(kern), " projections of kernel basis:", sorted(projs))
