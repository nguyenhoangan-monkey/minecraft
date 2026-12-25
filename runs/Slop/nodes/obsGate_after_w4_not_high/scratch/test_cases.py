"""Evidence for obsGate_after_w4_not_high.

On the 64 seeds seed64 r (r = 0..63), compute every gate value of the form
op(A0, A1) where each atom is o_i (obs bit i), w_4 (input bit 4), or a constant,
and op in {xor, and, const}. Check that none equals the column of w_k for k >= 5
(which on the seeds is HI = [32 <= r]). Since the target quantifies over all w,
a mismatch on the seeds already suffices.

Also: check the two semantic facts the table lemma consumes (E1 restricted to
|L| <= 2 at k >= 5, and the AND fact), and the twoPow-k invariance trick.
"""
import re, itertools

src = open('/Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Slop.lean').read()
block = src[src.index('def obsTable'):src.index('def dualRows')]
obsTable = [int(h, 16) for h in re.findall(r'0x([0-9a-f]+)#64', block)]
assert len(obsTable) == 64
M = (1 << 64) - 1

def seed64(r):
    return r if r < 32 else (M ^ (r - 32))

def bit(x, i):
    return (x >> i) & 1

def col(f):
    v = 0
    for r in range(64):
        v |= (f(r) & 1) << r
    return v

ALL = (1 << 64) - 1
HI = col(lambda r: 1 if r >= 32 else 0)
for k in range(5, 64):
    assert col(lambda r: bit(seed64(r), k)) == HI, k
W4 = col(lambda r: bit(seed64(r), 4))
O = [col(lambda r, i=i: bit(obsTable[r], i)) for i in range(64)]
# low_eq4 on the seeds
assert O[4] == W4 ^ ALL

atoms = {('o', i): O[i] for i in range(64)}
atoms[('w4',)] = W4
atoms[('c', 0)] = 0
atoms[('c', 1)] = ALL

hits = []
count = 0
for (n0, a0), (n1, a1) in itertools.product(atoms.items(), repeat=2):
    for op, v in (('xor', a0 ^ a1), ('and', a0 & a1)):
        count += 1
        if v == HI:
            hits.append((op, n0, n1))
for b in (0, ALL):
    count += 1
    if b == HI:
        hits.append(('const', b))
print('gate forms checked:', count, 'hits on HI:', len(hits))
assert not hits

# E1 at k >= 5, |L| <= 2: affine o-forms never equal HI
e1hits = 0
for L in itertools.chain([()], [(i,) for i in range(64)], itertools.combinations_with_replacement(range(64), 2)):
    v = 0
    for i in L:
        v ^= O[i]
    for b in (0, ALL):
        if v ^ b == HI:
            e1hits += 1
print('E1 (|L|<=2, k>=5) hits:', e1hits)
assert e1hits == 0

# AND fact: for every i there is a seed with HI = 1 and o_i = 0
for i in range(64):
    assert HI & ~O[i] & ALL != 0
print('AND fact holds on seeds for all i')

# twoPow-k invariance: at w = 0 and w = 2^k (k >= 5), bit 4 is 0 in both, bit k differs.
for k in range(5, 64):
    assert bit(0, 4) == 0 and bit(1 << k, 4) == 0 and bit(0, k) == 0 and bit(1 << k, k) == 1
print('twoPow invariance facts hold for k = 5..63')

# Affine encoding of atoms: o_i = foldr [i] false; w_4 = foldr [4] true (uses low_eq4); b = foldr [] b
for r in range(64):
    w = seed64(r); o = obsTable[r]
    assert (bit(o, 4) ^ 1) == bit(w, 4)
print('atom affine encodings verified on seeds')
print('ALL CHECKS PASSED')
