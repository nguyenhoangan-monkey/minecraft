import struct

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1

kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = (s ^ kSilver) & MASK64
    lo = mix64(s)
    hi = mix64((s + kGolden) & MASK64)
    return lo, hi

def next64(lo, hi):
    result = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    new_lo = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    new_hi = rotl(h, 28)
    return result, (new_lo, new_hi)

def signExtend32to64(v32):
    v32 &= MASK32
    if v32 & (1 << 31):
        return (v32 | (MASK64 ^ MASK32)) & MASK64
    return v32

def nextLongJ(state):
    r1, state = next64(*state)
    r2, state = next64(*state)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    val = (((signExtend32to64(hi32) << 32) & MASK64) + signExtend32to64(lo32)) & MASK64
    return val, state

def decorationSeed(world, chunkX, chunkZ):
    st = xSetSeed(world)
    a, st = nextLongJ(st)
    b, st = nextLongJ(st)
    a |= 1
    b |= 1
    return (((16 * chunkX * a + 16 * chunkZ * b) & MASK64) ^ world) & MASK64

# Cross-check against Naive.lean missMaskVal(1, 0) = 0x3e00ec83
hTab = [2, 10, 2, 0, 2, 4, 20, 2, 0, 12, 0, 18, 6, 8, 2, 4,
        14, 2, 12, 8, 4, 18, 16, 10, 2, 2, 28, 0, 2, 0, 0, 2]
mask = 0
for L in range(32):
    w = L + 32 * hTab[L]
    d = decorationSeed(w, 1, 0)
    if (d >> 5) & 1:
        mask |= (1 << L)
print(f"missMask(1, 0) = {hex(mask)}, expected 0x3e00ec83, match={mask == 0x3e00ec83}")
assert mask == 0x3e00ec83

def o(w):
    return decorationSeed(w, 1, 0)

def bit(x, i):
    return (x >> i) & 1

# Define B0 = {0..31} and B1 = {MASK64 ^ t : t in 0..31}
B0 = list(range(32))
B1 = [MASK64 ^ t for t in range(32)]
O0 = [o(w) for w in B0]
O1 = [o(w) for w in B1]

# Helper: truth-vector of o_i on B0 (32-bit int) and B1 (32-bit int)
def vec_o(Olist, i):
    v = 0
    for idx, val in enumerate(Olist):
        if (val >> i) & 1:
            v |= (1 << idx)
    return v

V0 = [vec_o(O0, i) for i in range(64)]
V1 = [vec_o(O1, i) for i in range(64)]

# Also truth-vectors of w_0..w_4 on B0 (note on B0, w_k for k<5 is bit k of idx)
W0_low = [sum(((idx >> k) & 1) << idx for idx in range(32)) for k in range(5)]
# On B1, w_k for k<5 is 1 ^ ((idx >> k) & 1)
W1_low = [sum(((1 ^ ((idx >> k) & 1)) << idx) for idx in range(32)) for k in range(5)]

ALL32 = (1 << 32) - 1

print("\n=== CHECK 1: Direct obs-in wires (o_i = w_k for k>=4?) ===")
# On B0: w_k = 0 for k>=5, w_4 = W0_low[4].
# Check if any V0[i] == 0 or V0[i] == W0_low[4]
print("o_i == 0 on B0:", [i for i in range(64) if V0[i] == 0])
print("o_i == 1 on B1:", [i for i in range(64) if V1[i] == ALL32])
print("o_i == w_4 on B0:", [i for i in range(64) if V0[i] == W0_low[4]])
# Also check on B1[:16] (where w_4..w_63 are ALL 1!)
ALL16 = (1 << 16) - 1
print("o_i == 1 on B1[:16] (allOnes ^ t, t<16):", [i for i in range(64) if (V1[i] & ALL16) == ALL16])
print("o_i == 0 on B0[:16] (t, t<16):", [i for i in range(64) if (V0[i] & ALL16) == 0])

print("\n=== CHECK 2: w_k = 1 => o_i = 1 (for k>=4)? ===")
# For k>=5: on B1, w_k = 1 for all 32 seeds! So if w_k=1 => o_i=1, then V1[i] == ALL32!
# For k=4: on B0, w_4 = 1 on indices 16..31 (mask 0xffff0000); on B1, w_4 = 1 on indices 0..15 (mask 0x0000ffff)!
print("o_i == 1 whenever w_4 == 1 on B0:", [i for i in range(64) if (V0[i] >> 16) == ALL16])
print("o_i == 1 whenever w_4 == 1 on B1:", [i for i in range(64) if (V1[i] & ALL16) == ALL16])

print("\n=== CHECK 3: Linear functions of (w_0..w_4) vs o_i on B0 ===")
lin_matches = []
for mask_lin in range(32):
    target = 0
    for k in range(5):
        if (mask_lin >> k) & 1:
            target ^= W0_low[k]
    for i in range(64):
        if V0[i] == target:
            lin_matches.append((i, mask_lin))
print("Linear matches o_i == xor_{k in mask} w_k on B0:", lin_matches)
# Expected: ONLY (0,1), (1,2), (2,4), (3,8)!

print("\n=== CHECK 4: Affine functions of (w_0..w_4) vs o_i on B0 ===")
aff_matches = []
for mask_lin in range(32):
    for c in (0, 1):
        target = ALL32 if c else 0
        for k in range(5):
            if (mask_lin >> k) & 1:
                target ^= W0_low[k]
        for i in range(64):
            if V0[i] == target:
                aff_matches.append((i, mask_lin, c))
print("Affine matches o_i == c ^ xor_{k in mask} w_k on B0:", aff_matches)
# Expected: ONLY (0,1,0), (1,2,0), (2,4,0), (3,8,0), (4,16,1)!

print("\n=== CHECK 5: o_i ^ o_j and o_i & o_j vs linear/const on B0 and B1 ===")
# Check if o_i ^ o_j == o_k? No, check vs any linear function of w_0..w_4 (or 0 on B0 & B1)
xor_lin = []
and_lin = []
for mask_lin in range(32):
    t0 = 0
    t1 = 0
    for k in range(5):
        if (mask_lin >> k) & 1:
            t0 ^= W0_low[k]
            t1 ^= W1_low[k]
    for i in range(64):
        for j in range(i + 1, 64):
            if (V0[i] ^ V0[j]) == t0:
                xor_lin.append((i, j, mask_lin))
            if (V0[i] & V0[j]) == t0:
                # also check on B1 if mask_lin == 0 (for w_a ^ w_m = 0 on both B0 and B1!)
                if mask_lin != 0 or (V1[i] & V1[j]) == 0:
                    and_lin.append((i, j, mask_lin))
print("o_i ^ o_j == linear(w_0..w_4) on B0 (i<j):", xor_lin)
print("o_i & o_j == linear(w_0..w_4) on B0 (and 0 on B1 if mask=0) (i<j):", and_lin)

# Also check o_i & o_j == 0 on B0 alone
and_zero_B0 = [(i, j) for i in range(64) for j in range(i+1, 64) if (V0[i] & V0[j]) == 0]
print("o_i & o_j == 0 on B0 alone (i<j):", and_zero_B0)
and_zero_B0B1 = [(i, j) for i in range(64) for j in range(i+1, 64) if (V0[i] & V0[j]) == 0 and (V1[i] & V1[j]) == 0]
print("o_i & o_j == 0 on B0 AND B1 (i<j):", and_zero_B0B1)

print("\n=== CHECK 6: Subcase 2a(5) Case II.4: (o_i0 & w_m0) ^ o_i1 == w_a ===")
# When w_m0 == 0, o_i1 == w_a.
# If m0 >= 5: w_m0 == 0 on ALL of B0 -> o_i1 == 0 (a>=5) or w_4 (a=4) on B0 (already checked: NONE!).
# If m0 <= 4: w_m0 == 0 on half of B0 (16 seeds) AND half of B1 (16 seeds).
# If a >= 5: on half of B0 (where w_m0 == 0), o_i1 == 0, AND on half of B1 (where w_m0 == 0), o_i1 == 1!
# If a == 4 (so m0 <= 3): on half of B0 (w_m0 == 0), o_i1 == w_4, AND on half of B1 (w_m0 == 0), o_i1 == w_4!
hits_a5 = []
hits_a4 = []
for m0 in range(5):
    mask0 = ALL32 ^ W0_low[m0] # indices in B0 where w_m0 == 0
    mask1 = ALL32 ^ W1_low[m0] # indices in B1 where w_m0 == 0
    for i1 in range(64):
        if (V0[i1] & mask0) == 0 and (V1[i1] & mask1) == mask1:
            hits_a5.append((m0, i1))
        if m0 < 4:
            if (V0[i1] & mask0) == (W0_low[4] & mask0) and (V1[i1] & mask1) == (W1_low[4] & mask1):
                hits_a4.append((m0, i1))
print("Hits for a>=5 (m0<=4, i1):", hits_a5)
print("Hits for a=4 (m0<=3, i1):", hits_a4)

print("\n=== CHECK 7: Obs-only 3-gate circuit computing w_k (k>=5) ===")
# Can ANY function of <= 4 obs bits compute w_k (k>=5) on ALL w?
# Wait: on B0 U B1, w_k = 0 on B0 and w_k = 1 on B1 for ALL k >= 5 simultaneously!!
# WAIT A SECOND!! CHECK THAT!!
# If f(o_i1, o_i2, o_i3, o_i4) == w_k for ALL w, then for EVERY w in B0 and EVERY w' in B1,
# we CANNOT have (o_i1(w), o_i2(w), o_i3(w), o_i4(w)) == (o_i1(w'), o_i2(w'), o_i3(w'), o_i4(w'))!
# Let's check if ANY 4-tuple (i1, i2, i3, i4) separates B0 from B1!!
# Wait: B0 has 32 seeds, B1 has 32 seeds, only 16 buckets!
# Even better, check if B0 and B1 hit all 16 buckets or share at least one bucket for EVERY 4-tuple!
sep4 = 0
for i1 in range(64):
    v0_1, v1_1 = V0[i1], V1[i1]
    for i2 in range(i1+1, 64):
        v0_2, v1_2 = V0[i2], V1[i2]
        for i3 in range(i2+1, 64):
            v0_3, v1_3 = V0[i3], V1[i3]
            for i4 in range(i3+1, 64):
                # Check if there is a collision between B0 and B1 on (i1, i2, i3, i4)
                # Fast bitmask test for all 16 patterns:
                v0_4, v1_4 = V0[i4], V1[i4]
                coll = False
                for a in (0, 1):
                    m0a = v0_1 if a else (ALL32 ^ v0_1)
                    m1a = v1_1 if a else (ALL32 ^ v1_1)
                    if not (m0a and m1a): continue
                    for b in (0, 1):
                        m0b = m0a & (v0_2 if b else (ALL32 ^ v0_2))
                        m1b = m1a & (v1_2 if b else (ALL32 ^ v1_2))
                        if not (m0b and m1b): continue
                        for c in (0, 1):
                            m0c = m0b & (v0_3 if c else (ALL32 ^ v0_3))
                            m1c = m1b & (v1_3 if c else (ALL32 ^ v1_3))
                            if not (m0c and m1c): continue
                            if (m0c & v0_4) and (m1c & v1_4):
                                coll = True; break
                            if (m0c & (ALL32 ^ v0_4)) and (m1c & (ALL32 ^ v1_4)):
                                coll = True; break
                        if coll: break
                    if coll: break
                if not coll:
                    sep4 += 1
print(f"4-tuples separating B0 from B1 (out of 635376): {sep4}")
