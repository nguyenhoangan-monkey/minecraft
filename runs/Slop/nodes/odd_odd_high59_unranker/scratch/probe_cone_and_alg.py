import random

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1

K_SILVER = 0x6a09e667f3bcc909
K_GOLDEN = 0x9e3779b97f4a7c15
K_MIX1   = 0xbf58476d1ce4e5b9
K_MIX2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & MASK64

def mix64(x):
    x = ((x ^ (x >> 30)) * K_MIX1) & MASK64
    x = ((x ^ (x >> 27)) * K_MIX2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(w):
    s = (w ^ K_SILVER) & MASK64
    return mix64(s), mix64((s + K_GOLDEN) & MASK64)

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    new_lo = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    new_hi = rotl(h, 28)
    return res, (new_lo, new_hi)

def sign_extend32(x):
    x &= MASK32
    return (x | (MASK64 ^ MASK32)) if (x & (1 << 31)) else x

def ab_from_state(lo, hi):
    r0, st1 = next64(lo, hi)
    r1, st2 = next64(*st1)
    r2, st3 = next64(*st2)
    r3, st4 = next64(*st3)
    a = ((((sign_extend32(r0 >> 32) << 32) & MASK64) + sign_extend32(r1 >> 32)) & MASK64) | 1
    b = ((((sign_extend32(r2 >> 32) << 32) & MASK64) + sign_extend32(r3 >> 32)) & MASK64) | 1
    return a, b, (r0, r1, r2, r3)

def decorationSeed(w, cx, cz):
    lo, hi = xSetSeed(w)
    a, b, _ = ab_from_state(lo, hi)
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

rng = random.Random(999)

print("=== 1. Backward Dependency Cone of every bit of a, b, (a+b) on (lo0, hi0) ===")
# Flip each of the 128 bits of (lo0, hi0) over T=100 random states and see which output bits of a, b, a+b EVER flip.
T = 100
dep_a_lo = [0]*64   # bitmask of lo0 bits that affect a[j]
dep_a_hi = [0]*64
dep_b_lo = [0]*64
dep_b_hi = [0]*64
dep_apb_lo = [0]*64
dep_apb_hi = [0]*64

for _ in range(T):
    lo = rng.getrandbits(64)
    hi = rng.getrandbits(64)
    a0, b0, _ = ab_from_state(lo, hi)
    apb0 = (a0 + b0) & MASK64
    for bit in range(64):
        a1, b1, _ = ab_from_state(lo ^ (1 << bit), hi)
        apb1 = (a1 + b1) & MASK64
        da, db, dapb = a0 ^ a1, b0 ^ b1, apb0 ^ apb1
        for j in range(1, 64):
            if (da >> j) & 1: dep_a_lo[j] |= (1 << bit)
            if (db >> j) & 1: dep_b_lo[j] |= (1 << bit)
            if (dapb >> j) & 1: dep_apb_lo[j] |= (1 << bit)
        a1, b1, _ = ab_from_state(lo, hi ^ (1 << bit))
        apb1 = (a1 + b1) & MASK64
        da, db, dapb = a0 ^ a1, b0 ^ b1, apb0 ^ apb1
        for j in range(1, 64):
            if (da >> j) & 1: dep_a_hi[j] |= (1 << bit)
            if (db >> j) & 1: dep_b_hi[j] |= (1 << bit)
            if (dapb >> j) & 1: dep_apb_hi[j] |= (1 << bit)

min_a = min((bin(dep_a_lo[j]).count('1') + bin(dep_a_hi[j]).count('1'), j, bin(dep_a_lo[j]).count('1'), bin(dep_a_hi[j]).count('1')) for j in range(1, 64))
min_b = min((bin(dep_b_lo[j]).count('1') + bin(dep_b_hi[j]).count('1'), j, bin(dep_b_lo[j]).count('1'), bin(dep_b_hi[j]).count('1')) for j in range(1, 64))
min_apb = min((bin(dep_apb_lo[j]).count('1') + bin(dep_apb_hi[j]).count('1'), j, bin(dep_apb_lo[j]).count('1'), bin(dep_apb_hi[j]).count('1')) for j in range(1, 64))
print(f"Min (lo0+hi0) deps for a[j]:     total={min_a[0]}/128 at bit {min_a[1]} (lo={min_a[2]}, hi={min_a[3]})")
print(f"Min (lo0+hi0) deps for b[j]:     total={min_b[0]}/128 at bit {min_b[1]} (lo={min_b[2]}, hi={min_b[3]})")
print(f"Min (lo0+hi0) deps for (a+b)[j]: total={min_apb[0]}/128 at bit {min_apb[1]} (lo={min_apb[2]}, hi={min_apb[3]})")
print(f"(a+b)[1] deps: lo={bin(dep_apb_lo[1]).count('1')}/64, hi={bin(dep_apb_hi[1]).count('1')}/64")
print(f"a[32] (lowest bit of r0>>32) deps: lo={bin(dep_a_lo[32]).count('1')}/64, hi={bin(dep_a_hi[32]).count('1')}/64")
print(f"a[1] (bit 33 of r1) deps:          lo={bin(dep_a_lo[1]).count('1')}/64, hi={bin(dep_a_hi[1]).count('1')}/64")

print("\n=== 2. Higher-order differentials (Cube sums) of D(w, 1, 1) ===")
# Check dimension d=4, 8, 12 cubes on random basis vectors (with low 5 bits = 0) AND L30^{-1} cubes!
def L30_inv(y):
    return (y ^ (y >> 30) ^ (y >> 60)) & MASK64

for name, vecs in [
    ("low-high bits 5..16 (dim 12)", [1 << (5 + i) for i in range(12)]),
    ("top bits 52..63 (dim 12)", [1 << (52 + i) for i in range(12)]),
    ("L30_inv(48..59) (dim 12)", [L30_inv(1 << (48 + i)) for i in range(12)]),
    ("L30_inv(52..59) (dim 8)", [L30_inv(1 << (52 + i)) for i in range(8)]),
]:
    d = len(vecs)
    trials = 10 if d == 12 else 50
    zero_bits = [0]*64
    for _ in range(trials):
        base = rng.getrandbits(64)
        xor_sum = 0
        for mask in range(1 << d):
            w = base
            for i in range(d):
                if (mask >> i) & 1:
                    w ^= vecs[i]
            xor_sum ^= decorationSeed(w, 1, 1)
        for j in range(5, 64):
            if not ((xor_sum >> j) & 1):
                zero_bits[j] += 1
    always_zero = [j for j in range(5, 64) if zero_bits[j] == trials]
    always_one = [j for j in range(5, 64) if zero_bits[j] == 0]
    print(f"Cube {name} ({trials} trials): always_0={always_zero}, always_1={always_one}")

print("\n=== 3. Xoroshiro128++ alone: check (a, b) and a+b biases over random (lo, hi) ===")
M = 100000
axb_cnt = [0]*64
apb_cnt = [0]*64
for _ in range(M):
    lo = rng.getrandbits(64)
    hi = rng.getrandbits(64)
    a, b, _ = ab_from_state(lo, hi)
    axb = a ^ b
    apb = (a + b) & MASK64
    for j in range(1, 64):
        if (axb >> j) & 1: axb_cnt[j] += 1
        if (apb >> j) & 1: apb_cnt[j] += 1
print(f"Random (lo,hi): max dev a^b[1..63] = {max(abs(c/M - 0.5) for c in axb_cnt[1:]):.5f}, "
      f"max dev (a+b)[1..63] = {max(abs(c/M - 0.5) for c in apb_cnt[1:]):.5f}")

print("\n=== 4. Special odd-odd chunk coordinates check ===")
special_chunks = [
    ("1, 1", 1, 1),
    ("1, -1", 1, MASK64),
    ("1, 3", 1, 3),
    ("2^59-1, 2^59+1", (1<<59)-1, (1<<59)+1),
    ("-1, -1", MASK64, MASK64),
]
for label, cx, cz in special_chunks:
    # Check bit 5 equation and distribution of D[5..63]
    bit5_diff = 0
    seen_low12 = set()
    for i in range(20000):
        w = (rng.getrandbits(59) << 5) # L = 0
        d = decorationSeed(w, cx, cz)
        assert (d & 31) == 0
        if ((d ^ w) >> 5) & 1:
            bit5_diff += 1
        seen_low12.add((d >> 5) & 0xfff)
    print(f"Chunks ({label:14s}): Pr[(D^w)[5]=1]={bit5_diff/20000:.4f}, distinct D[5..16] in 20k = {len(seen_low12)}/4096 (random exp ~4065)")

print("\n=== 5. Exact NAF / Hamming weights of mix64 constants and inverses ===")
def naf_weight(n):
    w = 0
    while n > 0:
        if n & 1:
            z = 2 - (n & 3)
            n -= z
            w += 1
        n >>= 1
    return w

invA = pow(K_MIX1, -1, 1 << 64)
invB = pow(K_MIX2, -1, 1 << 64)
for name, c in [("K_MIX1", K_MIX1), ("K_MIX2", K_MIX2), ("invA", invA), ("invB", invB)]:
    print(f"  {name:6s} = 0x{c:016x}, popcount={bin(c).count('1'):2d}, NAF_weight={naf_weight(c):2d}")
