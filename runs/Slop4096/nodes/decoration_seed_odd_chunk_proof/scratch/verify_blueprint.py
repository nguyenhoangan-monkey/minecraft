#!/usr/bin/env python3
import random

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
MASK59 = (1 << 59) - 1

kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

def rotl(x, r):
    return ((x << r) & MASK64) | (x >> (64 - r))

def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed(s):
    s = (s ^ kSilver) & MASK64
    lo = mix64(s)
    hi = mix64((s + kGolden) & MASK64)
    return lo, hi

def next64(state):
    lo, hi = state
    result = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl(h, 28)
    return result, (lo2, hi2)

def sext32_to_64(x32):
    x32 &= MASK32
    return (x32 | 0xffffffff00000000) if (x32 & (1 << 31)) else x32

def nextLongJ(state):
    r1, state = next64(state)
    r2, state = next64(state)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    val = (((sext32_to_64(hi32) << 32) & MASK64) + sext32_to_64(lo32)) & MASK64
    return val, state

def decorationSeed(w, cx, cz):
    st = xSetSeed(w)
    a, st = nextLongJ(st)
    b, st = nextLongJ(st)
    a |= 1
    b |= 1
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

def mask_of(cx, cz):
    return (16 * cx + 16 * cz) & MASK64

def eval_cHigh_even(cx, cz, o, g):
    m = mask_of(cx, cz)
    m5 = (m >> 5) & 1
    bit0 = ((o >> 5) & 1) ^ m5
    return bit0 | ((g & ((1 << 58) - 1)) << 1)

def lift_cHigh_to_c64(cx, cz, o, high59):
    m = mask_of(cx, cz)
    m4 = (m >> 4) & 1
    low4 = o & 0xf
    bit4 = ((o >> 4) & 1) ^ m4
    return low4 | (bit4 << 4) | ((high59 & MASK59) << 5)

print("=== Test 1: s1 (mask_low_bits_spec) on boundary & parity cases ===")
test_chunks = [
    (0, 0),
    (2, 0),
    (0, 2),
    (2, 2),
    (4, 6),
    (1, 0),
    (0, 1),
    (1, 1),
    (3, 5),
    (MASK64, MASK64),
    (MASK64 - 1, MASK64 - 1),
    (MASK64 - 1, MASK64),
    (1 << 59, 0),
    (1 << 60, 0),
    (1 << 63, 1 << 63),
    ((1 << 59) + 1, 0),
]
for cx, cz in test_chunks:
    m = mask_of(cx, cz)
    low4_zero = (m & 0xf) == 0
    bit4_ok = ((m >> 4) & 1) == ((cx & 1) ^ (cz & 1))
    bit5 = (m >> 5) & 1
    overhead = 2 if ((m >> 4) & 1) else 0
    assert low4_zero and bit4_ok
    print(f"cx={cx:#018x} cz={cz:#018x} | mask&0x3f={m&0x3f:#04x} | low4=0:{low4_zero} bit4={((m>>4)&1)} bit5={bit5} overhead={overhead}")

print("\n=== Test 2: s2 + s3 (even-even reconstruction) on boundary + random world seeds ===")
even_chunks = [(0, 0), (2, 0), (0, 2), (2, 2), (4, 6), (MASK64 - 1, MASK64 - 1), (1 << 59, 0), (1 << 60, 0), (1 << 63, 1 << 63)]
edge_worlds = [0, 1, 15, 16, 31, 32, 63, 64, kSilver, kGolden, MASK64 - 1, MASK64]
rng = random.Random(777)
rand_worlds = [rng.getrandbits(64) for _ in range(500)]

for cx, cz in even_chunks:
    for w in edge_worlds + rand_worlds:
        o = decorationSeed(w, cx, cz)
        g = w >> 6
        h59 = eval_cHigh_even(cx, cz, o, g)
        assert h59 == ((w >> 5) & MASK59), f"high59 mismatch at cx={cx}, cz={cz}, w={w}"
        w_rec = lift_cHigh_to_c64(cx, cz, o, h59)
        assert w_rec == w, f"c64 mismatch at cx={cx}, cz={cz}, w={w}"
print(f"PASSED all {len(even_chunks) * (len(edge_worlds) + len(rand_worlds))} even-even reconstruction checks!")

print("\n=== Test 3: Concrete trace table for Section 4 ===")
for cx, cz in [(0, 0), (2, 0), (2, 2), (MASK64 - 1, MASK64 - 1)]:
    w = 0x123456789abcdef5
    o = decorationSeed(w, cx, cz)
    m = mask_of(cx, cz)
    g = w >> 6
    h59 = eval_cHigh_even(cx, cz, o, g)
    w_rec = lift_cHigh_to_c64(cx, cz, o, h59)
    print(f"cx={cx:#x}, cz={cz:#x}: w={w:#018x}, o={o:#018x}, mask[0..5]={m&0x3f:#04x}, (o^m)[0..5]={(o^m)&0x3f:#04x}, w[0..5]={w&0x3f:#04x}, g={g:#017x}, rec==w:{w_rec==w}")

print("\n=== Test 4: Adversarial probe — verify s3 FAILS on odd chunks ===")
for cx, cz in [(1, 0), (0, 1), (1, 1)]:
    fails = 0
    for w in edge_worlds[:12]:
        o = decorationSeed(w, cx, cz)
        w_rec = lift_cHigh_to_c64(cx, cz, o, eval_cHigh_even(cx, cz, o, w >> 6))
        if w_rec != w:
            fails += 1
    print(f"Odd chunk ({cx},{cz}): s3 fails on {fails}/12 edge worlds (confirming hx,hz are strictly required!)")
