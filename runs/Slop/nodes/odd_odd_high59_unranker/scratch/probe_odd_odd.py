import random
from collections import Counter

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
    lo = mix64(s)
    hi = mix64((s + K_GOLDEN) & MASK64)
    return lo, hi

def next64(lo, hi):
    res = (rotl((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    new_lo = (rotl(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    new_hi = rotl(h, 28)
    return res, (new_lo, new_hi)

def sign_extend32(x):
    x &= MASK32
    if x & (1 << 31):
        return x | (MASK64 ^ MASK32)
    return x

def trace_all(w):
    s = (w ^ K_SILVER) & MASK64
    s_g = (s + K_GOLDEN) & MASK64
    lo0 = mix64(s)
    hi0 = mix64(s_g)
    r0, st1 = next64(lo0, hi0)
    r1, st2 = next64(*st1)
    r2, st3 = next64(*st2)
    r3, st4 = next64(*st3)
    a = ((((sign_extend32(r0 >> 32) << 32) & MASK64) + sign_extend32(r1 >> 32)) & MASK64) | 1
    b = ((((sign_extend32(r2 >> 32) << 32) & MASK64) + sign_extend32(r3 >> 32)) & MASK64) | 1
    return s, s_g, lo0, hi0, r0, r1, r2, r3, a, b

def L30_inv(y):
    return (y ^ (y >> 30) ^ (y >> 60)) & MASK64

rng = random.Random(12345)

print("=== TEST 1: Detailed L30^{-1}(1<<59) and carry-firewall conditioning ===")
# delta = L30^{-1}(1<<59) = (1<<59) | (1<<29). Note delta & 31 == 0!
delta59 = L30_inv(1 << 59)
print(f"delta59 = 0x{delta59:016x}, delta59 & 31 = {delta59 & 31}")

# Condition on NO carry out of bit 29 in (s + K_GOLDEN):
# Specifically, for both s and s ^ delta59, bit 30 of (s + K_GOLDEN) is unchanged!
# That means ((s & ((1<<29)-1)) + (K_GOLDEN & ((1<<29)-1))) >> 29 == 0 AND bit 29 of K_GOLDEN == 0!
print(f"K_GOLDEN bit 29 = {(K_GOLDEN >> 29) & 1}, bit 28 = {(K_GOLDEN >> 28) & 1}, bit 30 = {(K_GOLDEN >> 30) & 1}")
# Check K_GOLDEN bits around 20..35:
print("K_GOLDEN bits 20..35:", [(i, (K_GOLDEN >> i) & 1) for i in range(20, 36)])

# For each k in 54..59, test conditional on carry_out_at_(k-30) == 0 (i.e., s_g ^ s_g' == delta):
for k in [55, 56, 57, 58, 59]:
    delta = L30_inv(1 << k)
    cnt = 0
    lo_diff_or = 0
    lo_diff_and = MASK64
    hi_diff_or = 0
    hi_diff_and = MASK64
    r0_same = [0]*64
    r1_same = [0]*64
    r2_same = [0]*64
    r3_same = [0]*64
    a_same = [0]*64
    b_same = [0]*64
    ab_same = [0]*64
    for _ in range(20000):
        w = rng.getrandbits(64)
        s0, sg0, lo0, hi0, r0, r1, r2, r3, a0, b0 = trace_all(w)
        s1, sg1, lo1, hi1, r0b, r1b, r2b, r3b, a1, b1 = trace_all(w ^ delta)
        if (sg0 ^ sg1) != delta:
            continue
        cnt += 1
        lo_diff_or |= (lo0 ^ lo1)
        lo_diff_and &= (lo0 ^ lo1)
        hi_diff_or |= (hi0 ^ hi1)
        hi_diff_and &= (hi0 ^ hi1)
        for bit in range(64):
            if not (((r0 ^ r0b) >> bit) & 1): r0_same[bit] += 1
            if not (((r1 ^ r1b) >> bit) & 1): r1_same[bit] += 1
            if not (((r2 ^ r2b) >> bit) & 1): r2_same[bit] += 1
            if not (((r3 ^ r3b) >> bit) & 1): r3_same[bit] += 1
            if not (((a0 ^ a1) >> bit) & 1): a_same[bit] += 1
            if not (((b0 ^ b1) >> bit) & 1): b_same[bit] += 1
            if not ((((a0 + b0) ^ (a1 + b1)) >> bit) & 1): ab_same[bit] += 1
    if cnt == 0:
        print(f"k={k}: NO samples with sg0^sg1 == delta (K_GOLDEN[{k-30}]={(K_GOLDEN>>(k-30))&1})")
        continue
    # Find bits with |p - 0.5| > 0.05
    def top_biases(arr, lo_bit=0):
        res = [(bit, arr[bit]/cnt) for bit in range(lo_bit, 64) if abs(arr[bit]/cnt - 0.5) > 0.05]
        return res[:10]
    print(f"k={k} (cnt={cnt}):")
    print(f"  lo unchanged bits: {[b for b in range(64) if not ((lo_diff_or >> b) & 1)]}")
    print(f"  lo always-flip bits: {[b for b in range(64) if ((lo_diff_and >> b) & 1)]}")
    print(f"  hi unchanged bits: {[b for b in range(64) if not ((hi_diff_or >> b) & 1)]}")
    print(f"  r0 biases (bits 32..63): {top_biases(r0_same, 32)}")
    print(f"  r0 biases (bits 0..31):  {top_biases(r0_same, 0)[:8]}")
    print(f"  r1 biases (bits 32..63): {top_biases(r1_same, 32)}")
    print(f"  r2 biases (bits 32..63): {top_biases(r2_same, 32)}")
    print(f"  r3 biases (bits 32..63): {top_biases(r3_same, 32)}")
    print(f"  a biases (bits 1..63):   {top_biases(a_same, 1)}")
    print(f"  b biases (bits 1..63):   {top_biases(b_same, 1)}")
    print(f"  (a+b) biases (1..63):    {top_biases(ab_same, 1)}")

print("\n=== TEST 2: Single-bit and pairwise biases of (a, b, a+b, a-b, D(w,1,1), D(w,1,-1)) ===")
N = 100000
a_cnt = [0]*64
b_cnt = [0]*64
apb_cnt = [0]*64
amb_cnt = [0]*64
axb_cnt = [0]*64
d11_cnt = [0]*64
d1m1_cnt = [0]*64
# Also check correlation between a[i] and b[i], and between w[i] and (a+b)[i-4]
w_apb_corr = [0]*60
for _ in range(N):
    w = rng.getrandbits(64)
    _, _, _, _, _, _, _, _, a, b = trace_all(w)
    apb = (a + b) & MASK64
    amb = (a - b) & MASK64
    axb = a ^ b
    d11 = (((16 * apb) & MASK64) ^ w)
    d1m1 = (((16 * amb) & MASK64) ^ w)
    for bit in range(64):
        if (a >> bit) & 1: a_cnt[bit] += 1
        if (b >> bit) & 1: b_cnt[bit] += 1
        if (apb >> bit) & 1: apb_cnt[bit] += 1
        if (amb >> bit) & 1: amb_cnt[bit] += 1
        if (axb >> bit) & 1: axb_cnt[bit] += 1
        if (d11 >> bit) & 1: d11_cnt[bit] += 1
        if (d1m1 >> bit) & 1: d1m1_cnt[bit] += 1
    for bit in range(1, 60):
        if (((w >> (bit + 4)) ^ (apb >> bit)) & 1) == 0:
            w_apb_corr[bit] += 1

print("Max deviation from 0.5 (expected noise ~ 0.005):")
print(f"  a[1..63]:    {max(abs(c/N - 0.5) for c in a_cnt[1:]):.5f}")
print(f"  b[1..63]:    {max(abs(c/N - 0.5) for c in b_cnt[1:]):.5f}")
print(f"  (a+b)[1..63]:{max(abs(c/N - 0.5) for c in apb_cnt[1:]):.5f}")
print(f"  (a-b)[1..63]:{max(abs(c/N - 0.5) for c in amb_cnt[1:]):.5f}")
print(f"  (a^b)[1..63]:{max(abs(c/N - 0.5) for c in axb_cnt[1:]):.5f}")
print(f"  D(1,1)[5..]: {max(abs(c/N - 0.5) for c in d11_cnt[5:]):.5f}")
print(f"  D(1,-1)[5..]:{max(abs(c/N - 0.5) for c in d1m1_cnt[5:]):.5f}")
print(f"  w^(a+b) corr:{max(abs(c/N - 0.5) for c in w_apb_corr[1:]):.5f}")

print("\n=== TEST 3: WHT on 14-bit slices of (w, D(w, 1, 1)) and (a, b) ===")
def fwht(a):
    a = list(a)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return a

M = 100000
hist_w_d = [0] * (1 << 14)
hist_a_b = [0] * (1 << 14)
hist_w_ab = [0] * (1 << 14)
for _ in range(M):
    w = (rng.getrandbits(59) << 5) # fixed L = 0
    _, _, _, _, _, _, _, _, a, b = trace_all(w)
    apb = (a + b) & MASK64
    d11 = (((16 * apb) & MASK64) ^ w)
    key1 = ((w >> 5) & 0x7f) | (((d11 >> 5) & 0x7f) << 7)
    key2 = ((a >> 1) & 0x7f) | (((b >> 1) & 0x7f) << 7)
    key3 = ((w >> 5) & 0x7f) | (((apb >> 1) & 0x7f) << 7)
    hist_w_d[key1] += 1
    hist_a_b[key2] += 1
    hist_w_ab[key3] += 1

for name, h in [("(w[5..11], D11[5..11])", hist_w_d),
                ("(a[1..7], b[1..7])", hist_a_b),
                ("(w[5..11], (a+b)[1..7])", hist_w_ab)]:
    wht = fwht(h)
    max_val, max_mask = max((abs(v), idx) for idx, v in enumerate(wht) if idx != 0)
    print(f"  WHT {name}: max |bias| = {max_val / M:.5f} at mask=0x{max_mask:04x} (random exp ~ {4.2 / (M**0.5):.5f})")
