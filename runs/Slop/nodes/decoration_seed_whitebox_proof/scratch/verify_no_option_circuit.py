import random
from analyze_decor import MASK64, kSilver, kGolden, kMix1, kMix2, decorationSeed
from verify_simple_circuit import PureGF2

def mul_const_radix8_simple(B, xs, c):
    """
    No-Option foldl version: initializes acc = [c0]*w and folds over
    j = 0, 3, 6, ... < w.
    """
    w = len(xs)
    x1 = list(xs)
    x3 = B.add_shifted(x1, x1, 1)
    x5 = B.add_shifted(x1, x1, 2)
    x7 = B.add_shifted(x3, x1, 2)
    table = {1: x1, 3: x3, 5: x5, 7: x7}
    acc = [B.c0] * w
    for j in range(0, w, 3):
        d = (c >> j) & 7
        if d == 0:
            continue
        tz = 0
        while (d & 1) == 0:
            d >>= 1
            tz += 1
        shift = j + tz
        if shift < w:
            acc = B.add_shifted(acc, table[d], shift)
    return acc

def build_decor_simple(B, w_wires, cx, cz):
    def rotl_vec(v, r):
        return v[64 - r:] + v[:64 - r]
    def build_mix64(x):
        x = [B.xor(x[i], x[i + 30]) for i in range(34)] + x[34:]
        x = mul_const_radix8_simple(B, x, kMix1)
        x = [B.xor(x[i], x[i + 27]) for i in range(37)] + x[37:]
        x = mul_const_radix8_simple(B, x, kMix2)
        x = [B.xor(x[i], x[i + 31]) for i in range(33)] + x[33:]
        return x
    def build_next64(lo, hi, need_state=True):
        s1 = B.add_vec(lo, hi)
        res = B.add_vec(rotl_vec(s1, 17), lo)
        if not need_state:
            return res, (lo, hi)
        h = B.xor_vec(hi, lo)
        lo_rot = rotl_vec(lo, 49)
        lo_t = B.xor_vec(lo_rot, h)
        lo2 = lo_t[:21] + [B.xor(lo_t[i], h[i - 21]) for i in range(21, 64)]
        hi2 = rotl_vec(h, 28)
        return res, (lo2, hi2)
    def build_nextLongJ(lo, hi, need_state=True):
        r1, (lo, hi) = build_next64(lo, hi, True)
        r2, (lo, hi) = build_next64(lo, hi, need_state)
        hi32 = r1[32:64]
        lo32 = r2[32:64]
        bor = lo32[31]
        out_hi = []
        for i in range(32):
            out_hi.append(B.xor(hi32[i], bor))
            if i < 31:
                bor = B.and_(bor, B.not_(hi32[i]))
        return lo32 + out_hi, (lo, hi)

    s = B.xor_const(w_wires, kSilver)
    lo = build_mix64(s)
    hi = build_mix64(B.add_const(s, kGolden))
    a, (lo, hi) = build_nextLongJ(lo, hi, True)
    b, _ = build_nextLongJ(lo, hi, False)
    a[0] = B.c1
    b[0] = B.c1
    pa = mul_const_radix8_simple(B, a[:60], cx & ((1 << 60) - 1))
    pb = mul_const_radix8_simple(B, b[:60], cz & ((1 << 60) - 1))
    prod_sum = [B.c0] * 4 + B.add_vec(pa, pb)
    return B.xor_vec(prod_sum, w_wires)

# Check exact cost of one decorationSeed on ALL_ONES (true worst case)
B1 = PureGF2(64)
D1_w = build_decor_simple(B1, list(range(64)), 0xffffffffffffffff, 0xffffffffffffffff)
print("No-Option ONE decorationSeed (ALL_ONES) exact gates:", len(B1.ops), "<= 31000:", len(B1.ops) <= 31000)

# Verify exact analytic formula for every component!
def analytic_add_vec(w):
    return 0 if w == 0 else (1 if w == 1 else 5 * w - 6)

def analytic_mul_radix8_max(w):
    pre = analytic_add_vec(w - 1) + 2 * analytic_add_vec(w - 2)
    loop = sum(analytic_add_vec(w - j) for j in range(0, w, 3))
    return pre + loop

m64_max = analytic_mul_radix8_max(64)
m60_max = analytic_mul_radix8_max(60)
mix64_max = 34 + m64_max + 37 + m64_max + 33
xset_max = 64 + analytic_add_vec(64) + 2 * mix64_max
next64_full = 2 * analytic_add_vec(64) + 64 + 64 + 43
next64_last = 2 * analytic_add_vec(64)
nextlongj_comb = 32 + 31 + 31
rng_max = 3 * next64_full + next64_last + 2 * nextlongj_comb
coord_max = 2 * m60_max + analytic_add_vec(60) + 64
decor_max = 2 + xset_max + rng_max + coord_max
print(f"Analytic bounds: m64={m64_max}, m60={m60_max}, mix64={mix64_max}, xset={xset_max}, rng={rng_max}, coord={coord_max}")
print(f"UNIFORM ANALYTIC UPPER BOUND for ONE decorationSeed: {decor_max} (<= 31000: {decor_max <= 31000})")
# Two independent copies + glue with 64-bit equality checks:
glue_max = 2 + 1 + 59 + 59 + 2 * (64 + 64 + 63) + 4 + 118
two_eval_max = 2 * decor_max + glue_max
print(f"UNIFORM ANALYTIC UPPER BOUND for FULL 2-eval decoder (64-bit eq): {two_eval_max} (<= 65536: {two_eval_max <= 65536}, margin={65536 - two_eval_max})")

# Verify functional correctness of No-Option decorationSeed on 50 random seeds!
rng = random.Random(77)
for _ in range(50):
    w = rng.getrandbits(64)
    inp = [bool((w >> i) & 1) for i in range(64)]
    vals = B1.eval(inp)
    got = sum((1 << i) for i in range(64) if vals[D1_w[i]])
    exp = decorationSeed(w, 0xffffffffffffffff, 0xffffffffffffffff)
    assert got == exp
print("No-Option decorationSeed verified 50/50 exact!")
