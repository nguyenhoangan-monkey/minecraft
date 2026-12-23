import random

MASK64 = (1 << 64) - 1
MASK60 = (1 << 60) - 1
MASK32 = (1 << 32) - 1

kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1   = 0xbf58476d1ce4e5b9
kMix2   = 0x94d049bb133111eb

# === Exact Python replica of Minecraft/Reference.lean ===
def rotl64(x, r):
    return (((x << r) & MASK64) | (x >> (64 - r))) & MASK64

def mix64_ref(x):
    x = ((x ^ (x >> 30)) * kMix1) & MASK64
    x = ((x ^ (x >> 27)) * kMix2) & MASK64
    return (x ^ (x >> 31)) & MASK64

def xSetSeed_ref(s):
    s = (s ^ kSilver) & MASK64
    return mix64_ref(s), mix64_ref((s + kGolden) & MASK64)

def next64_ref(lo, hi):
    res = (rotl64((lo + hi) & MASK64, 17) + lo) & MASK64
    h = hi ^ lo
    lo2 = (rotl64(lo, 49) ^ h ^ ((h << 21) & MASK64)) & MASK64
    hi2 = rotl64(h, 28)
    return res, (lo2, hi2)

def signExtend32to64(x32):
    x32 &= MASK32
    if (x32 >> 31) & 1:
        return (MASK32 << 32) | x32
    return x32

def nextLongJ_ref(lo, hi):
    r1, (lo, hi) = next64_ref(lo, hi)
    r2, (lo, hi) = next64_ref(lo, hi)
    hi32 = (r1 >> 32) & MASK32
    lo32 = (r2 >> 32) & MASK32
    val = (((signExtend32to64(hi32) << 32) & MASK64) + signExtend32to64(lo32)) & MASK64
    return val, (lo, hi)

def decorationSeed_ref(w, cx, cz):
    lo, hi = xSetSeed_ref(w)
    a, (lo, hi) = nextLongJ_ref(lo, hi)
    b, (lo, hi) = nextLongJ_ref(lo, hi)
    a |= 1
    b |= 1
    return (((16 * cx * a + 16 * cz * b) & MASK64) ^ w) & MASK64

# === Exact GF(2) Straight-Line Program Model matching Cslib.Circuits.Program gf2Sig ===
class Gf2Builder:
    def __init__(self, n_inputs):
        self.n_inputs = n_inputs
        self.gates = []  # list of ('const', b) | ('xor', w1, w2) | ('and', w1, w2)
        self.c0 = self.const(False)
        self.c1 = self.const(True)

    def _emit(self, gate):
        wid = self.n_inputs + len(self.gates)
        self.gates.append(gate)
        return wid

    def const(self, b):
        return self._emit(('const', bool(b)))

    def xor(self, a, b):
        return self._emit(('xor', a, b))

    def and_(self, a, b):
        return self._emit(('and', a, b))

    def eval_trace(self, inp_bits):
        vals = list(inp_bits)
        for g in self.gates:
            if g[0] == 'const':
                vals.append(g[1])
            elif g[0] == 'xor':
                vals.append(vals[g[1]] ^ vals[g[2]])
            elif g[0] == 'and':
                vals.append(vals[g[1]] & vals[g[2]])
        return vals

    def size(self):
        return len(self.gates)

    # --- Bit-vector operations (lists of wire ids, LSB first) ---
    def const_vec(self, w, val):
        return [self.c1 if ((val >> i) & 1) else self.c0 for i in range(w)]

    def xor_vec(self, u, v):
        assert len(u) == len(v)
        return [self.xor(a, b) for a, b in zip(u, v)]

    def rotl_vec(self, v, r):
        w = len(v)
        assert 0 < r < w
        return [v[i + (w - r)] if i < r else v[i - r] for i in range(w)]

    def shr_vec(self, v, k):
        w = len(v)
        return [v[i + k] if i + k < w else self.c0 for i in range(w)]

    def shl_vec(self, v, k):
        w = len(v)
        return [self.c0 if i < k else v[i - k] for i in range(w)]

    def add_vec(self, u, v):
        w = len(u)
        assert len(v) == w
        if w == 0:
            return []
        if w == 1:
            return [self.xor(u[0], v[0])]
        # k = 0: half adder (2 gates)
        s0 = self.xor(u[0], v[0])
        c = self.and_(u[0], v[0])
        out = [s0]
        # 1 <= k <= w - 2: 5-gate full adder
        for k in range(1, w - 1):
            t = self.xor(u[k], c)
            uu = self.xor(v[k], c)
            sk = self.xor(t, v[k])
            tu = self.and_(t, uu)
            c = self.xor(c, tu)
            out.append(sk)
        # k = w - 1: 2 XORs
        out.append(self.xor(self.xor(u[w - 1], v[w - 1]), c))
        return out

    def add_shifted(self, acc, term, shift):
        w = len(acc)
        assert len(term) == w
        if shift >= w:
            return list(acc)
        lo = acc[:shift]
        hi = self.add_vec(acc[shift:], term[:w - shift])
        return lo + hi

    def mul_const_radix8(self, x, c, skip_k0=False):
        w = len(x)
        x1 = list(x)
        x3 = self.add_shifted(x1, x1, 1)
        x5 = self.add_shifted(x1, x1, 2)
        x7 = self.add_shifted(x3, x1, 2)
        m = (w + 2) // 3  # 3*m >= w

        def digit_term_shift(d, j):
            if d == 0: return None, None
            if d == 1: return x1, j
            if d == 2: return x1, j + 1
            if d == 3: return x3, j
            if d == 4: return x1, j + 2
            if d == 5: return x5, j
            if d == 6: return x3, j + 1
            if d == 7: return x7, j
            raise ValueError(d)

        if skip_k0 and m >= 1:
            d0 = c & 7
            u0, sh0 = digit_term_shift(d0, 0)
            if u0 is None:
                acc = [self.c0] * w
            else:
                acc = self.shl_vec(u0, sh0)
            k_start = 1
        else:
            acc = [self.c0] * w
            k_start = 0

        for k in range(k_start, m):
            j = 3 * k
            d = (c >> j) & 7
            u, sh = digit_term_shift(d, j)
            if u is not None:
                acc = self.add_shifted(acc, u, sh)
        return acc

    def mix64_vec(self, x, skip_k0=False):
        x = self.xor_vec(x, self.shr_vec(x, 30))
        x = self.mul_const_radix8(x, kMix1, skip_k0=skip_k0)
        x = self.xor_vec(x, self.shr_vec(x, 27))
        x = self.mul_const_radix8(x, kMix2, skip_k0=skip_k0)
        x = self.xor_vec(x, self.shr_vec(x, 31))
        return x

    def next64_vec(self, lo, hi):
        s1 = self.add_vec(lo, hi)
        res = self.add_vec(self.rotl_vec(s1, 17), lo)
        h = self.xor_vec(hi, lo)
        lo2 = self.xor_vec(self.xor_vec(self.rotl_vec(lo, 49), h), self.shl_vec(h, 21))
        hi2 = self.rotl_vec(h, 28)
        return res, (lo2, hi2)

    def combine_longJ_vec(self, r1, r2):
        hi32 = r1[32:64]
        lo32 = r2[32:64]
        sign_mask = [lo32[31]] * 32
        hi_out = self.add_vec(hi32, sign_mask)
        return lo32 + hi_out

    def decorationSeed_vec(self, w_wires, cx, cz, skip_k0=False):
        s = self.xor_vec(w_wires, self.const_vec(64, kSilver))
        lo = self.mix64_vec(s, skip_k0=skip_k0)
        s_gold = self.add_vec(s, self.const_vec(64, kGolden))
        hi = self.mix64_vec(s_gold, skip_k0=skip_k0)
        r1, (lo, hi) = self.next64_vec(lo, hi)
        r2, (lo, hi) = self.next64_vec(lo, hi)
        a = self.combine_longJ_vec(r1, r2)
        a = [self.c1] + a[1:]  # a ||| 1
        r3, (lo, hi) = self.next64_vec(lo, hi)
        r4, (lo, hi) = self.next64_vec(lo, hi)
        b = self.combine_longJ_vec(r3, r4)
        b = [self.c1] + b[1:]  # b ||| 1
        pa = self.mul_const_radix8(a[:60], cx & MASK60, skip_k0=skip_k0)
        pb = self.mul_const_radix8(b[:60], cz & MASK60, skip_k0=skip_k0)
        sum60 = self.add_vec(pa, pb)
        prod = [self.c0] * 4 + sum60
        return self.xor_vec(prod, w_wires)

# === Analytic Cost Formulas ===
def addCost(w):
    if w == 0: return 0
    if w == 1: return 1
    return 5 * w - 6

def mulConstCost(w, skip_k0=False):
    pre = addCost(max(0, w - 1)) + 2 * addCost(max(0, w - 2))
    m = (w + 2) // 3
    k_start = 1 if (skip_k0 and m >= 1) else 0
    loop = sum(addCost(max(0, w - 3 * k)) for k in range(k_start, m))
    return pre + loop

def totalAnalyticCost(skip_k0=False):
    m64 = mulConstCost(64, skip_k0)
    m60 = mulConstCost(60, skip_k0)
    mix = 3 * 64 + 2 * m64
    xset = 64 + addCost(64) + 2 * mix
    n64 = 2 * addCost(64) + 3 * 64
    comb = addCost(32)
    coord = 2 * m60 + addCost(60) + 64
    return 2 + xset + 4 * n64 + 2 * comb + coord

# === 1. Exhaustive Small-Width Verification (w = 0, 1, 2, 3, 4, 5) ===
print("=== 1. EXHAUSTIVE SMALL-WIDTH CHECKS (add_vec, add_shifted, mul_const_radix8) ===")
for w in range(0, 6):
    mask = (1 << w) - 1
    # Test add_vec exhaustively
    B = Gf2Builder(2 * w)
    u_w = list(range(w))
    v_w = list(range(w, 2 * w))
    g0 = B.size()
    out_w = B.add_vec(u_w, v_w)
    cost = B.size() - g0
    assert cost == addCost(w), f"addCost mismatch at w={w}: {cost} != {addCost(w)}"
    for a in range(1 << w):
        for b in range(1 << w):
            inp = [bool((a >> i) & 1) for i in range(w)] + [bool((b >> i) & 1) for i in range(w)]
            tr = B.eval_trace(inp)
            got = sum((1 << i) for i in range(w) if tr[out_w[i]])
            assert got == ((a + b) & mask), f"add fail w={w}, a={a}, b={b}"
    # Test add_shifted exhaustively for all shifts 0..w+2
    for sh in range(0, w + 3):
        B = Gf2Builder(2 * w)
        g0 = B.size()
        out_w = B.add_shifted(list(range(w)), list(range(w, 2 * w)), sh)
        cost = B.size() - g0
        assert cost == addCost(max(0, w - sh))
        for a in range(1 << w):
            for b in range(1 << w):
                inp = [bool((a >> i) & 1) for i in range(w)] + [bool((b >> i) & 1) for i in range(w)]
                tr = B.eval_trace(inp)
                got = sum((1 << i) for i in range(w) if tr[out_w[i]])
                exp = (a + ((b << sh) & mask)) & mask
                assert got == exp, f"add_shifted fail w={w}, sh={sh}, a={a}, b={b}"
    # Test mul_const_radix8 exhaustively for ALL c in 0..2^w-1, ALL x in 0..2^w-1 (both skip_k0=False and True)
    for skip_k0 in (False, True):
        max_cost = 0
        for c in range(1 << w):
            B = Gf2Builder(w)
            g0 = B.size()
            out_w = B.mul_const_radix8(list(range(w)), c, skip_k0=skip_k0)
            cost = B.size() - g0
            max_cost = max(max_cost, cost)
            assert cost <= mulConstCost(w, skip_k0), f"mul cost {cost} > {mulConstCost(w, skip_k0)} at w={w}, c={c}"
            for x in range(1 << w):
                inp = [bool((x >> i) & 1) for i in range(w)]
                tr = B.eval_trace(inp)
                got = sum((1 << i) for i in range(w) if tr[out_w[i]])
                exp = (x * c) & mask
                assert got == exp, f"mul fail w={w}, c={c}, x={x}, skip_k0={skip_k0}: {got} != {exp}"
        if skip_k0:
            print(f"  w={w}: addCost={addCost(w)}, mulConst(skip_k0=True) max_actual={max_cost} <= analytic={mulConstCost(w, True)} [EXHAUSTIVE OK]")
        else:
            print(f"  w={w}: addCost={addCost(w)}, mulConst(skip_k0=False) max_actual={max_cost} <= analytic={mulConstCost(w, False)} [EXHAUSTIVE OK]")

# === 2. Verify combineLongJ identity on boundary + random cases ===
print("\n=== 2. nextLongJ SIGN-EXTENSION COMBINE CHECKS ===")
boundary32 = [0, 1, 2, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff]
B_comb = Gf2Builder(128)
g0 = B_comb.size()
out_comb = B_comb.combine_longJ_vec(list(range(64)), list(range(64, 128)))
print(f"  combineLongJ exact gates = {B_comb.size() - g0} (analytic addCost(32) = {addCost(32)})")
assert B_comb.size() - g0 == addCost(32)
for hi32 in boundary32:
    for lo32 in boundary32:
        r1 = (hi32 << 32) | 0xdeadbeef
        r2 = (lo32 << 32) | 0xcafebabe
        inp = [bool((r1 >> i) & 1) for i in range(64)] + [bool((r2 >> i) & 1) for i in range(64)]
        tr = B_comb.eval_trace(inp)
        got = sum((1 << i) for i in range(64) if tr[out_comb[i]])
        exp = (((signExtend32to64(hi32) << 32) & MASK64) + signExtend32to64(lo32)) & MASK64
        assert got == exp, f"combineLongJ fail hi32={hex(hi32)}, lo32={hex(lo32)}: {hex(got)} != {hex(exp)}"
print(f"  64/64 boundary pairs exact match!")

# === 3. Full 64-bit decorationSeed Circuit Verification & Uniform Cost Audit ===
print("\n=== 3. FULL 64-BIT decorationSeed CIRCUIT VERIFICATION ===")
for skip_k0 in (False, True):
    print(f"\n  --- Mode: skip_k0={skip_k0} ---")
    print(f"  mulConstCost(64) = {mulConstCost(64, skip_k0)}")
    print(f"  mulConstCost(60) = {mulConstCost(60, skip_k0)}")
    print(f"  Uniform Analytic Bound = {totalAnalyticCost(skip_k0)} (<= 31000: {totalAnalyticCost(skip_k0) <= 31000}, margin = {31000 - totalAnalyticCost(skip_k0)})")
    coord_cases = [
        ("ALL_ONES (worst)", MASK64, MASK64),
        ("ALL_SEVENS_60", 0x0777777777777777, 0x0777777777777777),
        ("ALL_ZEROS", 0, 0),
        ("UNIT_X", 1, 0),
        ("UNIT_Z", 0, 1),
        ("BOTH_ONE", 1, 1),
        ("HIGH_ONLY_2^60", 1 << 60, 1 << 63),
        ("MSB_BOUNDARY", 0x8000000000000001, 0x7fffffffffffffff),
        ("RANDOM_1", 0x123456789abcdef0, 0xfedcba9876543211),
    ]
    rng = random.Random(42)
    test_seeds = [0, 1, MASK64, 1 << 63, kSilver, kGolden, 0x5555555555555555, 0xaaaaaaaaaaaaaaaa] + [rng.getrandbits(64) for _ in range(32)]
    for name, cx, cz in coord_cases:
        B = Gf2Builder(64)
        out_w = B.decorationSeed_vec(list(range(64)), cx, cz, skip_k0=skip_k0)
        sz = B.size()
        assert sz <= totalAnalyticCost(skip_k0) <= 31000
        for w in test_seeds:
            inp = [bool((w >> i) & 1) for i in range(64)]
            tr = B.eval_trace(inp)
            got = sum((1 << i) for i in range(64) if tr[out_w[i]])
            exp = decorationSeed_ref(w, cx, cz)
            assert got == exp, f"MISMATCH on {name}, w={hex(w)}: {hex(got)} != {hex(exp)}"
        print(f"  {name:20s}: actual_gates={sz:5d} <= analytic={totalAnalyticCost(skip_k0):5d} <= 31000 | 40/40 seeds OK")

# === 4. Verify kMix1, kMix2 actual vs worst-case radix-8 cost ===
print("\n=== 4. EXACT RADIX-8 COSTS FOR kMix1, kMix2, AND 0xfffffffffffffff ===")
for name, w, val in [("kMix1", 64, kMix1), ("kMix2", 64, kMix2), ("all_ones_64", 64, MASK64), ("all_ones_60", 60, MASK60)]:
    for skip_k0 in (False, True):
        B = Gf2Builder(w)
        g0 = B.size()
        B.mul_const_radix8(list(range(w)), val, skip_k0=skip_k0)
        c_act = B.size() - g0
        print(f"  {name:12s} (w={w}, skip_k0={str(skip_k0):5s}): actual={c_act:4d}, analytic_max={mulConstCost(w, skip_k0):4d}")
