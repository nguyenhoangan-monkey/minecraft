import random
from analyze_decor import (
    MASK64, kSilver, kGolden, kMix1, kMix2,
    mix64, xSetSeed, next64, nextLongJ, rngPair, decorationSeed
)

class PureGF2:
    """
    Exact 1-to-1 model of Cslib.Circuits.Circuit affineLUTSig with ONLY Gf2Op gates
    (every gate costs 1 in affineLUTCost; NO constant-folding shortcuts so our
    analytic upper bound matches the Lean proof verbatim!).
    """
    def __init__(self, n_inputs):
        self.n_inputs = n_inputs
        self.ops = []
        # Allocate 2 shared constants: false (0) and true (1)
        self.c0 = self._add(('const', False))
        self.c1 = self._add(('const', True))

    def _add(self, op):
        idx = self.n_inputs + len(self.ops)
        self.ops.append(op)
        return idx

    def xor(self, a, b):
        return self._add(('xor', a, b))

    def and_(self, a, b):
        return self._add(('and', a, b))

    def not_(self, a):
        return self.xor(a, self.c1)

    def full_adder(self, a, b, cin):
        # 5 gates: t = a ^ cin, u = b ^ cin, s = t ^ b, cout = cin ^ (t & u)
        t = self.xor(a, cin)
        u = self.xor(b, cin)
        s = self.xor(t, b)
        cout = self.xor(cin, self.and_(t, u))
        return s, cout

    def half_adder(self, a, b):
        # 2 gates
        return self.xor(a, b), self.and_(a, b)

    def add_vec(self, xs, ys):
        # Ripple-carry addition of two w-bit vectors (w >= 2):
        # i = 0: half adder (2 gates)
        # 0 < i < w-1: full adder (5 gates each) -> 5*(w-2) gates
        # i = w-1: 2 xors (2 gates)
        # Total = 5*w - 6 gates! (For w=1: 1 gate; w=0: 0 gates)
        w = len(xs)
        if w == 0: return []
        if w == 1: return [self.xor(xs[0], ys[0])]
        out = []
        s, c = self.half_adder(xs[0], ys[0])
        out.append(s)
        for i in range(1, w - 1):
            s, c = self.full_adder(xs[i], ys[i], c)
            out.append(s)
        out.append(self.xor(self.xor(xs[w - 1], ys[w - 1]), c))
        return out

    def add_shifted(self, acc, term, shift):
        # Add (term << shift) into acc of length w:
        # Bits 0..shift-1 unchanged (0 gates!).
        # Bits shift..w-1 added via add_vec of width (w - shift):
        # Cost <= 5*(w - shift) gates!
        w = len(acc)
        if shift >= w:
            return list(acc)
        lo = acc[:shift]
        hi = self.add_vec(acc[shift:], term[:w - shift])
        return lo + hi

    def add_const(self, xs, val):
        # Simple ripple-carry add_vec with constant bits: <= 5*w gates
        cvec = [self.c1 if ((val >> i) & 1) else self.c0 for i in range(len(xs))]
        return self.add_vec(xs, cvec)

    def xor_const(self, xs, val):
        # <= w gates (1 xor per set bit)
        return [self.not_(xs[i]) if ((val >> i) & 1) else xs[i] for i in range(len(xs))]

    def xor_vec(self, xs, ys):
        return [self.xor(xs[i], ys[i]) for i in range(len(xs))]

    def mul_const_radix8(self, xs, c):
        """
        Dead-simple radix-8 constant multiplication of w-bit vector xs by constant c.
        Precomputes:
          x1 = xs
          x3 = xs + (xs << 1)
          x5 = xs + (xs << 2)
          x7 = x3 + (xs << 2)
        (3 add_shifted calls! Cost <= 5*(w-1) + 5*(w-2) + 5*(w-2) = 15*w - 25 gates!)
        Then for j = 0, 3, 6, ... < w:
          let d = (c >> j) & 7
          if d != 0:
            factor out powers of 2: d = odd_d * 2^tz (tz in {0, 1, 2})
            add (table[odd_d] << (j + tz)) into acc!
            (First nonzero term just sets acc without adding!)
        """
        w = len(xs)
        x1 = list(xs)
        x3 = self.add_shifted(x1, x1, 1)
        x5 = self.add_shifted(x1, x1, 2)
        x7 = self.add_shifted(x3, x1, 2)
        table = {1: x1, 3: x3, 5: x5, 7: x7}
        acc = None
        for j in range(0, w, 3):
            d = (c >> j) & 7
            if d == 0:
                continue
            tz = 0
            while (d & 1) == 0:
                d >>= 1
                tz += 1
            shift = j + tz
            if shift >= w:
                continue
            vec = table[d]
            if acc is None:
                acc = [self.c0] * shift + vec[:w - shift]
            else:
                acc = self.add_shifted(acc, vec, shift)
        if acc is None:
            return [self.c0] * w
        return acc

    def eval(self, inp):
        vals = list(inp)
        for op in self.ops:
            if op[0] == 'const':
                vals.append(op[1])
            elif op[0] == 'xor':
                vals.append(vals[op[1]] ^ vals[op[2]])
            elif op[0] == 'and':
                vals.append(vals[op[1]] & vals[op[2]])
        return vals

def build_decor_pure(B, w_wires, cx, cz):
    def shr(v, k):
        return v[k:] + [B.c0] * k
    def shl(v, k):
        return [B.c0] * k + v[:64 - k]
    def rotl_vec(v, r):
        return v[64 - r:] + v[:64 - r]
    def build_mix64(x):
        # x ^ (x >>> 30) only needs 34 xors (bits 34..63 unchanged!)
        x = [B.xor(x[i], x[i + 30]) for i in range(34)] + x[34:]
        x = B.mul_const_radix8(x, kMix1)
        x = [B.xor(x[i], x[i + 27]) for i in range(37)] + x[37:]
        x = B.mul_const_radix8(x, kMix2)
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
        # lo2 = lo_t ^ (h << 21): bits 0..20 unchanged, bits 21..63 xored with h[0..42]
        lo2 = lo_t[:21] + [B.xor(lo_t[i], h[i - 21]) for i in range(21, 64)]
        hi2 = rotl_vec(h, 28)
        return res, (lo2, hi2)
    def build_nextLongJ(lo, hi, need_state=True):
        r1, (lo, hi) = build_next64(lo, hi, True)
        r2, (lo, hi) = build_next64(lo, hi, need_state)
        hi32 = r1[32:64]
        lo32 = r2[32:64]
        # (hi32.signExtend 64 <<< 32) + lo32.signExtend 64
        # = lo32 ++ (hi32 - sign(lo32))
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
    pa = B.mul_const_radix8(a[:60], cx & ((1 << 60) - 1))
    pb = B.mul_const_radix8(b[:60], cz & ((1 << 60) - 1))
    prod_sum = [B.c0] * 4 + B.add_vec(pa, pb)
    return B.xor_vec(prod_sum, w_wires)

def build_decoder_pure(cx, cz, u1, u2):
    B = PureGF2(64 + 58)
    o = list(range(64))
    sel = 64
    gprime = list(range(65, 122))

    D1 = ((1 | (u1 << 2)) << 5) & MASK64
    D2 = ((2 | (u2 << 2)) << 5) & MASK64
    D3 = D1 ^ D2
    flip4 = bool((cx ^ cz) & 1)

    a = [o[0], o[1], o[2], o[3], B.not_(o[4]) if flip4 else o[4], B.c0, B.c0] + gprime
    x1 = [B.xor(a[i], sel) if ((D3 >> i) & 1) else a[i] for i in range(64)]
    x2 = [B.not_(x1[i]) if ((D1 >> i) & 1) else x1[i] for i in range(64)]

    g_before = len(B.ops)
    y1 = build_decor_pure(B, x1, cx, cz)
    g_one = len(B.ops) - g_before
    y2 = build_decor_pure(B, x2, cx, cz)

    def eq_high59(y):
        eq = B.not_(B.xor(y[5], o[5]))
        for i in range(6, 64):
            bit_eq = B.not_(B.xor(y[i], o[i]))
            eq = B.and_(eq, bit_eq)
        return eq

    eq1 = eq_high59(y1)
    eq2 = eq_high59(y2)
    neq1 = B.not_(eq1)
    use1 = B.and_(neq1, eq2)
    use2 = B.and_(neq1, B.not_(eq2))

    out = []
    for i in range(64):
        v = x1[i]
        if (D1 >> i) & 1:
            v = B.xor(v, use1)
        if (D2 >> i) & 1:
            v = B.xor(v, use2)
        out.append(v)

    return B, out, g_one

# Test worst-case parameters!
test_cases = [
    ("ALL_ONES (TRUE WORST CASE)", 0xffffffffffffffff, 0xffffffffffffffff, (1<<57)-1, (1<<57)-1),
    ("ALT_BITS", 0x5555555555555555, 0xaaaaaaaaaaaaaaaa, (1<<57)-1, (1<<57)-1),
    ("ODD_DIGITS_111_777", 0x1111111111111111, 0x7777777777777777, (1<<57)-1, (1<<57)-1),
    ("1_0", 1, 0, 0, 0),
    ("0_1", 0, 1, 0, 0),
    ("1_1", 1, 1, (1<<57)-1, 0),
    ("0_0", 0, 0, 0, 0),
]

rng = random.Random(2026)
for name, cx, cz, u1, u2 in test_cases:
    B, out_wires, g_one = build_decoder_pure(cx, cz, u1, u2)
    total = len(B.ops)
    assert total <= 65536, f"EXCEEDED BUDGET on {name}: {total}"
    # Verify on 20 random world seeds!
    D1 = ((1 | (u1 << 2)) << 5) & MASK64
    D2 = ((2 | (u2 << 2)) << 5) & MASK64
    D3 = D1 ^ D2
    for _ in range(20):
        w = rng.getrandbits(64)
        o_val = decorationSeed(w, cx, cz)
        rem = (w >> 5) & 3
        if rem == 0: a_val = w
        elif rem == 1: a_val = w ^ D1
        elif rem == 2: a_val = w ^ D2
        else: a_val = w ^ D3
        gprime_val = a_val >> 7
        found = False
        for sel_val in (0, 1):
            g_val = sel_val | (gprime_val << 1)
            inp = [bool((o_val >> i) & 1) for i in range(64)] + [bool((g_val >> i) & 1) for i in range(58)]
            vals = B.eval(inp)
            got = sum((1 << i) for i in range(64) if vals[out_wires[i]])
            if got == w:
                found = True
        assert found, f"Failed recovery on {name}, w={hex(w)}"
    print(f"{name:28s}: one_decor={g_one:5d}, total={total:5d} (margin={65536-total:5d}) -- 20/20 OK")
