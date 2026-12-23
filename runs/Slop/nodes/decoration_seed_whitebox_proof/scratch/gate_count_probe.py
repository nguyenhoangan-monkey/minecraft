import random
from analyze_decor import (
    MASK64, kSilver, kGolden, kMix1, kMix2,
    mix64, xSetSeed, next64, nextLongJ, rngPair, decorationSeed
)

class GF2Builder:
    def __init__(self, n_inputs):
        self.n_inputs = n_inputs
        self.ops = [] # list of ('const', b) | ('xor', a, b) | ('and', a, b)
        self.const0 = None
        self.const1 = None

    def get_const(self, b):
        if b:
            if self.const1 is None:
                self.const1 = self.n_inputs + len(self.ops)
                self.ops.append(('const', True))
            return self.const1
        else:
            if self.const0 is None:
                self.const0 = self.n_inputs + len(self.ops)
                self.ops.append(('const', False))
            return self.const0

    def xor(self, a, b):
        if a == self.const0: return b
        if b == self.const0: return a
        if a == b: return self.get_const(False)
        idx = self.n_inputs + len(self.ops)
        self.ops.append(('xor', a, b))
        return idx

    def and_(self, a, b):
        if a == self.const0 or b == self.const0: return self.get_const(False)
        if a == self.const1: return b
        if b == self.const1: return a
        if a == b: return a
        idx = self.n_inputs + len(self.ops)
        self.ops.append(('and', a, b))
        return idx

    def not_(self, a):
        return self.xor(a, self.get_const(True))

    def or_(self, a, b):
        # a | b = a ^ b ^ (a & b)
        return self.xor(self.xor(a, b), self.and_(a, b))

    def mux(self, sel, if_true, if_false):
        # if_false ^ (sel & (if_true ^ if_false))
        return self.xor(if_false, self.and_(sel, self.xor(if_true, if_false)))

    def full_adder(self, a, b, c):
        # 5 gates: t = a ^ c, u = b ^ c, s = t ^ b, cout = c ^ (t & u)
        t = self.xor(a, c)
        u = self.xor(b, c)
        s = self.xor(t, b)
        cout = self.xor(c, self.and_(t, u))
        return s, cout

    def half_adder(self, a, b):
        return self.xor(a, b), self.and_(a, b)

    def add(self, xs, ys):
        # ripple-carry adder for bit-lists xs, ys of same length
        w = len(xs)
        out = []
        c = self.get_const(False)
        for i in range(w):
            if i == 0:
                s, c = self.half_adder(xs[i], ys[i])
            elif i == w - 1:
                s = self.xor(self.xor(xs[i], ys[i]), c)
            else:
                s, c = self.full_adder(xs[i], ys[i], c)
            out.append(s)
        return out

    def add_const(self, xs, val):
        w = len(xs)
        out = []
        c = self.get_const(False)
        for i in range(w):
            bit = (val >> i) & 1
            if i == 0:
                if bit:
                    out.append(self.not_(xs[0]))
                    c = xs[0]
                else:
                    out.append(xs[0])
                    c = self.get_const(False)
            elif i == w - 1:
                s = self.xor(xs[i], c)
                if bit: s = self.not_(s)
                out.append(s)
            else:
                if bit == 0:
                    s, c = self.half_adder(xs[i], c)
                    out.append(s)
                else:
                    # s = xs[i] ^ c ^ 1, cout = xs[i] | c = xs[i] ^ c ^ (xs[i] & c)
                    t = self.xor(xs[i], c)
                    s = self.not_(t)
                    c = self.xor(t, self.and_(xs[i], c))
                    out.append(s)
        return out

    def neg(self, xs):
        # -x = (~x) + 1
        inv = [self.not_(b) for b in xs]
        return self.add_const(inv, 1)

    def sub(self, xs, ys):
        # xs - ys = xs + (~ys) + 1
        w = len(xs)
        out = []
        c = self.get_const(True)
        for i in range(w):
            ny = self.not_(ys[i])
            if i == w - 1:
                s = self.xor(self.xor(xs[i], ny), c)
            else:
                s, c = self.full_adder(xs[i], ny, c)
            out.append(s)
        return out

    def mul_const_csa(self, xs, c, width=64):
        # Radix-8 precomputation: compute x, 3x, 5x, 7x using 3 adders!
        # Then accumulate via column carry-save reduction (Wallace/Dadda tree)!
        z = self.get_const(False)
        def shl(v, k):
            if k == 0: return v[:width]
            return [z]*min(k, width) + v[:max(0, width - k)]
        x1 = xs[:width]
        x3 = self.add(x1, shl(x1, 1))
        x5 = self.add(x1, shl(x1, 2))
        x7 = self.sub(shl(x1, 3), x1) # or x3 + (x1 << 2)
        table = {1: x1, 3: x3, 5: x5, 7: x7}
        cols = [[] for _ in range(width)]
        for j in range(0, width, 3):
            d = (c >> j) & 7
            if d == 0: continue
            shift = j
            while d % 2 == 0:
                d >>= 1
                shift += 1
            vec = table[d]
            for i in range(width - shift):
                cols[i + shift].append(vec[i])
        # Reduce each column to at most 2 bits using full/half adders
        changed = True
        while changed:
            changed = False
            for i in range(width):
                while len(cols[i]) >= 3:
                    changed = True
                    a = cols[i].pop(0)
                    b = cols[i].pop(0)
                    cin = cols[i].pop(0)
                    if i + 1 < width:
                        s, cout = self.full_adder(a, b, cin)
                        cols[i].append(s)
                        cols[i + 1].append(cout)
                    else:
                        cols[i].append(self.xor(self.xor(a, b), cin))
        # Final CPA
        rowA = [cols[i][0] if len(cols[i]) >= 1 else z for i in range(width)]
        rowB = [cols[i][1] if len(cols[i]) >= 2 else z for i in range(width)]
        return self.add(rowA, rowB)

    def eval(self, inp_bits):
        vals = list(inp_bits)
        for op in self.ops:
            if op[0] == 'const':
                vals.append(op[1])
            elif op[0] == 'xor':
                vals.append(vals[op[1]] ^ vals[op[2]])
            elif op[0] == 'and':
                vals.append(vals[op[1]] & vals[op[2]])
        return vals

def build_decoration_circuit(cx, cz):
    B = GF2Builder(64)
    w = list(range(64))
    z = B.get_const(False)

    def xor_const(v, c):
        return [B.not_(v[i]) if ((c >> i) & 1) else v[i] for i in range(64)]

    def xor_vec(u, v):
        return [B.xor(u[i], v[i]) for i in range(64)]

    def shr(v, k):
        return v[k:] + [z]*k

    def shl(v, k):
        return [z]*k + v[:64-k]

    def rotl_vec(v, r):
        return v[64-r:] + v[:64-r]

    def build_mix64(x):
        x = xor_vec(x, shr(x, 30))
        x = B.mul_const_csa(x, kMix1, 64)
        x = xor_vec(x, shr(x, 27))
        x = B.mul_const_csa(x, kMix2, 64)
        x = xor_vec(x, shr(x, 31))
        return x

    g0 = len(B.ops)
    s = xor_const(w, kSilver)
    lo = build_mix64(s)
    g_mix1 = len(B.ops)
    hi = build_mix64(B.add_const(s, kGolden))
    g_setseed = len(B.ops)

    def build_next64(lo, hi, need_state=True):
        s1 = B.add(lo, hi)
        res = B.add(rotl_vec(s1, 17), lo)
        if not need_state:
            return res, (lo, hi)
        h = xor_vec(hi, lo)
        lo2 = xor_vec(xor_vec(rotl_vec(lo, 49), h), shl(h, 21))
        hi2 = rotl_vec(h, 28)
        return res, (lo2, hi2)

    def build_nextLongJ(lo, hi, need_state=True):
        r1, (lo, hi) = build_next64(lo, hi, True)
        r2, (lo, hi) = build_next64(lo, hi, need_state)
        hi32 = r1[32:64]
        lo32 = r2[32:64]
        # signExtend(hi32)<<32 + signExtend(lo32) = (hi32 - lo32[31]) << 32 | lo32
        sign = lo32[31]
        # subtract sign (0 or 1) from hi32: hi32 + (-sign)
        # borrowing: bit i flips if sign=1 and all lower bits of hi32 are 0
        # i.e. borrow_0 = sign, out_i = hi32_i ^ borrow_i, borrow_{i+1} = borrow_i & (~hi32_i)
        out_hi = []
        bor = sign
        for i in range(32):
            out_hi.append(B.xor(hi32[i], bor))
            if i < 31:
                bor = B.and_(bor, B.not_(hi32[i]))
        return lo32 + out_hi, (lo, hi)

    a, (lo, hi) = build_nextLongJ(lo, hi, True)
    b, _ = build_nextLongJ(lo, hi, False)
    a[0] = B.get_const(True)
    b[0] = B.get_const(True)
    g_rng = len(B.ops)

    # 16 * cx * a + 16 * cz * b (only need bottom 60 bits of cx*a and cz*b, shifted left by 4)
    cx60 = cx & ((1 << 60) - 1)
    cz60 = cz & ((1 << 60) - 1)
    pa = B.mul_const_csa(a[:60], cx60, 60)
    pb = B.mul_const_csa(b[:60], cz60, 60)
    prod_sum = [z]*4 + B.add(pa, pb)
    D = xor_vec(prod_sum, w)
    g_total = len(B.ops)

    return B, D, (g_mix1 - g0, g_setseed - g0, g_rng - g_setseed, g_total - g_rng, g_total)

# Test on worst-case dense chunkX, chunkZ!
cx_dense = 0x5555555555555555
cz_dense = 0xaaaaaaaaaaaaaaaa
B, D_wires, stats = build_decoration_circuit(cx_dense, cz_dense)
print("Gate counts (mix1, xSetSeed, rngPair, coordMulAddXor, TOTAL):", stats)

# Verify correctness on 50 random seeds!
rng = random.Random(123)
all_ok = True
for _ in range(50):
    w = rng.getrandbits(64)
    inp = [bool((w >> i) & 1) for i in range(64)]
    vals = B.eval(inp)
    got = sum((1 << i) for i in range(64) if vals[D_wires[i]])
    exp = decorationSeed(w, cx_dense, cz_dense)
    if got != exp:
        print("MISMATCH!", hex(w), hex(got), hex(exp))
        all_ok = False
        break
print("Circuit verification (50 random seeds):", all_ok)
