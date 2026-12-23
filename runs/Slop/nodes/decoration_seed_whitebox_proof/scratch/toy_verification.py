import random
from collections import Counter
from analyze_decor import (
    MASK64, kSilver, kGolden, kMix1, kMix2,
    decorationSeed
)
from gate_count_probe import GF2Builder

# ============================================================
# PART 1: Verify the RREF 2-dim subspace Pigeonhole Theorem
# on toy functions f : BitVec (n+5) -> BitVec (n+5) preserving low 5 bits!
# ============================================================

def test_rref_subspace_theorem(n, num_trials=20):
    """
    n = bit-width of high part (analog of 59 in 64-bit decorationSeed).
    Requires n >= 2.
    For each L in 0..31, f_L : Fin (2^n) -> Fin (2^n).
    RREF 2-dim subspaces of GF(2)^n with pivots at bits 0 and 1:
      D1 = 1 | (u1 << 2),  D2 = 2 | (u2 << 2),  D3 = D1 ^ D2 = 3 | ((u1^u2) << 2)
      for u1, u2 in Fin (2^(n-2)).
    Total choices of (u1, u2): 2^(2n - 4).
    Claim: Any unordered triple {h1, h2, h3} of distinct elements in Fin (2^n)
           belongs to a common coset of V(u1, u2) for AT MOST ONE pair (u1, u2)!
    Therefore: if sum_L sum_y C(|f_L^{-1}(y)|, 3) < 2^(2n-4),
               there EXISTS a global (u1, u2) such that EVERY coset of V(u1, u2)
               in EVERY L has NO 3-way collision!
    """
    rng = random.Random(2026)
    M = 1 << n
    U = 1 << (n - 2)
    num_subspaces = U * U # 2^(2n-4)

    for trial in range(num_trials):
        # Generate random f_L for 4 classes L (or 32 if small)
        num_L = 4 if n >= 7 else 8
        fs = [[rng.randrange(M) for _ in range(M)] for _ in range(num_L)]
        # Count total colliding triples across all L
        K3 = 0
        bad_pairs = set()
        for L in range(num_L):
            fibers = {}
            for h, y in enumerate(fs[L]):
                fibers.setdefault(y, []).append(h)
            for y, hs in fibers.items():
                c = len(hs)
                if c >= 3:
                    K3 += c * (c - 1) * (c - 2) // 6
                    # Enumerate all triples
                    for i in range(c):
                        for j in range(i + 1, c):
                            for k in range(j + 1, c):
                                a, b, d = hs[i], hs[j], hs[k]
                                # Check if they have 3 distinct mod-4 residues
                                r = {a & 3: a, b & 3: b, d & 3: d}
                                if len(r) == 3:
                                    # Determine unique (u1, u2):
                                    # D1 = elem(1)^elem(0) if 0,1 present, else elem(3)^elem(2)
                                    # D2 = elem(2)^elem(0) if 0,2 present, else elem(3)^elem(1)
                                    if 0 in r and 1 in r:
                                        D1 = r[0] ^ r[1]
                                    else:
                                        D1 = r[2] ^ r[3]
                                    if 0 in r and 2 in r:
                                        D2 = r[0] ^ r[2]
                                    else:
                                        D2 = r[1] ^ r[3]
                                    assert (D1 & 3) == 1 and (D2 & 3) == 2
                                    bad_pairs.add((D1 >> 2, D2 >> 2))
        assert len(bad_pairs) <= K3
        if K3 < num_subspaces:
            # Find a good (u1, u2)
            found = None
            for u1 in range(U):
                for u2 in range(U):
                    if (u1, u2) not in bad_pairs:
                        found = (u1, u2)
                        break
                if found is not None:
                    break
            assert found is not None
            u1, u2 = found
            D1 = 1 | (u1 << 2)
            D2 = 2 | (u2 << 2)
            D3 = D1 ^ D2
            # Verify the 2-evaluation decoder covers EVERY h in EVERY L!
            for L in range(num_L):
                f = fs[L]
                for h in range(M):
                    y = f[h]
                    # Compute coset base a (mod 4 == 0)
                    rem = h & 3
                    if rem == 0: a = h
                    elif rem == 1: a = h ^ D1
                    elif rem == 2: a = h ^ D2
                    else: a = h ^ D3
                    assert (a & 3) == 0
                    g_prime = a >> 2
                    # Try sel = 0 and sel = 1
                    outputs = []
                    for sel in (0, 1):
                        x1 = a ^ (D3 if sel else 0)
                        x2 = x1 ^ D1
                        xf = x1 ^ D2
                        if f[x1] == y:
                            out = x1
                        elif f[x2] == y:
                            out = x2
                        else:
                            out = xf
                        outputs.append(out)
                    assert h in outputs, f"MISSED h={h} in L={L}!"
    print(f"RREF 2-eval theorem verified for n={n} ({num_trials} trials, 2^(2n-4)={num_subspaces})")

for n in [4, 5, 6, 7]:
    test_rref_subspace_theorem(n, num_trials=10)

# ============================================================
# PART 2: Build and verify the FULL 64-bit 2-evaluation decoder circuit
# for worst-case (chunkX, chunkZ) and verify gate cost <= 65536!
# ============================================================

def add_decoration_subcircuit(B, w_wires, cx, cz):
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
        sign = lo32[31]
        out_hi = []
        bor = sign
        for i in range(32):
            out_hi.append(B.xor(hi32[i], bor))
            if i < 31:
                bor = B.and_(bor, B.not_(hi32[i]))
        return lo32 + out_hi, (lo, hi)

    s = xor_const(w_wires, kSilver)
    lo = build_mix64(s)
    hi = build_mix64(B.add_const(s, kGolden))
    a, (lo, hi) = build_nextLongJ(lo, hi, True)
    b, _ = build_nextLongJ(lo, hi, False)
    a[0] = B.get_const(True)
    b[0] = B.get_const(True)
    cx60 = cx & ((1 << 60) - 1)
    cz60 = cz & ((1 << 60) - 1)
    pa = B.mul_const_csa(a[:60], cx60, 60)
    pb = B.mul_const_csa(b[:60], cz60, 60)
    prod_sum = [z]*4 + B.add(pa, pb)
    return xor_vec(prod_sum, w_wires)

def build_two_eval_decoder(cx, cz, u1, u2):
    """
    Inputs: 64 bits of o (wires 0..63), 58 bits of g (wires 64..121).
    g[0] = sel (wire 64), g[1..57] = g' (wires 65..121).
    """
    B = GF2Builder(64 + 58)
    o = list(range(64))
    sel = 64
    gprime = list(range(65, 122))
    z = B.get_const(False)

    D1 = ((1 | (u1 << 2)) << 5) & MASK64
    D2 = ((2 | (u2 << 2)) << 5) & MASK64
    D3 = D1 ^ D2
    flip4 = bool(((cx ^ cz) & 1))

    # a = low5(o ^ mask) | (00 << 5) | (gprime << 7)
    a = [o[0], o[1], o[2], o[3], B.not_(o[4]) if flip4 else o[4], z, z] + gprime

    # x1 = a ^ (sel ? D3 : 0)
    x1 = [B.xor(a[i], sel) if ((D3 >> i) & 1) else a[i] for i in range(64)]
    # x2 = x1 ^ D1
    x2 = [B.not_(x1[i]) if ((D1 >> i) & 1) else x1[i] for i in range(64)]

    # Two evaluations of decorationSeed!
    y1 = add_decoration_subcircuit(B, x1, cx, cz)
    y2 = add_decoration_subcircuit(B, x2, cx, cz)

    # Compare y1 == o and y2 == o on bits 5..63 (bits 0..4 match automatically!)
    def eq_high59(y):
        eq = B.get_const(True)
        for i in range(5, 64):
            bit_eq = B.not_(B.xor(y[i], o[i]))
            eq = B.and_(eq, bit_eq)
        return eq

    eq1 = eq_high59(y1)
    eq2 = eq_high59(y2)
    neq1 = B.not_(eq1)
    use1 = B.and_(neq1, eq2)
    use2 = B.and_(neq1, B.not_(eq2))

    # Output = x1 ^ (use1 ? D1 : 0) ^ (use2 ? D2 : 0)
    out = []
    for i in range(64):
        v = x1[i]
        if (D1 >> i) & 1:
            v = B.xor(v, use1)
        if (D2 >> i) & 1:
            v = B.xor(v, use2)
        out.append(v)

    return B, out

cx = 0x5555555555555555
cz = 0xaaaaaaaaaaaaaaaa
u1 = 0x123456789abcdef & ((1 << 57) - 1)
u2 = 0x0fedcba98765432 & ((1 << 57) - 1)
B, out_wires = build_two_eval_decoder(cx, cz, u1, u2)
print(f"FULL 2-evaluation 64-bit decoder gate count: {len(B.ops)} (budget: 65536, margin: {65536 - len(B.ops)})")

# Test completeness on 30 random 64-bit world seeds!
D1 = ((1 | (u1 << 2)) << 5) & MASK64
D2 = ((2 | (u2 << 2)) << 5) & MASK64
D3 = D1 ^ D2
rng = random.Random(999)
ok_count = 0
for _ in range(30):
    w = rng.getrandbits(64)
    o_val = decorationSeed(w, cx, cz)
    h = w >> 5
    rem = h & 3
    if rem == 0: a_val = w
    elif rem == 1: a_val = w ^ D1
    elif rem == 2: a_val = w ^ D2
    else: a_val = w ^ D3
    gprime_val = a_val >> 7
    found_w = False
    for sel_val in (0, 1):
        g_val = sel_val | (gprime_val << 1)
        inp = [bool((o_val >> i) & 1) for i in range(64)] + [bool((g_val >> i) & 1) for i in range(58)]
        vals = B.eval(inp)
        got = sum((1 << i) for i in range(64) if vals[out_wires[i]])
        if got == w:
            found_w = True
    assert found_w, f"Failed on w={hex(w)}"
    ok_count += 1
print(f"Verified 2-evaluation 64-bit decoder recovers {ok_count}/30 random world seeds!")
