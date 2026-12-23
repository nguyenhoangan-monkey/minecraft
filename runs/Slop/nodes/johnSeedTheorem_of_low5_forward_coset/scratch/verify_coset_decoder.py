#!/usr/bin/env python3
"""
Exact verification of the circuit combinators, cost bounds, bit identities,
and completeness proof for `johnSeedTheorem_of_low5_forward_coset`.
"""

import random

MASK64 = (1 << 64) - 1
MASK57 = (1 << 57) - 1

def get_lsb(x: int, j: int) -> bool:
    return bool((x >> j) & 1)

def bv_of_fn(bits: list[bool]) -> int:
    val = 0
    for i, b in enumerate(bits):
        if b:
            val |= (1 << i)
    return val

# --- Exact Cslib.Circuits.Circuit mirror (with affineLUTCost) ---

class Circuit:
    """Represents a LUTCircuit n m with exact evaluation function and exact affineLUTCost."""
    def __init__(self, n: int, m: int, cost: int, eval_fn):
        self.n = n
        self.m = m
        self.cost = cost
        self.eval_fn = eval_fn

    def eval(self, x: list[bool]) -> list[bool]:
        assert len(x) == self.n, f"Expected {self.n} inputs, got {len(x)}"
        out = self.eval_fn(x)
        assert len(out) == self.m, f"Expected {self.m} outputs, got {len(out)}"
        return out

    def map_inputs(self, new_n: int, sel_fn) -> "Circuit":
        # (c.mapInputs f).eval x = c.eval (x o f), cost unchanged
        def new_eval(x):
            mapped = [x[sel_fn(i)] for i in range(self.n)]
            return self.eval(mapped)
        return Circuit(new_n, self.m, self.cost, new_eval)

    def append(self, other: "Circuit") -> "Circuit":
        assert self.n == other.n
        return Circuit(self.n, self.m + other.m, self.cost + other.cost,
                       lambda x: self.eval(x) + other.eval(x))

    def comp(self, first: "Circuit") -> "Circuit":
        # self.comp first: feeds outputs of first into self
        assert first.m == self.n
        return Circuit(first.n, self.m, first.cost + self.cost,
                       lambda x: self.eval(first.eval(x)))

def wiring(n: int, m: int, sel_fn) -> Circuit:
    return Circuit(n, m, 0, lambda x: [x[sel_fn(j)] for j in range(m)])

def const_bit(n: int, b: bool) -> Circuit:
    return Circuit(n, 1, 1, lambda x: [b])

xor_bit = Circuit(2, 1, 1, lambda x: [x[0] ^ x[1]])
and_bit = Circuit(2, 1, 1, lambda x: [x[0] and x[1]])
not_bit = xor_bit.comp(const_bit(1, True).append(wiring(1, 1, lambda i: i)))
xnor_bit = not_bit.comp(xor_bit)

assert not_bit.cost == 2
assert xnor_bit.cost == 3
for b in (False, True):
    assert not_bit.eval([b]) == [not b]
for a in (False, True):
    for b in (False, True):
        assert xnor_bit.eval([a, b]) == [a == b]

def circuit_of_vec(n: int, cs: list[Circuit]) -> Circuit:
    res = wiring(n, 0, lambda j: 0)
    for c in cs:
        assert c.n == n and c.m == 1
        res = res.append(c)
    return res

def and_all(n: int) -> Circuit:
    if n == 0:
        return const_bit(0, True)
    prev = and_all(n - 1).map_inputs(n, lambda i: i)
    last = wiring(n, 1, lambda _: n - 1)
    return and_bit.comp(prev.append(last))

def vec_eq(n: int) -> Circuit:
    cs = [xnor_bit.map_inputs(n + n, lambda a, j=j: j if a == 0 else n + j)
          for j in range(n)]
    return circuit_of_vec(n + n, cs)

def eq_circuit(n: int) -> Circuit:
    return and_all(n).comp(vec_eq(n))

def xor_const_circuit(mask: int) -> Circuit:
    cs = []
    for j in range(64):
        if get_lsb(mask, j):
            cs.append(not_bit.map_inputs(64, lambda _, j=j: j))
        else:
            cs.append(wiring(64, 1, lambda _, j=j: j))
    return circuit_of_vec(64, cs)

def sel3_bit(b1: bool, b2: bool) -> Circuit:
    # inputs: [x, eq1, eq2]
    if not b1 and not b2:
        return wiring(3, 1, lambda _: 0)
    elif b1 and b2:
        # x ^ (!eq1)
        return xor_bit.comp(wiring(3, 1, lambda _: 0).append(not_bit.map_inputs(3, lambda _: 1)))
    elif b1 and not b2:
        # x ^ (!eq1 & eq2)
        ctrl = and_bit.comp(not_bit.map_inputs(3, lambda _: 1).append(wiring(3, 1, lambda _: 2)))
        return xor_bit.comp(wiring(3, 1, lambda _: 0).append(ctrl))
    else: # not b1 and b2
        # x ^ (!eq1 & !eq2)
        ctrl = and_bit.comp(not_bit.map_inputs(3, lambda _: 1).append(not_bit.map_inputs(3, lambda _: 2)))
        return xor_bit.comp(wiring(3, 1, lambda _: 0).append(ctrl))

# Verify sel3_bit exhaustively on all 32 cases
for b1 in (False, True):
    for b2 in (False, True):
        c = sel3_bit(b1, b2)
        assert c.cost <= 6
        for x in (False, True):
            for eq1 in (False, True):
                for eq2 in (False, True):
                    expected = x if eq1 else ((x ^ b1) if eq2 else (x ^ b2))
                    assert c.eval([x, eq1, eq2]) == [expected], (b1, b2, x, eq1, eq2)
print("[PASS] sel3_bit verified exhaustively on all 32 truth-table rows; costs:",
      {(b1, b2): sel3_bit(b1, b2).cost for b1 in (False, True) for b2 in (False, True)})

# --- Exact rrefD1, rrefD2, rrefCoset, cosetBase, cosetDecode ---

def rref_d1(u1: int) -> int:
    assert 0 <= u1 < (1 << 57)
    return ((1 + 4 * u1) << 5) & MASK64

def rref_d2(u2: int) -> int:
    assert 0 <= u2 < (1 << 57)
    return ((2 + 4 * u2) << 5) & MASK64

def rref_coset(a: int, u1: int, u2: int) -> set[int]:
    d1, d2 = rref_d1(u1), rref_d2(u2)
    return {a, a ^ d1, a ^ d2, a ^ (d1 ^ d2)}

def coset_base(flip4: bool, o: int, g: int) -> int:
    assert 0 <= g < (1 << 58)
    bits = []
    for j in range(64):
        if j < 5:
            bits.append(get_lsb(o, j) ^ ((j == 4) and flip4))
        elif j < 7:
            bits.append(False)
        else:
            bits.append(get_lsb(g, j - 6))
    return bv_of_fn(bits)

def coset_decode(f, flip4: bool, u1: int, u2: int, o: int, g: int) -> int:
    a = coset_base(flip4, o, g)
    d1 = rref_d1(u1)
    d2 = rref_d2(u2)
    d3 = d1 ^ d2
    x1 = (a ^ d3) if get_lsb(g, 0) else a
    x2 = x1 ^ d1
    xf = x1 ^ d2
    if f(x1) == o:
        return x1
    elif f(x2) == o:
        return x2
    else:
        return xf

# --- Full Decoder Circuit Construction ---

def prep_x1(flip4: bool, u1: int, u2: int) -> Circuit:
    d3 = rref_d1(u1) ^ rref_d2(u2)
    cs = []
    for j in range(64):
        if j < 5:
            if j == 4 and flip4:
                cs.append(not_bit.map_inputs(122, lambda _, j=j: j))
            else:
                cs.append(wiring(122, 1, lambda _, j=j: j))
        elif j < 7:
            # wire 64 = sel = g.testBit 0
            cs.append(wiring(122, 1, lambda _: 64))
        else:
            # wire 64 + (j - 6) = g.testBit (j - 6)
            if get_lsb(d3, j):
                cs.append(xor_bit.map_inputs(122, lambda a, j=j: (64 + (j - 6)) if a == 0 else 64))
            else:
                cs.append(wiring(122, 1, lambda _, j=j: 64 + (j - 6)))
    return circuit_of_vec(122, cs)

def build_full_decoder_circuit(fwd_circuit: Circuit, flip4: bool, u1: int, u2: int) -> Circuit:
    d1 = rref_d1(u1)
    d2 = rref_d2(u2)

    # Stage 1: 122 -> 192 = (o, x1, x2)
    c_o = wiring(122, 64, lambda i: i)
    c_x1 = prep_x1(flip4, u1, u2)
    c_x2 = xor_const_circuit(d1).comp(c_x1)
    stage1 = c_o.append(c_x1.append(c_x2))

    # Stage 2: 192 -> 256 = (o, x1, y1, y2)
    # input is o (0..63), x1 (64..127), x2 (128..191)
    pass_o_x1 = wiring(192, 128, lambda i: i)
    c_y1 = fwd_circuit.map_inputs(192, lambda i: 64 + i)
    c_y2 = fwd_circuit.map_inputs(192, lambda i: 128 + i)
    stage2 = pass_o_x1.append(c_y1.append(c_y2))

    # Stage 3a: 256 -> 66 = (x1, eq1, eq2)
    # input is o (0..63), x1 (64..127), y1 (128..191), y2 (192..255)
    pass_x1 = wiring(256, 64, lambda i: 64 + i)
    eq64 = eq_circuit(64)
    c_eq1 = eq64.map_inputs(256, lambda i: i if i < 64 else 128 + (i - 64))
    c_eq2 = eq64.map_inputs(256, lambda i: i if i < 64 else 192 + (i - 64))
    stage3a = pass_x1.append(c_eq1.append(c_eq2))

    # Stage 3b: 66 -> 64
    # input is x1 (0..63), eq1 (64), eq2 (65)
    cs_sel = [
        sel3_bit(get_lsb(d1, j), get_lsb(d2, j)).map_inputs(
            66, lambda a, j=j: j if a == 0 else (64 if a == 1 else 65)
        )
        for j in range(64)
    ]
    stage3b = circuit_of_vec(66, cs_sel)

    return stage3b.comp(stage3a.comp(stage2.comp(stage1)))

# --- Test 1: Gate Cost Bounds across Extremal & Random (flip4, u1, u2) ---
dummy_fwd_cost = 31000
print("\n--- Gate Cost Verification (assuming worst-case forward circuit cost = 31,000) ---")
cost_cases = [
    ("All zeros, flip4=False", False, 0, 0),
    ("All zeros, flip4=True", True, 0, 0),
    ("u1=all1, u2=0, flip4=True", True, MASK57, 0),
    ("u1=0, u2=all1, flip4=True", True, 0, MASK57),
    ("u1=all1, u2=all1, flip4=True", True, MASK57, MASK57),
    ("Alternating u1=0x55.., u2=0xaa..", True, 0x155555555555555, 0x0aaaaaaaaaaaaaa),
]
max_observed = 0
for label, fl4, u1, u2 in cost_cases:
    fwd = Circuit(64, 64, dummy_fwd_cost, lambda x: x)
    dec = build_full_decoder_circuit(fwd, fl4, u1, u2)
    max_observed = max(max_observed, dec.cost)
    assert dec.cost <= 63282 <= 65536
    print(f"  {label:35s} -> exact cost = {dec.cost:5d} (margin below 65536: +{65536 - dec.cost})")

# --- Test 2: Exact Circuit vs Mathematical Decoder Equivalence (including edge cases) ---
print("\n--- Exact Bit-for-Bit Circuit Equivalence Test ---")
rng = random.Random(42)

def make_test_f(flip4: bool, kind: str):
    # All functions satisfy hf_low: (f w)[j] ^ (j==4 & flip4) = w[j] for j < 5
    if kind == "identity_mask":
        return lambda w: w ^ (16 if flip4 else 0)
    elif kind == "2to1_collide_bit5":
        # Collides w and w ^ (1<<5): maps bit 5 to 0, scrambles upper bits
        def f(w):
            low = (w & 31) ^ (16 if flip4 else 0)
            hi = (w >> 6) & ((1 << 58) - 1)
            # bijective on hi, collapses bit 5 -> exact 2-to-1!
            hi_out = ((hi * 0x123456789abcdef1) ^ (hi >> 17)) & ((1 << 58) - 1)
            return low | (hi_out << 6)
        return f
    elif kind == "constant_high":
        # Violates hu (all coset elements collide) — still test circuit == coset_decode!
        return lambda w: (w & 31) ^ (16 if flip4 else 0)
    elif kind == "pseudo_random":
        def f(w):
            low = (w & 31) ^ (16 if flip4 else 0)
            x = ((w ^ 0x6a09e667f3bcc909) * 0xbf58476d1ce4e5b9) & MASK64
            x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & MASK64
            return low | (x & ~31 & MASK64)
        return f

for flip4 in (False, True):
    for kind in ("identity_mask", "2to1_collide_bit5", "constant_high", "pseudo_random"):
        f = make_test_f(flip4, kind)
        fwd = Circuit(64, 64, 31000, lambda bits, f=f: [get_lsb(f(bv_of_fn(bits)), j) for j in range(64)])
        for u1, u2 in [(0, 0), (MASK57, 0), (0, MASK57), (MASK57, MASK57),
                       (rng.getrandbits(57), rng.getrandbits(57))]:
            dec_circ = build_full_decoder_circuit(fwd, flip4, u1, u2)
            assert dec_circ.cost <= 65536
            test_pairs = [
                (0, 0), (0, 1), (MASK64, (1 << 58) - 1), (MASK64, (1 << 58) - 2),
                (16, 0), (31, 1),
            ] + [(rng.getrandbits(64), rng.getrandbits(58)) for _ in range(30)]
            for o, g in test_pairs:
                inp = [get_lsb(o, j) for j in range(64)] + [get_lsb(g, k) for k in range(58)]
                got = bv_of_fn(dec_circ.eval(inp))
                expected = coset_decode(f, flip4, u1, u2, o, g)
                assert got == expected, f"Mismatch for {kind}, flip4={flip4}, o={o:#x}, g={g:#x}"
print("[PASS] Circuit matches coset_decode bit-for-bit on ALL edge cases (including constant_high, o not in range, g=0, g=2^58-1)!")

# --- Test 3: Exhaustive Completeness Check on All 64 (r, p_a, p_b, p_c, p_d) Truth-Table Cases ---
print("\n--- Exhaustive 64-case Completeness Audit ---")
valid_cases = 0
for r in range(4):
    for mask in range(16):
        pa = bool((mask >> 0) & 1)
        pb = bool((mask >> 1) & 1)
        pc = bool((mask >> 2) & 1)
        pd = bool((mask >> 3) & 1)
        ps = [pa, pb, pc, pd]
        if not ps[r]:
            continue  # w must satisfy f(w) = f(w)
        if sum(ps) > 2:
            continue  # ruled out by hu
        valid_cases += 1
        out_sel0 = 0 if pa else (1 if pb else 2)
        out_sel1 = 3 if pd else (2 if pc else 1)
        # Check explicit witness rule
        if r == 0:
            sel = False
        elif r == 3:
            sel = True
        elif r == 1:
            sel = True if pa else False
        else:  # r == 2
            sel = False if pd else True
        out = out_sel1 if sel else out_sel0
        assert out == r, f"Failed for r={r}, ps={ps}"
print(f"[PASS] All {valid_cases} valid (r, pa, pb, pc, pd) combinations satisfy explicit witness completeness!")

# --- Test 4: End-to-End Completeness Witness Check on Synthetic Functions ---
print("\n--- End-to-End Witness Completeness Test ---")
for flip4 in (False, True):
    for kind, u1, u2 in [
        ("identity_mask", 0, 0),
        ("identity_mask", MASK57, MASK57),
        ("2to1_collide_bit5", 0, 0),      # note D1=1<<5 collides a and b (2 matches, <= 2!)
        ("2to1_collide_bit5", 12345, 67890), # here D1 has bit 5=1 and upper bits nonzero
        ("pseudo_random", 0x1234567, 0x7654321),
    ]:
        f = make_test_f(flip4, kind)
        d1, d2 = rref_d1(u1), rref_d2(u2)
        d3 = d1 ^ d2
        test_ws = [0, 1, 15, 16, 31, 32, 64, 96, 127, 128, MASK64, MASK64 - 32, MASK64 - 64, MASK64 - 96]
        test_ws += [rng.getrandbits(64) for _ in range(200)]
        for w in test_ws:
            o = f(w)
            b5, b6 = get_lsb(w, 5), get_lsb(w, 6)
            aw = w ^ (d1 if b5 else 0) ^ (d2 if b6 else 0)
            assert not get_lsb(aw, 5) and not get_lsb(aw, 6)
            bw, cw, dw = aw ^ d1, aw ^ d2, aw ^ d3
            assert len({aw, bw, cw, dw}) == 4
            assert w in {aw, bw, cw, dw}
            matches = sum(1 for x in (aw, bw, cw, dw) if f(x) == o)
            assert matches <= 2, f"Unexpected 3-collision for {kind}"
            g_prime = aw >> 7
            assert 0 <= g_prime < (1 << 57)
            if not b5 and not b6:
                sel = False
            elif b5 and b6:
                sel = True
            elif b5 and not b6:
                sel = (f(aw) == o)
            else:
                sel = not (f(dw) == o)
            g = (1 if sel else 0) + 2 * g_prime
            assert 0 <= g < (1 << 58)
            assert coset_base(flip4, o, g) == aw
            assert coset_decode(f, flip4, u1, u2, o, g) == w
print("[PASS] End-to-end completeness witness verified on all synthetic functions & edge seeds!")
