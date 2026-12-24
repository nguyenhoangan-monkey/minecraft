"""Gate budget of the shared V0 circuit under the gadget costs proposed in the blueprint.

Gadget cost model (upper bounds, as the gadget lemmas will state them):
  add  w   : ripple adder with carry-in, 5*w
  sub  w   : A - B = A + ~B + 1 : NOT layer w + adder 5*w = 6*w
  xor  w   : w
  xorc w   : XOR with a constant word: popcount bound w (loose)
  eq   w   : 3*w  (w XOR + w NOT + w AND)  [loose]
  shiftChain X p0 ps (width w): sum_{p in ps} 5*(w-p)
  mulConst (width w, K = P - Q): chain(P) + chain(Q) + sub(w)   [if Q nonempty]
"""
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb


def naf(k, w):
    digs = []
    i = 0
    k = k % (1 << w)
    while k and i < w:
        if k & 1:
            d = 1 if i == w - 1 else 2 - (k & 3)
            digs.append((d, i))
            k -= d
        k >>= 1
        i += 1
    return digs


def chain_cost(w, ps):
    if not ps:
        return 0
    ps = sorted(ps)
    return sum(5 * max(w - p, 0) for p in ps[1:])


def mul_cost(k, w, verbose=False):
    d = naf(k, w)
    P = [p for s, p in d if s == 1]
    Q = [p for s, p in d if s == -1]
    assert (sum(1 << p for p in P) - sum(1 << p for p in Q)) % (1 << w) == k % (1 << w)
    c = chain_cost(w, P) + chain_cost(w, Q) + (6 * w if Q else 0)
    if verbose:
        print(f"  mul w={w} k={k % (1 << w):#x}: P={P} Q={Q} cost={c}")
    return c


def mul_cost_binary(k, w):
    P = [p for p in range(w) if (k >> p) & 1]
    return chain_cost(w, P)


def best_mul(k, w, verbose=False):
    return min(mul_cost(k, w, verbose), mul_cost_binary(k, w))


add = lambda w: 5 * w
sub = lambda w: 6 * w
xor = lambda w: w
xorc = lambda w: w
eq = lambda w: 3 * w

M1_64 = best_mul(kMix1, 64, True)
M2_64 = best_mul(kMix2, 64, True)
M2_33 = best_mul(kMix2, 33, True)
M1_36 = best_mul(kMix1, 36, True)
M1_6 = best_mul(kMix1, 6, True)
print("mul costs", M1_64, M2_64, M2_33, M1_36, M1_6)

items = []
items.append(("consts", 2))
items.append(("x0 = worldOf ^ kSilver (xorc 64)", xorc(64)))
# L stage
items.append(("L: a0 xor", xor(64)))
items.append(("L: bLow = aLow*kMix1", M1_64))
per = xorc(6) + M1_6 + add(6) + xor(6)
items.append(("L: per-delta aHi,u,bTop,cMid (x3)", 3 * per))
items.append(("L: cBase xor", xor(64)))
items.append(("L: dMask = cMask*kMix2", M2_64))
per = M2_33 + add(33) + xor(64)
items.append(("L: per-delta w,dTop,L (x3)", 3 * per))
# H stage
items.append(("H: S = x1Low + kGLow (59-bit add) + 1 xor", add(59) + 1))
per = add(2) + xorc(6) + add(6) + xor(6)
items.append(("H: per-delta X28,XHi,AMid (x3)", 3 * per))
items.append(("H: ABase xor", xor(64)))
items.append(("H: BMask = AMask*kMix1", M1_64))
per = M1_36 + add(36) + xor(64) + M2_64 + xor(64)
items.append(("H: per-delta w',BTop,C,D,H (x3)", 3 * per))
# N stage
per = add(64) * 4 + xor(64) * 3 + sub(28) + eq(59) + xor(59)
items.append(("N: per-delta next64x2, nextLongJ, target, eq (x3)", 3 * per))
items.append(("M: pick + output", 40))
tot = 0
for n, c in items:
    tot += c
    print(f"{c:6d}  {n}")
print("TOTAL", tot, "margin", 42000 - tot)
