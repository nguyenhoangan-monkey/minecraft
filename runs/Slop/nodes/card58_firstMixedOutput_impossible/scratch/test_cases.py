"""Evidence for blueprint card58_firstMixedOutput_impossible (real obs table on the 64 seeds)."""
OBS = [
 0xa2ca487ccbc22d70, 0x1a7acb25988f2031, 0xb9029ab86e03caf2, 0x3244ef938e0877d3,
 0xc5cab0f7b09e01d4, 0x052afa155a9af4f5, 0x79d66ac581442e36, 0xa110cf8a48606d57,
 0xbf748c1d9d462418, 0xca0a42aec704fc59, 0x8994ffb9af7b0eba, 0x00bcd488fa6b57fb,
 0x25fc2626027a909c, 0xa36390267e3beb9d, 0x975a92b0e69352de, 0x0bea66823d9c3b3f,
 0x96e84b78196c64c0, 0xb5bec11394ff9481, 0x289ceb2a341c32e2, 0xd076f252aa2f85c3,
 0xae2311d03951de44, 0x3b49a917c14c5ba5, 0xe90c493ea4a9fd66, 0x70878e87e04318e7,
 0x4d3fd27ec46dce28, 0x74b024dabf7eabc9, 0xb73500673334a50a, 0xb95b8146f0cc65ab,
 0x00eab765dd80382c, 0x301cebeedf8227ed, 0xf508a539c55f294e, 0x6ea258fc642f320f,
 0x86924210c0dd642f, 0x8c9284be7f0acd2e, 0x49a55a7fb6eba0cd, 0x2ba9aa3029145aac,
 0xe323dfc57a9ea0ab, 0x5f818c9dee3751aa, 0x3f713cb54cdcf6e9, 0xa010fd05b1a56d68,
 0xf38cd2dff28514a7, 0x6ed932c772c2fb06, 0xfcadfce9182ca485, 0xba0e2323dcc303c4,
 0xd72eb50f1fa38863, 0xff6086f6d2e905a2, 0x898bdf8de690c421, 0x305835ca6d2c28e0,
 0x01dbff45dcd1f9bf, 0x5b44a05d31e2b7de, 0xf5123e072805fc9d, 0x2c655e2e3c28349c,
 0xa6e1461095b0d45b, 0xbe4484f5c0fc6e1a, 0xf6b6dd4c13fd1a39, 0xcde1cefdae4a8578,
 0x1e1a8dafb8977ef7, 0x2eb000002d374416, 0x35e9d0ad6b5bdab5, 0x23103565f5a92714,
 0x42446519561e32b3, 0x6ca8df1657505cd2, 0xd13e3270def7b5f1, 0xff8ff0aedf20a330,
]
M64 = (1 << 64) - 1
def seed64(r): return r if r < 32 else (M64 ^ (r - 32))
def bit(x, k): return (x >> k) & 1
S = [seed64(r) for r in range(64)]
O = OBS
def o(r, i): return bit(O[r], i)

# DecObsProps fields used by s4/s5 (checked on the real table)
low_lt4 = all(o(r, j) == bit(S[r], j) for r in range(64) for j in range(4))
low_eq4 = all(o(r, 4) == 1 - bit(S[r], 4) for r in range(64))
nz16 = all(any(o(r, i) for r in range(16)) for i in range(64))
nohi16 = all(any(not o(16 + r, i) for r in range(16)) for i in range(64))
pair_and = all(any(o(r, i) and o(r, j) for r in range(32)) for i in range(64) for j in range(64))
pnh = all(any(((o(r, l) ^ (1 if r >= 32 else 0)) == 1) and o(r, i) == 0 for r in range(64)) for l in range(64) for i in range(64))
pnw4 = all(any(((o(r, l) ^ bit(S[r], 4)) == 1) and o(r, i) == 0 for r in range(64)) for l in range(64) for i in range(64))
print("fields: low_lt4", low_lt4, "low_eq4", low_eq4, "not_zero_B0_16", nz16, "not_one_B0_hi16", nohi16,
      "pair_and_not_zero_B0", pair_and, "pair_not_imp_hi", pnh, "pair_not_imp_w4", pnw4)

# bit facts
SF1 = all(bit(S[r], k) == (1 if r >= 32 else 0) for r in range(64) for k in range(5, 64))
BF1 = all(bit(r, k) == 0 for r in range(16) for k in range(4, 64))
BF3 = all(bit(r, k) == 0 for r in range(32) for k in range(5, 64))
BF4 = all(bit(16 + r, 4) == 1 for r in range(16))
print("SF1", SF1, "BF1", BF1, "BF3", BF3, "BF4", BF4)

# s4 proof path: for every (i,a,m), a!=m, (a>=4 or m>=4), the designated witness refutes o_i = w_a ^ w_m
def s4_witness(i, a, m):
    if a >= 4 and m >= 4:
        r = next(r for r in range(16) if o(r, i))           # not_zero_B0_16 i
        return r
    lo, hi = (a, m) if a < 4 else (m, a)                      # exactly one is < 4
    if hi == 4:
        return next(r for r in range(64) if (o(r, lo) ^ bit(S[r], 4)) == 1 and o(r, i) == 0)  # pair_not_imp_w4 lo i
    return next(r for r in range(64) if (o(r, lo) ^ (1 if r >= 32 else 0)) == 1 and o(r, i) == 0)  # pair_not_imp_hi lo i
bad = 0; n = 0
for i in range(64):
    for a in range(64):
        for m in range(64):
            if a == m or (a < 4 and m < 4): continue
            n += 1
            r = s4_witness(i, a, m)
            if o(r, i) == (bit(S[r], a) ^ bit(S[r], m)): bad += 1
print("s4 tuples", n, "witness failures", bad)

# s5 proof path
bad = 0; n = 0
for i in range(64):
    for j in range(64):
        for a in range(4, 64):
            for m in range(4, 64):
                if a == m: continue
                n += 1
                if a >= 5 and m >= 5:
                    r = next(r for r in range(32) if o(r, i) and o(r, j))
                else:
                    r = 16 + next(r for r in range(16) if not o(16 + r, i))
                if (o(r, i) & o(r, j)) == (bit(S[r], a) ^ bit(S[r], m)): bad += 1
print("s5 tuples", n, "witness failures", bad)

# counting in s7: (Gc,Go,Gg,Gm,So,Sm) with So<=4, So+Sm=6, Gc+Go+Gg+Gm<=3, Gg=0, Gm>=2, Sm<=Gm
tups = [(gc, go, gm, so, sm) for gc in range(4) for go in range(4) for gm in range(4) for so in range(5) for sm in range(7)
        if so + sm == 6 and gc + go + gm <= 3 and gm >= 2 and sm <= gm]
print("count tuples", tups)
print("So>=3 always", all(t[3] >= 3 for t in tups))
print("Go>=1 => Go=1,Gc=0,Gm=2,So=4", all((t[1] == 1 and t[0] == 0 and t[2] == 2 and t[3] == 4) for t in tups if t[1] >= 1))

# card57_obs_pair_highBits on the real table: o_i0 ^ o_i1 = w_a ^ w_b (a != b >= 4) refuted on seeds,
# except i0 == i1 with a,b >= 5 (refuted at w = twoPow a where o-side is 0 and w-side is 1)
surv = []
for i0 in range(64):
    for i1 in range(64):
        for a in range(4, 64):
            for b in range(4, 64):
                if a == b: continue
                if all((o(r, i0) ^ o(r, i1)) == (bit(S[r], a) ^ bit(S[r], b)) for r in range(64)):
                    surv.append((i0, i1, a, b))
print("pair survivors on seeds", len(surv), "all i0==i1 and a,b>=5:", all(x[0] == x[1] and x[2] >= 5 and x[3] >= 5 for x in surv))
