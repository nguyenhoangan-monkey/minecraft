"""Evidence for blueprint mixed_regime_card58_impossible.

Part 1: symbolic check of the lin_indep reduction used in obs_linear_relations (S3, S4, S6):
        for every index tuple the (mask, c1, chi) triple is nonzero (or the i=j fallback applies)
        and has weight <= 6.
Part 2: semantic check on the real decorationObs 1 0 table (obsTable from Minecraft/Slop.lean):
        every forbidden relation S3/S4/S5/S6 is refuted on the 64 seeds, and the
        DecObsProps fields used by the case lemmas hold.
Part 3: bit facts for the test seeds.
"""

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


def seed64(r):
    return r if r < 32 else (M64 ^ (r - 32))


def bit(x, k):
    return (x >> k) & 1


SEEDS = [seed64(r) for r in range(64)]

# ---------------- Part 1: symbolic lin_indep reduction -----------------


def M(k):
    return (1 << k) if k < 5 else 0


def C(k):
    return 1 if k == 4 else 0


def H(k):
    return 1 if k >= 5 else 0


def popcount(x):
    return bin(x).count("1")


def part1():
    # S3: o_i = w_a ^ w_m, a != m
    bad = 0
    maxw = 0
    for i in range(64):
        for a in range(64):
            for m in range(64):
                if a == m:
                    continue
                mask = (1 << i) ^ M(a) ^ M(m)
                c1 = C(a) ^ C(m)
                chi = H(a) ^ H(m)
                w = popcount(mask) + c1 + chi
                maxw = max(maxw, w)
                if w > 6 or (mask == 0 and c1 == 0 and chi == 0):
                    bad += 1
    print(f"S3: tuples={64*64*63}, bad={bad}, max weight={maxw}")
    # S6: o_i = w_4
    bad = 0
    for i in range(64):
        mask = (1 << i) ^ M(4)
        c1 = C(4)
        chi = H(4)
        if popcount(mask) + c1 + chi > 6 or (mask == 0 and c1 == 0 and chi == 0):
            bad += 1
    print(f"S6: tuples=64, bad={bad}")
    # S4: o_i ^ o_j = w_a ^ w_m, a != m, a,m >= 4. Zero triple allowed only when i == j
    # (then handled by twoPow a).
    bad = 0
    zero_ieqj = 0
    maxw = 0
    for a in range(4, 64):
        for m in range(4, 64):
            if a == m:
                continue
            c1 = C(a) ^ C(m)
            chi = H(a) ^ H(m)
            for i in range(64):
                for j in range(64):
                    mask = (1 << i) ^ (1 << j) ^ M(a) ^ M(m)
                    w = popcount(mask) + c1 + chi
                    maxw = max(maxw, w)
                    if w > 6:
                        bad += 1
                    elif mask == 0 and c1 == 0 and chi == 0:
                        if i == j:
                            zero_ieqj += 1
                        else:
                            bad += 1
    print(f"S4: bad={bad}, zero triples (all with i==j)={zero_ieqj}, max weight={maxw}")


# ---------------- Part 2: real table semantics -----------------


def o(r, i):
    return bit(OBS[r], i)


def w(r, k):
    return bit(SEEDS[r], k)


def part2():
    # S3
    bad = 0
    for i in range(64):
        for a in range(64):
            for m in range(64):
                if a != m and all(o(r, i) == (w(r, a) ^ w(r, m)) for r in range(64)):
                    bad += 1
    print(f"S3 real: surviving relations={bad}")
    bad = sum(1 for i in range(64) if all(o(r, i) == w(r, 4) for r in range(64)))
    print(f"S6 real: surviving relations={bad}")
    bad4 = 0
    bad5 = 0
    for a in range(4, 64):
        for m in range(4, 64):
            if a == m:
                continue
            for i in range(64):
                for j in range(64):
                    if all((o(r, i) ^ o(r, j)) == (w(r, a) ^ w(r, m)) for r in range(64)):
                        bad4 += 1
                    if all((o(r, i) & o(r, j)) == (w(r, a) ^ w(r, m)) for r in range(64)):
                        bad5 += 1
    print(f"S4 real: surviving={bad4};  S5 real: surviving={bad5}")
    # DecObsProps fields used by case lemmas
    nz = all(any(o(r, i) for r in range(16)) for i in range(64))
    n1 = all(any(not o(32 + r, i) for r in range(16)) for i in range(64))
    nh = all(any(not o(16 + r, i) for r in range(16)) for i in range(64))
    pa = all(any(o(r, i) and o(r, j) for r in range(32)) for i in range(64) for j in range(64))
    low = all(o(r, k) == w(r, k) for r in range(64) for k in range(4)) and \
        all(o(r, 4) == 1 - w(r, 4) for r in range(64))
    print(f"not_zero_B0_16={nz} not_one_B1_16={n1} not_one_B0_hi16={nh} "
          f"pair_and_not_zero_B0={pa} low bits={low}")


# ---------------- Part 3: bit facts -----------------


def part3():
    sf1 = all(w(r, k) == (1 if r >= 32 else 0) for r in range(64) for k in range(5, 64))
    bf1 = all(bit(r, k) == 0 for r in range(16) for k in range(4, 64))
    bf2 = all(bit(M64 ^ r, k) == 1 for r in range(16) for k in range(4, 64))
    bf3 = all(bit(r, k) == 0 for r in range(32) for k in range(5, 64))
    bf4 = all(bit(16 + r, 4) == 1 for r in range(16))
    print(f"SF1={sf1} BF1={bf1} BF2={bf2} BF3={bf3} BF4={bf4}")
    # seed64_bit_decomp check on the real table
    ok = True
    for r in range(64):
        for k in range(64):
            lhs = w(r, k)
            mk = M(k)
            dot = popcount(mk & OBS[r]) & 1
            rhs = dot ^ C(k) ^ (H(k) & (1 if r >= 32 else 0))
            ok &= (lhs == rhs)
    print(f"seed64 bit decomposition holds on table: {ok}")


if __name__ == "__main__":
    part1()
    part3()
    part2()
