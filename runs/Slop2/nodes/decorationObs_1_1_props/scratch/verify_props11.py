"""Independent verification for node decorationObs_1_1_props.

Recomputes decorationObs 1 1 from Minecraft/Reference.lean, the 64-seed table,
the sep6 table, the GF(2) inverse (dual rows), and then checks
 (A) every field of DecObsProps11 by brute force on the real function, and
 (B) every *decidable certificate* exactly as the blueprint states it
     (orMaskList semantics, obsRowCombAux semantics, gf2InnerProduct semantics).
"""
import random, sys

M = (1 << 64) - 1
kSilver = 0x6A09E667F3BCC909
kGolden = 0x9E3779B97F4A7C15
kMix1 = 0xBF58476D1CE4E5B9
kMix2 = 0x94D049BB133111EB


def rotl(x, r):
    return ((x << r) | (x >> (64 - r))) & M


def mix64(x):
    x = ((x ^ (x >> 30)) * kMix1) & M
    x = ((x ^ (x >> 27)) * kMix2) & M
    return x ^ (x >> 31)


def x_set_seed(s):
    s ^= kSilver
    return (mix64(s), mix64((s + kGolden) & M))


def next64(state):
    lo, hi = state
    result = (rotl((lo + hi) & M, 17) + lo) & M
    h = hi ^ lo
    lo2 = rotl(lo, 49) ^ h ^ ((h << 21) & M)
    hi2 = rotl(h, 28)
    return result, (lo2, hi2)


def sign_extend32(x):
    return (x | 0xFFFFFFFF00000000) if (x >> 31) & 1 else x


def next_long_j(state):
    a, state = next64(state)
    b, state = next64(state)
    hi32 = (a >> 32) & 0xFFFFFFFF
    lo32 = (b >> 32) & 0xFFFFFFFF
    val = (((sign_extend32(hi32) << 32) & M) + sign_extend32(lo32)) & M
    return val, state


def decoration_seed(world, cx, cz):
    st = x_set_seed(world)
    a, st = next_long_j(st)
    a |= 1
    b, st = next_long_j(st)
    b |= 1
    return ((16 * cx * a + 16 * cz * b) & M) ^ world


def obs(w):
    return decoration_seed(w, 1, 1)


def seed64(r):
    return r if r < 32 else (M ^ (r - 32))


SEP6 = [0xaaaaaaaaaaaaaaa1, 0xccccccccccccccc0, 0xf0f0f0f0f0f0f0e0,
        0xff00ff00ff00ff01, 0xffff0000ffff0000, 0xffffffff00000003]


def bit(x, i):
    return (x >> i) & 1


def popcount(x):
    return bin(x).count("1")


# ---------------- tables claimed in the blueprint / parent findings -------------
CLAIMED_TABLE = [
    0xa7b093feab808800, 0x85f052765e32b1c1, 0xff4313730d9dcc62, 0x736ccb7d7e8c6843,
    0x2e6a36b6793d3444, 0x091f2922fdff7f85, 0xdc7e808089bf2326, 0x4374c503d90300e7,
    0x36b962794f64c488, 0xbe946b917436a709, 0xa0437bb400f8106a, 0x01e793f8011880ab,
    0xc911bc4a6b27370c, 0xc56dd6371458f08d, 0x5e8c79d871d5c9ce, 0x0e407956f71fad4f,
    0x59de1881162451f0, 0xc8f0f26a1f03fe71, 0xfa640f7194df72f2, 0xca11a811d11d6f53,
    0x424e9d2193efe074, 0x3f8008200984dcd5, 0xf2964b94f96d1096, 0x6a848e6b4a16eb97,
    0x75865ae21d468258, 0x5a866b6fe41f3099, 0x86d80a8b1ca8de5a, 0x06b295b2357f131b,
    0xd789af144512dfbc, 0x9899503d364de9bd, 0x8a379409942efade, 0xfe791cea328539bf,
    0x047c8f328c29847f, 0x7c9a31040fd6ef9e, 0xc2d175876a55ff3d, 0x9b481da7e8f78e1c,
    0x465cff9cecc7b0bb, 0x05abec49f791e7da, 0x4f805b8075a0e3d9, 0xb991f682c5371918,
    0x6f5e0941f1ba3337, 0x8a7a0566e34fb376, 0xaa49a43528f8e055, 0x483efee328fcce74,
    0x27bd9e28200d5993, 0x4d64ec363ca0df32, 0x5c8c3796a6f2c871, 0xc02643747a280a70,
    0x748a3353a0d8be8f, 0x1d14c2dd2a858b2e, 0x4329c50e47b906cd, 0x5d3120b7d592cacc,
    0x41e9c91fa9007fab, 0x2c5e65e3a8a51cca, 0xef242f8fe5b3db49, 0xda0f97327e675988,
    0x9e80149f0cc32287, 0xc938f0824f0c84a6, 0xe959d6ac40814c05, 0x2eb31e808e0f8404,
    0x06ab6ce64afa1c23, 0xa62bc97d417672e2, 0xa97ffd06835b10e1, 0xaeb59e2ee1f8a540,
]
CLAIMED_SEP6OBS = [0x683842ecc1def541, 0xc62127be0350b560, 0xc6c4a914500d5020,
                   0x91b99eb6655a9da1, 0x8e353bdc39ec48a0, 0xc8b15c3c21af2b83]
CLAIMED_DUAL = [
    0xba52f6a28a82a2a8, 0xef602b6b412691f0, 0xd3df82cb98ca8530, 0x7b7a1590293ff150,
    0x174c4f98e955fb79, 0x4049e743876b188c, 0xce82eb7e62947ae6, 0xe03cdd22ba9808d3,
    0x9c39c030a3479a71, 0xba2f16a631180685, 0x57d29982df8f2363, 0x8e66277318101a21,
    0x1619bc32511c61cb, 0x469729814df8d6c1, 0x1900e525507db034, 0x772b61fff9ecc55f,
    0xc4c10c14fab8ecda, 0x4b6c678f06a3837f, 0xd7624c22531386b8, 0x2c8b72b8317a8c8e,
    0x75bee269aaff69ce, 0x56a83c9aac909e1c, 0x695c44fde5ee6609, 0x65f890fcf84f8d76,
    0x1d7edc95ef6f7551, 0x4860f5b21d78c3fa, 0xb5934bca19bc2a94, 0xb97c140f10b3afdc,
    0xd2a75fc1ca151be2, 0x7822c9b0e40bc4e0, 0x323bae3c0a9810f0, 0x6a6c21dd4f1cc436,
    0xaea71b72d9e039f9, 0x2ce3215333c5d367, 0x47ab549142facfd0, 0xe7dbb3c93f61d11c,
    0xe2c268b9d44d658c, 0x9d6d5341c9f9f1e0, 0xd52ba30bd7d60299, 0x5d1bb42cc37c4517,
    0xe92161a37208a570, 0x336eaf092893f805, 0xc664da5086e1beff, 0xb33d07a4560cd89d,
    0x40323f7914d01d50, 0x077ca57f72fdc6c2, 0x870476b3662d592a, 0x95ac5803458b5b4a,
    0x6fe3780bd4867b27, 0x11a063f389c7c2c5, 0xb4d59f43561c35c2, 0x8b39719bf4053f8f,
    0xefab0f4b94d6e464, 0x768f87ba0373f06f, 0x5594bc7d1f500342, 0x65418b74e41edeff,
    0x2e04dd4d9cb1377a, 0x2a0677fb6dc95a0a, 0x062246c7bab9bd73, 0xebc6e2c5e235f619,
    0xfacdd8e4d561a3a0, 0xbf5b96314fdd204d, 0x8a8b532792a41ad7, 0x575a39f46b277434,
]
ONES_MASK = 0x3f5b2c08dc204ae4
VHI_MASK = 0x7128f21c65f8eef5
OBS_VHI = 0xffffffff00000000

fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)
        print("FAIL:", msg)


# ---------------- (0) tables ----------------
T = [obs(seed64(r)) for r in range(64)]
check(T == CLAIMED_TABLE, "obsTable11 mismatch")
S6 = [obs(s) for s in SEP6]
check(S6 == CLAIMED_SEP6OBS, "sep6Obs11 mismatch")
print("[tables] obsTable11 matches claimed:", T == CLAIMED_TABLE,
      "| sep6Obs11 matches claimed:", S6 == CLAIMED_SEP6OBS)

# seed64 high bits
for r in range(64):
    for k in range(5, 64):
        check(bit(seed64(r), k) == (1 if r >= 32 else 0), f"seed64 hi bit r={r} k={k}")
# sep6 high bits = testBit(k, t)
for t in range(6):
    for k in range(5, 64):
        check(bit(SEP6[t], k) == ((k >> t) & 1), f"sep6 t={t} k={k}")

# ---------------- (1) low5 ----------------
check(((16 * 1 + 16 * 1) & M) & 0x1f == 0, "mask 32 low5")
rng = random.Random(12345)
for _ in range(20000):
    w = rng.getrandbits(64)
    o = obs(w)
    check((o ^ w) & 0x1f == 0, f"low5 fails at {w:#x}")
for w in [0, M, 1, 1 << 63] + T:
    check((obs(w) ^ w) & 0x1f == 0, f"low5 fails at {w:#x}")
print("[low5] 20000 random + edge seeds OK")


# ---------------- (2) lin_indep : dual basis ----------------
def gf2_inner(u, v):
    return popcount(u & v) & 1


def obs_row_comb(d, rows):
    acc = 0
    for r, x in enumerate(rows):
        if bit(d, r):
            acc ^= x
    return acc


# independent inverse: we need d_j with XOR_{r in d_j} T[r] = e_j
def invert(rows):
    # augmented: (row value, selection vector)
    aug = [(rows[r], 1 << r) for r in range(64)]
    piv_rows = []
    used = [False] * 64
    res = [None] * 64
    for col in range(64):
        piv = None
        for r in range(64):
            if not used[r] and bit(aug[r][0], col):
                piv = r
                break
        if piv is None:
            return None
        used[piv] = True
        for r in range(64):
            if r != piv and bit(aug[r][0], col):
                aug[r] = (aug[r][0] ^ aug[piv][0], aug[r][1] ^ aug[piv][1])
        res[col] = piv
    out = [None] * 64
    for col in range(64):
        v, s = aug[res[col]]
        assert v == (1 << col)
        out[col] = s
    return out


D = invert(T)
check(D is not None, "table not full rank")
check(D == CLAIMED_DUAL, "dualRows11 mismatch with claimed")
print("[lin_indep] full rank:", D is not None, "| dualRows11 equals claimed:", D == CLAIMED_DUAL)
for j in range(64):
    check(obs_row_comb(CLAIMED_DUAL[j], T) == (1 << j), f"rowcomb j={j}")
ones = 0
vhi = 0
for j in range(64):
    ones |= gf2_inner(CLAIMED_DUAL[j], M) << j
    vhi |= gf2_inner(CLAIMED_DUAL[j], OBS_VHI) << j
check(ones == ONES_MASK, "onesMask mismatch")
check(vhi == VHI_MASK, "vHiMask mismatch")
print(f"[lin_indep] onesMask={ones:#018x} wt={popcount(ones)}  vHiMask={vhi:#018x} wt={popcount(vhi)}"
      f"  xor={ones ^ vhi:#018x} wt={popcount(ones ^ vhi)}")
# 7-bit witnesses
for name, v, wit in [("ones", ONES_MASK, [2, 5, 6, 7, 9, 11, 14]),
                     ("vhi", VHI_MASK, [0, 2, 4, 5, 6, 7, 9]),
                     ("xor", ONES_MASK ^ VHI_MASK, [0, 4, 10, 13, 15, 19, 20])]:
    check(len(set(wit)) == 7 and all(bit(v, x) for x in wit), f"witness {name}")
print("[lin_indep] 7-bit witnesses OK")
# semantic check: mask satisfies all row eqs with (c1, chi) iff mask = c1*ones ^ chi*vhi
for c1 in (0, 1):
    for chi in (0, 1):
        mask = (ONES_MASK if c1 else 0) ^ (VHI_MASK if chi else 0)
        ok = all((gf2_inner(mask, T[r]) ^ c1 ^ (chi & (1 if r >= 32 else 0))) == 0 for r in range(64))
        check(ok, f"kernel vector c1={c1} chi={chi}")
# brute force: no nonzero mask of weight <= 6 with c1/chi weights satisfies eqs (sampled exhaustively for wt<=3)
import itertools
cnt = 0
for wt in range(0, 4):
    for comb in itertools.combinations(range(64), wt):
        mask = 0
        for x in comb:
            mask |= 1 << x
        for c1 in (0, 1):
            for chi in (0, 1):
                if wt + c1 + chi > 6 or (mask == 0 and c1 == 0 and chi == 0):
                    continue
                cnt += 1
                if all((gf2_inner(mask, T[r]) ^ c1 ^ (chi & (r >= 32))) == 0 for r in range(64)):
                    check(False, f"low-weight dependency {comb} {c1} {chi}")
print(f"[lin_indep] brute-force wt<=3 dependencies tested: {cnt}, none found")


# ---------------- orMaskList semantics ----------------
def or_mask_list(p, f, r0, xs):
    acc = 0
    for k, x in enumerate(xs):
        if p(r0 + k, x):
            acc |= f(r0 + k, x) & M
    return acc


def gb(x, i):
    return bool((x >> i) & 1)


NOT = lambda x: x ^ M

# (P) unified pair pattern: forall hi i bi bj :
#   orMaskList (fun r x => (decide (32<=r) == hi) && (x_i == bi)) (fun _ x => if bj then x else ~~~x) 0 T
#   ||| twoPow i = allOnes
passes = 0
for hi in (False, True):
    for i in range(64):
        for bi in (False, True):
            for bj in (False, True):
                m = or_mask_list(lambda r, x: ((r >= 32) == hi) and (gb(x, i) == bi),
                                 lambda r, x: x if bj else NOT(x), 0, T)
                passes += 1
                check((m | (1 << i)) == M, f"pair_pattern cert hi={hi} i={i} bi={bi} bj={bj}")
print(f"[pair_pattern] certificate OK ({passes} passes of 64 rows)")
# (N) pair_not_imp_hi_b
passes = 0
for b in (False, True):
    for l in range(64):
        m = or_mask_list(lambda r, x: gb(x, l) ^ b ^ (r >= 32), lambda r, x: NOT(x), 0, T)
        passes += 1
        check(m == M, f"pair_not_imp_hi_b cert b={b} l={l}")
print(f"[pair_not_imp_hi_b] certificate OK ({passes} passes)")
# (T1) triple_not_imp_hi : forall c d
passes = 0
for c in range(64):
    for d in range(64):
        m = or_mask_list(lambda r, x: gb(x, c) ^ gb(x, d) ^ (r >= 32), lambda r, x: NOT(x), 0, T)
        passes += 1
        check(m == M, f"triple_not_imp_hi cert c={c} d={d}")
print(f"[triple_not_imp_hi] certificate OK ({passes} passes)")
# (T2) triple_and_xor_not_zero : forall p q, p != q
passes = 0
for p in range(64):
    for q in range(64):
        if p == q:
            continue
        m = or_mask_list(lambda r, x: gb(x, p) != gb(x, q), lambda r, x: x, 0, T)
        passes += 1
        check(m == M, f"triple_and_xor cert p={p} q={q}")
print(f"[triple_and_xor_not_zero] certificate OK ({passes} passes)")
# (T3) triple_and_sep6 : forall i p, m6 &&& ~~~m64 = 0
passes = 0
zero_triples = set()
for i in range(64):
    for p in range(64):
        m64 = or_mask_list(lambda r, x: gb(x, i) and gb(x, p), lambda r, x: x, 0, T)
        m6 = or_mask_list(lambda r, x: gb(x, i) and gb(x, p), lambda r, x: x, 0, S6)
        passes += 1
        check((m6 & NOT(m64)) == 0, f"triple_and_sep6 cert i={i} p={p}")
        for q in range(64):
            if not gb(m64, q):
                zero_triples.add(tuple(sorted((i, p, q))))
print(f"[triple_and_sep6] certificate OK ({passes} passes); zero triples (sorted, incl. repeats):",
      sorted(zero_triples))

# ---------------- (A) brute-force fields directly on T / obs ----------------
lo = [obs(r) for r in range(32)]
hi = [obs(M ^ r) for r in range(32)]
for i in range(64):
    for j in range(64):
        if i == j:
            continue
        for bi in (0, 1):
            for bj in (0, 1):
                check(any(bit(x, i) == bi and bit(x, j) == bj for x in lo), f"field pair_pattern_lo {i} {j} {bi} {bj}")
                check(any(bit(x, i) == bi and bit(x, j) == bj for x in hi), f"field pair_pattern_hi {i} {j} {bi} {bj}")
for b in (0, 1):
    for l in range(64):
        for i in range(64):
            check(any((bit(T[r], l) ^ b ^ (r >= 32)) == 1 and bit(T[r], i) == 0 for r in range(64)),
                  f"field pair_not_imp_hi_b {b} {l} {i}")
# triple fields: use bitmask trick per (c,d)
for c in range(64):
    for d in range(64):
        acc = 0
        for r in range(64):
            if (bit(T[r], c) ^ bit(T[r], d) ^ (r >= 32)) == 1:
                acc |= NOT(T[r])
        check(acc == M, f"field triple_not_imp_hi {c} {d}")
print("[fields] pair_pattern_lo/hi, pair_not_imp_hi_b, triple_not_imp_hi brute force OK")
for i in range(64):
    for p in range(64):
        for q in range(64):
            if p == q:
                continue
            ok = any(bit(T[r], i) == 1 and bit(T[r], p) != bit(T[r], q) for r in range(64))
            if not ok:
                check(False, f"field triple_and_xor {i} {p} {q}")
print("[fields] triple_and_xor_not_zero brute force OK")
bad = 0
for i in range(64):
    for p in range(64):
        for q in range(64):
            left = any(bit(T[r], i) and bit(T[r], p) and bit(T[r], q) for r in range(64))
            right = all(not (bit(S6[t], i) and bit(S6[t], p) and bit(S6[t], q)) for t in range(6))
            if not (left or right):
                bad += 1
check(bad == 0, "field triple_and_sep6")
print("[fields] triple_and_sep6 brute force OK (bad =", bad, ")")

print("TOTAL FAILURES:", len(fails))
sys.exit(1 if fails else 0)
