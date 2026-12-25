"""Exhaustive verification of all empirical properties needed for
`decoration_seed_1_1_3_2pow58_impossible` on the 64-seed table.
"""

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


def xset_seed(s):
    s ^= kSilver
    return [mix64(s), mix64((s + kGolden) & M)]


def next64(st):
    lo, hi = st
    res = (rotl((lo + hi) & M, 17) + lo) & M
    h = hi ^ lo
    st[0] = rotl(lo, 49) ^ h ^ ((h << 21) & M)
    st[1] = rotl(h, 28)
    return res


def sext32(x):
    return x | (0xFFFFFFFF << 32) if x & 0x80000000 else x


def next_long_j(st):
    hi32 = (next64(st) >> 32) & 0xFFFFFFFF
    lo32 = (next64(st) >> 32) & 0xFFFFFFFF
    return ((sext32(hi32) << 32) & M) + sext32(lo32) & M


def decoration_seed(w, chunk_x, chunk_z):
    st = xset_seed(w)
    a = next_long_j(st) | 1
    b = next_long_j(st) | 1
    return ((16 * chunk_x * a + 16 * chunk_z * b) & M) ^ w


def seed64(r):
    return r if r < 32 else (M ^ (r - 32))


def bit(x, i):
    return (x >> i) & 1


def popcount(x):
    return bin(x).count("1")


def invert_obs(cols):
    rows = []
    for r in range(64):
        row = 0
        for i in range(64):
            if bit(cols[i], r):
                row |= 1 << i
        rows.append(row)
    aug = [(rows[r], 1 << r) for r in range(64)]
    for col in range(64):
        piv = next(r for r in range(col, 64) if bit(aug[r][0], col))
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(64):
            if r != col and bit(aug[r][0], col):
                aug[r] = (aug[r][0] ^ aug[col][0], aug[r][1] ^ aug[col][1])
    return [aug[i][1] for i in range(64)]


def decode(inv_rows, target):
    x = 0
    for i in range(64):
        if popcount(inv_rows[i] & target) % 2:
            x |= 1 << i
    return x


def main():
    obs = [decoration_seed(seed64(r), 1, 1) for r in range(64)]
    cols = []
    for i in range(64):
        v = 0
        for r in range(64):
            if bit(obs[r], i):
                v |= 1 << r
        cols.append(v)

    inv_rows = invert_obs(cols)
    v_hi = ((1 << 32) - 1) << 32
    lo_mask = (1 << 32) - 1
    hi_mask = v_hi

    # 1. Dual basis weights for 1, v_hi, 1^v_hi
    ones_m = decode(inv_rows, M)
    vhi_m = decode(inv_rows, v_hi)
    xor_m = decode(inv_rows, M ^ v_hi)
    print(f"w(1) = {popcount(ones_m)}, w(v_hi) = {popcount(vhi_m)}, w(1^v_hi) = {popcount(xor_m)}")

    # 2. Pairwise all 4 patterns on lo32 and hi32
    for i in range(64):
        assert (cols[i] & lo_mask) != 0, f"zero on lo32: {i}"
        assert ((~cols[i]) & lo_mask) != 0, f"one on lo32: {i}"
        assert (cols[i] & hi_mask) != 0, f"zero on hi32: {i}"
        assert ((~cols[i]) & hi_mask) != 0, f"one on hi32: {i}"
    for i in range(64):
        for j in range(64):
            if i != j:
                for pi in (0, 1):
                    for pj in (0, 1):
                        vi = cols[i] if pi else (~cols[i] & M)
                        vj = cols[j] if pj else (~cols[j] & M)
                        assert (vi & vj & lo_mask) != 0, f"lo32 miss {(i, j, pi, pj)}"
                        assert (vi & vj & hi_mask) != 0, f"hi32 miss {(i, j, pi, pj)}"
    print("PASS: All 4 patterns for all distinct pairs on both lo32 and hi32!")

    # 3. pair_not_imp_hi
    for l in range(64):
        for i in range(64):
            assert ((cols[l] ^ v_hi) & (~cols[i] & M)) != 0
    print("PASS: pair_not_imp_hi!")

    # 4. pair_and_not_zero_B0
    for i in range(64):
        for j in range(64):
            assert (cols[i] & cols[j] & lo_mask) != 0
    print("PASS: pair_and_not_zero_B0!")

    # 5. Check (v_a & v_b) ^ v_hi and (v_a & v_b) ^ v_hi ^ M dual weights
    min_w_vhi = 65
    min_w_vhi_1 = 65
    for a in range(64):
        for b in range(a, 64):
            v = cols[a] & cols[b]
            w1 = popcount(decode(inv_rows, v ^ v_hi))
            w2 = popcount(decode(inv_rows, v ^ v_hi ^ M))
            min_w_vhi = min(min_w_vhi, w1)
            min_w_vhi_1 = min(min_w_vhi_1, w2)
    print(f"min weight of decode((v_a & v_b) ^ v_hi) = {min_w_vhi}")
    print(f"min weight of decode((v_a & v_b) ^ v_hi ^ 1) = {min_w_vhi_1}")

    # 6. Check (v_a & v_b) ^ (v_c & v_d) == v_hi?
    # First check if (v_a & v_b) & lo_mask are pairwise distinct for a <= b!
    lo_and_map = {}
    lo_collisions = []
    for a in range(64):
        for b in range(a, 64):
            val = (cols[a] & cols[b]) & lo_mask
            if val in lo_and_map:
                lo_collisions.append((lo_and_map[val], (a, b)))
            else:
                lo_and_map[val] = (a, b)
    print(f"lo32 AND collisions among 2080 pairs: {len(lo_collisions)}")
    if lo_collisions:
        print("  collisions:", lo_collisions[:10])
    # Also check directly if ANY (v_a & v_b) ^ (v_c & v_d) == v_hi on 64 bits:
    all_and = {(cols[a] & cols[b]): (a, b) for a in range(64) for b in range(a, 64)}
    hits_vhi = [(all_and[v], all_and[v ^ v_hi]) for v in all_and if (v ^ v_hi) in all_and]
    print(f"solutions to (v_a & v_b) ^ (v_c & v_d) == v_hi: {len(hits_vhi)}")

    # 7. Check triple properties on ALL 64 seeds (and on lo32):
    # 7a: For all i, p, q, exists r in 0..63 with o_i & o_p & o_q = 1?
    miss_and3_all = []
    miss_and3_lo = []
    for i in range(64):
        for p in range(i, 64):
            vp = cols[i] & cols[p]
            for q in range(p, 64):
                v = vp & cols[q]
                if v == 0:
                    miss_and3_all.append((i, p, q))
                if (v & lo_mask) == 0:
                    miss_and3_lo.append((i, p, q))
    print(f"triples with o_i & o_p & o_q == 0 on all 64 seeds: {len(miss_and3_all)}")
    print(f"triples with o_i & o_p & o_q == 0 on lo32: {len(miss_and3_lo)}")

    # 7b: For all i, p < q, exists r in 0..63 with o_i & (o_p ^ o_q) = 1?
    miss_and_xor_all = []
    for p in range(64):
        for q in range(p + 1, 64):
            vx = cols[p] ^ cols[q]
            for i in range(64):
                if (cols[i] & vx) == 0:
                    miss_and_xor_all.append((i, p, q))
    print(f"triples (p<q) with o_i & (o_p ^ o_q) == 0 on all 64 seeds: {len(miss_and_xor_all)}")

    # 8. Also check: can (v_a & v_b) ^ (v_c & v_d) be killed WITHOUT 2080^2 check?
    # Check if for all (a, b) with a <= b, min popcount of (v_a & v_b & lo_mask)
    min_lo_and_wt = min(popcount(cols[a] & cols[b] & lo_mask) for a in range(64) for b in range(a, 64))
    max_lo_and_wt = max(popcount(cols[a] & cols[b] & lo_mask) for a in range(64) for b in range(a, 64))
    print(f"popcount of (v_a & v_b) on lo32: min={min_lo_and_wt}, max={max_lo_and_wt}")

    # Check if for all (a, b) and (c, d) with {a,b} != {c,d}, (v_a & v_b) & lo_mask != (v_c & v_d) & lo_mask!
    # Wait: even simpler! Can (v_a & v_b) & lo_mask == (v_c & v_d) & lo_mask? Already checked: lo_collisions == 0!
    # Check ALSO for v_a & v_b ^ v_hi: can we check min weight of (v_a & v_b) ^ o_c ^ o_d ^ c1 != v_hi directly?
    # Note: since decode((v_a & v_b) ^ v_hi) has weight >= min_w_vhi >= 18, and decode(1) has weight 28,
    # min_w_vhi_1 is also >= 18! Since any affine form of length <= 2 has weight <= 2,
    # 2 < min(min_w_vhi, min_w_vhi_1) immediately kills ALL (o_a & o_b) ^ o_c ^ o_d ^ c1 = v_hi!
    # EVEN BETTER: can we kill (o_a & o_b) ^ o_c ^ o_d ^ c1 = v_hi WITHOUT checking all 2080 pairs via dualRows?!
    # Wait: how fast is checking 2080 pairs in Lean? Let's think!
    # Wait: can (o_a & o_b) ^ o_c ^ o_d = v_hi even happen? Let's check simpler witnesses too!
    # Wait: on ALL 64 seeds, for fixed a, b, c, d, does there exist r with o_a=0 and o_c^o_d^v_hi=1?
    miss_ab_cd = 0
    for a in range(64):
        zero_a = (~cols[a]) & M
        for c in range(64):
            for d in range(c, 64):
                if (zero_a & (cols[c] ^ cols[d] ^ v_hi)) == 0:
                    miss_ab_cd += 1
    print(f"triples (a, c<=d) where o_a=0 implies o_c^o_d=v_hi: {miss_ab_cd}")
    miss_ab_cd_1 = 0
    for a in range(64):
        zero_a = (~cols[a]) & M
        for c in range(64):
            for d in range(c, 64):
                if (zero_a & (cols[c] ^ cols[d] ^ v_hi ^ M)) == 0:
                    miss_ab_cd_1 += 1
    print(f"triples (a, c<=d) where o_a=0 implies o_c^o_d^1=v_hi: {miss_ab_cd_1}")

    # Check if for all distinct a, b, c, d, can we kill (o_a & o_b) ^ (o_c & o_d) = v_hi using just (o_a=0 & o_c=0 & hi32)?
    miss_ac_hi = 0
    for a in range(64):
        for c in range(64):
            if ((~cols[a]) & (~cols[c]) & hi_mask) == 0:
                miss_ac_hi += 1
    print(f"pairs (a, c) where no upper seed has o_a=0 and o_c=0: {miss_ac_hi}")

    # WAIT A SECOND! Look at miss_ac_hi!!
    # If there is an upper seed r in 32..63 with o_a(r) = 0 AND o_c(r) = 0:
    # Then at seed64 r: (o_a & o_b) ^ (o_c & o_d) = (0 & o_b) ^ (0 & o_d) = 0 != 1 = v_hi(r)!!
    # OH!! MY!! GOD!!

if __name__ == "__main__":
    main()
