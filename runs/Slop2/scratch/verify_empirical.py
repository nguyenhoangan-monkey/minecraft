"""Independent check of the 64-seed certificate for decorationObs 1 1.

Bit r of a u64 x is (x >> r) & 1. The test seeds are the same as in
Minecraft/Decoration/Example_1_0.lean.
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


def rank(vs):
    basis = []
    for v in vs:
        x = v
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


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
        if bin(inv_rows[i] & target).count("1") % 2:
            x |= 1 << i
    return x


def main():
    for w in list(range(64)) + [1 << k for k in range(64)] + [M]:
        obs = decoration_seed(w, 1, 1)
        for j in range(5):
            assert bit(obs, j) == bit(w, j), (hex(w), j)

    obs = [decoration_seed(seed64(r), 1, 1) for r in range(64)]
    cols = []
    for i in range(64):
        v = 0
        for r in range(64):
            if bit(obs[r], i):
                v |= 1 << r
        cols.append(v)

    assert rank(cols) == 64
    inv_rows = invert_obs(cols)
    for i in range(64):
        for k in range(64):
            assert (bin(inv_rows[i] & cols[k]).count("1") % 2) == (1 if i == k else 0)

    v_hi = ((1 << 32) - 1) << 32
    ones_mask = decode(inv_rows, M)
    vhi_mask = decode(inv_rows, v_hi)
    xor_mask = decode(inv_rows, M ^ v_hi)
    assert ones_mask == 0x3F5B2C08DC204AE4
    assert vhi_mask == 0x7128F21C65F8EEF5
    assert xor_mask == 0x4E73DE14B9D8A411
    assert bin(ones_mask).count("1") == 28
    assert bin(vhi_mask).count("1") == 35
    assert bin(xor_mask).count("1") == 31

    min_and = min(
        bin(decode(inv_rows, (cols[a] & cols[b]) ^ v_hi)).count("1")
        for a in range(64)
        for b in range(a, 64)
    )
    assert min_and >= 18

    for i in range(64):
        assert any(bit(decoration_seed(r, 1, 1), i) for r in range(32))
        assert any(bit(decoration_seed(0xFFFFFFFFFFFFFFE0 | k, 1, 1), i) == 0 for k in range(32))

    for l in range(64):
        for i in range(64):
            assert any(
                (bit(obs[r], l) ^ (1 if r >= 32 else 0)) == 1 and bit(obs[r], i) == 0
                for r in range(64)
            )

    for i in range(64):
        for j in range(64):
            assert any(bit(decoration_seed(r, 1, 1), i) and bit(decoration_seed(r, 1, 1), j) for r in range(32))

    # The (1, 0) bit-4 families fail only at observation bit 4.
    assert [i for i in range(64) if not any(bit(decoration_seed(r, 1, 1), i) for r in range(16))] == [4]
    print("decorationObs 1 1: low5, rank-64 dual certificate, and high-5 table facts hold")


if __name__ == "__main__":
    main()
