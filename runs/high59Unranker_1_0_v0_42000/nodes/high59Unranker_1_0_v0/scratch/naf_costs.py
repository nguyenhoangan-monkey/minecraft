"""Estimate gate costs of constant multiplications and the whole shared V0 circuit."""
M64 = (1 << 64) - 1
kSilver = 0x6a09e667f3bcc909
kGolden = 0x9e3779b97f4a7c15
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb


def naf(k, w):
    """NAF digits of k mod 2^w as list of (sign, pos) with pos < w."""
    digs = []
    i = 0
    k = k % (1 << w)
    while k and i < w:
        if k & 1:
            if i == w - 1:
                d = 1  # top bit: +1 or -1 same mod 2^w
            else:
                d = 2 - (k & 3)
            digs.append((d, i))
            k -= d
        k >>= 1
        i += 1
    return digs


def binary(k, w):
    return [(1, i) for i in range(w) if (k >> i) & 1]


def add_cost(width):
    # add a width-bit summand into width-bit accumulator, mod 2^width, no carry in
    if width <= 0:
        return 0
    if width == 1:
        return 1
    return 2 + 5 * (width - 2) + 2


def sub_cost(width):
    if width <= 0:
        return 0
    if width == 1:
        return 1
    return 3 + 5 * (width - 2) + 2


def mul_cost(k, w, digs):
    # start with a positive term with smallest position (free); others add/sub
    assert sum(d << p for d, p in digs) % (1 << w) == k % (1 << w)
    pos = [p for d, p in digs if d == 1]
    start = min(pos)
    total = 0
    for d, p in digs:
        if p == start and d == 1:
            continue
        total += add_cost(w - p) if d == 1 else sub_cost(w - p)
    return total


for name, k in [("kMix1", kMix1), ("kMix2", kMix2)]:
    for w in [64, 36, 33, 6]:
        dn = naf(k, w)
        db = binary(k, w)
        print(name, w, "naf digits", len(dn), "cost", mul_cost(k, w, dn),
              "| binary digits", len(db), "cost", mul_cost(k, w, db))
    print(name, "NAF:", naf(k, 64))
