MASK64 = (1 << 64) - 1
kMix1 = 0xbf58476d1ce4e5b9
kMix2 = 0x94d049bb133111eb
invA  = pow(kMix1, -1, 1 << 64)
invB  = pow(kMix2, -1, 1 << 64)

def to_naf(n):
    """Non-Adjacent Form (signed binary digits -1, 0, +1)."""
    digits = []
    while n > 0:
        if n & 1:
            d = 2 - (n % 4)
            n -= d
            digits.append(d)
        else:
            digits.append(0)
        n >>= 1
    return digits

def wallace_mul_const_cost(C, width):
    """Estimate exact GF(2) gate cost of x * C mod 2^width using NAF + Wallace tree (3:2 counters)."""
    C_trunc = C & ((1 << width) - 1)
    naf = to_naf(C_trunc)
    # Count bits per column in partial product array (positive and negative via ~x + 1)
    cols = [0] * width
    neg_count = 0
    for shift, d in enumerate(naf):
        if d == 0 or shift >= width:
            continue
        for j in range(shift, width):
            cols[j] += 1
        if d == -1:
            neg_count += 1
    # Compressing column heights down to 2 per column:
    # Each full adder (3->2) consumes 1 bit net in the array and costs 5 GF(2) gates.
    # Plus inverting neg_count rows (~x) costs 1 XOR per bit (with shared const 1), plus constant correction.
    # Actually let's count exact 3:2 + 2:2 reductions ignoring negation overhead (strict lower bound for Wallace).
    total_bits = sum(cols)
    # Final CPA needs <= 2 bits per col, roughly 2*width bits left (actually col 0 has 1 bit, etc.)
    # Exact Wallace compression:
    c = cols[:]
    fa = 0
    ha = 0
    while max(c) > 2:
        nxt = [0] * width
        for j in range(width):
            n_fa = c[j] // 3
            rem = c[j] % 3
            fa += n_fa
            nxt[j] += n_fa + rem
            if j + 1 < width:
                nxt[j + 1] += n_fa
        c = nxt
    # Final 2-row CPA: each bit with 2 inputs needs FA (5 gates) except first needs HA (2 gates) and last needs 2 XOR
    cpa_bits = sum(1 for x in c if x >= 2)
    cpa_gates = max(0, 5 * cpa_bits - 5)
    # Even ignoring negation XORs:
    return fa * 5 + ha * 2 + cpa_gates, len([d for d in naf if d != 0]), total_bits

# Also compute greedy CSE (shift-and-add DAG) cost for constant multiplication!
def cse_mul_const_cost(C, width):
    """Greedy common-subexpression elimination (windowed odd-multiples) for x * C mod 2^width."""
    C_trunc = C & ((1 << width) - 1)
    best = (10**9, None)
    # Window size w = 2, 3, 4, 5: precompute odd multiples 1, 3, 5, ..., 2^w - 1
    for w in [2, 3, 4, 5, 6]:
        # Precompute odd multiples up to 2^(w-1) - 1? For signed window width w, odd magnitudes up to 2^(w-1)-1
        max_odd = (1 << (w - 1)) - 1 if w >= 2 else 1
        # Sliding signed window decomposition of C_trunc
        n = C_trunc
        terms = [] # (shift, signed_odd)
        shift = 0
        while n > 0:
            if (n & 1) == 0:
                n >>= 1
                shift += 1
            else:
                mod = 1 << w
                d = n & (mod - 1)
                if d >= (1 << (w - 1)):
                    d -= mod
                terms.append((shift, d))
                n -= d
                n >>= 1
                shift += 1
        # Which positive odd multiples > 1 are actually used?
        used_odds = sorted(set(abs(d) for _, d in terms if abs(d) > 1))
        # Cost to build each used odd multiple (each takes at least 1 addition of full width, approx 5*width - 6)
        # Wait: more precisely, if max shift where odd m is used is s_min, we only need width - s_min bits of m*x!
        pre_cost = 0
        # Build all needed odd multiples greedily from 1 and previously built
        built = {1: 0} # val -> min_shift needed
        for m in used_odds:
            min_s = min(s for s, d in terms if abs(d) == m)
            need_w = max(0, width - min_s)
            # Each new odd multiple takes 1 addition of width need_w (optimistic: 1 adder per odd)
            pre_cost += max(0, 5 * need_w - 6)
        # Now sum the terms using adder chain (sorted by descending shift saves width!)
        # Actually summing from highest shift down or lowest shift up:
        # Wait: if term i has shift s_i, adding term i into accumulator only modifies bits s_i..width-1!
        add_cost = 0
        for s, d in terms[1:]:
            need_w = max(0, width - s)
            add_cost += max(0, 5 * need_w - 6)
            if d < 0:
                add_cost += need_w # negation XORs
        tot = pre_cost + add_cost
        if tot < best[0]:
            best = (tot, (w, len(used_odds), len(terms), pre_cost, add_cost))
    return best

print(f"kMix1 = {kMix1:#018x}, popcount={bin(kMix1).count('1')}, NAF weight={len([d for d in to_naf(kMix1) if d])}")
print(f"kMix2 = {kMix2:#018x}, popcount={bin(kMix2).count('1')}, NAF weight={len([d for d in to_naf(kMix2) if d])}")
print(f"invA  = {invA:#018x}, popcount={bin(invA).count('1')}, NAF weight={len([d for d in to_naf(invA) if d])}")
print(f"invB  = {invB:#018x}, popcount={bin(invB).count('1')}, NAF weight={len([d for d in to_naf(invB) if d])}")

for name, C in [("kMix1", kMix1), ("kMix2", kMix2), ("invA", invA), ("invB", invB)]:
    for w in [64, 59, 48, 32]:
        wc, nw, tb = wallace_mul_const_cost(C, w)
        cc, info = cse_mul_const_cost(C, w)
        print(f"{name:5s} w={w:2d}: Wallace>={wc:4d} (NAF={nw:2d}, bits={tb:3d}), WindowedCSE={cc:4d} {info}")

# Cone of influence of mix64(x) bit j:
print("\n--- Exact cone-of-influence of mix64(x)[j] ---")
# y = x2 ^ (x2 >> 31), x2 = z2 * kMix2, z2 = x1 ^ (x1 >> 27), x1 = z1 * kMix1, z1 = x ^ (x >> 30)
for j in [0, 1, 5, 16, 31, 32, 33, 47, 63]:
    # y[j] depends on x2[j] and (if j+31 < 64) x2[j+31]
    max_x2 = j + 31 if j + 31 < 64 else j
    # x2[0..max_x2] depends on z2[0..max_x2]
    # z2[0..max_x2] depends on x1[0..min(63, max_x2 + 27)]
    max_x1 = min(63, max_x2 + 27)
    # x1[0..max_x1] depends on z1[0..max_x1], which depends on x[0..min(63, max_x1+30)]
    max_x = min(63, max_x1 + 30)
    c1, _ = cse_mul_const_cost(kMix1, max_x1 + 1)
    c2, _ = cse_mul_const_cost(kMix2, max_x2 + 1)
    print(f"mix64(x)[{j:2d}]: needs x2[0..{max_x2:2d}] (w={max_x2+1:2d}, ~{c2:4d}g), x1[0..{max_x1:2d}] (w={max_x1+1:2d}, ~{c1:4d}g), total>={c1+c2:4d}g")
