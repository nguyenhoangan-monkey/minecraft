# Exact gate count calculator for GF(2) circuits {const, xor, and}
# Standard costs:
# - 2-input XOR: 1 gate
# - 2-input AND: 1 gate
# - Half adder (2 -> 2): 1 XOR + 1 AND = 2 gates
# - Full adder (3 -> 2): 2 XOR + 2 AND + 1 XOR = 5 gates
#   (sum = a ^ b ^ c; carry = (a & b) ^ (c & (a ^ b)): 2 xors for sum, 2 ands + 1 xor for carry = 5 gates!)
# - Bitwise NOT: 1 gate (sharing one const true across the whole circuit)
# - Ripple-carry 64-bit add (x + y): bit 0 is HA (2 gates), bits 1..62 are FA (62*5=310), bit 63 is 2 XOR (2) => 314 gates!
#   Matches runs/Slop exact measurement `addCost 64 = 314`!

K_MIX1 = 0xbf58476d1ce4e5b9
K_MIX2 = 0x94d049bb133111eb
INV_A  = pow(K_MIX1, -1, 1 << 64)
INV_B  = pow(K_MIX2, -1, 1 << 64)

def naf_terms(c, width=64):
    """Returns list of (shift, sign) with sign in {+1, -1} representing c mod 2^width."""
    terms = []
    n = c & ((1 << width) - 1)
    shift = 0
    while n > 0 and shift < width:
        if n & 1:
            z = 2 - (n & 3) # +1 or -1
            terms.append((shift, z))
            n -= z
        n >>= 1
        shift += 1
    return terms

def csa_mul_const_cost(c, width=64, use_naf=True):
    """Exact gate cost of Wallace/Dadda CSA tree + final ripple-carry adder for (x * c) mod 2^width."""
    if use_naf:
        terms = naf_terms(c, width)
    else:
        terms = [(i, 1) for i in range(width) if (c >> i) & 1]
    # Count bit heights in each column 0..width-1.
    # For a negative term -(x << s) = (~x << s) + (1 << s) mod 2^width:
    # ~x needs (width - s) NOT gates (assuming 1 shared const true), plus +1 at column s (or fold constants into one constant!).
    col_heights = [0] * width
    not_gates = 0
    const_offset = 0
    for s, sign in terms:
        for b in range(s, width):
            col_heights[b] += 1
        if sign == -1:
            not_gates += (width - s)
            const_offset = (const_offset + (1 << s)) & ((1 << width) - 1)
    # Add constant offset bits (note: adding a constant bit 1 in a column is cheaper, ~2-3 gates, we'll ignore const_offset for a conservative LOWER bound!)
    # Reduce every column to height <= 2 using FA (3->2, cost 5) and HA (2->2, cost 2).
    # Actually, EVERY full adder reduces total bit-count across all columns by 1 (3 bits -> 1 bit in col i + 1 bit in col i+1, or 0 if i=width-1)!
    # Wait: if we count FA/HA step-by-step greedily from LSB to MSB:
    heights = list(col_heights)
    fa = 0
    ha = 0
    while max(heights) > 2:
        new_h = [0] * width
        for i in range(width):
            h = heights[i]
            while h >= 3:
                fa += 1
                h -= 3
                new_h[i] += 1
                if i + 1 < width:
                    new_h[i + 1] += 1
            if h == 2 and i < width - 1:
                # keep 2 for final adder (Dadda)
                new_h[i] += 2
            else:
                new_h[i] += h
        heights = new_h
    # Final ripple-carry adder on remaining heights (<= 2 per column)
    # Exact cost: for each column i, if heights[i] == 2 (and carry in), FA=5 (or HA=2 if no carry in; top bit only needs XOR)
    carry_possible = False
    final_gates = 0
    for i in range(width):
        h = heights[i]
        if i == width - 1:
            # only need sum bit
            tot = h + (1 if carry_possible else 0)
            if tot >= 2:
                final_gates += (tot - 1) # XORs only
        else:
            if not carry_possible:
                if h == 2:
                    final_gates += 2 # HA
                    carry_possible = True
                # if h <= 1, no gates, no carry
            else:
                if h == 2:
                    final_gates += 5 # FA
                    carry_possible = True
                elif h == 1:
                    final_gates += 2 # HA
                    carry_possible = True
                # if h == 0, carry just passes through as sum, carry_possible becomes False
                else:
                    carry_possible = False
    # Note: for NAF, ~x can be computed ONCE for all 64 bits (64 gates) and shifted/reused!
    shared_not = width if any(sign == -1 for _, sign in terms) else 0
    return {
        "terms": len(terms),
        "total_bits": sum(col_heights),
        "fa": fa,
        "final_add": final_gates,
        "shared_not": shared_not,
        "total_gates": 5 * fa + final_gates + shared_not,
    }

print("=== Exact CSA Constant Multiplication Gate Counts (64-bit) ===")
for name, c in [("K_MIX1", K_MIX1), ("K_MIX2", K_MIX2), ("invA", INV_A), ("invB", INV_B)]:
    r_bin = csa_mul_const_cost(c, 64, use_naf=False)
    r_naf = csa_mul_const_cost(c, 64, use_naf=True)
    print(f"{name:6s} (binary): terms={r_bin['terms']:2d}, bits={r_bin['total_bits']:4d}, FA={r_bin['fa']:3d}, final={r_bin['final_add']:3d} => TOTAL = {r_bin['total_gates']} gates")
    print(f"{name:6s} (NAF   ): terms={r_naf['terms']:2d}, bits={r_naf['total_bits']:4d}, FA={r_naf['fa']:3d}, final={r_naf['final_add']:3d} => TOTAL = {r_naf['total_gates']} gates")

# Also check 3-bit window CSE (precompute 3x, 5x, 7x = 3 adders ~ 940 gates, then ~11 nonzero 3-bit windows)
def window3_cost(c, width=64):
    # Signed 3-bit recoding (radix-8 Booth): digits in {-3,-2,-1,0,1,2,3,4} -> odd magnitudes {1, 3}, or unsigned {1,3,5,7}
    # Actually with Booth radix-8 (4 bits at a time -> 3 bits/step), odd magnitudes are {1, 3} ONLY? No: radix-8 needs {±1, ±3} plus ±2,±4 (shifts of 1)! Wait: 5 is +8 - 3, 7 is +8 - 1!
    # YES! Signed digit radix-8 ONLY needs {1x, 3x} (plus shifts and negations)!
    # At most ceil(64/3) = 22 digits, of which ~3/4 = ~16 are nonzero!
    n = c
    digits = []
    shift = 0
    while n > 0 and shift < width:
        if n & 1:
            # take mod 8 in [-3, 4], wait odd mod 8 is in {1, 3, -3, -1}
            d = n & 7
            if d == 5: d = -3
            elif d == 7: d = -1
            digits.append((shift, d))
            n -= d
        n >>= 1
        shift += 1
    # Need 3x = x + (x<<1) (312 gates), ~x (64 gates), ~(3x) (64 gates)
    col_heights = [0] * width
    for s, d in digits:
        for b in range(s, width):
            col_heights[b] += 1
    heights = list(col_heights)
    fa = 0
    while max(heights) > 2:
        new_h = [0] * width
        for i in range(width):
            h = heights[i]
            while h >= 3:
                fa += 1
                h -= 3
                new_h[i] += 1
                if i + 1 < width:
                    new_h[i + 1] += 1
            new_h[i] += h
        heights = new_h
    return len(digits), sum(col_heights), 312 + 128 + 5 * fa + 314

print("\n=== Radix-8 Signed-Digit ({±1, ±3}) CSA Multiplication Estimates (64-bit) ===")
for name, c in [("K_MIX1", K_MIX1), ("K_MIX2", K_MIX2), ("invA", INV_A), ("invB", INV_B)]:
    nd, tb, tot = window3_cost(c, 64)
    print(f"{name:6s}: {nd:2d} signed digits, {tb:3d} input bits => ~{tot} gates")

print("\n=== Summary of Minimum Forward / Backward Pipeline Costs ===")
k1 = window3_cost(K_MIX1)[2]
k2 = window3_cost(K_MIX2)[2]
ia = window3_cost(INV_A)[2]
ib = window3_cost(INV_B)[2]
mix_cost = k1 + k2 + 34 + 37 + 33
mix_inv_cost = ia + ib + 35 + 47 + 38
xset_cost = 2 * mix_cost + 314 + 33
next64_cost = 2 * 314 + 3 * 64 # 2 adds + 3 xors (h=hi^lo, rotl^h, ^h<<21) = 820!
nextlongj_cost = 2 * next64_cost + 154 # 2 next64 + 32-bit sign-extend add
print(f"mix64 (radix-8 CSA)     ≈ {mix_cost} gates (vs runs/Slop 8,916)")
print(f"mix64^-1 (radix-8 CSA)  ≈ {mix_inv_cost} gates")
print(f"xSetSeed (radix-8 CSA)  ≈ {xset_cost} gates (vs runs/Slop 18,210)")
print(f"4 x next64 + 2 nextLongJ≈ {2 * nextlongj_cost} gates")
print(f"Full D(w,1,1) (1 eval)  ≈ {xset_cost + 2 * nextlongj_cost + 314 + 64} gates (budget = 4096)")
