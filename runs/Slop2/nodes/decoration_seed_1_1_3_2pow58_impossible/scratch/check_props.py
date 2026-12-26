#!/usr/bin/env python3
"""Check all 20 empirical properties of decorationObs(1, 1) on seed64."""

from analyze_1_1 import decorationSeed, seed64, MASK64

obs11 = [decorationSeed(seed64(r), 1, 1) for r in range(64)]
cols = [sum((((obs11[r] >> i) & 1) << r) for r in range(64)) for i in range(64)]
B0_MASK = (1 << 32) - 1
B1_MASK = MASK64 ^ B0_MASK
VHI = B1_MASK

def check(name, cond):
    print(f"[{'PASS' if cond else 'FAIL'}] {name}")
    return cond

# 3. not_zero_B0
check("3. not_zero_B0", all((cols[i] & B0_MASK) != 0 for i in range(64)))

# 4. not_one_B1
check("4. not_one_B1", all(((~cols[i]) & B1_MASK) != 0 for i in range(64)))

# 5. not_zero_B1
check("5. not_zero_B1", all((cols[i] & B1_MASK) != 0 for i in range(64)))

# 6. pair_11_B0
check("6. pair_11_B0", all((cols[i] & cols[j] & B0_MASK) != 0 for i in range(64) for j in range(64)))

# 7. pair_11_B1
check("7. pair_11_B1", all((cols[i] & cols[j] & B1_MASK) != 0 for i in range(64) for j in range(64)))

# 8. pair_00_B1
check("8. pair_00_B1", all(((~cols[i]) & (~cols[j]) & B1_MASK) != 0 for i in range(64) for j in range(64)))

# 9. pair_eq_B1
check("9. pair_eq_B1", all(((~(cols[i] ^ cols[j])) & B1_MASK) != 0 for i in range(64) for j in range(64) if i != j))

# 10. pair_neq_B1
check("10. pair_neq_B1", all(((cols[i] ^ cols[j]) & B1_MASK) != 0 for i in range(64) for j in range(64) if i != j))

# 11. pair_01_B0
check("11. pair_01_B0", all(((~cols[i]) & cols[j] & B0_MASK) != 0 for i in range(64) for j in range(64) if i != j))

# 12. pair_01_B1
check("12. pair_01_B1", all(((~cols[i]) & cols[j] & B1_MASK) != 0 for i in range(64) for j in range(64) if i != j))

# 13. not_one_B1_half (for l < 5, i != l, exists r in B1 with w_l = 1 and o_i = 0)
check("13. not_one_B1_half", all((cols[l] & (~cols[i]) & B1_MASK) != 0 for l in range(5) for i in range(64) if i != l))

# 14. not_zero_B0_half (for l < 5, i != l, exists r in B0 with w_l = 0 and o_i = 1)
check("14. not_zero_B0_half", all(((~cols[l]) & cols[i] & B0_MASK) != 0 for l in range(5) for i in range(64) if i != l))

# 15. B0_xor2_not_const
check("15a. B0_neq (i!=j)", all(((cols[i] ^ cols[j]) & B0_MASK) != 0 for i in range(64) for j in range(64) if i != j))
check("15b. B0_eq (all i,j)", all(((~(cols[i] ^ cols[j])) & B0_MASK) != 0 for i in range(64) for j in range(64)))

# 16. B0_xor3_not_zero (distinct i, j, l)
fail16 = 0
for i in range(64):
    for j in range(i + 1, 64):
        c_ij = (cols[i] ^ cols[j]) & B0_MASK
        for l in range(j + 1, 64):
            if (c_ij ^ (cols[l] & B0_MASK)) == 0:
                fail16 += 1
check(f"16. B0_xor3_not_zero (fails={fail16})", fail16 == 0)

# 17. B0_and_xor_not_zero (unless i == j == l)
fail17 = 0
for i in range(64):
    for j in range(i, 64):
        c_and = cols[i] & cols[j] & B0_MASK
        for l in range(64):
            if i == j == l:
                continue
            if (c_and ^ (cols[l] & B0_MASK)) == 0:
                fail17 += 1
check(f"17. B0_and_xor_not_zero (fails={fail17})", fail17 == 0)

# 18. half0_lin_indep: forall i l m b, exists r, o_i=0 and (o_l^o_m^b) != v_hi
# Note: when l==m, o_l^o_m = 0, so this also covers len 0!
# And we also check len 1: forall i l b, exists r, o_i=0 and (o_l^b) != v_hi
fail18_1 = 0
fail18_2 = 0
for i in range(64):
    M = (~cols[i]) & MASK64
    for l in range(64):
        t1 = (cols[l] ^ VHI) & M
        if t1 == 0 or t1 == M:
            fail18_1 += 1
        for m in range(l, 64):
            t2 = (cols[l] ^ cols[m] ^ VHI) & M
            if t2 == 0 or t2 == M:
                fail18_2 += 1
check(f"18a. half0_lin_indep len1 (fails={fail18_1})", fail18_1 == 0)
check(f"18b. half0_lin_indep len0&2 (fails={fail18_2})", fail18_2 == 0)

# 19. half1_lin_indep: forall i l b, exists r, o_i=1 and (o_l^b) != v_hi (and len 0)
fail19 = 0
for i in range(64):
    M = cols[i] & MASK64
    if (VHI & M) == 0 or (VHI & M) == M:
        fail19 += 1
    for l in range(64):
        t = (cols[l] ^ VHI) & M
        if t == 0 or t == M:
            fail19 += 1
check(f"19. half1_lin_indep (fails={fail19})", fail19 == 0)

# 20. seed64_and_xor_pair: forall l, forall i != j, exists r in 0..63, o_l=1 and o_i != o_j
fail20 = 0
for l in range(64):
    for i in range(64):
        for j in range(i + 1, 64):
            if (cols[l] & (cols[i] ^ cols[j]) & MASK64) == 0:
                fail20 += 1
check(f"20. seed64_and_xor_pair (fails={fail20})", fail20 == 0)

# Bonus 21: Check what we need for B0 with <= 1 or 2 bits of {0..4} cleared?
# Wait: check not_zero_B0_quarter: forall l1, l2 < 5, forall i not in {l1, l2}, exists r in B0 with w_l1=0, w_l2=0, o_i=1
fail21 = 0
for l1 in range(5):
    for l2 in range(l1 + 1, 5):
        M = (~cols[l1]) & (~cols[l2]) & B0_MASK
        for i in range(64):
            if i == l1 or i == l2:
                continue
            if (cols[i] & M) == 0:
                fail21 += 1
check(f"21. not_zero_B0_quarter (fails={fail21})", fail21 == 0)

# Bonus 22: Check B0_xor2_not_const on B0_half (1 bit l < 5 cleared)
fail22 = 0
for l in range(5):
    M = (~cols[l]) & B0_MASK
    for i in range(64):
        for j in range(i + 1, 64):
            if ((cols[i] ^ cols[j]) & M) == 0:
                fail22 += 1
check(f"22. B0_half_neq (fails={fail22})", fail22 == 0)

# Bonus 23: Check B1_half_not_zero (1 bit l < 5 set, i != l -> exists r in B1, w_l=1 and o_i=1)
fail23 = 0
for l in range(5):
    M = cols[l] & B1_MASK
    for i in range(64):
        if (cols[i] & M) == 0:
            fail23 += 1
check(f"23. B1_half_not_zero (fails={fail23})", fail23 == 0)
