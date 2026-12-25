#!/usr/bin/env python3
"""
Check the EXACT minimal set of obs properties needed across ALL cases:
  - Piece 1 (Obs-Pure) + Case 1 (M = 58): the 65 surviving (Phi0, Phi1) pairs
  - Case 2a (M = 57, K = 2, k = 1)
  - Case 2b (M = 57, K = 2, k = 2): the 152 patterns
  - Case 3 (M = 57, K = 3)
  - Case 4 (M = 56, K = 3)

Specifically, test what survives AFTER applying:
  (P1) Full GF(2) rank of V[0..63] on W_64, with weights(T)=35, weights(~T)=31, weights(1)=28
       (kills ANY affine relation over GF(2) of <= 4 obs bits equal to 0, 1, T, ~T on W_64!)
  (P2) Pairwise surjectivity of (o_a, o_b) (a != b) on W_top AND on W_bot!
       (kills ANY pattern on <= 2 obs bits on W_top or W_bot, and ANY pattern on 3 or 4 obs bits
        that forbids an entire 2-bit projection on W_top OR on W_bot!)
  (P3) W_extra single-obs implication: forall j != m >= 5, forall a, (w_j ^ w_m) does not imply o_a = pol!
"""
from check_m58 import surviving_pairs
from audit_case2b import need_obs_check, tt_anf

def forbids_subproj(m, mask, d=2):
    """True if mask (on m bits) contains a full fiber of some <= d bit projection."""
    if mask == 0:
        return False
    if m <= d:
        return True
    from itertools import combinations
    for keep in combinations(range(m), d):
        drop = [b for b in range(m) if b not in keep]
        for vals in range(1 << d):
            # check if all 2^(m-d) completions are set in mask
            all_set = True
            for dvals in range(1 << (m - d)):
                inp = 0
                for idx, b in enumerate(keep):
                    if (vals >> idx) & 1:
                        inp |= (1 << b)
                for idx, b in enumerate(drop):
                    if (dvals >> idx) & 1:
                        inp |= (1 << b)
                if not ((mask >> inp) & 1):
                    all_set = False
                    break
            if all_set:
                return True
    return False

def is_affine(m, tt):
    """True if m-var truth table tt is an affine function over GF(2) (degree <= 1)."""
    c = [(tt >> i) & 1 for i in range(1 << m)]
    for b in range(m):
        for i in range(1 << m):
            if i & (1 << b):
                c[i] ^= c[i ^ (1 << b)]
    return all(c[i] == 0 for i in range(1 << m) if bin(i).count('1') > 1)

# 1. Check Case 2b against (P1) + (P2)!
rem_2b = []
for (m, fb, ft), (f1, f2, used_u, types) in sorted(need_obs_check.items()):
    if forbids_subproj(m, fb, 2) or forbids_subproj(m, ft, 2):
        continue
    # Check if (fb == ft) and it forbids an affine hyperplane (i.e. sum of <=3 vars = const on W_64!)
    # Or if fb forbids parity 0 and ft forbids parity 1 (i.e. sum = T on W_64!)
    def is_affine_eq(m, mask):
        # mask is 1 where f(x) != target, so allowed = ~mask has size 2^(m-1) and is an affine hyperplane
        # i.e. mask itself is an affine function (degree <= 1) of m vars (and non-constant)!
        return mask != 0 and mask != ((1 << (1 << m)) - 1) and is_affine(m, mask)
    if is_affine_eq(m, fb) and is_affine_eq(m, ft):
        # Check if same linear part! (either fb == ft -> linear comb = const on W_64,
        # or fb == ~ft -> linear comb = T or ~T on W_64!)
        full = (1 << (1 << m)) - 1
        if fb == ft or fb == (full ^ ft):
            continue  # KILLED BY P1 (V^-1 on W_64)!!
    rem_2b.append(((m, fb, ft), (f1, f2, used_u, types)))

print(f"Case 2b remaining after (P1: V^-1 on W_64) + (P2: pairwise on W_top & W_bot): {len(rem_2b)}")
for (m, fb, ft), (f1, f2, used_u, types) in rem_2b:
    print(f"  m={m}, fb=0x{fb:02x}, ft=0x{ft:02x}: f1=[{tt_anf(f1)}], f2=[{tt_anf(f2)}]")

# 2. Check the 65 surviving (Phi0, Phi1) pairs (Obs-Pure + Case 1 M=58) against (P1) + (P2)!
rem_m58 = []
for (m, p0, p1), (r, s0, s1) in sorted(surviving_pairs.items()):
    full = (1 << (1 << m)) - 1
    fb = p0           # forbidden on W_bot: where Phi0 == 1
    ft = full ^ p1    # forbidden on W_top: where Phi1 == 0
    if forbids_subproj(m, fb, 2) or forbids_subproj(m, ft, 2):
        continue
    # Check P1: if p0 is affine and p1 is affine with same linear part (p0 == p1 or p0 == ~p1)
    if is_affine(m, p0) and is_affine(m, p1) and (p0 == p1 or p0 == (full ^ p1)):
        continue  # KILLED BY P1 (V^-1 on W_64)!!
    rem_m58.append(((m, p0, p1), (r, s0, s1)))

print(f"\nObs-Pure + Case 1 (M=58) remaining after (P1) + (P2): {len(rem_m58)}")
for (m, p0, p1), (r, s0, s1) in rem_m58:
    print(f"  m={m} (r={r}): Phi0=[{s0}], Phi1=[{s1}]")
