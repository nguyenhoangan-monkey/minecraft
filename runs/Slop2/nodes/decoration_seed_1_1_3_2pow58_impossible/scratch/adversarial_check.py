"""Comprehensive verification & adversarial stress-testing for the
`decoration_seed_1_1_3_2pow58_impossible` proof plan.
"""

import math
from verify_all_props import decoration_seed, seed64, bit, popcount, M, invert_obs, decode


def clog2(n):
    if n <= 1:
        return 0
    return (n - 1).bit_length()


def digit_width(rs):
    return sum(clog2(r) for r in rs)


def digit_bits(rs, g):
    bits = []
    rem = g
    for idx in range(len(rs)):
        tail_prod = 1
        for x in rs[idx + 1:]:
            tail_prod *= x
        d = rem // tail_prod
        rem = rem % tail_prod
        c = clog2(rs[idx])
        for i in range(c):
            bits.append((d >> i) & 1)
    return bits


def test_mixed_radix():
    print("=== Testing Mixed-Radix Lemmas (incl. boundary & adversarial rs) ===")
    # Test rs with small M (M = 1, 2, 3, 4) exhaustively!
    # Lemma 1: rs.prod == 2^M => digitWidth rs == M
    # Lemma 2 (forcing +1): |J| = M, rs.prod <= 2^(M+1) => D <= M+1 OR (all J = 1 => all outside J = 0)
    # Lemma 3 (forcing +2): |J| = M, rs.prod <= 2^(M+2) => D <= M+2 OR (all J = 1 => at most 1 bit outside J is 1)
    test_cases = [
        # (rs, M)
        ([], 0),
        ([1], 0),
        ([1, 1], 0),
        ([2], 1),
        ([1, 2, 1], 1),
        ([3], 1),        # prod=3 <= 4=2^(1+1), D=2=M+1
        ([3], 0),        # prod=3 <= 4=2^(0+2), D=2=M+2
        ([5], 1),        # prod=5 <= 8=2^(1+2), D=3=M+2
        ([3, 3], 2),     # prod=9 <= 16=2^(2+2), D=4=M+2
        ([3, 3], 3),     # prod=9 <= 16=2^(3+1), D=4=M+1
        ([3, 5], 3),     # prod=15 <= 16=2^(3+1), D=5=M+2 -> forcing +1 MUST force all outside J to 0!
        ([3, 5], 2),     # prod=15 <= 16=2^(2+2), D=5=M+3 -> forcing +2 MUST force <= 1 outside J to 1!
        ([3, 3, 3], 4),  # prod=27 <= 32=2^(4+1), D=6=M+2 -> forcing +1!
        ([3, 3, 3], 3),  # prod=27 <= 32=2^(3+2), D=6=M+3 -> forcing +2!
        ([5, 5], 3),     # prod=25 <= 32=2^(3+2), D=6=M+3 -> forcing +2!
        ([7, 3], 3),     # prod=21 <= 32=2^(3+2), D=5=M+2
        ([3, 3, 3, 3], 5),  # prod=81 <= 128=2^(5+2), D=8=M+3 -> forcing +2!
        ([3, 3, 3, 3], 6),  # prod=81 <= 128=2^(6+1), D=8=M+2 -> forcing +1!
        ([1, 3, 5, 1], 2),  # with 1s! prod=15 <= 16=2^(2+2), D=5=M+3
        ([2, 3, 5], 3),     # prod=30 <= 32=2^(3+2), D=6=M+3 -> forcing +2!
        ([2, 3, 5], 4),     # prod=30 <= 32=2^(4+1), D=6=M+2 -> forcing +1!
        ([9, 3], 3),        # prod=27 <= 32=2^(3+2), D=6=M+3 -> forcing +2!
        ([17], 3),          # prod=17 <= 32=2^(3+2), D=5=M+2
        ([15, 2], 3),       # prod=30 <= 32=2^(3+2), D=5=M+2
        ([15, 3], 4),       # prod=45 <= 64=2^(4+2), D=6=M+2
        ([5, 5, 5], 5),     # prod=125 <= 128=2^(5+2), D=9=M+4 -> forcing +2!
        ([3, 3, 3, 2], 4),  # prod=54 <= 64=2^(4+2), D=7=M+3 -> forcing +2!
        ([3, 3, 3, 2], 5),  # prod=54 <= 64=2^(5+1), D=7=M+2 -> forcing +1!
    ]
    import itertools
    for rs, M_val in test_cases:
        prod = 1
        for x in rs:
            prod *= x
        D = digit_width(rs)
        # Check Lemma 1
        if prod == (1 << M_val):
            assert D == M_val, f"Lemma 1 failed for {rs}, M={M_val}: D={D}"
        # Check support bound for ALL g in range(prod)
        for g in range(prod):
            bs = digit_bits(rs, g)
            s = sum(bs)
            assert (1 << s) <= prod, f"Support bound failed: rs={rs}, g={g}"
            if s < D:
                assert (1 << s) < prod, f"Strict support bound failed: rs={rs}, g={g}"
        # Check Lemma 2 (forcing +1) for ALL subsets J of size M_val
        if prod <= (1 << (M_val + 1)) and M_val <= D and D >= M_val + 2:
            for J in itertools.combinations(range(D), M_val):
                Jset = set(J)
                for g in range(prod):
                    bs = digit_bits(rs, g)
                    if all(bs[j] == 1 for j in Jset):
                        outside = [e for e in range(D) if e not in Jset and bs[e] == 1]
                        assert len(outside) == 0, f"Forcing+1 failed: rs={rs}, J={J}, g={g}, outside={outside}"
        # Check Lemma 3 (forcing +2) for ALL subsets J of size M_val
        if prod <= (1 << (M_val + 2)) and M_val <= D and D >= M_val + 3:
            for J in itertools.combinations(range(D), M_val):
                Jset = set(J)
                for g in range(prod):
                    bs = digit_bits(rs, g)
                    if all(bs[j] == 1 for j in Jset):
                        outside = [e for e in range(D) if e not in Jset and bs[e] == 1]
                        assert len(outside) <= 1, f"Forcing+2 failed: rs={rs}, J={J}, g={g}, outside={outside}"
    print(f"PASS: All {len(test_cases)} adversarial mixed-radix test cases passed!")

    # Also test a concrete tight example where prod = 2^58 - ... with D = 59 (e.g. rs = [3, 5, 2^54])
    rs_big = [3, 5, 1 << 54]
    prod_big = 3 * 5 * (1 << 54)
    D_big = digit_width(rs_big)
    print(f"Big example rs=[3, 5, 2^54]: prod={prod_big} <= 2^58 ({1<<58}), D={D_big} (59 = 56+3)")
    assert prod_big <= (1 << 58) and D_big == 59


def test_witnesses_and_3gate():
    print("\n=== Checking Dual-Basis Witnesses & Exact 3-Gate Classification ===")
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
    ones_m = decode(inv_rows, M)
    vhi_m = decode(inv_rows, v_hi)
    xor_m = decode(inv_rows, M ^ v_hi)

    for name, vec in [("onesMask", ones_m), ("vHiMask", vhi_m), ("xorMask", xor_m)]:
        set_bits = [i for i in range(64) if bit(vec, i)]
        print(f"  {name} = {hex(vec)}, weight = {len(set_bits)}, first 7 bits = {set_bits[:7]}")
        assert len(set_bits) >= 7

    # Verify the exact dual row-combination identity:
    # obsRowCombAux dualRows[j] 0 obsTable.toList 0 == 2^j for ALL j in 0..63!
    for j in range(64):
        acc = 0
        for r in range(64):
            if bit(inv_rows[j], r):
                acc ^= obs[r]
        assert acc == (1 << j), f"Dual rowComb mismatch at j={j}: got {hex(acc)}"
        assert (popcount(inv_rows[j] & M) % 2) == bit(ones_m, j)
        assert (popcount(inv_rows[j] & v_hi) % 2) == bit(vhi_m, j)
    print("PASS: Full-rank 64x64 dualRows identity verified for all j in 0..63!")

    # Verify 3-gate obs-only classification WITHOUT needing (|L|=2, b=1)!
    def eval_truth(prog, env_bits):
        vals = list(env_bits)
        for op, a, b in prog:
            if op == 'c0':
                v = 0
            elif op == 'c1':
                v = 1
            elif op == 'xor':
                v = vals[a] ^ vals[b]
            elif op == 'and':
                v = vals[a] & vals[b]
            vals.append(v)
        return vals[-1]

    def truth_table(prog):
        tt = 0
        for mask in range(16):
            bits = [(mask >> i) & 1 for i in range(4)]
            if eval_truth(prog, bits):
                tt |= 1 << mask
        return tt

    gates0 = [('c0', 0, 0), ('c1', 0, 0)]
    for op in ('xor', 'and'):
        for a in range(4):
            for b in range(a, 4):
                gates0.append((op, a, b))

    tts = set()
    prog_of_tt = {}
    for g0 in gates0:
        gates1 = [('c0', 0, 0), ('c1', 0, 0)]
        for op in ('xor', 'and'):
            for a in range(5):
                for b in range(a, 5):
                    gates1.append((op, a, b))
        for g1 in gates1:
            for op in ('c0', 'c1', 'xor', 'and'):
                if op in ('c0', 'c1'):
                    prog = [g0, g1, (op, 0, 0)]
                    tt = truth_table(prog)
                    if tt not in tts:
                        tts.add(tt)
                        prog_of_tt[tt] = prog
                else:
                    for a in range(6):
                        for b in range(a, 6):
                            prog = [g0, g1, (op, a, b)]
                            tt = truth_table(prog)
                            if tt not in tts:
                                tts.add(tt)
                                prog_of_tt[tt] = prog

    var_tts = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
    ALL16 = 0xFFFF

    def is_affine4(tt):
        for m in range(16):
            for c in (0, 1):
                val = ALL16 if c else 0
                for i in range(4):
                    if (m >> i) & 1:
                        val ^= var_tts[i]
                if tt == val:
                    return True
        return False

    def is_zero_when_a0(tt):
        return any((tt & (~v & ALL16)) == 0 for v in var_tts)

    def is_zero_when_aeqb(tt):
        for a in range(4):
            for b in range(a + 1, 4):
                v = var_tts[a] ^ var_tts[b]
                if (tt & (~v & ALL16)) == 0:
                    return True
        return False

    def is_restricted_clause4(tt):
        # ONLY allows: (|L|<=1, b in {0,1}) OR (|L|=2, b=0)!
        affs = [0, ALL16]
        for i in range(4):
            affs.append(var_tts[i])
            affs.append(var_tts[i] ^ ALL16)
        for i in range(4):
            for j in range(i + 1, 4):
                affs.append(var_tts[i] ^ var_tts[j])
        for a in range(4):
            not_a = ~var_tts[a] & ALL16
            for aff in affs:
                if ((tt ^ aff) & not_a) == 0:
                    return True
        return False

    def is_zero_when_a0_c0(tt):
        for a in range(4):
            for c in range(a, 4):
                both_zero = (~var_tts[a] & ~var_tts[c]) & ALL16
                if (tt & both_zero) == 0:
                    return True
        return False

    uncovered = [
        (tt, prog_of_tt[tt]) for tt in tts
        if not (is_affine4(tt) or is_zero_when_a0(tt) or is_zero_when_aeqb(tt)
                or is_restricted_clause4(tt) or is_zero_when_a0_c0(tt))
    ]
    print(f"Uncovered 3-gate truth tables with restricted Clause 4 (b=0 for |L|=2): {len(uncovered)}")
    assert len(uncovered) == 0

    # Verify orMaskList checks for DecObsProps11
    obs_lo32 = obs[:32]
    obs_hi32 = obs[32:]
    sep6_seeds = [
        0xaaaaaaaaaaaaaaa1,
        0xccccccccccccccc0,
        0xf0f0f0f0f0f0f0e0,
        0xff00ff00ff00ff01,
        0xffff0000ffff0000,
        0xffffffff00000003,
    ]
    sep6_obs = [decoration_seed(w, 1, 1) for w in sep6_seeds]

    def or_mask_list(pred, trans, xs, start=0):
        acc = 0
        for idx, x in enumerate(xs):
            r = start + idx
            if pred(r, x):
                acc |= trans(r, x)
        return acc

    # Check pair_pattern_lo and pair_pattern_hi via orMaskList (only 4 * 64 = 256 checks each!)
    for bi in (0, 1):
        for bj in (0, 1):
            for i in range(64):
                m_lo = or_mask_list(
                    lambda r, x, i=i, bi=bi: bit(x, i) == bi,
                    lambda r, x, bj=bj: x if bj else (~x & M),
                    obs_lo32,
                )
                m_hi = or_mask_list(
                    lambda r, x, i=i, bi=bi: bit(x, i) == bi,
                    lambda r, x, bj=bj: x if bj else (~x & M),
                    obs_hi32,
                )
                expected = M if bi == bj else (M ^ (1 << i))
                assert m_lo == expected, f"lo pattern {(bi, bj, i)}: {hex(m_lo)} != {hex(expected)}"
                assert m_hi == expected, f"hi pattern {(bi, bj, i)}: {hex(m_hi)} != {hex(expected)}"
    print("PASS: pair_pattern_lo and pair_pattern_hi certified via orMaskList (only 512 passes of length 32)!")

    # Check pair_not_imp_hi_b (b in {0, 1}) via orMaskList (128 passes of length 64)
    for b in (0, 1):
        for l in range(64):
            m = or_mask_list(
                lambda r, x, l=l, b=b: (bit(x, l) ^ b ^ (1 if r >= 32 else 0)) == 1,
                lambda r, x: (~x & M),
                obs,
            )
            assert m == M
    print("PASS: pair_not_imp_hi_b (both b=0,1) certified via orMaskList (128 passes)!")

    # Check triple_not_imp_hi (c <= d) via orMaskList (2080 passes of length 64)
    for c in range(64):
        for d in range(c, 64):
            m = or_mask_list(
                lambda r, x, c=c, d=d: (bit(x, c) ^ bit(x, d) ^ (1 if r >= 32 else 0)) == 1,
                lambda r, x: (~x & M),
                obs,
            )
            assert m == M
    print("PASS: triple_not_imp_hi certified via orMaskList (2080 passes)!")

    # Check triple_and_xor_not_zero (p < q) via orMaskList (2016 passes of length 64)
    for p in range(64):
        for q in range(p + 1, 64):
            m = or_mask_list(
                lambda r, x, p=p, q=q: bit(x, p) != bit(x, q),
                lambda r, x: x,
                obs,
            )
            assert m == M
    print("PASS: triple_and_xor_not_zero certified via orMaskList (2016 passes)!")

    # Check triple_and_sep6 (i <= p) via orMaskList (2080 passes)
    for i in range(64):
        for p in range(i, 64):
            m64 = or_mask_list(
                lambda r, x, i=i, p=p: bit(x, i) == 1 and bit(x, p) == 1,
                lambda r, x: x,
                obs,
            )
            m6 = or_mask_list(
                lambda r, x, i=i, p=p: bit(x, i) == 1 and bit(x, p) == 1,
                lambda r, x: x,
                sep6_obs,
            )
            assert (m6 & (~m64 & M)) == 0
    print("PASS: triple_and_sep6 certified via orMaskList (2080 passes)!")

    # Verify sep6 separating property: for all 5 <= b, m < 64 with b != m,
    # exists t in Fin 6 such that bit(sep6_seeds[t], b) != bit(sep6_seeds[t], m)
    for b in range(5, 64):
        for m_idx in range(5, 64):
            if b != m_idx:
                assert any(bit(sep6_seeds[t], b) != bit(sep6_seeds[t], m_idx) for t in range(6))
    print("PASS: sep6 separates every pair of distinct bits b, m >= 5!")


if __name__ == "__main__":
    test_mixed_radix()
    test_witnesses_and_3gate()
