#!/usr/bin/env python3
"""
Exhaustive audit of:
  - Case 4: M = 56, K = 3, |J_obs| = 5, k in {1, 2, 3, 4}
  - Case 3: M = 57, K = 3, |J_obs| = 4, k in {1, 2}

In BOTH Case 3 and Case 4, K = 3, so ALL THREE GATES g0, g1, g2 are distinct outputs w_{j0}, w_{j1}, w_{j2}!
No gate can be `const`, so every gate is `xor` or `and` of two inputs!
Moreover, in gate l, any reference to an earlier gate l' < l is just the world bit w_{j_{l'}}!
"""
from itertools import product

# ==============================================================================
# PART 1: CASE 4 (M = 56, K = 3, |J_obs| = 5, k in {1, 2, 3, 4})
# ==============================================================================
# Remember:
#   - Every output j0, j1, j2 is in {5..63} (distinct!).
#   - Every direct guess wire w_m is in {5..63} \ {j0, j1, j2}.
#   - On W_top (32 seeds): ALL w_j (j >= 5) are 1!
#   - Extra guess wires on W_top:
#       k=1: only dead bits (= 0 on W_top). Allowed (e1, e2) = [(0, 0)]
#       k=2: 1 active bit e1 in {0,1} + dead bits (= 0). Allowed (e1, e2) = [(0,0), (1,0)]
#       k=3: 2 active bits (e1, e2) in [(0,0), (1,0), (0,1)] + dead bits (= 0).
#       k=4: 2 active bits (e1, e2) in [(0,0), (1,0), (0,1), (1,1)], ZERO dead bits!
#   - Also remember:
#       - No gate can be obs-pure (both inputs obs) -> already handled (J_gate has hasGuess).
#       - No gate can be `w_m & X` (forces w_{j_l} <= w_m on u64, impossible!)
#       - No gate can be `o_a & X` (forces w_{j_l} <= o_a on u64, so o_a = 1 on W_top, impossible!)
#       - No gate can be `w_m ^ w_{m'}` (if m != m': forces w_{j_l} = w_m ^ w_{m'} on u64; if m == m': forces w_{j_l} = 0!)
#       - So EVERY gate l in {0, 1, 2} has ONE of the following forms:
#           ('xor_o_w',  o_idx)          : o_a ^ w_m     (on W_top: o_a ^ 1 == 1 => o_a == 0)
#           ('xor_o_e1', o_idx)          : o_a ^ e1      (on W_top: o_a ^ e1 == 1)
#           ('xor_o_e2', o_idx)          : o_a ^ e2      (on W_top: o_a ^ e2 == 1)
#           ('xor_o_d',  o_idx)          : o_a ^ e_dead  (on W_top: o_a ^ 0 == 1 => o_a == 1)
#           ('xor_w_e1',)                : w_m ^ e1      (pure-guess! on W_top: 1 ^ e1 == 1 => e1 == 0)
#           ('xor_w_e2',)                : w_m ^ e2      (pure-guess! on W_top: 1 ^ e2 == 1 => e2 == 0)
#           ('xor_w_d',)                 : w_m ^ e_dead  (pure-guess! on W_top: 1 ^ 0 == 1 -> ALWAYS SAT!)
#           ('xor_e1_e2',)               : e1 ^ e2       (pure-guess! on W_top: e1 ^ e2 == 1)
#           ('xor_e1_d',)                : e1 ^ e_dead   (pure-guess! on W_top: e1 == 1)
#           ('xor_e2_d',)                : e2 ^ e_dead   (pure-guess! on W_top: e2 == 1)
#           ('xor_d_d',)                 : e_d ^ e_d'    (pure-guess! on W_top: 0 == 1 -> DEAD!)
#           ('and_e1_e1',)               : e1 & e1 = e1  (pure-guess! on W_top: e1 == 1)
#           ('and_e2_e2',)               : e2 & e2 = e2  (pure-guess! on W_top: e2 == 1)
#           ('and_e1_e2',)               : e1 & e2       (pure-guess! on W_top: e1 == 1 and e2 == 1)
#           ('and_d_x',)                 : e_dead & X    (on W_top: 0 == 1 -> DEAD!)
#
#   WAIT A SECOND! Look at the pure-guess count constraint:
#     - If ALL 3 gates are pure-guess -> |J_guess_only| = 59 > 58 -> DEAD!
#     - If 2 gates are pure-guess -> |J_guess_only| = 58 => rs.prod = 2^58 => D = 58 => NO DEAD BITS AND k = 4!!
#       (Wait: so whenever k in {1, 2, 3}, AT MOST ONE gate can be pure-guess!!
#        And when k = 4, there are ZERO dead bits!)
#   AND LOOK AT DUPLICATE OBS BITS:
#     - What if TWO gates use the SAME obs bit o_a AND the SAME extra bit e1 (i.e. both are `o_a ^ e1`)?!
#       Then both gates compute the EXACT SAME function `o_a ^ e1`, so w_{j1} == w_{j2} for ALL w in u64 -> DEAD!
#     - What if TWO gates are `w_{m1} ^ e1` and `w_{m2} ^ e1` (with k=4, no dead bits)?
#       Then w_{j1} ^ w_{j2} = w_{m1} ^ w_{m2} for ALL w in u64!
#       Since j1, j2 are distinct and w_{m1} can't be j1 (nor j2 if j1 < j2), and if w_{m2} = j1 then w_{j2} = w_{m1}:
#       ALWAYS IMPOSSIBLE on u64!!
#     - What if TWO gates are `e1 & e1` and `w_m ^ e1`? Forces w_{j1} ^ w_{j2} = w_m -> IMPOSSIBLE!
#     - In general, ANY two pure-guess gates that share ONLY `e1` (or ONLY `e2`) determine w_{j1} ^ w_{j2} or w_{j1} = ... without obs!

def check_case4():
    allowed_sets = {
        1: [(0, 0)],
        2: [(0, 0), (1, 0)],
        3: [(0, 0), (1, 0), (0, 1)],
        4: [(0, 0), (1, 0), (0, 1), (1, 1)],
    }
    for k in [1, 2, 3, 4]:
        allowed = allowed_sets[k]
        has_dead = (k < 4)
        # Gate types (each gate is (kind, is_pure_guess, obs_slot_or_None))
        # For obs slots, up to 3 gates can have obs indices in {0, 1, 2} (possibly equal!)
        base_kinds = [
            ('xor_o_w', False),
            ('xor_o_e1', False),
            ('xor_o_e2', False),
            ('xor_w_e1', True),
            ('xor_w_e2', True),
            ('xor_e1_e2', True),
            ('and_e1_e1', True),
            ('and_e2_e2', True),
            ('and_e1_e2', True),
        ]
        if has_dead:
            base_kinds += [
                ('xor_o_d', False),
                ('xor_w_d', True),
                ('xor_e1_d', True),
                ('xor_e2_d', True),
            ]
        # Filter out e2 if k <= 2, filter out e1 if k == 1 (those are just dead bits!)
        def valid_kind(kind):
            if k == 1 and ('e1' in kind or 'e2' in kind):
                return False
            if k == 2 and 'e2' in kind:
                return False
            return True
        kinds = [(kd, pg) for kd, pg in base_kinds if valid_kind(kd)]

        def eval_gate_wtop(kind, o_val, e1, e2):
            if kind == 'xor_o_w':  return o_val ^ 1
            if kind == 'xor_o_e1': return o_val ^ e1
            if kind == 'xor_o_e2': return o_val ^ e2
            if kind == 'xor_o_d':  return o_val ^ 0
            if kind == 'xor_w_e1': return 1 ^ e1
            if kind == 'xor_w_e2': return 1 ^ e2
            if kind == 'xor_w_d':  return 1 ^ 0
            if kind == 'xor_e1_e2': return e1 ^ e2
            if kind == 'xor_e1_d': return e1 ^ 0
            if kind == 'xor_e2_d': return e2 ^ 0
            if kind == 'and_e1_e1': return e1
            if kind == 'and_e2_e2': return e2
            if kind == 'and_e1_e2': return e1 & e2
            raise ValueError(kind)

        survivors = []
        need_3var_nonxor = []

        # Enumerate triples of (kind, obs_idx) for the 3 gates
        gate_opts = []
        for kd, pg in kinds:
            if pg:
                gate_opts.append((kd, True, None))
            else:
                for oi in (0, 1, 2):
                    gate_opts.append((kd, False, oi))

        for g0 in gate_opts:
            for g1 in gate_opts:
                for g2 in gate_opts:
                    gs = [g0, g1, g2]
                    n_pg = sum(1 for g in gs if g[1])
                    # Constraint: |J_guess_only| = 56 + n_pg <= 58
                    if n_pg >= 3:
                        continue
                    # Constraint: if n_pg == 2, then rs.prod = 2^58 => k = 4 (no dead bits!)
                    if n_pg == 2 and k < 4:
                        continue
                    # Global u64 duplicate check: two identical (xor_o_e1, oi) or (xor_o_e2, oi) -> w_{j1} == w_{j2}!
                    # Also two identical pure-guess gates on same active bit(s) without w, or two `xor_w_e1` (forces w_j1^w_j2=w_m1^w_m2)!
                    # Let's check exact global kill among the 3 gates:
                    # Two gates both of form (xor_o_e1, same oi) -> impossible
                    # Two gates both of form (xor_o_e2, same oi) -> impossible
                    # Two gates both in {xor_w_e1, and_e1_e1} -> impossible (eliminates e1 without obs!)
                    # Two gates both in {xor_w_e2, and_e2_e2} -> impossible (eliminates e2 without obs!)
                    # Two gates both = xor_e1_e2 -> impossible
                    # Two gates both = and_e1_e2 -> impossible
                    # Note: if two gates are (xor_o_w, same oi), they have DIFFERENT w_m so don't auto-cancel (but xor_o_w already fails W_top!)
                    def pair_global_dead(a, b):
                        if a[0] in ('xor_o_e1', 'xor_o_e2', 'xor_e1_e2', 'and_e1_e2') and a == b:
                            return True
                        if a[0] in ('xor_w_e1', 'and_e1_e1') and b[0] in ('xor_w_e1', 'and_e1_e1'):
                            return True
                        if a[0] in ('xor_w_e2', 'and_e2_e2') and b[0] in ('xor_w_e2', 'and_e2_e2'):
                            return True
                        return False
                    if pair_global_dead(g0, g1) or pair_global_dead(g0, g2) or pair_global_dead(g1, g2):
                        continue

                    # Canonicalize obs indices used
                    o_used = sorted(set(g[2] for g in gs if g[2] is not None))
                    if o_used != list(range(len(o_used))):
                        continue
                    m = len(o_used)

                    # Compute forbidden mask on W_top over {0,1}^m
                    forb = 0
                    for inp in range(1 << m):
                        ov = [(inp >> i) & 1 for i in range(3)]
                        ok = False
                        for e1, e2 in allowed:
                            if all(eval_gate_wtop(g[0], ov[g[2]] if g[2] is not None else 0, e1, e2) == 1 for g in gs):
                                ok = True
                                break
                        if not ok:
                            forb |= (1 << inp)

                    if forb == 0:
                        survivors.append(gs)
                    else:
                        # Check if killed by pairwise surjectivity OR triple-XOR on W_top!
                        killed_pair = (m <= 2)
                        if m == 3:
                            for b in range(3):
                                step = 1 << b
                                for inp in range(8):
                                    if not (inp & step):
                                        if ((forb >> inp) & 1) and ((forb >> (inp | step)) & 1):
                                            killed_pair = True
                        even_m = (1<<0)|(1<<3)|(1<<5)|(1<<6)
                        odd_m  = (1<<1)|(1<<2)|(1<<4)|(1<<7)
                        killed_3xor = (m == 3) and ((forb & even_m) == even_m or (forb & odd_m) == odd_m)
                        if not (killed_pair or killed_3xor):
                            need_3var_nonxor.append((gs, forb))

        print(f"Case 4 (k={k}): survivors on W_top = {len(survivors)}, needing >pair/3xor = {len(need_3var_nonxor)}")
        for s in survivors[:10]:
            print(f"  SURVIVOR: {s}")
        for gs, f in need_3var_nonxor[:10]:
            print(f"  NEED EXTRA: {gs}, forb=0x{f:02x}")

check_case4()
