"""Check the 7 zero-triples, 6 separating seeds, and all 3-gate obs-only / mixed table facts."""

from verify_all_props import decoration_seed, seed64, bit, popcount, M, invert_obs, decode

def main():
    obs = [decoration_seed(seed64(r), 1, 1) for r in range(64)]
    cols = []
    for i in range(64):
        v = 0
        for r in range(64):
            if bit(obs[r], i):
                v |= 1 << r
        cols.append(v)

    v_hi = ((1 << 32) - 1) << 32
    lo_mask = (1 << 32) - 1

    # 1. Inspect the 7 triples with o_i & o_p & o_q == 0 on all 64 seeds
    zero_triples = []
    for i in range(64):
        for p in range(i, 64):
            vp = cols[i] & cols[p]
            for q in range(p, 64):
                if (vp & cols[q]) == 0:
                    zero_triples.append((i, p, q))
    print("Zero triples (i <= p <= q) on seed64:", zero_triples)

    # 2. Construct the 6 separating masks M_t for t = 0..5 (bit k = (k >> t) & 1 for k >= 5)
    base_masks = []
    for t in range(6):
        m = 0
        for k in range(5, 64):
            if (k >> t) & 1:
                m |= 1 << k
        base_masks.append(m)

    # For each t in 0..5, find r in 0..31 such that obs(M_t | r) has o_i & o_p & o_q == 0 for ALL 7 zero_triples!
    sep6_seeds = []
    sep6_obs = []
    for t in range(6):
        found = None
        for r in range(32):
            w = base_masks[t] | r
            o = decoration_seed(w, 1, 1)
            ok = True
            for (i, p, q) in zero_triples:
                if bit(o, i) and bit(o, p) and bit(o, q):
                    ok = False
                    break
            if ok:
                found = (r, w, o)
                break
        assert found is not None, f"Failed for t={t}"
        r, w, o = found
        sep6_seeds.append((t, r, w, o))
        sep6_obs.append(o)
        print(f"t={t}: r={r:2d}, seed={hex(w)}, obs={hex(o)}")

    # Verify full property for ALL (i, p, q) in Fin 64^3:
    for i in range(64):
        for p in range(64):
            for q in range(64):
                on64 = (cols[i] & cols[p] & cols[q]) != 0
                onsep = any(bit(o, i) and bit(o, p) and bit(o, q) for o in sep6_obs)
                assert on64 or (not onsep), f"Failed for {(i, p, q)}"
    print("PASS: ALL 64^3 triples satisfy (exists r in seed64, o_i&o_p&o_q=1) OR (forall t in sep6, o_i&o_p&o_q=0)!")

    # 3. Check ALL remaining table facts needed for 3-gate obs-only and mixed regimes:
    # 3a: For all (a, c): exists r in 0..63 with o_a = 0 and (o_c ^ 1) != [r >= 32]
    for a in range(64):
        for c in range(64):
            assert ((~cols[a] & M) & (cols[c] ^ M ^ v_hi)) != 0, f"miss a={a}, c={c}"
    print("PASS: forall a c, exists r in seed64, o_a=0 and (o_c ^ 1) != [r >= 32]!")

    # 3b: For all (a, c, d): exists r in 0..63 with o_a = 0 and (o_c ^ o_d) != [r >= 32]
    for a in range(64):
        for c in range(64):
            for d in range(64):
                assert ((~cols[a] & M) & (cols[c] ^ cols[d] ^ v_hi)) != 0
                assert ((~cols[a] & M) & (cols[c] ^ cols[d] ^ M ^ v_hi)) != 0
    print("PASS: forall a c d, exists r in seed64, o_a=0 and (o_c ^ o_d ^ b) != [r >= 32] for b in {0,1}!")

    # WAIT A SECOND! Check if (a, c, d) with b=0 AND b=1 even handles c=d!
    # When c=d: o_c ^ o_c = 0, so (0 ^ 0) != [r >= 32] means r >= 32 and o_a = 0 (true!).
    # And (0 ^ 1) != [r >= 32] means r < 32 and o_a = 0 (true!).
    # Wait: what about 1-variable (o_a & X) ^ o_c ^ b = v_hi?
    # For b=0: pair_not_imp_hi c a!
    # For b=1: we JUST verified 3a!

    # 4. WAIT A SECOND! Can we check if ANY 3-gate obs-only GF(2) circuit equals v_hi on seed64?
    # Let's enumerate ALL functions computable by <= 3 GF(2) gates on o_0..o_63!
    # Actually let's check our algebraic classification of 3-gate obs-only circuits!
    # Every 3-gate obs-only circuit (g0, g1, g2) with output g2 = w_k (k >= 5) has:
    # Let's check ALL possible shapes of g2 (when g0, g1, g2 in {const, xor, and}):
    #   Shape 1: affine form of length <= 4 with optional const b (weight <= 6) -> killed by lin_indep!
    #   Shape 2: o_a & Y -> killed by not_one_B1_32!
    #   Shape 3: (o_a ^ o_b) & Y -> killed by pair_eq_hi (forall a b, exists r in 32..63, o_a = o_b)!
    #   Shape 4: (o_a & X) ^ o_c ^ b -> killed by pair_not_imp_hi (b=0) and 3a (b=1)!
    #   Shape 5: (o_a & X) ^ o_c ^ o_d -> killed by 3b (b=0)!
    #   Shape 6: (o_a & X) ^ (o_c & Y) -> killed by pair_both_zero_hi!
    #   Shape 7: (o_a & X) ^ b -> b=0 is Shape 2; b=1 killed by not_one_B0_32 (o_a=0 on r < 32 => 0^1=1 != 0)!
    # WAIT A SECOND!! CHECK IF THERE IS ANY 3-GATE OBS-ONLY SHAPE NOT IN SHAPES 1..7!!
    # Let's check by enumerating ALL symbolic 3-gate DAG topologies on abstract variables x0..x5!
    print("\nChecking all symbolic 3-gate DAG topologies...")
    # A 3-gate circuit computes g0, g1, g2 where:
    #   inputs = {'o0', 'o1', 'o2', 'o3', 'o4', 'o5'} (at most 4 distinct inputs can be used by 3 binary gates!)
    # Wait: 3 binary gates have at most 6 input slots, and if connected to g2, at most 4 leaves!
    # Let's enumerate EVERY syntactic 3-gate circuit with ops in {const0, const1, xor, and}
    # and check each one against the 7 shapes!

    def eval_truth(prog, env_bits):
        # env_bits is tuple of 4 booleans (for 4 input wires)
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

    # Collect all distinct truth tables of 3-gate circuits on 4 variables (up to var naming)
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
            # g2 ops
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

    print(f"Total distinct 4-variable truth tables computable by <= 3 GF(2) gates: {len(tts)}")

    # Now classify EVERY truth table in `tts` against our 7 shapes!
    # Wait: let's define exact predicates for our 7 shapes on 4 variables x0, x1, x2, x3:
    var_tts = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]  # bit mask of x_i on 0..15
    ALL16 = 0xFFFF

    def is_affine(tt):
        for m in range(16):
            for c in (0, 1):
                val = ALL16 if c else 0
                for i in range(4):
                    if (m >> i) & 1:
                        val ^= var_tts[i]
                if tt == val:
                    return True
        return False

    def is_and_var(tt):
        # tt = x_a & Y  <=>  (tt & ~x_a) == 0
        return any((tt & (~v & ALL16)) == 0 for v in var_tts)

    def is_and_xor2(tt):
        # tt = (x_a ^ x_b) & Y  <=>  (tt & ~(x_a ^ x_b)) == 0
        for a in range(4):
            for b in range(a + 1, 4):
                v = var_tts[a] ^ var_tts[b]
                if (tt & (~v & ALL16)) == 0:
                    return True
        return False

    def is_var_and_xor_affine2(tt):
        # tt = (x_a & X) ^ affine_of_deg<=2_and_const
        # <=> exists a, exists L (|L|<=2), exists b in {0,1} such that when x_a = 0, tt = (XOR L) ^ b
        # Wait: more generally, tt ^ aff is divisible by x_a!
        aff2 = []
        for c in (0, 1):
            base = ALL16 if c else 0
            aff2.append(base)
            for i in range(4):
                aff2.append(base ^ var_tts[i])
                for j in range(i + 1, 4):
                    aff2.append(base ^ var_tts[i] ^ var_tts[j])
        for a in range(4):
            not_a = ~var_tts[a] & ALL16
            for aff in aff2:
                if ((tt ^ aff) & not_a) == 0:
                    return True
        return False

    def is_xor_of_two_var_ands(tt):
        # tt = (x_a & X) ^ (x_c & Y)  <=>  exists a, c such that when x_a = 0 and x_c = 0, tt = 0!
        for a in range(4):
            for c in range(a, 4):
                both_zero = (~var_tts[a] & ~var_tts[c]) & ALL16
                if (tt & both_zero) == 0:
                    return True
        return False

    def is_xor_of_xor2_and_and_var(tt):
        # WAIT: what about ((x0 ^ x1) & x2) ^ x3 -> covered by is_var_and_xor_affine2 (a=2, aff=x3)!
        # What about ((x0 ^ x1) & (x2 ^ x3)) -> covered by is_and_xor2!
        return False

    uncovered = []
    for tt in tts:
        if (is_affine(tt) or is_and_var(tt) or is_and_xor2(tt) or
            is_var_and_xor_affine2(tt) or is_xor_of_two_var_ands(tt)):
            continue
        uncovered.append((tt, prog_of_tt[tt]))

    print(f"Uncovered 3-gate truth tables: {len(uncovered)}")
    for tt, prog in uncovered[:20]:
        print("  UNCOVERED:", hex(tt), prog)

if __name__ == "__main__":
    main()
