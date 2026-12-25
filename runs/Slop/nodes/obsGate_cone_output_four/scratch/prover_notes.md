# Prover notes: obsGate_cone_output_four

Idea: separate syntax (which Boolean function of the raw input vector the obs-only gate `r`
computes, given |F| <= 1) from semantics (no such function equals a high bit w_k of the seed,
except o_4 xor 1 = w_4). Representation change: evaluate gate `r` along a chosen inverting guess.

## Glue (all proved here)
- Choose gw : u64 -> Fin rs.prod with BitVec.ofFnLE (c.eval gf2Interp (xw w)) = w, where
  xw w = inputWires rs (obs w) (gw w). Bit k of both sides: c.eval .. k = trace (outputs k) =
  trace (gate r) (hout). So (H): trace (xw w) (gate r) = w_k for every w.
- (IN) xw w (castAdd i) = (obs w)_i (inputWires_castAdd; RawBits.toBits on u64 is id).
- Shape lemma (child, obs-free) gives three cases; plug x := xw w.

## Semantic eliminations (all proved here)
(Sd) 5 <= j < 64: (seed64 r)_j = decide (32 <= r). r < 32: bit j of r is 0 since r < 32 <= 2^j.
  r >= 32: allOnes xor (r-32), bit j of r-32 is 0, so bit is 1.
(E1) affine L (|L| <= 3), constant b, equal to w_k for all w  =>  k = 4 and b = true.
  mask L = foldr (twoPow i xor .) 0. (M1) gip(mask L) v xor b = foldr (v_i xor .) b, induction
  using gip(0)=0, gip(u xor w)=gip u xor gip w, gip(twoPow i) v = v_i.
  (M2) weight(mask L) <= |L|: bit t of twoPow i xor m true -> t = i or bit t of m true.
  k >= 5: lin_indep (mask L) b true: weight <= 3+1+1; condition at r: foldr(o) b xor (true && d)
  = w_k xor d = d xor d = false (Sd). Conclusion chi = true = false: contradiction.
  k = 4: lin_indep (mask L xor twoPow 4) (!b) false: weight <= 4+1; condition:
  gip(mask L) o xor o_4 xor !b, with gip(mask L) o xor b = w_4 and o_4 = !w_4 (low_eq4):
  truth table over (gip, b, w_4) under the constraint gives false. Conclusion !b = false, b = true.
(E2) o_i && Y = w_x (x >= 4) impossible: not_one_B1_16 i gives W = allOnes xor r0 (r0 < 16)
  with o_i(W) = false; bit x of W = true xor testBit r0 x = true (r0 < 16 <= 2^x). false = true.
(E3) (o_i && o_j) xor o_l = w_k impossible. k >= 5: pair_not_imp_hi l i: at w = seed64 r,
  o_i = false, so o_l = w_k = decide(32<=r) (Sd), but o_l xor decide(..) = true. k = 4:
  pair_not_imp_w4 l i: o_l = w_4 but o_l xor w_4 = true.

## Shape conclusion
S-aff: E1 gives k = 4, b = true; hb b gives s in G_const, s < r. S-and: E2 with Y' w = Y (xw w).
S-ax: E3.

The only delegated piece is the syntactic shape lemma obsGate_small_cone_shapes (s2), which is
obs-free and hinv-free.
