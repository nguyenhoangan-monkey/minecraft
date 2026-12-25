# Prover notes: mixed_radix_bounds

Idea: structural induction on `rs` along the `Fin.append` shape of `digitBits` (representation change: count of
one-bits splits as head digit + tail).

1. Part 1: induction on rs generalizing M. nil: 1 = 2^M forces M = 0. cons: r * P = 2^M, so r, P divide 2^M, so
   r = 2^a, P = 2^b, a + b = M (pow injective), clog 2 (2^a) = a, IH gives digitWidth rs = b.
2. Counting lemma: 2^#{i<c | d.testBit i} <= d + 1, induction on c generalizing d: peel off bit 0
   (sum_range_succ'), testBit (i+1) d = testBit i (d/2); if bit0 set, d = 2(d/2)+1 and 2*2^k' <= 2(d/2)+2 = d+1;
   else 2^k' <= d/2+1 <= d+1.
3. One digit: d < r gives 2^kh <= d+1 <= r; if kh < clog r then r > 1 and 2^kh <= 2^(clog r - 1) < r.
4. Card split: card_filter to sums, Fin.sum_univ_add, digitBits_cons_castAdd / natAdd, Fin.sum_univ_eq_sum_range.
5. Product: 2^(kh+kt) = 2^kh 2^kt <= r P; strict if kh < clog r (then 2^kh < r, P > 0) or kt < width rs
   (2^kt < P, r > 0); one of these holds since kh + kt < clog r + width rs. r, P > 0 since g < r P exists.
