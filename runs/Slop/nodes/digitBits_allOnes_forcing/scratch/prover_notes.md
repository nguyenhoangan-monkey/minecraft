# Prover notes: digitBits_allOnes_forcing

Idea: invariant (popcount bound). For g : Fin rs.prod with s one-bits among W = digitWidth rs bits,
2^s <= rs.prod, and s < W -> 2^s < rs.prod.

1. (s1) For all c d: 2^#{i<c | testBit d i} <= d % 2^c + 1. Induction on c; step splits the count
   by Fin.sum_univ_castSucc and d % 2^(c+1) = d % 2^c + 2^c * (d/2^c % 2). If bit c set:
   2^(k+1) = 2^k + 2^k <= (d%2^c + 1) + 2^c (since k <= c). Else unchanged.
2. (s3) d < r, c = clog 2 r, k = #bits: 2^k <= d%2^c + 1 <= d + 1 <= r; and k < c -> 2^k < r by
   Nat.lt_clog_iff_pow_lt.
3. (s4) Induction on rs. nil: card 0, prod 1. cons r rs: g < r*P, so P > 0, d = g/P < r.
   s = s_h + s_t via Fin.sum_univ_add + digitBits_cons_castAdd/natAdd. Multiply bounds;
   strictness: s < c + W' gives s_h < c or s_t < W', then strict product inequality.
4. (s5) If W > M+1 and g has all J bits and bit e not in J set, then insert e J ⊆ S, so
   |S| >= M+1. |S| >= M+2: 2^(M+2) <= P <= 2^(M+1), contradiction. |S| = M+1 < W:
   2^(M+1) < P <= 2^(M+1), contradiction. hpos, hsurj unused.
