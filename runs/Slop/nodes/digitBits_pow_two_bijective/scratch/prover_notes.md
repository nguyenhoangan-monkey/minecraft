# Prover notes: digitBits_pow_two_bijective

Idea: representation change (mixed radix with power-of-two radices = binary), by induction on rs.

Induction on rs generalizing M.
- Nil: prod = 1 = 2^M forces M = 0 (2^M = 1 iff M = 0). Width 0 = M. Domain Fin 1 is a subsingleton
  so injective; card Fin 1 = 1 = 2^0 = card (Fin 0 -> Bool). Bijective by injective + card.
- Cons r rs: r * P = 2^M with P = rs.prod. r | 2^M so r = 2^a, P | 2^M so P = 2^b; 2^(a+b) = 2^M so a+b=M.
  IH at b: width rs = b, digitBits rs bijective. clog 2 (2^a) = a so width = a + b = M.
  Card: |Fin (2^a * P)| = 2^M = 2^width.
  Injective: equal vectors => (natAdd part) digitBits rs (g mod P) equal => g%P = g'%P by IH injectivity;
  (castAdd part) bits i<a of g/P and g'/P agree; g/P < 2^a (since g < 2^a*P, P>0), so bits i>=a are
  false for both (testBit_lt_two_pow with 2^a <= 2^i). Hence g/P = g'/P (eq_of_testBit_eq), and
  g = P*(g/P) + g%P gives g = g'.
Closed.
