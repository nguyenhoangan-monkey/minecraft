# Prover notes: prefix27 (root)

The plan of record (scratch/blueprint.md, rev 1) is a distributed decomposition with no [CRUX]. The root
owns the shared vocabulary (§3.0, placed verbatim in START_DEFINITIONS) and the [ELEM] glue. The
mathematical idea of the whole proof is a *representation change*: the 2^64 seed image is the image of
valid 27-bit adder triples (s4), the paper automaton is the subset construction of that adder pair (s5),
and the counts are a verified DP over the pair state (R_false, R_true) (s8, s9).

Notation: Gl = kGolden.setWidth 27, Gh = (kGolden >>> 30).setWidth 27, R_g(a,A,n) =
carryRunFrom {(false,g)} a A n, prefix s = ((aLo s).setWidth 27, (aHi s).setWidth 27),
valid (xl,xh,c) := c = true ∨ carry 27 xl Gl false = false.

## Glue, closed informal proofs

### s3 LowBitPropagation (from s1, s2)
Constants hM1 : kMix1 * 0x96DE1B173F119089 = 1, hM2 : kMix2 * 0x319642B2D24D8EC3 = 1 (closed
64-bit products, kernel-checked).
(b) is s1 at m = kMix2.
(a) r ≤ 37, a ≡ a' mod 2^27, mixTail a ≡ mixTail a' mod 2^r. mixTail a = xorShift 27 (a*kMix1) * kMix2
definitionally. With b = a*kMix1: s1 (m = kMix2, ←) turns the hypothesis into
(xorShift 27 b).setWidth r = (xorShift 27 b').setWidth r; s1 (m = kMix1, →) turns a ≡ a' mod 2^27 into
b ≡ b' mod 2^27; s2 gives b ≡ b' mod 2^(27+r); s1 (m = kMix1, ←) at width 27+r gives the claim.

### s6 union / bridge
(a) carryStep distributes over ∪: carryStep = image ∘ filter ∘ (· ×ˢ univ), and each of the three
operations distributes over ∪ (union_product, filter_union, image_union).
(b) carryRun a A n = R_false ∪ R_true, induction on n. n = 0: {(f,f),(f,t)} = {(f,f)} ∪ {(f,t)}
(insert_eq). n+1: both sides are carryStep n (·) (a_n, A_n) of the IH sides; use (a).
(c) autRun pairStep pairStart a A n = (R_false n, R_true n), induction on n, both recursions take the
same step componentwise.

### W← and W→ (s5 at n = 27)
(W←) prefixMap xl xh g = (a, A) → (carry 27 xl Gl false, carry 27 xh Gh g) ∈ R_g(a,A,27): s5 ←, with
agreement for i < 27 obtained by rewriting a = (prefixMap ..).1, A = (prefixMap ..).2.
(W→) t ∈ R_g(a,A,27) → ∃ xl xh, prefixMap xl xh g = (a, A) ∧ t = (...): s5 →, the agreement on all
i < 27 bits gives equality of 27-bit vectors (eq_of_getLsbD_eq), componentwise (Prod.ext).

### s7 completeness
prefix s is in the seed image; by s4 it is prefixMap xl xh c for some triple; (W←) gives an element of
R_c(prefix s, 27); R_c ⊆ R_false ∪ R_true = carryRun (s6b) (case on c), hence carryRun is nonempty, i.e.
prefix s ∈ paperAccepted.

### s10 paper count
paperAccepted = univ.filter (paperB (autRun pairStep pairStart p.1 p.2 27) = true) by filter_congr:
(carryRun p 27).Nonempty ↔ (R_f ∪ R_t).Nonempty ↔ R_f.Nonempty ∨ R_t.Nonempty ↔ paperB (R_f, R_t).
Then s8 (δ = pairStep, s₀ = pairStart, P = paperB, N = 27) and s9.1.

### s11 exact set
Seed image = (filter valid univ).image prefixMap (s4). For p = (a, A):
→ from a valid triple (xl,xh,c) with prefixMap xl xh c = (a,A): if c = true, (W←) puts an element in
R_true, so R_true.Nonempty. If c = false, validity gives carry 27 xl Gl false = false and (W←) gives
(false, k) ∈ R_false; k = false or true gives one of the two membership disjuncts.
← if t ∈ R_true: (W→) gives xl, xh with prefixMap xl xh true = (a, A); triple (xl, xh, true) valid.
If (false, k) ∈ R_false: (W→) gives xl, xh with prefixMap xl xh false = (a,A) and
(false, k) = (carry 27 xl Gl false, _), so carry 27 xl Gl false = false: triple valid.
### s12: rewrite with s11, s8 (P = exactB), s9.2.

### s14 pinned low bits (from s13)
Fix y; q₁ = decode decLoMasks y, q₂ = decode decHiMasks y, F e = ((q₁ ^^^ e).setWidth 10,
(q₂ ^^^ e).setWidth 10). Every element (d.setWidth 10, D.setWidth 10) of the image (with
observe (J d, J D) = y) equals F (d &&& 1), and d &&& 1 ∈ {0, 1}. So image ⊆ {0,1}.image F, card ≤ 2.
Bits, for i < 10, using s13 (q₁ = d &&& 0x3FE, q₂ = (D ^^^ (d &&& 1)) &&& 0x3FF):
 (q₁ ^^^ (d&&&1))_i = (d_i && L_i) ^^ (d_i && O_i) with (L_i, O_i) = (false,true) at i = 0 and
 (true,false) for 1 ≤ i ≤ 9: = d_i in both cases.
 (q₂ ^^^ (d&&&1))_i = ((D_i ^^ (d_i && O_i)) && true) ^^ (d_i && O_i) = D_i.
 d &&& 1 is 0 if d_0 = false, 1 if d_0 = true (bitwise: bit i is d_i && decide (i = 0)).

### s16 assembly: ⟨s3, ⟨s7, s10⟩, s12, s14, s15 s3 s12 s14⟩.
