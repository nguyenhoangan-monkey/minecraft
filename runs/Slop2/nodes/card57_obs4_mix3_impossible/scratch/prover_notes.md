# Prover Notes: card57_obs4_mix3_impossible

Idea: rigid 3-gate topology (all three gates are mixed outputs) + a single-gate
"extra wire" extraction applied to the two gates whose outputs are high bits,
closed by the `hforce1` dichotomy (pigeonhole when D <= 58, all-ones forcing otherwise).
This follows the blueprint s1-s6; I prove everything directly in one theorem.

Notation: w_k = w.getLsbD k, o_i(w) = (obs w).getLsbD i, W an InvWitness from hinv.

## Obs barriers (b : Fin 64, 5 <= b)
(AND)  not (forall w, w_b = o_i(w) && Y w): pair_00_B1 i i gives w = allOnes ^ ofNat r (r<32),
       o_i(w)=false, w_b = true.
(XOR2) not (forall w, w_b = o_i1 ^ o_i2): mask = twoPow i1 ^ twoPow i2, weight <= 2 (filter subset {i1,i2});
       on seed64 r, gf2(mask, obs) = o_i1 ^ o_i2 = w_b = decide(32<=r); lin_indep mask false true gives
       true = false.
(XB)   not (forall w, o_i = w_b ^ w_m) for m != b: if 5<=m, pair_11_B0 i i: w = ofNat r, o_i = true,
       w_b = w_m = false. If m<5, w_m = o_m (low_lt5) so w_b = o_i ^ o_m, (XOR2).

## Single-gate extraction (EXTRACT), parametrised by a Prop A
Gate r in G_mix, output bit b (5<=b), another bit a != b, every gate k<r has
tr(gate k) = o_i (some i) or (A and tr(gate k) = w_a). J with every j in J: digit j = w_m, m != b.
Then exists alpha not in J with digit alpha = w_b ^ o_i (some i) or (A and digit alpha = w_b ^ w_a).
Proof: gate r = boolBin isXor v v' with earlier args, supp = supp v u supp v'.
Each arg: input<64 -> Obs; input>=64 -> Guess j (no obs); gate k<r -> by hypothesis Obs or BitA.
Core (first arg f is Obs/BitA, second g is Obs/BitA/Guess):
 - Obs,Obs: AND / XOR2.
 - Obs i,BitA: and -> AND; xor -> o_i = w_b ^ w_a -> XB (m=a).
 - BitA,Obs: symmetric of above (commute).
 - BitA,BitA: at twoPow b: true = boolBin false false = false.
 - Obs i,Guess j: and -> AND; xor -> digit j = w_b ^ o_i; j in J gives o_i = w_b ^ w_m, XB. So j notin J.
 - BitA,Guess j: and -> twoPow b; xor -> digit j = w_b ^ w_a; j in J: w_m = w_b ^ w_a, at twoPow b false = true.
Outer: if v is not Guess use core(v,v'); else if v' not Guess core(v',v) after boolBin_comm;
else both Guess contradict wireUsesObs (gate r).
For the first gate take A = False (the BitA class is empty), so the result is the Obs form.

## Topology
|S_mix|=3 <= |G_mix| <= size <= 3, class sum => size=3, G_guess=G_const=G_obs=empty, G_mix=univ.
Every gate is outputs(x r) with x r in S_mix (image argument). l0 = unique elem of {0..4} \ S_obs;
every k notin S_obs is l0 or >= 5. J = guessInIndices, |J| = |S_guess| = 57 (bijection since G_guess empty).
For j in J: some m in S_guess with outputs m = input(natAdd j), digit j = w_m; m notin S_obs, m notin S_mix.
Gates g0,g1,g2. tr(gate r) = w_{x r}; x r = l0 or >=5; at most one x r = l0.
 - x g0 = l0: (ra,rb)=(g1,g2); k<g1 -> k=g0 -> tr = w_l0 = o_l0; k<g2 -> g0 (Obs l0) or g1 (BitA).
 - x g1 = l0: (g0,g2); k<g0 none; k<g2 -> g0 (BitA) or g1 (Obs l0).
 - else (g0,g1); k<g1 -> g0 BitA.

## Finish
EXTRACT(ra, A=False) -> alpha0 notin J, digit alpha0 = w_a ^ o_i0.
EXTRACT(rb, A=True) -> alpha1 notin J, digit alpha1 = w_b ^ o_i1 or w_b ^ w_a.
hforce1 J:
 - D<=58: alpha0=alpha1 (else |insert a0 (insert a1 J)| = 59 <= D). Then
   * w_a ^ o_i0 = w_b ^ w_a => o_i0 = w_b, pair_11_B0 kills.
   * w_a ^ o_i0 = w_b ^ o_i1: i0=i1 at twoPow a: false = true. i0!=i1: lin_indep(twoPow i0 ^ twoPow i1, false,false)
     (on seed64, w_a = w_b) gives mask=0, bit i0 is true. Contra.
 - forcing: witness w with w_l0 = true, w_m = true (m>=5, m!=a), w_a ^ o_i0 = true:
   i0 = l0: w = allOnes ^ twoPow a, w_a = false, o_l0 = w_l0 = true.
   i0 != l0: pair_01_B1 i0 l0: o_i0 = false, o_l0 = true = w_l0, w_a = true.
   All j in J: digit = w_m = true (m=l0 or m>=5, m != a). So digit alpha0 = false, but = true.
