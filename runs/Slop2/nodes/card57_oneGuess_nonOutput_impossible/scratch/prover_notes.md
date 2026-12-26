# Prover notes: card57_oneGuess_nonOutput_impossible

Idea: invariant / representation change. After extracting the 3-gate topology, every
guess-side value (digits, gamma) lies in a class of functions closed under `boolBin`
(constant on B1 in the forcing regime; in {0, V} on T_b in the small-D regime).

## Circuit extraction
- G_const + G_obs + G_guess + G_mix = size <= 3, G_guess = 1, G_mix >= S_mix = 2
  => G_const = G_obs = empty, G_mix = {r0, r1}, WLOG r0 < r1.
- Every gate k is gamma or in G_mix (the other two classes are empty).
- (S_mix).image outputs ⊆ (G_mix).image gate, both card 2 => equal, so outputs a = gate r0,
  outputs b = gate r1 with a, b in S_mix; a != b; a, b notin S_obs = {0..4} => a, b >= 5.
- S_guess outputs are inputs (a gate output would be gamma, contradicting hnoOut), so
  J := guessInIndices has card 57 and each j in J copies w_m with m in S_guess (m >= 5, m != a, b).
- gamma: args read gates < gamma; a gate arg is gamma (impossible, < gamma) or mixed (then
  gamma would use obs); an obs input would make gamma use obs. So gamma = boolBin xg d_p d_q.
- r0 args: obs input, guess input, or gamma (gate args < r0 are not r0, r1). r0 uses obs and
  guess-side wires have no obs support, so one arg is o_i0 (swap via boolBin_comm).
- r1 args: obs input, guess input, gamma, or r0 (= w_a).

## r0 reduction (both regimes)
w_a = 1 on every B1 seed (a >= 5). If r0 = AND: pair_00_B1 i0 i0 gives o_i0 = 0 => 1 = 0.
If other arg = o_i': pair_00_B1 i0 i' gives both 0 => 1 = boolBin x 0 0 = 0.
So w_a = o_i0 xor G with G a digit or gamma ("guess side", GS).

## Regime hF (forcing)
On B1, every j in J has d_j = w_m = 1, so hF forces d_e = 0 for e notin J: d_e(s1 r) = [e in J],
independent of r. So G(s1 r) = cY constant. 1 = o_i0 xor cY on all of B1:
cY = false: pair_00_B1 i0 i0; cY = true: pair_11_B1 i0 i0.

## Regime D <= 58
T := B0 ∪ {2^b}; on T every bit k >= 5, k != b, vanishes. So d_j = 0 on T for j in J, w_a = 0 on T.
At most one index outside J (|J| = 57, D <= 58). So exists V with every d_e in
CV := (0 on T) or (= V on T); CV closed under boolBin (0&x=0, V&V=V, 0^x=x, V^V=0); so G in CV.
On T: 0 = o_i0 xor G, so G = o_i0 on T. If G = 0 on T then o_i0 = 0 on B0, contra pair_11_B0 i0 i0.
So V = o_i0 on T. Atom := (0 on T) or (= o_i on T for some i). r1 args are all atoms
(obs; GS ⊆ CV ⊆ Atom with i0; w_a = 0 on T). w_b = 0 on B0, w_b(2^b) = 1:
- (0,0): 2^b gives 1 = 0.
- (0,o_j)/(o_i,0): AND: 2^b gives 1 = 0; XOR: o_j = 0 on B0 contra pair_11_B0 j j.
- (o_i,o_j): AND: pair_11_B0 i j gives 0 = 1; XOR, i = j: 2^b gives 1 = 0;
  XOR, i != j: pair_01_B0 i j gives 0 = 0 xor 1 = 1.
Closed.
