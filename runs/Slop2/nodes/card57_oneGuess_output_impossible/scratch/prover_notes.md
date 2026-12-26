# Prover notes: card57_oneGuess_output_impossible (direct proof)

Notation: `w_m = w.getLsbD m`, `o_i = (obs w).getLsbD i`, `d_j = digitBits rs (g w) j`
(g = witness guess). B0 seeds = `ofNat r` (r<32, all high bits 0), B1 seeds = `allOnes ^^^ ofNat r`
(all high bits 1).

## Topology
Gate partition + |S_mix| <= |G_mix| + |G_guess| = 1 + size <= 3 gives size = 3, |G_mix| = 2,
G_const = G_obs = empty. Every gate is an output: gamma via `hout` (bit k0); the two mixed gates
because `S_mix.image outputs ⊆ G_mix.image gate` with equal cards. So `tr (gate r) = w_{x r}`.
Every gate uses guess, so `x r ∉ S_obs = {0..4}`, i.e. `5 ≤ x r`.
Order the mixed gates r0 < r1, a = x r0, b = x r1, k0 = x gamma; a, b, k0 pairwise distinct.
J = guessInIndices c; each j ∈ J has d_j = w_m with m ∈ S_guess, output m an input wire, so
m ∉ {k0, a, b} and 5 ≤ m. |J| = |S_guess.erase k0| = 56 (any other S_guess output that is a gate
is a G_guess gate = gamma, so equals k0 by injectivity).

## Mixed gate shape (generic)
For mixed r: one argument uses obs; it is an obs input o_i or a gate k<r using obs, i.e. k ∈ G_mix.
The other argument is o_i', d_j, or a gate k<r (value w_{x k}).
- r0: first arg o_{i0} (no mixed gate below r0). Second: o_i' -> and_bar/xor2_bar; gate k<r0 is gamma
  (value w_k0); or d_alpha0.
- r1: first arg o_i or w_a; second: o_i', w_a, w_k0, d_j.

## Barriers (b ≥ 5, H ⊆ high bits, b ∉ H)
lin(L,H) w := os L w ^^ xs H w (fold-xor of obs bits / seed bits).
XOR: w_b ≠ lin(L,H) for |L| ≤ 2: at seed64 r, `xs H = odd|H| && [32≤r]`, so
  `dot(obsMask L, obs(seed64 r)) ^^ false ^^ (!odd && [32≤r]) = false`; weight ≤ 3 → lin_indep gives
  obsMask L = 0, so lin = xs H, and at w = 2^b: true = false.
AND: w_b ≠ lin(L,H) && Y for |L| ≤ 1: L=[]: at 2^b, xs = false. L=[i]: on B1, xs = odd|H|, w_b = 1, so
  o_i = !odd on all of B1: contradicts pair_00_B1 i i (odd=false) or pair_11_B1 i i (odd=true).

## r0
AND: on B1 (pair_00_B1 i0 i0) w_a=1, o=0. XOR with w_k0 or d_j (j∈J): on B0 (pair_11_B0 i0 i0)
0 = 1 ^^ 0. So alpha0 ∉ J, d_alpha0 = w_a ^^ o_i0.

## gamma
Args are not obs-using: an obs input or a mixed gate would put obs into gamma's support; a guess gate
below gamma is gamma itself (impossible). So w_k0 = boolBin X d_p d_q.
- p,q ∈ J: at 2^k0, 1 = op(0,0) = 0.
- one in J (q, d_q = w_m0): AND at 2^k0 fails; XOR: d_p = w_k0 ^^ w_m0 (Form 2).
- both ∉ J, p = q: XOR gives 0; AND gives d_p = w_k0 (Form 1).
- both ∉ J, p ≠ q: Form 3 (AND) / Form 4 (XOR).

## Third wire (r1), given extra wires e1, e2 with Lin forms (|L|≤1, H high, b∉H)
First arg P ∈ {o_i, w_a} is Lin; Q is Lin (o_i', w_a, w_k0, d_j for j∈J∪{e1,e2}) or d_j third.
Lin/Lin: XOR → combine (|L| ≤ 2) XOR barrier; AND → AND barrier with Y = Q.
Lin/third: AND → AND barrier; XOR → d_alpha1 = w_b ^^ P.

## hforce2 kill
Three distinct wires ∉ J → |J ∪ 3| = 59 ≤ D → hF: on a seed with w_m = 1 for all high m ∉ {a,k0},
no two distinct extra wires both 1.
- Form 1: alpha0 ≠ beta (B0). alpha1 via third(alpha0,beta). o-case: pair_00_B1 i0 i1 seed gives
  d_alpha0 = d_alpha1 = 1. a-case: allOnes ^^^ 2^a: d_alpha1 = 1, d_beta = w_k0 = 1.
- Form 2: alpha0 ≠ beta (B0: d_alpha0=1, d_beta=0). same; a-case seed allOnes^^^2^a^^^2^k0: d_beta=0^^1.
- Form 3: alpha0 = beta_i refuted on B1 (pair_11_B1: d_alpha0 = 0, w_k0 = 1). Else allOnes: both betas 1.
- Form 4: alpha0 ∉ {b1,b2}: B1 seed (pair_00_B1 i0 i0): d_alpha0 = 1 and one beta = 1.
  alpha0 = beta1 (or beta2 by symmetry): d_beta2 = w_k0 ^^ w_a ^^ o_i0 Lin([i0],[k0,a]); third wire;
  o-case shared killer; a-case allOnes^^^2^a: d_alpha1 = 1 and one beta = 1.
