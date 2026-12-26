# Prover notes: card57_allMix_out12_outJ_D58_xor_impossible

Notation: `U w = W.digit w α₀`, `G w = o_{i₀}(w) ⊕ U w` (gate 0), `w_k = w.getLsbD k`.
Idea: invariant "Good f" := `g0D58_GoodLin obs b 2 f` (f = <M,obs> ⊕ τ, |M| ≤ 2, τ a high-bit
parity vanishing at 2^b) AND a kill word (w_b = 1, f w = 0). Every gate-2 argument is Good; then
AND at gate 2 dies on the kill word of its first argument, XOR gives GoodLin 4 and `lin_indep`
(hLIN, copied from the proved sibling gate0Out) refutes `w_b = F ⊕ G`.

## Gate 1 solve (uses mixedness: one argument P is o_i or G)
P = o_i: AND -> pair_00_B1 i i on B1 (w_a=1, o_i=0).
  XOR, V = o_j: i=j -> 2^a (o⊕o=0 ≠ 1); i≠j -> pair_01_B0 i j on B0 (w_a=0, 0⊕1=1).
  XOR, V = w_m -> pair_11_B0 i i on B0 (w_a=0=w_m, o_i=1).
  XOR, V = U -> survivor H := U = w_a ⊕ o_i.   XOR, V = G -> H := G = w_a ⊕ o_i.
P = G: AND, V = o_j -> pair_00_B1 j j; V = w_m -> 2^a (m≠a); V = U -> pair_11_B1 i₀ i₀
  ((1⊕U)∧U = 0); V = G -> H := G = w_a.
  XOR, V = o_j -> H := G = w_a ⊕ o_j; V = w_m -> H := G = w_a ⊕ w_m (m ≠ b);
  V = U -> G⊕U = o_{i₀}, pair_11_B0 i₀ i₀ (0 = 1); V = G -> 2^a (0 = 1).
Result: ∃ H, (U = H ∨ G = H) ∧ H ∈ {w_a, w_a⊕o_i, w_a⊕w_m (m≥5, m≠b)}.

## Goodness
H: GoodLin 1 (w_a GoodLin 0 since a≠b, o_i GoodLin 1, w_m GoodLin 0). Kill: w_a -> 2^b;
  w_a⊕o_i -> pair_11_B1 i i; w_a⊕w_m -> 2^b.
o_{i₀}⊕H: GoodLin 2. Kill: w_a -> pair_11_B1 i₀ i₀; w_a⊕o_i: i=i₀ -> 2^b, i≠i₀ ->
  pair_01_B1 i i₀ (o_i=0, o_{i₀}=1: 1⊕1⊕0=0); w_a⊕w_m -> pair_00_B1 i₀ i₀ (0⊕1⊕1=0).
Since G = o_{i₀}⊕U and U = o_{i₀}⊕G, both U and G are Good.
o_i, w_m (m≠b), w_a are Good (B1 via pair_00_B1, 2^b, 2^b).
Gate 2 arguments are in {o_i, w_m, U, G, w_a}: all Good. Done.
