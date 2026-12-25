# Prover notes: circuit_basic_and_obs_lt_five

The blueprint (scratch/blueprint.md, Rev 1) already contains a closed informal proof. These notes
record the version I formalize, which keeps the blueprint's mathematics but removes two layers of
plumbing.

## Representation change (the named idea)

A guess-free gate of a circuit with at most 3 gates is, as a function of the seed `w`, a
3-step straight-line program over observation bits. Work directly at the seed level:
`X w := inputWires rs (obs w) (g w)`, `T j w := trace (X w) (gate j)`, `o w i := (obs w).getLsbD i`.
Because the program is evaluated at `X w` from the start, no transport lemma (blueprint s11) is
needed: an observation input wire evaluates to `o w i` by `Program.trace_input` + `inputWires_castAdd`.

## Shapes (generic over a type α and coordinates `o : α → Fin 64 → Bool`)

* ShapeA(G): (A1) const b; (A2) `o_p ⊕ o_q`; (A3) `∃ p, o_p = 0 → G = 0` (weakened from `o_p ∧ o_q`;
  every use of A3 in the blueprint tables only uses "zero on `o_p = 0`").
* ShapeB(F0, F1) := ShapeA(F1) ∨ (B4) `∃ i, F1 = o_i ⊕ F0`. Blueprint's B5 (`F1 = F0`) is absorbed:
  `F1 = F0` and ShapeA(F0) give ShapeA(F1). B1/B2/B3 are exactly A1/A2/A3 of F1.
* Shape3(F): Aff(L,b) with |L| ≤ 4; CondAff(a,L,b) with |L| ≤ 1 or (|L| = 2, b = false);
  CondZero(a,a').

## Tables (all leaves checked by hand; each is a ≤5-variable Boolean identity)

HA: A1 b → Aff([],b); A2 p q → Aff([p,q],false); A3 p → CondZero(p,p).
s6A: const → A1; xor(o_p,o_q) → A2; and(o_p,o_q) → A3 p.
s6B (given ShapeA F0): const → A1(F1); xor(o_i,o_j) → A2; xor(o_i,F0) → B4 i; xor(F0,o_j) → B4 j;
  xor(F0,F0) → A1 false; and(o_a,_) / and(_,o_a) → A3 a; and(F0,F0) → F1 = F0 → ShapeA F1.
HB: ShapeA F1 → HA; B4 i with A1 b0 → Aff([i],b0); A2 p q → Aff([i,p,q],false); A3 p → CondAff(p,[i],false).
AND final gate (u,v ∈ {o_·, F0, F1}): obs arg → CondZero(a,a); (F0,F0) → HA; (F1,F1) → HB;
  {F0,F1}: A1 false → Aff([],false); A1 true → F = F1 → HB; A2 p q → CondZero(p,q); A3 p → CondZero(p,p).
XOR final gate: (o_i,o_j) → Aff([i,j],false); (F0,F0),(F1,F1) → Aff([],false);
  {o_i,F0}: A1 → Aff([i],b0); A2 → Aff([i,p,q],false); A3 → CondAff(p,[i],false).
  {o_m,F1}: F1 A1 b1 → Aff([m],b1); F1 A2 i j → Aff([m,i,j],false); F1 A3 a → CondAff(a,[m],false);
    B4 i: A1 → Aff([m,i],b0); A2 → Aff([m,i,p,q],false); A3 → CondAff(p,[m,i],false).
  {F0,F1}: B4 i → Aff([i],false) (F0 cancels).
    F1 A1 b1: F0 A1 → Aff([],b0⊕b1); A2 → Aff([p,q],b1); A3 → CondAff(p,[],b1).
    F1 A2 i j: F0 A1 → Aff([i,j],b0); A2 → Aff([p,q,i,j],false); A3 → CondAff(p,[i,j],false).
    F1 A3 a: F0 A1 → CondAff(a,[],b0); A2 → CondAff(a,[p,q],false); A3 p → CondZero(a,p).

## Circuit plumbing (blueprint s5)

(5a) line `r` only reads `gate j` with `j < r` (induction on the program; port of
`program_wire_gate_lt`). (5b) a gate is `const b`, or `boolBin isXor` of two argument wires with
support = union of supports (port of `gf2_gate_cases`). (5c) if gate r is guess-free, an input
argument is an observation input (its index is in the support, so `< 64`) and a gate argument
`gate j` has `j < r` and is guess-free. (5d) hence `GateOver (obs ∨ ∃ j < r, free j ∧ u = T j) (T r)`.
(5f) `r.val ∈ {0,1,2}`; with `Tg j := if free j then T j else 0`: index 0 gives ShapeA(Tg j0)
(only obs args), index 1 gives ShapeB(Tg j0, Tg j1) (args obs or `T j0 = Tg j0`), and the final
gate's args are obs, `Tg j0`, `Tg j1`. For `r.val = 0,1` pad with constant `false`.

## Refutation of k ≥ 5 (blueprint s9, s10)

Seed bit: `(seed64 r).getLsbD k = decide (32 ≤ r)` for `5 ≤ k < 64`; `(ofNat r).getLsbD k = false`,
`(allOnes ^^^ ofNat r).getLsbD k = true` for `r < 32`.
* Aff(L,b): `obsXorList = gf2InnerProduct (obsMask L) (obs w) ⊕ b`, weight(obsMask L) ≤ |L| ≤ 4, so
  `lin_indep (obsMask L) b true` applies on the 64 seeds (weight + 1 + 1 ≤ 6) and gives `true = false`.
* CondZero(a,a'): `pair_pattern_hi a j false false` (j := a' if a' ≠ a, else any j ≠ a) gives a hi seed
  with `o_a = o_a' = 0` and `w_k = 1`.
* CondAff(a,[],false): same hi seed. CondAff(a,[],true): `pair_pattern_lo a j false false` (lo seed,
  `w_k = 0`). CondAff(a,[c],b): `pair_not_imp_hi_b b c a`. CondAff(a,[c,d],false): `triple_not_imp_hi c d a`.

## Basic invariants (blueprint s1–s4)

Trace spec from `hinv` by `choose` + `getLsbD_ofFnLE`. Injectivity at `twoPow k₁`; nonempty support
by `trace_congr` between `0` and `allOnes`; capacity by the surjection `Fin rs.prod ↠ (S_guess → Bool)`
(guess-only outputs ignore obs); class count and `|S_mix| ≤ |G_mix|` by filter cardinalities and
`card_le_card_of_injOn`. All ports of compiled Example_1_0 proofs.
