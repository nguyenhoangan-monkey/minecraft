# Prover notes: obsGates_three_high_card_le_one

Idea: extremal/ordering argument on the gate indices of two high obs-only outputs (blueprint s6-s8).

1. s6: every k in T = (S_obs c).filter (4 ≤ ·) is `gate r` with r ∈ G_obs c. This is component 5 of
   the proved lemma `output_class_card_bounds` (needs hne from `circuitInverts_basic`).
2. s7 (key): ka ≠ kb in T, outputs gate ra / gate rb, ra < rb, both in G_obs ⇒ False.
   - rb.val < c.size ≤ 3, ra.val < rb.val ⇒ ra.val ≤ 1. Every s in the filter (· < ra) has value
     < ra.val ≤ 1, i.e. value 0, so the filter has card ≤ 1 (Finset.card_le_one + Fin.ext).
   - s4 (`obsGate_cone_output_four`) ⇒ ka.val = 4, κ ∈ G_const, κ < ra.
   - κ < ra < rb < 3 ⇒ κ=0, ra=1, rb=2 (omega).
   - kb ∈ T so 4 ≤ kb; kb.val = 4 would give kb = ka. So 5 ≤ kb.
   - (f) line κ is a const line: for every argument a of line κ, wires a is either input i
     (then i ∈ support(gate κ) by s1(ii), contradicting κ ∈ G_const: i<64 contradicts ¬O, i≥64
     contradicts ¬G) or gate j with j < κ = 0 (s1(iii)), impossible. So the arity is empty, which
     for xor/and (arity 2) is false; hence op = const b.
   - (g) any gate argument j of line rb has j < rb = 2 (s1(iii)): j=1=ra and c.outputs 4 =
     c.outputs ka = gate ra; or j = 0 = κ and line κ is const by (f).
   - s5 (`obsGate_after_w4_not_high`) with ¬G(gate rb) from rb ∈ G_obs gives False.
3. s8: card_le_one; for k₁ ≠ k₂ in T get r₁, r₂; r₁ = r₂ contradicts hinj; else apply key in
   the right order.
h3 unused.
