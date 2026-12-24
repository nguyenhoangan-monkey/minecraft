# Prover notes: synth_eqWord

Idea: equality comparator. Bitwise XNOR `e i x = !((A x)_i ^^ (B x)_i)` built as
`((A x)_i ^^ (B x)_i) ^^ true` (2 xor gates, `true ∈ constBits`), then AND-fold over
`List.finRange w` with seed `fun _ => true` (cost 0) via `Synthesis.foldr`, combine cost 1.
Cost = sum over w indices of (2 + 1) + 0 = 3w.

Link: `foldr (fun i acc => e i x && acc) true l = l.all (e · x)` by list induction;
`l.all p = true ↔ ∀ i ∈ l, p i = true`; `e i x = true ↔ (A x)_i = (B x)_i` (4-case truth table);
`A x = B x ↔ ∀ i < w, getLsbD agree` (BitVec.eq_of_getLsbD_eq one way, congrArg the other).
Hence `(A x == B x) = foldr ...` as Bools via Bool.eq_iff_iff + beq_iff_eq. w = 0 uniform.
