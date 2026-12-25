# Prover notes: card56_final_count

Closed informal proof = blueprint §3 (re-checked). Summary of the argument used directly in Lean:

- Width: J ∪ {α0, α1, α2} has 59 elements (three `card_insert_of_notMem`), so 59 ≤ D.
- L1 (capacity): a guess g with a 58-set T of true digits: T ⊆ trueBits g, so n ≥ 58; hsupp.1 gives
  2^n ≤ prod ≤ 2^58 so n ≤ 58, n = 58 < 59 ≤ D, hsupp.2 gives 2^58 < prod ≤ 2^58. Contradiction.
- L2 (upper seed): pair_pattern_hi (partner index if i0 = i) gives r with both obs bits 0 on
  υ_r = allOnes ^^^ r; all bits ≥ 5 of υ_r are 1, so β, α0 and J digits are true at G υ_r.
- Case A (α1 has obs bit): L2 with x = b, T = {α1, α0} ∪ J (58), L1.
- Case B (α2 has obs bit): L2 with x = e, T = {α2, α0} ∪ J (58, α2 ∉ {α0} ∪ J), L1.
- Case C (pure): P g = (digits jk for Sg, d α1, d α2) : Fin prod → (Sg → Bool) × Bool × Bool,
  card codomain 2^58. Surjective via seed w with w_k = y_k on Sg, w_b = e1,
  w_e = e2 (x = a) or e2 ⊕ e1 (x = b), everything else 0 (so w_a = 0).
  card codomain ≤ prod ≤ 2^58 ⇒ equal cards ⇒ bijective ⇒ injective.
  Lower seeds ℓ_r (r < 32) have all bits ≥ 5 zero, so P(G ℓ_r) = 0 for all r; pick r0, r1 via
  pair_pattern_lo with o_{i0} = false / true; injectivity gives G ℓ_{r0} = G ℓ_{r1}, but h0 gives
  d α0 = false resp. true. Contradiction.
