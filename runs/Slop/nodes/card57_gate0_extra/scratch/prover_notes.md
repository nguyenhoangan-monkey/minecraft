# Prover notes: card57_gate0_extra

Idea: case split + xor cancellation (follows blueprint).

- isXor = false: hval w : A = O && U_j. Then (hval w).symm is the forbidden identity
  of hAnd i a ha (fun w => U w j). Contradiction.
- isXor = true: hval w : A = O ^^ U_j, hence U_j = A ^^ O and O = A ^^ U_j (xor cancel).
  - j ∉ J: witness (i, j).
  - j ∈ J: hJ gives m ≥ 4, m ≠ a, U_j = w_m; so O = w_a ^^ w_m, forbidden by
    hTwo i a m ha hm4 (a ≠ m). Contradiction.
Closed.
