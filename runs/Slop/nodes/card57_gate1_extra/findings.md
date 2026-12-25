# Findings: card57_gate1_extra

- Target is directly provable with no children (18-leaf case split on shapes of d, d' and isXor).
  (inr,inr) excluded by hobsUse; (inl,inl) excluded by hguessUse. AND gates: inl operand -> hAnd with x = b;
  else a none operand -> false at probe word w0 = BitVec.twoPow 64 b (bit b set only). XOR: (none,none) and
  (none, inr j∈J) false at w0 (works even if m = a); (none, inl i) -> hTwo i a b; (inl i, inr j∈J) -> hTwo i b m
  (m ≠ b from hJ); inr j ∉ J gives witness α₁ = j (right disjunct with none, left disjunct with inl i).
