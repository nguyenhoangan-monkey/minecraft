# Findings: card57_gate0_extra

- Target is directly provable with no children: case `isXor`. AND case contradicts `hAnd i a ha (fun w => U w j)`. XOR case: `U_j = w_a ^^ obs_i`; if `j ∉ J` witness `(i, j)`; if `j ∈ J` then `U_j = w_m` (m ≥ 4, m ≠ a) gives `obs_i = w_a ^^ w_m`, contradicting `hTwo i a m ha hm4 hma.symm`.
