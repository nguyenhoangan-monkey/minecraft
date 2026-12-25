# Findings: card57_close

- The forcing branch of `hforce` closes using only α₀. At w = allOnes ^^^ ofNat r, with r taken from `hB1 i₀`, every high bit of w is 1, so all of J is true. Forcing then gives U w α₀ = false, so O_{i₀}(w) = true, which contradicts the choice of r.
- In the D ≤ 58 branch, α₀ ≠ α₁. If they were equal, h0 and h1 together would contradict hPair (first disjunct of h1) or hOne (second disjunct). Then |J| + 2 ≥ 59 > D.
