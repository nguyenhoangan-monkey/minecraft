# Prover notes: mixed_regime_card58_impossible

Informal proof: blueprint.md §3 (s1-s10), audited and accepted. The glue proved here is s10:

From s2: hsum : |Gc|+|Go|+|Gg|+|Gm| = c.size ≤ 3; hout: |So|+|Sg|+|Sm| = 64 (hnonconst);
hguess=58 ⇒ |So|+|Sm| = 6; hguessD : |Sg| = digitWidth rs (hw). cnt R : R ⊆ Gm, no r ∈ R an output
⇒ |Sm| + |R| ≤ |Gm|. cnt ∅ ⇒ |Sm| ≤ |Gm|.

* Regime A ⇒ s6.
* Regime B: So ⊆ {0,1,2,3} ⇒ |So| ≤ 4.
  - |Gg| ≠ 0: sum ≤ 3, |Gm| ≥ 2 ⇒ |Gg|=1,|Gm|=2,|Gc|=|Go|=0. |Sm| ≤ 2 ⇒ |So| ≥ 4 ⇒ |So|=4, |Sm|=2,
    So = {0,1,2,3} (subset of equal card). hhit: if r ∈ Gm not an output, cnt {r}: 2+1 ≤ 2, false. ⇒ s8.
  - |Gg| = 0: Gm nonempty, r₀ = min'. If r₀ is an output ⇒ s7 (hsum3 from hsum+hsize, hmixle = cnt ∅).
    Else cnt {r₀}: |Sm|+1 ≤ |Gm| ≤ 3 - ... ; |Sm| = 6 - |So| ≥ 2 ⇒ |Gm| = 3, c.size = 3, |Sm| = 2,
    |So| = 4 ⇒ So = {0,1,2,3}; Gm = univ. r₀ ≤ ⟨0⟩ ⇒ r₀.val = 0. z1 = ⟨1⟩ ∈ Gm; if z1 not an output,
    cnt {r₀, z1} (distinct) gives 2+2 ≤ 3, false. So some a has outputs a = gate z1 ⇒ s9.

All arithmetic is omega over the named cardinalities.
