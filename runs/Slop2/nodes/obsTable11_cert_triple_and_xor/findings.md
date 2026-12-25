# Findings: obsTable11_cert_triple_and_xor

- PROVED directly as a standalone top-level declaration by `decide +kernel` (blueprint step s1,
  no divergence). The verifier returned VALID with axioms [propext, Classical.choice, Quot.sound].
  The batch fallback was not needed.
