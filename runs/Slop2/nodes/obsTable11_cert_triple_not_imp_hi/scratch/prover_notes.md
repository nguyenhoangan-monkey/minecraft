# Prover notes: obsTable11_cert_triple_not_imp_hi

Idea: closed decidable certificate over literal data (no representation change needed).
The proposition `∀ c d : Fin 64, orMaskList11 ... 0 obsTable11.toList = allOnes 64` is a
decidable proposition (Fin bounded quantifiers + BitVec decidable equality) all of whose
ingredients reduce structurally in the kernel. It is true: brute-force evaluation
(scratch/check_cert.py, planner) found 0 failures over all 4096 (c,d) pairs, min 4 witness
rows per (c,d,i). Hence `Decidable.decide` reduces to `true` and `decide +kernel` closes it.
Proof is a standalone top-level `decide +kernel`.
