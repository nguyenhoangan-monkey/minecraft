# Findings: obsTable11_cert_triple_not_imp_hi

## Revision 1 (informal planner)
- The statement is TRUE. `scratch/check_cert.py` parses `obsTable11` from the parent's live scaffold and finds 0 failures over all 4096 `(c,d)`. Every `(c,d,i)` has at least 4 witness rows.
- (Prover) CONFIRMED: a bare `decide +kernel` as the whole proof body of the top-level theorem verifies (VALID, axioms only propext/Classical.choice/Quot.sound), with no set_option or batching needed.
- Plan: a bare `decide +kernel` as a standalone top-level declaration. Nested in a `have`, it exceeds 200000 heartbeats (parent prover's measurement). Standalone, it checks in about 10 s (`decorationObs_1_1_props/scratch/probe_top.lean`, valid).
