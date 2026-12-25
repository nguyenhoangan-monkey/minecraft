# Reviewer Log: decorationObs_1_1_props

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint, §9 signatures + glue, §10
- [x] [PHASE 3: LEMMAS] one line per child
- [x] [PHASE 4: CHECKS]
- [x] [PHASE 5: VERDICT] approved, success: true

## 2. Findings
- [TRIGGER] commit gate
- [LEMMA] obsTable11_cert_triple_not_imp_hi — closed decidable statement over literal table (blueprint cert T1, 4096 passes incl. diagonal); Python-verified; probe closes by bare `decide +kernel`. Massively easier (no reasoning).
- [LEMMA] obsTable11_cert_triple_and_xor — blueprint cert T2 with `p ≠ q` guard (diagonal would be 0, correctly excluded); verified; closed certificate.
- [LEMMA] obsTable11_cert_triple_and_sep6 — blueprint cert T3 (`m6 &&& ~~~m64 = 0`); matches the 7 all-zero triples also being zero on sep6; verified; closed certificate.
- [CHECK 0] Divergence from 4-child blueprint documented in findings.md with a measured reason (nested `decide +kernel` charges heartbeats to enclosing decl; 4096-pass certs must be top-level). Blueprint has no [CRUX]; all reasoning (soundness/completeness, dual-basis lin_indep, transport) is inline in the compiled glue. No crux dodged.
- [CHECK 0B] §4/§5 contain concrete tables, rank/inverse check, weight witnesses, exhaustive brute force, edge cases (diagonals, repeats, weight boundary). Adequate.
- [CHECK 1/1B] Glue compiled; cT1/cT2/cT3 each consumed by T_ones/extraction in fields 6/7/8. No decorative children.
- [CHECK 5/5B/7/8] No overlap with §10 (`mixed_radix_bounds`); no §6; no ancestor restatement; no parameter-value splitting (each child is uniformly quantified).
- [VERDICT] approved
