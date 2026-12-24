# Reviewer Log: synth_lo3

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint, findings, §9 signatures + glue, §10
- [x] [PHASE 3: LEMMAS] one line per child below
- [x] [PHASE 4: CHECKS]
- [ ] [PHASE 5: VERDICT]

## 2. Findings
- [TRIGGER] commit gate (first decomposition, no §6)
- [LEMMA] synth_xorWord — existing formal_proved node, edge only; used in c1, c3.
- [LEMMA] synth_mulConst — generic shift-add/sub constant multiplier; true (shiftSum X p0 ps = X * shiftSum 1 p0 ps by linearity; chain step 5(w-p) ripple adder on high bits; subtraction w NOT + 5w adc = 6w). Shared with synth_hi3 per root s11. No mix64 content. Used in m1, m2.
- [LEMMA] synth_lo1 — per-member sub-circuit, general in δ, no hypotheses; 7 gadgets totalling 1225 <= 1300 (re-checked 310/410/198 and kMix2 mod 2^33 = 0x1133111eb, kMix1 mod 64 = 57 = 1-8). Used in c5-c7.
- [CHECK 0] Divergence documented: s4/s5/s6 proved inline (compiled); no [CRUX]; the sharing identity hC6 (real content) discharged in glue, not bundled into a child.
- [CHECK 0B] §4 has 100k-sample checks + worked cases; §5 has edge cases (δ=0, unpinned bits, split points, widths).
- [CHECK 1/1B] Glue compiled; every child consumed non-decoratively.
- [CHECK 8] synth_lo1 is general in δ, instantiated thrice; not a parameter split.
- [CHECK 5] no re-proof of §10 lemmas.
- [VERDICT] approved
