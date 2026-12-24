# Reviewer Log: synth_matchBit

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint, §9 signatures + glue, §10
- [x] [PHASE 3: LEMMAS] one line per child below
- [x] [PHASE 4: CHECKS]
- [x] [PHASE 5: VERDICT] approved, success: true

## 2. Findings
- [TRIGGER] commit gate
- [LEMMA] synth_xorWord — already formal_proved (§10); edge only, statement identical. Used by st3-st5.
- [LEMMA] synth_adc — true (5-gate full-adder cell t,σ,u,v,c' per bit; carry_zero/carry_succ/getLsbD_add_add_bool); sources need no constants (c 0 = cin); w=0 trivial. Generic induction, far easier than parent. Used via hadd in st1,st2,st6,st7.
- [LEMMA] synth_subWord — true (A-B = A + ~~~B + 1, w gates NOT via xorConstWord allOnes + 5w adc with cin=true from constBits = 6w). Depends on synth_adc as a DAG edge; not a flattened chain since the parent also consumes synth_adc directly. Used in st8.
- [LEMMA] synth_eqWord — true (acc 0 = const true; 3 gates/bit: xor, xor true, and); w=0 OK. Used in st9, whose target is syntactically the goal.
- [CHECK] 0/3 fidelity: split = blueprint s1-s4 1:1; [ELEM] s5-s8 discharged in glue; blueprint says no single crux, heaviest part (carry induction) is a named child. No dodge.
- [CHECK] 0B evidence: §4 has gate-level simulation (3000 samples incl. near misses, 1816 gates), worked adder/subtractor cases, atLeastTwo truth table; §5 covers width 0, rotation bound, associativity, sign-bit subtraction.
- [CHECK] 1/1B glue: compiled; every child consumed; cost 1817 <= 2150.
- [CHECK] 5 no re-proof: only overlap with §10 is synth_xorWord itself (edge).
- [CHECK] 6/8/9: no off-by-one found; no parameter-value splitting; constants (5w, 6w, 3w) derived from explicit gate cells.
