# Reviewer Log: synth_subWord

## 1. Lifecycle Checklist
- [x] [PHASE 1: TRIGGER] commit gate
- [x] [PHASE 2: READ] §2, §3, blueprint, §9, §10, findings
- [x] [PHASE 3: LEMMAS] one line per child
- [x] [PHASE 4: CHECKS]
- [x] [PHASE 5: VERDICT] approved, success

## 2. Findings
- [TRIGGER] commit gate
- [LEMMA] synth_xorConstWord — already formal_proved (§10), cited verbatim; consumed by h1 (B ^^^ allOnes). Not re-proved.
- [LEMMA] synth_adc — existing shared node (also used by synth_matchBit's hadd), statement verbatim; consumed by h2 with cin := fun _ => true. True (standard 5-gate full adder per bit). DAG edge, not recycling; no reverse dependency on synth_subWord.
- [CHECK] Glue: two's-complement identity a - b = a + (b ^^^ allOnes) + ofBool(true).setWidth w, proved inline; true incl. w = 0 (exhaustive check w<=8 in blueprint). Sources: fun _ => true ∈ constBits n supplies {cin}. Budget w + 5w = 6w. Both children used non-decoratively.
- [CHECK] Blueprint fidelity: s1,s2,s4,s5 inline, s3 = synth_adc; no divergence. Single content child is a named genuine reduction (subtraction -> addition with carry-in).
- [CHECK] Evidence §4/§5 present: exhaustive numeric check, hand cases, w=0/n=0 edges, carry-in source.
- [CHECK] No parameter splitting, no guessed constants, no restated ancestor.
- [VERDICT] approved
