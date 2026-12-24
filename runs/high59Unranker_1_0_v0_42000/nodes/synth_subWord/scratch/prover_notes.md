# Prover notes: synth_subWord

Idea: representation change (subtraction -> addition with carry-in, two's complement).

1. For a b : BitVec w, a - b = a + (b ^^^ allOnes w) + (ofBool true).setWidth w.
   a - b = a + -b = a + (~~~b + 1#w) = (a + ~~~b) + 1#w, and b ^^^ allOnes = ~~~b,
   (ofBool true).setWidth w has toNat = 1 % 2^w = (1#w).toNat. Holds for all w incl. 0.
2. Stage 1: synth_xorConstWord B (allOnes w): from wordBits B ∪ constBits n produce wordBits NB, cost w.
   Monotone in sources up to s = wordBits A ∪ wordBits B ∪ constBits n.
3. Stage 2: synth_adc A NB (fun _ => true): from wordBits A ∪ wordBits NB ∪ {fun _ => true}
   produce wordBits (A + NB + (ofBool true).setWidth w) = wordBits (A - B) by (1), cost 5w.
   Sources ⊆ s ∪ wordBits NB since fun _ => true ∈ constBits n.
4. Synthesis.trans: cost w + 5w = 6w.
