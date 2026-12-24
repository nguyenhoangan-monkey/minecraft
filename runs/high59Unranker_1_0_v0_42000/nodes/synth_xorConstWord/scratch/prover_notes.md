# Prover notes: synth_xorConstWord

Idea: per-bit gate + family sum (representation: word -> bit functions).

For i : Fin w, bit i of A x ^^^ K is (A x).getLsbD i ^^ K.getLsbD i (BitVec.getLsbD_xor).
- a i := fun x => (A x).getLsbD i is in wordBits A (witness i).
- k i := fun _ => K.getLsbD i equals fun _ => false or fun _ => true (case on the bool), so in constBits n.
- Synthesis.binary (of_mem a) (of_mem k) Gf2Op.xor gives the singleton {fun x => gf2Interp xor (if j=0 then a else k)}
  at cost 0+0+1 = 1; that function is t i by funext + getLsbD_xor.
- Synthesis.family over Fin w, cost 1 each, gives Set.range t = wordBits (A ^^^ K) at cost sum_{Fin w} 1 = w.
Closed.
