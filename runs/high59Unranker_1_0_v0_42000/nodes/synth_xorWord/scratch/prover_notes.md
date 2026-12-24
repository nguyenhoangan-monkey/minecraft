# Prover notes: synth_xorWord

Idea: bitwise decomposition (representation change word -> bits).
For each i : Fin w, the target bit `fun x => (A x ^^^ B x).getLsbD i` equals
`fun x => (A x).getLsbD i ^^ (B x).getLsbD i` (BitVec.getLsbD_xor), i.e. one gf2 xor gate on the
two sources `a_i ∈ wordBits A` (Or.inl ⟨i, rfl⟩) and `b_i ∈ wordBits B` (Or.inr ⟨i, rfl⟩).
Synthesis.binary (of_mem, of_mem) xor gives cost 0+0+1 = 1. Synthesis.family over Fin w gives
Set.range of the bits = wordBits (A ^^^ B) at cost ∑ 1 = w. w = 0 is uniform. Closed.
