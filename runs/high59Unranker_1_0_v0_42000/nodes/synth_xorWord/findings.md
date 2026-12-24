# Findings: synth_xorWord

- [established] `synthesis_xor` (Minecraft/Computability/Unranker.lean) is module-private: `#check @synthesis_xor` from the problem imports gives "Unknown identifier". Rebuild it from `Synthesis.binary (Synthesis.of_mem _) (Synthesis.of_mem _) Gf2Op.xor` + `simp [gf2Interp]`.
- [established] Public Cslib API visible from the problem file: `Synthesis.family`, `Synthesis.binary`, `Synthesis.gate`, `Synthesis.of_mem`, `Synthesis.mono` (shapes in scratch/blueprint.md §4).
- [established] PROVED directly (no children) with the blueprint's suggested proof verbatim: `simpa [gf2Interp, BitVec.getLsbD_xor] using Synthesis.binary ... Gf2Op.xor` per bit, then `(Synthesis.family _ (fun _ => 1) hbit).mono subset_rfl subset_rfl (by simp)`. `subset_rfl` is accepted for `wordBits` targets.
- [plan] Proof = `Synthesis.family` over `Fin w` with cost 1 per bit, each bit one xor gate of the two source bits, `BitVec.getLsbD_xor`; `∑ _ : Fin w, 1 = w` by simp. No children.
