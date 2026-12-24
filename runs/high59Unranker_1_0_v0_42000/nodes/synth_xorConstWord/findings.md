# Findings: synth_xorConstWord

- [Rev 1] Target is true and elementary: bit i of `A x ^^^ K` is one XOR gate on `(A x).getLsbD i` and the constant `K.getLsbD i` (always in `constBits n`); `Synthesis.family` over `Fin w` with cost 1 per bit gives total `w`.
- Confirmed by #check: `Cslib.Circuits.Synthesis.{family, gate, binary, mono, of_mem}`, `BitVec.getLsbD_xor`, `gf2Interp Gf2Op.xor = fun x => x 0 ^^ x 1`.
- `synthesis_xor` in `Minecraft/Computability/Unranker.lean` is not `public`; not importable from the scaffold.
- [Prover] PROVED directly (no subgoals), following the blueprint: per bit `Synthesis.binary (Synthesis.of_mem ha) (Synthesis.of_mem hk) Gf2Op.xor`, then `.mono subset_rfl (by rintro f rfl; funext x; simp [gf2Interp]) le_rfl`; `Synthesis.family` over `Fin w` with cost `fun _ => 1`, closed by `h.mono subset_rfl subset_rfl (by simp)`. `simp [gf2Interp]` alone handles the `if j.val = 0` selector and `getLsbD_xor`.
