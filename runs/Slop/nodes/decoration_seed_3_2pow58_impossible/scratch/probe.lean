import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

-- Sanity-check seed64 matches blueprint Section 4.1 table:
example : decorationObs 1 0 (seed64 0) = 0xa2ca487ccbc22d70#64 := by decide
example : decorationObs 1 0 (seed64 1) = 0x1a7acb25988f2031#64 := by decide
example : decorationObs 1 0 (seed64 32) = 0x86924210c0dd642f#64 := by decide
example : decorationObs 1 0 (seed64 33) = 0x8c9284be7f0acd2e#64 := by decide

-- Sanity-check [s1] Synthesis API is in scope:
#check @Cslib.Circuits.Synthesis
#check @Cslib.Circuits.Synthesis.gate
#check @Cslib.Circuits.Synthesis.binary
#check @Cslib.Circuits.Synthesis.of_mem
#check @Cslib.Circuits.Synthesis.trans
#check @Cslib.Circuits.Synthesis.union
#check @Cslib.Circuits.Synthesis.mono
#check @Cslib.Circuits.Synthesis.exists_circuit
#check @Cslib.Circuits.inputs
#check @Nat.ofBits
#check @lutLo
#check @lutHi
#check @lutCost
#check @affineLUTCost
#check @Cslib.Circuits.Interpretation.SimulatesWithCost

-- Sanity-check constructing Gf2Fast works in this file:
example (N k : ℕ) (rs : List ℕ) (hrs : rs.prod = N) (c : Gf2Circuit (64 + digitWidth rs) k)
    (hsize : c.size ≤ 3) (f : u64 → Fin N → BitVec k)
    (heval : ∀ o g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs o g)) = f o (g.cast hrs)) :
    Gf2Fast u64 3 N k f :=
  ⟨rs, hrs, c, hsize, heval⟩
