import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker

#print Cslib.Circuits.Circuit

def testFilter (rs : List Nat) (S : Finset (Fin (digitWidth rs))) (v : S → Bool) :=
  Finset.univ.filter fun g : Fin rs.prod => (fun i : S => digitBits rs g i.1) = v

#check @testFilter
