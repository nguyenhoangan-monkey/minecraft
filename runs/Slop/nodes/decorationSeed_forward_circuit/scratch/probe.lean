import Minecraft.Decoration.Definition

#check @BitVec.getLsbD_setWidth
#check @BitVec.toNat_setWidth
#check @BitVec.toNat_shiftLeft
#check @BitVec.toNat_ushiftRight
#check @BitVec.getLsbD_cast
#check @BitVec.toNat_cast
#check @BitVec.msb_eq_getLsbD_last
#check @BitVec.getLsbD_or
#check @BitVec.getLsbD_xor
#check @BitVec.getLsbD_ofNat
#check @BitVec.eq_of_getLsbD_eq
#check @BitVec.eq_of_toNat_eq
#check @BitVec.extractLsb'_toNat
#check @Nat.mod_mul_right_div_self
#check @Nat.div_add_mod

-- Check toNat of extractLsb'
example (w start len : Nat) (x : BitVec w) : (x.extractLsb' start len).toNat = (x.toNat >>> start) % 2 ^ len := by
  simp [BitVec.extractLsb']

-- Check BitVec.truncate is setWidth
example (w m : Nat) (x : BitVec w) : x.truncate m = x.setWidth m := rfl

-- Check let rec inside tactic proof
example : True := by
  let rec liftProg {n g : Nat} :
      Cslib.Circuits.Program gf2Sig n g → Cslib.Circuits.Program affineLUTSig n g
    | .empty => .empty
    | .gate p l => .gate (liftProg p) ⟨.gate l.op, l.wires⟩
  trivial
