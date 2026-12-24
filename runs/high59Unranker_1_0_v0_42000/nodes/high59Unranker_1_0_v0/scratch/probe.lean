import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

-- names the blueprint introduces: each should be reported as an unknown identifier
#check @wordBits
#check @constBits
#check @shiftSum
#check @shiftSumCost
#check @xoroOut
#check @multHi59
#check @x0Of
#check @matchBit
#check @pick3
#check @fastTwoOfFour
#check @nIn
#check @obsOf
#check @cosetOf
#check @selOf
-- existing API the plan cites
#check @Cslib.Circuits.Synthesis.binary
#check @Cslib.Circuits.Synthesis.nullary
#check @Cslib.Circuits.Circuit.eval
#check @Cslib.Circuits.Circuit.size
#check @BitVec.eq_of_getLsbD_eq
#check @BitVec.toNat_mul
#check @BitVec.toNat_add
#check @Nat.mul_mod_mul_right
#check @BitVec.setWidth_ofBool
#check @BitVec.ofBool_false
#check @List.filter_congr
#check @beq_iff_eq
#check @BitVec.allOnes
#check @BitVec.xor_allOnes
#check @BitVec.add_zero
#check @Nat.one_lt_two
-- shapes of the proposed definitions (term mode only)
#check fun (x : Fin (64 + digitWidth [2 ^ 57, 2]) → Bool) =>
  (BitVec.ofFnLE fun i : Fin 64 => x (Fin.castAdd (digitWidth [2 ^ 57, 2]) i) : u64)
#check fun (x : Fin (64 + digitWidth [2 ^ 57, 2]) → Bool) =>
  (BitVec.ofFnLE fun i : Fin 57 =>
    x (Fin.natAdd 64 (Fin.castAdd (digitWidth [2])
      (Fin.cast (Nat.clog_pow 2 57 Nat.one_lt_two).symm i))) : BitVec 57)
#check fun (x : Fin (64 + digitWidth [2 ^ 57, 2]) → Bool) =>
  x (Fin.natAdd 64 (Fin.natAdd (Nat.clog 2 (2 ^ 57))
    (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (Nat.clog_pow 2 1 Nat.one_lt_two).symm⟩ :
      Fin (digitWidth [2]))))
#check fun (o : u64) (c : BitVec 57) (δ : BitVec 2) (lo hi : u64) =>
  ((lo + hi == hi) &&
    ((worldOf o (cosetRep c) ^^^ kSilver ^^^ v0World δ) + kGolden == lo) &&
    (candidate c δ ^^^ o.extractLsb' 5 59 == 0#59))
#check fun (m1 m2 m3 t : Bool) =>
  pick (fun δ => if δ = 1 then m1 else if δ = 2 then m2 else m3) t
#check fun (n w : ℕ) (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool)
    (S T : Set ((Fin n → Bool) → Bool)) =>
  Synthesis gf2Interp (S ∪ T ∪ {cin})
    (Set.range fun i : Fin w => fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD i)
    (5 * w)
#check fun (n : ℕ) (m1 m2 m3 t : (Fin n → Bool) → Bool) (S : Set ((Fin n → Bool) → Bool)) =>
  ({m1, m2, m3, t} ∪ S : Set ((Fin n → Bool) → Bool))
#check fun (n m : ℕ) (d : Gf2Circuit n m) (c : LUTCircuit n m) =>
  c.eval affineLUTInterp = d.eval gf2Interp ∧ c.program.cost affineLUTCost ≤ d.size
#check fun (w m s : ℕ) (h : BitVec m) (K : BitVec w) =>
  (h.setWidth w <<< s) * K = (h * K.setWidth m).setWidth w <<< s
#check fun (o : u64) (g : Fin [2 ^ 57, 2].prod) =>
  inputWires [2 ^ 57, 2] o g
