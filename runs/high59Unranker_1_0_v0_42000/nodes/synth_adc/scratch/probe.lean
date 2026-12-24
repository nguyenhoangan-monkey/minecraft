import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide

open Cslib.Circuits

#check @BitVec.carry
#check @BitVec.carry_zero
#check @BitVec.carry_succ
#check @BitVec.getLsbD_add_add_bool
#check @Bool.atLeastTwo
#check @Cslib.Circuits.Synthesis.binary
#check @Cslib.Circuits.Synthesis.comp
#check @Cslib.Circuits.Synthesis.union
#check @Cslib.Circuits.Synthesis.of_subset
#check @Cslib.Circuits.Synthesis.of_mem
#check @Cslib.Circuits.Synthesis.mono
#check @gf2Interp
#check (Gf2Op.xor : Gf2Op)
#check (Gf2Op.and : Gf2Op)
-- statement shape of the full-adder child
#check ∀ {n : ℕ} (a b c : (Fin n → Bool) → Bool),
    Synthesis gf2Interp {a, b, c}
      {fun x => a x ^^ (b x ^^ c x), fun x => Bool.atLeastTwo (a x) (b x) (c x)} 5
-- statement shape of the prefix child (wordBits inlined as Set.range)
#check ∀ {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool)
    (hFA : ∀ a b c : (Fin n → Bool) → Bool, Synthesis gf2Interp {a, b, c}
      {fun x => a x ^^ (b x ^^ c x), fun x => Bool.atLeastTwo (a x) (b x) (c x)} 5)
    (k : ℕ) (hk : k ≤ w),
    Synthesis gf2Interp
      ((Set.range fun i : Fin w => fun x => (A x).getLsbD i) ∪
        (Set.range fun i : Fin w => fun x => (B x).getLsbD i) ∪ {cin})
      ({fun x => BitVec.carry k (A x) (B x) (cin x)} ∪
        {f | ∃ j < k, f = fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD j})
      (5 * k)
