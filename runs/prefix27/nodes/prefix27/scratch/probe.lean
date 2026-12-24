import Minecraft.Reference
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Prod

-- Elaboration checks of the blueprint's non-recursive definitions and statements, written as
-- `#check` of terms (the problem file's definitions are not in scope here, so the ones needed are
-- restated inline as lambda terms).

-- prefixMap body
#check fun (xl xh : BitVec 27) (c : Bool) =>
  ((xl ^^^ xh,
    (xl + kGolden.setWidth 27) ^^^
      (xh + (kGolden >>> 30).setWidth 27 + (BitVec.ofBool c).setWidth 27)) : BitVec 27 × BitVec 27)

-- paperB / exactB bodies
#check fun (s : Finset (Bool × Bool) × Finset (Bool × Bool)) => decide (s.1.Nonempty ∨ s.2.Nonempty)
#check fun (s : Finset (Bool × Bool) × Finset (Bool × Bool)) =>
  decide (s.2.Nonempty ∨ (false, false) ∈ s.1 ∨ (false, true) ∈ s.1)
#check (({(false, false)}, {(false, true)}) : Finset (Bool × Bool) × Finset (Bool × Bool))

-- parity64 and decode bodies
#check fun (x : u64) => (List.range 64).foldr (fun i b => x.getLsbD i ^^ b) false
#check fun (par : u64 → Bool) (ms : List (Nat × u64 × u64)) (y : u64 × u64) =>
  ms.foldr (fun e acc =>
    (if par (e.2.1 &&& y.1) ^^ par (e.2.2 &&& y.2) then BitVec.twoPow 64 e.1 else 0) ^^^ acc) (0 : u64)

-- mask list literal
#check ([(1, 0x0005000000020000, 0x0280200000005000), (2, 0x0008000000040000, 0x0400400000008000),
   (9, 0x0400000002000000, 0x0020000100400002)] : List (Nat × u64 × u64))

-- shape of the s4 right-hand side
#check fun (pm : BitVec 27 → BitVec 27 → Bool → BitVec 27 × BitVec 27) =>
  ((Finset.univ : Finset (BitVec 27 × BitVec 27 × Bool)).filter fun t =>
      t.2.2 = true ∨ BitVec.carry 27 t.1 (kGolden.setWidth 27) false = false).image
    fun t => pm t.1 t.2.1 t.2.2

-- shape of the s1 statement
#check ∀ (m m' : u64), m * m' = 1 → ∀ (r : Nat) (c c' : u64),
  c.setWidth r = c'.setWidth r ↔ (c * m).setWidth r = (c' * m).setWidth r

-- constants for s3
#check (kMix1 * 0x96DE1B173F119089#64 = 1)
#check (kMix2 * 0x319642B2D24D8EC3#64 = 1)

-- s8 shape with an abstract run function
#check fun {S : Type} (run : ∀ {N : Nat}, BitVec N → BitVec N → Nat → S) (P : S → Bool) (N : Nat) =>
  (Finset.univ.filter fun p : BitVec N × BitVec N => P (run p.1 p.2 N) = true).card

-- the equivalence pieces for s8
#check fun (N : Nat) (b : Bool) (a : BitVec N) => BitVec.cons b a
#check @Finset.map
#check @Function.Embedding
