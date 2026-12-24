import Minecraft.Decoration.TwoOfFour
import Minecraft.Decoration.Reduction10
import Minecraft.Decoration.High59Lift
import Std.Tactic.BVDecide
set_option maxHeartbeats 4000000

open Cslib.Circuits

def xoroOut (lo hi : u64) : u64 :=
  rotl (lo + hi) 17 + lo

def multHi59 (lo hi : u64) : BitVec 59 :=
  let r1 := xoroOut lo hi
  let h := hi ^^^ lo
  let r2 := xoroOut (rotl lo 49 ^^^ h ^^^ (h <<< 21)) (rotl h 28)
  (r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++ r2.extractLsb' 33 31

def x0Of (o : u64) (c : BitVec 57) : u64 :=
  worldOf o (cosetRep c) ^^^ kSilver

def matchBit (o : u64) (c : BitVec 57) (δ : BitVec 2) : Bool :=
  multHi59 (mix64 (x0Of o c ^^^ v0World δ)) (mix64 ((x0Of o c ^^^ v0World δ) + kGolden)) ==
    (candidate c δ ^^^ o.extractLsb' 5 59)

def pick3 (m1 m2 m3 t : Bool) : BitVec 2 :=
  pick (fun δ => if δ = 1 then m1 else if δ = 2 then m2 else m3) t

def fastTwoOfFour (o : u64) (c : BitVec 57) (t : Bool) : BitVec 59 :=
  candidate c (pick3 (matchBit o c 1) (matchBit o c 2) (matchBit o c 3) t)

theorem test_pick (p : BitVec 2 → Bool) (t : Bool) : pick p t = pick3 (p 1) (p 2) (p 3) t := by
  unfold pick3 pick
  rw [List.filter_congr (q := fun δ => if δ = 1 then p 1 else if δ = 2 then p 2 else p 3)]
  intro δ hδ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl <;> simp

theorem test_nextLongJ (lo hi : u64) : (nextLongJ.run (lo, hi)).1 =
    ((((xoroOut lo hi) >>> 32).truncate 32).signExtend 64 <<< 32) +
      (((xoroOut (rotl lo 49 ^^^ (hi ^^^ lo) ^^^ ((hi ^^^ lo) <<< 21))
        (rotl (hi ^^^ lo) 28)) >>> 32).truncate 32).signExtend 64 := by
  rfl

theorem test_dec (w : u64) :
    decorationSeed w 1 0 = 16 * ((nextLongJ.run (xSetSeed w)).1 ||| 1) ^^^ w := by
  have hmult : ∀ s0 : u64 × u64, (do
          let a := (← nextLongJ) ||| 1
          let b := (← nextLongJ) ||| 1
          return (a, b)).run' s0 =
        ((nextLongJ.run s0).1 ||| 1, (nextLongJ.run (nextLongJ.run s0).2).1 ||| 1) := by
    intro s0; rfl
  unfold decorationSeed
  rw [hmult]
  simp

theorem test_bits (r1 r2 o : u64) (x : BitVec 59) :
    (((((r1 >>> 32).truncate 32).signExtend 64 <<< 32) +
        ((r2 >>> 32).truncate 32).signExtend 64 ||| 1) <<< 4 ^^^ worldOf o x == o) =
      ((r1.extractLsb' 32 28 - (BitVec.ofBool (r2.getLsbD 63)).setWidth 28) ++
        r2.extractLsb' 33 31 == x ^^^ o.extractLsb' 5 59) := by
  simp only [worldOf]
  bv_decide

theorem test_cons (o : u64) (x : BitVec 59) : consistent o x =
    (multHi59 (mix64 (worldOf o x ^^^ kSilver)) (mix64 ((worldOf o x ^^^ kSilver) + kGolden)) ==
      x ^^^ o.extractLsb' 5 59) := by
  have h16 : ∀ y : u64, (16 : u64) * y = y <<< 4 := by
    intro y
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    rfl
  rw [consistent, test_dec, h16]
  change (((nextLongJ.run (mix64 (worldOf o x ^^^ kSilver),
      mix64 ((worldOf o x ^^^ kSilver) + kGolden))).1 ||| 1) <<< 4 ^^^ worldOf o x == o) = _
  rw [test_nextLongJ]
  simp only [multHi59]
  exact test_bits _ _ o x
