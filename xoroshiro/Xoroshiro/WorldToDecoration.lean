module

import Std.Tactic.BVDecide

/-- Lean formulation of the WorldToDecoration
https://github.com/pseudogravity/xoroshiro/blob/main/bounties/problem1-decorationwithcoords/worldtodecoration.cpp

I made one deviation, since BitVec can be of any length, I made it 128 concurrent bits.
This makes reasoning easier, though it is technically not the implementation
-/

public abbrev u64  := BitVec 64

public def kSilver := 0x6a09e667f3bcc909
public def kGolden := 0x9e3779b97f4a7c15
public def kMix1   := 0xbf58476d1ce4e5b9
public def kMix2   := 0x94d049bb133111eb

public def rotl (x : u64) (r : Nat) : u64 :=
  (x <<< r) ||| (x >>> (64 - r))

public def mix64 (x : u64) : u64 :=
  let x := (x ^^^ (x >>> 30)) * kMix1
  let x := (x ^^^ (x >>> 27)) * kMix2
  x ^^^ (x >>> 31)

public def xSetSeed (s : u64) : u64 × u64 :=
  let s   := s ^^^ kSilver
  let lo  := mix64 s
  let hi  := mix64 (s + kGolden)
  (lo, hi)

-- there is a mutation of lo and hi in next64()
-- to make this pure, we give the result and newly mutated state
public def next64 : StateM (u64 × u64) u64 := do
  let (lo, hi) ← get
  let result  := rotl (lo + hi) 17 + lo

  let h       := hi ^^^ lo
  let lo      := rotl lo 49 ^^^ h ^^^ (h <<< 21)
  let hi      := rotl h 28
  set (lo, hi)
  return result

public def nextLongJ : StateM (u64 × u64) u64 := do
  let hi32 := (← next64) >>> 32 |>.truncate 32
  let lo32 := (← next64) >>> 32 |>.truncate 32
  return (hi32.signExtend 64 <<< 32) + lo32.signExtend 64

public def decorationSeed (worldSeed chunkX chunkZ : u64) : u64 :=
  let (a, b) := (do
    let a := (← nextLongJ) ||| 1
    let b := (← nextLongJ) ||| 1
    return (a, b)
  ).run' (xSetSeed worldSeed)
  (16 * chunkX * a + 16 * chunkZ * b) ^^^ worldSeed


/--
  Pseudocode:

  https://discord.com/channels/720723932738486323/1347548292787212310/1347586126000689293

  output1 := rol(lo + hi, 17) + lo
  hi := hi ^ lo
  newLo := rol(lo, 49) ^ hi ^ (hi << 21)
  newHi := rol(hi, 28)
  output2 := rol(newLo + newHi, 17) + newLo
-/
public def «Xoroshiro128++» (s : u64 × u64) : u64 × u64 :=
  let (lo, hi) := s
  let output1 := rotl (lo + hi) 17 + lo
  let hi      := hi ^^^ lo
  let newLo   := rotl lo 49 ^^^ hi ^^^ (hi <<< 21)
  let newHi   := rotl hi 28
  let output2 := rotl (newLo + newHi) 17 + newLo
  (output1, output2)


-- the given Xoroshiro128++ function is next64Twice, called twice
def next64Twice (s : u64 × u64) : u64 × u64 :=
  (do
    let out1 ← next64
    let out2 ← next64
    return (out1, out2)
  ).run' s

theorem «next64Twice_iff_Xoroshiro128++» :
    next64Twice = «Xoroshiro128++» := by
  funext _  -- remove bloated inputs
  rfl       -- and there you have it! how to prove in lean.
