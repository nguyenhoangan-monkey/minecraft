/--
  Basically translated Pseudogravity's implementation of Xoroshiro
  by slop AI to Lean. More specifically, it's everything in
  Xoroshiro128PlusPlus.

  I also added next64Twice that has the pure xoroshiro128++.

  https://github.com/pseudogravity/xoroshiro/blob/main/bounties/problem1-decorationwithcoords/worldtodecoration.cpp
-/

abbrev Word := BitVec 64

def kSilver : Word := 0x6a09e667f3bcc909
def kGolden : Word := 0x9e3779b97f4a7c15
def kMix1   : Word := 0xbf58476d1ce4e5b9
def kMix2   : Word := 0x94d049bb133111eb

structure XoroshiroState where
  lo : Word
  hi : Word
deriving Repr, DecidableEq

def rotl (x : Word) (r : Nat) : Word :=
  x.rotateLeft r

def mix64 (x : Word) : Word :=
  let x := (x ^^^ (x >>> 30)) * kMix1
  let x := (x ^^^ (x >>> 27)) * kMix2
  x ^^^ (x >>> 31)

def xSetSeed (seed : Word) : XoroshiroState :=
  let s := seed ^^^ kSilver
  { lo := mix64 s
    hi := mix64 (s + kGolden) }

def next64 (s : XoroshiroState) : Word × XoroshiroState :=
  let result := rotl (s.lo + s.hi) 17 + s.lo
  let h'     := s.hi ^^^ s.lo
  let newLo  := rotl s.lo 49 ^^^ h' ^^^ (h' <<< 21)
  let newHi  := rotl h' 28
  (result, { lo := newLo, hi := newHi })

/-- the meat -/
def next64Twice (s : XoroshiroState) : Word × Word :=
  let (out1, s1) := next64 s
  let (out2, _)  := next64 s1
  (out1, out2)

def nextLongJ (s : XoroshiroState) : Word × XoroshiroState :=
  let (r1, s1) := next64 s
  let (r2, s2) := next64 s1
  let hi32 : BitVec 32 := r1.extractLsb' 32 32
  let lo32 : BitVec 32 := r2.extractLsb' 32 32
  let res : Word := (hi32.signExtend 64 <<< 32) + lo32.signExtend 64
  (res, s2)

def decorationSeed (worldSeed chunkX chunkZ : Word) : Word :=
  let s0        := xSetSeed worldSeed
  let (r1, s1)  := nextLongJ s0
  let (r2, _)   := nextLongJ s1
  let a         := r1 ||| 1
  let b         := r2 ||| 1
  let blockX    := 16 * chunkX
  let blockZ    := 16 * chunkZ
  (blockX * a + blockZ * b) ^^^ worldSeed



/--
  Compare next64Twice with the naive implementation
  They are equal because "no shit"

  https://discord.com/channels/720723932738486323/1347548292787212310/1347586126000689293
-/
def «Xoroshiro128++» (lo hi : Word) : Word × Word :=
  let output1 := rotl (lo + hi) 17 + lo
  let hi      := hi ^^^ lo
  let newLo   := rotl lo 49 ^^^ hi ^^^ (hi <<< 21)
  let newHi   := rotl hi 28
  let output2 := rotl (newLo + newHi) 17 + newLo
  (output1, output2)

theorem «next64Twice_iff_Xoroshiro128++» s :
    next64Twice s = «Xoroshiro128++» s.lo s.hi := rfl


-- hypothesis, only applicable to that implementation, is not global
open BitVec
def SufficientBits (k budget : Nat) : Prop :=
  ∃ (candidates : BitVec k → Word → Word → List XoroshiroState),
    ∀ s,
      let out := «Xoroshiro128++» s.lo s.hi
      (candidates (extractLsb' 0 k s.lo) out.1 out.2).length ≤ budget ∧
      s ∈ candidates (extractLsb' 0 k s.lo) out.1 out.2

def NecessaryBits (k budget : Nat) : Prop :=
  ∀ {j : Nat}
    (candidates : BitVec j → Word → Word → List XoroshiroState),
    (∀ s,
      let out := «Xoroshiro128++» s.lo s.hi
      (candidates (extractLsb' 0 j s.lo) out.1 out.2).length ≤ budget ∧
      s ∈ candidates (extractLsb' 0 j s.lo) out.1 out.2) →
    k ≤ j
