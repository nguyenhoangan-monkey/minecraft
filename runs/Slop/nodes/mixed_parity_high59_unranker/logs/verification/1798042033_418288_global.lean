import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
set_option maxHeartbeats 4000000
def High59Unranker (chunkX chunkZ : u64) (budget : Nat) : Prop :=
  ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
    0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
    cHigh.program.cost affineLUTCost ≤ budget ∧
    ∀ world : u64, ∃ g : Fin rs.prod,
      bvOfFn (cHigh.eval affineLUTInterp
        (inputWires rs (decorationSeed world chunkX chunkZ) g)) =
        world.extractLsb' 5 59
def oddOddShift5 (Δ : BitVec 59) : u64 :=
  bvOfFn fun j : Fin 64 => if j.val < 5 then false else Δ.getLsbD (j.val - 5)


def oddOddCosetIdx (w : u64) : Fin 32 :=
  ⟨w.toNat % 32, Nat.mod_lt _ (by decide)⟩


def oddOddPerCosetRep (Δ : Fin 32 → BitVec 59) (w : u64) : u64 :=
  if w.getLsbD 5 then w ^^^ oddOddShift5 (Δ (oddOddCosetIdx w)) else w


def oddOddPerCosetGuess (Δ : Fin 32 → BitVec 59) (w : u64) : Fin [2 ^ 58].prod :=
  ⟨(oddOddPerCosetRep Δ w).toNat / 64, by
    have hw := (oddOddPerCosetRep Δ w).isLt
    simp only [List.prod_singleton]
    omega⟩


def oddOddPerCosetPairs (Δ : Fin 32 → BitVec 59) : List (Fin 32 × Fin 59) :=
  (List.finRange 32).flatMap fun L =>
    (List.finRange 58).filterMap fun j =>
      if (Δ L).getLsbD (j.val + 1) then some (L, ⟨j.val + 1, by omega⟩) else none


def oddOddRngSteps (world : u64) : u64 × u64 × u64 × u64 :=
  let (r0, s1) := next64.run (xSetSeed world)
  let (r1, s2) := next64.run s1
  let (r2, s3) := next64.run s2
  let (r3, _)  := next64.run s3
  (r0, r1, r2, r3)


def oddOddRngBit1Parity (world : u64) : Bool :=
  let (_, r1, _, r3) := oddOddRngSteps world
  r1.getLsbD 33 ^^ r3.getLsbD 33


def oddOddBit5NormCost (chunkX chunkZ : u64) : Nat :=
  if !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) then 3 else 1
def mixedParityXoroOut (st : u64 × u64) : u64 :=
  rotl (st.1 + st.2) 17 + st.1

def mixedParityXoroStep (st : u64 × u64) : u64 × u64 :=
  let h := st.2 ^^^ st.1
  (rotl st.1 49 ^^^ h ^^^ (h <<< 21), rotl h 28)

def mixedParityNextLongJNorm (hi32 lo32 : BitVec 32) : u64 :=
  let hiAdj : BitVec 32 := hi32 - if lo32.getLsbD 31 then 1#32 else 0#32
  (hiAdj.setWidth 64 <<< 32) ||| lo32.setWidth 64

def mixedParityNormMultipliers (w : u64) : u64 × u64 :=
  let s0 := xSetSeed w
  let r1 := mixedParityXoroOut s0
  let s1 := mixedParityXoroStep s0
  let r2 := mixedParityXoroOut s1
  let s2 := mixedParityXoroStep s1
  let r3 := mixedParityXoroOut s2
  let s3 := mixedParityXoroStep s2
  let r4 := mixedParityXoroOut s3
  let a := mixedParityNextLongJNorm (r1.extractLsb' 32 32) (r2.extractLsb' 32 32) ||| 1
  let b := mixedParityNextLongJNorm (r3.extractLsb' 32 32) (r4.extractLsb' 32 32) ||| 1
  (a, b)

def mixedParityNormSeed (w : u64) (cX cZ : BitVec 60) : u64 :=
  let (a, b) := mixedParityNormMultipliers w
  ((16 : u64) * cX.setWidth 64 * (a.setWidth 60).setWidth 64 +
    (16 : u64) * cZ.setWidth 64 * (b.setWidth 60).setWidth 64) ^^^ w

def mixedParityShiftHiWeight (δ : BitVec 59) : Nat :=
  ((List.finRange 58).filter fun j => δ.getLsbD (j.val + 1)).length

def mixedParityPairGuess (Δ : BitVec 5 → BitVec 59) (w : u64) : Fin [2 ^ 58].prod :=
  let x : BitVec 59 := w.extractLsb' 5 59
  let u : BitVec 59 := if w.getLsbD 5 then x ^^^ Δ (w.setWidth 5) else x
  ⟨(u.extractLsb' 1 58).toNat, by rw [List.prod_singleton]; exact (u.extractLsb' 1 58).isLt⟩

theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) :=
by
  sorry
