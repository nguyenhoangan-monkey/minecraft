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

theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) :=
by
  sorry
