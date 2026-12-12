import Lean

import Minecraft.Reconstructor
import Minecraft.Xoroshiro.Circuit

open CircuitIR CircuitSynth XoroshiroModel

namespace CodegenTests

-- ============================================================================
-- 1. Elaboration tests: single mask & full batch file
-- ============================================================================

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def exampleRun : IO Unit := do
  let Rand8_Demo := xoroshiro_from_mask (8, 3, 6, 2, 4) "53100a00000008ff000000ff"
  IO.println s!"Guesses needed: {Rand8_Demo.nGuess}"
  let _reconstructor := Rand8_Demo.solution

#eval exampleRun


/-
xoroshiro_from_mask Rand8_3_6_2_4_001       (8,  3,  6,  2,  4) "53100a00000008ff000000ff"
xoroshiro_from_mask Rand16_15_7_8_3_001     (16, 15, 7,  8,  3) "0206002300090410000000000000ffff000000020000ffff"
xoroshiro_from_mask Rand16_15_7_8_3_002     (16, 15, 7,  8,  3) "0127039300000000000000000000ffff000000000000ffff"
xoroshiro_from_mask Rand16_2_11_3_5_001     (16, 2,  11, 3,  5) "00010000000a006f000000020020ffff000088000000ffff"
xoroshiro_from_mask Rand24_12_12_5_6_001    (24, 12, 12, 5,  6) "001000043000000000840800020800000001000800ffffff020820080080000000ffffff"
xoroshiro_from_mask Rand32_29_17_22_7_001   (32, 29, 17, 22, 7) "000100280000010c0000010108800001000000000600000000000000ffffffff000000009c00000000000000ffffffff"
xoroshiro_from_mask Rand40_16_9_21_15_001   (40, 16, 9,  21, 15) "00000102110002000c0400000082410290800000000000010000040200110040804000ffffffffff000000000000100000f70000000000ffffffffff"
xoroshiro_from_mask Rand48_24_39_13_11_001  (48, 24, 39, 13, 11) "080000100000000000600100000800000100800001000400000080000000200200800100000080000080ffffffffffff100200000000200400e00000100000100000ffffffffffff"
xoroshiro_from_mask Rand56_24_9_47_12_001   (56, 24, 9,  47, 12) "0030000800a60400502400002003002002000050010800041c005003000001000001008010000010000000100000000400ffffffffffffff000000000000000040280000000000200000800000ffffffffffffff"
xoroshiro_from_mask Rand64_49_21_28_17_001  (64, 49, 21, 28, 17) "00080000000800000000801200000002000401830000800014002a0000051001000040002000500080068008800040010000000000000000ffffffffffffffff000000010000400000010000000400000002000080004000ffffffffffffffff"
xoroshiro_batch "Minecraft/Xoroshiro/ashdash.txt"

-- ============================================================================
-- 2. Proof, type, and axiom checks
-- ============================================================================

#check Rand8_Demo.solution
#check Rand8_Demo.solution.complete
#check Rand8_3_6_2_4_001.solution
#check Rand64_49_21_28_17_001.solution
#check Rand64_49_21_28_17_001.solution.complete

#print axioms Rand8_Demo.solution
#print axioms Rand64_49_21_28_17_001.solution

-- ============================================================================
-- 3. Scalar & bitsliced inversion tests
-- ============================================================================

-- Scalar `BitReconstructor.solveAll` on w = 8
#eval
  let secret : BitVec 8 × BitVec 8 := (0xab#8, 0xcd#8)
  let obs := From2NextLongs 8 3 6 2 4 secret
  let hits := Rand8_Demo.solution.solveAll obs
  (hits.contains secret, hits)

-- 64-lane bitsliced `Circuit.solveAllUInt64` on w = 16
#eval
  let secret : BitVec 16 × BitVec 16 := (0x1234#16, 0x5678#16)
  let obs := From2NextLongs 16 15 7 8 3 secret
  let obsBits := XoroshiroModel.extractObs (w := 16) (a := 15) (b := 7) (c := 8) (d := 3) obs
  let hits := Rand16_15_7_8_3_001.circuit.solveAllUInt64 Rand16_15_7_8_3_001.sys obsBits
    fun raw =>
      let cand := XoroshiroModel.packTarget (w := 16) (a := 15) (b := 7) (c := 8) (d := 3) raw
      if From2NextLongs 16 15 7 8 3 cand == obs then some cand else none
  (hits.contains secret, hits)

-- ============================================================================
-- 4. Reconstructor combinator tests (`forgetSnd`, `comp`, `ofEquiv`)
-- ============================================================================

-- Invert `From2NextLongs 8 ...` given only `ω` (forgetting `Ω` adds 8 guess bits)
def solveFirstLong8 : BitReconstructor (Prod.fst ∘ From2NextLongs 8 3 6 2 4) (8 + 8) :=
  BitReconstructor.forgetSnd Rand8_Demo.solution

#eval
  let secret : BitVec 8 × BitVec 8 := (0x55#8, 0xaa#8)
  let w1 := (From2NextLongs 8 3 6 2 4 secret).1
  (solveFirstLong8.solveAll w1).contains secret

-- ============================================================================
-- 5. CUDA emitter smoke tests
-- ============================================================================

#eval Rand8_Demo.circuit.emitCuda (xoroshiroRowName 8)

#eval Rand8_Demo.circuit.emitCudaBitsliced
  Rand8_Demo.sys "reconstruct_rand8" (xoroshiroRowIdent 8) "uint64_t"

#eval Rand64_49_21_28_17_001.circuit.emitCudaBitsliced
  Rand64_49_21_28_17_001.sys "reconstruct_rand64" (xoroshiroRowIdent 64) "uint64_t"

-- ============================================================================
-- 6. Parser & executable runner test
-- ============================================================================

def sampleBatch : String :=
  "config-001-from2next-rand8-3-6-2-4.npz 10000000 1\n" ++
  "16; 16  8 ;  8 16 ; 53100a00000008ff000000ff\n"

def runAllTests : IO Unit := do
  match parseBatchText sampleBatch with
  | .error err => throw (IO.userError s!"parseBatchText failed: {err}")
  | .ok entries =>
    if entries.length != 1 then
      throw (IO.userError s!"Expected 1 entry, got {entries.length}")
    let e := entries.head!
    if e.w != 8 || e.a != 3 || e.b != 6 || e.c != 2 || e.d != 4 || e.claimedK != 8 then
      throw (IO.userError s!"Unexpected parsed entry: {repr e}")

  let secret : BitVec 8 × BitVec 8 := (0xab#8, 0xcd#8)
  let obs := From2NextLongs 8 3 6 2 4 secret
  let hits := Rand8_Demo.solution.solveAll obs
  if !hits.contains secret then
    throw (IO.userError "solveAll did not recover secret")

  let cuda := Rand8_Demo.circuit.emitCudaBitsliced
    Rand8_Demo.sys "reconstruct_rand8" (xoroshiroRowIdent 8) "uint64_t"
  if cuda.isEmpty then
    throw (IO.userError "emitCudaBitsliced returned empty string")

  IO.println "All Codegen.lean checks passed."

#eval runAllTests
-/

end CodegenTests
