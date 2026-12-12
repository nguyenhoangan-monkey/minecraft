import Minecraft.Xoroshiro.Circuit.Model
import Minecraft.Xoroshiro.Circuit.Elab

open CircuitIR CircuitSynth XoroshiroModel CircuitElab

namespace CodegenTests

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

-- def rand64 :=
--   xoroshiro_from_mask "00080000000800000000801200000002000401830000800014002a0000051001000040002000500080068008800040010000000000000000ffffffffffffffff000000010000400000010000000400000002000080004000ffffffffffffffff"

-- #check rand64
-- #print axioms rand64

-- #eval show IO Unit from do
--   let secret : BitVec 64 × BitVec 64 := (0x0123456789abcdef#64, 0xfedcba9876543210#64)
--   let obs := From2NextLongs 64 49 21 28 17 secret
--   if rand64.reconstruct obs (rand64.witness secret) != secret then
--     throw <| IO.userError "roundtrip failed"

--   let firstOnly := BitReconstructor.forgetSnd rand64
--   if firstOnly.reconstruct obs.1 (firstOnly.witness secret) != secret then
--     throw <| IO.userError "forgetSnd roundtrip failed"

end CodegenTests
