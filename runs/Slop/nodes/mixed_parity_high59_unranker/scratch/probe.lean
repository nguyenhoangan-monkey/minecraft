import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace

-- Check BitVec & List APIs
#check @BitVec.extractLsb'
#check @BitVec.setWidth
#check @BitVec.truncate
#check @BitVec.signExtend
#check @BitVec.getLsbD_extractLsb'
#check @BitVec.getLsbD_setWidth
#check @BitVec.setWidth_xor
#check @BitVec.eq_of_getLsbD_eq
#check @BitVec.eq_of_toNat_eq
#check @BitVec.xor_assoc
#check @BitVec.xor_self
#check @BitVec.xor_zero
#check @BitVec.toNat_add
#check @BitVec.toNat_mul
#check @BitVec.toNat_setWidth
#check @List.finRange
#check @List.nodup_finRange
#check @List.mem_finRange

-- Check Unranker / Cslib circuit APIs
#check @LUTCircuit
#check @affineLUTCost
#check @affineLUTInterp
#check @AffineLUTOp.gate
#check @Gf2Op.and
#check @Gf2Op.xor
#check @Gf2Op.const
#check @inputWires
#check @inputWires_castAdd
#check @inputWires_natAdd
#check @digitWidth
#check @digitBits_singleton
#check @bvOfFn
#check @getLsbD_bvOfFn
#check @pairWires
#check @updateWire
#check @xorInto
#check @xorList
#check @eval_xorList
#check @parity
#check @parity.map
#check @parity.congr
#check @Cslib.Circuits.Circuit.wiring
#check @Cslib.Circuits.Circuit.comp
#check @Cslib.Circuits.Circuit.append
#check @Cslib.Circuits.Circuit.cost_wiring
#check @Cslib.Circuits.Circuit.cost_comp
#check @Cslib.Circuits.Circuit.cost_append
#check @Cslib.Circuits.Circuit.eval_wiring
#check @Cslib.Circuits.Circuit.eval_comp
#check @Cslib.Circuits.Circuit.eval_append

-- Check SeedSpace / Reference APIs
#check @decorationSeed
#check @decorationSeed_xor_mask_setWidth
#check @xSetSeed
#check @nextLongJ
#check @next64
#check @rotl
#check @mix64
