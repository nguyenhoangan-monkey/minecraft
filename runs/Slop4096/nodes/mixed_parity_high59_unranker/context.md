# Mixed-parity context: `mixed_parity_high59_unranker`

Status: `formal_sketched`, phase `blocked`. The two children below are open.

## Target

```lean
theorem mixed_parity_high59_unranker (chunkX chunkZ : u64)
    (hparity : (chunkX.getLsbD 0 ^^ chunkZ.getLsbD 0) = true) :
    High59Unranker chunkX chunkZ 4094
```

Canonical mixed-parity case: `(chunkX, chunkZ) = (1, 0)`, so `b` drops out and `o = (16 * a(w)) ^^^ w`.

## Open children

```lean
theorem mixed_parity_exists_low_weight_odd_shift (cX cZ : BitVec 60)
    (hparity : (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true) :
    ∃ Δ : BitVec 5 → BitVec 59,
      (∀ L : BitVec 5, (Δ L).getLsbD 0 = true) ∧
      (∀ L : BitVec 5, mixedParityShiftHiWeight (Δ L) ≤ 3) ∧
      (∀ w : u64,
        mixedParityNormSeed w cX cZ ≠
          mixedParityNormSeed (w ^^^ ((Δ (w.setWidth 5)).setWidth 64 <<< 5)) cX cZ)

theorem mixed_parity_low_weight_coset_selector (cX cZ : BitVec 60)
    (hparity : (cX.getLsbD 0 ^^ cZ.getLsbD 0) = true)
    (Δ : BitVec 5 → BitVec 59)
    (hodd : ∀ L : BitVec 5, (Δ L).getLsbD 0 = true)
    (hwt : ∀ L : BitVec 5, mixedParityShiftHiWeight (Δ L) ≤ 3)
    (hcf : ∀ w : u64,
      mixedParityNormSeed w cX cZ ≠
        mixedParityNormSeed (w ^^^ ((Δ (w.setWidth 5)).setWidth 64 <<< 5)) cX cZ) :
    ∃ cSel : LUTCircuit (64 + digitWidth [2 ^ 58]) 1,
      cSel.program.cost affineLUTCost ≤ 3936 ∧
      ∀ w : u64,
        cSel.eval affineLUTInterp
          (inputWires [2 ^ 58] (mixedParityNormSeed w cX cZ) (mixedParityPairGuess Δ w)) 0 =
          w.getLsbD 5
```

`[s1]` algebraic normal form and `[s2]` 158-gate lifting are already proved inline in `proof_scaffold.lean`.

## Working files

- `findings.md` — closed routes, `(1, 0)` measurements, remaining cruxes
- `scratch/blueprint.md` — Strategy A+C plan for `[s3]` and `[s4]`
- `proof_scaffold.lean` — `mixedParity*` definitions and the two subgoal signatures
- `Minecraft/Reference.lean` — `decorationSeed`, `mix64`, `next64`
