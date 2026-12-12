module

import Lean

public import Lean.Elab.Term.TermElabM
public import Lean.Elab.Command
public import Minecraft.Xoroshiro.Circuit.Codegen
public meta import Minecraft.Xoroshiro.Circuit.Synth
public meta import Minecraft.Xoroshiro.Circuit.Codegen

open Lean Elab Command Term Meta
open CircuitIR

@[expose] public section

meta def guessesFromMask (mask : BitVec 768) : List Nat :=
  (List.range 768).filter fun r =>
    let reg := r / 64
    reg != 7 && reg != 11 && mask.getLsbD ((11 - reg) * 64 + r % 64)

meta def stepToExpr : Step → MetaM Expr
  | .xor dst srcs => do
    let xs ← mkListLit (mkConst ``Nat) (srcs.map mkNatLit)
    return mkAppN (mkConst ``Step.xor) #[mkNatLit dst, xs]
  | .carry2 dst x y =>
    return mkAppN (mkConst ``Step.carry2) #[mkNatLit dst, mkNatLit x, mkNatLit y]
  | .carry3 dst x y cin =>
    return mkAppN (mkConst ``Step.carry3) #[mkNatLit dst, mkNatLit x, mkNatLit y, mkNatLit cin]

meta def circuitToExpr (c : Circuit) : MetaM Expr := do
  let gs ← mkListLit (mkConst ``Nat) (c.guesses.map mkNatLit)
  let ss ← mkListLit (mkConst ``Step) (← c.steps.mapM stepToExpr)
  return mkAppN (mkConst ``Circuit.mk) #[gs, ss]

/-- Takes any closed `BitVec 768` term, synthesizes a pruned `Circuit` at
    elaboration time, and discharges `Circuit.check` via `by native_decide`. -/
elab "xoroshiro_from_mask " maskTerm:term : term =>
  withOptions (fun opts => (opts.set `exponentiation.threshold 1024).set `maxRecDepth 0) do
    let bv768 := mkApp (mkConst ``BitVec) (mkNatLit 768)
    let maskExpr ← instantiateMVars (← elabTermEnsuringType maskTerm bv768)
    let mask ← unsafe evalExpr (BitVec 768) bv768 maskExpr
    let circ ← match synthesizeCircuit xoroshiroSystem (guessesFromMask mask) with
      | .ok c    => pure c
      | .error e => throwError e
    let circExpr ← circuitToExpr circ
    -- Build `mkXoroshiroSolution circExpr (by native_decide)` directly as an `Expr`
    let mut fn ← mkConstWithFreshMVarLevels ``mkXoroshiroSolution
    let mut ty ← inferType fn
    while true do
      ty ← whnfForall ty
      match ty with
      | .forallE _ _ body .default =>
        fn := mkApp fn circExpr
        ty := body.instantiate1 circExpr
        break
      | .forallE _ dom body _ =>
        let mvar ← mkFreshExprMVar dom
        fn := mkApp fn mvar
        ty := body.instantiate1 mvar
      | _ => throwError "unexpected signature for mkXoroshiroSolution"
    let .forallE _ proofType _ _ ← whnfForall ty
      | throwError "expected proof argument in mkXoroshiroSolution"
    let proofExpr ← elabTermEnsuringType (← `(by native_decide)) proofType
    let result := mkApp fn proofExpr
    -- Reduce index arguments (e.g. `circ.guesses.length`) to a `Nat` literal
    -- so the `Circuit` AST never leaks into `rand64`'s inferred type.
    let rawType ← inferType result
    let cleanArgs ← rawType.getAppArgs.mapM (fun e => whnf e)
    let cleanType := mkAppN rawType.getAppFn cleanArgs
    let u ← getLevel cleanType
    return mkApp2 (mkConst ``id [u]) cleanType result

elab "#cuda_from_mask " maskTerm:term : command => do
  let cudaStr ← liftTermElabM do
    let bv768 := mkApp (mkConst ``BitVec) (mkNatLit 768)
    let maskExpr ← instantiateMVars (← elabTermEnsuringType maskTerm bv768)
    let mask ← unsafe evalExpr (BitVec 768) bv768 maskExpr
    let circ ← match synthesizeCircuit xoroshiroSystem (guessesFromMask mask) with
      | .ok c    => pure c
      | .error e => throwError e
    pure (circ.emitCudaBitsliced xoroshiroSystem "xoroshiro_recover" (fun r => s!"r{r}"))
  logInfo cudaStr
end
