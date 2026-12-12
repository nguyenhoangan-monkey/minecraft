module

public meta import Lean

public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth
public import Minecraft.Xoroshiro.Circuit.Model

public meta import Minecraft.Xoroshiro.Circuit.IR
public meta import Minecraft.Xoroshiro.Circuit.Synth
public meta import Minecraft.Xoroshiro.Circuit.Model

open Lean Elab Term Command
open CircuitIR CircuitSynth

namespace CircuitElab

public section

structure XoroshiroSolution (w a b c d : Nat) where
  sys      : CircuitIR.LinearCarrySystem
  circuit  : CircuitIR.Circuit
  nGuess   : Nat
  valid    : circuit.check sys = true
  solution : From2NextLongsReconstructor w a b c d nGuess

/-- Synthesize and verify a single Xoroshiro circuit as a term:
    `let Rand8_Demo := xoroshiro_from_mask (8, 3, 6, 2, 4) "53100a00000008ff000000ff"` -/
syntax (name := xoroshiroFromMaskTerm)
  "xoroshiro_from_mask " "(" num "," num "," num "," num "," num ")" str : term

/-- Synthesize and verify every entry in an SMT batch manifest file:
    `xoroshiro_batch "data/batch.txt"` -/
syntax (name := xoroshiroBatchCmd)
  "xoroshiro_batch " str : command

end

public meta section

def mkNum (n : Nat) : TSyntax `term :=
  Syntax.mkNumLit (toString n)

def quoteNatList [Monad m] [MonadQuotation m] (xs : List Nat) : m (TSyntax `term) := do
  let elems := xs.toArray.map mkNum
  `([ $elems,* ])

def quoteStep [Monad m] [MonadQuotation m] : Step → m (TSyntax `term)
  | .xor dst srcs => do
    let d := mkNum dst
    let ss ← quoteNatList srcs
    `(CircuitIR.Step.xor $d $ss)
  | .carry2 dst x y => do
    let d := mkNum dst
    let sx := mkNum x
    let sy := mkNum y
    `(CircuitIR.Step.carry2 $d $sx $sy)
  | .carry3 dst x y cin => do
    let d := mkNum dst
    let sx := mkNum x
    let sy := mkNum y
    let sc := mkNum cin
    `(CircuitIR.Step.carry3 $d $sx $sy $sc)

def quoteCircuit [Monad m] [MonadQuotation m] (c : Circuit) : m (TSyntax `term) := do
  let gs ← quoteNatList c.guesses
  let ss ← c.steps.toArray.mapM quoteStep
  `({ guesses := $gs, steps := [ $ss,* ] : CircuitIR.Circuit })

def buildSolutionStx [Monad m] [MonadQuotation m]
    (wStx aStx bStx cStx dStx : TSyntax `term) (circ : Circuit) : m (TSyntax `term) := do
  let circStx ← quoteCircuit circ
  let kStx := mkNum circ.guesses.length
  `(
    let sys : CircuitIR.LinearCarrySystem :=
      CircuitSynth.xoroshiroSystem $wStx $aStx $bStx $cStx $dStx
    let circuit : CircuitIR.Circuit := $circStx
    let nGuess : Nat := $kStx
    have valid : circuit.check sys = true := by decide
    ({
      sys := sys
      circuit := circuit
      nGuess := nGuess
      valid := valid
      solution := XoroshiroModel.mkXoroshiroSolution $wStx $aStx $bStx $cStx $dStx
        (by omega) (by omega) (by omega) circuit valid
    } : CircuitElab.XoroshiroSolution $wStx $aStx $bStx $cStx $dStx)
  )

@[term_elab xoroshiroFromMaskTerm]
def elabXoroshiroFromMaskTerm : TermElab
  | `(xoroshiro_from_mask ($wStx, $aStx, $bStx, $cStx, $dStx) $hexStx), expectedType? => do
    let w := wStx.getNat
    let a := aStx.getNat
    let b := bStx.getNat
    let c := cStx.getNat
    let d := dStx.getNat
    let guesses ← match parseXoroshiroMask w hexStx.getString with
      | .ok gs => pure gs
      | .error err => throwError err
    let sys := xoroshiroSystem w a b c d
    let circ ← match synthesizeCircuit sys guesses with
      | .ok c => pure c
      | .error err => throwError "{err}"
    if !circ.check sys then
      throwError "synthesized circuit failed self-check"
    let stx ← buildSolutionStx wStx aStx bStx cStx dStx circ
    elabTerm stx expectedType?
  | _, _ => throwUnsupportedSyntax

def resolveBatchPath (raw : String) : CommandElabM System.FilePath := do
  let p : System.FilePath := raw
  if ← p.pathExists then
    return p
  let srcDir := (System.FilePath.mk (← getFileName)).parent.getD "."
  return srcDir / p

def elabOneXoroshiro (name : Name) (w a b c d : Nat) (solHex : String)
    (claimedK? : Option Nat := none) : CommandElabM Unit := do
  let guesses ← match parseXoroshiroMask w solHex with
    | .ok gs => pure gs
    | .error err => throwError err
  if let some k := claimedK? then
    if guesses.length != k then
      throwError "{name}: mask guess count {guesses.length} != claimed k={k}"
  let sys := xoroshiroSystem w a b c d
  let circ ← match synthesizeCircuit sys guesses with
    | .ok c => pure c
    | .error err => throwError "{name}: {err}"
  if !circ.check sys then
    throwError "{name}: synthesized circuit failed self-check"

  let nsIdent := mkIdent name
  let solStx ← buildSolutionStx (mkNum w) (mkNum a) (mkNum b) (mkNum c) (mkNum d) circ
  let cmd ←
    if (← getEnv).header.isModule then
      `(
        public section
          @[expose] def $nsIdent := $solStx
        end
      )
    else
      `(def $nsIdent := $solStx)
  elabCommand cmd

@[command_elab xoroshiroBatchCmd]
def elabXoroshiroBatch : CommandElab
  | `(xoroshiro_batch $pathStx) => do
    let batchPath ← resolveBatchPath pathStx.getString
    let text ← IO.FS.readFile batchPath
    let entries ← match parseBatchText text with
      | .ok es => pure es
      | .error err => throwError err
    for e in entries do
      let modName := Name.mkSimple s!"Rand{e.w}_{e.a}_{e.b}_{e.c}_{e.d}_{e.cfg}"
      elabOneXoroshiro modName e.w e.a e.b e.c e.d e.solHex (claimedK? := some e.claimedK)
  | _ => throwUnsupportedSyntax

end

end CircuitElab
