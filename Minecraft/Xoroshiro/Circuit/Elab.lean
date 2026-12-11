module

public meta import Lean

public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth
public import Minecraft.Xoroshiro.Circuit.Model

public meta import Minecraft.Xoroshiro.Circuit.IR
public meta import Minecraft.Xoroshiro.Circuit.Synth
public meta import Minecraft.Xoroshiro.Circuit.Model

open Lean Elab Command
open CircuitIR CircuitSynth

namespace CircuitElab

public section

/-- Synthesize and verify a single Xoroshiro circuit from its SMT hex mask:
    `xoroshiro_from_mask Rand8_3_6_2_4_001 (8, 3, 6, 2, 4) "53100a00000008ff000000ff"` -/
syntax (name := xoroshiroFromMaskCmd)
  "xoroshiro_from_mask " ident "(" num "," num "," num "," num "," num ")" str : command

/-- Synthesize and verify every entry in an SMT batch manifest file:
    `xoroshiro_batch "data/batch.txt"` -/
syntax (name := xoroshiroBatchCmd)
  "xoroshiro_batch " str : command

end

public meta section

def mkNum (n : Nat) : TSyntax `term :=
  Syntax.mkNumLit (toString n)

def quoteNatList (xs : List Nat) : CommandElabM (TSyntax `term) := do
  let elems := xs.toArray.map mkNum
  `([ $elems,* ])

def quoteStep : Step → CommandElabM (TSyntax `term)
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

def quoteCircuit (c : Circuit) : CommandElabM (TSyntax `term) := do
  let gs ← quoteNatList c.guesses
  let ss ← c.steps.toArray.mapM quoteStep
  `({ guesses := $gs, steps := [ $ss,* ] : CircuitIR.Circuit })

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
  let wStx := mkNum w
  let aStx := mkNum a
  let bStx := mkNum b
  let cStx := mkNum c
  let dStx := mkNum d
  let circStx ← quoteCircuit circ
  let kStx := mkNum circ.guesses.length

  let cmd ←
    if (← getEnv).header.isModule then
      `(
        namespace $nsIdent
          public section
            @[expose] def sys : CircuitIR.LinearCarrySystem :=
              CircuitSynth.xoroshiroSystem $wStx $aStx $bStx $cStx $dStx
            @[expose] def circuit : CircuitIR.Circuit := $circStx
            @[expose] def nGuess : Nat := $kStx
            theorem valid : circuit.check sys = true := by decide
            @[expose] def solution : From2NextLongsReconstructor $wStx $aStx $bStx $cStx $dStx nGuess :=
              XoroshiroModel.mkXoroshiroSolution $wStx $aStx $bStx $cStx $dStx
                (by omega) (by omega) (by omega) circuit valid
          end
        end $nsIdent
      )
    else
      `(
        namespace $nsIdent
          def sys : CircuitIR.LinearCarrySystem :=
            CircuitSynth.xoroshiroSystem $wStx $aStx $bStx $cStx $dStx
          def circuit : CircuitIR.Circuit := $circStx
          def nGuess : Nat := $kStx
          theorem valid : circuit.check sys = true := by decide
          def solution : From2NextLongsReconstructor $wStx $aStx $bStx $cStx $dStx nGuess :=
            XoroshiroModel.mkXoroshiroSolution $wStx $aStx $bStx $cStx $dStx
              (by omega) (by omega) (by omega) circuit valid
        end $nsIdent
      )

  elabCommand cmd

@[command_elab xoroshiroFromMaskCmd]
def elabXoroshiroFromMask : CommandElab
  | `(xoroshiro_from_mask $id ($w, $a, $b, $c, $d) $hex) =>
    elabOneXoroshiro id.getId w.getNat a.getNat b.getNat c.getNat d.getNat hex.getString
  | _ => throwUnsupportedSyntax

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
