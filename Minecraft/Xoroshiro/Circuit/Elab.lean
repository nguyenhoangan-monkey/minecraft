module

public import Minecraft.Xoroshiro.Circuit.IR
public import Minecraft.Xoroshiro.Circuit.Synth
public import Minecraft.Xoroshiro.Circuit.Model

open CircuitIR CircuitSynth

namespace CircuitElab

public section

@[expose] def fromMask (hex : String) :
    Except String (Σ k, From2NextLongsReconstructor 64 49 21 28 17 k) := do
  let gs ← parseXoroshiroMask 64 hex
  let sys := xoroshiroSystem 64 49 21 28 17
  let circ ← match synthesizeCircuit sys gs with
    | .ok c => .ok c
    | .error err => .error (toString err)
  if h : circ.check sys = true then
    .ok ⟨circ.guesses.length,
      XoroshiroModel.mkXoroshiroSolution 64 49 21 28 17
        (by decide) (by decide) (by decide) circ h⟩
  else
    .error "synthesized circuit failed self-check"

end

end CircuitElab
