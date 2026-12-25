# Prover Notes: concreteUFast_to_gf2Fast

The target is the library theorem `concreteUFast_gf2Fast` (Minecraft/Computability/Unranker.lean)
at `Obs := u64` with the `RawBits u64 64` instance. All its arguments are implicit and get
inferred from the hypothesis `h : ConcreteUFast u64 maxGates N k f`. So the proof is
`intro h; exact concreteUFast_gf2Fast h`. Nothing is left open.
