# Findings: concreteUFast_to_gf2Fast

- [PROVED-IN-LIBRARY] The target is the public theorem `concreteUFast_gf2Fast` (Minecraft/Computability/Unranker.lean:769) instantiated at `Obs := u64`; a `#check` probe confirmed the exact target type is inhabited by `fun maxGates N k f => @concreteUFast_gf2Fast u64 _ _ maxGates N k f`. `#print axioms` shows only propext, Classical.choice, Quot.sound. Proof: `fun _ _ _ _ h => concreteUFast_gf2Fast h`.
