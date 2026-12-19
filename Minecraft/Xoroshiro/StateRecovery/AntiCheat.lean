module

public import Minecraft.Xoroshiro.StateRecovery.Statements

public abbrev ConcreteUFast (maxGates : Nat) : UnrankerClass :=
  Recovery.ConcreteUFast TwoOutputs maxGates

public theorem concreteCostClass (maxGates : Nat) :
    ConcreteCostClass (ConcreteUFast maxGates) maxGates :=
  Recovery.concreteCostClass TwoOutputs maxGates

public theorem exists_concreteCostClass (maxGates : Nat) :
    ∃ UFast : UnrankerClass, ConcreteCostClass UFast maxGates :=
  Recovery.exists_concreteCostClass TwoOutputs maxGates
