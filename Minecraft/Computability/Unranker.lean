module

public import Minecraft.Computability.Anticheat
public import Minecraft.Computability.CircuitIR

variable {State Obs : Type}

public structure VerifiedUnranker (f : State → Obs) {k : Nat} (witness : State → BitVec k)
    (N : Nat) where
  valid         : Obs → BitVec k → Prop
  unrank        : Obs → Fin N → BitVec k
  witness_valid : ∀ s : State, valid (f s) (witness s)
  unrank_surj   : ∀ (out : Obs) (w : BitVec k),
                    valid out w → ∃ g : Fin N, unrank out g = w

/--
Characterization of what we mean by "cost". Very useful for later proofs that
invokes CSlib's cost constraints for RNG.

A decoder of search size  N belongs to ast if there is a verified circuit
circ with k guessed bits.
-/
@[expose] public def ast (sys : ArxGf2System) {f : State → Obs}
    (model : prngToBitReconstructor sys f) : perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (circ : Circuit) (h : circ.check sys = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (model.mkReconstructor circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

@[expose] public def PrunedCircuitIRFast (sys : ArxGf2System) {f : State → Obs}
    (model : prngToBitReconstructor sys f) (UFast : UnrankerClass Obs) :
    perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (k : Nat) (circ : Circuit) (h : circ.check sys = true)
      (hk : circ.guesses.length = k)
      (unrank : Obs → Fin N → BitVec k),
      UFast N k unrank ∧
      decode = fun out g =>
        (hk ▸ model.mkReconstructor circ h).reconstruct out (unrank out g)

variable {sys : ArxGf2System} {f : State → Obs}

public theorem haveToGuessXTimes_of_checkedCircuit (model : prngToBitReconstructor sys f)
    (circ : Circuit) (h : circ.check sys = true) :
    HaveToGuessXTimes f (ast sys model) (2 ^ circ.guesses.length) := by
  let sol := model.mkReconstructor circ h
  exact ⟨{
    reconstruct := fun y g => sol.reconstruct y (BitVec.ofFin g)
    witness     := fun x => (sol.witness x).toFin
    complete    := fun x => sol.complete x
    complexity  := ⟨circ, h, rfl, rfl⟩
  }, trivial⟩

public theorem ast_to_pruned (model : prngToBitReconstructor sys f) {UFast : UnrankerClass Obs}
    (hraw : AllowsRawUnrank UFast) {N : Nat} :
    HaveToGuessXTimes f (ast sys model) N →
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N := by
  have hsub : ∀ {N decode}, ast sys model N decode →
      PrunedCircuitIRFast sys model UFast N decode := by
    rintro _ _ ⟨circ, hcheck, hN, rfl⟩
    subst hN
    exact ⟨circ.guesses.length, circ, hcheck, rfl, fun _ => BitVec.ofFin, hraw _, rfl⟩
  rintro ⟨rec, -⟩
  exact ⟨{ rec with complexity := hsub rec.complexity }, trivial⟩

public theorem haveToGuessXTimes_of_verifiedUnranker (model : prngToBitReconstructor sys f)
    {UFast : UnrankerClass Obs} {N k : Nat}
    (circ : Circuit) (h : circ.check sys = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker f (hk ▸ model.mkReconstructor circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N :=
  let sol := hk ▸ model.mkReconstructor circ h
  have hex s := U.unrank_surj _ _ (U.witness_valid s)
  ⟨{
    reconstruct := fun out g => sol.reconstruct out (U.unrank out g)
    witness     := fun s => (hex s).choose
    complete    := fun s => by rw [(hex s).choose_spec]; exact sol.complete s
    complexity  := ⟨k, circ, h, hk, U.unrank, hfast, rfl⟩
  }, trivial⟩
