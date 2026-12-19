module

public import Minecraft.Recovery.CostClass
public import Minecraft.Xoroshiro.Circuit.IR

/-!
# Decoders built from verified ARX / GF(2) circuits

Given any `ArxGf2System` together with a `prngToBitReconstructor` tying it to a map
`f : State → Obs`, a checked `Circuit` is a correct decoder for `f`. This file packages
such decoders as per-guess cost classes and proves the generic ways of turning them into
a `HaveToGuessXTimes` bound. Nothing here depends on which generator `f` describes.
-/

namespace Recovery

variable {State Obs : Type}

/--
A certified unranker: `valid` is a filter on `k`-bit guess vectors that never rejects
the true witness, and `unrank` enumerates every vector passing the filter using only
`N` guess indices. When `N < 2 ^ k` the filter has pruned the search.
-/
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

A decoder of search size `N` belongs to `ast` if there is a verified circuit
`circ` with `k` guessed bits, read raw from the guess index.
-/
@[expose] public def ast (sys : ArxGf2System) {f : State → Obs}
    (model : prngToBitReconstructor sys f) : perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (circ : Circuit) (h : circ.check sys = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (model.mkReconstructor circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

/--
Like `ast`, but the guess index first passes through an unranker admitted by `UFast`,
so a pruned search over `N < 2 ^ k` indices still feeds a `k`-bit circuit.
-/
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

/-- A checked circuit with `k` guesses recovers the state in `2 ^ k` raw guesses. -/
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

/--
Raw unranking is the trivial pruning, so as long as `UFast` admits it every `ast`
bound is also a `PrunedCircuitIRFast UFast` bound.
-/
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

/--
A certified unranker for the witness of a checked circuit recovers the state in `N`
guesses: the true witness passes the filter, so some index unranks to it, and the
circuit then reconstructs the state from that witness.
-/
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

end Recovery
