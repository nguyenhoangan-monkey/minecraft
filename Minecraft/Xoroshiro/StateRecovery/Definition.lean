module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.FinEnum
public import Cslib.Crypto.Primitives.PRG.Basic

public import Minecraft.Reference
public import Minecraft.Reconstructor
public import Minecraft.Recovery.Distinguisher

public abbrev SeedPair  := u64 × u64
public abbrev TwoOutputs := u64 × u64
public abbrev ThreeOutputs := u64 × u64 × u64
public abbrev FourOutputs := u64 × u64 × u64 × u64

-- A 2-input to 2-output map is bijective, so every output pair has an input.
-- A third output guessed with no knowledge of the RNG is right with probability 1/2^64.
-- An efficient 2^40 search is right with probability 1/2^40, which does not separate
-- 2^39 from 2^40 - 1. A fourth output resolves that to one case, probability 1/2^64.


public def next64DoubleThenOne (s : SeedPair) : ThreeOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    return (out1, out2, out3)
  ).run' s

public def next64DoubleThenTwo (s : SeedPair) : FourOutputs :=
  (do
    let out1 ← next64
    let out2 ← next64
    let out3 ← next64
    let out4 ← next64
    return (out1, out2, out3, out4)
  ).run' s

public abbrev firstTwoOfThree (o : ThreeOutputs) : TwoOutputs := (o.1, o.2.1)
public abbrev firstTwoOfFour (o : FourOutputs) : TwoOutputs := (o.1, o.2.1)

public theorem next64Triple_proj (s : SeedPair) :
    firstTwoOfThree (next64DoubleThenOne s) = From2NextLongs s := by rfl

public theorem next64Quadruple_proj (s : SeedPair) :
    firstTwoOfFour (next64DoubleThenTwo s) = From2NextLongs s := by rfl


-- Civilian hypothesis: seed recovery in strictly fewer than 2^40 guesses.
public abbrev DecoderXoro :=
  perGuessCostClass SeedPair TwoOutputs


open Cslib.Crypto.PRG
open scoped NNReal

/-! The distinguisher reduction is generator-independent and lives in
`Minecraft.Recovery.Distinguisher`; these are its xoroshiro instances. -/

public abbrev SingleShotAdmissible
    {Out : Type*}
    (Fast : DecoderXoro)
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs) : Adversary Out → Prop :=
  Recovery.SingleShotAdmissible Fast G proj2

public abbrev ProjectsTo {Out : Type*} (G : Generator SeedPair Out) (proj2 : Out → TwoOutputs) (f : SeedPair → TwoOutputs) : Prop :=
  Recovery.ProjectsTo G proj2 f

public noncomputable abbrev advantageGap (Out : Type*) [Fintype Out] (N : Nat) : ℝ :=
  Recovery.advantageGap SeedPair Out N

public theorem notSecure_of_guessBound
    {Out : Type*} [Fintype Out] [Nonempty Out]
    (From2NextLongs : SeedPair → TwoOutputs)
    (Fast : DecoderXoro)
    (G : Generator SeedPair Out)
    (proj2 : Out → TwoOutputs)
    (N : Nat) [NeZero N]
    (hproj : ProjectsTo G proj2 From2NextLongs)
    (hguess : HaveToGuessXTimes From2NextLongs Fast N)
    (ε : ℝ≥0)
    (hε : (ε : ℝ) < advantageGap Out N) :
    ¬ G.Secure (SingleShotAdmissible Fast G proj2) ε :=
  Recovery.notSecure_of_guessBound From2NextLongs Fast G proj2 N hproj hguess ε hε


lemma fintypeCard_u64 : Fintype.card u64 = 2 ^ 64 := by
  rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]

public theorem card_In2 : Fintype.card SeedPair = 2 ^ 128 := by
  simp only [SeedPair, Fintype.card_prod, fintypeCard_u64]; norm_num

public theorem card_Out3 : Fintype.card ThreeOutputs = 2 ^ 192 := by
  simp only [ThreeOutputs, Fintype.card_prod, fintypeCard_u64]; norm_num

public theorem card_Out4 : Fintype.card FourOutputs = 2 ^ 256 := by
  simp only [FourOutputs, Fintype.card_prod, fintypeCard_u64]; norm_num

public abbrev next64TripleGen : Generator SeedPair ThreeOutputs := ⟨next64DoubleThenOne⟩
public abbrev next64QuadrupleGen : Generator SeedPair FourOutputs := ⟨next64DoubleThenTwo⟩
