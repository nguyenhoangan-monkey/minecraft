module

-- Inversion of `f : In → Out` over an arbitrary guess space `Guess`
public structure Reconstructor {In Out : Type} (f : In → Out) (Guess : Type) where
  reconstruct : Out → Guess → In
  witness     : In → Guess
  complete    : ∀ x : In, reconstruct (f x) (witness x) = x

-- Fixed `k`-bit guessing space (`2^k` candidates)
public abbrev BitReconstructor {In Out : Type} (f : In → Out) (k : Nat) :=
  Reconstructor f (BitVec k)

-- 0-guess reconstructor for an invertible function
@[expose] public def Reconstructor.ofEquiv {In Out : Type}
    (f : In → Out) (fInv : Out → In) (h : ∀ x, fInv (f x) = x) :
    BitReconstructor f 0 where
  reconstruct y _ := fInv y
  witness _       := 0#0
  complete x      := h x

-- Sequential composition: invert `g ∘ f` by inverting `g` then `f`
@[expose] public def Reconstructor.comp {A B C G₁ G₂ : Type} {f : A → B} {g : B → C}
    (r₁ : Reconstructor f G₁) (r₂ : Reconstructor g G₂) :
    Reconstructor (g ∘ f) (G₂ × G₁) where
  reconstruct c := fun (g₂, g₁) => r₁.reconstruct (r₂.reconstruct c g₂) g₁
  witness a     := (r₂.witness (f a), r₁.witness a)
  complete a    := by simp [Function.comp, r₂.complete, r₁.complete]

-- Re-index guesses (e.g., pack `BitVec k₁ × BitVec k₂` into `BitVec (k₁ + k₂)`)
@[expose] public def Reconstructor.mapGuess {In Out G₁ G₂ : Type} {f : In → Out}
    (r : Reconstructor f G₁) (toG : G₁ → G₂) (ofG : G₂ → G₁)
    (h : ∀ g, ofG (toG g) = g) : Reconstructor f G₂ where
  reconstruct y g := r.reconstruct y (ofG g)
  witness x       := toG (r.witness x)
  complete x      := by simp [h, r.complete]

-- Transport across an invertible input step (e.g., stepping Xoroshiro backward/forward)
@[expose] public def Reconstructor.precompEquiv {In₁ In₂ Out G : Type} {f : In₂ → Out}
    (e : In₁ → In₂) (eInv : In₂ → In₁) (h : ∀ x, eInv (e x) = x)
    (r : Reconstructor f G) : Reconstructor (f ∘ e) G where
  reconstruct y g := eInv (r.reconstruct y g)
  witness x       := r.witness (e x)
  complete x      := by simp [Function.comp, r.complete, h]

-- Transport across an invertible output encoding
@[expose] public def Reconstructor.postcompEquiv {In Out₁ Out₂ G : Type} {f : In → Out₁}
    (e : Out₁ → Out₂) (eInv : Out₂ → Out₁) (h : ∀ y, eInv (e y) = y)
    (r : Reconstructor f G) : Reconstructor (e ∘ f) G where
  reconstruct y g := r.reconstruct (eInv y) g
  witness x       := r.witness x
  complete x      := by simp [Function.comp, h, r.complete]

-- Move an unobserved second output component into the guess space
@[expose] public def Reconstructor.forgetSnd {In Out₁ Out₂ G : Type} {f : In → Out₁ × Out₂}
    (r : Reconstructor f G) : Reconstructor (Prod.fst ∘ f) (Out₂ × G) where
  reconstruct y₁ := fun (y₂, g) => r.reconstruct (y₁, y₂) g
  witness x      := ((f x).2, r.witness x)
  complete x     := by simp [Function.comp, r.complete]

public theorem unpack_append {k₂ k₁ : Nat} (g₂ : BitVec k₂) (g₁ : BitVec k₁) :
    (BitVec.extractLsb' k₁ k₂ (g₂ ++ g₁), BitVec.extractLsb' 0 k₁ (g₂ ++ g₁)) = (g₂, g₁) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    have hge : ¬ (k₁ + i < k₁) := by omega
    simp [hge, Nat.add_sub_cancel_left]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_append, hi]


-- Pack a pair of bitvector guesses into a single `BitVec (k₂ + k₁)`
@[expose] public def BitReconstructor.packPair {In Out : Type} {f : In → Out} {k₂ k₁ : Nat}
    (r : Reconstructor f (BitVec k₂ × BitVec k₁)) : BitReconstructor f (k₂ + k₁) :=
  r.mapGuess
    (fun (g₂, g₁) => g₂ ++ g₁)
    (fun g => (BitVec.extractLsb' k₁ k₂ g, BitVec.extractLsb' 0 k₁ g))
    (fun (g₂, g₁) => unpack_append g₂ g₁)

-- Compose two `BitReconstructor`s directly into `BitReconstructor (g ∘ f) (k₂ + k₁)`
@[expose] public def BitReconstructor.comp {A B C : Type} {f : A → B} {g : B → C} {k₁ k₂ : Nat}
    (r₁ : BitReconstructor f k₁) (r₂ : BitReconstructor g k₂) :
    BitReconstructor (g ∘ f) (k₂ + k₁) :=
  BitReconstructor.packPair (Reconstructor.comp r₁ r₂)

-- Forget a `BitVec w₂` output component, adding `w₂` guess bits
@[expose] public def BitReconstructor.forgetSnd {In Out₁ : Type} {w₂ k : Nat}
    {f : In → Out₁ × BitVec w₂} (r : BitReconstructor f k) :
    BitReconstructor (Prod.fst ∘ f) (w₂ + k) :=
  BitReconstructor.packPair (Reconstructor.forgetSnd r)

-- Rewrite the guess bit-width along a `Nat` equality
@[expose] public def BitReconstructor.castGuess {In Out : Type} {f : In → Out} {k₁ k₂ : Nat}
    (h : k₁ = k₂) (r : BitReconstructor f k₁) : BitReconstructor f k₂ :=
  h ▸ r

-- Enumerate all preimages of `y` under `f`
@[expose] public def BitReconstructor.solveAll {In Out : Type} [DecidableEq Out]
    {f : In → Out} {k : Nat} (r : BitReconstructor f k) (y : Out) : List In :=
  (List.finRange (2 ^ k)).filterMap fun i =>
    let x := r.reconstruct y (BitVec.ofFin i)
    if f x = y then some x else none

public theorem BitReconstructor.mem_solveAll_iff {In Out : Type} [DecidableEq Out]
    {f : In → Out} {k : Nat} (r : BitReconstructor f k) (y : Out) (x : In) :
    x ∈ r.solveAll y ↔ f x = y := by
  unfold solveAll
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    dsimp only at hi
    split at hi
    · cases hi
      assumption
    · cases hi
  · intro hfx
    refine ⟨(r.witness x).toFin, List.mem_finRange _, ?_⟩
    have hrec : r.reconstruct y (BitVec.ofFin (r.witness x).toFin) = x := by
      rw [BitVec.ofFin_toFin, ← hfx, r.complete]
    dsimp only
    rw [hrec, ite_eq_left hfx]

-- Enumerate all preimages of `y` that also satisfy an extra filter `p` (e.g. a 3rd output check)
@[expose] public def BitReconstructor.solveWithCheck {In Out : Type} [DecidableEq Out]
    {f : In → Out} {k : Nat} (r : BitReconstructor f k) (p : In → Bool) (y : Out) : List In :=
  (List.finRange (2 ^ k)).filterMap fun i =>
    let x := r.reconstruct y (BitVec.ofFin i)
    if f x = y ∧ p x = true then some x else none

public theorem BitReconstructor.mem_solveWithCheck_iff {In Out : Type} [DecidableEq Out]
    {f : In → Out} {k : Nat} (r : BitReconstructor f k) (p : In → Bool) (y : Out) (x : In) :
    x ∈ r.solveWithCheck p y ↔ f x = y ∧ p x = true := by
  unfold solveWithCheck
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    dsimp only at hi
    split at hi
    · cases hi
      assumption
    · cases hi
  · rintro ⟨hfx, hpx⟩
    refine ⟨(r.witness x).toFin, List.mem_finRange _, ?_⟩
    have hrec : r.reconstruct y (BitVec.ofFin (r.witness x).toFin) = x := by
      rw [BitVec.ofFin_toFin, ← hfx, r.complete]
    dsimp only
    rw [hrec, ite_eq_left ⟨hfx, hpx⟩]
