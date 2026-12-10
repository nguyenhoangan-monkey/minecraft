module

public inductive Reg | l | h | a | s | b | ω | L | H | A | S | B | Ω
deriving Repr, DecidableEq

@[expose] public def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 8 :=
  BitVec.cons b7 (BitVec.cons b6 (BitVec.cons b5 (BitVec.cons b4
  (BitVec.cons b3 (BitVec.cons b2 (BitVec.cons b1 (BitVec.cons b0 0#0)))))))

@[expose] public def guessSpec : List (Reg × Nat) := [
    (.l, 51), (.l, 19), (.h, 47), (.h, 36), (.h, 33), (.h, 1), (.L, 50), (.L, 40),
    (.L, 39), (.L, 33), (.L, 32), (.L, 15), (.H, 60), (.H, 58), (.H, 45), (.H, 43),
    (.H, 41), (.H, 18), (.H, 16), (.H, 12), (.H, 0), (.a, 46), (.a, 29), (.a, 14),
    (.a, 12), (.s, 63), (.s, 50), (.s, 49), (.s, 47), (.s, 35), (.s, 31), (.s, 14),
    (.s, 0), (.A, 32), (.A, 14), (.S, 48), (.S, 18), (.B, 49), (.B, 31), (.B, 14)
]
public abbrev nGuess : Nat := guessSpec.length

set_option maxRecDepth 100000 --- fucking stupid
public structure Stage0State where
  l₅₁ : Bool
  l₁₉ : Bool
  h₄₇ : Bool
  h₃₆ : Bool
  h₃₃ : Bool
  h₁ : Bool
  L₅₀ : Bool
  L₄₀ : Bool
  L₃₉ : Bool
  L₃₃ : Bool
  L₃₂ : Bool
  L₁₅ : Bool
  H₆₀ : Bool
  H₅₈ : Bool
  H₄₅ : Bool
  H₄₃ : Bool
  H₄₁ : Bool
  H₁₈ : Bool
  H₁₆ : Bool
  H₁₂ : Bool
  H₀ : Bool
  a₁₄ : Bool
  s₆₃ : Bool
  s₃₅ : Bool
  s₀ : Bool
  A₃₂ : Bool
  A₁₄ : Bool
  S₄₈ : Bool
  S₁₈ : Bool
  B₄₉ : Bool
  B₃₁ : Bool
  B₁₄ : Bool
  H₂₈ : Bool
  l₃₆ : Bool
  l₃₀ : Bool
  l₀ : Bool
  h₃₀ : Bool
  h₀ : Bool
  H₁₁ : Bool
  l₄₇ : Bool
  L₃₆ : Bool
  H₃₉ : Bool
  S₆₂ : Bool
  S₃₃ : Bool
  H₃₃ : Bool
  S₁₅ : Bool
  H₁₅ : Bool
  h₅₁ : Bool
  H₅₉ : Bool
  l₁ : Bool
  H₂₉ : Bool
  s₁ : Bool
  a₁ : Bool
  l₂ : Bool
  L₅₁ : Bool
  l₃ : Bool
  L₅₂ : Bool
  b₃ : Bool
  l₃₁ : Bool
  h₃₁ : Bool
  s₃₂ : Bool
  l₃₂ : Bool
  h₃₂ : Bool
  L₁₇ : Bool
  a₃₂ : Bool
  b₃₂ : Bool
  l₄₈ : Bool
  h₄₈ : Bool
  b₄₈ : Bool
  l₄₉ : Bool
  h₄₉ : Bool
  a₄₉ : Bool
  H₁₄ : Bool
  H₅₇ : Bool
deriving Repr, DecidableEq

@[expose] public def reconstructStage0
    (ω Ω g : Nat → Bool) : Stage0State :=
  have l₅₁ := g 0
  have l₁₉ := g 1
  have h₄₇ := g 2
  have h₃₆ := g 3
  have h₃₃ := g 4
  have h₁ := g 5
  have L₅₀ := g 6
  have L₄₀ := g 7
  have L₃₉ := g 8
  have L₃₃ := g 9
  have L₃₂ := g 10
  have L₁₅ := g 11
  have H₆₀ := g 12
  have H₅₈ := g 13
  have H₄₅ := g 14
  have H₄₃ := g 15
  have H₄₁ := g 16
  have H₁₈ := g 17
  have H₁₆ := g 18
  have H₁₂ := g 19
  have H₀ := g 20
  have a₄₆ := g 21
  have a₂₉ := g 22
  have a₁₄ := g 23
  have a₁₂ := g 24
  have s₆₃ := g 25
  have s₅₀ := g 26
  have s₄₉ := g 27
  have s₄₇ := g 28
  have s₃₅ := g 29
  have s₃₁ := g 30
  have s₁₄ := g 31
  have s₀ := g 32
  have A₃₂ := g 33
  have A₁₄ := g 34
  have S₄₈ := g 35
  have S₁₈ := g 36
  have B₄₉ := g 37
  have B₃₁ := g 38
  have B₁₄ := g 39
  have H₂₈ := s₀
  have l₃₆ := h₃₆ ^^ H₀
  have l₃₀ := L₁₅ ^^ H₄₃
  have l₀ := s₄₇ ^^ ω 0
  have h₃₀ := l₃₀ ^^ H₅₈
  have h₀ := l₀ ^^ s₀
  have H₁₁ := a₄₆ ^^ s₄₇
  have l₄₇ := h₄₇ ^^ H₁₁
  have s₃₀ := H₅₈ ^^ a₂₉
  have s₁₅ := H₄₃ ^^ a₁₄
  have s₁₃ := H₄₁ ^^ a₁₂
  have L₃₆ := l₅₁ ^^ H₄₃ ^^ H₀
  have H₃₉ := l₄₇ ^^ L₃₂ ^^ H₆₀
  have b₄₆ := l₄₇ ^^ s₃₀ ^^ ω 47
  have b₂₉ := l₃₀ ^^ s₁₃ ^^ ω 30
  have S₆₂ := L₁₅ ^^ B₁₄ ^^ Ω 15
  have S₃₃ := L₅₀ ^^ B₄₉ ^^ Ω 50
  have H₃₃ := L₃₃ ^^ A₃₂ ^^ S₃₃
  have S₁₅ := L₃₂ ^^ B₃₁ ^^ Ω 32
  have H₁₅ := L₁₅ ^^ A₁₄ ^^ S₁₅
  have h₅₁ := l₅₁ ^^ H₁₅
  have a₀ := l₀ && h₀
  have a₃₀ := (a₂₉ && l₃₀) || (h₃₀ && (a₂₉ ^^ l₃₀))
  have H₅₉ := a₃₀ ^^ s₃₁
  have a₄₇ := (a₄₆ && l₄₇) || (h₄₇ && (a₄₆ ^^ l₄₇))
  have s₄₈ := H₁₂ ^^ a₄₇
  have b₀ := s₄₇ && l₀
  have l₁ := s₄₈ ^^ b₀ ^^ ω 1
  have H₂₉ := l₁ ^^ h₁
  have s₁ := H₂₉ ^^ a₀
  have a₁ := (a₀ && l₁) || (h₁ && (a₀ ^^ l₁))
  have b₁ := (b₀ && s₄₈) || (l₁ && (b₀ ^^ s₄₈))
  have l₂ := s₄₉ ^^ b₁ ^^ ω 2
  have L₅₁ := l₂ ^^ H₅₈ ^^ H₁₅
  have b₂ := (b₁ && s₄₉) || (l₂ && (b₁ ^^ s₄₉))
  have l₃ := s₅₀ ^^ b₂ ^^ ω 3
  have L₅₂ := l₃ ^^ H₅₉ ^^ H₁₆
  have b₃ := (b₂ && s₅₀) || (l₃ && (b₂ ^^ s₅₀))
  have b₃₀ := (b₂₉ && s₁₃) || (l₃₀ && (b₂₉ ^^ s₁₃))
  have l₃₁ := s₁₄ ^^ b₃₀ ^^ ω 31
  have h₃₁ := l₃₁ ^^ H₅₉
  have a₃₁ := (a₃₀ && l₃₁) || (h₃₁ && (a₃₀ ^^ l₃₁))
  have s₃₂ := H₆₀ ^^ a₃₁
  have b₃₁ := (b₃₀ && s₁₄) || (l₃₁ && (b₃₀ ^^ s₁₄))
  have l₃₂ := s₁₅ ^^ b₃₁ ^^ ω 32
  have h₃₂ := l₃₂ ^^ H₆₀
  have L₁₇ := l₃₂ ^^ H₄₅
  have a₃₂ := (a₃₁ && l₃₂) || (h₃₂ && (a₃₁ ^^ l₃₂))
  have b₃₂ := (b₃₁ && s₁₅) || (l₃₂ && (b₃₁ ^^ s₁₅))
  have b₄₇ := (b₄₆ && s₃₀) || (l₄₇ && (b₄₆ ^^ s₃₀))
  have l₄₈ := s₃₁ ^^ b₄₇ ^^ ω 48
  have h₄₈ := l₄₈ ^^ H₁₂
  have a₄₈ := (a₄₇ && l₄₈) || (h₄₈ && (a₄₇ ^^ l₄₈))
  have H₁₃ := a₄₈ ^^ s₄₉
  have b₄₈ := (b₄₇ && s₃₁) || (l₄₈ && (b₄₇ ^^ s₃₁))
  have l₄₉ := s₃₂ ^^ b₄₈ ^^ ω 49
  have h₄₉ := l₄₉ ^^ H₁₃
  have a₄₉ := (a₄₈ && l₄₉) || (h₄₉ && (a₄₈ ^^ l₄₉))
  have H₁₄ := a₄₉ ^^ s₅₀
  have H₅₇ := l₁ ^^ L₅₀ ^^ H₁₄
  {
    l₅₁ := l₅₁, l₁₉ := l₁₉, h₄₇ := h₄₇, h₃₆ := h₃₆, h₃₃ := h₃₃, h₁ := h₁,
    L₅₀ := L₅₀, L₄₀ := L₄₀, L₃₉ := L₃₉, L₃₃ := L₃₃, L₃₂ := L₃₂, L₁₅ := L₁₅,
    H₆₀ := H₆₀, H₅₈ := H₅₈, H₄₅ := H₄₅, H₄₃ := H₄₃, H₄₁ := H₄₁, H₁₈ := H₁₈,
    H₁₆ := H₁₆, H₁₂ := H₁₂, H₀ := H₀, a₁₄ := a₁₄, s₆₃ := s₆₃, s₃₅ := s₃₅,
    s₀ := s₀, A₃₂ := A₃₂, A₁₄ := A₁₄, S₄₈ := S₄₈, S₁₈ := S₁₈, B₄₉ := B₄₉,
    B₃₁ := B₃₁, B₁₄ := B₁₄, H₂₈ := H₂₈, l₃₆ := l₃₆, l₃₀ := l₃₀, l₀ := l₀,
    h₃₀ := h₃₀, h₀ := h₀, H₁₁ := H₁₁, l₄₇ := l₄₇, L₃₆ := L₃₆, H₃₉ := H₃₉,
    S₆₂ := S₆₂, S₃₃ := S₃₃, H₃₃ := H₃₃, S₁₅ := S₁₅, H₁₅ := H₁₅, h₅₁ := h₅₁,
    H₅₉ := H₅₉, l₁ := l₁, H₂₉ := H₂₉, s₁ := s₁, a₁ := a₁, l₂ := l₂,
    L₅₁ := L₅₁, l₃ := l₃, L₅₂ := L₅₂, b₃ := b₃, l₃₁ := l₃₁, h₃₁ := h₃₁,
    s₃₂ := s₃₂, l₃₂ := l₃₂, h₃₂ := h₃₂, L₁₇ := L₁₇, a₃₂ := a₃₂, b₃₂ := b₃₂,
    l₄₈ := l₄₈, h₄₈ := h₄₈, b₄₈ := b₄₈, l₄₉ := l₄₉, h₄₉ := h₄₉, a₄₉ := a₄₉,
    H₁₄ := H₁₄, H₅₇ := H₅₇
  }

public structure Stage1State where
  l₅₁ : Bool
  l₁₉ : Bool
  h₄₇ : Bool
  h₃₆ : Bool
  h₃₃ : Bool
  h₁ : Bool
  L₅₀ : Bool
  L₄₀ : Bool
  L₃₉ : Bool
  L₃₂ : Bool
  H₆₀ : Bool
  H₅₈ : Bool
  H₄₅ : Bool
  H₄₁ : Bool
  H₁₈ : Bool
  H₁₂ : Bool
  H₀ : Bool
  S₄₈ : Bool
  S₁₈ : Bool
  B₄₉ : Bool
  H₂₈ : Bool
  l₃₆ : Bool
  l₃₀ : Bool
  l₀ : Bool
  h₃₀ : Bool
  h₀ : Bool
  H₁₁ : Bool
  l₄₇ : Bool
  L₃₆ : Bool
  H₃₉ : Bool
  S₆₂ : Bool
  S₃₃ : Bool
  H₃₃ : Bool
  h₅₁ : Bool
  H₅₉ : Bool
  l₁ : Bool
  H₂₉ : Bool
  l₂ : Bool
  L₅₁ : Bool
  l₃ : Bool
  L₅₂ : Bool
  l₃₁ : Bool
  h₃₁ : Bool
  l₃₂ : Bool
  h₃₂ : Bool
  l₄₈ : Bool
  h₄₈ : Bool
  l₄₉ : Bool
  h₄₉ : Bool
  H₁₄ : Bool
  H₅₇ : Bool
  A₃₃ : Bool
  S₆₃ : Bool
  l₁₅ : Bool
  h₁₅ : Bool
  S₄₇ : Bool
  l₃₃ : Bool
  H₆₁ : Bool
  l₅₀ : Bool
  h₅₀ : Bool
  H₄₀ : Bool
  l₄ : Bool
  l₅ : Bool
  h₅ : Bool
  L₅₄ : Bool
  H₆₂ : Bool
  L₃₄ : Bool
  l₅₂ : Bool
  h₅₂ : Bool
  b₅₂ : Bool
  A₀ : Bool
  L₁ : Bool
  l₁₆ : Bool
  h₁₆ : Bool
  l₃₄ : Bool
  h₃₄ : Bool
  H₆₃ : Bool
  l₁₇ : Bool
  h₁₇ : Bool
  l₁₈ : Bool
  H₃₀ : Bool
  h₂ : Bool
  L₂ : Bool
  a₂ : Bool
  b₁₉ : Bool
  b₃₄ : Bool
  B₂ : Bool
  B₁₇ : Bool
  B₃₃ : Bool
  S₁₇ : Bool
  l₆ : Bool
  L₅₃ : Bool
  b₆ : Bool
  A₁₇ : Bool
  L₁₈ : Bool
  H₄₆ : Bool
  h₁₈ : Bool
  s₁₈ : Bool
  l₃₅ : Bool
  h₃₅ : Bool
  S₁ : Bool
  H₁ : Bool
  L₃₇ : Bool
  a₁₈ : Bool
  a₃₅ : Bool
  s₃₆ : Bool
  l₅₃ : Bool
  h₅₃ : Bool
  a₃₆ : Bool
  s₃₇ : Bool
  a₅₃ : Bool
deriving Repr, DecidableEq

@[expose] public def reconstructStage1
    (ω Ω : Nat → Bool) (st : Stage0State) : Stage1State :=
  have b₄₉ := (st.b₄₈ && st.s₃₂) || (st.l₄₉ && (st.b₄₈ ^^ st.s₃₂))
  have A₁₅ := (st.A₁₄ && st.L₁₅) || (st.H₁₅ && (st.A₁₄ ^^ st.L₁₅))
  have A₃₃ := (st.A₃₂ && st.L₃₃) || (st.H₃₃ && (st.A₃₂ ^^ st.L₃₃))
  have B₁₅ := (st.B₁₄ && st.S₆₂) || (st.L₁₅ && (st.B₁₄ ^^ st.S₆₂))
  have B₃₂ := (st.B₃₁ && st.S₁₅) || (st.L₃₂ && (st.B₃₁ ^^ st.S₁₅))
  have S₁₆ := st.L₃₃ ^^ B₃₂ ^^ Ω 33
  have L₁₆ := st.H₁₆ ^^ A₁₅ ^^ S₁₆
  have H₄₄ := st.l₃₁ ^^ L₁₆
  have S₆₃ := L₁₆ ^^ B₁₅ ^^ Ω 16
  have A₁₆ := (A₁₅ && L₁₆) || (st.H₁₆ && (A₁₅ ^^ L₁₆))
  have B₁₆ := (B₁₅ && S₆₃) || (L₁₆ && (B₁₅ ^^ S₆₃))
  have S₀ := st.L₁₇ ^^ B₁₆ ^^ Ω 17
  have L₀ := st.H₀ ^^ S₀
  have l₁₅ := L₀ ^^ st.H₂₈
  have h₁₅ := l₁₅ ^^ st.H₄₃
  have S₄₇ := L₀ ^^ Ω 0
  have a₁₅ := (st.a₁₄ && l₁₅) || (h₁₅ && (st.a₁₄ ^^ l₁₅))
  have s₁₆ := H₄₄ ^^ a₁₅
  have l₃₃ := s₁₆ ^^ st.b₃₂ ^^ ω 33
  have H₆₁ := l₃₃ ^^ st.h₃₃
  have s₃₃ := H₆₁ ^^ st.a₃₂
  have l₅₀ := s₃₃ ^^ b₄₉ ^^ ω 50
  have h₅₀ := l₅₀ ^^ st.H₁₄
  have H₄₀ := st.l₄₈ ^^ st.L₃₃ ^^ H₆₁
  have a₃₃ := (st.a₃₂ && l₃₃) || (st.h₃₃ && (st.a₃₂ ^^ l₃₃))
  have a₅₀ := (st.a₄₉ && l₅₀) || (h₅₀ && (st.a₄₉ ^^ l₅₀))
  have l₄ := st.H₁₅ ^^ a₅₀ ^^ st.b₃ ^^ ω 4
  have s₅₁ := l₄ ^^ st.b₃ ^^ ω 4
  have a₅₁ := (a₅₀ && st.l₅₁) || (st.h₅₁ && (a₅₀ ^^ st.l₅₁))
  have s₅₂ := st.H₁₆ ^^ a₅₁
  have b₄ := (st.b₃ && s₅₁) || (l₄ && (st.b₃ ^^ s₅₁))
  have l₅ := s₅₂ ^^ b₄ ^^ ω 5
  have h₅ := l₅ ^^ st.H₃₃
  have L₅₄ := l₅ ^^ H₆₁ ^^ st.H₁₈
  have b₅ := (b₄ && s₅₂) || (l₅ && (b₄ ^^ s₅₂))
  have b₃₃ := (st.b₃₂ && s₁₆) || (l₃₃ && (st.b₃₂ ^^ s₁₆))
  have b₅₀ := (b₄₉ && s₃₃) || (l₅₀ && (b₄₉ ^^ s₃₃))
  have s₃₄ := st.l₅₁ ^^ b₅₀ ^^ ω 51
  have H₆₂ := a₃₃ ^^ s₃₄
  have L₃₄ := st.l₄₉ ^^ H₆₂ ^^ st.H₄₁
  have b₅₁ := (b₅₀ && s₃₄) || (st.l₅₁ && (b₅₀ ^^ s₃₄))
  have l₅₂ := st.s₃₅ ^^ b₅₁ ^^ ω 52
  have h₅₂ := l₅₂ ^^ st.H₁₆
  have a₅₂ := (a₅₁ && l₅₂) || (h₅₂ && (a₅₁ ^^ l₅₂))
  have b₅₂ := (b₅₁ && st.s₃₅) || (l₅₂ && (b₅₁ ^^ st.s₃₅))
  have A₀ := L₀ && st.H₀
  have B₀ := S₄₇ && L₀
  have L₁ := st.S₄₈ ^^ B₀ ^^ Ω 1
  have l₁₆ := L₁ ^^ st.H₂₉
  have h₁₆ := l₁₆ ^^ H₄₄
  have b₁₅ := l₁₆ ^^ st.s₆₃ ^^ ω 16
  have a₁₆ := (a₁₅ && l₁₆) || (h₁₆ && (a₁₅ ^^ l₁₆))
  have s₁₇ := st.H₄₅ ^^ a₁₆
  have l₃₄ := s₁₇ ^^ b₃₃ ^^ ω 34
  have h₃₄ := l₃₄ ^^ H₆₂
  have a₃₄ := (a₃₃ && l₃₄) || (h₃₄ && (a₃₃ ^^ l₃₄))
  have H₆₃ := a₃₄ ^^ st.s₃₅
  have b₁₆ := (b₁₅ && st.s₆₃) || (l₁₆ && (b₁₅ ^^ st.s₆₃))
  have l₁₇ := st.s₀ ^^ b₁₆ ^^ ω 17
  have h₁₇ := l₁₇ ^^ st.H₄₅
  have a₁₇ := (a₁₆ && l₁₇) || (h₁₇ && (a₁₆ ^^ l₁₇))
  have b₁₇ := (b₁₆ && st.s₀) || (l₁₇ && (b₁₆ ^^ st.s₀))
  have l₁₈ := st.s₁ ^^ b₁₇ ^^ ω 18
  have b₁₈ := (b₁₇ && st.s₁) || (l₁₈ && (b₁₇ ^^ st.s₁))
  have s₂ := st.l₁₉ ^^ b₁₈ ^^ ω 19
  have H₃₀ := st.a₁ ^^ s₂
  have h₂ := st.l₂ ^^ H₃₀
  have L₂ := l₁₇ ^^ H₃₀
  have a₂ := (st.a₁ && st.l₂) || (h₂ && (st.a₁ ^^ st.l₂))
  have b₁₉ := (b₁₈ && s₂) || (st.l₁₉ && (b₁₈ ^^ s₂))
  have b₃₄ := (b₃₃ && s₁₇) || (l₃₄ && (b₃₃ ^^ s₁₇))
  have B₁ := (B₀ && st.S₄₈) || (L₁ && (B₀ ^^ st.S₄₈))
  have S₄₉ := L₂ ^^ B₁ ^^ Ω 2
  have B₂ := (B₁ && S₄₉) || (L₂ && (B₁ ^^ S₄₉))
  have B₁₇ := (B₁₆ && S₀) || (st.L₁₇ && (B₁₆ ^^ S₀))
  have B₃₃ := (B₃₂ && S₁₆) || (st.L₃₃ && (B₃₂ ^^ S₁₆))
  have S₁₇ := L₃₄ ^^ B₃₃ ^^ Ω 34
  have H₁₇ := st.L₁₇ ^^ A₁₆ ^^ S₁₇
  have s₅₃ := H₁₇ ^^ a₅₂
  have l₆ := s₅₃ ^^ b₅ ^^ ω 6
  have L₅₃ := st.l₃₂ ^^ l₄ ^^ st.h₃₂ ^^ H₁₇
  have b₆ := (b₅ && s₅₃) || (l₆ && (b₅ ^^ s₅₃))
  have A₁₇ := (A₁₆ && st.L₁₇) || (H₁₇ && (A₁₆ ^^ st.L₁₇))
  have L₁₈ := st.H₁₈ ^^ A₁₇ ^^ st.S₁₈
  have H₄₆ := l₃₃ ^^ L₁₈
  have h₁₈ := l₁₈ ^^ H₄₆
  have s₁₈ := H₄₆ ^^ a₁₇
  have l₃₅ := s₁₈ ^^ b₃₄ ^^ ω 35
  have h₃₅ := l₃₅ ^^ H₆₃
  have S₁ := L₁₈ ^^ B₁₇ ^^ Ω 18
  have H₁ := L₁ ^^ A₀ ^^ S₁
  have L₃₇ := l₅₂ ^^ H₄₄ ^^ H₁
  have a₁₈ := (a₁₇ && l₁₈) || (h₁₈ && (a₁₇ ^^ l₁₈))
  have a₃₅ := (a₃₄ && l₃₅) || (h₃₅ && (a₃₄ ^^ l₃₅))
  have s₃₆ := st.H₀ ^^ a₃₅
  have l₅₃ := s₃₆ ^^ b₅₂ ^^ ω 53
  have h₅₃ := l₅₃ ^^ H₁₇
  have a₃₆ := (a₃₅ && st.l₃₆) || (st.h₃₆ && (a₃₅ ^^ st.l₃₆))
  have s₃₇ := H₁ ^^ a₃₆
  have a₅₃ := (a₅₂ && l₅₃) || (h₅₃ && (a₅₂ ^^ l₅₃))
  {
    l₅₁ := st.l₅₁, l₁₉ := st.l₁₉, h₄₇ := st.h₄₇, h₃₆ := st.h₃₆, h₃₃ := st.h₃₃, h₁ := st.h₁,
    L₅₀ := st.L₅₀, L₄₀ := st.L₄₀, L₃₉ := st.L₃₉, L₃₂ := st.L₃₂, H₆₀ := st.H₆₀, H₅₈ := st.H₅₈,
    H₄₅ := st.H₄₅, H₄₁ := st.H₄₁, H₁₈ := st.H₁₈, H₁₂ := st.H₁₂, H₀ := st.H₀, S₄₈ := st.S₄₈,
    S₁₈ := st.S₁₈, B₄₉ := st.B₄₉, H₂₈ := st.H₂₈, l₃₆ := st.l₃₆, l₃₀ := st.l₃₀, l₀ := st.l₀,
    h₃₀ := st.h₃₀, h₀ := st.h₀, H₁₁ := st.H₁₁, l₄₇ := st.l₄₇, L₃₆ := st.L₃₆, H₃₉ := st.H₃₉,
    S₆₂ := st.S₆₂, S₃₃ := st.S₃₃, H₃₃ := st.H₃₃, h₅₁ := st.h₅₁, H₅₉ := st.H₅₉, l₁ := st.l₁,
    H₂₉ := st.H₂₉, l₂ := st.l₂, L₅₁ := st.L₅₁, l₃ := st.l₃, L₅₂ := st.L₅₂, l₃₁ := st.l₃₁,
    h₃₁ := st.h₃₁, l₃₂ := st.l₃₂, h₃₂ := st.h₃₂, l₄₈ := st.l₄₈, h₄₈ := st.h₄₈, l₄₉ := st.l₄₉,
    h₄₉ := st.h₄₉, H₁₄ := st.H₁₄, H₅₇ := st.H₅₇, A₃₃ := A₃₃, S₆₃ := S₆₃, l₁₅ := l₁₅,
    h₁₅ := h₁₅, S₄₇ := S₄₇, l₃₃ := l₃₃, H₆₁ := H₆₁, l₅₀ := l₅₀, h₅₀ := h₅₀,
    H₄₀ := H₄₀, l₄ := l₄, l₅ := l₅, h₅ := h₅, L₅₄ := L₅₄, H₆₂ := H₆₂,
    L₃₄ := L₃₄, l₅₂ := l₅₂, h₅₂ := h₅₂, b₅₂ := b₅₂, A₀ := A₀, L₁ := L₁,
    l₁₆ := l₁₆, h₁₆ := h₁₆, l₃₄ := l₃₄, h₃₄ := h₃₄, H₆₃ := H₆₃, l₁₇ := l₁₇,
    h₁₇ := h₁₇, l₁₈ := l₁₈, H₃₀ := H₃₀, h₂ := h₂, L₂ := L₂, a₂ := a₂,
    b₁₉ := b₁₉, b₃₄ := b₃₄, B₂ := B₂, B₁₇ := B₁₇, B₃₃ := B₃₃, S₁₇ := S₁₇,
    l₆ := l₆, L₅₃ := L₅₃, b₆ := b₆, A₁₇ := A₁₇, L₁₈ := L₁₈, H₄₆ := H₄₆,
    h₁₈ := h₁₈, s₁₈ := s₁₈, l₃₅ := l₃₅, h₃₅ := h₃₅, S₁ := S₁, H₁ := H₁,
    L₃₇ := L₃₇, a₁₈ := a₁₈, a₃₅ := a₃₅, s₃₆ := s₃₆, l₅₃ := l₅₃, h₅₃ := h₅₃,
    a₃₆ := a₃₆, s₃₇ := s₃₇, a₅₃ := a₅₃
  }

public structure Stage2State where
  l₅₁ : Bool
  l₁₉ : Bool
  h₄₇ : Bool
  h₃₆ : Bool
  h₃₃ : Bool
  h₁ : Bool
  L₅₀ : Bool
  L₄₀ : Bool
  L₃₉ : Bool
  L₃₂ : Bool
  H₆₀ : Bool
  H₅₈ : Bool
  H₄₁ : Bool
  H₁₈ : Bool
  H₁₂ : Bool
  H₀ : Bool
  S₄₈ : Bool
  H₂₈ : Bool
  l₃₆ : Bool
  l₃₀ : Bool
  l₀ : Bool
  h₃₀ : Bool
  h₀ : Bool
  H₁₁ : Bool
  l₄₇ : Bool
  S₆₂ : Bool
  H₃₃ : Bool
  h₅₁ : Bool
  H₅₉ : Bool
  l₁ : Bool
  H₂₉ : Bool
  l₂ : Bool
  L₅₁ : Bool
  l₃ : Bool
  L₅₂ : Bool
  l₃₁ : Bool
  h₃₁ : Bool
  l₃₂ : Bool
  h₃₂ : Bool
  l₄₈ : Bool
  h₄₈ : Bool
  l₄₉ : Bool
  h₄₉ : Bool
  H₁₄ : Bool
  H₅₇ : Bool
  S₆₃ : Bool
  l₁₅ : Bool
  h₁₅ : Bool
  S₄₇ : Bool
  l₃₃ : Bool
  H₆₁ : Bool
  l₅₀ : Bool
  h₅₀ : Bool
  H₄₀ : Bool
  l₄ : Bool
  l₅ : Bool
  h₅ : Bool
  L₅₄ : Bool
  H₆₂ : Bool
  l₅₂ : Bool
  h₅₂ : Bool
  l₁₆ : Bool
  h₁₆ : Bool
  l₃₄ : Bool
  h₃₄ : Bool
  H₆₃ : Bool
  l₁₇ : Bool
  h₁₇ : Bool
  l₁₈ : Bool
  H₃₀ : Bool
  h₂ : Bool
  B₂ : Bool
  l₆ : Bool
  L₅₃ : Bool
  H₄₆ : Bool
  h₁₈ : Bool
  l₃₅ : Bool
  h₃₅ : Bool
  H₁ : Bool
  a₃₅ : Bool
  s₃₆ : Bool
  l₅₃ : Bool
  h₅₃ : Bool
  l₇ : Bool
  H₄₇ : Bool
  h₁₉ : Bool
  b₃₆ : Bool
  l₅₄ : Bool
  H₃ : Bool
  h₅₄ : Bool
  b₅₄ : Bool
  H₂ : Bool
  A₂ : Bool
  B₁₉ : Bool
  h₂₀ : Bool
  L₃₅ : Bool
  H₄₂ : Bool
  l₈ : Bool
  L₅₅ : Bool
  A₁₉ : Bool
  S₂₀ : Bool
  S₂₁ : Bool
  S₂₂ : Bool
  S₂₃ : Bool
  B₄₀ : Bool
  H₃₄ : Bool
  h₆ : Bool
  H₃₅ : Bool
  h₇ : Bool
  H₃₆ : Bool
  h₈ : Bool
  H₃₇ : Bool
  H₃₈ : Bool
  A₃₈ : Bool
  S₃₉ : Bool
  A₃₉ : Bool
  S₄₀ : Bool
  B₅₅ : Bool
  L₅₆ : Bool
  H₂₀ : Bool
  L₂₀ : Bool
  H₄₈ : Bool
  l₂₀ : Bool
  L₅ : Bool
  s₂₀ : Bool
  l₃₇ : Bool
  h₃₇ : Bool
  S₃ : Bool
  L₃ : Bool
  H₃₁ : Bool
  h₃ : Bool
  S₅₀ : Bool
  a₃ : Bool
  a₂₀ : Bool
  a₃₇ : Bool
  s₃₈ : Bool
  l₅₅ : Bool
  h₅₅ : Bool
  H₄ : Bool
  a₅₅ : Bool
  l₉ : Bool
  h₉ : Bool
  b₉ : Bool
  b₂₀ : Bool
deriving Repr, DecidableEq

@[expose] public def reconstructStage2
    (ω Ω : Nat → Bool) (st : Stage1State) : Stage2State :=
  have l₇ := st.H₁₈ ^^ st.a₅₃ ^^ st.b₆ ^^ ω 7
  have s₅₄ := st.l₃₃ ^^ st.l₅ ^^ st.h₃₃ ^^ st.L₅₄ ^^ st.a₅₃
  have b₇ := (st.b₆ && s₅₄) || (l₇ && (st.b₆ ^^ s₅₄))
  have b₃₅ := (st.b₃₄ && st.s₁₈) || (st.l₃₅ && (st.b₃₄ ^^ st.s₁₈))
  have s₁₉ := st.l₃₆ ^^ b₃₅ ^^ ω 36
  have H₄₇ := st.a₁₈ ^^ s₁₉
  have h₁₉ := st.l₁₉ ^^ H₄₇
  have L₁₉ := st.l₃₄ ^^ H₄₇
  have a₁₉ := (st.a₁₈ && st.l₁₉) || (h₁₉ && (st.a₁₈ ^^ st.l₁₉))
  have b₃₆ := (b₃₅ && s₁₉) || (st.l₃₆ && (b₃₅ ^^ s₁₉))
  have b₅₃ := (st.b₅₂ && st.s₃₆) || (st.l₅₃ && (st.b₅₂ ^^ st.s₃₆))
  have l₅₄ := st.s₃₇ ^^ b₅₃ ^^ ω 54
  have H₃ := l₅₄ ^^ st.L₃₉ ^^ st.H₄₆
  have h₅₄ := l₅₄ ^^ st.H₁₈
  have a₅₄ := (st.a₅₃ && l₅₄) || (h₅₄ && (st.a₅₃ ^^ l₅₄))
  have b₅₄ := (b₅₃ && st.s₃₇) || (l₅₄ && (b₅₃ ^^ st.s₃₇))
  have A₁ := (st.A₀ && st.L₁) || (st.H₁ && (st.A₀ ^^ st.L₁))
  have A₁₈ := (st.A₁₇ && st.L₁₈) || (st.H₁₈ && (st.A₁₇ ^^ st.L₁₈))
  have B₁₈ := (st.B₁₇ && st.S₁) || (st.L₁₈ && (st.B₁₇ ^^ st.S₁))
  have S₂ := L₁₉ ^^ B₁₈ ^^ Ω 19
  have H₂ := st.L₂ ^^ A₁ ^^ S₂
  have L₃₈ := st.l₅₃ ^^ st.H₄₅ ^^ H₂
  have A₂ := (A₁ && st.L₂) || (H₂ && (A₁ ^^ st.L₂))
  have B₁₉ := (B₁₈ && S₂) || (L₁₉ && (B₁₈ ^^ S₂))
  have h₂₀ := l₅₄ ^^ st.l₃₅ ^^ st.h₁₈ ^^ st.L₃₉ ^^ st.a₂ ^^ st.b₁₉ ^^ ω 20 ^^ A₂ ^^ B₁₉ ^^ Ω 20
  have B₃₄ := (st.B₃₃ && st.S₁₇) || (st.L₃₄ && (st.B₃₃ ^^ st.S₁₇))
  have L₃₅ := l₅₄ ^^ h₅₄ ^^ st.L₁₈ ^^ st.A₁₇ ^^ B₃₄ ^^ Ω 35
  have H₄₂ := st.l₅₀ ^^ L₃₅ ^^ st.H₆₃
  have B₃₅ := (B₃₄ && st.S₁₈) || (L₃₅ && (B₃₄ ^^ st.S₁₈))
  have S₁₉ := st.L₃₆ ^^ B₃₅ ^^ Ω 36
  have H₁₉ := L₁₉ ^^ A₁₈ ^^ S₁₉
  have s₅₅ := H₁₉ ^^ a₅₄
  have l₈ := s₅₅ ^^ b₇ ^^ ω 8
  have L₅₅ := st.l₃₄ ^^ st.l₆ ^^ st.h₃₄ ^^ H₁₉
  have b₈ := (b₇ && s₅₅) || (l₈ && (b₇ ^^ s₅₅))
  have A₁₉ := (A₁₈ && L₁₉) || (H₁₉ && (A₁₈ ^^ L₁₉))
  have B₃₆ := (B₃₅ && S₁₉) || (st.L₃₆ && (B₃₅ ^^ S₁₉))
  have S₂₀ := st.L₃₇ ^^ B₃₆ ^^ Ω 37
  have B₃₇ := (B₃₆ && S₂₀) || (st.L₃₇ && (B₃₆ ^^ S₂₀))
  have S₂₁ := L₃₈ ^^ B₃₇ ^^ Ω 38
  have B₃₈ := (B₃₇ && S₂₁) || (L₃₈ && (B₃₇ ^^ S₂₁))
  have S₂₂ := st.L₃₉ ^^ B₃₈ ^^ Ω 39
  have B₃₉ := (B₃₈ && S₂₂) || (st.L₃₉ && (B₃₈ ^^ S₂₂))
  have S₂₃ := st.L₄₀ ^^ B₃₉ ^^ Ω 40
  have B₄₀ := (B₃₉ && S₂₃) || (st.L₄₀ && (B₃₉ ^^ S₂₃))
  have B₅₀ := (st.B₄₉ && st.S₃₃) || (st.L₅₀ && (st.B₄₉ ^^ st.S₃₃))
  have S₃₄ := st.L₅₁ ^^ B₅₀ ^^ Ω 51
  have H₃₄ := st.L₃₄ ^^ st.A₃₃ ^^ S₃₄
  have h₆ := st.l₆ ^^ H₃₄
  have A₃₄ := (st.A₃₃ && st.L₃₄) || (H₃₄ && (st.A₃₃ ^^ st.L₃₄))
  have B₅₁ := (B₅₀ && S₃₄) || (st.L₅₁ && (B₅₀ ^^ S₃₄))
  have S₃₅ := st.L₅₂ ^^ B₅₁ ^^ Ω 52
  have H₃₅ := L₃₅ ^^ A₃₄ ^^ S₃₅
  have h₇ := l₇ ^^ H₃₅
  have A₃₅ := (A₃₄ && L₃₅) || (H₃₅ && (A₃₄ ^^ L₃₅))
  have B₅₂ := (B₅₁ && S₃₅) || (st.L₅₂ && (B₅₁ ^^ S₃₅))
  have S₃₆ := st.L₅₃ ^^ B₅₂ ^^ Ω 53
  have H₃₆ := st.L₃₆ ^^ A₃₅ ^^ S₃₆
  have h₈ := l₈ ^^ H₃₆
  have A₃₆ := (A₃₅ && st.L₃₆) || (H₃₆ && (A₃₅ ^^ st.L₃₆))
  have B₅₃ := (B₅₂ && S₃₆) || (st.L₅₃ && (B₅₂ ^^ S₃₆))
  have S₃₇ := st.L₅₄ ^^ B₅₃ ^^ Ω 54
  have H₃₇ := st.L₃₇ ^^ A₃₆ ^^ S₃₇
  have A₃₇ := (A₃₆ && st.L₃₇) || (H₃₇ && (A₃₆ ^^ st.L₃₇))
  have B₅₄ := (B₅₃ && S₃₇) || (st.L₅₄ && (B₅₃ ^^ S₃₇))
  have S₃₈ := L₅₅ ^^ B₅₄ ^^ Ω 55
  have H₃₈ := L₃₈ ^^ A₃₇ ^^ S₃₈
  have A₃₈ := (A₃₇ && L₃₈) || (H₃₈ && (A₃₇ ^^ L₃₈))
  have S₃₉ := st.L₃₉ ^^ st.H₃₉ ^^ A₃₈
  have A₃₉ := (A₃₈ && st.L₃₉) || (st.H₃₉ && (A₃₈ ^^ st.L₃₉))
  have S₄₀ := st.L₄₀ ^^ st.H₄₀ ^^ A₃₉
  have B₅₅ := (B₅₄ && S₃₈) || (L₅₅ && (B₅₄ ^^ S₃₈))
  have L₅₆ := S₃₉ ^^ B₅₅ ^^ Ω 56
  have H₂₀ := l₇ ^^ L₅₆ ^^ st.H₆₃
  have L₂₀ := H₂₀ ^^ A₁₉ ^^ S₂₀
  have H₄₈ := st.l₃₅ ^^ L₂₀
  have l₂₀ := h₂₀ ^^ H₄₈
  have L₅ := l₂₀ ^^ st.H₃₃
  have s₂₀ := H₄₈ ^^ a₁₉
  have l₃₇ := s₂₀ ^^ b₃₆ ^^ ω 37
  have h₃₇ := l₃₇ ^^ st.H₁
  have s₃ := l₂₀ ^^ st.b₁₉ ^^ ω 20
  have S₃ := L₂₀ ^^ B₁₉ ^^ Ω 20
  have L₃ := H₃ ^^ A₂ ^^ S₃
  have H₃₁ := st.l₁₈ ^^ L₃
  have h₃ := st.l₃ ^^ H₃₁
  have S₅₀ := H₃ ^^ A₂ ^^ S₃ ^^ st.B₂ ^^ Ω 3
  have a₃ := (st.a₂ && st.l₃) || (h₃ && (st.a₂ ^^ st.l₃))
  have a₂₀ := (a₁₉ && l₂₀) || (h₂₀ && (a₁₉ ^^ l₂₀))
  have a₃₇ := (st.a₃₆ && l₃₇) || (h₃₇ && (st.a₃₆ ^^ l₃₇))
  have s₃₈ := H₂ ^^ a₃₇
  have l₅₅ := s₃₈ ^^ b₅₄ ^^ ω 55
  have h₅₅ := l₅₅ ^^ H₁₉
  have H₄ := l₅₅ ^^ st.L₄₀ ^^ H₄₇
  have a₅₅ := (a₅₄ && l₅₅) || (h₅₅ && (a₅₄ ^^ l₅₅))
  have s₅₆ := H₂₀ ^^ a₅₅
  have l₉ := s₅₆ ^^ b₈ ^^ ω 9
  have h₉ := l₉ ^^ H₃₇
  have b₉ := (b₈ && s₅₆) || (l₉ && (b₈ ^^ s₅₆))
  have b₂₀ := (st.b₁₉ && s₃) || (l₂₀ && (st.b₁₉ ^^ s₃))
  {
    l₅₁ := st.l₅₁, l₁₉ := st.l₁₉, h₄₇ := st.h₄₇, h₃₆ := st.h₃₆, h₃₃ := st.h₃₃, h₁ := st.h₁,
    L₅₀ := st.L₅₀, L₄₀ := st.L₄₀, L₃₉ := st.L₃₉, L₃₂ := st.L₃₂, H₆₀ := st.H₆₀, H₅₈ := st.H₅₈,
    H₄₁ := st.H₄₁, H₁₈ := st.H₁₈, H₁₂ := st.H₁₂, H₀ := st.H₀, S₄₈ := st.S₄₈, H₂₈ := st.H₂₈,
    l₃₆ := st.l₃₆, l₃₀ := st.l₃₀, l₀ := st.l₀, h₃₀ := st.h₃₀, h₀ := st.h₀, H₁₁ := st.H₁₁,
    l₄₇ := st.l₄₇, S₆₂ := st.S₆₂, H₃₃ := st.H₃₃, h₅₁ := st.h₅₁, H₅₉ := st.H₅₉, l₁ := st.l₁,
    H₂₉ := st.H₂₉, l₂ := st.l₂, L₅₁ := st.L₅₁, l₃ := st.l₃, L₅₂ := st.L₅₂, l₃₁ := st.l₃₁,
    h₃₁ := st.h₃₁, l₃₂ := st.l₃₂, h₃₂ := st.h₃₂, l₄₈ := st.l₄₈, h₄₈ := st.h₄₈, l₄₉ := st.l₄₉,
    h₄₉ := st.h₄₉, H₁₄ := st.H₁₄, H₅₇ := st.H₅₇, S₆₃ := st.S₆₃, l₁₅ := st.l₁₅, h₁₅ := st.h₁₅,
    S₄₇ := st.S₄₇, l₃₃ := st.l₃₃, H₆₁ := st.H₆₁, l₅₀ := st.l₅₀, h₅₀ := st.h₅₀, H₄₀ := st.H₄₀,
    l₄ := st.l₄, l₅ := st.l₅, h₅ := st.h₅, L₅₄ := st.L₅₄, H₆₂ := st.H₆₂, l₅₂ := st.l₅₂,
    h₅₂ := st.h₅₂, l₁₆ := st.l₁₆, h₁₆ := st.h₁₆, l₃₄ := st.l₃₄, h₃₄ := st.h₃₄, H₆₃ := st.H₆₃,
    l₁₇ := st.l₁₇, h₁₇ := st.h₁₇, l₁₈ := st.l₁₈, H₃₀ := st.H₃₀, h₂ := st.h₂, B₂ := st.B₂,
    l₆ := st.l₆, L₅₃ := st.L₅₃, H₄₆ := st.H₄₆, h₁₈ := st.h₁₈, l₃₅ := st.l₃₅, h₃₅ := st.h₃₅,
    H₁ := st.H₁, a₃₅ := st.a₃₅, s₃₆ := st.s₃₆, l₅₃ := st.l₅₃, h₅₃ := st.h₅₃, l₇ := l₇,
    H₄₇ := H₄₇, h₁₉ := h₁₉, b₃₆ := b₃₆, l₅₄ := l₅₄, H₃ := H₃, h₅₄ := h₅₄,
    b₅₄ := b₅₄, H₂ := H₂, A₂ := A₂, B₁₉ := B₁₉, h₂₀ := h₂₀, L₃₅ := L₃₅,
    H₄₂ := H₄₂, l₈ := l₈, L₅₅ := L₅₅, A₁₉ := A₁₉, S₂₀ := S₂₀, S₂₁ := S₂₁,
    S₂₂ := S₂₂, S₂₃ := S₂₃, B₄₀ := B₄₀, H₃₄ := H₃₄, h₆ := h₆, H₃₅ := H₃₅,
    h₇ := h₇, H₃₆ := H₃₆, h₈ := h₈, H₃₇ := H₃₇, H₃₈ := H₃₈, A₃₈ := A₃₈,
    S₃₉ := S₃₉, A₃₉ := A₃₉, S₄₀ := S₄₀, B₅₅ := B₅₅, L₅₆ := L₅₆, H₂₀ := H₂₀,
    L₂₀ := L₂₀, H₄₈ := H₄₈, l₂₀ := l₂₀, L₅ := L₅, s₂₀ := s₂₀, l₃₇ := l₃₇,
    h₃₇ := h₃₇, S₃ := S₃, L₃ := L₃, H₃₁ := H₃₁, h₃ := h₃, S₅₀ := S₅₀,
    a₃ := a₃, a₂₀ := a₂₀, a₃₇ := a₃₇, s₃₈ := s₃₈, l₅₅ := l₅₅, h₅₅ := h₅₅,
    H₄ := H₄, a₅₅ := a₅₅, l₉ := l₉, h₉ := h₉, b₉ := b₉, b₂₀ := b₂₀
  }

public structure Stage3State where
  l₅₁ : Bool
  l₁₉ : Bool
  h₄₇ : Bool
  h₃₆ : Bool
  h₃₃ : Bool
  h₁ : Bool
  L₅₀ : Bool
  L₄₀ : Bool
  H₆₀ : Bool
  H₅₈ : Bool
  H₁₈ : Bool
  H₁₂ : Bool
  S₄₈ : Bool
  l₃₆ : Bool
  l₃₀ : Bool
  l₀ : Bool
  h₃₀ : Bool
  h₀ : Bool
  H₁₁ : Bool
  l₄₇ : Bool
  S₆₂ : Bool
  H₃₃ : Bool
  h₅₁ : Bool
  H₅₉ : Bool
  l₁ : Bool
  l₂ : Bool
  L₅₁ : Bool
  l₃ : Bool
  L₅₂ : Bool
  l₃₁ : Bool
  h₃₁ : Bool
  l₃₂ : Bool
  h₃₂ : Bool
  l₄₈ : Bool
  h₄₈ : Bool
  l₄₉ : Bool
  h₄₉ : Bool
  H₅₇ : Bool
  S₆₃ : Bool
  l₁₅ : Bool
  h₁₅ : Bool
  S₄₇ : Bool
  l₃₃ : Bool
  H₆₁ : Bool
  l₅₀ : Bool
  h₅₀ : Bool
  H₄₀ : Bool
  l₄ : Bool
  l₅ : Bool
  h₅ : Bool
  L₅₄ : Bool
  H₆₂ : Bool
  l₅₂ : Bool
  h₅₂ : Bool
  l₁₆ : Bool
  h₁₆ : Bool
  l₃₄ : Bool
  h₃₄ : Bool
  H₆₃ : Bool
  l₁₇ : Bool
  h₁₇ : Bool
  l₁₈ : Bool
  H₃₀ : Bool
  h₂ : Bool
  l₆ : Bool
  L₅₃ : Bool
  h₁₈ : Bool
  l₃₅ : Bool
  h₃₅ : Bool
  H₁ : Bool
  a₃₅ : Bool
  s₃₆ : Bool
  l₅₃ : Bool
  h₅₃ : Bool
  l₇ : Bool
  H₄₇ : Bool
  h₁₉ : Bool
  l₅₄ : Bool
  H₃ : Bool
  h₅₄ : Bool
  H₂ : Bool
  h₂₀ : Bool
  L₃₅ : Bool
  H₄₂ : Bool
  l₈ : Bool
  L₅₅ : Bool
  S₂₃ : Bool
  B₄₀ : Bool
  h₆ : Bool
  h₇ : Bool
  H₃₆ : Bool
  h₈ : Bool
  H₃₇ : Bool
  L₅₆ : Bool
  H₂₀ : Bool
  H₄₈ : Bool
  l₂₀ : Bool
  L₅ : Bool
  l₃₇ : Bool
  h₃₇ : Bool
  H₃₁ : Bool
  h₃ : Bool
  l₅₅ : Bool
  h₅₅ : Bool
  H₄ : Bool
  l₉ : Bool
  h₉ : Bool
  h₂₁ : Bool
  L₅₇ : Bool
  l₂₁ : Bool
  L₆ : Bool
  l₃₈ : Bool
  h₃₈ : Bool
  H₃₂ : Bool
  h₄ : Bool
  S₅₁ : Bool
  l₅₆ : Bool
  h₅₆ : Bool
  a₅₆ : Bool
  l₁₀ : Bool
  h₁₀ : Bool
  a₁₀ : Bool
  s₁₁ : Bool
  b₁₀ : Bool
  l₂₂ : Bool
  L₇ : Bool
  l₂₃ : Bool
  L₈ : Bool
  l₂₄ : Bool
  l₂₅ : Bool
  l₂₆ : Bool
  l₂₇ : Bool
  L₁₂ : Bool
  l₂₈ : Bool
  L₁₃ : Bool
  b₂₈ : Bool
  b₃₈ : Bool
  b₅₆ : Bool
  A₄ : Bool
  A₂₁ : Bool
  S₅₂ : Bool
  S₅₃ : Bool
  S₅₄ : Bool
  S₅₅ : Bool
  S₅₆ : Bool
  S₅₇ : Bool
  A₅₆ : Bool
  A₅₇ : Bool
  L₅₈ : Bool
  H₂₂ : Bool
  L₂₂ : Bool
  H₅₀ : Bool
  h₂₂ : Bool
  s₂₂ : Bool
  l₃₉ : Bool
  A₄₉ : Bool
  h₃₉ : Bool
  a₂₂ : Bool
  a₃₉ : Bool
  s₄₀ : Bool
deriving Repr, DecidableEq

@[expose] public def reconstructStage3
    (ω Ω : Nat → Bool) (st : Stage2State) : Stage3State :=
  have b₃₇ := (st.b₃₆ && st.s₂₀) || (st.l₃₇ && (st.b₃₆ ^^ st.s₂₀))
  have b₅₅ := (st.b₅₄ && st.s₃₈) || (st.l₅₅ && (st.b₅₄ ^^ st.s₃₈))
  have A₃ := (st.A₂ && st.L₃) || (st.H₃ && (st.A₂ ^^ st.L₃))
  have A₂₀ := (st.A₁₉ && st.L₂₀) || (st.H₂₀ && (st.A₁₉ ^^ st.L₂₀))
  have B₃ := (st.B₂ && st.S₅₀) || (st.L₃ && (st.B₂ ^^ st.S₅₀))
  have B₂₀ := (st.B₁₉ && st.S₃) || (st.L₂₀ && (st.B₁₉ ^^ st.S₃))
  have h₂₁ := st.l₃₆ ^^ st.l₁₉ ^^ st.H₂₈ ^^ st.H₄ ^^ st.a₃ ^^ st.b₂₀ ^^ ω 21 ^^ A₃ ^^ B₂₀ ^^ Ω 21
  have B₅₆ := (st.B₅₅ && st.S₃₉) || (st.L₅₆ && (st.B₅₅ ^^ st.S₃₉))
  have L₅₇ := st.S₄₀ ^^ B₅₆ ^^ Ω 57
  have H₂₁ := st.l₈ ^^ L₅₇ ^^ st.H₀
  have L₂₁ := H₂₁ ^^ A₂₀ ^^ st.S₂₁
  have H₄₉ := st.l₃₆ ^^ L₂₁ ^^ st.H₂₈
  have l₂₁ := h₂₁ ^^ H₄₉
  have L₆ := l₂₁ ^^ st.H₃₄
  have s₂₁ := H₄₉ ^^ st.a₂₀
  have l₃₈ := s₂₁ ^^ b₃₇ ^^ ω 38
  have h₃₈ := l₃₈ ^^ st.H₂
  have s₄ := l₂₁ ^^ st.b₂₀ ^^ ω 21
  have H₃₂ := st.a₃ ^^ s₄
  have h₄ := st.l₄ ^^ H₃₂
  have L₄ := st.l₁₉ ^^ H₃₂
  have S₅₁ := L₄ ^^ B₃ ^^ Ω 4
  have a₄ := (st.a₃ && st.l₄) || (h₄ && (st.a₃ ^^ st.l₄))
  have s₅ := st.H₃₃ ^^ a₄
  have a₅ := (a₄ && st.l₅) || (st.h₅ && (a₄ ^^ st.l₅))
  have s₆ := st.H₃₄ ^^ a₅
  have a₆ := (a₅ && st.l₆) || (st.h₆ && (a₅ ^^ st.l₆))
  have s₇ := st.H₃₅ ^^ a₆
  have a₇ := (a₆ && st.l₇) || (st.h₇ && (a₆ ^^ st.l₇))
  have s₈ := st.H₃₆ ^^ a₇
  have a₈ := (a₇ && st.l₈) || (st.h₈ && (a₇ ^^ st.l₈))
  have s₉ := st.H₃₇ ^^ a₈
  have a₉ := (a₈ && st.l₉) || (st.h₉ && (a₈ ^^ st.l₉))
  have s₁₀ := st.H₃₈ ^^ a₉
  have a₂₁ := (st.a₂₀ && l₂₁) || (h₂₁ && (st.a₂₀ ^^ l₂₁))
  have a₃₈ := (st.a₃₇ && l₃₈) || (h₃₈ && (st.a₃₇ ^^ l₃₈))
  have s₃₉ := st.H₃ ^^ a₃₈
  have l₅₆ := s₃₉ ^^ b₅₅ ^^ ω 56
  have h₅₆ := l₅₆ ^^ st.L₂₀ ^^ st.A₁₉ ^^ st.S₂₀
  have a₅₆ := (st.a₅₅ && l₅₆) || (h₅₆ && (st.a₅₅ ^^ l₅₆))
  have s₅₇ := L₂₁ ^^ a₅₆ ^^ A₂₀ ^^ st.S₂₁
  have l₁₀ := s₅₇ ^^ st.b₉ ^^ ω 10
  have h₁₀ := l₁₀ ^^ st.H₃₈
  have a₁₀ := (a₉ && l₁₀) || (h₁₀ && (a₉ ^^ l₁₀))
  have s₁₁ := st.l₄₇ ^^ st.L₃₂ ^^ st.H₆₀ ^^ a₁₀
  have b₁₀ := (st.b₉ && s₅₇) || (l₁₀ && (st.b₉ ^^ s₅₇))
  have b₂₁ := (st.b₂₀ && s₄) || (l₂₁ && (st.b₂₀ ^^ s₄))
  have l₂₂ := s₅ ^^ b₂₁ ^^ ω 22
  have L₇ := l₂₂ ^^ st.H₃₅
  have b₂₂ := (b₂₁ && s₅) || (l₂₂ && (b₂₁ ^^ s₅))
  have l₂₃ := s₆ ^^ b₂₂ ^^ ω 23
  have L₈ := l₂₃ ^^ st.H₃₆
  have b₂₃ := (b₂₂ && s₆) || (l₂₃ && (b₂₂ ^^ s₆))
  have l₂₄ := s₇ ^^ b₂₃ ^^ ω 24
  have L₉ := l₂₄ ^^ st.H₃₇
  have b₂₄ := (b₂₃ && s₇) || (l₂₄ && (b₂₃ ^^ s₇))
  have l₂₅ := s₈ ^^ b₂₄ ^^ ω 25
  have L₁₀ := l₂₅ ^^ st.H₃₈
  have b₂₅ := (b₂₄ && s₈) || (l₂₅ && (b₂₄ ^^ s₈))
  have l₂₆ := s₉ ^^ b₂₅ ^^ ω 26
  have L₁₁ := l₂₆ ^^ st.L₃₉ ^^ st.A₃₈ ^^ st.S₃₉
  have b₂₆ := (b₂₅ && s₉) || (l₂₆ && (b₂₅ ^^ s₉))
  have l₂₇ := s₁₀ ^^ b₂₆ ^^ ω 27
  have L₁₂ := l₂₇ ^^ st.L₄₀ ^^ st.A₃₉ ^^ st.S₄₀
  have b₂₇ := (b₂₆ && s₁₀) || (l₂₇ && (b₂₆ ^^ s₁₀))
  have l₂₈ := l₂₆ ^^ L₁₁ ^^ a₁₀ ^^ b₂₇ ^^ ω 28
  have L₁₃ := l₂₈ ^^ st.H₄₁
  have b₂₈ := (b₂₇ && s₁₁) || (l₂₈ && (b₂₇ ^^ s₁₁))
  have b₃₈ := (b₃₇ && s₂₁) || (l₃₈ && (b₃₇ ^^ s₂₁))
  have b₅₆ := (b₅₅ && s₃₉) || (l₅₆ && (b₅₅ ^^ s₃₉))
  have A₄ := (A₃ && L₄) || (st.H₄ && (A₃ ^^ L₄))
  have A₂₁ := (A₂₀ && L₂₁) || (H₂₁ && (A₂₀ ^^ L₂₁))
  have B₄ := (B₃ && S₅₁) || (L₄ && (B₃ ^^ S₅₁))
  have S₅₂ := st.l₂₀ ^^ st.H₃₃ ^^ B₄ ^^ Ω 5
  have B₅ := (B₄ && S₅₂) || (st.L₅ && (B₄ ^^ S₅₂))
  have S₅₃ := L₆ ^^ B₅ ^^ Ω 6
  have B₆ := (B₅ && S₅₃) || (L₆ && (B₅ ^^ S₅₃))
  have S₅₄ := L₇ ^^ B₆ ^^ Ω 7
  have B₇ := (B₆ && S₅₄) || (L₇ && (B₆ ^^ S₅₄))
  have S₅₅ := L₈ ^^ B₇ ^^ Ω 8
  have B₈ := (B₇ && S₅₅) || (L₈ && (B₇ ^^ S₅₅))
  have S₅₆ := L₉ ^^ B₈ ^^ Ω 9
  have B₉ := (B₈ && S₅₆) || (L₉ && (B₈ ^^ S₅₆))
  have S₅₇ := L₁₀ ^^ B₉ ^^ Ω 10
  have A₅₆ := st.l₁ ^^ L₅₇ ^^ st.L₅₀ ^^ st.H₁₄ ^^ S₅₇
  have A₅₇ := (A₅₆ && L₅₇) || (st.H₅₇ && (A₅₆ ^^ L₅₇))
  have B₁₀ := (B₉ && S₅₇) || (L₁₀ && (B₉ ^^ S₅₇))
  have S₅₈ := L₁₁ ^^ B₁₀ ^^ Ω 11
  have L₅₈ := st.H₅₈ ^^ A₅₇ ^^ S₅₈
  have H₂₂ := st.l₉ ^^ L₅₈ ^^ st.H₁
  have L₂₂ := st.l₉ ^^ L₅₈ ^^ st.H₁ ^^ A₂₁ ^^ st.S₂₂
  have H₅₀ := st.l₃₇ ^^ L₂₂ ^^ st.H₂₉
  have h₂₂ := l₂₂ ^^ H₅₀
  have s₂₂ := H₅₀ ^^ a₂₁
  have l₃₉ := s₂₂ ^^ b₃₈ ^^ ω 39
  have A₄₉ := st.L₅₀ ^^ H₅₀ ^^ st.S₅₀
  have h₃₉ := st.l₅₄ ^^ l₃₉ ^^ st.L₃₉ ^^ st.H₄₆
  have a₂₂ := (a₂₁ && l₂₂) || (h₂₂ && (a₂₁ ^^ l₂₂))
  have a₃₉ := (a₃₈ && l₃₉) || (h₃₉ && (a₃₈ ^^ l₃₉))
  have s₄₀ := st.l₅₅ ^^ st.L₄₀ ^^ st.H₄₇ ^^ a₃₉
  {
    l₅₁ := st.l₅₁, l₁₉ := st.l₁₉, h₄₇ := st.h₄₇, h₃₆ := st.h₃₆, h₃₃ := st.h₃₃, h₁ := st.h₁,
    L₅₀ := st.L₅₀, L₄₀ := st.L₄₀, H₆₀ := st.H₆₀, H₅₈ := st.H₅₈, H₁₈ := st.H₁₈, H₁₂ := st.H₁₂,
    S₄₈ := st.S₄₈, l₃₆ := st.l₃₆, l₃₀ := st.l₃₀, l₀ := st.l₀, h₃₀ := st.h₃₀, h₀ := st.h₀,
    H₁₁ := st.H₁₁, l₄₇ := st.l₄₇, S₆₂ := st.S₆₂, H₃₃ := st.H₃₃, h₅₁ := st.h₅₁, H₅₉ := st.H₅₉,
    l₁ := st.l₁, l₂ := st.l₂, L₅₁ := st.L₅₁, l₃ := st.l₃, L₅₂ := st.L₅₂, l₃₁ := st.l₃₁,
    h₃₁ := st.h₃₁, l₃₂ := st.l₃₂, h₃₂ := st.h₃₂, l₄₈ := st.l₄₈, h₄₈ := st.h₄₈, l₄₉ := st.l₄₉,
    h₄₉ := st.h₄₉, H₅₇ := st.H₅₇, S₆₃ := st.S₆₃, l₁₅ := st.l₁₅, h₁₅ := st.h₁₅, S₄₇ := st.S₄₇,
    l₃₃ := st.l₃₃, H₆₁ := st.H₆₁, l₅₀ := st.l₅₀, h₅₀ := st.h₅₀, H₄₀ := st.H₄₀, l₄ := st.l₄,
    l₅ := st.l₅, h₅ := st.h₅, L₅₄ := st.L₅₄, H₆₂ := st.H₆₂, l₅₂ := st.l₅₂, h₅₂ := st.h₅₂,
    l₁₆ := st.l₁₆, h₁₆ := st.h₁₆, l₃₄ := st.l₃₄, h₃₄ := st.h₃₄, H₆₃ := st.H₆₃, l₁₇ := st.l₁₇,
    h₁₇ := st.h₁₇, l₁₈ := st.l₁₈, H₃₀ := st.H₃₀, h₂ := st.h₂, l₆ := st.l₆, L₅₃ := st.L₅₃,
    h₁₈ := st.h₁₈, l₃₅ := st.l₃₅, h₃₅ := st.h₃₅, H₁ := st.H₁, a₃₅ := st.a₃₅, s₃₆ := st.s₃₆,
    l₅₃ := st.l₅₃, h₅₃ := st.h₅₃, l₇ := st.l₇, H₄₇ := st.H₄₇, h₁₉ := st.h₁₉, l₅₄ := st.l₅₄,
    H₃ := st.H₃, h₅₄ := st.h₅₄, H₂ := st.H₂, h₂₀ := st.h₂₀, L₃₅ := st.L₃₅, H₄₂ := st.H₄₂,
    l₈ := st.l₈, L₅₅ := st.L₅₅, S₂₃ := st.S₂₃, B₄₀ := st.B₄₀, h₆ := st.h₆, h₇ := st.h₇,
    H₃₆ := st.H₃₆, h₈ := st.h₈, H₃₇ := st.H₃₇, L₅₆ := st.L₅₆, H₂₀ := st.H₂₀, H₄₈ := st.H₄₈,
    l₂₀ := st.l₂₀, L₅ := st.L₅, l₃₇ := st.l₃₇, h₃₇ := st.h₃₇, H₃₁ := st.H₃₁, h₃ := st.h₃,
    l₅₅ := st.l₅₅, h₅₅ := st.h₅₅, H₄ := st.H₄, l₉ := st.l₉, h₉ := st.h₉, h₂₁ := h₂₁,
    L₅₇ := L₅₇, l₂₁ := l₂₁, L₆ := L₆, l₃₈ := l₃₈, h₃₈ := h₃₈, H₃₂ := H₃₂,
    h₄ := h₄, S₅₁ := S₅₁, l₅₆ := l₅₆, h₅₆ := h₅₆, a₅₆ := a₅₆, l₁₀ := l₁₀,
    h₁₀ := h₁₀, a₁₀ := a₁₀, s₁₁ := s₁₁, b₁₀ := b₁₀, l₂₂ := l₂₂, L₇ := L₇,
    l₂₃ := l₂₃, L₈ := L₈, l₂₄ := l₂₄, l₂₅ := l₂₅, l₂₆ := l₂₆, l₂₇ := l₂₇,
    L₁₂ := L₁₂, l₂₈ := l₂₈, L₁₃ := L₁₃, b₂₈ := b₂₈, b₃₈ := b₃₈, b₅₆ := b₅₆,
    A₄ := A₄, A₂₁ := A₂₁, S₅₂ := S₅₂, S₅₃ := S₅₃, S₅₄ := S₅₄, S₅₅ := S₅₅,
    S₅₆ := S₅₆, S₅₇ := S₅₇, A₅₆ := A₅₆, A₅₇ := A₅₇, L₅₈ := L₅₈, H₂₂ := H₂₂,
    L₂₂ := L₂₂, H₅₀ := H₅₀, h₂₂ := h₂₂, s₂₂ := s₂₂, l₃₉ := l₃₉, A₄₉ := A₄₉,
    h₃₉ := h₃₉, a₂₂ := a₂₂, a₃₉ := a₃₉, s₄₀ := s₄₀
  }

public structure Stage4State where
  l₅₁ : Bool
  l₁₉ : Bool
  h₄₇ : Bool
  h₃₆ : Bool
  h₃₃ : Bool
  h₁ : Bool
  H₁₂ : Bool
  S₄₈ : Bool
  l₃₆ : Bool
  l₃₀ : Bool
  l₀ : Bool
  h₃₀ : Bool
  h₀ : Bool
  H₁₁ : Bool
  l₄₇ : Bool
  H₃₃ : Bool
  h₅₁ : Bool
  l₁ : Bool
  l₂ : Bool
  l₃ : Bool
  l₃₁ : Bool
  h₃₁ : Bool
  l₃₂ : Bool
  h₃₂ : Bool
  l₄₈ : Bool
  h₄₈ : Bool
  l₄₉ : Bool
  h₄₉ : Bool
  l₁₅ : Bool
  h₁₅ : Bool
  S₄₇ : Bool
  l₃₃ : Bool
  l₅₀ : Bool
  h₅₀ : Bool
  l₄ : Bool
  l₅ : Bool
  h₅ : Bool
  l₅₂ : Bool
  h₅₂ : Bool
  l₁₆ : Bool
  h₁₆ : Bool
  l₃₄ : Bool
  h₃₄ : Bool
  l₁₇ : Bool
  h₁₇ : Bool
  l₁₈ : Bool
  h₂ : Bool
  l₆ : Bool
  h₁₈ : Bool
  l₃₅ : Bool
  h₃₅ : Bool
  l₅₃ : Bool
  h₅₃ : Bool
  l₇ : Bool
  H₄₇ : Bool
  h₁₉ : Bool
  l₅₄ : Bool
  h₅₄ : Bool
  h₂₀ : Bool
  H₄₂ : Bool
  l₈ : Bool
  h₆ : Bool
  h₇ : Bool
  H₃₆ : Bool
  h₈ : Bool
  H₃₇ : Bool
  H₄₈ : Bool
  l₂₀ : Bool
  l₃₇ : Bool
  h₃₇ : Bool
  H₃₁ : Bool
  h₃ : Bool
  l₅₅ : Bool
  h₅₅ : Bool
  l₉ : Bool
  h₉ : Bool
  h₂₁ : Bool
  l₂₁ : Bool
  L₆ : Bool
  l₃₈ : Bool
  h₃₈ : Bool
  H₃₂ : Bool
  h₄ : Bool
  l₅₆ : Bool
  h₅₆ : Bool
  l₁₀ : Bool
  h₁₀ : Bool
  l₂₂ : Bool
  L₇ : Bool
  l₂₃ : Bool
  L₈ : Bool
  l₂₄ : Bool
  l₂₅ : Bool
  l₂₆ : Bool
  l₂₇ : Bool
  l₂₈ : Bool
  L₁₃ : Bool
  h₂₂ : Bool
  l₃₉ : Bool
  h₃₉ : Bool
  l₅₇ : Bool
  h₅₇ : Bool
  l₁₁ : Bool
  h₁₁ : Bool
  l₂₉ : Bool
  h₂₉ : Bool
  h₂₃ : Bool
  L₂₃ : Bool
  l₄₀ : Bool
  H₂₃ : Bool
  h₄₀ : Bool
  H₅₂ : Bool
  h₂₄ : Bool
  l₄₁ : Bool
  L₂₄ : Bool
  H₅₃ : Bool
  h₂₅ : Bool
  l₄₂ : Bool
  L₂₅ : Bool
  H₅₄ : Bool
  h₂₆ : Bool
  l₄₃ : Bool
  H₅₅ : Bool
  h₂₇ : Bool
  l₄₄ : Bool
  h₂₈ : Bool
  l₄₅ : Bool
  l₄₆ : Bool
  H₂₄ : Bool
  H₅ : Bool
  h₄₁ : Bool
  l₅₈ : Bool
  h₅₈ : Bool
  a₄₁ : Bool
  a₅₈ : Bool
  l₁₂ : Bool
  h₁₂ : Bool
  b₁₂ : Bool
  b₅₈ : Bool
  A₅ : Bool
  H₂₅ : Bool
  L₆₂ : Bool
  L₆₃ : Bool
  B₂₂ : Bool
  S₆ : Bool
deriving Repr, DecidableEq

@[expose] public def reconstructStage4
    (ω Ω : Nat → Bool) (st : Stage3State) : Stage4State :=
  have l₅₇ := st.l₅₅ ^^ st.L₄₀ ^^ st.H₄₇ ^^ st.a₃₉ ^^ st.b₅₆ ^^ ω 57
  have h₅₇ := l₅₇ ^^ st.l₈ ^^ st.L₅₇ ^^ st.a₃₅ ^^ st.s₃₆
  have a₅₇ := (st.a₅₆ && l₅₇) || (h₅₇ && (st.a₅₆ ^^ l₅₇))
  have s₅₈ := st.H₂₂ ^^ a₅₇
  have l₁₁ := st.H₂₂ ^^ a₅₇ ^^ st.b₁₀ ^^ ω 11
  have h₁₁ := l₁₁ ^^ st.a₁₀ ^^ st.s₁₁
  have a₁₁ := (st.a₁₀ && l₁₁) || (h₁₁ && (st.a₁₀ ^^ l₁₁))
  have s₁₂ := st.l₂₇ ^^ st.L₁₂ ^^ a₁₁
  have l₂₉ := s₁₂ ^^ st.b₂₈ ^^ ω 29
  have h₂₉ := l₂₉ ^^ st.L₅₇ ^^ st.A₅₆ ^^ st.S₅₇
  have b₁₁ := (st.b₁₀ && s₅₈) || (l₁₁ && (st.b₁₀ ^^ s₅₈))
  have b₃₉ := (st.b₃₈ && st.s₂₂) || (st.l₃₉ && (st.b₃₈ ^^ st.s₂₂))
  have b₅₇ := (st.b₅₆ && st.s₄₀) || (l₅₇ && (st.b₅₆ ^^ st.s₄₀))
  have A₂₂ := (st.A₂₁ && st.L₂₂) || (st.H₂₂ && (st.A₂₁ ^^ st.L₂₂))
  have A₅₀ := (st.A₄₉ && st.L₅₀) || (st.H₅₀ && (st.A₄₉ ^^ st.L₅₀))
  have H₅₁ := st.L₅₁ ^^ A₅₀ ^^ st.S₅₁
  have h₂₃ := st.l₂₃ ^^ H₅₁
  have s₂₃ := H₅₁ ^^ st.a₂₂
  have L₂₃ := st.l₃₈ ^^ H₅₁ ^^ st.H₃₀
  have l₄₀ := s₂₃ ^^ b₃₉ ^^ ω 40
  have H₂₃ := L₂₃ ^^ A₂₂ ^^ st.S₂₃
  have h₄₀ := l₄₀ ^^ st.a₃₉ ^^ st.s₄₀
  have L₅₉ := st.l₁₀ ^^ H₂₃ ^^ st.H₂
  have a₂₃ := (st.a₂₂ && st.l₂₃) || (h₂₃ && (st.a₂₂ ^^ st.l₂₃))
  have a₄₀ := (st.a₃₉ && l₄₀) || (h₄₀ && (st.a₃₉ ^^ l₄₀))
  have b₄₀ := (b₃₉ && s₂₃) || (l₄₀ && (b₃₉ ^^ s₂₃))
  have A₂₃ := (A₂₂ && L₂₃) || (H₂₃ && (A₂₂ ^^ L₂₃))
  have A₅₁ := (A₅₀ && st.L₅₁) || (H₅₁ && (A₅₀ ^^ st.L₅₁))
  have H₅₂ := st.L₅₂ ^^ A₅₁ ^^ st.S₅₂
  have h₂₄ := st.l₂₄ ^^ H₅₂
  have s₂₄ := H₅₂ ^^ a₂₃
  have l₄₁ := s₂₄ ^^ b₄₀ ^^ ω 41
  have L₂₄ := st.l₃₉ ^^ H₅₂ ^^ st.H₃₁
  have a₂₄ := (a₂₃ && st.l₂₄) || (h₂₄ && (a₂₃ ^^ st.l₂₄))
  have b₄₁ := (b₄₀ && s₂₄) || (l₄₁ && (b₄₀ ^^ s₂₄))
  have A₅₂ := (A₅₁ && st.L₅₂) || (H₅₂ && (A₅₁ ^^ st.L₅₂))
  have H₅₃ := st.L₅₃ ^^ A₅₂ ^^ st.S₅₃
  have h₂₅ := st.l₂₅ ^^ H₅₃
  have s₂₅ := H₅₃ ^^ a₂₄
  have l₄₂ := s₂₅ ^^ b₄₁ ^^ ω 42
  have L₂₅ := l₄₀ ^^ H₅₃ ^^ st.H₃₂
  have a₂₅ := (a₂₄ && st.l₂₅) || (h₂₅ && (a₂₄ ^^ st.l₂₅))
  have b₄₂ := (b₄₁ && s₂₅) || (l₄₂ && (b₄₁ ^^ s₂₅))
  have A₅₃ := (A₅₂ && st.L₅₃) || (H₅₃ && (A₅₂ ^^ st.L₅₃))
  have H₅₄ := st.L₅₄ ^^ A₅₃ ^^ st.S₅₄
  have h₂₆ := st.l₂₆ ^^ H₅₄
  have s₂₆ := H₅₄ ^^ a₂₅
  have l₄₃ := s₂₆ ^^ b₄₂ ^^ ω 43
  have a₂₆ := (a₂₅ && st.l₂₆) || (h₂₆ && (a₂₅ ^^ st.l₂₆))
  have b₄₃ := (b₄₂ && s₂₆) || (l₄₃ && (b₄₂ ^^ s₂₆))
  have A₅₄ := (A₅₃ && st.L₅₄) || (H₅₄ && (A₅₃ ^^ st.L₅₄))
  have H₅₅ := st.L₅₅ ^^ A₅₄ ^^ st.S₅₅
  have h₂₇ := st.l₂₇ ^^ H₅₅
  have s₂₇ := H₅₅ ^^ a₂₆
  have l₄₄ := s₂₇ ^^ b₄₃ ^^ ω 44
  have a₂₇ := (a₂₆ && st.l₂₇) || (h₂₇ && (a₂₆ ^^ st.l₂₇))
  have b₄₄ := (b₄₃ && s₂₇) || (l₄₄ && (b₄₃ ^^ s₂₇))
  have A₅₅ := (A₅₄ && st.L₅₅) || (H₅₅ && (A₅₄ ^^ st.L₅₅))
  have H₅₆ := st.L₅₆ ^^ A₅₅ ^^ st.S₅₆
  have h₂₈ := st.l₂₈ ^^ H₅₆
  have s₂₈ := H₅₆ ^^ a₂₇
  have l₄₅ := s₂₈ ^^ b₄₄ ^^ ω 45
  have a₂₈ := (a₂₇ && st.l₂₈) || (h₂₈ && (a₂₇ ^^ st.l₂₈))
  have b₄₅ := (b₄₄ && s₂₈) || (l₄₅ && (b₄₄ ^^ s₂₈))
  have l₄₆ := st.H₅₇ ^^ a₂₈ ^^ b₄₅ ^^ ω 46
  have A₅₈ := (st.A₅₇ && st.L₅₈) || (st.H₅₈ && (st.A₅₇ ^^ st.L₅₈))
  have S₅₉ := L₅₉ ^^ st.H₅₉ ^^ A₅₈
  have B₁₁ := L₅₉ ^^ st.L₁₂ ^^ st.H₅₉ ^^ A₅₈ ^^ Ω 12
  have A₅₉ := (A₅₈ && L₅₉) || (st.H₅₉ && (A₅₈ ^^ L₅₉))
  have B₁₂ := (B₁₁ && S₅₉) || (st.L₁₂ && (B₁₁ ^^ S₅₉))
  have S₆₀ := st.L₁₃ ^^ B₁₂ ^^ Ω 13
  have L₆₀ := st.H₆₀ ^^ A₅₉ ^^ S₆₀
  have H₂₄ := l₁₁ ^^ L₆₀ ^^ st.H₃
  have L₄₁ := l₁₁ ^^ L₆₀ ^^ L₂₄ ^^ st.H₃ ^^ A₂₃ ^^ st.B₄₀ ^^ Ω 41
  have H₅ := st.l₅₆ ^^ L₄₁ ^^ st.H₄₈
  have h₄₁ := l₄₁ ^^ H₅
  have s₄₁ := H₅ ^^ a₄₀
  have S₅ := st.L₅ ^^ H₅ ^^ st.A₄
  have l₅₈ := H₅ ^^ a₄₀ ^^ b₅₇ ^^ ω 58
  have h₅₈ := l₅₈ ^^ st.l₉ ^^ st.L₅₈ ^^ st.H₁
  have B₂₁ := st.h₅₆ ^^ st.h₂₀ ^^ st.h₅ ^^ st.L₅₄ ^^ L₄₁ ^^ st.L₂₂ ^^ st.H₆₁ ^^ st.H₂₀ ^^ st.H₁₈ ^^ st.A₄ ^^ Ω 22
  have a₄₁ := (a₄₀ && l₄₁) || (h₄₁ && (a₄₀ ^^ l₄₁))
  have a₅₈ := (a₅₇ && l₅₈) || (h₅₈ && (a₅₇ ^^ l₅₈))
  have s₅₉ := st.l₁₀ ^^ L₅₉ ^^ st.H₂ ^^ a₅₈
  have l₁₂ := st.l₁₀ ^^ L₅₉ ^^ st.H₂ ^^ a₅₈ ^^ b₁₁ ^^ ω 12
  have h₁₂ := l₁₂ ^^ st.H₄₀
  have b₁₂ := (b₁₁ && s₅₉) || (l₁₂ && (b₁₁ ^^ s₅₉))
  have b₅₈ := (b₅₇ && s₄₁) || (l₅₈ && (b₅₇ ^^ s₄₁))
  have A₅ := (st.A₄ && st.L₅) || (H₅ && (st.A₄ ^^ st.L₅))
  have A₆₀ := (A₅₉ && L₆₀) || (st.H₆₀ && (A₅₉ ^^ L₆₀))
  have B₁₃ := (B₁₂ && S₆₀) || (st.L₁₃ && (B₁₂ ^^ S₆₀))
  have S₆₁ := st.l₅₀ ^^ l₂₉ ^^ st.L₃₅ ^^ st.H₆₃ ^^ B₁₃ ^^ Ω 14
  have L₆₁ := st.l₅ ^^ st.L₅₄ ^^ st.H₁₈ ^^ A₆₀ ^^ S₆₁
  have H₂₅ := l₁₂ ^^ L₆₁ ^^ st.H₄
  have A₆₁ := (A₆₀ && L₆₁) || (st.H₆₁ && (A₆₀ ^^ L₆₁))
  have L₆₂ := st.H₆₂ ^^ A₆₁ ^^ st.S₆₂
  have A₆₂ := (A₆₁ && L₆₂) || (st.H₆₂ && (A₆₁ ^^ L₆₂))
  have L₆₃ := st.H₆₃ ^^ A₆₂ ^^ st.S₆₃
  have B₂₂ := (B₂₁ && S₅) || (st.L₂₂ && (B₂₁ ^^ S₅))
  have S₆ := L₂₃ ^^ B₂₂ ^^ Ω 23
  {
    l₅₁ := st.l₅₁, l₁₉ := st.l₁₉, h₄₇ := st.h₄₇, h₃₆ := st.h₃₆, h₃₃ := st.h₃₃, h₁ := st.h₁,
    H₁₂ := st.H₁₂, S₄₈ := st.S₄₈, l₃₆ := st.l₃₆, l₃₀ := st.l₃₀, l₀ := st.l₀, h₃₀ := st.h₃₀,
    h₀ := st.h₀, H₁₁ := st.H₁₁, l₄₇ := st.l₄₇, H₃₃ := st.H₃₃, h₅₁ := st.h₅₁, l₁ := st.l₁,
    l₂ := st.l₂, l₃ := st.l₃, l₃₁ := st.l₃₁, h₃₁ := st.h₃₁, l₃₂ := st.l₃₂, h₃₂ := st.h₃₂,
    l₄₈ := st.l₄₈, h₄₈ := st.h₄₈, l₄₉ := st.l₄₉, h₄₉ := st.h₄₉, l₁₅ := st.l₁₅, h₁₅ := st.h₁₅,
    S₄₇ := st.S₄₇, l₃₃ := st.l₃₃, l₅₀ := st.l₅₀, h₅₀ := st.h₅₀, l₄ := st.l₄, l₅ := st.l₅,
    h₅ := st.h₅, l₅₂ := st.l₅₂, h₅₂ := st.h₅₂, l₁₆ := st.l₁₆, h₁₆ := st.h₁₆, l₃₄ := st.l₃₄,
    h₃₄ := st.h₃₄, l₁₇ := st.l₁₇, h₁₇ := st.h₁₇, l₁₈ := st.l₁₈, h₂ := st.h₂, l₆ := st.l₆,
    h₁₈ := st.h₁₈, l₃₅ := st.l₃₅, h₃₅ := st.h₃₅, l₅₃ := st.l₅₃, h₅₃ := st.h₅₃, l₇ := st.l₇,
    H₄₇ := st.H₄₇, h₁₉ := st.h₁₉, l₅₄ := st.l₅₄, h₅₄ := st.h₅₄, h₂₀ := st.h₂₀, H₄₂ := st.H₄₂,
    l₈ := st.l₈, h₆ := st.h₆, h₇ := st.h₇, H₃₆ := st.H₃₆, h₈ := st.h₈, H₃₇ := st.H₃₇,
    H₄₈ := st.H₄₈, l₂₀ := st.l₂₀, l₃₇ := st.l₃₇, h₃₇ := st.h₃₇, H₃₁ := st.H₃₁, h₃ := st.h₃,
    l₅₅ := st.l₅₅, h₅₅ := st.h₅₅, l₉ := st.l₉, h₉ := st.h₉, h₂₁ := st.h₂₁, l₂₁ := st.l₂₁,
    L₆ := st.L₆, l₃₈ := st.l₃₈, h₃₈ := st.h₃₈, H₃₂ := st.H₃₂, h₄ := st.h₄, l₅₆ := st.l₅₆,
    h₅₆ := st.h₅₆, l₁₀ := st.l₁₀, h₁₀ := st.h₁₀, l₂₂ := st.l₂₂, L₇ := st.L₇, l₂₃ := st.l₂₃,
    L₈ := st.L₈, l₂₄ := st.l₂₄, l₂₅ := st.l₂₅, l₂₆ := st.l₂₆, l₂₇ := st.l₂₇, l₂₈ := st.l₂₈,
    L₁₃ := st.L₁₃, h₂₂ := st.h₂₂, l₃₉ := st.l₃₉, h₃₉ := st.h₃₉, l₅₇ := l₅₇, h₅₇ := h₅₇,
    l₁₁ := l₁₁, h₁₁ := h₁₁, l₂₉ := l₂₉, h₂₉ := h₂₉, h₂₃ := h₂₃, L₂₃ := L₂₃,
    l₄₀ := l₄₀, H₂₃ := H₂₃, h₄₀ := h₄₀, H₅₂ := H₅₂, h₂₄ := h₂₄, l₄₁ := l₄₁,
    L₂₄ := L₂₄, H₅₃ := H₅₃, h₂₅ := h₂₅, l₄₂ := l₄₂, L₂₅ := L₂₅, H₅₄ := H₅₄,
    h₂₆ := h₂₆, l₄₃ := l₄₃, H₅₅ := H₅₅, h₂₇ := h₂₇, l₄₄ := l₄₄, h₂₈ := h₂₈,
    l₄₅ := l₄₅, l₄₆ := l₄₆, H₂₄ := H₂₄, H₅ := H₅, h₄₁ := h₄₁, l₅₈ := l₅₈,
    h₅₈ := h₅₈, a₄₁ := a₄₁, a₅₈ := a₅₈, l₁₂ := l₁₂, h₁₂ := h₁₂, b₁₂ := b₁₂,
    b₅₈ := b₅₈, A₅ := A₅, H₂₅ := H₂₅, L₆₂ := L₆₂, L₆₃ := L₆₃, B₂₂ := B₂₂,
    S₆ := S₆
  }

public structure Stage5State where
  l₅₁ : Bool
  l₁₉ : Bool
  h₄₇ : Bool
  h₃₆ : Bool
  h₃₃ : Bool
  h₁ : Bool
  l₃₆ : Bool
  l₃₀ : Bool
  l₀ : Bool
  h₃₀ : Bool
  h₀ : Bool
  l₄₇ : Bool
  h₅₁ : Bool
  l₁ : Bool
  l₂ : Bool
  l₃ : Bool
  l₃₁ : Bool
  h₃₁ : Bool
  l₃₂ : Bool
  h₃₂ : Bool
  l₄₈ : Bool
  h₄₈ : Bool
  l₄₉ : Bool
  h₄₉ : Bool
  l₁₅ : Bool
  h₁₅ : Bool
  l₃₃ : Bool
  l₅₀ : Bool
  h₅₀ : Bool
  l₄ : Bool
  l₅ : Bool
  h₅ : Bool
  l₅₂ : Bool
  h₅₂ : Bool
  l₁₆ : Bool
  h₁₆ : Bool
  l₃₄ : Bool
  h₃₄ : Bool
  l₁₇ : Bool
  h₁₇ : Bool
  l₁₈ : Bool
  h₂ : Bool
  l₆ : Bool
  h₁₈ : Bool
  l₃₅ : Bool
  h₃₅ : Bool
  l₅₃ : Bool
  h₅₃ : Bool
  l₇ : Bool
  h₁₉ : Bool
  l₅₄ : Bool
  h₅₄ : Bool
  h₂₀ : Bool
  l₈ : Bool
  h₆ : Bool
  h₇ : Bool
  h₈ : Bool
  l₂₀ : Bool
  l₃₇ : Bool
  h₃₇ : Bool
  h₃ : Bool
  l₅₅ : Bool
  h₅₅ : Bool
  l₉ : Bool
  h₉ : Bool
  h₂₁ : Bool
  l₂₁ : Bool
  l₃₈ : Bool
  h₃₈ : Bool
  h₄ : Bool
  l₅₆ : Bool
  h₅₆ : Bool
  l₁₀ : Bool
  h₁₀ : Bool
  l₂₂ : Bool
  l₂₃ : Bool
  l₂₄ : Bool
  l₂₅ : Bool
  l₂₆ : Bool
  l₂₇ : Bool
  l₂₈ : Bool
  h₂₂ : Bool
  l₃₉ : Bool
  h₃₉ : Bool
  l₅₇ : Bool
  h₅₇ : Bool
  l₁₁ : Bool
  h₁₁ : Bool
  l₂₉ : Bool
  h₂₉ : Bool
  h₂₃ : Bool
  l₄₀ : Bool
  h₄₀ : Bool
  h₂₄ : Bool
  l₄₁ : Bool
  h₂₅ : Bool
  l₄₂ : Bool
  h₂₆ : Bool
  l₄₃ : Bool
  h₂₇ : Bool
  l₄₄ : Bool
  h₂₈ : Bool
  l₄₅ : Bool
  l₄₆ : Bool
  h₄₁ : Bool
  l₅₈ : Bool
  h₅₈ : Bool
  l₁₂ : Bool
  h₁₂ : Bool
  h₄₂ : Bool
  l₅₉ : Bool
  h₅₉ : Bool
  l₁₃ : Bool
  h₁₃ : Bool
  h₄₃ : Bool
  l₆₀ : Bool
  h₆₀ : Bool
  l₁₄ : Bool
  h₁₄ : Bool
  h₄₄ : Bool
  l₆₁ : Bool
  h₆₁ : Bool
  h₄₅ : Bool
  l₆₂ : Bool
  h₆₂ : Bool
  l₆₃ : Bool
  h₆₃ : Bool
  h₄₆ : Bool
deriving Repr, DecidableEq

@[expose] public def reconstructStage5
    (ω Ω : Nat → Bool) (st : Stage4State) : Stage5State :=
  have H₆ := st.L₆ ^^ st.A₅ ^^ st.S₆
  have h₄₂ := st.l₄₂ ^^ H₆
  have s₄₂ := H₆ ^^ st.a₄₁
  have l₅₉ := H₆ ^^ st.a₄₁ ^^ st.b₅₈ ^^ ω 59
  have h₅₉ := l₅₉ ^^ st.H₂₃
  have a₄₂ := (st.a₄₁ && st.l₄₂) || (h₄₂ && (st.a₄₁ ^^ st.l₄₂))
  have a₅₉ := (st.a₅₈ && l₅₉) || (h₅₉ && (st.a₅₈ ^^ l₅₉))
  have s₆₀ := st.H₂₄ ^^ a₅₉
  have l₁₃ := s₆₀ ^^ st.b₁₂ ^^ ω 13
  have h₁₃ := st.l₂₈ ^^ l₁₃ ^^ st.L₁₃
  have H₂₆ := l₁₃ ^^ st.L₆₂ ^^ st.H₅
  have b₁₃ := (st.b₁₂ && s₆₀) || (l₁₃ && (st.b₁₂ ^^ s₆₀))
  have b₅₉ := (st.b₅₈ && s₄₂) || (l₅₉ && (st.b₅₈ ^^ s₄₂))
  have A₆ := (st.A₅ && st.L₆) || (H₆ && (st.A₅ ^^ st.L₆))
  have B₂₃ := (st.B₂₂ && st.S₆) || (st.L₂₃ && (st.B₂₂ ^^ st.S₆))
  have S₇ := st.l₃₉ ^^ st.H₅₂ ^^ st.H₃₁ ^^ B₂₃ ^^ Ω 24
  have H₇ := st.L₇ ^^ A₆ ^^ S₇
  have h₄₃ := st.l₄₃ ^^ H₇
  have s₄₃ := H₇ ^^ a₄₂
  have l₆₀ := H₇ ^^ a₄₂ ^^ b₅₉ ^^ ω 60
  have h₆₀ := l₆₀ ^^ st.H₂₄
  have a₄₃ := (a₄₂ && st.l₄₃) || (h₄₃ && (a₄₂ ^^ st.l₄₃))
  have a₆₀ := (a₅₉ && l₆₀) || (h₆₀ && (a₅₉ ^^ l₆₀))
  have s₆₁ := st.H₂₅ ^^ a₆₀
  have l₁₄ := s₆₁ ^^ b₁₃ ^^ ω 14
  have h₁₄ := l₁₄ ^^ st.H₄₂
  have H₂₇ := l₁₄ ^^ st.L₆₃ ^^ H₆
  have b₆₀ := (b₅₉ && s₄₃) || (l₆₀ && (b₅₉ ^^ s₄₃))
  have A₇ := (A₆ && st.L₇) || (H₇ && (A₆ ^^ st.L₇))
  have B₂₄ := (B₂₃ && S₇) || (st.L₂₄ && (B₂₃ ^^ S₇))
  have S₈ := st.l₄₀ ^^ st.H₅₃ ^^ st.H₃₂ ^^ B₂₄ ^^ Ω 25
  have H₈ := st.l₂₃ ^^ st.H₃₆ ^^ A₇ ^^ S₈
  have h₄₄ := st.l₄₄ ^^ H₈
  have s₄₄ := H₈ ^^ a₄₃
  have l₆₁ := H₈ ^^ a₄₃ ^^ b₆₀ ^^ ω 61
  have h₆₁ := l₆₁ ^^ st.H₂₅
  have a₄₄ := (a₄₃ && st.l₄₄) || (h₄₄ && (a₄₃ ^^ st.l₄₄))
  have b₆₁ := (b₆₀ && s₄₄) || (l₆₁ && (b₆₀ ^^ s₄₄))
  have A₈ := (A₇ && st.L₈) || (H₈ && (A₇ ^^ st.L₈))
  have B₂₅ := (B₂₄ && S₈) || (st.L₂₅ && (B₂₄ ^^ S₈))
  have S₉ := st.l₄₁ ^^ st.H₅₄ ^^ st.H₃₃ ^^ B₂₅ ^^ Ω 26
  have H₉ := st.l₂₄ ^^ st.H₃₇ ^^ A₈ ^^ S₉
  have h₄₅ := st.l₄₅ ^^ H₉
  have s₄₅ := H₉ ^^ a₄₄
  have l₆₂ := H₉ ^^ a₄₄ ^^ b₆₁ ^^ ω 62
  have h₆₂ := l₆₂ ^^ H₂₆
  have L₄₇ := l₆₂ ^^ st.H₅₄ ^^ st.H₁₁
  have A₄₆ := l₆₂ ^^ st.H₅₄ ^^ st.H₄₇ ^^ st.H₁₁ ^^ st.S₄₇
  have a₄₅ := (a₄₄ && st.l₄₅) || (h₄₅ && (a₄₄ ^^ st.l₄₅))
  have b₆₂ := (b₆₁ && s₄₅) || (l₆₂ && (b₆₁ ^^ s₄₅))
  have A₄₇ := (A₄₆ && L₄₇) || (st.H₄₇ && (A₄₆ ^^ L₄₇))
  have L₄₈ := st.H₄₈ ^^ A₄₇ ^^ st.S₄₈
  have l₆₃ := L₄₈ ^^ st.H₅₅ ^^ st.H₁₂
  have h₆₃ := l₆₃ ^^ H₂₇
  have s₄₆ := l₆₃ ^^ b₆₂ ^^ ω 63
  have H₁₀ := a₄₅ ^^ s₄₆
  have h₄₆ := st.l₄₆ ^^ H₁₀
  {
    l₅₁ := st.l₅₁, l₁₉ := st.l₁₉, h₄₇ := st.h₄₇, h₃₆ := st.h₃₆, h₃₃ := st.h₃₃, h₁ := st.h₁,
    l₃₆ := st.l₃₆, l₃₀ := st.l₃₀, l₀ := st.l₀, h₃₀ := st.h₃₀, h₀ := st.h₀, l₄₇ := st.l₄₇,
    h₅₁ := st.h₅₁, l₁ := st.l₁, l₂ := st.l₂, l₃ := st.l₃, l₃₁ := st.l₃₁, h₃₁ := st.h₃₁,
    l₃₂ := st.l₃₂, h₃₂ := st.h₃₂, l₄₈ := st.l₄₈, h₄₈ := st.h₄₈, l₄₉ := st.l₄₉, h₄₉ := st.h₄₉,
    l₁₅ := st.l₁₅, h₁₅ := st.h₁₅, l₃₃ := st.l₃₃, l₅₀ := st.l₅₀, h₅₀ := st.h₅₀, l₄ := st.l₄,
    l₅ := st.l₅, h₅ := st.h₅, l₅₂ := st.l₅₂, h₅₂ := st.h₅₂, l₁₆ := st.l₁₆, h₁₆ := st.h₁₆,
    l₃₄ := st.l₃₄, h₃₄ := st.h₃₄, l₁₇ := st.l₁₇, h₁₇ := st.h₁₇, l₁₈ := st.l₁₈, h₂ := st.h₂,
    l₆ := st.l₆, h₁₈ := st.h₁₈, l₃₅ := st.l₃₅, h₃₅ := st.h₃₅, l₅₃ := st.l₅₃, h₅₃ := st.h₅₃,
    l₇ := st.l₇, h₁₉ := st.h₁₉, l₅₄ := st.l₅₄, h₅₄ := st.h₅₄, h₂₀ := st.h₂₀, l₈ := st.l₈,
    h₆ := st.h₆, h₇ := st.h₇, h₈ := st.h₈, l₂₀ := st.l₂₀, l₃₇ := st.l₃₇, h₃₇ := st.h₃₇,
    h₃ := st.h₃, l₅₅ := st.l₅₅, h₅₅ := st.h₅₅, l₉ := st.l₉, h₉ := st.h₉, h₂₁ := st.h₂₁,
    l₂₁ := st.l₂₁, l₃₈ := st.l₃₈, h₃₈ := st.h₃₈, h₄ := st.h₄, l₅₆ := st.l₅₆, h₅₆ := st.h₅₆,
    l₁₀ := st.l₁₀, h₁₀ := st.h₁₀, l₂₂ := st.l₂₂, l₂₃ := st.l₂₃, l₂₄ := st.l₂₄, l₂₅ := st.l₂₅,
    l₂₆ := st.l₂₆, l₂₇ := st.l₂₇, l₂₈ := st.l₂₈, h₂₂ := st.h₂₂, l₃₉ := st.l₃₉, h₃₉ := st.h₃₉,
    l₅₇ := st.l₅₇, h₅₇ := st.h₅₇, l₁₁ := st.l₁₁, h₁₁ := st.h₁₁, l₂₉ := st.l₂₉, h₂₉ := st.h₂₉,
    h₂₃ := st.h₂₃, l₄₀ := st.l₄₀, h₄₀ := st.h₄₀, h₂₄ := st.h₂₄, l₄₁ := st.l₄₁, h₂₅ := st.h₂₅,
    l₄₂ := st.l₄₂, h₂₆ := st.h₂₆, l₄₃ := st.l₄₃, h₂₇ := st.h₂₇, l₄₄ := st.l₄₄, h₂₈ := st.h₂₈,
    l₄₅ := st.l₄₅, l₄₆ := st.l₄₆, h₄₁ := st.h₄₁, l₅₈ := st.l₅₈, h₅₈ := st.h₅₈, l₁₂ := st.l₁₂,
    h₁₂ := st.h₁₂, h₄₂ := h₄₂, l₅₉ := l₅₉, h₅₉ := h₅₉, l₁₃ := l₁₃, h₁₃ := h₁₃,
    h₄₃ := h₄₃, l₆₀ := l₆₀, h₆₀ := h₆₀, l₁₄ := l₁₄, h₁₄ := h₁₄, h₄₄ := h₄₄,
    l₆₁ := l₆₁, h₆₁ := h₆₁, h₄₅ := h₄₅, l₆₂ := l₆₂, h₆₂ := h₆₂, l₆₃ := l₆₃,
    h₆₃ := h₆₃, h₄₆ := h₄₆
  }

@[expose] public def reconstruct (ω Ω : BitVec 64) (g : BitVec nGuess) : BitVec 64 × BitVec 64 :=
  let ω := ω.getLsbD
  let Ω := Ω.getLsbD
  let g := g.getLsbD
  let st0 := reconstructStage0 ω Ω g
  let st1 := reconstructStage1 ω Ω st0
  let st2 := reconstructStage2 ω Ω st1
  let st3 := reconstructStage3 ω Ω st2
  let st4 := reconstructStage4 ω Ω st3
  let st5 := reconstructStage5 ω Ω st4
  (pack8 st5.l₅₆ st5.l₅₇ st5.l₅₈ st5.l₅₉ st5.l₆₀ st5.l₆₁ st5.l₆₂ st5.l₆₃ ++ pack8 st5.l₄₈ st5.l₄₉ st5.l₅₀ st5.l₅₁ st5.l₅₂ st5.l₅₃ st5.l₅₄ st5.l₅₅ ++
    pack8 st5.l₄₀ st5.l₄₁ st5.l₄₂ st5.l₄₃ st5.l₄₄ st5.l₄₅ st5.l₄₆ st5.l₄₇ ++ pack8 st5.l₃₂ st5.l₃₃ st5.l₃₄ st5.l₃₅ st5.l₃₆ st5.l₃₇ st5.l₃₈ st5.l₃₉ ++
    pack8 st5.l₂₄ st5.l₂₅ st5.l₂₆ st5.l₂₇ st5.l₂₈ st5.l₂₉ st5.l₃₀ st5.l₃₁ ++ pack8 st5.l₁₆ st5.l₁₇ st5.l₁₈ st5.l₁₉ st5.l₂₀ st5.l₂₁ st5.l₂₂ st5.l₂₃ ++
    pack8 st5.l₈ st5.l₉ st5.l₁₀ st5.l₁₁ st5.l₁₂ st5.l₁₃ st5.l₁₄ st5.l₁₅ ++ pack8 st5.l₀ st5.l₁ st5.l₂ st5.l₃ st5.l₄ st5.l₅ st5.l₆ st5.l₇,
   pack8 st5.h₅₆ st5.h₅₇ st5.h₅₈ st5.h₅₉ st5.h₆₀ st5.h₆₁ st5.h₆₂ st5.h₆₃ ++ pack8 st5.h₄₈ st5.h₄₉ st5.h₅₀ st5.h₅₁ st5.h₅₂ st5.h₅₃ st5.h₅₄ st5.h₅₅ ++
    pack8 st5.h₄₀ st5.h₄₁ st5.h₄₂ st5.h₄₃ st5.h₄₄ st5.h₄₅ st5.h₄₆ st5.h₄₇ ++ pack8 st5.h₃₂ st5.h₃₃ st5.h₃₄ st5.h₃₅ st5.h₃₆ st5.h₃₇ st5.h₃₈ st5.h₃₉ ++
    pack8 st5.h₂₄ st5.h₂₅ st5.h₂₆ st5.h₂₇ st5.h₂₈ st5.h₂₉ st5.h₃₀ st5.h₃₁ ++ pack8 st5.h₁₆ st5.h₁₇ st5.h₁₈ st5.h₁₉ st5.h₂₀ st5.h₂₁ st5.h₂₂ st5.h₂₃ ++
    pack8 st5.h₈ st5.h₉ st5.h₁₀ st5.h₁₁ st5.h₁₂ st5.h₁₃ st5.h₁₄ st5.h₁₅ ++ pack8 st5.h₀ st5.h₁ st5.h₂ st5.h₃ st5.h₄ st5.h₅ st5.h₆ st5.h₇)
