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

@[expose] public def reconstructStage0
    (ω Ω g : Nat → Bool) :=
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
  (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, L₅₀, L₄₀,
    L₃₉, L₃₃, L₃₂, L₁₅, H₆₀, H₅₈, H₄₅, H₄₃,
    H₄₁, H₁₈, H₁₆, H₁₂, H₀, a₁₄, s₆₃, s₃₅,
    s₀, A₃₂, A₁₄, S₄₈, S₁₈, B₄₉, B₃₁, B₁₄,
    H₂₈, l₃₆, l₃₀, l₀, h₃₀, h₀, H₁₁, l₄₇,
    L₃₆, H₃₉, S₆₂, S₃₃, H₃₃, S₁₅, H₁₅, h₅₁,
    H₅₉, l₁, H₂₉, s₁, a₁, l₂, L₅₁, l₃,
    L₅₂, b₃, l₃₁, h₃₁, s₃₂, l₃₂, h₃₂, L₁₇,
    a₃₂, b₃₂, l₄₈, h₄₈, b₄₈, l₄₉, h₄₉, a₄₉,
    H₁₄, H₅₇
  )

@[expose] public def reconstructStage1
    (ω Ω : Nat → Bool) (l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁ L₅₀ L₄₀
    L₃₉ L₃₃ L₃₂ L₁₅ H₆₀ H₅₈ H₄₅ H₄₃
    H₄₁ H₁₈ H₁₆ H₁₂ H₀ a₁₄ s₆₃ s₃₅
    s₀ A₃₂ A₁₄ S₄₈ S₁₈ B₄₉ B₃₁ B₁₄
    H₂₈ l₃₆ l₃₀ l₀ h₃₀ h₀ H₁₁ l₄₇
    L₃₆ H₃₉ S₆₂ S₃₃ H₃₃ S₁₅ H₁₅ h₅₁
    H₅₉ l₁ H₂₉ s₁ a₁ l₂ L₅₁ l₃
    L₅₂ b₃ l₃₁ h₃₁ s₃₂ l₃₂ h₃₂ L₁₇
    a₃₂ b₃₂ l₄₈ h₄₈ b₄₈ l₄₉ h₄₉ a₄₉
    H₁₄ H₅₇ : Bool) :=
  have b₄₉ := (b₄₈ && s₃₂) || (l₄₉ && (b₄₈ ^^ s₃₂))
  have A₁₅ := (A₁₄ && L₁₅) || (H₁₅ && (A₁₄ ^^ L₁₅))
  have A₃₃ := (A₃₂ && L₃₃) || (H₃₃ && (A₃₂ ^^ L₃₃))
  have B₁₅ := (B₁₄ && S₆₂) || (L₁₅ && (B₁₄ ^^ S₆₂))
  have B₃₂ := (B₃₁ && S₁₅) || (L₃₂ && (B₃₁ ^^ S₁₅))
  have S₁₆ := L₃₃ ^^ B₃₂ ^^ Ω 33
  have L₁₆ := H₁₆ ^^ A₁₅ ^^ S₁₆
  have H₄₄ := l₃₁ ^^ L₁₆
  have S₆₃ := L₁₆ ^^ B₁₅ ^^ Ω 16
  have A₁₆ := (A₁₅ && L₁₆) || (H₁₆ && (A₁₅ ^^ L₁₆))
  have B₁₆ := (B₁₅ && S₆₃) || (L₁₆ && (B₁₅ ^^ S₆₃))
  have S₀ := L₁₇ ^^ B₁₆ ^^ Ω 17
  have L₀ := H₀ ^^ S₀
  have l₁₅ := L₀ ^^ H₂₈
  have h₁₅ := l₁₅ ^^ H₄₃
  have S₄₇ := L₀ ^^ Ω 0
  have a₁₅ := (a₁₄ && l₁₅) || (h₁₅ && (a₁₄ ^^ l₁₅))
  have s₁₆ := H₄₄ ^^ a₁₅
  have l₃₃ := s₁₆ ^^ b₃₂ ^^ ω 33
  have H₆₁ := l₃₃ ^^ h₃₃
  have s₃₃ := H₆₁ ^^ a₃₂
  have l₅₀ := s₃₃ ^^ b₄₉ ^^ ω 50
  have h₅₀ := l₅₀ ^^ H₁₄
  have H₄₀ := l₄₈ ^^ L₃₃ ^^ H₆₁
  have a₃₃ := (a₃₂ && l₃₃) || (h₃₃ && (a₃₂ ^^ l₃₃))
  have a₅₀ := (a₄₉ && l₅₀) || (h₅₀ && (a₄₉ ^^ l₅₀))
  have s₅₁ := l₂ ^^ L₅₁ ^^ H₅₈ ^^ a₅₀
  have l₄ := s₅₁ ^^ b₃ ^^ ω 4
  have a₅₁ := (a₅₀ && l₅₁) || (h₅₁ && (a₅₀ ^^ l₅₁))
  have s₅₂ := H₁₆ ^^ a₅₁
  have b₄ := (b₃ && s₅₁) || (l₄ && (b₃ ^^ s₅₁))
  have l₅ := s₅₂ ^^ b₄ ^^ ω 5
  have h₅ := l₅ ^^ H₃₃
  have L₅₄ := l₅ ^^ H₆₁ ^^ H₁₈
  have b₅ := (b₄ && s₅₂) || (l₅ && (b₄ ^^ s₅₂))
  have b₃₃ := (b₃₂ && s₁₆) || (l₃₃ && (b₃₂ ^^ s₁₆))
  have b₅₀ := (b₄₉ && s₃₃) || (l₅₀ && (b₄₉ ^^ s₃₃))
  have s₃₄ := l₅₁ ^^ b₅₀ ^^ ω 51
  have H₆₂ := a₃₃ ^^ s₃₄
  have L₃₄ := l₄₉ ^^ H₆₂ ^^ H₄₁
  have b₅₁ := (b₅₀ && s₃₄) || (l₅₁ && (b₅₀ ^^ s₃₄))
  have l₅₂ := s₃₅ ^^ b₅₁ ^^ ω 52
  have h₅₂ := l₅₂ ^^ H₁₆
  have a₅₂ := (a₅₁ && l₅₂) || (h₅₂ && (a₅₁ ^^ l₅₂))
  have b₅₂ := (b₅₁ && s₃₅) || (l₅₂ && (b₅₁ ^^ s₃₅))
  have A₀ := L₀ && H₀
  have B₀ := S₄₇ && L₀
  have L₁ := S₄₈ ^^ B₀ ^^ Ω 1
  have l₁₆ := L₁ ^^ H₂₉
  have h₁₆ := l₁₆ ^^ H₄₄
  have b₁₅ := l₁₆ ^^ s₆₃ ^^ ω 16
  have a₁₆ := (a₁₅ && l₁₆) || (h₁₆ && (a₁₅ ^^ l₁₆))
  have s₁₇ := H₄₅ ^^ a₁₆
  have l₃₄ := s₁₇ ^^ b₃₃ ^^ ω 34
  have h₃₄ := l₃₄ ^^ H₆₂
  have a₃₄ := (a₃₃ && l₃₄) || (h₃₄ && (a₃₃ ^^ l₃₄))
  have H₆₃ := a₃₄ ^^ s₃₅
  have b₁₆ := (b₁₅ && s₆₃) || (l₁₆ && (b₁₅ ^^ s₆₃))
  have l₁₇ := s₀ ^^ b₁₆ ^^ ω 17
  have h₁₇ := l₁₇ ^^ H₄₅
  have a₁₇ := (a₁₆ && l₁₇) || (h₁₇ && (a₁₆ ^^ l₁₇))
  have b₁₇ := (b₁₆ && s₀) || (l₁₇ && (b₁₆ ^^ s₀))
  have l₁₈ := s₁ ^^ b₁₇ ^^ ω 18
  have b₁₈ := (b₁₇ && s₁) || (l₁₈ && (b₁₇ ^^ s₁))
  have s₂ := l₁₉ ^^ b₁₈ ^^ ω 19
  have H₃₀ := a₁ ^^ s₂
  have h₂ := l₂ ^^ H₃₀
  have L₂ := l₁₇ ^^ H₃₀
  have a₂ := (a₁ && l₂) || (h₂ && (a₁ ^^ l₂))
  have b₁₉ := (b₁₈ && s₂) || (l₁₉ && (b₁₈ ^^ s₂))
  have b₃₄ := (b₃₃ && s₁₇) || (l₃₄ && (b₃₃ ^^ s₁₇))
  have B₁ := (B₀ && S₄₈) || (L₁ && (B₀ ^^ S₄₈))
  have S₄₉ := L₂ ^^ B₁ ^^ Ω 2
  have B₂ := (B₁ && S₄₉) || (L₂ && (B₁ ^^ S₄₉))
  have B₁₇ := (B₁₆ && S₀) || (L₁₇ && (B₁₆ ^^ S₀))
  have B₃₃ := (B₃₂ && S₁₆) || (L₃₃ && (B₃₂ ^^ S₁₆))
  have S₁₇ := L₃₄ ^^ B₃₃ ^^ Ω 34
  have H₁₇ := L₁₇ ^^ A₁₆ ^^ S₁₇
  have s₅₃ := H₁₇ ^^ a₅₂
  have l₆ := s₅₃ ^^ b₅ ^^ ω 6
  have L₅₃ := l₃₂ ^^ l₄ ^^ h₃₂ ^^ H₁₇
  have b₆ := (b₅ && s₅₃) || (l₆ && (b₅ ^^ s₅₃))
  have A₁₇ := (A₁₆ && L₁₇) || (H₁₇ && (A₁₆ ^^ L₁₇))
  have L₁₈ := H₁₈ ^^ A₁₇ ^^ S₁₈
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
  have s₃₆ := H₀ ^^ a₃₅
  have l₅₃ := s₃₆ ^^ b₅₂ ^^ ω 53
  have h₅₃ := l₅₃ ^^ H₁₇
  have a₃₆ := (a₃₅ && l₃₆) || (h₃₆ && (a₃₅ ^^ l₃₆))
  have s₃₇ := H₁ ^^ a₃₆
  have a₅₃ := (a₅₂ && l₅₃) || (h₅₃ && (a₅₂ ^^ l₅₃))
  (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, L₅₀, L₄₀,
    L₃₉, L₃₂, H₆₀, H₅₈, H₄₅, H₄₁, H₁₈, H₁₂,
    H₀, S₄₈, S₁₈, B₄₉, H₂₈, l₃₆, l₃₀, l₀,
    h₃₀, h₀, H₁₁, l₄₇, L₃₆, H₃₉, S₆₂, S₃₃,
    H₃₃, h₅₁, H₅₉, l₁, H₂₉, l₂, L₅₁, l₃,
    L₅₂, l₃₁, h₃₁, l₃₂, h₃₂, l₄₈, h₄₈, l₄₉,
    h₄₉, H₅₇, A₃₃, S₆₃, l₁₅, h₁₅, S₄₇, l₃₃,
    H₆₁, l₅₀, h₅₀, H₄₀, a₃₃, l₄, l₅, h₅,
    L₅₄, s₃₄, H₆₂, L₃₄, l₅₂, h₅₂, b₅₂, A₀,
    L₁, l₁₆, h₁₆, l₃₄, h₃₄, H₆₃, l₁₇, h₁₇,
    l₁₈, H₃₀, h₂, L₂, a₂, b₁₉, b₃₄, B₂,
    B₁₇, B₃₃, S₁₇, l₆, L₅₃, b₆, A₁₇, L₁₈,
    H₄₆, h₁₈, s₁₈, l₃₅, h₃₅, S₁, H₁, L₃₇,
    a₁₈, a₃₅, s₃₆, l₅₃, h₅₃, a₃₆, s₃₇, a₅₃
  )

@[expose] public def reconstructStage2
    (ω Ω : Nat → Bool) (l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁ L₅₀ L₄₀
    L₃₉ L₃₂ H₆₀ H₅₈ H₄₅ H₄₁ H₁₈ H₁₂
    H₀ S₄₈ S₁₈ B₄₉ H₂₈ l₃₆ l₃₀ l₀
    h₃₀ h₀ H₁₁ l₄₇ L₃₆ H₃₉ S₆₂ S₃₃
    H₃₃ h₅₁ H₅₉ l₁ H₂₉ l₂ L₅₁ l₃
    L₅₂ l₃₁ h₃₁ l₃₂ h₃₂ l₄₈ h₄₈ l₄₉
    h₄₉ H₅₇ A₃₃ S₆₃ l₁₅ h₁₅ S₄₇ l₃₃
    H₆₁ l₅₀ h₅₀ H₄₀ a₃₃ l₄ l₅ h₅
    L₅₄ s₃₄ H₆₂ L₃₄ l₅₂ h₅₂ b₅₂ A₀
    L₁ l₁₆ h₁₆ l₃₄ h₃₄ H₆₃ l₁₇ h₁₇
    l₁₈ H₃₀ h₂ L₂ a₂ b₁₉ b₃₄ B₂
    B₁₇ B₃₃ S₁₇ l₆ L₅₃ b₆ A₁₇ L₁₈
    H₄₆ h₁₈ s₁₈ l₃₅ h₃₅ S₁ H₁ L₃₇
    a₁₈ a₃₅ s₃₆ l₅₃ h₅₃ a₃₆ s₃₇ a₅₃ : Bool) :=
  have s₅₄ := l₅ ^^ L₅₄ ^^ H₆₁ ^^ a₅₃
  have l₇ := s₅₄ ^^ b₆ ^^ ω 7
  have b₇ := (b₆ && s₅₄) || (l₇ && (b₆ ^^ s₅₄))
  have b₃₅ := (b₃₄ && s₁₈) || (l₃₅ && (b₃₄ ^^ s₁₈))
  have s₁₉ := l₃₆ ^^ b₃₅ ^^ ω 36
  have H₄₇ := a₁₈ ^^ s₁₉
  have h₁₉ := l₁₉ ^^ H₄₇
  have L₁₉ := l₃₄ ^^ H₄₇
  have a₁₉ := (a₁₈ && l₁₉) || (h₁₉ && (a₁₈ ^^ l₁₉))
  have b₃₆ := (b₃₅ && s₁₉) || (l₃₆ && (b₃₅ ^^ s₁₉))
  have b₅₃ := (b₅₂ && s₃₆) || (l₅₃ && (b₅₂ ^^ s₃₆))
  have l₅₄ := s₃₇ ^^ b₅₃ ^^ ω 54
  have H₃ := l₅₄ ^^ L₃₉ ^^ H₄₆
  have h₅₄ := l₅₄ ^^ H₁₈
  have a₅₄ := (a₅₃ && l₅₄) || (h₅₄ && (a₅₃ ^^ l₅₄))
  have b₅₄ := (b₅₃ && s₃₇) || (l₅₄ && (b₅₃ ^^ s₃₇))
  have A₁ := (A₀ && L₁) || (H₁ && (A₀ ^^ L₁))
  have A₁₈ := (A₁₇ && L₁₈) || (H₁₈ && (A₁₇ ^^ L₁₈))
  have B₁₈ := (B₁₇ && S₁) || (L₁₈ && (B₁₇ ^^ S₁))
  have S₂ := L₁₉ ^^ B₁₈ ^^ Ω 19
  have H₂ := L₂ ^^ A₁ ^^ S₂
  have L₃₈ := l₅₃ ^^ H₄₅ ^^ H₂
  have A₂ := (A₁ && L₂) || (H₂ && (A₁ ^^ L₂))
  have B₁₉ := (B₁₈ && S₂) || (L₁₉ && (B₁₈ ^^ S₂))
  have h₂₀ := l₅₄ ^^ l₃₅ ^^ h₁₈ ^^ L₃₉ ^^ a₂ ^^ b₁₉ ^^ ω 20 ^^ A₂ ^^ B₁₉ ^^ Ω 20
  have B₃₄ := (B₃₃ && S₁₇) || (L₃₄ && (B₃₃ ^^ S₁₇))
  have L₃₅ := l₅₄ ^^ h₅₄ ^^ L₁₈ ^^ A₁₇ ^^ B₃₄ ^^ Ω 35
  have H₄₂ := l₅₀ ^^ L₃₅ ^^ H₆₃
  have B₃₅ := (B₃₄ && S₁₈) || (L₃₅ && (B₃₄ ^^ S₁₈))
  have S₁₉ := L₃₆ ^^ B₃₅ ^^ Ω 36
  have H₁₉ := L₁₉ ^^ A₁₈ ^^ S₁₉
  have s₅₅ := H₁₉ ^^ a₅₄
  have l₈ := s₅₅ ^^ b₇ ^^ ω 8
  have L₅₅ := l₃₄ ^^ l₆ ^^ h₃₄ ^^ H₁₉
  have b₈ := (b₇ && s₅₅) || (l₈ && (b₇ ^^ s₅₅))
  have A₁₉ := (A₁₈ && L₁₉) || (H₁₉ && (A₁₈ ^^ L₁₉))
  have B₃₆ := (B₃₅ && S₁₉) || (L₃₆ && (B₃₅ ^^ S₁₉))
  have S₂₀ := L₃₇ ^^ B₃₆ ^^ Ω 37
  have B₃₇ := (B₃₆ && S₂₀) || (L₃₇ && (B₃₆ ^^ S₂₀))
  have S₂₁ := L₃₈ ^^ B₃₇ ^^ Ω 38
  have B₃₈ := (B₃₇ && S₂₁) || (L₃₈ && (B₃₇ ^^ S₂₁))
  have S₂₂ := L₃₉ ^^ B₃₈ ^^ Ω 39
  have B₃₉ := (B₃₈ && S₂₂) || (L₃₉ && (B₃₈ ^^ S₂₂))
  have S₂₃ := L₄₀ ^^ B₃₉ ^^ Ω 40
  have B₄₀ := (B₃₉ && S₂₃) || (L₄₀ && (B₃₉ ^^ S₂₃))
  have B₅₀ := (B₄₉ && S₃₃) || (L₅₀ && (B₄₉ ^^ S₃₃))
  have S₃₄ := L₅₁ ^^ B₅₀ ^^ Ω 51
  have H₃₄ := L₃₄ ^^ A₃₃ ^^ S₃₄
  have h₆ := l₆ ^^ H₃₄
  have A₃₄ := (A₃₃ && L₃₄) || (H₃₄ && (A₃₃ ^^ L₃₄))
  have B₅₁ := (B₅₀ && S₃₄) || (L₅₁ && (B₅₀ ^^ S₃₄))
  have S₃₅ := L₅₂ ^^ B₅₁ ^^ Ω 52
  have H₃₅ := L₃₅ ^^ A₃₄ ^^ S₃₅
  have h₇ := l₇ ^^ H₃₅
  have A₃₅ := (A₃₄ && L₃₅) || (H₃₅ && (A₃₄ ^^ L₃₅))
  have B₅₂ := (B₅₁ && S₃₅) || (L₅₂ && (B₅₁ ^^ S₃₅))
  have S₃₆ := L₅₃ ^^ B₅₂ ^^ Ω 53
  have H₃₆ := L₃₆ ^^ A₃₅ ^^ S₃₆
  have h₈ := l₈ ^^ H₃₆
  have A₃₆ := (A₃₅ && L₃₆) || (H₃₆ && (A₃₅ ^^ L₃₆))
  have B₅₃ := (B₅₂ && S₃₆) || (L₅₃ && (B₅₂ ^^ S₃₆))
  have S₃₇ := L₅₄ ^^ B₅₃ ^^ Ω 54
  have H₃₇ := L₃₇ ^^ A₃₆ ^^ S₃₇
  have A₃₇ := (A₃₆ && L₃₇) || (H₃₇ && (A₃₆ ^^ L₃₇))
  have B₅₄ := (B₅₃ && S₃₇) || (L₅₄ && (B₅₃ ^^ S₃₇))
  have S₃₈ := L₅₅ ^^ B₅₄ ^^ Ω 55
  have H₃₈ := L₃₈ ^^ A₃₇ ^^ S₃₈
  have A₃₈ := (A₃₇ && L₃₈) || (H₃₈ && (A₃₇ ^^ L₃₈))
  have S₃₉ := L₃₉ ^^ H₃₉ ^^ A₃₈
  have A₃₉ := (A₃₈ && L₃₉) || (H₃₉ && (A₃₈ ^^ L₃₉))
  have S₄₀ := L₄₀ ^^ H₄₀ ^^ A₃₉
  have B₅₅ := (B₅₄ && S₃₈) || (L₅₅ && (B₅₄ ^^ S₃₈))
  have L₅₆ := S₃₉ ^^ B₅₅ ^^ Ω 56
  have H₂₀ := l₇ ^^ L₅₆ ^^ H₆₃
  have L₂₀ := H₂₀ ^^ A₁₉ ^^ S₂₀
  have H₄₈ := l₃₅ ^^ L₂₀
  have l₂₀ := h₂₀ ^^ H₄₈
  have L₅ := l₂₀ ^^ H₃₃
  have s₂₀ := H₄₈ ^^ a₁₉
  have l₃₇ := s₂₀ ^^ b₃₆ ^^ ω 37
  have h₃₇ := l₃₇ ^^ H₁
  have s₃ := l₂₀ ^^ b₁₉ ^^ ω 20
  have S₃ := L₂₀ ^^ B₁₉ ^^ Ω 20
  have L₃ := H₃ ^^ A₂ ^^ S₃
  have H₃₁ := l₁₈ ^^ L₃
  have h₃ := l₃ ^^ H₃₁
  have S₅₀ := H₃ ^^ A₂ ^^ S₃ ^^ B₂ ^^ Ω 3
  have a₃ := (a₂ && l₃) || (h₃ && (a₂ ^^ l₃))
  have a₂₀ := (a₁₉ && l₂₀) || (h₂₀ && (a₁₉ ^^ l₂₀))
  have a₃₇ := (a₃₆ && l₃₇) || (h₃₇ && (a₃₆ ^^ l₃₇))
  have s₃₈ := H₂ ^^ a₃₇
  have l₅₅ := s₃₈ ^^ b₅₄ ^^ ω 55
  have h₅₅ := l₅₅ ^^ H₁₉
  have H₄ := l₅₅ ^^ L₄₀ ^^ H₄₇
  have a₅₅ := (a₅₄ && l₅₅) || (h₅₅ && (a₅₄ ^^ l₅₅))
  have s₅₆ := H₂₀ ^^ a₅₅
  have l₉ := s₅₆ ^^ b₈ ^^ ω 9
  have h₉ := l₉ ^^ H₃₇
  have b₉ := (b₈ && s₅₆) || (l₉ && (b₈ ^^ s₅₆))
  have b₂₀ := (b₁₉ && s₃) || (l₂₀ && (b₁₉ ^^ s₃))
  (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, L₅₀, L₄₀,
    L₃₉, L₃₂, H₆₀, H₅₈, H₄₁, H₁₈, H₁₂, H₀,
    S₄₈, H₂₈, l₃₆, l₃₀, l₀, h₃₀, h₀, H₁₁,
    l₄₇, S₆₂, H₃₃, h₅₁, H₅₉, l₁, H₂₉, l₂,
    L₅₁, l₃, L₅₂, l₃₁, h₃₁, l₃₂, h₃₂, l₄₈,
    h₄₈, l₄₉, h₄₉, H₅₇, S₆₃, l₁₅, h₁₅, S₄₇,
    l₃₃, H₆₁, l₅₀, h₅₀, H₄₀, a₃₃, l₄, l₅,
    h₅, L₅₄, s₃₄, H₆₂, l₅₂, h₅₂, l₁₆, h₁₆,
    l₃₄, h₃₄, H₆₃, l₁₇, h₁₇, l₁₈, H₃₀, h₂,
    B₂, l₆, L₅₃, H₄₆, h₁₈, l₃₅, h₃₅, H₁,
    a₃₅, s₃₆, l₅₃, h₅₃, l₇, H₄₇, h₁₉, b₃₆,
    l₅₄, H₃, h₅₄, b₅₄, H₂, A₂, B₁₉, h₂₀,
    L₃₅, H₄₂, l₈, L₅₅, A₁₉, S₂₀, S₂₁, S₂₂,
    S₂₃, B₄₀, H₃₄, h₆, H₃₅, h₇, H₃₆, h₈,
    H₃₇, H₃₈, A₃₈, S₃₉, A₃₉, S₄₀, B₅₅, L₅₆,
    H₂₀, L₂₀, H₄₈, l₂₀, L₅, s₂₀, l₃₇, h₃₇,
    S₃, L₃, H₃₁, h₃, S₅₀, a₃, a₂₀, a₃₇,
    s₃₈, l₅₅, h₅₅, H₄, a₅₅, l₉, h₉, b₉,
    b₂₀
  )

@[expose] public def reconstructStage3
    (ω Ω : Nat → Bool) (l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁ L₅₀ L₄₀
    L₃₉ L₃₂ H₆₀ H₅₈ H₄₁ H₁₈ H₁₂ H₀
    S₄₈ H₂₈ l₃₆ l₃₀ l₀ h₃₀ h₀ H₁₁
    l₄₇ S₆₂ H₃₃ h₅₁ H₅₉ l₁ H₂₉ l₂
    L₅₁ l₃ L₅₂ l₃₁ h₃₁ l₃₂ h₃₂ l₄₈
    h₄₈ l₄₉ h₄₉ H₅₇ S₆₃ l₁₅ h₁₅ S₄₇
    l₃₃ H₆₁ l₅₀ h₅₀ H₄₀ a₃₃ l₄ l₅
    h₅ L₅₄ s₃₄ H₆₂ l₅₂ h₅₂ l₁₆ h₁₆
    l₃₄ h₃₄ H₆₃ l₁₇ h₁₇ l₁₈ H₃₀ h₂
    B₂ l₆ L₅₃ H₄₆ h₁₈ l₃₅ h₃₅ H₁
    a₃₅ s₃₆ l₅₃ h₅₃ l₇ H₄₇ h₁₉ b₃₆
    l₅₄ H₃ h₅₄ b₅₄ H₂ A₂ B₁₉ h₂₀
    L₃₅ H₄₂ l₈ L₅₅ A₁₉ S₂₀ S₂₁ S₂₂
    S₂₃ B₄₀ H₃₄ h₆ H₃₅ h₇ H₃₆ h₈
    H₃₇ H₃₈ A₃₈ S₃₉ A₃₉ S₄₀ B₅₅ L₅₆
    H₂₀ L₂₀ H₄₈ l₂₀ L₅ s₂₀ l₃₇ h₃₇
    S₃ L₃ H₃₁ h₃ S₅₀ a₃ a₂₀ a₃₇
    s₃₈ l₅₅ h₅₅ H₄ a₅₅ l₉ h₉ b₉
    b₂₀ : Bool) :=
  have b₃₇ := (b₃₆ && s₂₀) || (l₃₇ && (b₃₆ ^^ s₂₀))
  have b₅₅ := (b₅₄ && s₃₈) || (l₅₅ && (b₅₄ ^^ s₃₈))
  have A₃ := (A₂ && L₃) || (H₃ && (A₂ ^^ L₃))
  have A₂₀ := (A₁₉ && L₂₀) || (H₂₀ && (A₁₉ ^^ L₂₀))
  have B₃ := (B₂ && S₅₀) || (L₃ && (B₂ ^^ S₅₀))
  have B₂₀ := (B₁₉ && S₃) || (L₂₀ && (B₁₉ ^^ S₃))
  have h₂₁ := l₃₆ ^^ l₁₉ ^^ H₂₈ ^^ H₄ ^^ a₃ ^^ b₂₀ ^^ ω 21 ^^ A₃ ^^ B₂₀ ^^ Ω 21
  have B₅₆ := (B₅₅ && S₃₉) || (L₅₆ && (B₅₅ ^^ S₃₉))
  have L₅₇ := S₄₀ ^^ B₅₆ ^^ Ω 57
  have H₂₁ := l₈ ^^ L₅₇ ^^ H₀
  have L₂₁ := H₂₁ ^^ A₂₀ ^^ S₂₁
  have H₄₉ := l₃₆ ^^ L₂₁ ^^ H₂₈
  have l₂₁ := h₂₁ ^^ H₄₉
  have L₆ := l₂₁ ^^ H₃₄
  have s₂₁ := H₄₉ ^^ a₂₀
  have l₃₈ := s₂₁ ^^ b₃₇ ^^ ω 38
  have h₃₈ := l₃₈ ^^ H₂
  have s₄ := h₂₁ ^^ H₄₉ ^^ b₂₀ ^^ ω 21
  have H₃₂ := a₃ ^^ s₄
  have h₄ := l₄ ^^ H₃₂
  have L₄ := l₁₉ ^^ H₃₂
  have S₅₁ := L₄ ^^ B₃ ^^ Ω 4
  have a₄ := (a₃ && l₄) || (h₄ && (a₃ ^^ l₄))
  have s₅ := H₃₃ ^^ a₄
  have a₅ := (a₄ && l₅) || (h₅ && (a₄ ^^ l₅))
  have s₆ := H₃₄ ^^ a₅
  have a₆ := (a₅ && l₆) || (h₆ && (a₅ ^^ l₆))
  have s₇ := H₃₅ ^^ a₆
  have a₇ := (a₆ && l₇) || (h₇ && (a₆ ^^ l₇))
  have s₈ := H₃₆ ^^ a₇
  have a₈ := (a₇ && l₈) || (h₈ && (a₇ ^^ l₈))
  have s₉ := H₃₇ ^^ a₈
  have a₉ := (a₈ && l₉) || (h₉ && (a₈ ^^ l₉))
  have s₁₀ := H₃₈ ^^ a₉
  have a₂₁ := (a₂₀ && l₂₁) || (h₂₁ && (a₂₀ ^^ l₂₁))
  have a₃₈ := (a₃₇ && l₃₈) || (h₃₈ && (a₃₇ ^^ l₃₈))
  have s₃₉ := H₃ ^^ a₃₈
  have l₅₆ := s₃₉ ^^ b₅₅ ^^ ω 56
  have h₅₆ := l₅₆ ^^ L₂₀ ^^ A₁₉ ^^ S₂₀
  have a₅₆ := (a₅₅ && l₅₆) || (h₅₆ && (a₅₅ ^^ l₅₆))
  have s₅₇ := L₂₁ ^^ a₅₆ ^^ A₂₀ ^^ S₂₁
  have l₁₀ := s₅₇ ^^ b₉ ^^ ω 10
  have h₁₀ := l₁₀ ^^ H₃₈
  have a₁₀ := (a₉ && l₁₀) || (h₁₀ && (a₉ ^^ l₁₀))
  have s₁₁ := l₄₇ ^^ L₃₂ ^^ H₆₀ ^^ a₁₀
  have b₁₀ := (b₉ && s₅₇) || (l₁₀ && (b₉ ^^ s₅₇))
  have b₂₁ := (b₂₀ && s₄) || (l₂₁ && (b₂₀ ^^ s₄))
  have l₂₂ := s₅ ^^ b₂₁ ^^ ω 22
  have L₇ := l₂₂ ^^ H₃₅
  have b₂₂ := (b₂₁ && s₅) || (l₂₂ && (b₂₁ ^^ s₅))
  have l₂₃ := s₆ ^^ b₂₂ ^^ ω 23
  have L₈ := l₂₃ ^^ H₃₆
  have b₂₃ := (b₂₂ && s₆) || (l₂₃ && (b₂₂ ^^ s₆))
  have l₂₄ := s₇ ^^ b₂₃ ^^ ω 24
  have L₉ := l₂₄ ^^ H₃₇
  have b₂₄ := (b₂₃ && s₇) || (l₂₄ && (b₂₃ ^^ s₇))
  have l₂₅ := s₈ ^^ b₂₄ ^^ ω 25
  have L₁₀ := l₂₅ ^^ H₃₈
  have b₂₅ := (b₂₄ && s₈) || (l₂₅ && (b₂₄ ^^ s₈))
  have l₂₆ := s₉ ^^ b₂₅ ^^ ω 26
  have L₁₁ := l₂₆ ^^ L₃₉ ^^ A₃₈ ^^ S₃₉
  have b₂₆ := (b₂₅ && s₉) || (l₂₆ && (b₂₅ ^^ s₉))
  have l₂₇ := s₁₀ ^^ b₂₆ ^^ ω 27
  have L₁₂ := l₂₇ ^^ L₄₀ ^^ A₃₉ ^^ S₄₀
  have b₂₇ := (b₂₆ && s₁₀) || (l₂₇ && (b₂₆ ^^ s₁₀))
  have l₂₈ := l₂₆ ^^ L₁₁ ^^ a₁₀ ^^ b₂₇ ^^ ω 28
  have L₁₃ := l₂₈ ^^ H₄₁
  have b₂₈ := (b₂₇ && s₁₁) || (l₂₈ && (b₂₇ ^^ s₁₁))
  have b₃₈ := (b₃₇ && s₂₁) || (l₃₈ && (b₃₇ ^^ s₂₁))
  have b₅₆ := (b₅₅ && s₃₉) || (l₅₆ && (b₅₅ ^^ s₃₉))
  have A₄ := (A₃ && L₄) || (H₄ && (A₃ ^^ L₄))
  have A₂₁ := (A₂₀ && L₂₁) || (H₂₁ && (A₂₀ ^^ L₂₁))
  have B₄ := (B₃ && S₅₁) || (L₄ && (B₃ ^^ S₅₁))
  have S₅₂ := l₂₀ ^^ H₃₃ ^^ B₄ ^^ Ω 5
  have B₅ := (B₄ && S₅₂) || (L₅ && (B₄ ^^ S₅₂))
  have S₅₃ := L₆ ^^ B₅ ^^ Ω 6
  have B₆ := (B₅ && S₅₃) || (L₆ && (B₅ ^^ S₅₃))
  have S₅₄ := L₇ ^^ B₆ ^^ Ω 7
  have B₇ := (B₆ && S₅₄) || (L₇ && (B₆ ^^ S₅₄))
  have S₅₅ := L₈ ^^ B₇ ^^ Ω 8
  have B₈ := (B₇ && S₅₅) || (L₈ && (B₇ ^^ S₅₅))
  have S₅₆ := L₉ ^^ B₈ ^^ Ω 9
  have B₉ := (B₈ && S₅₆) || (L₉ && (B₈ ^^ S₅₆))
  have S₅₇ := L₁₀ ^^ B₉ ^^ Ω 10
  have A₅₆ := L₅₇ ^^ H₅₇ ^^ S₅₇
  have A₅₇ := (A₅₆ && L₅₇) || (H₅₇ && (A₅₆ ^^ L₅₇))
  have B₁₀ := (B₉ && S₅₇) || (L₁₀ && (B₉ ^^ S₅₇))
  have S₅₈ := L₁₁ ^^ B₁₀ ^^ Ω 11
  have L₅₈ := H₅₈ ^^ A₅₇ ^^ S₅₈
  have H₂₂ := l₉ ^^ L₅₈ ^^ H₁
  have L₂₂ := l₉ ^^ L₅₈ ^^ H₁ ^^ A₂₁ ^^ S₂₂
  have H₅₀ := l₃₇ ^^ L₂₂ ^^ H₂₉
  have h₂₂ := l₂₂ ^^ H₅₀
  have s₂₂ := H₅₀ ^^ a₂₁
  have l₃₉ := s₂₂ ^^ b₃₈ ^^ ω 39
  have A₄₉ := L₅₀ ^^ H₅₀ ^^ S₅₀
  have h₃₉ := l₅₄ ^^ l₃₉ ^^ L₃₉ ^^ H₄₆
  have a₂₂ := (a₂₁ && l₂₂) || (h₂₂ && (a₂₁ ^^ l₂₂))
  have a₃₉ := (a₃₈ && l₃₉) || (h₃₉ && (a₃₈ ^^ l₃₉))
  have s₄₀ := l₅₅ ^^ L₄₀ ^^ H₄₇ ^^ a₃₉
  (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, L₅₀, H₆₀,
    H₅₈, H₁₈, H₁₂, S₄₈, l₃₆, l₃₀, l₀, h₃₀,
    h₀, H₁₁, l₄₇, S₆₂, H₃₃, h₅₁, H₅₉, l₁,
    l₂, L₅₁, l₃, L₅₂, l₃₁, h₃₁, l₃₂, h₃₂,
    l₄₈, h₄₈, l₄₉, h₄₉, H₅₇, S₆₃, l₁₅, h₁₅,
    S₄₇, l₃₃, H₆₁, l₅₀, h₅₀, H₄₀, a₃₃, l₄,
    l₅, h₅, L₅₄, s₃₄, H₆₂, l₅₂, h₅₂, l₁₆,
    h₁₆, l₃₄, h₃₄, H₆₃, l₁₇, h₁₇, l₁₈, H₃₀,
    h₂, l₆, L₅₃, h₁₈, l₃₅, h₃₅, H₁, a₃₅,
    s₃₆, l₅₃, h₅₃, l₇, H₄₇, h₁₉, l₅₄, H₃,
    h₅₄, H₂, h₂₀, L₃₅, H₄₂, l₈, L₅₅, S₂₃,
    B₄₀, h₆, h₇, H₃₆, h₈, H₃₇, L₅₆, H₂₀,
    H₄₈, l₂₀, L₅, l₃₇, h₃₇, H₃₁, h₃, l₅₅,
    h₅₅, H₄, l₉, h₉, h₂₁, L₅₇, l₂₁, L₆,
    l₃₈, h₃₈, H₃₂, h₄, S₅₁, l₅₆, h₅₆, a₅₆,
    l₁₀, h₁₀, a₁₀, s₁₁, b₁₀, l₂₂, L₇, l₂₃,
    L₈, l₂₄, l₂₅, l₂₆, l₂₇, L₁₂, l₂₈, L₁₃,
    b₂₈, b₃₈, b₅₆, A₄, A₂₁, S₅₂, S₅₃, S₅₄,
    S₅₅, S₅₆, S₅₇, A₅₆, A₅₇, L₅₈, H₂₂, L₂₂,
    H₅₀, h₂₂, s₂₂, l₃₉, A₄₉, h₃₉, a₂₂, a₃₉,
    s₄₀
  )

@[expose] public def reconstructStage4
    (ω Ω : Nat → Bool) (l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁ L₅₀ H₆₀
    H₅₈ H₁₈ H₁₂ S₄₈ l₃₆ l₃₀ l₀ h₃₀
    h₀ H₁₁ l₄₇ S₆₂ H₃₃ h₅₁ H₅₉ l₁
    l₂ L₅₁ l₃ L₅₂ l₃₁ h₃₁ l₃₂ h₃₂
    l₄₈ h₄₈ l₄₉ h₄₉ H₅₇ S₆₃ l₁₅ h₁₅
    S₄₇ l₃₃ H₆₁ l₅₀ h₅₀ H₄₀ a₃₃ l₄
    l₅ h₅ L₅₄ s₃₄ H₆₂ l₅₂ h₅₂ l₁₆
    h₁₆ l₃₄ h₃₄ H₆₃ l₁₇ h₁₇ l₁₈ H₃₀
    h₂ l₆ L₅₃ h₁₈ l₃₅ h₃₅ H₁ a₃₅
    s₃₆ l₅₃ h₅₃ l₇ H₄₇ h₁₉ l₅₄ H₃
    h₅₄ H₂ h₂₀ L₃₅ H₄₂ l₈ L₅₅ S₂₃
    B₄₀ h₆ h₇ H₃₆ h₈ H₃₇ L₅₆ H₂₀
    H₄₈ l₂₀ L₅ l₃₇ h₃₇ H₃₁ h₃ l₅₅
    h₅₅ H₄ l₉ h₉ h₂₁ L₅₇ l₂₁ L₆
    l₃₈ h₃₈ H₃₂ h₄ S₅₁ l₅₆ h₅₆ a₅₆
    l₁₀ h₁₀ a₁₀ s₁₁ b₁₀ l₂₂ L₇ l₂₃
    L₈ l₂₄ l₂₅ l₂₆ l₂₇ L₁₂ l₂₈ L₁₃
    b₂₈ b₃₈ b₅₆ A₄ A₂₁ S₅₂ S₅₃ S₅₄
    S₅₅ S₅₆ S₅₇ A₅₆ A₅₇ L₅₈ H₂₂ L₂₂
    H₅₀ h₂₂ s₂₂ l₃₉ A₄₉ h₃₉ a₂₂ a₃₉
    s₄₀ : Bool) :=
  have l₅₇ := H₄ ^^ a₃₉ ^^ b₅₆ ^^ ω 57
  have h₅₇ := l₅₇ ^^ l₈ ^^ L₅₇ ^^ a₃₅ ^^ s₃₆
  have a₅₇ := (a₅₆ && l₅₇) || (h₅₇ && (a₅₆ ^^ l₅₇))
  have s₅₈ := H₂₂ ^^ a₅₇
  have l₁₁ := H₂₂ ^^ a₅₇ ^^ b₁₀ ^^ ω 11
  have h₁₁ := l₁₁ ^^ a₁₀ ^^ s₁₁
  have a₁₁ := (a₁₀ && l₁₁) || (h₁₁ && (a₁₀ ^^ l₁₁))
  have l₂₉ := l₂₇ ^^ L₁₂ ^^ a₁₁ ^^ b₂₈ ^^ ω 29
  have h₂₉ := l₂₉ ^^ L₅₇ ^^ A₅₆ ^^ S₅₇
  have b₁₁ := (b₁₀ && s₅₈) || (l₁₁ && (b₁₀ ^^ s₅₈))
  have b₃₉ := (b₃₈ && s₂₂) || (l₃₉ && (b₃₈ ^^ s₂₂))
  have b₅₇ := (b₅₆ && s₄₀) || (l₅₇ && (b₅₆ ^^ s₄₀))
  have A₂₂ := (A₂₁ && L₂₂) || (H₂₂ && (A₂₁ ^^ L₂₂))
  have A₅₀ := (A₄₉ && L₅₀) || (H₅₀ && (A₄₉ ^^ L₅₀))
  have H₅₁ := L₅₁ ^^ A₅₀ ^^ S₅₁
  have h₂₃ := l₂₃ ^^ H₅₁
  have s₂₃ := H₅₁ ^^ a₂₂
  have L₂₃ := l₃₈ ^^ H₅₁ ^^ H₃₀
  have l₄₀ := s₂₃ ^^ b₃₉ ^^ ω 40
  have H₂₃ := L₂₃ ^^ A₂₂ ^^ S₂₃
  have L₅₉ := l₁₀ ^^ H₂₃ ^^ H₂
  have h₄₀ := l₄₀ ^^ H₆₂ ^^ H₄ ^^ a₃₃ ^^ s₃₄
  have a₂₃ := (a₂₂ && l₂₃) || (h₂₃ && (a₂₂ ^^ l₂₃))
  have a₄₀ := (a₃₉ && l₄₀) || (h₄₀ && (a₃₉ ^^ l₄₀))
  have b₄₀ := (b₃₉ && s₂₃) || (l₄₀ && (b₃₉ ^^ s₂₃))
  have A₂₃ := (A₂₂ && L₂₃) || (H₂₃ && (A₂₂ ^^ L₂₃))
  have A₅₁ := (A₅₀ && L₅₁) || (H₅₁ && (A₅₀ ^^ L₅₁))
  have H₅₂ := L₅₂ ^^ A₅₁ ^^ S₅₂
  have h₂₄ := l₂₄ ^^ H₅₂
  have s₂₄ := H₅₂ ^^ a₂₃
  have l₄₁ := s₂₄ ^^ b₄₀ ^^ ω 41
  have L₂₄ := l₃₉ ^^ H₅₂ ^^ H₃₁
  have a₂₄ := (a₂₃ && l₂₄) || (h₂₄ && (a₂₃ ^^ l₂₄))
  have b₄₁ := (b₄₀ && s₂₄) || (l₄₁ && (b₄₀ ^^ s₂₄))
  have A₅₂ := (A₅₁ && L₅₂) || (H₅₂ && (A₅₁ ^^ L₅₂))
  have H₅₃ := L₅₃ ^^ A₅₂ ^^ S₅₃
  have h₂₅ := l₂₅ ^^ H₅₃
  have s₂₅ := H₅₃ ^^ a₂₄
  have l₄₂ := s₂₅ ^^ b₄₁ ^^ ω 42
  have L₂₅ := l₄₀ ^^ H₅₃ ^^ H₃₂
  have a₂₅ := (a₂₄ && l₂₅) || (h₂₅ && (a₂₄ ^^ l₂₅))
  have b₄₂ := (b₄₁ && s₂₅) || (l₄₂ && (b₄₁ ^^ s₂₅))
  have A₅₃ := (A₅₂ && L₅₃) || (H₅₃ && (A₅₂ ^^ L₅₃))
  have H₅₄ := L₅₄ ^^ A₅₃ ^^ S₅₄
  have h₂₆ := l₂₆ ^^ H₅₄
  have s₂₆ := H₅₄ ^^ a₂₅
  have l₄₃ := s₂₆ ^^ b₄₂ ^^ ω 43
  have a₂₆ := (a₂₅ && l₂₆) || (h₂₆ && (a₂₅ ^^ l₂₆))
  have b₄₃ := (b₄₂ && s₂₆) || (l₄₃ && (b₄₂ ^^ s₂₆))
  have A₅₄ := (A₅₃ && L₅₄) || (H₅₄ && (A₅₃ ^^ L₅₄))
  have H₅₅ := L₅₅ ^^ A₅₄ ^^ S₅₅
  have h₂₇ := l₂₇ ^^ H₅₅
  have s₂₇ := H₅₅ ^^ a₂₆
  have l₄₄ := s₂₇ ^^ b₄₃ ^^ ω 44
  have a₂₇ := (a₂₆ && l₂₇) || (h₂₇ && (a₂₆ ^^ l₂₇))
  have b₄₄ := (b₄₃ && s₂₇) || (l₄₄ && (b₄₃ ^^ s₂₇))
  have A₅₅ := (A₅₄ && L₅₅) || (H₅₅ && (A₅₄ ^^ L₅₅))
  have H₅₆ := L₅₆ ^^ A₅₅ ^^ S₅₆
  have h₂₈ := l₂₈ ^^ H₅₆
  have s₂₈ := H₅₆ ^^ a₂₇
  have l₄₅ := s₂₈ ^^ b₄₄ ^^ ω 45
  have a₂₈ := (a₂₇ && l₂₈) || (h₂₈ && (a₂₇ ^^ l₂₈))
  have s₂₉ := H₅₇ ^^ a₂₈
  have b₄₅ := (b₄₄ && s₂₈) || (l₄₅ && (b₄₄ ^^ s₂₈))
  have l₄₆ := s₂₉ ^^ b₄₅ ^^ ω 46
  have A₅₈ := (A₅₇ && L₅₈) || (H₅₈ && (A₅₇ ^^ L₅₈))
  have S₅₉ := L₅₉ ^^ H₅₉ ^^ A₅₈
  have B₁₁ := L₅₉ ^^ L₁₂ ^^ H₅₉ ^^ A₅₈ ^^ Ω 12
  have A₅₉ := (A₅₈ && L₅₉) || (H₅₉ && (A₅₈ ^^ L₅₉))
  have B₁₂ := (B₁₁ && S₅₉) || (L₁₂ && (B₁₁ ^^ S₅₉))
  have S₆₀ := L₁₃ ^^ B₁₂ ^^ Ω 13
  have L₆₀ := H₆₀ ^^ A₅₉ ^^ S₆₀
  have H₂₄ := l₁₁ ^^ L₆₀ ^^ H₃
  have L₄₁ := l₁₁ ^^ L₆₀ ^^ L₂₄ ^^ H₃ ^^ A₂₃ ^^ B₄₀ ^^ Ω 41
  have H₅ := l₅₆ ^^ L₄₁ ^^ H₄₈
  have h₄₁ := l₄₁ ^^ H₅
  have s₄₁ := H₅ ^^ a₄₀
  have S₅ := L₅ ^^ H₅ ^^ A₄
  have l₅₈ := H₅ ^^ a₄₀ ^^ b₅₇ ^^ ω 58
  have h₅₈ := l₅₈ ^^ l₉ ^^ L₅₈ ^^ H₁
  have B₂₁ := h₅₆ ^^ h₂₀ ^^ h₅ ^^ L₅₄ ^^ L₄₁ ^^ L₂₂ ^^ H₆₁ ^^ H₂₀ ^^ H₁₈ ^^ A₄ ^^ Ω 22
  have a₄₁ := (a₄₀ && l₄₁) || (h₄₁ && (a₄₀ ^^ l₄₁))
  have a₅₈ := (a₅₇ && l₅₈) || (h₅₈ && (a₅₇ ^^ l₅₈))
  have s₅₉ := l₁₀ ^^ L₅₉ ^^ H₂ ^^ a₅₈
  have l₁₂ := l₁₀ ^^ L₅₉ ^^ H₂ ^^ a₅₈ ^^ b₁₁ ^^ ω 12
  have h₁₂ := l₁₂ ^^ H₄₀
  have b₁₂ := (b₁₁ && s₅₉) || (l₁₂ && (b₁₁ ^^ s₅₉))
  have b₅₈ := (b₅₇ && s₄₁) || (l₅₈ && (b₅₇ ^^ s₄₁))
  have A₅ := (A₄ && L₅) || (H₅ && (A₄ ^^ L₅))
  have A₆₀ := (A₅₉ && L₆₀) || (H₆₀ && (A₅₉ ^^ L₆₀))
  have B₁₃ := (B₁₂ && S₆₀) || (L₁₃ && (B₁₂ ^^ S₆₀))
  have S₆₁ := l₅₀ ^^ l₂₉ ^^ L₃₅ ^^ H₆₃ ^^ B₁₃ ^^ Ω 14
  have L₆₁ := l₅ ^^ L₅₄ ^^ H₁₈ ^^ A₆₀ ^^ S₆₁
  have H₂₅ := l₁₂ ^^ L₆₁ ^^ H₄
  have A₆₁ := (A₆₀ && L₆₁) || (H₆₁ && (A₆₀ ^^ L₆₁))
  have L₆₂ := H₆₂ ^^ A₆₁ ^^ S₆₂
  have A₆₂ := (A₆₁ && L₆₂) || (H₆₂ && (A₆₁ ^^ L₆₂))
  have L₆₃ := H₆₃ ^^ A₆₂ ^^ S₆₃
  have B₂₂ := (B₂₁ && S₅) || (L₂₂ && (B₂₁ ^^ S₅))
  have S₆ := L₂₃ ^^ B₂₂ ^^ Ω 23
  (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, H₁₂, S₄₈,
    l₃₆, l₃₀, l₀, h₃₀, h₀, H₁₁, l₄₇, H₃₃,
    h₅₁, l₁, l₂, l₃, l₃₁, h₃₁, l₃₂, h₃₂,
    l₄₈, h₄₈, l₄₉, h₄₉, l₁₅, h₁₅, S₄₇, l₃₃,
    l₅₀, h₅₀, l₄, l₅, h₅, l₅₂, h₅₂, l₁₆,
    h₁₆, l₃₄, h₃₄, l₁₇, h₁₇, l₁₈, h₂, l₆,
    h₁₈, l₃₅, h₃₅, l₅₃, h₅₃, l₇, H₄₇, h₁₉,
    l₅₄, h₅₄, h₂₀, H₄₂, l₈, h₆, h₇, H₃₆,
    h₈, H₃₇, H₄₈, l₂₀, l₃₇, h₃₇, H₃₁, h₃,
    l₅₅, h₅₅, l₉, h₉, h₂₁, l₂₁, L₆, l₃₈,
    h₃₈, H₃₂, h₄, l₅₆, h₅₆, l₁₀, h₁₀, l₂₂,
    L₇, l₂₃, L₈, l₂₄, l₂₅, l₂₆, l₂₇, l₂₈,
    L₁₃, h₂₂, l₃₉, h₃₉, l₅₇, h₅₇, l₁₁, h₁₁,
    l₂₉, h₂₉, h₂₃, L₂₃, l₄₀, H₂₃, h₄₀, H₅₂,
    h₂₄, l₄₁, L₂₄, H₅₃, h₂₅, l₄₂, L₂₅, H₅₄,
    h₂₆, l₄₃, H₅₅, h₂₇, l₄₄, h₂₈, l₄₅, l₄₆,
    H₂₄, H₅, h₄₁, l₅₈, h₅₈, a₄₁, a₅₈, l₁₂,
    h₁₂, b₁₂, b₅₈, A₅, H₂₅, L₆₂, L₆₃, B₂₂,
    S₆
  )

@[expose] public def reconstructStage5
    (ω Ω : Nat → Bool) (l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁ H₁₂ S₄₈
    l₃₆ l₃₀ l₀ h₃₀ h₀ H₁₁ l₄₇ H₃₃
    h₅₁ l₁ l₂ l₃ l₃₁ h₃₁ l₃₂ h₃₂
    l₄₈ h₄₈ l₄₉ h₄₉ l₁₅ h₁₅ S₄₇ l₃₃
    l₅₀ h₅₀ l₄ l₅ h₅ l₅₂ h₅₂ l₁₆
    h₁₆ l₃₄ h₃₄ l₁₇ h₁₇ l₁₈ h₂ l₆
    h₁₈ l₃₅ h₃₅ l₅₃ h₅₃ l₇ H₄₇ h₁₉
    l₅₄ h₅₄ h₂₀ H₄₂ l₈ h₆ h₇ H₃₆
    h₈ H₃₇ H₄₈ l₂₀ l₃₇ h₃₇ H₃₁ h₃
    l₅₅ h₅₅ l₉ h₉ h₂₁ l₂₁ L₆ l₃₈
    h₃₈ H₃₂ h₄ l₅₆ h₅₆ l₁₀ h₁₀ l₂₂
    L₇ l₂₃ L₈ l₂₄ l₂₅ l₂₆ l₂₇ l₂₈
    L₁₃ h₂₂ l₃₉ h₃₉ l₅₇ h₅₇ l₁₁ h₁₁
    l₂₉ h₂₉ h₂₃ L₂₃ l₄₀ H₂₃ h₄₀ H₅₂
    h₂₄ l₄₁ L₂₄ H₅₃ h₂₅ l₄₂ L₂₅ H₅₄
    h₂₆ l₄₃ H₅₅ h₂₇ l₄₄ h₂₈ l₄₅ l₄₆
    H₂₄ H₅ h₄₁ l₅₈ h₅₈ a₄₁ a₅₈ l₁₂
    h₁₂ b₁₂ b₅₈ A₅ H₂₅ L₆₂ L₆₃ B₂₂
    S₆ : Bool) :=
  have H₆ := L₆ ^^ A₅ ^^ S₆
  have h₄₂ := l₄₂ ^^ H₆
  have s₄₂ := H₆ ^^ a₄₁
  have l₅₉ := s₄₂ ^^ b₅₈ ^^ ω 59
  have h₅₉ := l₅₉ ^^ H₂₃
  have a₄₂ := (a₄₁ && l₄₂) || (h₄₂ && (a₄₁ ^^ l₄₂))
  have a₅₉ := (a₅₈ && l₅₉) || (h₅₉ && (a₅₈ ^^ l₅₉))
  have s₆₀ := H₂₄ ^^ a₅₉
  have l₁₃ := H₂₄ ^^ a₅₉ ^^ b₁₂ ^^ ω 13
  have h₁₃ := l₂₈ ^^ l₁₃ ^^ L₁₃
  have H₂₆ := l₁₃ ^^ L₆₂ ^^ H₅
  have b₁₃ := (b₁₂ && s₆₀) || (l₁₃ && (b₁₂ ^^ s₆₀))
  have b₅₉ := (b₅₈ && s₄₂) || (l₅₉ && (b₅₈ ^^ s₄₂))
  have A₆ := (A₅ && L₆) || (H₆ && (A₅ ^^ L₆))
  have B₂₃ := (B₂₂ && S₆) || (L₂₃ && (B₂₂ ^^ S₆))
  have S₇ := l₃₉ ^^ H₅₂ ^^ H₃₁ ^^ B₂₃ ^^ Ω 24
  have H₇ := L₇ ^^ A₆ ^^ S₇
  have h₄₃ := l₄₃ ^^ H₇
  have s₄₃ := H₇ ^^ a₄₂
  have l₆₀ := H₇ ^^ a₄₂ ^^ b₅₉ ^^ ω 60
  have h₆₀ := l₆₀ ^^ H₂₄
  have a₄₃ := (a₄₂ && l₄₃) || (h₄₃ && (a₄₂ ^^ l₄₃))
  have a₆₀ := (a₅₉ && l₆₀) || (h₆₀ && (a₅₉ ^^ l₆₀))
  have l₁₄ := H₂₅ ^^ a₆₀ ^^ b₁₃ ^^ ω 14
  have h₁₄ := l₁₄ ^^ H₄₂
  have H₂₇ := l₁₄ ^^ L₆₃ ^^ H₆
  have b₆₀ := (b₅₉ && s₄₃) || (l₆₀ && (b₅₉ ^^ s₄₃))
  have A₇ := (A₆ && L₇) || (H₇ && (A₆ ^^ L₇))
  have B₂₄ := (B₂₃ && S₇) || (L₂₄ && (B₂₃ ^^ S₇))
  have S₈ := l₄₀ ^^ H₅₃ ^^ H₃₂ ^^ B₂₄ ^^ Ω 25
  have H₈ := l₂₃ ^^ H₃₆ ^^ A₇ ^^ S₈
  have h₄₄ := l₄₄ ^^ H₈
  have s₄₄ := H₈ ^^ a₄₃
  have l₆₁ := H₈ ^^ a₄₃ ^^ b₆₀ ^^ ω 61
  have h₆₁ := l₆₁ ^^ H₂₅
  have a₄₄ := (a₄₃ && l₄₄) || (h₄₄ && (a₄₃ ^^ l₄₄))
  have b₆₁ := (b₆₀ && s₄₄) || (l₆₁ && (b₆₀ ^^ s₄₄))
  have A₈ := (A₇ && L₈) || (H₈ && (A₇ ^^ L₈))
  have B₂₅ := (B₂₄ && S₈) || (L₂₅ && (B₂₄ ^^ S₈))
  have S₉ := l₄₁ ^^ H₅₄ ^^ H₃₃ ^^ B₂₅ ^^ Ω 26
  have H₉ := l₂₄ ^^ H₃₇ ^^ A₈ ^^ S₉
  have h₄₅ := l₄₅ ^^ H₉
  have s₄₅ := H₉ ^^ a₄₄
  have l₆₂ := H₉ ^^ a₄₄ ^^ b₆₁ ^^ ω 62
  have h₆₂ := l₆₂ ^^ H₂₆
  have L₄₇ := l₆₂ ^^ H₅₄ ^^ H₁₁
  have A₄₆ := l₆₂ ^^ H₅₄ ^^ H₄₇ ^^ H₁₁ ^^ S₄₇
  have a₄₅ := (a₄₄ && l₄₅) || (h₄₅ && (a₄₄ ^^ l₄₅))
  have b₆₂ := (b₆₁ && s₄₅) || (l₆₂ && (b₆₁ ^^ s₄₅))
  have A₄₇ := (A₄₆ && L₄₇) || (H₄₇ && (A₄₆ ^^ L₄₇))
  have L₄₈ := H₄₈ ^^ A₄₇ ^^ S₄₈
  have l₆₃ := L₄₈ ^^ H₅₅ ^^ H₁₂
  have h₆₃ := l₆₃ ^^ H₂₇
  have s₄₆ := l₆₃ ^^ b₆₂ ^^ ω 63
  have H₁₀ := a₄₅ ^^ s₄₆
  have h₄₆ := l₄₆ ^^ H₁₀
  (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, l₃₆, l₃₀,
    l₀, h₃₀, h₀, l₄₇, h₅₁, l₁, l₂, l₃,
    l₃₁, h₃₁, l₃₂, h₃₂, l₄₈, h₄₈, l₄₉, h₄₉,
    l₁₅, h₁₅, l₃₃, l₅₀, h₅₀, l₄, l₅, h₅,
    l₅₂, h₅₂, l₁₆, h₁₆, l₃₄, h₃₄, l₁₇, h₁₇,
    l₁₈, h₂, l₆, h₁₈, l₃₅, h₃₅, l₅₃, h₅₃,
    l₇, h₁₉, l₅₄, h₅₄, h₂₀, l₈, h₆, h₇,
    h₈, l₂₀, l₃₇, h₃₇, h₃, l₅₅, h₅₅, l₉,
    h₉, h₂₁, l₂₁, l₃₈, h₃₈, h₄, l₅₆, h₅₆,
    l₁₀, h₁₀, l₂₂, l₂₃, l₂₄, l₂₅, l₂₆, l₂₇,
    l₂₈, h₂₂, l₃₉, h₃₉, l₅₇, h₅₇, l₁₁, h₁₁,
    l₂₉, h₂₉, h₂₃, l₄₀, h₄₀, h₂₄, l₄₁, h₂₅,
    l₄₂, h₂₆, l₄₃, h₂₇, l₄₄, h₂₈, l₄₅, l₄₆,
    h₄₁, l₅₈, h₅₈, l₁₂, h₁₂, h₄₂, l₅₉, h₅₉,
    l₁₃, h₁₃, h₄₃, l₆₀, h₆₀, l₁₄, h₁₄, h₄₄,
    l₆₁, h₆₁, h₄₅, l₆₂, h₆₂, l₆₃, h₆₃, h₄₆
  )

@[expose] public def reconstruct (ω Ω : BitVec 64) (g : BitVec nGuess) : BitVec 64 × BitVec 64 :=
  let ω := ω.getLsbD
  let Ω := Ω.getLsbD
  let g := g.getLsbD
  let (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, L₅₀, L₄₀,
    L₃₉, L₃₃, L₃₂, L₁₅, H₆₀, H₅₈, H₄₅, H₄₃,
    H₄₁, H₁₈, H₁₆, H₁₂, H₀, a₁₄, s₆₃, s₃₅,
    s₀, A₃₂, A₁₄, S₄₈, S₁₈, B₄₉, B₃₁, B₁₄,
    H₂₈, l₃₆, l₃₀, l₀, h₃₀, h₀, H₁₁, l₄₇,
    L₃₆, H₃₉, S₆₂, S₃₃, H₃₃, S₁₅, H₁₅, h₅₁,
    H₅₉, l₁, H₂₉, s₁, a₁, l₂, L₅₁, l₃,
    L₅₂, b₃, l₃₁, h₃₁, s₃₂, l₃₂, h₃₂, L₁₇,
    a₃₂, b₃₂, l₄₈, h₄₈, b₄₈, l₄₉, h₄₉, a₄₉,
    H₁₄, H₅₇
  ) := reconstructStage0 ω Ω g
  let (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, L₅₀, L₄₀,
    L₃₉, L₃₂, H₆₀, H₅₈, H₄₅, H₄₁, H₁₈, H₁₂,
    H₀, S₄₈, S₁₈, B₄₉, H₂₈, l₃₆, l₃₀, l₀,
    h₃₀, h₀, H₁₁, l₄₇, L₃₆, H₃₉, S₆₂, S₃₃,
    H₃₃, h₅₁, H₅₉, l₁, H₂₉, l₂, L₅₁, l₃,
    L₅₂, l₃₁, h₃₁, l₃₂, h₃₂, l₄₈, h₄₈, l₄₉,
    h₄₉, H₅₇, A₃₃, S₆₃, l₁₅, h₁₅, S₄₇, l₃₃,
    H₆₁, l₅₀, h₅₀, H₄₀, a₃₃, l₄, l₅, h₅,
    L₅₄, s₃₄, H₆₂, L₃₄, l₅₂, h₅₂, b₅₂, A₀,
    L₁, l₁₆, h₁₆, l₃₄, h₃₄, H₆₃, l₁₇, h₁₇,
    l₁₈, H₃₀, h₂, L₂, a₂, b₁₉, b₃₄, B₂,
    B₁₇, B₃₃, S₁₇, l₆, L₅₃, b₆, A₁₇, L₁₈,
    H₄₆, h₁₈, s₁₈, l₃₅, h₃₅, S₁, H₁, L₃₇,
    a₁₈, a₃₅, s₃₆, l₅₃, h₅₃, a₃₆, s₃₇, a₅₃
  ) := reconstructStage1 ω Ω l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁
    L₅₀ L₄₀ L₃₉ L₃₃ L₃₂ L₁₅ H₆₀ H₅₈
    H₄₅ H₄₃ H₄₁ H₁₈ H₁₆ H₁₂ H₀ a₁₄
    s₆₃ s₃₅ s₀ A₃₂ A₁₄ S₄₈ S₁₈ B₄₉
    B₃₁ B₁₄ H₂₈ l₃₆ l₃₀ l₀ h₃₀ h₀
    H₁₁ l₄₇ L₃₆ H₃₉ S₆₂ S₃₃ H₃₃ S₁₅
    H₁₅ h₅₁ H₅₉ l₁ H₂₉ s₁ a₁ l₂
    L₅₁ l₃ L₅₂ b₃ l₃₁ h₃₁ s₃₂ l₃₂
    h₃₂ L₁₇ a₃₂ b₃₂ l₄₈ h₄₈ b₄₈ l₄₉
    h₄₉ a₄₉ H₁₄ H₅₇
  let (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, L₅₀, L₄₀,
    L₃₉, L₃₂, H₆₀, H₅₈, H₄₁, H₁₈, H₁₂, H₀,
    S₄₈, H₂₈, l₃₆, l₃₀, l₀, h₃₀, h₀, H₁₁,
    l₄₇, S₆₂, H₃₃, h₅₁, H₅₉, l₁, H₂₉, l₂,
    L₅₁, l₃, L₅₂, l₃₁, h₃₁, l₃₂, h₃₂, l₄₈,
    h₄₈, l₄₉, h₄₉, H₅₇, S₆₃, l₁₅, h₁₅, S₄₇,
    l₃₃, H₆₁, l₅₀, h₅₀, H₄₀, a₃₃, l₄, l₅,
    h₅, L₅₄, s₃₄, H₆₂, l₅₂, h₅₂, l₁₆, h₁₆,
    l₃₄, h₃₄, H₆₃, l₁₇, h₁₇, l₁₈, H₃₀, h₂,
    B₂, l₆, L₅₃, H₄₆, h₁₈, l₃₅, h₃₅, H₁,
    a₃₅, s₃₆, l₅₃, h₅₃, l₇, H₄₇, h₁₉, b₃₆,
    l₅₄, H₃, h₅₄, b₅₄, H₂, A₂, B₁₉, h₂₀,
    L₃₅, H₄₂, l₈, L₅₅, A₁₉, S₂₀, S₂₁, S₂₂,
    S₂₃, B₄₀, H₃₄, h₆, H₃₅, h₇, H₃₆, h₈,
    H₃₇, H₃₈, A₃₈, S₃₉, A₃₉, S₄₀, B₅₅, L₅₆,
    H₂₀, L₂₀, H₄₈, l₂₀, L₅, s₂₀, l₃₇, h₃₇,
    S₃, L₃, H₃₁, h₃, S₅₀, a₃, a₂₀, a₃₇,
    s₃₈, l₅₅, h₅₅, H₄, a₅₅, l₉, h₉, b₉,
    b₂₀
  ) := reconstructStage2 ω Ω l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁
    L₅₀ L₄₀ L₃₉ L₃₂ H₆₀ H₅₈ H₄₅ H₄₁
    H₁₈ H₁₂ H₀ S₄₈ S₁₈ B₄₉ H₂₈ l₃₆
    l₃₀ l₀ h₃₀ h₀ H₁₁ l₄₇ L₃₆ H₃₉
    S₆₂ S₃₃ H₃₃ h₅₁ H₅₉ l₁ H₂₉ l₂
    L₅₁ l₃ L₅₂ l₃₁ h₃₁ l₃₂ h₃₂ l₄₈
    h₄₈ l₄₉ h₄₉ H₅₇ A₃₃ S₆₃ l₁₅ h₁₅
    S₄₇ l₃₃ H₆₁ l₅₀ h₅₀ H₄₀ a₃₃ l₄
    l₅ h₅ L₅₄ s₃₄ H₆₂ L₃₄ l₅₂ h₅₂
    b₅₂ A₀ L₁ l₁₆ h₁₆ l₃₄ h₃₄ H₆₃
    l₁₇ h₁₇ l₁₈ H₃₀ h₂ L₂ a₂ b₁₉
    b₃₄ B₂ B₁₇ B₃₃ S₁₇ l₆ L₅₃ b₆
    A₁₇ L₁₈ H₄₆ h₁₈ s₁₈ l₃₅ h₃₅ S₁
    H₁ L₃₇ a₁₈ a₃₅ s₃₆ l₅₃ h₅₃ a₃₆
    s₃₇ a₅₃
  let (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, L₅₀, H₆₀,
    H₅₈, H₁₈, H₁₂, S₄₈, l₃₆, l₃₀, l₀, h₃₀,
    h₀, H₁₁, l₄₇, S₆₂, H₃₃, h₅₁, H₅₉, l₁,
    l₂, L₅₁, l₃, L₅₂, l₃₁, h₃₁, l₃₂, h₃₂,
    l₄₈, h₄₈, l₄₉, h₄₉, H₅₇, S₆₃, l₁₅, h₁₅,
    S₄₇, l₃₃, H₆₁, l₅₀, h₅₀, H₄₀, a₃₃, l₄,
    l₅, h₅, L₅₄, s₃₄, H₆₂, l₅₂, h₅₂, l₁₆,
    h₁₆, l₃₄, h₃₄, H₆₃, l₁₇, h₁₇, l₁₈, H₃₀,
    h₂, l₆, L₅₃, h₁₈, l₃₅, h₃₅, H₁, a₃₅,
    s₃₆, l₅₃, h₅₃, l₇, H₄₇, h₁₉, l₅₄, H₃,
    h₅₄, H₂, h₂₀, L₃₅, H₄₂, l₈, L₅₅, S₂₃,
    B₄₀, h₆, h₇, H₃₆, h₈, H₃₇, L₅₆, H₂₀,
    H₄₈, l₂₀, L₅, l₃₇, h₃₇, H₃₁, h₃, l₅₅,
    h₅₅, H₄, l₉, h₉, h₂₁, L₅₇, l₂₁, L₆,
    l₃₈, h₃₈, H₃₂, h₄, S₅₁, l₅₆, h₅₆, a₅₆,
    l₁₀, h₁₀, a₁₀, s₁₁, b₁₀, l₂₂, L₇, l₂₃,
    L₈, l₂₄, l₂₅, l₂₆, l₂₇, L₁₂, l₂₈, L₁₃,
    b₂₈, b₃₈, b₅₆, A₄, A₂₁, S₅₂, S₅₃, S₅₄,
    S₅₅, S₅₆, S₅₇, A₅₆, A₅₇, L₅₈, H₂₂, L₂₂,
    H₅₀, h₂₂, s₂₂, l₃₉, A₄₉, h₃₉, a₂₂, a₃₉,
    s₄₀
  ) := reconstructStage3 ω Ω l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁
    L₅₀ L₄₀ L₃₉ L₃₂ H₆₀ H₅₈ H₄₁ H₁₈
    H₁₂ H₀ S₄₈ H₂₈ l₃₆ l₃₀ l₀ h₃₀
    h₀ H₁₁ l₄₇ S₆₂ H₃₃ h₅₁ H₅₉ l₁
    H₂₉ l₂ L₅₁ l₃ L₅₂ l₃₁ h₃₁ l₃₂
    h₃₂ l₄₈ h₄₈ l₄₉ h₄₉ H₅₇ S₆₃ l₁₅
    h₁₅ S₄₇ l₃₃ H₆₁ l₅₀ h₅₀ H₄₀ a₃₃
    l₄ l₅ h₅ L₅₄ s₃₄ H₆₂ l₅₂ h₅₂
    l₁₆ h₁₆ l₃₄ h₃₄ H₆₃ l₁₇ h₁₇ l₁₈
    H₃₀ h₂ B₂ l₆ L₅₃ H₄₆ h₁₈ l₃₅
    h₃₅ H₁ a₃₅ s₃₆ l₅₃ h₅₃ l₇ H₄₇
    h₁₉ b₃₆ l₅₄ H₃ h₅₄ b₅₄ H₂ A₂
    B₁₉ h₂₀ L₃₅ H₄₂ l₈ L₅₅ A₁₉ S₂₀
    S₂₁ S₂₂ S₂₃ B₄₀ H₃₄ h₆ H₃₅ h₇
    H₃₆ h₈ H₃₇ H₃₈ A₃₈ S₃₉ A₃₉ S₄₀
    B₅₅ L₅₆ H₂₀ L₂₀ H₄₈ l₂₀ L₅ s₂₀
    l₃₇ h₃₇ S₃ L₃ H₃₁ h₃ S₅₀ a₃
    a₂₀ a₃₇ s₃₈ l₅₅ h₅₅ H₄ a₅₅ l₉
    h₉ b₉ b₂₀
  let (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, H₁₂, S₄₈,
    l₃₆, l₃₀, l₀, h₃₀, h₀, H₁₁, l₄₇, H₃₃,
    h₅₁, l₁, l₂, l₃, l₃₁, h₃₁, l₃₂, h₃₂,
    l₄₈, h₄₈, l₄₉, h₄₉, l₁₅, h₁₅, S₄₇, l₃₃,
    l₅₀, h₅₀, l₄, l₅, h₅, l₅₂, h₅₂, l₁₆,
    h₁₆, l₃₄, h₃₄, l₁₇, h₁₇, l₁₈, h₂, l₆,
    h₁₈, l₃₅, h₃₅, l₅₃, h₅₃, l₇, H₄₇, h₁₉,
    l₅₄, h₅₄, h₂₀, H₄₂, l₈, h₆, h₇, H₃₆,
    h₈, H₃₇, H₄₈, l₂₀, l₃₇, h₃₇, H₃₁, h₃,
    l₅₅, h₅₅, l₉, h₉, h₂₁, l₂₁, L₆, l₃₈,
    h₃₈, H₃₂, h₄, l₅₆, h₅₆, l₁₀, h₁₀, l₂₂,
    L₇, l₂₃, L₈, l₂₄, l₂₅, l₂₆, l₂₇, l₂₈,
    L₁₃, h₂₂, l₃₉, h₃₉, l₅₇, h₅₇, l₁₁, h₁₁,
    l₂₉, h₂₉, h₂₃, L₂₃, l₄₀, H₂₃, h₄₀, H₅₂,
    h₂₄, l₄₁, L₂₄, H₅₃, h₂₅, l₄₂, L₂₅, H₅₄,
    h₂₆, l₄₃, H₅₅, h₂₇, l₄₄, h₂₈, l₄₅, l₄₆,
    H₂₄, H₅, h₄₁, l₅₈, h₅₈, a₄₁, a₅₈, l₁₂,
    h₁₂, b₁₂, b₅₈, A₅, H₂₅, L₆₂, L₆₃, B₂₂,
    S₆
  ) := reconstructStage4 ω Ω l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁
    L₅₀ H₆₀ H₅₈ H₁₈ H₁₂ S₄₈ l₃₆ l₃₀
    l₀ h₃₀ h₀ H₁₁ l₄₇ S₆₂ H₃₃ h₅₁
    H₅₉ l₁ l₂ L₅₁ l₃ L₅₂ l₃₁ h₃₁
    l₃₂ h₃₂ l₄₈ h₄₈ l₄₉ h₄₉ H₅₇ S₆₃
    l₁₅ h₁₅ S₄₇ l₃₃ H₆₁ l₅₀ h₅₀ H₄₀
    a₃₃ l₄ l₅ h₅ L₅₄ s₃₄ H₆₂ l₅₂
    h₅₂ l₁₆ h₁₆ l₃₄ h₃₄ H₆₃ l₁₇ h₁₇
    l₁₈ H₃₀ h₂ l₆ L₅₃ h₁₈ l₃₅ h₃₅
    H₁ a₃₅ s₃₆ l₅₃ h₅₃ l₇ H₄₇ h₁₉
    l₅₄ H₃ h₅₄ H₂ h₂₀ L₃₅ H₄₂ l₈
    L₅₅ S₂₃ B₄₀ h₆ h₇ H₃₆ h₈ H₃₇
    L₅₆ H₂₀ H₄₈ l₂₀ L₅ l₃₇ h₃₇ H₃₁
    h₃ l₅₅ h₅₅ H₄ l₉ h₉ h₂₁ L₅₇
    l₂₁ L₆ l₃₈ h₃₈ H₃₂ h₄ S₅₁ l₅₆
    h₅₆ a₅₆ l₁₀ h₁₀ a₁₀ s₁₁ b₁₀ l₂₂
    L₇ l₂₃ L₈ l₂₄ l₂₅ l₂₆ l₂₇ L₁₂
    l₂₈ L₁₃ b₂₈ b₃₈ b₅₆ A₄ A₂₁ S₅₂
    S₅₃ S₅₄ S₅₅ S₅₆ S₅₇ A₅₆ A₅₇ L₅₈
    H₂₂ L₂₂ H₅₀ h₂₂ s₂₂ l₃₉ A₄₉ h₃₉
    a₂₂ a₃₉ s₄₀
  let (
    l₅₁, l₁₉, h₄₇, h₃₆, h₃₃, h₁, l₃₆, l₃₀,
    l₀, h₃₀, h₀, l₄₇, h₅₁, l₁, l₂, l₃,
    l₃₁, h₃₁, l₃₂, h₃₂, l₄₈, h₄₈, l₄₉, h₄₉,
    l₁₅, h₁₅, l₃₃, l₅₀, h₅₀, l₄, l₅, h₅,
    l₅₂, h₅₂, l₁₆, h₁₆, l₃₄, h₃₄, l₁₇, h₁₇,
    l₁₈, h₂, l₆, h₁₈, l₃₅, h₃₅, l₅₃, h₅₃,
    l₇, h₁₉, l₅₄, h₅₄, h₂₀, l₈, h₆, h₇,
    h₈, l₂₀, l₃₇, h₃₇, h₃, l₅₅, h₅₅, l₉,
    h₉, h₂₁, l₂₁, l₃₈, h₃₈, h₄, l₅₆, h₅₆,
    l₁₀, h₁₀, l₂₂, l₂₃, l₂₄, l₂₅, l₂₆, l₂₇,
    l₂₈, h₂₂, l₃₉, h₃₉, l₅₇, h₅₇, l₁₁, h₁₁,
    l₂₉, h₂₉, h₂₃, l₄₀, h₄₀, h₂₄, l₄₁, h₂₅,
    l₄₂, h₂₆, l₄₃, h₂₇, l₄₄, h₂₈, l₄₅, l₄₆,
    h₄₁, l₅₈, h₅₈, l₁₂, h₁₂, h₄₂, l₅₉, h₅₉,
    l₁₃, h₁₃, h₄₃, l₆₀, h₆₀, l₁₄, h₁₄, h₄₄,
    l₆₁, h₆₁, h₄₅, l₆₂, h₆₂, l₆₃, h₆₃, h₄₆
  ) := reconstructStage5 ω Ω l₅₁ l₁₉ h₄₇ h₃₆ h₃₃ h₁
    H₁₂ S₄₈ l₃₆ l₃₀ l₀ h₃₀ h₀ H₁₁
    l₄₇ H₃₃ h₅₁ l₁ l₂ l₃ l₃₁ h₃₁
    l₃₂ h₃₂ l₄₈ h₄₈ l₄₉ h₄₉ l₁₅ h₁₅
    S₄₇ l₃₃ l₅₀ h₅₀ l₄ l₅ h₅ l₅₂
    h₅₂ l₁₆ h₁₆ l₃₄ h₃₄ l₁₇ h₁₇ l₁₈
    h₂ l₆ h₁₈ l₃₅ h₃₅ l₅₃ h₅₃ l₇
    H₄₇ h₁₉ l₅₄ h₅₄ h₂₀ H₄₂ l₈ h₆
    h₇ H₃₆ h₈ H₃₇ H₄₈ l₂₀ l₃₇ h₃₇
    H₃₁ h₃ l₅₅ h₅₅ l₉ h₉ h₂₁ l₂₁
    L₆ l₃₈ h₃₈ H₃₂ h₄ l₅₆ h₅₆ l₁₀
    h₁₀ l₂₂ L₇ l₂₃ L₈ l₂₄ l₂₅ l₂₆
    l₂₇ l₂₈ L₁₃ h₂₂ l₃₉ h₃₉ l₅₇ h₅₇
    l₁₁ h₁₁ l₂₉ h₂₉ h₂₃ L₂₃ l₄₀ H₂₃
    h₄₀ H₅₂ h₂₄ l₄₁ L₂₄ H₅₃ h₂₅ l₄₂
    L₂₅ H₅₄ h₂₆ l₄₃ H₅₅ h₂₇ l₄₄ h₂₈
    l₄₅ l₄₆ H₂₄ H₅ h₄₁ l₅₈ h₅₈ a₄₁
    a₅₈ l₁₂ h₁₂ b₁₂ b₅₈ A₅ H₂₅ L₆₂
    L₆₃ B₂₂ S₆
  (pack8 l₅₆ l₅₇ l₅₈ l₅₉ l₆₀ l₆₁ l₆₂ l₆₃ ++
   pack8 l₄₈ l₄₉ l₅₀ l₅₁ l₅₂ l₅₃ l₅₄ l₅₅ ++
   pack8 l₄₀ l₄₁ l₄₂ l₄₃ l₄₄ l₄₅ l₄₆ l₄₇ ++
   pack8 l₃₂ l₃₃ l₃₄ l₃₅ l₃₆ l₃₇ l₃₈ l₃₉ ++
   pack8 l₂₄ l₂₅ l₂₆ l₂₇ l₂₈ l₂₉ l₃₀ l₃₁ ++
   pack8 l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ l₂₃ ++
   pack8 l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ ++
   pack8 l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇,
   pack8 h₅₆ h₅₇ h₅₈ h₅₉ h₆₀ h₆₁ h₆₂ h₆₃ ++
   pack8 h₄₈ h₄₉ h₅₀ h₅₁ h₅₂ h₅₃ h₅₄ h₅₅ ++
   pack8 h₄₀ h₄₁ h₄₂ h₄₃ h₄₄ h₄₅ h₄₆ h₄₇ ++
   pack8 h₃₂ h₃₃ h₃₄ h₃₅ h₃₆ h₃₇ h₃₈ h₃₉ ++
   pack8 h₂₄ h₂₅ h₂₆ h₂₇ h₂₈ h₂₉ h₃₀ h₃₁ ++
   pack8 h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ ++
   pack8 h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ ++
   pack8 h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇)

