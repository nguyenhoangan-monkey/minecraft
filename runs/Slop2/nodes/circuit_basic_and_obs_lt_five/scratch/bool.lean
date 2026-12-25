import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR

def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

def obsXorList {α : Type} (o : α → Fin 64 → Bool) (L : List (Fin 64)) (b : Bool) (x : α) : Bool :=
  L.foldr (fun i acc => o x i ^^ acc) b

def GateOver {α : Type} (Arg : (α → Bool) → Prop) (F : α → Bool) : Prop :=
  (∃ b : Bool, ∀ x, F x = b) ∨
  ∃ (isXor : Bool) (u v : α → Bool), Arg u ∧ Arg v ∧ ∀ x, F x = boolBin isXor (u x) (v x)

def ObsShapeA {α : Type} (o : α → Fin 64 → Bool) (G : α → Bool) : Prop :=
  (∃ b : Bool, ∀ x, G x = b) ∨
  (∃ p q : Fin 64, ∀ x, G x = (o x p ^^ o x q)) ∨
  (∃ p : Fin 64, ∀ x, o x p = false → G x = false)

def ObsShapeB {α : Type} (o : α → Fin 64 → Bool) (F0 F1 : α → Bool) : Prop :=
  ObsShapeA o F1 ∨ ∃ i : Fin 64, ∀ x, F1 x = (o x i ^^ F0 x)

def ObsShape3 {α : Type} (o : α → Fin 64 → Bool) (F : α → Bool) : Prop :=
  (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 4 ∧ ∀ x, F x = obsXorList o L b x) ∨
  (∃ (a : Fin 64) (L : List (Fin 64)) (b : Bool),
      (L.length ≤ 1 ∨ (L.length = 2 ∧ b = false)) ∧
      ∀ x, o x a = false → F x = obsXorList o L b x) ∨
  (∃ a a' : Fin 64, ∀ x, o x a = false → o x a' = false → F x = false)

theorem boolpart (o : u64 → Fin 64 → Bool) : True := by
  -- shape of a first gate
  have hA_of_gate : ∀ F0 : u64 → Bool,
      GateOver (fun u => ∃ i : Fin 64, u = fun w => o w i) F0 → ObsShapeA o F0 := by
    rintro F0 (⟨b, hb⟩ | ⟨isXor, u, v, ⟨p, rfl⟩, ⟨q, rfl⟩, h⟩)
    · exact Or.inl ⟨b, hb⟩
    · cases isXor
      · exact Or.inr (Or.inr ⟨p, fun w hw => by simp [h, boolBin, hw]⟩)
      · exact Or.inr (Or.inl ⟨p, q, fun w => by simp [h, boolBin]⟩)
  -- shape of a second gate
  have hB_of_gate : ∀ F0 F1 : u64 → Bool, ObsShapeA o F0 →
      GateOver (fun u => (∃ i : Fin 64, u = fun w => o w i) ∨ u = F0) F1 → ObsShapeB o F0 F1 := by
    rintro F0 F1 hA (⟨b, hb⟩ | ⟨isXor, u, v, hu, hv, h⟩)
    · exact Or.inl (Or.inl ⟨b, hb⟩)
    · rcases hu with ⟨i, rfl⟩ | hu <;> rcases hv with ⟨j, rfl⟩ | hv
      · cases isXor
        · exact Or.inl (Or.inr (Or.inr ⟨i, fun w hw => by simp [h, boolBin, hw]⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨i, j, fun w => by simp [h, boolBin]⟩))
      · rw [hv] at h
        cases isXor
        · exact Or.inl (Or.inr (Or.inr ⟨i, fun w hw => by simp [h, boolBin, hw]⟩))
        · exact Or.inr ⟨i, fun w => by simp [h, boolBin]⟩
      · rw [hu] at h
        cases isXor
        · exact Or.inl (Or.inr (Or.inr ⟨j, fun w hw => by simp [h, boolBin, hw]⟩))
        · exact Or.inr ⟨j, fun w => by simp [h, boolBin, Bool.xor_comm]⟩
      · rw [hu, hv] at h
        cases isXor
        · have hF : F1 = F0 := funext fun w => by simp [h, boolBin]
          rw [hF]
          exact Or.inl hA
        · exact Or.inl (Or.inl ⟨false, fun w => by simp [h, boolBin]⟩)
  -- a first-gate shape is a three-clause shape
  have hS_of_A : ∀ G : u64 → Bool, ObsShapeA o G → ObsShape3 o G := by
    rintro G (⟨b, hb⟩ | ⟨p, q, hpq⟩ | ⟨p, hp⟩)
    · exact Or.inl ⟨[], b, by simp, fun w => by simp [obsXorList, hb]⟩
    · exact Or.inl ⟨[p, q], false, by simp, fun w => by simp [obsXorList, hpq]⟩
    · exact Or.inr (Or.inr ⟨p, p, fun w hw _ => hp w hw⟩)
  -- a second-gate shape is a three-clause shape
  have hS_of_B : ∀ F0 F1 : u64 → Bool, ObsShapeA o F0 → ObsShapeB o F0 F1 → ObsShape3 o F1 := by
    rintro F0 F1 hA (hB | ⟨i, hi⟩)
    · exact hS_of_A F1 hB
    · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
      · exact Or.inl ⟨[i], b0, by simp, fun w => by simp [obsXorList, hi, h0]⟩
      · exact Or.inl ⟨[i, p, q], false, by simp, fun w => by simp [obsXorList, hi, h0]⟩
      · exact Or.inr (Or.inl ⟨p, [i], false, Or.inl (by simp),
          fun w hw => by simp [obsXorList, hi, h0 w hw]⟩)
  -- final AND gate
  have hS_and : ∀ F0 F1 u v : u64 → Bool, ObsShapeA o F0 → ObsShapeB o F0 F1 →
      ((∃ i : Fin 64, u = fun w => o w i) ∨ u = F0 ∨ u = F1) →
      ((∃ i : Fin 64, v = fun w => o w i) ∨ v = F0 ∨ v = F1) →
      ObsShape3 o (fun w => u w && v w) := by
    intro F0 F1 u v hA hB hu hv
    rcases hu with ⟨a, rfl⟩ | hu
    · exact Or.inr (Or.inr ⟨a, a, fun w hw _ => by simp [hw]⟩)
    rcases hv with ⟨a, rfl⟩ | hv
    · exact Or.inr (Or.inr ⟨a, a, fun w hw _ => by simp [hw]⟩)
    have h01 : ObsShape3 o (fun w => F0 w && F1 w) := by
      rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
      · cases b0
        · exact Or.inl ⟨[], false, by simp, fun w => by simp [obsXorList, h0]⟩
        · have hF : (fun w => F0 w && F1 w) = F1 := funext fun w => by simp [h0]
          rw [hF]
          exact hS_of_B F0 F1 (Or.inl ⟨true, h0⟩) hB
      · exact Or.inr (Or.inr ⟨p, q, fun w hp hq => by simp [h0, hp, hq]⟩)
      · exact Or.inr (Or.inr ⟨p, p, fun w hp _ => by simp [h0 w hp]⟩)
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · have hF : (fun w => F0 w && F0 w) = F0 := funext fun w => Bool.and_self _
      rw [hF]
      exact hS_of_A F0 hA
    · exact h01
    · have hF : (fun w => F1 w && F0 w) = fun w => F0 w && F1 w :=
        funext fun w => Bool.and_comm _ _
      rw [hF]
      exact h01
    · have hF : (fun w => F1 w && F1 w) = F1 := funext fun w => Bool.and_self _
      rw [hF]
      exact hS_of_B F0 F1 hA hB
  -- final XOR gate
  have hS_xor : ∀ F0 F1 u v : u64 → Bool, ObsShapeA o F0 → ObsShapeB o F0 F1 →
      ((∃ i : Fin 64, u = fun w => o w i) ∨ u = F0 ∨ u = F1) →
      ((∃ i : Fin 64, v = fun w => o w i) ∨ v = F0 ∨ v = F1) →
      ObsShape3 o (fun w => u w ^^ v w) := by
    intro F0 F1 u v hA hB hu hv
    -- `o_m ⊕ F0`
    have hO0 : ∀ m : Fin 64, ObsShape3 o (fun w => o w m ^^ F0 w) := by
      intro m
      rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
      · exact Or.inl ⟨[m], b0, by simp, fun w => by simp [obsXorList, h0]⟩
      · exact Or.inl ⟨[m, p, q], false, by simp, fun w => by simp [obsXorList, h0]⟩
      · exact Or.inr (Or.inl ⟨p, [m], false, Or.inl (by simp),
          fun w hw => by simp [obsXorList, h0 w hw]⟩)
    -- `o_m ⊕ F1`
    have hO1 : ∀ m : Fin 64, ObsShape3 o (fun w => o w m ^^ F1 w) := by
      intro m
      rcases hB with (⟨b1, h1⟩ | ⟨i, j, h1⟩ | ⟨a, h1⟩) | ⟨i, h1⟩
      · exact Or.inl ⟨[m], b1, by simp, fun w => by simp [obsXorList, h1]⟩
      · exact Or.inl ⟨[m, i, j], false, by simp, fun w => by simp [obsXorList, h1]⟩
      · exact Or.inr (Or.inl ⟨a, [m], false, Or.inl (by simp),
          fun w hw => by simp [obsXorList, h1 w hw]⟩)
      · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
        · exact Or.inl ⟨[m, i], b0, by simp, fun w => by simp [obsXorList, h1, h0]⟩
        · exact Or.inl ⟨[m, i, p, q], false, by simp, fun w => by simp [obsXorList, h1, h0]⟩
        · exact Or.inr (Or.inl ⟨p, [m, i], false, Or.inr ⟨by simp, rfl⟩,
            fun w hw => by simp [obsXorList, h1, h0 w hw]⟩)
    -- `F0 ⊕ F1`
    have h01 : ObsShape3 o (fun w => F0 w ^^ F1 w) := by
      rcases hB with (⟨b1, h1⟩ | ⟨i, j, h1⟩ | ⟨a, h1⟩) | ⟨i, h1⟩
      · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
        · exact Or.inl ⟨[], b0 ^^ b1, by simp, fun w => by simp [obsXorList, h0, h1]⟩
        · exact Or.inl ⟨[p, q], b1, by simp, fun w => by simp [obsXorList, h0, h1]⟩
        · exact Or.inr (Or.inl ⟨p, [], b1, Or.inl (by simp),
            fun w hw => by simp [obsXorList, h0 w hw, h1]⟩)
      · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
        · exact Or.inl ⟨[i, j], b0, by simp, fun w => by
            simp [obsXorList, h0, h1, Bool.xor_comm, Bool.xor_left_comm]⟩
        · exact Or.inl ⟨[p, q, i, j], false, by simp, fun w => by simp [obsXorList, h0, h1]⟩
        · exact Or.inr (Or.inl ⟨p, [i, j], false, Or.inr ⟨by simp, rfl⟩,
            fun w hw => by simp [obsXorList, h0 w hw, h1]⟩)
      · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
        · exact Or.inr (Or.inl ⟨a, [], b0, Or.inl (by simp),
            fun w hw => by simp [obsXorList, h0, h1 w hw]⟩)
        · exact Or.inr (Or.inl ⟨a, [p, q], false, Or.inr ⟨by simp, rfl⟩,
            fun w hw => by simp [obsXorList, h0, h1 w hw]⟩)
        · exact Or.inr (Or.inr ⟨a, p, fun w ha hp => by simp [h0 w hp, h1 w ha]⟩)
      · exact Or.inl ⟨[i], false, by simp, fun w => by
          simp only [h1]; cases F0 w <;> simp [obsXorList]⟩
    rcases hu with ⟨m, rfl⟩ | hu | hu <;> rcases hv with ⟨m', rfl⟩ | hv | hv
    · exact Or.inl ⟨[m, m'], false, by simp, fun w => by simp [obsXorList]⟩
    · rw [hv]; exact hO0 m
    · rw [hv]; exact hO1 m
    · rw [hu]
      have hF : (fun w => F0 w ^^ o w m') = fun w => o w m' ^^ F0 w :=
        funext fun w => Bool.xor_comm _ _
      rw [hF]; exact hO0 m'
    · rw [hu, hv]; exact Or.inl ⟨[], false, by simp, fun w => by simp [obsXorList]⟩
    · rw [hu, hv]; exact h01
    · rw [hu]
      have hF : (fun w => F1 w ^^ o w m') = fun w => o w m' ^^ F1 w :=
        funext fun w => Bool.xor_comm _ _
      rw [hF]; exact hO1 m'
    · rw [hu, hv]
      have hF : (fun w => F1 w ^^ F0 w) = fun w => F0 w ^^ F1 w :=
        funext fun w => Bool.xor_comm _ _
      rw [hF]; exact h01
    · rw [hu, hv]; exact Or.inl ⟨[], false, by simp, fun w => by simp [obsXorList]⟩
  trivial
