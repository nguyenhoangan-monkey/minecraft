module

import Std.Tactic.BVDecide
public import Xoroshiro.Pseudogravity
public import Xoroshiro.WorldToDecoration


def reconstruct (ω Ω : u64) (g : BitVec 40) : u64 × u64 := sorry

def bruteForcer40 (s : u64 × u64) : BitVec 40 := sorry

theorem pseudogravity_reconstruct_eq :
    ∀ s : u64 × u64,
      let (ω, Ω) := «Xoroshiro128++» s
      reconstruct ω Ω (bruteForcer40 s) = s := by
  sorry

theorem bound_of_40_bits :
    ∀ s : u64 × u64, ∃ g : BitVec 40,
      let (ω, Ω) := «Xoroshiro128++» s
      reconstruct ω Ω g = s :=
  fun s => ⟨bruteForcer40 s, pseudogravity_reconstruct_eq s⟩
