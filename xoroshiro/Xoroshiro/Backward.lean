import Mathlib.Logic.Function.Basic
import Xoroshiro.WorldToDecoration

/--
  first as a sanity check, we want to see that Xoroshiro and seed for
  chunk should be reversable. Not in a computable sense, but in a classical
  sense.

  Function.invFun is not computable.
-/

noncomputable def reversable {α β} [Nonempty α] (f : α → β) : β → α :=
  Function.invFun f

def xoroshiroStep (s : Word × Word) : Word × Word :=
  «Xoroshiro128++» s.1 s.2

theorem xoroshiro_reversible :
    ∃ rev : Word × Word → Word × Word,
      ∀ lo hi,
        xoroshiroStep (rev (xoroshiroStep (lo, hi))) = xoroshiroStep (lo, hi) := by
  refine ⟨reversable xoroshiroStep, fun lo hi => ?_⟩
  exact Function.apply_invFun_apply

theorem decorationSeed_reversible (chunkX chunkZ : Word) :
    ∃ rev : Word → Word,
      ∀ worldSeed,
        decorationSeed (rev (decorationSeed worldSeed chunkX chunkZ)) chunkX chunkZ =
          decorationSeed worldSeed chunkX chunkZ := by
  refine ⟨reversable (fun ws => decorationSeed ws chunkX chunkZ), fun worldSeed => ?_⟩
  exact Function.apply_invFun_apply
    (f := fun ws => decorationSeed ws chunkX chunkZ)
    (a := worldSeed)


--- tackling the xoroshiro inverse first
