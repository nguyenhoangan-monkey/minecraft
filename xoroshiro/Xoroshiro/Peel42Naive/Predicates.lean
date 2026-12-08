module

public import Xoroshiro.Peel42Naive.Helpers

@[expose] public section

/-- Used when `u` and `u₀` share tag bits 0..1 (`lo[42..43]` match): locks 10 bits `(base - u)[11..20]`. -/
@[irreducible] def tight44 (base u₀ u : BitVec 22) (tLo low : BitVec 42) : Prop :=
  let lo   := stateLo u low
  let t    := stateT base u tLo low
  let t₀   := stateT base u₀ tLo low
  let s₀   := stateNextLo base u₀ tLo low + stateNextHi base u₀ tLo low
  let hi10 := BitVec.extractLsb' 36 10 t₀ ^^^ BitVec.extractLsb' 36 10 lo
  BitVec.extractLsb' 36 10 t = BitVec.extractLsb' 36 10 t₀ ∧
  BitVec.extractLsb' 19 8 t  = BitVec.extractLsb' 19 8 t₀ ∧
  BitVec.extractLsb' 11 10 (base - u) =
    hi10 + BitVec.extractLsb' 36 10 lo + (borrow36 base u tLo low).setWidth 10 ∧
  peeledS47_63 base u₀ u tLo low (BitVec.extractLsb' 19 7 t₀) = BitVec.extractLsb' 47 17 s₀

/-- Used when `u` and `u₀` share tag bit 0 (`lo[42]` matches): locks 9 bits `(base - u)[11..19]`. -/
@[irreducible] def tight43 (base u₀ u : BitVec 22) (tLo low : BitVec 42) : Prop :=
  let lo  := stateLo u low
  let t   := stateT base u tLo low
  let t₀  := stateT base u₀ tLo low
  let s₀  := stateNextLo base u₀ tLo low + stateNextHi base u₀ tLo low
  let hi9 := BitVec.extractLsb' 36 9 t₀ ^^^ BitVec.extractLsb' 36 9 lo
  BitVec.extractLsb' 36 9 t = BitVec.extractLsb' 36 9 t₀ ∧
  BitVec.extractLsb' 19 7 t = BitVec.extractLsb' 19 7 t₀ ∧
  BitVec.extractLsb' 11 9 (base - u) =
    hi9 + BitVec.extractLsb' 36 9 lo + (borrow36 base u tLo low).setWidth 9 ∧
  peeledS47_63 base u₀ u tLo low (BitVec.extractLsb' 19 7 t₀) = BitVec.extractLsb' 47 17 s₀

/-- Used when `u` and `u₀` have opposite parity on tag bit 0 (`lo[42]` flips):
    `t[44]` and `t[25]` deterministically flip, locking 9 bits `(base - u)[11..19]`. -/
@[irreducible] def tight42 (base u₀ u : BitVec 22) (tLo low : BitVec 42) : Prop :=
  let lo   := stateLo u low
  let t    := stateT base u tLo low
  let t₀   := stateT base u₀ tLo low
  let s₀   := stateNextLo base u₀ tLo low + stateNextHi base u₀ tLo low
  let t36_44_exp := BitVec.extractLsb' 36 9 t₀ ^^^ (1#9 <<< 8)
  let t19_25_exp := BitVec.extractLsb' 19 7 t₀ ^^^ (1#7 <<< 6)
  let hi9  := t36_44_exp ^^^ BitVec.extractLsb' 36 9 lo
  BitVec.extractLsb' 36 9 t = t36_44_exp ∧
  BitVec.extractLsb' 19 7 t = t19_25_exp ∧
  BitVec.extractLsb' 11 9 (base - u) =
    hi9 + BitVec.extractLsb' 36 9 lo + (borrow36 base u tLo low).setWidth 9 ∧
  peeledS47_63 base u₀ u tLo low t19_25_exp = BitVec.extractLsb' 47 17 s₀

/-- Adaptive pair predicate: dispatches to the tightest valid peel42 per pair in `WithAllP`. -/
@[irreducible] def peel42 (base u₀ u : BitVec 22) (tLo low : BitVec 42) : Prop :=
  if BitVec.extractLsb' 0 2 u = BitVec.extractLsb' 0 2 u₀ then
    tight44 base u₀ u tLo low
  else if BitVec.extractLsb' 0 1 u = BitVec.extractLsb' 0 1 u₀ then
    tight43 base u₀ u tLo low
  else
    tight42 base u₀ u tLo low

end
