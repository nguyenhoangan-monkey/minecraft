module

import Mathlib.Tactic.SplitIfs
import Std.Tactic.BVDecide
public import Xoroshiro.Peel42Naive.Predicates
public import Xoroshiro.SATProber

public theorem tight44_sound (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low))
    (h44 : BitVec.extractLsb' 0 2 u = BitVec.extractLsb' 0 2 u₀) :
    tight44 base u₀ u tLo low := by
  unfold tight44
  dsimp only [peeledS47_63, borrow36, carry47,
    stateLo, stateDiff, stateHi, stateT, stateNextLo, stateNextHi,
    secondOut, recoverStateFast, combine, nextLo, nextHi, xorDiff, rotl] at hout ⊢
  bv_decide

public theorem tight43_sound (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low))
    (h43 : BitVec.extractLsb' 0 1 u = BitVec.extractLsb' 0 1 u₀) :
    tight43 base u₀ u tLo low := by
  unfold tight43
  dsimp only [tight43, peeledS47_63, borrow36, carry47,
    stateLo, stateDiff, stateHi, stateT, stateNextLo, stateNextHi,
    secondOut, recoverStateFast, combine, nextLo, nextHi, xorDiff, rotl] at hout ⊢
  bv_decide

public theorem tight42_sound (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low))
    (h42 : BitVec.extractLsb' 0 1 u ≠ BitVec.extractLsb' 0 1 u₀) :
    tight42 base u₀ u tLo low := by
  unfold tight42
  dsimp only [tight42, peeledS47_63, borrow36, carry47,
    stateLo, stateDiff, stateHi, stateT, stateNextLo, stateNextHi,
    secondOut, recoverStateFast, combine, nextLo, nextHi, xorDiff, rotl] at hout ⊢
  bv_decide

public theorem sound42 (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (hout : secondOut (recoverStateFast 42 base u tLo low) =
            secondOut (recoverStateFast 42 base u₀ tLo low)) :
    peel42 base u₀ u tLo low := by
  unfold peel42
  split_ifs with h44 h43
  · exact tight44_sound base u₀ u tLo low hout h44
  · exact tight43_sound base u₀ u tLo low hout h43
  · exact tight42_sound base u₀ u tLo low hout h43
