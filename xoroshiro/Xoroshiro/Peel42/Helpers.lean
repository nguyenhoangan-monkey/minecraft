module

public import Xoroshiro.SATProber

@[expose] public section

@[inline] def stateLo (u : BitVec 22) (low : BitVec 42) : Word :=
  combine 42 u low

@[inline] def stateDiff (base u : BitVec 22) (tLo : BitVec 42) : Word :=
  combine 42 (base - u) tLo

@[inline] def stateHi (base u : BitVec 22) (tLo low : BitVec 42) : Word :=
  rotl (stateDiff base u tLo) 47 - stateLo u low

@[inline] def stateT (base u : BitVec 22) (tLo low : BitVec 42) : Word :=
  stateHi base u tLo low ^^^ stateLo u low

@[inline] def stateNextLo (base u : BitVec 22) (tLo low : BitVec 42) : Word :=
  let lo := stateLo u low
  let t  := stateT base u tLo low
  rotl lo 49 ^^^ t ^^^ (t <<< 21)

@[inline] def stateNextHi (base u : BitVec 22) (tLo low : BitVec 42) : Word :=
  rotl (stateT base u tLo low) 28

/-- 1-bit borrow into bit 36 of `rotl(diff, 47) - lo` (= carry out of bit 35 of `hi + lo`). -/
@[inline] def borrow36 (base u : BitVec 22) (tLo low : BitVec 42) : BitVec 1 :=
  let lo := stateLo u low
  let hi := stateHi base u tLo low
  BitVec.extractLsb' 36 1
    ((BitVec.extractLsb' 0 36 hi).setWidth 37 + (BitVec.extractLsb' 0 36 lo).setWidth 37)

/-- 1-bit carry into bit 47 of `nextLo + nextHi`. -/
@[inline] def carry47 (base u : BitVec 22) (tLo low : BitVec 42) : BitVec 1 :=
  let nLo := stateNextLo base u tLo low
  let nHi := stateNextHi base u tLo low
  BitVec.extractLsb' 47 1
    ((BitVec.extractLsb' 0 47 nLo).setWidth 48 + (BitVec.extractLsb' 0 47 nHi).setWidth 48)

/-- Upper-half sum `S[47..63] = (nextLo + nextHi)[47..63]` with `t[36..42]` and `t[19..25]`
    already substituted from `t₀`, severing the wire dependency on `hi[36..42]`. -/
@[inline] def peeledS47_63 (base u₀ u : BitVec 22) (tLo low : BitVec 42)
    (t19_25 : BitVec 7) : BitVec 17 :=
  let lo  := stateLo u low
  let t   := stateT base u tLo low
  let t₀  := stateT base u₀ tLo low
  let t26_42 : BitVec 17 :=
    ((BitVec.extractLsb' 36 7 t₀).setWidth 17 <<< 10) |||
    (BitVec.extractLsb' 26 10 t).setWidth 17
  let nLo47_63 : BitVec 17 :=
    BitVec.extractLsb' 47 17 (rotl lo 49) ^^^
    BitVec.extractLsb' 47 17 t ^^^
    t26_42
  let nHi47_63 : BitVec 17 :=
    ((BitVec.extractLsb' 26 10 t).setWidth 17 <<< 7) |||
    t19_25.setWidth 17
  nLo47_63 + nHi47_63 + (carry47 base u tLo low).setWidth 17

end
