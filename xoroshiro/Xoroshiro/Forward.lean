import Std.Tactic.BVDecide
import Xoroshiro.WorldToDecoration

/--
  Decomposition of Xoroshiro by PseudoGravity

  https://discord.com/channels/720723932738486323/1347548292787212310/1347625904884682753
-/
def pseudogravity_Decomposition (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) : Word × Word :=
  -- 1–2. a49.b15 = lo, c64 = hi
  let lo : Word := a49 ++ b15
  let hi : Word := c64

  -- 3. d17.e47 = a49.b15 add c64
  let sum1 : Word      := lo + hi
  let e47 : BitVec 47  := sum1.extractLsb' 0 47
  let d17 : BitVec 17  := sum1.extractLsb' 47 17

  -- 4. e47.d17 = d17.e47 rotl 17
  let rotSum1 : Word   := e47 ++ d17

  -- 5. output1 = f47.g17 = e47.d17 add a49.b15
  let out1 : Word      := rotSum1 + lo
  let g17 : BitVec 17  := out1.extractLsb' 0 17
  let f47 : BitVec 47  := out1.extractLsb' 17 47

  -- 6. h21.i7.j15.k21 = c64 xor a49.b15
  let h' : Word        := hi ^^^ lo
  let k21 : BitVec 21  := h'.extractLsb' 0 21
  let j15 : BitVec 15  := h'.extractLsb' 21 15
  let i7  : BitVec 7   := h'.extractLsb' 36 7
  let h21 : BitVec 21  := h'.extractLsb' 43 21

  -- 7. i7.j15.k21.ZEROS = h21.i7.j15.k21 lshift 21
  let zeros21 : BitVec 21 := 0
  let shiftedH' : Word    := i7 ++ j15 ++ k21 ++ zeros21

  -- 8. l43.k21 = h21.i7.j15.k21 xor i7.j15.k21.ZEROS
  let xoredH' : Word   := h' ^^^ shiftedH'
  let l43 : BitVec 43  := xoredH'.extractLsb' 21 43

  -- 9. b15.a49 = a49.b15 rotl 49
  let rotLo49 : Word   := b15 ++ a49

  -- 10. m15.n28.o21 = b15.a49 xor l43.k21
  let newLo : Word     := rotLo49 ^^^ (l43 ++ k21)
  let o21 : BitVec 21  := newLo.extractLsb' 0 21
  let n28 : BitVec 28  := newLo.extractLsb' 21 28
  let m15 : BitVec 15  := newLo.extractLsb' 49 15

  -- 11. j15.k21.h21.i7 = h21.i7.j15.k21 rotl 28
  let newHi : Word     := j15 ++ k21 ++ h21 ++ i7

  -- 12. p17.q19.r28 = m15.n28.o21 add j15.k21.h21.i7
  let sum2 : Word      := (m15 ++ n28 ++ o21) + newHi
  let r28 : BitVec 28  := sum2.extractLsb' 0 28
  let q19 : BitVec 19  := sum2.extractLsb' 28 19
  let p17 : BitVec 17  := sum2.extractLsb' 47 17

  -- 13. q19.r28.p17 = p17.q19.r28 rotl 17
  let rotSum2 : Word   := q19 ++ r28 ++ p17

  -- 14. output2 = s47.t17 = q19.r28.p17 add m15.n28.o21
  let out2 : Word      := rotSum2 + (m15 ++ n28 ++ o21)
  let t17 : BitVec 17  := out2.extractLsb' 0 17
  let s47 : BitVec 47  := out2.extractLsb' 17 47

  (f47 ++ g17, s47 ++ t17)

-- Helper lemmas isolating each pure bit-slicing identity for fast SAT solving
private theorem slice_rotl17_2 (x : Word) :
    x.extractLsb' 0 47 ++ x.extractLsb' 47 17 = rotl x 17 := by
  unfold rotl; bv_decide

private theorem slice_rotl17_3 (x : Word) :
    x.extractLsb' 28 19 ++ x.extractLsb' 0 28 ++ x.extractLsb' 47 17 = rotl x 17 := by
  unfold rotl; bv_decide

private theorem slice_reconstruct_2 (x : Word) :
    x.extractLsb' 17 47 ++ x.extractLsb' 0 17 = x := by
  bv_decide

private theorem slice_reconstruct_3 (x : Word) :
    x.extractLsb' 49 15 ++ x.extractLsb' 21 28 ++ x.extractLsb' 0 21 = x := by
  bv_decide

private theorem slice_rotl49 (a49 : BitVec 49) (b15 : BitVec 15) :
    b15 ++ a49 = rotl (a49 ++ b15) 49 := by
  unfold rotl; bv_decide

private theorem slice_lshift21_xor (h' : Word) :
    let k21 := h'.extractLsb' 0 21
    let j15 := h'.extractLsb' 21 15
    let i7  := h'.extractLsb' 36 7
    let l43 := (h' ^^^ (i7 ++ j15 ++ k21 ++ (0 : BitVec 21))).extractLsb' 21 43
    l43 ++ k21 = h' ^^^ (h' <<< 21) := by
  bv_decide

private theorem slice_rotl28 (h' : Word) :
    let k21 := h'.extractLsb' 0 21
    let j15 := h'.extractLsb' 21 15
    let i7  := h'.extractLsb' 36 7
    let h21 := h'.extractLsb' 43 21
    j15 ++ k21 ++ h21 ++ i7 = rotl h' 28 := by
  unfold rotl; bv_decide


theorem «pseudogravity_eq_Xoroshiro128++» a49 b15 c64 :
    pseudogravity_Decomposition a49 b15 c64 = «Xoroshiro128++» (a49 ++ b15) c64 := by
  simp only [
    pseudogravity_Decomposition, «Xoroshiro128++»,
    slice_rotl17_2, slice_rotl17_3,
    slice_reconstruct_2, slice_reconstruct_3,
    slice_rotl49, slice_lshift21_xor, slice_rotl28
  ]
  rw [BitVec.xor_assoc (rotl (a49 ++ b15) 49)]
