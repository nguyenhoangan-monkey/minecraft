module

import Std.Tactic.BVDecide
public import Xoroshiro.Pseudogravity
public import Xoroshiro.WorldToDecoration

def carry64 (x y : u64) : u64 :=
  (x &&& y) ||| ((x ^^^ y) &&& ~~~(x + y))

structure Trace where
  l : u64
  h : u64
  a : u64
  s : u64
  b : u64
  ω : u64
  L : u64
  H : u64
  A : u64
  S : u64
  B : u64
  Ω : u64

def traceOf (s : u64 × u64) : Trace :=
  let (l, h) := s
  let s1 := l + h
  let a  := carry64 l h
  let r1 := rotl s1 17
  let ω  := r1 + l
  let b  := carry64 r1 l
  let t  := h ^^^ l
  let L  := rotl l 49 ^^^ t ^^^ (t <<< 21)
  let H  := rotl t 28
  let S2 := L + H
  let A  := carry64 L H
  let R2 := rotl S2 17
  let Ω  := R2 + L
  let B  := carry64 R2 L
  { l, h, a, s := s1, b, ω, L, H, A, S := S2, B, Ω }


theorem pack8_eq (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 =
      (if b7 then 1#1 else 0#1) ++ (if b6 then 1#1 else 0#1) ++
      (if b5 then 1#1 else 0#1) ++ (if b4 then 1#1 else 0#1) ++
      (if b3 then 1#1 else 0#1) ++ (if b2 then 1#1 else 0#1) ++
      (if b1 then 1#1 else 0#1) ++ (if b0 then 1#1 else 0#1) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl

theorem pack64_getLsbD (x : u64) :
    pack8 (x.getLsbD 56) (x.getLsbD 57) (x.getLsbD 58) (x.getLsbD 59)
          (x.getLsbD 60) (x.getLsbD 61) (x.getLsbD 62) (x.getLsbD 63) ++
    pack8 (x.getLsbD 48) (x.getLsbD 49) (x.getLsbD 50) (x.getLsbD 51)
          (x.getLsbD 52) (x.getLsbD 53) (x.getLsbD 54) (x.getLsbD 55) ++
    pack8 (x.getLsbD 40) (x.getLsbD 41) (x.getLsbD 42) (x.getLsbD 43)
          (x.getLsbD 44) (x.getLsbD 45) (x.getLsbD 46) (x.getLsbD 47) ++
    pack8 (x.getLsbD 32) (x.getLsbD 33) (x.getLsbD 34) (x.getLsbD 35)
          (x.getLsbD 36) (x.getLsbD 37) (x.getLsbD 38) (x.getLsbD 39) ++
    pack8 (x.getLsbD 24) (x.getLsbD 25) (x.getLsbD 26) (x.getLsbD 27)
          (x.getLsbD 28) (x.getLsbD 29) (x.getLsbD 30) (x.getLsbD 31) ++
    pack8 (x.getLsbD 16) (x.getLsbD 17) (x.getLsbD 18) (x.getLsbD 19)
          (x.getLsbD 20) (x.getLsbD 21) (x.getLsbD 22) (x.getLsbD 23) ++
    pack8 (x.getLsbD 8)  (x.getLsbD 9)  (x.getLsbD 10) (x.getLsbD 11)
          (x.getLsbD 12) (x.getLsbD 13) (x.getLsbD 14) (x.getLsbD 15) ++
    pack8 (x.getLsbD 0)  (x.getLsbD 1)  (x.getLsbD 2)  (x.getLsbD 3)
          (x.getLsbD 4)  (x.getLsbD 5)  (x.getLsbD 6)  (x.getLsbD 7) = x := by
  simp only [pack8_eq]
  bv_decide


def bruteForcer40 (s : u64 × u64) : BitVec 40 :=
  let t := traceOf s
  let l := t.l.getLsbD; let h := t.h.getLsbD
  let a := t.a.getLsbD; let s := t.s.getLsbD
  let L := t.L.getLsbD; let H := t.H.getLsbD
  let A := t.A.getLsbD; let S := t.S.getLsbD; let B := t.B.getLsbD
  pack8 (s 0)  (A 32) (A 14) (S 48) (S 18) (B 49) (B 31) (B 14) ++
  pack8 (a 12) (s 63) (s 50) (s 49) (s 47) (s 35) (s 31) (s 14) ++
  pack8 (H 41) (H 18) (H 16) (H 12) (H 0)  (a 46) (a 29) (a 14) ++
  pack8 (L 39) (L 33) (L 32) (L 15) (H 60) (H 58) (H 45) (H 43) ++
  pack8 (l 51) (l 19) (h 47) (h 36) (h 33) (h 1)  (L 50) (L 40)




set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pseudogravity_reconstruct_eq :
    ∀ s : u64 × u64,
      let (ω, Ω) := «Xoroshiro128++» s
      reconstruct ω Ω (bruteForcer40 s) = s := by
  intro ⟨lo, hi⟩
  simp (config := { zeta := false }) only [
    reconstruct, reconstructStage0, reconstructStage1, reconstructStage2,
    reconstructStage3, reconstructStage4, reconstructStage5,
    pack8, bruteForcer40, traceOf, carry64, «Xoroshiro128++», rotl,
  ]
  rw [Prod.mk.injEq]
  bv_normalize
  all_goals bv_decide (config := { timeout := 600 })

theorem bound_of_40_bits :
    ∀ s : u64 × u64, ∃ g : BitVec 40,
      let (ω, Ω) := «Xoroshiro128++» s
      reconstruct ω Ω g = s :=
  fun s => ⟨bruteForcer40 s, pseudogravity_reconstruct_eq s⟩
