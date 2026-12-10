module

import Std.Tactic.BVDecide
public import Xoroshiro.Pseudogravity
public import Xoroshiro.WorldToDecoration

def carry64 (x y : u64) : u64 :=
  (x &&& y) ||| ((x ^^^ y) &&& ~~~(x + y))


-- # Decomposition of Xoroshiro by PseudoGravity
-- https://discord.com/channels/720723932738486323/1347548292787212310/1347625904884682753
def decomposition (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) : Trace :=
  -- 1–2. l = a49.b15, h = c64
  let l : u64 := a49 ++ b15
  let h : u64 := c64

  -- 3. s1 = d17.e47 = l + h (plus carry a)
  let s1 : u64       := l + h
  let a               := carry64 l h
  let e47 : BitVec 47 := s1.extractLsb' 0 47
  let d17 : BitVec 17 := s1.extractLsb' 47 17

  -- 4. r1 = e47.d17 = rotl s1 17
  let r1 : u64       := e47 ++ d17

  -- 5. ω = f47.g17 = r1 + l (plus carry b)
  let ω : u64        := r1 + l
  let b               := carry64 r1 l
  let g17 : BitVec 17 := ω.extractLsb' 0 17
  let f47 : BitVec 47 := ω.extractLsb' 17 47

  -- 6. t = h21.i7.j15.k21 = h ^^^ l
  let t : u64        := h ^^^ l
  let k21 : BitVec 21 := t.extractLsb' 0 21
  let j15 : BitVec 15 := t.extractLsb' 21 15
  let i7  : BitVec 7  := t.extractLsb' 36 7
  let h21 : BitVec 21 := t.extractLsb' 43 21

  -- 7. t <<< 21 = i7.j15.k21.ZEROS
  let zeros21 : BitVec 21 := 0
  let shiftedT : u64     := i7 ++ j15 ++ k21 ++ zeros21

  -- 8. t ^^^ (t <<< 21) = l43.k21
  let xoredT : u64   := t ^^^ shiftedT
  let l43 : BitVec 43 := xoredT.extractLsb' 21 43

  -- 9. rotl l 49 = b15.a49
  let rotLo49 : u64  := b15 ++ a49

  -- 10. L = m15.n28.o21 = rotl l 49 ^^^ t ^^^ (t <<< 21)
  let L : u64        := rotLo49 ^^^ (l43 ++ k21)
  let o21 : BitVec 21 := L.extractLsb' 0 21
  let n28 : BitVec 28 := L.extractLsb' 21 28
  let m15 : BitVec 15 := L.extractLsb' 49 15

  -- 11. H = j15.k21.h21.i7 = rotl t 28
  let H : u64        := j15 ++ k21 ++ h21 ++ i7

  -- 12. S2 = p17.q19.r28 = L + H (plus carry A)
  let S2 : u64       := (m15 ++ n28 ++ o21) + H
  let A               := carry64 (m15 ++ n28 ++ o21) H
  let r28 : BitVec 28 := S2.extractLsb' 0 28
  let q19 : BitVec 19 := S2.extractLsb' 28 19
  let p17 : BitVec 17 := S2.extractLsb' 47 17

  -- 13. R2 = q19.r28.p17 = rotl S2 17
  let R2 : u64       := q19 ++ r28 ++ p17

  -- 14. Ω = s47.t17 = R2 + L (plus carry B)
  let Ω : u64        := R2 + (m15 ++ n28 ++ o21)
  let B               := carry64 R2 (m15 ++ n28 ++ o21)
  let t17 : BitVec 17 := Ω.extractLsb' 0 17
  let s47 : BitVec 47 := Ω.extractLsb' 17 47

  { l, h, a, s := s1, b, ω := f47 ++ g17, L, H, A, S := S2, B, Ω := s47 ++ t17 }

theorem xoroshiro_eq_decomposition
    (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) :
    «Xoroshiro128++» (a49 ++ b15, c64) =
      let dec := decomposition a49 b15 c64
      (dec.ω, dec.Ω) := by
  simp only [«Xoroshiro128++», decomposition, rotl, Prod.mk.injEq]
  bv_decide



-- # Proof
theorem setBit0_eq {w : Nat} (x : BitVec w) (i : Nat) (b : Bool) :
    setBit0 x i b = x ||| (if b then (1#w <<< i) else 0#w) := by
  cases b <;> simp [setBit0]

theorem getLsbD_setBit0_64 (x : BitVec 64) (i j : Nat) (b : Bool) :
    (setBit0 x i b).getLsbD j = (x.getLsbD j || (decide (i = j) && decide (j < 64) && b)) := by
  rw [setBit0_eq]
  simp only [BitVec.getLsbD_or]
  by_cases h1 : i = j <;> by_cases h2 : j < 64 <;> cases b <;> simp_all <;> omega

def packGuesses (t : Trace) : BitVec 40 :=
  let l := t.l.getLsbD; let h := t.h.getLsbD
  let a := t.a.getLsbD; let s := t.s.getLsbD
  let L := t.L.getLsbD; let H := t.H.getLsbD
  let A := t.A.getLsbD; let S := t.S.getLsbD; let B := t.B.getLsbD
  let g : BitVec 40 := 0#40
  let g := setBit0 g 0  (l 51); let g := setBit0 g 1  (l 19)
  let g := setBit0 g 2  (h 47); let g := setBit0 g 3  (h 36)
  let g := setBit0 g 4  (h 33); let g := setBit0 g 5  (h 1)
  let g := setBit0 g 6  (L 50); let g := setBit0 g 7  (L 40)
  let g := setBit0 g 8  (L 39); let g := setBit0 g 9  (L 33)
  let g := setBit0 g 10 (L 32); let g := setBit0 g 11 (L 15)
  let g := setBit0 g 12 (H 60); let g := setBit0 g 13 (H 58)
  let g := setBit0 g 14 (H 45); let g := setBit0 g 15 (H 43)
  let g := setBit0 g 16 (H 41); let g := setBit0 g 17 (H 18)
  let g := setBit0 g 18 (H 16); let g := setBit0 g 19 (H 12)
  let g := setBit0 g 20 (H 0);  let g := setBit0 g 21 (a 46)
  let g := setBit0 g 22 (a 29); let g := setBit0 g 23 (a 14)
  let g := setBit0 g 24 (a 12); let g := setBit0 g 25 (s 63)
  let g := setBit0 g 26 (s 50); let g := setBit0 g 27 (s 49)
  let g := setBit0 g 28 (s 47); let g := setBit0 g 29 (s 35)
  let g := setBit0 g 30 (s 31); let g := setBit0 g 31 (s 14)
  let g := setBit0 g 32 (s 0);  let g := setBit0 g 33 (A 32)
  let g := setBit0 g 34 (A 14); let g := setBit0 g 35 (S 48)
  let g := setBit0 g 36 (S 18); let g := setBit0 g 37 (B 49)
  let g := setBit0 g 38 (B 31); let g := setBit0 g 39 (B 14)
  g

def bruteForcer40Decomp (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) : BitVec 40 :=
  packGuesses (decomposition a49 b15 c64)

def bruteForcer40 (s : u64 × u64) : BitVec 40 :=
  bruteForcer40Decomp (s.1.extractLsb' 15 49) (s.1.extractLsb' 0 15) s.2


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pseudogravity_reconstruct_decomp
    (a49 : BitVec 49) (b15 : BitVec 15) (c64 : BitVec 64) :
    let dec := decomposition a49 b15 c64
    reconstruct dec.ω dec.Ω (bruteForcer40Decomp a49 b15 c64) = (a49 ++ b15, c64) := by
  intro dec
  unfold bruteForcer40Decomp
  obtain ⟨vω, hvω⟩ : ∃ x, x = dec.ω := ⟨_, rfl⟩
  obtain ⟨vΩ, hvΩ⟩ : ∃ x, x = dec.Ω := ⟨_, rfl⟩
  obtain ⟨vg, hvg⟩ : ∃ x, x = packGuesses dec := ⟨_, rfl⟩
  rw [← hvω, ← hvΩ, ← hvg]
  unfold packGuesses at hvg
  simp only [setBit0_eq] at hvg
  unfold reconstruct
  simp only [getLsbD_setBit0_64, BitVec.getLsbD_zero,
    Nat.reduceEqDiff, Nat.reduceLT, eq_self, decide_true, decide_false,
    Bool.false_and, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]
  simp only [setBit0_eq]
  rw [Prod.mk.injEq]
  have hdec : dec = decomposition a49 b15 c64 := rfl
  rw [hdec] at hvω hvΩ hvg
  clear dec hdec
  unfold decomposition at hvω hvΩ hvg
  unfold carry64 at hvω hvΩ hvg
  first
  | bv_check "Pseudogravity-40bits.lrat"
  | bv_decide? (config := { timeout := 600 })

theorem pseudogravity_reconstruct_eq :
    ∀ s : u64 × u64,
      let (ω, Ω) := «Xoroshiro128++» s
      reconstruct ω Ω (bruteForcer40 s) = s := by
  intro ⟨lo, hi⟩
  have h_split : lo.extractLsb' 15 49 ++ lo.extractLsb' 0 15 = lo := by bv_decide
  have h_main := pseudogravity_reconstruct_decomp (lo.extractLsb' 15 49) (lo.extractLsb' 0 15) hi
  have h_xoro := xoroshiro_eq_decomposition (lo.extractLsb' 15 49) (lo.extractLsb' 0 15) hi
  dsimp only at h_main h_xoro ⊢
  rw [h_split] at h_main h_xoro
  simp only [bruteForcer40, h_xoro]
  exact h_main

/--
*For all pair of input low and high 64 bits,*
*there exists a guess of 40 bits*
*that when you plug into Xoroshiro128++:*
  - *input: s 128 bits input*
  - *output: 64 low bits ω + 64 high bits Ω*

*you can computably reconstruct the input by*
*getting all of 128 bits output + 40 bits guess*
*as deduced by my proofs.*
-/
theorem bound_of_40_bits :
    ∀ s : u64 × u64,
    ∃ g : BitVec 40,
      let (ω, Ω) := «Xoroshiro128++» s
      reconstruct ω Ω g = s :=
  fun s => ⟨bruteForcer40 s, pseudogravity_reconstruct_eq s⟩

/--
*Even stronger, we can show both ways:*
reconstruct + forward-checking recovers the exact solution set of Xoroshiro128++
s = (ω, Ω) with no false positives and no false negatives
-/
theorem exact_fiber_recovery (ω Ω : u64) (s : u64 × u64) :
    «Xoroshiro128++» s = (ω, Ω) ↔
      ∃ g : BitVec 40, reconstruct ω Ω g = s
      ∧ «Xoroshiro128++» (reconstruct ω Ω g) = (ω, Ω) := by
  constructor
  · intro hs
    have h := pseudogravity_reconstruct_eq s
    dsimp only at h
    rw [hs] at h
    exact ⟨bruteForcer40 s, h, by rw [h, hs]⟩
  · rintro ⟨g, rfl, hcheck⟩
    exact hcheck
