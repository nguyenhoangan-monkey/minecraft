module

public import Minecraft.Reconstructor

public inductive Reg | l | h | a | s | b | ω | L | H | A | S | B | Ω
deriving Repr, DecidableEq

public structure Trace (w : Nat) where
  l : BitVec w
  h : BitVec w
  a : BitVec w
  s : BitVec w
  b : BitVec w
  ω : BitVec w
  L : BitVec w
  H : BitVec w
  A : BitVec w
  S : BitVec w
  B : BitVec w
  Ω : BitVec w
deriving Repr, DecidableEq

@[expose] public def setBit0 {n : Nat} (x : BitVec n) (i : Nat) (b : Bool) : BitVec n :=
  if b then x ||| (1#n <<< i) else x

public theorem setBit0_eq {n : Nat} (x : BitVec n) (i : Nat) (b : Bool) :
    setBit0 x i b = x ||| (if b then (1#n <<< i) else 0#n) := by
  cases b <;> simp [setBit0]

@[expose] public def packBitsGo {n : Nat} : List Bool → Nat → BitVec n → BitVec n
  | [], _, acc => acc
  | b :: bs, i, acc => packBitsGo bs (i + 1) (setBit0 acc i b)

@[expose] public def packBits (n : Nat) (bs : List Bool) : BitVec n :=
  packBitsGo bs 0 (0#n)

@[expose] public def rotl {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< k) ||| (x >>> (w - k))

@[expose] public def carry {w : Nat} (x y : BitVec w) : BitVec w :=
  (x &&& y) ||| ((x ^^^ y) &&& ~~~(x + y))

@[expose] public def From2NextLongs (w a b c d : Nat) (s : BitVec w × BitVec w) : BitVec w × BitVec w :=
  let (lo, hi) := s
  let ω := rotl (lo + hi) d + lo
  let t := lo ^^^ hi
  let lo' := rotl lo a ^^^ t ^^^ (t <<< b)
  let hi' := rotl t c
  let Ω := rotl (lo' + hi') d + lo'
  (ω, Ω)

@[expose] public def mkTrace (w a b c d : Nat) (lo hi : BitVec w) : Trace w :=
  let l := lo
  let h := hi
  let s := l + h
  let ca := carry l h
  let r1 := rotl s d
  let ω := r1 + l
  let cb := carry r1 l
  let t := l ^^^ h
  let L := rotl l a ^^^ t ^^^ (t <<< b)
  let H := rotl t c
  let S := L + H
  let A := carry L H
  let R2 := rotl S d
  let Ω := R2 + L
  let B := carry R2 L
  { l, h, a := ca, s, b := cb, ω, L, H, A, S, B, Ω }

@[expose] public def Trace.getBit {w : Nat} (t : Trace w) : Reg → Nat → Bool
  | .l, i => t.l.getLsbD i
  | .h, i => t.h.getLsbD i
  | .a, i => t.a.getLsbD i
  | .s, i => t.s.getLsbD i
  | .b, i => t.b.getLsbD i
  | .ω, i => t.ω.getLsbD i
  | .L, i => t.L.getLsbD i
  | .H, i => t.H.getLsbD i
  | .A, i => t.A.getLsbD i
  | .S, i => t.S.getLsbD i
  | .B, i => t.B.getLsbD i
  | .Ω, i => t.Ω.getLsbD i

@[expose] public def packSpecGo {w n : Nat} : List (Reg × Nat) → Nat → BitVec n → Trace w → BitVec n
  | [], _, g, _ => g
  | (r, b) :: rest, i, g, t => packSpecGo rest (i + 1) (setBit0 g i (t.getBit r b)) t

@[expose] public def packSpec {w : Nat} (n : Nat) (spec : List (Reg × Nat)) (t : Trace w) : BitVec n :=
  packSpecGo spec 0 (0#n) t

public abbrev From2NextLongsReconstructor (w a b c d k : Nat) :=
  BitReconstructor (From2NextLongs w a b c d) k

@[expose] public def mkSolution (w a b c d k : Nat) (spec : List (Reg × Nat))
    (reconstruct : BitVec w → BitVec w → BitVec k → BitVec w × BitVec w)
    (complete_trace : ∀ lo hi : BitVec w,
      let tr := mkTrace w a b c d lo hi
      reconstruct tr.ω tr.Ω (packSpec k spec tr) = (lo, hi)) :
    From2NextLongsReconstructor w a b c d k where
  reconstruct := fun (ω, Ω) g => reconstruct ω Ω g
  witness := fun s => packSpec k spec (mkTrace w a b c d s.1 s.2)
  complete := fun ⟨lo, hi⟩ => complete_trace lo hi

namespace XoroshiroDSL

scoped infixl:65 " ⊻ " => Bool.xor
scoped infixr:70 " ⋀ " => Bool.and
scoped infixr:60 " ⋁ " => Bool.or
scoped macro:max r:ident "⟨" i:num "⟩" : term => `(BitVec.getLsbD $r $i)

scoped macro "xoroshiro_prep" rec:ident spec:ident : tactic => `(tactic| (
  intro lo hi tr
  generalize hvω : tr.ω = vω, hvΩ : tr.Ω = vΩ, hvg : packSpec _ $spec tr = vg
  unfold $spec at hvg
  simp only [packSpec, packSpecGo, Trace.getBit, setBit0_eq, Nat.reduceAdd] at hvg
  unfold $rec
  simp only [packBits, packBitsGo, setBit0_eq, Nat.reduceAdd]
  rw [Prod.mk.injEq]
  subst tr
  unfold mkTrace carry rotl at hvω hvΩ hvg
))

end XoroshiroDSL
