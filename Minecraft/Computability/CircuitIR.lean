module

variable {nRows nCols : Nat}

@[expose] public def bvOfFn {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

@[simp] public theorem getLsbD_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) :
    (bvOfFn f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false := by
  simp only [bvOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : i < n <;> simp [h]

public theorem getElem_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvOfFn f)[i] = f ⟨i, hi⟩ := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_bvOfFn]
  simp [hi]

/-- Bits `0, 1, …` of `d` assemble back into `d`, provided `d` fits in `n` bits. -/
public theorem toNat_bvOfFn_eq {n d : Nat} (f : Fin n → Bool) (hf : ∀ i, f i = d.testBit i.val)
    (hd : d < 2 ^ n) : (bvOfFn f).toNat = d := by
  have hb : bvOfFn f = BitVec.ofNat n d := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [getLsbD_bvOfFn, hi, ↓reduceDIte, hf, BitVec.getLsbD_ofNat, decide_true,
      Bool.true_and]
  rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

theorem getLsbD_or_twoPow {n : Nat} (m : BitVec n) (r : Fin n) (j : Nat) :
    (m ||| BitVec.twoPow n r.val).getLsbD j = (m.getLsbD j || decide (r.val = j)) := by
  simp [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, r.isLt]


@[expose] public def gf2DotAux {m : Nat} : Nat → BitVec m → BitVec m → Bool
  | 0, _, _ => false
  | k + 1, u, v => Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)

@[expose] public def gf2InnerProduct {m : Nat} (u v : BitVec m) : Bool :=
  gf2DotAux m u v

@[simp] public theorem gf2Dot_zero {m : Nat} (v : BitVec m) :
    gf2InnerProduct (0#m) v = false := by
  suffices ∀ k, gf2DotAux k (0#m) v = false from this m
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [gf2DotAux, ih]

public theorem gf2Dot_xor {m : Nat} (u w v : BitVec m) :
    gf2InnerProduct (u ^^^ w) v = Bool.xor (gf2InnerProduct u v) (gf2InnerProduct w v) := by
  suffices ∀ k, gf2DotAux k (u ^^^ w) v = Bool.xor (gf2DotAux k u v) (gf2DotAux k w v) from this m
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gf2DotAux, ih, BitVec.getLsbD_xor]
    exact (by decide : ∀ a b c d e : Bool,
      Bool.xor (Bool.xor a b) (Bool.xor c d && e) =
        Bool.xor (Bool.xor a (c && e)) (Bool.xor b (d && e))) _ _ _ _ _

public theorem gf2Dot_unit {n : Nat} (v : BitVec n) (idx : Fin n) :
    gf2InnerProduct (BitVec.twoPow n idx.val) v = v.getLsbD idx.val := by
  suffices ∀ k ≤ n, gf2DotAux k (BitVec.twoPow n idx.val) v =
      if idx.val < k then v.getLsbD idx.val else false by
    exact (this n (Nat.le_refl n)).trans (ite_eq_left idx.isLt)
  intro k
  induction k with
  | zero => intro _; simp [gf2DotAux]
  | succ k ih =>
    intro hk
    have hbit : (BitVec.twoPow n idx.val).getLsbD k = decide (idx.val = k) := by
      simp [show k < n by omega]
      exact eq_comm
    simp only [gf2DotAux, ih (by omega), hbit]
    by_cases h' : idx.val = k
    · rw [h']; simp
    · simp [h', show idx.val < k + 1 ↔ idx.val < k by omega]

public theorem gf2Dot_comm {n : Nat} (a b : BitVec n) :
    gf2InnerProduct a b = gf2InnerProduct b a := by
  suffices h : ∀ k, gf2DotAux k a b = gf2DotAux k b a from h n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [gf2DotAux, ih, Bool.and_comm]

public theorem gf2Dot_xor_right {n : Nat} (m a b : BitVec n) :
    gf2InnerProduct m (a ^^^ b) = (gf2InnerProduct m a ^^ gf2InnerProduct m b) := by
  rw [gf2Dot_comm, gf2Dot_xor, gf2Dot_comm a, gf2Dot_comm b]

public theorem gf2Dot_unit_right {n : Nat} (m : BitVec n) (i : Fin n) :
    gf2InnerProduct m (BitVec.twoPow n i.val) = m.getLsbD i.val := by
  rw [gf2Dot_comm, gf2Dot_unit _ i]

@[simp] public theorem gf2Dot_zero_right {n : Nat} (m : BitVec n) :
    gf2InnerProduct m 0#n = false := by
  rw [gf2Dot_comm, gf2Dot_zero]


@[expose] public def majCarry (x y cin : Bool) : Bool :=
  (x && y) || (cin && Bool.xor x y)

public inductive CarryRel (nRows : Nat) where
  | carry2 (dst x y : Fin nRows)
  | carry3 (dst x y cin : Fin nRows)
deriving Repr, DecidableEq

@[expose] public def CarryRel.holds (trace : Fin nRows → Bool) :
    CarryRel nRows → Prop
  | .carry2 dst x y     => trace dst = (trace x && trace y)
  | .carry3 dst x y cin => trace dst = majCarry (trace x) (trace y) (trace cin)

@[expose] public def hasCarry (cs : List (CarryRel nRows))
    (rel : CarryRel nRows) : Bool :=
  cs.contains rel

@[simp] public theorem hasCarry_eq_true {cs : List (CarryRel nRows)}
    {rel : CarryRel nRows} :
    hasCarry cs rel = true ↔ rel ∈ cs :=
  List.contains_iff_mem

public structure ArxGf2System (nRows nCols : Nat) where
  rows    : Vector (BitVec nCols) nRows
  carries : List (CarryRel nRows)
  obs     : List (Fin nRows)
  targets : List (Fin nRows)
deriving Repr

@[expose] public def ArxGf2System.row
    (sys : ArxGf2System nRows nCols) (r : Fin nRows) : BitVec nCols :=
  sys.rows[r]

@[expose] public def ArxGf2System.evalRow
    (sys : ArxGf2System nRows nCols) (basis : BitVec nCols) (r : Fin nRows) : Bool :=
  gf2InnerProduct (sys.row r) basis


public inductive CircuitStep (nRows : Nat) where
  | xor    (dst : Fin nRows) (srcs : List (Fin nRows))
  | carry2 (dst x y : Fin nRows)
  | carry3 (dst x y cin : Fin nRows)
deriving Repr, DecidableEq

public structure Circuit (nRows : Nat) where
  guesses : List (Fin nRows)
  steps   : List (CircuitStep nRows)
deriving Repr

def loadBitsGo {α : Type} (getBit : Nat → α) :
    List (Fin nRows) → Nat → Vector α nRows → Vector α nRows
  | [], _, st => st
  | r :: rs, i, st => loadBitsGo getBit rs (i + 1) (st.set r.val (getBit i) r.isLt)

@[expose] public def CircuitStep.dst : CircuitStep nRows → Fin nRows
  | .xor dst _ | .carry2 dst _ _ | .carry3 dst _ _ _ => dst

@[expose] public def CircuitStep.inputs : CircuitStep nRows → List (Fin nRows)
  | .xor _ srcs => srcs
  | .carry2 _ x y => [x, y]
  | .carry3 _ x y cin => [x, y, cin]

def CircuitStep.value (get : Fin nRows → Bool) :
    CircuitStep nRows → Bool
  | .xor _ srcs => srcs.foldl (fun acc r => Bool.xor acc (get r)) false
  | .carry2 _ x y => get x && get y
  | .carry3 _ x y cin => majCarry (get x) (get y) (get cin)

@[expose] public def CircuitStep.justified
    (sys : ArxGf2System nRows nCols) : CircuitStep nRows → Bool
  | .xor dst srcs       => srcs.foldl (fun acc r => acc ^^^ sys.row r) (0#nCols) == sys.row dst
  | .carry2 dst x y     => hasCarry sys.carries (.carry2 dst x y)
  | .carry3 dst x y cin => hasCarry sys.carries (.carry3 dst x y cin)

def evalStep (st : Vector Bool nRows)
    (s : CircuitStep nRows) : Vector Bool nRows :=
  st.set s.dst.val (s.value fun r => st[r]) s.dst.isLt

def Circuit.evalState
    (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (obsBit : Nat → Bool) (guessBit : Nat → Bool) : Vector Bool nRows :=
  let st0 := Vector.replicate nRows false
  let st1 := loadBitsGo obsBit sys.obs 0 st0
  let st2 := loadBitsGo guessBit c.guesses 0 st1
  c.steps.foldl evalStep st2

public def packTrace (trace : Fin nRows → Bool)
    (rs : List (Fin nRows)) : BitVec rs.length :=
  bvOfFn fun i => trace rs[i]

public def Circuit.evalBool
    (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (obs : BitVec sys.obs.length) (g : BitVec c.guesses.length) :
    BitVec sys.targets.length :=
  let st := c.evalState sys obs.getLsbD g.getLsbD
  packTrace (fun r => st[r]) sys.targets

theorem packTrace_agree (f g : Fin nRows → Bool) (rs : List (Fin nRows))
    (h : ∀ r ∈ rs, f r = g r) :
    packTrace f rs = packTrace g rs :=
  congrArg bvOfFn (funext fun i => h _ (List.getElem_mem i.isLt))

public theorem getLsbD_packTrace (trace : Fin nRows → Bool)
    (rs : List (Fin nRows)) (j : Nat) (hj : j < rs.length) :
    (packTrace trace rs).getLsbD j = trace rs[j] := by
  rw [packTrace, getLsbD_bvOfFn]
  simp [hj]

@[expose] public def maskOfList (n : Nat) : List (Fin n) → BitVec n
  | []      => 0#n
  | r :: rs => BitVec.twoPow n r.val ||| maskOfList n rs

@[expose] public def checkStep
    (sys : ArxGf2System nRows nCols) (k : BitVec nRows)
    (s : CircuitStep nRows) : Option (BitVec nRows) :=
  if s.inputs.all (fun r => k.getLsbD r.val) && s.justified sys then
    some (k ||| BitVec.twoPow nRows s.dst.val)
  else
    none

@[expose] public def checkSteps
    (sys : ArxGf2System nRows nCols) (k : BitVec nRows) :
    List (CircuitStep nRows) → Option (BitVec nRows)
  | []      => some k
  | s :: ss =>
    match checkStep sys k s with
    | none    => none
    | some k' => checkSteps sys k' ss

@[expose] public def Circuit.check
    (sys : ArxGf2System nRows nCols) (c : Circuit nRows) : Bool :=
  let init := maskOfList nRows sys.obs ||| maskOfList nRows c.guesses
  match checkSteps sys init c.steps with
  | none    => false
  | some k3 => sys.targets.all (fun r => k3.getLsbD r.val)

def traceAgreesOnKnown {n : Nat} (trace : Fin n → Bool) (st : Vector Bool n)
    (k : BitVec n) : Prop :=
  ∀ r : Fin n, k.getLsbD r.val = true → st[r] = trace r

theorem agrees_setAt {n : Nat} {trace : Fin n → Bool} {st : Vector Bool n}
    {k : BitVec n} {r : Fin n} {v : Bool}
    (hagree : traceAgreesOnKnown trace st k) (hval : v = trace r) :
    traceAgreesOnKnown trace (st.set r.val v r.isLt) (k ||| BitVec.twoPow n r.val) := by
  intro j hj
  rw [getLsbD_or_twoPow k r j.val] at hj
  by_cases h : r = j
  · subst h; simp [hval]
  · have hne : r.val ≠ j.val := fun heq => h (Fin.ext heq)
    simp only [hne, decide_false, Bool.or_false] at hj
    simpa [hne, Ne.symm hne] using hagree j hj

theorem loadBitsGo_agrees {n : Nat} (trace : Fin n → Bool) (getBit : Nat → Bool)
    (rs : List (Fin n)) (i : Nat) (st : Vector Bool n) (k : BitVec n)
    (hagree : traceAgreesOnKnown trace st k)
    (hsrc : ∀ j (hj : j < rs.length), getBit (i + j) = trace rs[j]) :
    traceAgreesOnKnown trace (loadBitsGo getBit rs i st) (k ||| maskOfList n rs) := by
  induction rs generalizing i st k with
  | nil => simpa [loadBitsGo, maskOfList] using hagree
  | cons r rs ih =>
    have hhead : getBit i = trace r := by
      simpa using hsrc 0 (Nat.zero_lt_succ _)
    have htail : ∀ j (hj : j < rs.length), getBit (i + 1 + j) = trace rs[j] := fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsrc (j + 1) (Nat.succ_lt_succ hj)
    rw [loadBitsGo, maskOfList, ← BitVec.or_assoc]
    exact ih (i + 1) _ _ (agrees_setAt hagree hhead) htail

theorem CircuitStep.value_congr (s : CircuitStep nRows)
    {get₁ get₂ : Fin nRows → Bool}
    (h : ∀ r ∈ s.inputs, get₁ r = get₂ r) : s.value get₁ = s.value get₂ := by
  cases s with
  | xor _ srcs => exact List.foldl_rel (r := Eq) rfl fun r hr _ _ hacc => by rw [hacc, h r hr]
  | carry2 _ _ _ | carry3 _ _ _ _ => simp_all [CircuitStep.inputs, CircuitStep.value]

theorem CircuitStep.value_trace
    (sys : ArxGf2System nRows nCols) (basis : BitVec nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (s : CircuitStep nRows) (hjust : s.justified sys = true) :
    s.value (sys.evalRow basis) = sys.evalRow basis s.dst := by
  cases s with
  | xor dst srcs =>
    simp only [CircuitStep.justified, beq_iff_eq] at hjust
    have hfold :
        srcs.foldl (fun b r => Bool.xor b (sys.evalRow basis r)) (gf2InnerProduct (0#nCols) basis) =
          gf2InnerProduct (srcs.foldl (fun v r => v ^^^ sys.row r) (0#nCols)) basis :=
      List.foldl_hom (gf2InnerProduct · basis) fun v r => (gf2Dot_xor v (sys.row r) basis).symm
    simpa [CircuitStep.value, CircuitStep.dst, ArxGf2System.evalRow, gf2Dot_zero, hjust] using hfold
  | carry2 dst x y | carry3 dst x y cin =>
    simpa [CircuitStep.value, CircuitStep.dst, CarryRel.holds] using
      (hcarries _ (hasCarry_eq_true.mp hjust)).symm

public theorem checkStep_eq_some_iff
    {sys : ArxGf2System nRows nCols} {k k' : BitVec nRows}
    {s : CircuitStep nRows} :
    checkStep sys k s = some k' ↔
      (∀ r ∈ s.inputs, k.getLsbD r.val = true) ∧
      s.justified sys = true ∧ k ||| BitVec.twoPow nRows s.dst.val = k' := by
  simp only [checkStep, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem evalStep_agrees
    (sys : ArxGf2System nRows nCols) (basis : BitVec nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (st : Vector Bool nRows) (k k' : BitVec nRows) (s : CircuitStep nRows)
    (hagree : traceAgreesOnKnown (sys.evalRow basis) st k)
    (hcheck : checkStep sys k s = some k') :
    traceAgreesOnKnown (sys.evalRow basis) (evalStep st s) k' := by
  obtain ⟨hinputs, hjust, rfl⟩ := checkStep_eq_some_iff.mp hcheck
  exact agrees_setAt hagree
    ((s.value_congr fun r hr => hagree r (hinputs r hr)).trans
      (s.value_trace sys basis hcarries hjust))

theorem checkSteps_agrees
    (sys : ArxGf2System nRows nCols) (basis : BitVec nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis))
    (steps : List (CircuitStep nRows)) (st : Vector Bool nRows)
    (k k' : BitVec nRows)
    (hagree : traceAgreesOnKnown (sys.evalRow basis) st k)
    (hcheck : checkSteps sys k steps = some k') :
    traceAgreesOnKnown (sys.evalRow basis) (steps.foldl evalStep st) k' := by
  induction steps generalizing st k with
  | nil => cases hcheck; exact hagree
  | cons s ss ih =>
    simp only [checkSteps] at hcheck
    cases hstep : checkStep sys k s with
    | none => simp [hstep] at hcheck
    | some k1 =>
      exact ih _ k1 (evalStep_agrees sys basis hcarries st k k1 s hagree hstep)
        (by simpa [hstep] using hcheck)

public theorem Circuit.check_eq_true_iff
    {sys : ArxGf2System nRows nCols} {c : Circuit nRows} :
    c.check sys = true ↔
      ∃ k3,
        checkSteps sys (maskOfList nRows sys.obs ||| maskOfList nRows c.guesses)
          c.steps = some k3 ∧
        ∀ t ∈ sys.targets, k3.getLsbD t.val = true := by
  simp only [Circuit.check]; split <;> simp [*]

public theorem Circuit.check_sound
    (sys : ArxGf2System nRows nCols) (c : Circuit nRows)
    (hcheck : c.check sys = true)
    (basis : BitVec nCols)
    (hcarries : ∀ rel ∈ sys.carries, rel.holds (sys.evalRow basis)) :
    let trace := sys.evalRow basis
    c.evalBool sys (packTrace trace sys.obs) (packTrace trace c.guesses) =
      packTrace trace sys.targets := by
  intro trace
  obtain ⟨k3, h3, htargets⟩ := Circuit.check_eq_true_iff.mp hcheck
  have ha0 : traceAgreesOnKnown trace (Vector.replicate nRows false) (0#nRows) :=
    fun _ hr => by simp at hr
  have ha1 := loadBitsGo_agrees trace (packTrace trace sys.obs).getLsbD
    sys.obs 0 _ (0#nRows) ha0 fun j hj => by simpa using getLsbD_packTrace trace sys.obs j hj
  rw [BitVec.zero_or] at ha1
  have ha2 := loadBitsGo_agrees trace (packTrace trace c.guesses).getLsbD
    c.guesses 0 _ _ ha1 fun j hj => by simpa using getLsbD_packTrace trace c.guesses j hj
  have ha3 := checkSteps_agrees sys basis hcarries c.steps _ _ k3 ha2 h3
  exact packTrace_agree _ trace sys.targets fun r hr => ha3 r (htargets r hr)
