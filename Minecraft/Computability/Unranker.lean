module

public import Minecraft.Computability.CircuitIR
public import Minecraft.Computability.Reconstructor
public import Cslib.Computability.Circuit.Simulation
import Mathlib.Tactic.Lemma


open Cslib.Circuits (Signature Interpretation Program Synthesis Wire Line)


/--
The anticheat bound, you can't smuggle complex calcs here as O(1).

You are not allowed to fuck around with calc, you are only allowed to
convert guess index to k-bit guess vector for an external algo to evaluate
-/
public abbrev UnrankerClass (Obs : Type) := ∀ (N k : Nat), (Obs → Fin N → BitVec k) → Prop

/--
Whatever 'fast' means in your rulebook, reading a loop counter in binary
has to count as free and O(1)

> Note: Without a sanity check of what is sticked to UFast, someone could
plug in a bogus rulebook where literally nothing is allowed
-/
@[expose] public def AllowsRawUnrank {Obs : Type} (UFast : UnrankerClass Obs) : Prop :=
  ∀ (k : Nat), UFast (2 ^ k) k (fun _ g => BitVec.ofFin g)


theorem Cslib.Circuits.Program.cost_append {σ : Signature} {n k g₁ g₂ : Nat}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (c : σ.Op → Nat) :
    (p.append feed q).cost c = p.cost c + q.cost c := by
  induction q with
  | empty => rfl
  | gate q line ih =>
    simp only [Program.append, Program.cost_gate, Cslib.Circuits.Line.mapWires_op, ih]
    omega

public theorem Cslib.Circuits.Circuit.cost_comp {σ : Signature} {n m p : Nat}
    (d : Cslib.Circuits.Circuit σ m p) (c : Cslib.Circuits.Circuit σ n m) (w : σ.Op → Nat) :
    (d.comp c).program.cost w = c.program.cost w + d.program.cost w :=
  Program.cost_append c.program c.outputs d.program w

public theorem Cslib.Circuits.Program.cost_mapInputs {σ : Signature} {n n' g : Nat}
    (f : Fin n → Fin n') (p : Program σ n g) (c : σ.Op → Nat) :
    (p.mapInputs f).cost c = p.cost c := by
  induction p with
  | empty => rfl
  | gate p l ih => simp only [Program.mapInputs_gate, Program.cost_gate, ih]; rfl

public theorem Cslib.Circuits.Circuit.cost_wiring {σ : Signature} {n m : Nat}
    (select : Fin m → Fin n) (w : σ.Op → Nat) :
    (Cslib.Circuits.Circuit.wiring σ select).program.cost w = 0 := rfl

public theorem Cslib.Circuits.Circuit.cost_append {σ : Signature} {n m p : Nat}
    (c : Cslib.Circuits.Circuit σ n m) (d : Cslib.Circuits.Circuit σ n p) (w : σ.Op → Nat) :
    (c.append d).program.cost w = c.program.cost w + d.program.cost w :=
  Program.cost_append c.program _ d.program w


public inductive Gf2Op where
  | const (b : Bool)
  | xor
  | and

public abbrev gf2Sig : Signature where
  Op := Gf2Op
  Arity
    | .const _ => 0
    | .xor | .and => 2

@[expose] public def gf2Interp : Interpretation gf2Sig Bool
  | .const b, _ => b
  | .xor, x => x 0 ^^ x 1
  | .and, x => x 0 && x 1

@[expose] public def bitsToNat : {w : Nat} → (Fin w → Bool) → Nat
  | 0, _ => 0
  | w + 1, x => bitsToNat (Fin.init x) + 2 ^ w * (x (Fin.last w)).toNat

public theorem bitsToNat_lt : ∀ {w : Nat} (x : Fin w → Bool), bitsToNat x < 2 ^ w
  | 0, _ => by simp [bitsToNat]
  | w + 1, x => by
    have := bitsToNat_lt (Fin.init x)
    cases hx : x (Fin.last w) <;> simp [bitsToNat, hx, Nat.pow_succ] <;> omega

public theorem testBit_bitsToNat : ∀ {w : Nat} (x : Fin w → Bool) (i : Nat),
    (bitsToNat x).testBit i = if h : i < w then x ⟨i, h⟩ else false
  | 0, _, i => by simp [bitsToNat]
  | w + 1, x, i => by
    rw [bitsToNat, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (bitsToNat_lt _), testBit_bitsToNat]
    by_cases hi : i < w
    · simp [hi, show i < w + 1 by omega, Fin.init]
    · by_cases hiw : i = w
      · subst hiw
        simp only [hi, ↓reduceIte, Nat.sub_self, show i < i + 1 by omega, ↓reduceDIte]
        change (x (Fin.last i)).toNat.testBit 0 = x (Fin.last i)
        cases x (Fin.last i) <;> rfl
      · simp only [hi, ↓reduceIte, show ¬i < w + 1 by omega, ↓reduceDIte]
        cases x (Fin.last w) <;>
          simp [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (show i - w ≠ 0 by omega))]

public inductive AffineLUTOp where
  | gate (op : Gf2Op)
  | lut (w : Nat) (table : BitVec (2 ^ w))

public abbrev affineLUTSig : Signature where
  Op := AffineLUTOp
  Arity
    | .gate op => gf2Sig.Arity op
    | .lut w _ => w

@[expose] public def affineLUTInterp : Interpretation affineLUTSig Bool
  | .gate op, x => gf2Interp op x
  | .lut _ t, x => t.getLsbD (bitsToNat x)

public abbrev Gf2Circuit (n m : Nat) := Cslib.Circuits.Circuit gf2Sig n m
public abbrev LUTCircuit (n m : Nat) := Cslib.Circuits.Circuit affineLUTSig n m


@[expose] public def lutLo {w : Nat} (t : BitVec (2 ^ (w + 1))) : BitVec (2 ^ w) :=
  t.extractLsb' 0 (2 ^ w)

@[expose] public def lutHi {w : Nat} (t : BitVec (2 ^ (w + 1))) : BitVec (2 ^ w) :=
  t.extractLsb' (2 ^ w) (2 ^ w)

def evalLut {w n : Nat} (t : BitVec (2 ^ w)) (select : Fin w → Fin n)
    (x : Fin n → Bool) : Bool :=
  t.getLsbD (bitsToNat (x ∘ select))

@[expose] public def lutCost : {w : Nat} → BitVec (2 ^ w) → Nat
  | 0, _ => 1
  | _ + 1, t =>
    if lutLo t = lutHi t then lutCost (lutLo t)
    else if lutLo t = 0 ∧ lutHi t = BitVec.allOnes _ then 0
    else if lutHi t = ~~~lutLo t then lutCost (lutLo t) + 1
    else if lutLo t = 0 then lutCost (lutHi t) + 1
    else if lutHi t = 0 then lutCost (lutLo t) + 2
    else lutCost (lutLo t) + lutCost (lutHi t) + 3

theorem lutCost_add_three_le {w : ℕ} (t : BitVec (2 ^ w)) : lutCost t + 3 ≤ 2 ^ (w + 2) := by
  induction w with
  | zero => simp [lutCost.eq_1]
  | succ w ih =>
    have hpow : 2 ^ (w + 1 + 2) = 2 * 2 ^ (w + 2) := by ring
    rw [lutCost.eq_2, hpow]
    split_ifs <;> grind

/-- A `w`-input LUT costs at most `2^(w+2) - 3` gates. For seven inputs this is 509. -/
theorem lutCost_le {w : ℕ} (t : BitVec (2 ^ w)) : lutCost t ≤ 2 ^ (w + 2) - 3 := by
  have := lutCost_add_three_le t
  omega

theorem getLsbD_bitsToNat_succ {w : Nat} (t : BitVec (2 ^ (w + 1))) (x : Fin (w + 1) → Bool) :
    t.getLsbD (bitsToNat x) =
      if x (Fin.last w) then (lutHi t).getLsbD (bitsToNat (Fin.init x))
      else (lutLo t).getLsbD (bitsToNat (Fin.init x)) := by
  have h := bitsToNat_lt (Fin.init x)
  cases hx : x (Fin.last w) <;> simp [bitsToNat, hx, lutLo, lutHi, h, Nat.add_comm]

lemma evalLut_zero {n : Nat} (t : BitVec (2 ^ 0)) (select : Fin 0 → Fin n) (x : Fin n → Bool) :
    evalLut t select x = t.getLsbD 0 := rfl

lemma evalLut_succ {w n : Nat} (t : BitVec (2 ^ (w + 1))) (select : Fin (w + 1) → Fin n)
    (x : Fin n → Bool) :
    evalLut t select x =
      if x (select (Fin.last w)) then evalLut (lutHi t) (select ∘ Fin.castSucc) x
      else evalLut (lutLo t) (select ∘ Fin.castSucc) x := by
  rw [evalLut, getLsbD_bitsToNat_succ]
  rfl

lemma evalLut_zero_table {w n : Nat} (select : Fin w → Fin n) (x : Fin n → Bool) :
    evalLut (0 : BitVec (2 ^ w)) select x = false := by
  simp [evalLut]

lemma evalLut_allOnes_table {w n : Nat} (select : Fin w → Fin n) (x : Fin n → Bool) :
    evalLut (BitVec.allOnes (2 ^ w)) select x = true := by
  simp [evalLut, bitsToNat_lt]

lemma evalLut_not_table {w n : Nat} (t : BitVec (2 ^ w)) (select : Fin w → Fin n)
    (x : Fin n → Bool) :
    evalLut (~~~t) select x = !(evalLut t select x) := by
  simp [evalLut, bitsToNat_lt]

section SynthesisCombinators
variable {n c c₀ c₁ : Nat} {s : Set ((Fin n → Bool) → Bool)}
variable {f f₀ f₁ g top : (Fin n → Bool) → Bool}

theorem synthesis_const (b : Bool) :
    Synthesis gf2Interp s {fun _ => b} 1 := by
  have h := Synthesis.gate (I := gf2Interp) (s := s) (Gf2Op.const b) Fin.elim0 (fun i => i.elim0)
  simpa [gf2Interp] using h

theorem synthesis_xor (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis gf2Interp s {fun x => f x ^^ g x} 1 := by
  simpa [gf2Interp] using
    Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg) Gf2Op.xor

theorem synthesis_and (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis gf2Interp s {fun x => f x && g x} 1 := by
  simpa [gf2Interp] using
    Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg) Gf2Op.and

theorem synthesis_mux_xor (htop : top ∈ s) (hf : Synthesis gf2Interp s {f} c) :
    Synthesis gf2Interp s {fun x => if top x then !f x else f x} (c + 1) := by
  have heq : (fun x => if top x then !f x else f x) = fun x => f x ^^ top x := by
    funext x; cases top x <;> simp
  rw [heq]
  exact hf.trans (synthesis_xor (f := f) (g := top) (by simp) (by simp [htop]))

theorem synthesis_mux_and (htop : top ∈ s) (hf : Synthesis gf2Interp s {f} c) :
    Synthesis gf2Interp s {fun x => if top x then f x else false} (c + 1) := by
  have heq : (fun x => if top x then f x else false) = fun x => top x && f x := by
    funext x; cases top x <;> simp
  rw [heq]
  exact hf.trans (synthesis_and (f := top) (g := f) (by simp [htop]) (by simp))

theorem synthesis_mux_andNot (htop : top ∈ s) (hf : Synthesis gf2Interp s {f} c) :
    Synthesis gf2Interp s {fun x => if top x then false else f x} (c + 2) := by
  have heq : (fun x => if top x then false else f x) = fun x => f x ^^ (top x && f x) := by
    funext x; cases top x <;> simp
  rw [heq]
  exact hf.trans ((synthesis_and (f := top) (g := f) (by simp [htop]) (by simp)).trans
    (synthesis_xor (f := f) (g := fun x => top x && f x) (by simp) (by simp)))

theorem synthesis_mux (htop : top ∈ s)
    (h₀ : Synthesis gf2Interp s {f₀} c₀) (h₁ : Synthesis gf2Interp s {f₁} c₁) :
    Synthesis gf2Interp s {fun x => if top x then f₁ x else f₀ x} (c₀ + c₁ + 3) := by
  have heq : (fun x => if top x then f₁ x else f₀ x) =
      fun x => f₀ x ^^ (top x && (f₀ x ^^ f₁ x)) := by
    funext x; cases top x <;> cases f₀ x <;> simp
  rw [heq]
  exact ((h₀.union h₁).trans
    ((synthesis_xor (f := f₀) (g := f₁) (by simp) (by simp)).trans
    ((synthesis_and (f := top) (g := fun x => f₀ x ^^ f₁ x) (by simp [htop]) (by simp)).trans
    (synthesis_xor (f := f₀) (g := fun x => top x && (f₀ x ^^ f₁ x)) (by simp) (by simp))))).mono
    subset_rfl subset_rfl (by omega)

end SynthesisCombinators

theorem synthesis_lut : ∀ {w n : Nat} (t : BitVec (2 ^ w)) (select : Fin w → Fin n),
    Synthesis gf2Interp (Cslib.Circuits.inputs n) {evalLut t select} (lutCost t)
  | 0, _, t, select => by
    have h0 : evalLut t select = fun _ => t.getLsbD 0 := funext (evalLut_zero t select)
    rw [h0, lutCost]
    exact synthesis_const (t.getLsbD 0)
  | w + 1, n, t, select => by
    let rest := select ∘ Fin.castSucc
    let top : (Fin n → Bool) → Bool := fun x => x (select (Fin.last w))
    have htop : top ∈ Cslib.Circuits.inputs n := ⟨_, rfl⟩
    have h₀ := synthesis_lut (lutLo t) rest
    have h₁ := synthesis_lut (lutHi t) rest
    have hsplit : evalLut t select =
        fun x => if top x then evalLut (lutHi t) rest x else evalLut (lutLo t) rest x :=
      funext (evalLut_succ t select)
    rw [hsplit, lutCost]
    split_ifs with hconst hproj hxor hand handNot
    · simp only [← hconst, ite_self]
      exact h₀
    · simp only [hproj.1, hproj.2, evalLut_zero_table, evalLut_allOnes_table]
      simpa using Synthesis.of_mem htop
    · simp only [hxor, evalLut_not_table]
      exact synthesis_mux_xor htop h₀
    · simp only [hand, evalLut_zero_table]
      exact synthesis_mux_and htop h₁
    · simp only [handNot, evalLut_zero_table]
      exact synthesis_mux_andNot htop h₀
    · exact synthesis_mux htop h₀ h₁

@[expose] public def affineLUTCost : AffineLUTOp → Nat
  | .gate _ => 1
  | .lut _ t => lutCost t

theorem gf2_simulatesWithCost :
    gf2Interp.SimulatesWithCost affineLUTInterp affineLUTCost
  | .gate op => ⟨⟨.gate .empty ⟨op, Wire.input⟩, fun _ => .gate 0⟩, fun _ => rfl, le_rfl⟩
  | .lut _ t => (synthesis_lut t id).exists_circuit

theorem LUTCircuit.exists_gf2 {n m : Nat} (c : LUTCircuit n m) :
    ∃ d : Gf2Circuit n m, d.eval gf2Interp = c.eval affineLUTInterp ∧
      d.size ≤ c.program.cost affineLUTCost :=
  c.exists_simulationWithCost affineLUTCost gf2_simulatesWithCost


section
variable {m : Nat}

@[expose] public def pairWires {n g : Nat} (a b : Wire n g) : Fin 2 → Wire n g :=
  fun idx => if idx.val = 0 then a else b

@[expose] public def updateWire {g : Nat} (k : Fin m)
    (prog : Program affineLUTSig m (g + 1)) : LUTCircuit m m :=
  ⟨prog, fun j => if j = k then .gate ⟨g, Nat.lt_succ_self g⟩ else .input j⟩

lemma eval_updateWire {g : Nat} (k : Fin m)
    (prog : Program affineLUTSig m (g + 1)) (x : Fin m → Bool) :
    (updateWire k prog).eval affineLUTInterp x =
      Function.update x k (prog.eval affineLUTInterp x ⟨g, Nat.lt_succ_self g⟩) := by
  funext j
  by_cases hj : j = k <;> simp [updateWire, Cslib.Circuits.Circuit.eval, Program.trace, hj]

@[expose] public def xorInto (i k : Fin m) : LUTCircuit m m :=
  updateWire k (.gate .empty ⟨.gate .xor, pairWires (.input i) (.input k)⟩)

/-- XOR the constant bit `b` into wire `k`: the new value of that wire is `b ^^ x k`. -/
@[expose] public def xorConstInto (b : Bool) (k : Fin m) : LUTCircuit m m :=
  updateWire k
    (.gate (.gate .empty ⟨.gate (.const b), Fin.elim0⟩)
      ⟨.gate .xor, pairWires (.gate 0) (.input k)⟩)

/-- A constant XOR is one constant gate and one XOR gate. -/
public theorem cost_xorConstInto (b : Bool) (k : Fin m) :
    (xorConstInto b k).program.cost affineLUTCost = 2 := by
  simp [xorConstInto, updateWire, affineLUTCost]

@[expose] public def andXorInto (i j k : Fin m) : LUTCircuit m m :=
  updateWire k
    (.gate (.gate .empty ⟨.gate .and, pairWires (.input i) (.input j)⟩)
      ⟨.gate .xor, pairWires (.gate 0) (.input k)⟩)

theorem eval_xorInto (i k : Fin m) (x : Fin m → Bool) :
    (xorInto i k).eval affineLUTInterp x = Function.update x k (x i ^^ x k) := by
  rw [xorInto, eval_updateWire]
  rfl

public theorem eval_xorConstInto (b : Bool) (k : Fin m) (x : Fin m → Bool) :
    (xorConstInto b k).eval affineLUTInterp x = Function.update x k (b ^^ x k) := by
  rw [xorConstInto, eval_updateWire]
  rfl

theorem eval_andXorInto (i j k : Fin m) (x : Fin m → Bool) :
    (andXorInto i j k).eval affineLUTInterp x = Function.update x k ((x i && x j) ^^ x k) := by
  rw [andXorInto, eval_updateWire]
  rfl

@[expose] public def parity (x : Fin m → Bool) (ts : List (Fin m)) : Bool :=
  ts.foldr (fun i acc => x i ^^ acc) false

public theorem parity.append (x : Fin m → Bool) (l₁ l₂ : List (Fin m)) :
    parity x (l₁ ++ l₂) = (parity x l₁ ^^ parity x l₂) := by
  induction l₁ with
  | nil => simp [parity]
  | cons i l ih =>
    simp only [parity, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Bool.xor_assoc]

public theorem parity.map {n : Nat} (x : Fin m → Bool) (f : Fin n → Fin m) (l : List (Fin n)) :
    parity x (l.map f) = parity (x ∘ f) l := by
  simp [parity, List.foldr_map]

public theorem parity.congr {x y : Fin m → Bool} {l : List (Fin m)}
    (h : ∀ a ∈ l, x a = y a) : parity x l = parity y l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [parity, List.foldr_cons] at ih ⊢
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

@[expose] public def xorList (ts : List (Fin m)) (k : Fin m) : LUTCircuit m m :=
  ts.foldr (fun i c => (xorInto i k).comp c) (Cslib.Circuits.Circuit.wiring _ id)

public theorem eval_xorList (ts : List (Fin m)) (k : Fin m) (hk : k ∉ ts) (x : Fin m → Bool) :
    (xorList ts k).eval affineLUTInterp x = Function.update x k (x k ^^ parity x ts) := by
  induction ts with
  | nil => simp [xorList, parity]
  | cons i ts ih =>
    have hik : i ≠ k := fun h => hk (h ▸ List.mem_cons_self)
    simp only [List.mem_cons, not_or] at hk
    simp only [xorList, List.foldr_cons, Cslib.Circuits.Circuit.eval_comp] at ih ⊢
    rw [ih hk.2, eval_xorInto]
    simp [Function.update_of_ne hik, parity, Bool.xor_left_comm]

@[expose] public def withScratch (init : Fin m) (body : LUTCircuit (m + 1) (m + 1)) :
    LUTCircuit m m :=
  (Cslib.Circuits.Circuit.wiring _ Fin.castSucc).comp
    (body.comp (Cslib.Circuits.Circuit.wiring _ (Fin.lastCases init id)))

lemma eval_withScratch (init : Fin m) (body : LUTCircuit (m + 1) (m + 1)) (x : Fin m → Bool) :
    (withScratch init body).eval affineLUTInterp x =
      fun j => body.eval affineLUTInterp (x ∘ Fin.lastCases init id) j.castSucc := by
  simp [withScratch, Cslib.Circuits.Circuit.eval_comp, Cslib.Circuits.Circuit.eval_wiring]
  rfl

@[expose] public def andParityXorInto (ctrl : Fin m) (terms : List (Fin m)) (dst : Fin m) :
    LUTCircuit m m :=
  match terms with
  | [] => Cslib.Circuits.Circuit.wiring _ id
  | c :: cs =>
    withScratch c
      ((andXorInto ctrl.castSucc (Fin.last m) dst.castSucc).comp
        (xorList (cs.map Fin.castSucc) (Fin.last m)))

public theorem eval_andParityXorInto (ctrl : Fin m) (terms : List (Fin m)) (dst : Fin m)
    (x : Fin m → Bool) :
    (andParityXorInto ctrl terms dst).eval affineLUTInterp x =
      Function.update x dst (x dst ^^ (x ctrl && parity x terms)) := by
  cases terms with
  | nil =>
    funext j
    by_cases hj : j = dst <;> simp [andParityXorInto, parity, hj]
  | cons c cs =>
    have hlast : Fin.last m ∉ cs.map Fin.castSucc := by
      simp only [List.mem_map, not_exists, not_and]
      intro j _ h
      exact Fin.castSucc_ne_last j h
    rw [andParityXorInto, eval_withScratch]
    simp only [Cslib.Circuits.Circuit.eval_comp, eval_xorList _ _ hlast, eval_andXorInto]
    have hpar : parity (x ∘ Fin.lastCases c id) (cs.map Fin.castSucc) = parity x cs := by
      simp [parity, List.foldr_map]
    rw [hpar]
    funext j
    by_cases hj : j = dst
    · subst hj
      simp only [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _),
        Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last, id, parity,
        List.foldr_cons]
      rw [Bool.xor_comm]
    · simp only [Function.update_of_ne hj,
        Function.update_of_ne (Fin.castSucc_inj.ne.mpr hj),
        Function.update_of_ne (Fin.castSucc_ne_last _),
        Function.comp_apply, Fin.lastCases_castSucc, id]

end

def lutGate {n w : Nat} (sel : Fin w → Fin n) (T : BitVec (2 ^ w)) :
    LUTCircuit n 1 :=
  ⟨.gate .empty ⟨.lut w T, fun a => .input (sel a)⟩, fun _ => .gate 0⟩

/--
A layer of `k` lookup tables. Output `j` reads the `w` wires chosen by `sel j`,
so different outputs may inspect different inputs.
-/
public def lutLayer {n w : Nat} :
    (k : Nat) → (Fin k → Fin w → Fin n) → (Fin k → BitVec (2 ^ w)) → LUTCircuit n k
  | 0, _, _ => Cslib.Circuits.Circuit.wiring _ Fin.elim0
  | k + 1, sel, T =>
    (lutLayer k (fun j => sel j.castSucc) fun j => T j.castSucc).append
      (lutGate (sel (Fin.last k)) (T (Fin.last k)))

public theorem eval_lutLayer {n w : Nat} :
    ∀ (k : Nat) (sel : Fin k → Fin w → Fin n) (T : Fin k → BitVec (2 ^ w))
      (x : Fin n → Bool) (j : Fin k),
      (lutLayer k sel T).eval affineLUTInterp x j = (T j).getLsbD (bitsToNat (x ∘ sel j))
  | 0, _, _, _, j => j.elim0
  | k + 1, sel, T, x, j => by
    rw [lutLayer, Cslib.Circuits.Circuit.eval_append]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact Fin.append_right _ _ (0 : Fin 1)
    · refine (Fin.append_left _ _ i).trans ?_
      exact eval_lutLayer k _ _ x i

lemma cost_lutGate {n w : Nat} (sel : Fin w → Fin n) (T : BitVec (2 ^ w)) :
    (lutGate sel T).program.cost affineLUTCost = lutCost T := by
  simp [lutGate, affineLUTCost]

/--
Each table in a layer costs at most `2^(w+2) - 3` gates, so `k` tables cost at most
`k * (2^(w+2) - 3)`.
-/
public theorem cost_lutLayer_le {n w : Nat} :
    ∀ (k : Nat) (sel : Fin k → Fin w → Fin n) (T : Fin k → BitVec (2 ^ w)),
      (lutLayer k sel T).program.cost affineLUTCost ≤ k * (2 ^ (w + 2) - 3)
  | 0, _, _ => by
    rw [lutLayer, Cslib.Circuits.Circuit.cost_wiring]
    omega
  | k + 1, sel, T => by
    rw [lutLayer, Cslib.Circuits.Circuit.cost_append, cost_lutGate, Nat.succ_mul]
    have := cost_lutLayer_le k (fun j => sel j.castSucc) fun j => T j.castSucc
    have := lutCost_le (T (Fin.last k))
    omega

public lemma sum_map_finRange_succ {k : Nat} (f : Fin (k + 1) → Nat) :
    ((List.finRange (k + 1)).map f).sum =
      ((List.finRange k).map fun j => f j.castSucc).sum + f (Fin.last k) := by
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.sum_append]
  simp [Function.comp_def]

/--
The cost of a lookup-table layer is exactly the sum of the `lutCost` of its tables.
The uniform bound `cost_lutLayer_le` replaces every table by the worst-case
`2^(w+2) - 3`; this identity keeps the actual table costs.
-/
public theorem cost_lutLayer_eq {n w : Nat} :
    ∀ (k : Nat) (sel : Fin k → Fin w → Fin n) (T : Fin k → BitVec (2 ^ w)),
      (lutLayer k sel T).program.cost affineLUTCost =
        ((List.finRange k).map fun j => lutCost (T j)).sum
  | 0, _, _ => by
    rw [lutLayer, Cslib.Circuits.Circuit.cost_wiring]
    simp
  | k + 1, sel, T => by
    rw [lutLayer, Cslib.Circuits.Circuit.cost_append, cost_lutGate, cost_lutLayer_eq,
      sum_map_finRange_succ]

lemma bitsToNat_testBit : ∀ {w : Nat} (i : Nat), i < 2 ^ w →
    bitsToNat (fun a : Fin w => i.testBit a.val) = i
  | 0, i, hi => by
    have : i = 0 := by
      have : i < 1 := by simpa using hi
      omega
    simp [bitsToNat, this]
  | w + 1, i, hi => by
    have hmod : i % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hdiv2 : i / 2 ^ w < 2 :=
      Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hi)
    have hinit :
        bitsToNat (Fin.init fun a : Fin (w + 1) => i.testBit a.val) = i % 2 ^ w := by
      have hfun : Fin.init (fun a : Fin (w + 1) => i.testBit a.val) =
          fun a : Fin w => (i % 2 ^ w).testBit a.val := by
        funext a
        simp [Fin.init, Nat.testBit_mod_two_pow, a.isLt]
      rw [hfun, bitsToNat_testBit _ hmod]
    have hlast : ((fun a : Fin (w + 1) => i.testBit a.val) (Fin.last w)).toNat = i / 2 ^ w := by
      change (i.testBit w).toNat = i / 2 ^ w
      have hcases : i / 2 ^ w = 0 ∨ i / 2 ^ w = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hdiv2)
      have hbit : i.testBit w = decide (i / 2 ^ w = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rcases hcases with h | h <;> simp [h]
      rw [hbit]
      rcases hcases with h | h <;> simp [h]
    rw [bitsToNat, hinit, hlast, Nat.mod_add_div]

lemma eq_of_getLsbD_bitsToNat {w : Nat} {t u : BitVec (2 ^ w)}
    (h : ∀ x : Fin w → Bool, t.getLsbD (bitsToNat x) = u.getLsbD (bitsToNat x)) : t = u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hx := h fun a : Fin w => i.testBit a.val
  rwa [bitsToNat_testBit i hi] at hx

lemma bitsToNat_snoc {w : Nat} (x : Fin w → Bool) (b : Bool) :
    bitsToNat (Fin.snoc (α := fun _ => Bool) x b) =
      bitsToNat x + 2 ^ w * b.toNat := by
  simp [bitsToNat, Fin.init_snoc, Fin.snoc_last]

lemma getLsbD_lutLo_bitsToNat {w : Nat} (t : BitVec (2 ^ (w + 1))) (x : Fin w → Bool) :
    (lutLo t).getLsbD (bitsToNat x) =
      t.getLsbD (bitsToNat (Fin.snoc (α := fun _ => Bool) x false)) := by
  have h := getLsbD_bitsToNat_succ t (Fin.snoc (α := fun _ => Bool) x false)
  simpa [Fin.snoc_last, Fin.init_snoc, bitsToNat_snoc] using h.symm

lemma getLsbD_lutHi_bitsToNat {w : Nat} (t : BitVec (2 ^ (w + 1))) (x : Fin w → Bool) :
    (lutHi t).getLsbD (bitsToNat x) =
      t.getLsbD (bitsToNat (Fin.snoc (α := fun _ => Bool) x true)) := by
  have h := getLsbD_bitsToNat_succ t (Fin.snoc (α := fun _ => Bool) x true)
  simpa [Fin.snoc_last, Fin.init_snoc, bitsToNat_snoc] using h.symm

lemma lutCost_allOnes : ∀ w : Nat, lutCost (BitVec.allOnes (2 ^ w)) = 1
  | 0 => by simp [lutCost.eq_1]
  | w + 1 => by
    have hlo : lutLo (BitVec.allOnes (2 ^ (w + 1))) = BitVec.allOnes (2 ^ w) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hi' : i < 2 ^ (w + 1) :=
        Nat.lt_trans hi (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w))
      simp [lutLo, hi, hi']
    have hhi : lutHi (BitVec.allOnes (2 ^ (w + 1))) = BitVec.allOnes (2 ^ w) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hlt : 2 ^ w + i < 2 ^ (w + 1) := by
        rw [Nat.pow_succ]
        omega
      simp [lutHi, hi, hlt]
    rw [lutCost.eq_2, hlo, hhi]
    simp [lutCost_allOnes w]

/--
A table that simply copies one input bit is free: the Shannon expansion never
branches, and the remaining 1-input table is the identity, which `lutCost` scores as 0.
-/
public theorem lutCost_eq_zero_of_proj {w : Nat} (t : BitVec (2 ^ w)) (i : Fin w)
    (ht : ∀ x : Fin w → Bool, t.getLsbD (bitsToNat x) = x i) : lutCost t = 0 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    rw [lutCost.eq_2]
    by_cases hi : i = Fin.last w
    · subst hi
      have hlo : lutLo t = 0 := by
        apply eq_of_getLsbD_bitsToNat
        intro x
        rw [getLsbD_lutLo_bitsToNat, ht]
        simp [Fin.snoc_last]
      have hhi : lutHi t = BitVec.allOnes _ := by
        apply eq_of_getLsbD_bitsToNat
        intro x
        rw [getLsbD_lutHi_bitsToNat, ht]
        simp [Fin.snoc_last, bitsToNat_lt x]
      simp [hlo, hhi]
    · have hne : i.val ≠ w := fun h => hi (Fin.eq_of_val_eq h)
      have hlt : i.val < w := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne
      let j : Fin w := ⟨i.val, hlt⟩
      have ij : i = Fin.castSucc j := Fin.eq_of_val_eq rfl
      have hlo : ∀ x, (lutLo t).getLsbD (bitsToNat x) = x j := by
        intro x
        rw [getLsbD_lutLo_bitsToNat, ht, ij, Fin.snoc_castSucc]
      have hhi : ∀ x, (lutHi t).getLsbD (bitsToNat x) = x j := by
        intro x
        rw [getLsbD_lutHi_bitsToNat, ht, ij, Fin.snoc_castSucc]
      have heq : lutLo t = lutHi t :=
        eq_of_getLsbD_bitsToNat fun x => (hlo x).trans (hhi x).symm
      simp [← heq]
      exact ih (lutLo t) j hlo

/--
A table that copies the complement of one input bit costs 2. After the unused
inputs are stripped away, the remaining table is Boolean negation, which the
LUT compiler realises with two gates.
-/
public theorem lutCost_eq_two_of_not_proj {w : Nat} (t : BitVec (2 ^ w)) (i : Fin w)
    (ht : ∀ x : Fin w → Bool, t.getLsbD (bitsToNat x) = !x i) : lutCost t = 2 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    rw [lutCost.eq_2]
    by_cases hi : i = Fin.last w
    · subst hi
      have hlo : lutLo t = BitVec.allOnes _ := by
        apply eq_of_getLsbD_bitsToNat
        intro x
        rw [getLsbD_lutLo_bitsToNat, ht]
        simp [Fin.snoc_last, bitsToNat_lt x]
      have hhi : lutHi t = 0 := by
        apply eq_of_getLsbD_bitsToNat
        intro x
        rw [getLsbD_lutHi_bitsToNat, ht]
        simp [Fin.snoc_last]
      have hxor : lutHi t = ~~~lutLo t := by
        rw [hlo, hhi]
        simp
      simp [hxor, hlo, lutCost_allOnes]
    · have hne : i.val ≠ w := fun h => hi (Fin.eq_of_val_eq h)
      have hlt : i.val < w := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hne
      let j : Fin w := ⟨i.val, hlt⟩
      have ij : i = Fin.castSucc j := Fin.eq_of_val_eq rfl
      have hlo : ∀ x, (lutLo t).getLsbD (bitsToNat x) = !x j := by
        intro x
        rw [getLsbD_lutLo_bitsToNat, ht, ij, Fin.snoc_castSucc]
      have hhi : ∀ x, (lutHi t).getLsbD (bitsToNat x) = !x j := by
        intro x
        rw [getLsbD_lutHi_bitsToNat, ht, ij, Fin.snoc_castSucc]
      have heq : lutLo t = lutHi t :=
        eq_of_getLsbD_bitsToNat fun x => (hlo x).trans (hhi x).symm
      simp [← heq]
      exact ih (lutLo t) j hlo


public class RawBits (α : Type) (width : outParam Nat) where
  toBits : α → BitVec width

public instance {n : Nat} : RawBits (BitVec n) n := ⟨id⟩

@[expose] public def digitWidth : List Nat → Nat
  | [] => 0
  | r :: rs => Nat.clog 2 r + digitWidth rs

public def digitBits : (rs : List Nat) → Fin rs.prod → Fin (digitWidth rs) → Bool
  | [], _ => Fin.elim0
  | r :: rs, g =>
    Fin.append (fun i => (g.val / rs.prod).testBit i) (digitBits rs (Fin.modNat (m := r) g))

public theorem digitBits_cons_castAdd (r : Nat) (rs : List Nat) (g : Fin (r :: rs).prod)
    (i : Fin (Nat.clog 2 r)) :
    digitBits (r :: rs) g (Fin.castAdd (digitWidth rs) i) = (g.val / rs.prod).testBit i :=
  Fin.append_left _ _ i

public theorem digitBits_cons_natAdd (r : Nat) (rs : List Nat) (g : Fin (r :: rs).prod)
    (j : Fin (digitWidth rs)) :
    digitBits (r :: rs) g (Fin.natAdd (Nat.clog 2 r) j) = digitBits rs (Fin.modNat (m := r) g) j :=
  Fin.append_right _ _ j

public theorem append_val_lt {m n : Nat} {α : Type} (u : Fin m → α) (v : Fin n → α) (i : Nat)
    (h : i < m + n) (hi : i < m) : Fin.append u v ⟨i, h⟩ = u ⟨i, hi⟩ :=
  Fin.append_left u v ⟨i, hi⟩

public theorem append_val_ge {m n : Nat} {α : Type} (u : Fin m → α) (v : Fin n → α) (i : Nat)
    (h : i < m + n) (hi : m ≤ i) : Fin.append u v ⟨i, h⟩ = v ⟨i - m, by omega⟩ := by
  have := Fin.append_right u v ⟨i - m, by omega⟩
  simp only [Fin.natAdd_mk, Nat.add_sub_cancel' hi] at this
  exact this

@[expose] public def DigitsFit : (rs : List Nat) → (Fin (digitWidth rs) → Bool) → Prop
  | [], _ => True
  | r :: rs, t => (BitVec.ofFnLE fun i : Fin (Nat.clog 2 r) => t (Fin.castAdd _ i)).toNat < r ∧
      DigitsFit rs fun j => t (Fin.natAdd _ j)

public theorem exists_digitBits_eq :
    ∀ (rs : List Nat) (t : Fin (digitWidth rs) → Bool), DigitsFit rs t → ∃ g, digitBits rs g = t
  | [], t, _ => ⟨⟨0, Nat.one_pos⟩, funext fun l => l.elim0⟩
  | r :: rs, t, ⟨hx, hrest⟩ => by
    obtain ⟨g', hg'⟩ := exists_digitBits_eq rs _ hrest
    set x := (BitVec.ofFnLE fun i : Fin (Nat.clog 2 r) => t (Fin.castAdd _ i)).toNat with hxdef
    let g : Fin (r * rs.prod) := finProdFinEquiv (⟨x, hx⟩, g')
    have h1 : g.val / rs.prod = x :=
      congrArg (fun p : Fin r × Fin rs.prod => p.1.val) (finProdFinEquiv.symm_apply_apply (⟨x, hx⟩, g'))
    have h2 : Fin.modNat (m := r) g = g' :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (⟨x, hx⟩, g'))
    refine ⟨g, funext fun l => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · refine (digitBits_cons_castAdd r rs g i).trans ?_
      rw [h1, hxdef, BitVec.testBit_toNat, BitVec.getLsbD_ofFnLE]
      simp
    · refine (digitBits_cons_natAdd r rs g j).trans ?_
      rw [h2, hg']

public theorem digitFit_three (f : Fin (Nat.clog 2 3) → Bool)
    (h : (!(f ⟨0, by decide⟩ && f ⟨1, by decide⟩)) = true) : (BitVec.ofFnLE f).toNat < 3 := by
  revert f; decide

public theorem digitFit_seven (f : Fin (Nat.clog 2 7) → Bool)
    (h : (!(f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩)) = true) :
    (BitVec.ofFnLE f).toNat < 7 := by
  revert f; decide

@[expose] public def filterList {n : Nat} (p : BitVec n → Bool) : List (BitVec n) :=
  ((List.range (2 ^ n)).map (BitVec.ofNat n)).filter p

@[expose] public def filterUnrank {n : Nat} (p : BitVec n → Bool) (i : Nat) : BitVec n :=
  (filterList p).getD i 0

public theorem mem_filterList {n : Nat} (p : BitVec n → Bool) (u : BitVec n) :
    u ∈ filterList p ↔ p u = true := by
  simp only [filterList, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨a, _, hau⟩, hpa⟩
    exact hau ▸ hpa
  · exact fun hu => ⟨⟨u.toNat, u.isLt, by simp⟩, hu⟩

public theorem filterUnrank_surj {n M : Nat} (p : BitVec n → Bool)
    (hlen : (filterList p).length ≤ M) (u : BitVec n) (hu : p u = true) :
    ∃ i < M, filterUnrank p i = u := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((mem_filterList p u).mpr hu)
  refine ⟨k, hk.trans_le hlen, ?_⟩
  rw [filterUnrank, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact hget

@[expose] public def inputWires {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) : Fin (w + digitWidth rs) → Bool :=
  Fin.append (fun i => (RawBits.toBits o).getLsbD i) (digitBits rs g)

public theorem inputWires_castAdd {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) (i : Fin w) :
    inputWires rs o g (Fin.castAdd (digitWidth rs) i) = (RawBits.toBits o).getLsbD i.val :=
  Fin.append_left _ _ i

public theorem inputWires_natAdd {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) (j : Fin (digitWidth rs)) :
    inputWires rs o g (Fin.natAdd w j) = digitBits rs g j :=
  Fin.append_right _ _ j

public theorem digitBits_singleton (r : Nat) (g : Fin [r].prod) (j : Fin (digitWidth [r])) :
    digitBits [r] g j = g.val.testBit j := by
  change Fin.append _ Fin.elim0 j = _
  rw [Fin.append_elim0]
  simp [digitWidth]


public structure AffineLUTSpec (Obs : Type) {w : Nat} [RawBits Obs w] (rs : List Nat)
    (k : Nat) where
  circuit : LUTCircuit (w + digitWidth rs) k

namespace AffineLUTSpec

variable {Obs : Type} {w : Nat} [RawBits Obs w] {rs : List Nat} {k : Nat}

@[expose] public def gateCost (s : AffineLUTSpec Obs rs k) : Nat :=
  s.circuit.program.cost affineLUTCost

@[expose] public def eval (s : AffineLUTSpec Obs rs k) (o : Obs) (g : Fin rs.prod) : BitVec k :=
  BitVec.ofFnLE (s.circuit.eval affineLUTInterp (inputWires rs o g))

end AffineLUTSpec

@[expose] public def Gf2Fast (Obs : Type) {w : Nat} [RawBits Obs w] (G : Nat) :
    UnrankerClass Obs :=
  fun N k f => ∃ (rs : List Nat) (h : rs.prod = N) (c : Gf2Circuit (w + digitWidth rs) k),
    c.size ≤ G ∧ ∀ o g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs o g)) = f o (g.cast h)

public abbrev ConcreteUFast (Obs : Type) {w : Nat} [RawBits Obs w] (maxGates : Nat) :
    UnrankerClass Obs :=
  fun N k f => ∃ (rs : List Nat) (h : rs.prod = N) (spec : AffineLUTSpec Obs rs k),
    spec.gateCost ≤ maxGates ∧ ∀ o g, spec.eval o g = f o (g.cast h)

public theorem ConcreteUFast.mono {Obs : Type} {w : Nat} [RawBits Obs w] {G G' N k : Nat}
    {f : Obs → Fin N → BitVec k} (hG : G ≤ G') :
    ConcreteUFast Obs G N k f → ConcreteUFast Obs G' N k f
  | ⟨rs, h, spec, hc, he⟩ => ⟨rs, h, spec, hc.trans hG, he⟩

@[expose] public def ConcreteCostClass {Obs : Type} {w : Nat} [RawBits Obs w]
    (ConcreteUFast : UnrankerClass Obs) (maxGates : Nat) : Prop :=
  AllowsRawUnrank ConcreteUFast ∧
  ∀ (N k : Nat) (f : Obs → Fin N → BitVec k), ConcreteUFast N k f → Gf2Fast Obs maxGates N k f

section
variable {Obs : Type} {w : Nat} [RawBits Obs w]

theorem concreteUFast_gf2Fast {maxGates N k : Nat} {f : Obs → Fin N → BitVec k} :
    ConcreteUFast Obs maxGates N k f → Gf2Fast Obs maxGates N k f := by
  rintro ⟨rs, h, spec, hcost, hf⟩
  obtain ⟨d, hd, hsize⟩ := spec.circuit.exists_gf2
  exact ⟨rs, h, d, hsize.trans hcost, fun o g => by rw [hd]; exact hf o g⟩

theorem allowsRawUnrank_concreteUFast (maxGates : Nat) :
    AllowsRawUnrank (ConcreteUFast Obs maxGates) := fun k => by
  have hw : digitWidth [2 ^ k] = k := by simp [digitWidth, Nat.clog_pow]
  refine ⟨[2 ^ k], by simp,
    ⟨Cslib.Circuits.Circuit.wiring _ fun i => Fin.natAdd w (i.cast hw.symm)⟩, ?_, fun o g => ?_⟩
  · simp [AffineLUTSpec.gateCost, Cslib.Circuits.Circuit.wiring]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [AffineLUTSpec.eval, BitVec.getLsbD_ofFnLE, hi, ↓reduceDIte,
      Cslib.Circuits.Circuit.eval_wiring, Function.comp_apply, inputWires_natAdd,
      digitBits_singleton]
    rfl

public theorem concreteCostClass (Obs : Type) {w : Nat} [RawBits Obs w] (maxGates : Nat) :
    ConcreteCostClass (ConcreteUFast Obs maxGates) maxGates :=
  ⟨allowsRawUnrank_concreteUFast maxGates, fun _ _ _ => concreteUFast_gf2Fast⟩

public theorem exists_concreteCostClass (Obs : Type) {w : Nat} [RawBits Obs w] (maxGates : Nat) :
    ∃ UFast : UnrankerClass Obs, ConcreteCostClass UFast maxGates :=
  ⟨ConcreteUFast Obs maxGates, concreteCostClass Obs maxGates⟩

end


public structure traceBitModel {nRows nCols : Nat}
    (sys : ArxGf2System nRows nCols) {In Out : Type} (f : In → Out) where
  basisOf    : In → BitVec nCols
  extractObs : Out → BitVec sys.obs.length
  packTarget : BitVec sys.targets.length → In
  carries_ok : ∀ x, ∀ rel ∈ sys.carries, rel.holds (sys.evalRow (basisOf x))
  obs_ok     : ∀ x, extractObs (f x) = packTrace (sys.evalRow (basisOf x)) sys.obs
  target_ok  : ∀ x, packTarget (packTrace (sys.evalRow (basisOf x)) sys.targets) = x

@[expose] public def traceBitModel.make
    {nRows nCols : Nat} {sys : ArxGf2System nRows nCols} {In Out : Type} {f : In → Out}
    (model : traceBitModel sys f) (c : Circuit nRows) (h : c.check sys = true) :
    GuessInversion f (BitVec c.guesses.length) where
  reconstruct y g := model.packTarget (c.evalBool sys (model.extractObs y) g)
  witness x       := packTrace (sys.evalRow (model.basisOf x)) c.guesses
  complete x      := by
    rw [model.obs_ok x, c.check_sound sys h (model.basisOf x) (model.carries_ok x),
      model.target_ok x]

variable {State Obs : Type}

public structure VerifiedUnranker (f : State → Obs) {k : Nat} (witness : State → BitVec k)
    (N : Nat) where
  valid         : Obs → BitVec k → Prop
  unrank        : Obs → Fin N → BitVec k
  witness_valid : ∀ s : State, valid (f s) (witness s)
  unrank_surj   : ∀ (out : Obs) (w : BitVec k),
                    valid out w → ∃ g : Fin N, unrank out g = w

/--
Characterization of what I mean by "cost". Very useful for later proofs that
invoke CSLib's cost constraints for the seed map.

A decoder of search size  N belongs to ast if there is a verified circuit
circ with k guessed bits.
-/
@[expose] public def ast {nRows nCols : Nat} (sys : ArxGf2System nRows nCols)
    {f : State → Obs} (model : traceBitModel sys f) : perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (circ : Circuit nRows) (h : circ.check sys = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (model.make circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

@[expose] public def PrunedCircuitIRFast {nRows nCols : Nat} (sys : ArxGf2System nRows nCols)
    {f : State → Obs} (model : traceBitModel sys f) (UFast : UnrankerClass Obs) :
    perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (k : Nat) (circ : Circuit nRows) (h : circ.check sys = true)
      (hk : circ.guesses.length = k)
      (unrank : Obs → Fin N → BitVec k),
      UFast N k unrank ∧
      decode = fun out g =>
        (hk ▸ model.make circ h).reconstruct out (unrank out g)

variable {nRows nCols : Nat} {sys : ArxGf2System nRows nCols} {f : State → Obs}

public theorem haveToGuessXTimes_of_checkedCircuit (model : traceBitModel sys f)
    (circ : Circuit nRows) (h : circ.check sys = true) :
    HaveToGuessXTimes f (ast sys model) (2 ^ circ.guesses.length) := by
  let sol := model.make circ h
  exact ⟨{
    reconstruct := fun y g => sol.reconstruct y (BitVec.ofFin g)
    witness     := fun x => (sol.witness x).toFin
    complete    := fun x => sol.complete x
  }, ⟨circ, h, rfl, rfl⟩⟩

public theorem ast_to_pruned (model : traceBitModel sys f) {UFast : UnrankerClass Obs}
    (hraw : AllowsRawUnrank UFast) {N : Nat} :
    HaveToGuessXTimes f (ast sys model) N →
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N := by
  have hsub : ∀ {N decode}, ast sys model N decode →
      PrunedCircuitIRFast sys model UFast N decode := by
    rintro _ _ ⟨circ, hcheck, hN, rfl⟩
    subst hN
    exact ⟨circ.guesses.length, circ, hcheck, rfl, fun _ => BitVec.ofFin, hraw _, rfl⟩
  rintro ⟨R, hR⟩
  exact ⟨R, hsub hR⟩

theorem haveToGuessXTimes_of_unrankedDecoder (model : traceBitModel sys f)
    {Fast : perGuessCostClass State Obs} {N k : Nat}
    (circ : Circuit nRows) (h : circ.check sys = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker f (hk ▸ model.make circ h).witness N)
    (hfast : Fast N fun out g => (hk ▸ model.make circ h).reconstruct out (U.unrank out g)) :
    HaveToGuessXTimes f Fast N :=
  let sol := hk ▸ model.make circ h
  have hex s := U.unrank_surj _ _ (U.witness_valid s)
  ⟨{
    reconstruct := fun out g => sol.reconstruct out (U.unrank out g)
    witness     := fun s => (hex s).choose
    complete    := fun s => by rw [(hex s).choose_spec]; exact sol.complete s
  }, hfast⟩

public theorem haveToGuessXTimes_of_verifiedUnranker (model : traceBitModel sys f)
    {UFast : UnrankerClass Obs} {N k : Nat}
    (circ : Circuit nRows) (h : circ.check sys = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker f (hk ▸ model.make circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N :=
  haveToGuessXTimes_of_unrankedDecoder model circ h hk U ⟨k, circ, h, hk, U.unrank, hfast, rfl⟩

