module

public import Minecraft.Computability.CircuitIR
public import Minecraft.Computability.Reconstructor
public import Cslib.Computability.Circuit.Simulation
import Mathlib.Tactic.Linter.Style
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

public theorem Cslib.Circuits.Program.cost_append {σ : Signature} {n k g₁ g₂ : Nat}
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

public def gf2Interp : Interpretation gf2Sig Bool
  | .const b, _ => b
  | .xor, x => x 0 ^^ x 1
  | .and, x => x 0 && x 1

public def bitsToNat : {w : Nat} → (Fin w → Bool) → Nat
  | 0, _ => 0
  | w + 1, x => bitsToNat (Fin.init x) + 2 ^ w * (x (Fin.last w)).toNat

theorem bitsToNat_lt : ∀ {w : Nat} (x : Fin w → Bool), bitsToNat x < 2 ^ w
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

public def affineLUTInterp : Interpretation affineLUTSig Bool
  | .gate op, x => gf2Interp op x
  | .lut _ t, x => t.getLsbD (bitsToNat x)

public abbrev Gf2Circuit (n m : Nat) := Cslib.Circuits.Circuit gf2Sig n m
public abbrev LUTCircuit (n m : Nat) := Cslib.Circuits.Circuit affineLUTSig n m

def lutLo {w : Nat} (t : BitVec (2 ^ (w + 1))) : BitVec (2 ^ w) :=
  t.extractLsb' 0 (2 ^ w)

def lutHi {w : Nat} (t : BitVec (2 ^ (w + 1))) : BitVec (2 ^ w) :=
  t.extractLsb' (2 ^ w) (2 ^ w)

public def lutCost : {w : Nat} → BitVec (2 ^ w) → Nat
  | 0, _ => 1
  | _ + 1, t =>
    if lutLo t = lutHi t then lutCost (lutLo t)
    else if lutLo t = 0 ∧ lutHi t = BitVec.allOnes _ then 0
    else if lutHi t = ~~~lutLo t then lutCost (lutLo t) + 1
    else if lutLo t = 0 then lutCost (lutHi t) + 1
    else if lutHi t = 0 then lutCost (lutLo t) + 2
    else lutCost (lutLo t) + lutCost (lutHi t) + 3

theorem getLsbD_bitsToNat_succ {w : Nat} (t : BitVec (2 ^ (w + 1))) (x : Fin (w + 1) → Bool) :
    t.getLsbD (bitsToNat x) =
      if x (Fin.last w) then (lutHi t).getLsbD (bitsToNat (Fin.init x))
      else (lutLo t).getLsbD (bitsToNat (Fin.init x)) := by
  have h := bitsToNat_lt (Fin.init x)
  cases hx : x (Fin.last w) <;> simp [bitsToNat, hx, lutLo, lutHi, h, Nat.add_comm]

section
variable {n : Nat} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}

theorem synthesis_xor (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis gf2Interp s {fun x => f x ^^ g x} 1 := by
  simpa [gf2Interp] using
    Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg) Gf2Op.xor

theorem synthesis_and (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis gf2Interp s {fun x => f x && g x} 1 := by
  simpa [gf2Interp] using
    Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg) Gf2Op.and

end

theorem synthesis_lut : ∀ {w n : Nat} (t : BitVec (2 ^ w)) (select : Fin w → Fin n),
    Synthesis gf2Interp (Cslib.Circuits.inputs n)
      {fun x => t.getLsbD (bitsToNat (x ∘ select))} (lutCost t)
  | 0, n, t, select => by
    have h := Synthesis.gate (I := gf2Interp) (s := Cslib.Circuits.inputs n)
      (Gf2Op.const (t.getLsbD 0)) Fin.elim0 (fun i => i.elim0)
    simpa [bitsToNat, lutCost, gf2Interp] using h
  | w + 1, n, t, select => by
    let f₀ : (Fin n → Bool) → Bool := fun x =>
      (lutLo t).getLsbD (bitsToNat (x ∘ (select ∘ Fin.castSucc)))
    let f₁ : (Fin n → Bool) → Bool := fun x =>
      (lutHi t).getLsbD (bitsToNat (x ∘ (select ∘ Fin.castSucc)))
    let top : (Fin n → Bool) → Bool := fun x => x (select (Fin.last w))
    have htop : top ∈ Cslib.Circuits.inputs n := ⟨_, rfl⟩
    have h₀ : Synthesis gf2Interp _ {f₀} _ := synthesis_lut (lutLo t) (select ∘ Fin.castSucc)
    have h₁ : Synthesis gf2Interp _ {f₁} _ := synthesis_lut (lutHi t) (select ∘ Fin.castSucc)
    have hsplit : (fun x => t.getLsbD (bitsToNat (x ∘ select))) =
        fun x => if top x then f₁ x else f₀ x := by
      funext x; rw [getLsbD_bitsToNat_succ]; rfl
    rw [hsplit, lutCost]
    have hlt (x : Fin n → Bool) := bitsToNat_lt (x ∘ (select ∘ Fin.castSucc))
    split_ifs with hsame hproj hnot hlo hhi
    · have : (fun x => if top x then f₁ x else f₀ x) = f₀ := by
        funext x; simp [f₀, f₁, hsame]
      rw [this]; exact h₀
    · have : (fun x => if top x then f₁ x else f₀ x) = top := by
        funext x; cases top x <;> simp [f₀, f₁, hproj.1, hproj.2, hlt]
      rw [this]; exact Synthesis.of_mem htop
    · have : (fun x => if top x then f₁ x else f₀ x) = fun x => f₀ x ^^ top x := by
        funext x; cases top x <;> simp [f₀, f₁, hnot, hlt]
      rw [this]
      exact h₀.trans (synthesis_xor (f := f₀) (g := top) (by simp) (by simp [htop]))
    · have : (fun x => if top x then f₁ x else f₀ x) = fun x => top x && f₁ x := by
        funext x; cases top x <;> simp [f₀, hlo]
      rw [this]
      exact h₁.trans (synthesis_and (f := top) (g := f₁) (by simp [htop]) (by simp))
    · have : (fun x => if top x then f₁ x else f₀ x) = fun x => f₀ x ^^ (top x && f₀ x) := by
        funext x; cases top x <;> simp [f₁, hhi]
      rw [this]
      exact h₀.trans ((synthesis_and (f := top) (g := f₀) (by simp [htop]) (by simp)).trans
        (synthesis_xor (f := f₀) (g := fun x => top x && f₀ x) (by simp) (by simp)))
    · have : (fun x => if top x then f₁ x else f₀ x) =
          fun x => f₀ x ^^ (top x && (f₀ x ^^ f₁ x)) := by
        funext x; cases top x <;> cases f₀ x <;> simp
      rw [this]
      exact ((h₀.union h₁).trans
        ((synthesis_xor (f := f₀) (g := f₁) (by simp) (by simp)).trans
        ((synthesis_and (f := top) (g := fun x => f₀ x ^^ f₁ x) (by simp [htop]) (by simp)).trans
        (synthesis_xor (f := f₀) (g := fun x => top x && (f₀ x ^^ f₁ x)) (by simp) (by simp)))
        )).mono subset_rfl subset_rfl (by omega)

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

@[expose] public def xorInto (i k : Fin m) : LUTCircuit m m :=
  ⟨.gate .empty ⟨.gate .xor, fun a => .input (if a.val = 0 then i else k)⟩,
    fun j => if j = k then .gate 0 else .input j⟩

@[expose] public def notInto (k : Fin m) : LUTCircuit m m :=
  ⟨.gate (.gate .empty ⟨.gate (.const true), Fin.elim0⟩)
      ⟨.gate .xor, fun a => if a.val = 0 then .gate 0 else .input k⟩,
    fun j => if j = k then .gate 1 else .input j⟩

@[expose] public def andXorInto (i j k : Fin m) : LUTCircuit m m :=
  ⟨.gate (.gate .empty ⟨.gate .and, fun a => .input (if a.val = 0 then i else j)⟩)
      ⟨.gate .xor, fun a => if a.val = 0 then .gate 0 else .input k⟩,
    fun l => if l = k then .gate 1 else .input l⟩

theorem eval_xorInto (i k : Fin m) (x : Fin m → Bool) :
    (xorInto i k).eval affineLUTInterp x = Function.update x k (x i ^^ x k) := by
  funext j
  by_cases hj : j = k <;> simp [xorInto, Cslib.Circuits.Circuit.eval, Program.trace, Program.eval,
    Line.eval, affineLUTInterp, gf2Interp, hj]
  rfl

public theorem eval_notInto (k : Fin m) (x : Fin m → Bool) :
    (notInto k).eval affineLUTInterp x = Function.update x k (!x k) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [notInto, Cslib.Circuits.Circuit.eval, Program.trace, Program.eval, Line.eval,
      affineLUTInterp, gf2Interp]
    show (true ^^ x j) = !x j
    simp
  · simp [notInto, Cslib.Circuits.Circuit.eval, Program.trace, hj]

public theorem eval_andXorInto (i j k : Fin m) (x : Fin m → Bool) :
    (andXorInto i j k).eval affineLUTInterp x = Function.update x k ((x i && x j) ^^ x k) := by
  funext l
  by_cases hl : l = k <;> simp [andXorInto, Cslib.Circuits.Circuit.eval, Program.trace,
    Program.eval, Line.eval, affineLUTInterp, gf2Interp, hl]
  rfl

@[expose] public def parity (x : Fin m → Bool) (ts : List (Fin m)) : Bool :=
  ts.foldr (fun i acc => x i ^^ acc) false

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

theorem cost_xorList (ts : List (Fin m)) (k : Fin m) :
    (xorList ts k).program.cost affineLUTCost = ts.length := by
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    simp only [xorList, List.foldr_cons] at ih ⊢
    rw [Cslib.Circuits.Circuit.cost_comp, ih]
    rfl

def notList (ts : List (Fin m)) : LUTCircuit m m :=
  ts.foldr (fun i c => (notInto i).comp c) (Cslib.Circuits.Circuit.wiring _ id)

theorem eval_notList (ts : List (Fin m)) (hts : ts.Nodup) (x : Fin m → Bool) :
    (notList ts).eval affineLUTInterp x = fun j => if j ∈ ts then !x j else x j := by
  induction ts with
  | nil => simp [notList]
  | cons i ts ih =>
    obtain ⟨hi, hts⟩ := List.nodup_cons.mp hts
    simp only [notList, List.foldr_cons, Cslib.Circuits.Circuit.eval_comp] at ih ⊢
    rw [ih hts, eval_notInto]
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hj]

theorem cost_notList (ts : List (Fin m)) :
    (notList ts).program.cost affineLUTCost = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons i ts ih =>
    simp only [notList, List.foldr_cons] at ih ⊢
    rw [Cslib.Circuits.Circuit.cost_comp, ih]
    rfl

end

def lutGate {n w : Nat} (sel : Fin w → Fin n) (T : BitVec (2 ^ w)) :
    LUTCircuit n 1 :=
  ⟨.gate .empty ⟨.lut w T, fun a => .input (sel a)⟩, fun _ => .gate 0⟩

public def lutLayer {n w : Nat} (sel : Fin w → Fin n) :
    (k : Nat) → (Fin k → BitVec (2 ^ w)) → LUTCircuit n k
  | 0, _ => Cslib.Circuits.Circuit.wiring _ Fin.elim0
  | k + 1, T => (lutLayer sel k fun j => T j.castSucc).append (lutGate sel (T (Fin.last k)))

public theorem eval_lutLayer {n w : Nat} (sel : Fin w → Fin n) :
    ∀ (k : Nat) (T : Fin k → BitVec (2 ^ w)) (x : Fin n → Bool) (j : Fin k),
      (lutLayer sel k T).eval affineLUTInterp x j = (T j).getLsbD (bitsToNat (x ∘ sel))
  | 0, _, _, j => j.elim0
  | k + 1, T, x, j => by
    rw [lutLayer, Cslib.Circuits.Circuit.eval_append]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact Fin.append_right _ _ (0 : Fin 1)
    · refine (Fin.append_left _ _ i).trans ?_
      exact eval_lutLayer sel k _ x i

public class RawBits (α : Type) (width : outParam Nat) where
  toBits : α → BitVec width

public instance {n : Nat} : RawBits (BitVec n) n := ⟨id⟩

public def bvOfFn {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

public lemma getLsbD_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) :
    (bvOfFn f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false := by
  simp only [bvOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

public lemma getElem_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvOfFn f)[i] = f ⟨i, hi⟩ := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_bvOfFn]
  simp [hi]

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
  | r :: rs, t => (bvOfFn fun i : Fin (Nat.clog 2 r) => t (Fin.castAdd _ i)).toNat < r ∧
      DigitsFit rs fun j => t (Fin.natAdd _ j)

public theorem exists_digitBits_eq :
    ∀ (rs : List Nat) (t : Fin (digitWidth rs) → Bool), DigitsFit rs t → ∃ g, digitBits rs g = t
  | [], t, _ => ⟨⟨0, Nat.one_pos⟩, funext fun l => l.elim0⟩
  | r :: rs, t, ⟨hx, hrest⟩ => by
    obtain ⟨g', hg'⟩ := exists_digitBits_eq rs _ hrest
    set x := (bvOfFn fun i : Fin (Nat.clog 2 r) => t (Fin.castAdd _ i)).toNat with hxdef
    let g : Fin (r * rs.prod) := finProdFinEquiv (⟨x, hx⟩, g')
    have h1 : g.val / rs.prod = x :=
      congrArg (fun p : Fin r × Fin rs.prod => p.1.val) (finProdFinEquiv.symm_apply_apply (⟨x, hx⟩, g'))
    have h2 : Fin.modNat (m := r) g = g' :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (⟨x, hx⟩, g'))
    refine ⟨g, funext fun l => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · refine (digitBits_cons_castAdd r rs g i).trans ?_
      rw [h1, hxdef, BitVec.testBit_toNat, getLsbD_bvOfFn]
      simp
    · refine (digitBits_cons_natAdd r rs g j).trans ?_
      rw [h2, hg']

public theorem digitFit_three (f : Fin (Nat.clog 2 3) → Bool)
    (h : (!(f ⟨0, by decide⟩ && f ⟨1, by decide⟩)) = true) : (bvOfFn f).toNat < 3 := by
  revert f; decide

public theorem digitFit_seven (f : Fin (Nat.clog 2 7) → Bool)
    (h : (!(f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩)) = true) :
    (bvOfFn f).toNat < 7 := by
  revert f; decide

@[expose] public def inputWires {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) : Fin (w + digitWidth rs) → Bool :=
  Fin.append (fun i => (RawBits.toBits o).getLsbD i) (digitBits rs g)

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
  bvOfFn (s.circuit.eval affineLUTInterp (inputWires rs o g))

end AffineLUTSpec

@[expose] public def Gf2Fast (Obs : Type) {w : Nat} [RawBits Obs w] (G : Nat) :
    UnrankerClass Obs :=
  fun N k f => ∃ (rs : List Nat) (h : rs.prod = N) (c : Gf2Circuit (w + digitWidth rs) k),
    c.size ≤ G ∧ ∀ o g, bvOfFn (c.eval gf2Interp (inputWires rs o g)) = f o (g.cast h)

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
    simp only [AffineLUTSpec.eval, getLsbD_bvOfFn, hi, ↓reduceDIte,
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

public structure prngToBitReconstructor {nRows nCols : Nat}
    (sys : ArxGf2System nRows nCols) {In Out : Type} (f : In → Out) where
  basisOf    : In → BitVec nCols
  extractObs : Out → BitVec sys.obs.length
  packTarget : BitVec sys.targets.length → In
  carries_ok : ∀ x, ∀ rel ∈ sys.carries, rel.holds (sys.evalRow (basisOf x))
  obs_ok     : ∀ x, extractObs (f x) = packTrace (sys.evalRow (basisOf x)) sys.obs
  target_ok  : ∀ x, packTarget (packTrace (sys.evalRow (basisOf x)) sys.targets) = x

@[expose] public def prngToBitReconstructor.make
    {nRows nCols : Nat} {sys : ArxGf2System nRows nCols} {In Out : Type} {f : In → Out}
    (model : prngToBitReconstructor sys f) (c : Circuit nRows) (h : c.check sys = true) :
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
Characterization of what we mean by "cost". Very useful for later proofs that
invokes CSlib's cost constraints for RNG.

A decoder of search size  N belongs to ast if there is a verified circuit
circ with k guessed bits.
-/
@[expose] public def ast {nRows nCols : Nat} (sys : ArxGf2System nRows nCols)
    {f : State → Obs} (model : prngToBitReconstructor sys f) : perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (circ : Circuit nRows) (h : circ.check sys = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (model.make circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

@[expose] public def PrunedCircuitIRFast {nRows nCols : Nat} (sys : ArxGf2System nRows nCols)
    {f : State → Obs} (model : prngToBitReconstructor sys f) (UFast : UnrankerClass Obs) :
    perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (k : Nat) (circ : Circuit nRows) (h : circ.check sys = true)
      (hk : circ.guesses.length = k)
      (unrank : Obs → Fin N → BitVec k),
      UFast N k unrank ∧
      decode = fun out g =>
        (hk ▸ model.make circ h).reconstruct out (unrank out g)

variable {nRows nCols : Nat} {sys : ArxGf2System nRows nCols} {f : State → Obs}

public theorem haveToGuessXTimes_of_checkedCircuit (model : prngToBitReconstructor sys f)
    (circ : Circuit nRows) (h : circ.check sys = true) :
    HaveToGuessXTimes f (ast sys model) (2 ^ circ.guesses.length) := by
  let sol := model.make circ h
  exact ⟨{
    reconstruct := fun y g => sol.reconstruct y (BitVec.ofFin g)
    witness     := fun x => (sol.witness x).toFin
    complete    := fun x => sol.complete x
  }, ⟨circ, h, rfl, rfl⟩⟩

public theorem ast_to_pruned (model : prngToBitReconstructor sys f) {UFast : UnrankerClass Obs}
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

theorem haveToGuessXTimes_of_unrankedDecoder (model : prngToBitReconstructor sys f)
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

public theorem haveToGuessXTimes_of_verifiedUnranker (model : prngToBitReconstructor sys f)
    {UFast : UnrankerClass Obs} {N k : Nat}
    (circ : Circuit nRows) (h : circ.check sys = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker f (hk ▸ model.make circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N :=
  haveToGuessXTimes_of_unrankedDecoder model circ h hk U ⟨k, circ, h, hk, U.unrank, hfast, rfl⟩
