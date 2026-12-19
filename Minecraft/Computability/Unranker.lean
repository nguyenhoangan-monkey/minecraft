module

public import Minecraft.Computability.CircuitIR
public import Cslib.Computability.Circuit.Simulation
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Synthesis

open Cslib.Circuits (Signature Interpretation Program Synthesis Wire)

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

/-! ## Gate sets

An unranker is written as a circuit over `affineLUTSig`: GF(2) gates (`xor`, `and`, constants)
plus lookup tables. Its price is measured against plain GF(2) circuits over `gf2Sig`. A lookup
table is charged the size of a GF(2) circuit that computes it (`lutCost`), and
`gf2_simulatesWithCost` proves that charge honest, so no computation can hide inside a table. -/

/-- Weighted cost adds up when one program is continued by another. -/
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

public inductive Gf2Op where
  | const (b : Bool)
  | xor
  | and

/-- The GF(2) basis: exclusive or, conjunction and constants, each one gate. -/
public abbrev gf2Sig : Signature where
  Op := Gf2Op
  Arity
    | .const _ => 0
    | .xor | .and => 2

@[expose] public def gf2Interp : Interpretation gf2Sig Bool
  | .const b, _ => b
  | .xor, x => x 0 ^^ x 1
  | .and, x => x 0 && x 1

/-- The number whose little-endian binary digits are `x`; the last input is the top bit. -/
@[expose] public def bitsToNat : {w : Nat} → (Fin w → Bool) → Nat
  | 0, _ => 0
  | w + 1, x => bitsToNat (Fin.init x) + 2 ^ w * (x (Fin.last w)).toNat

theorem bitsToNat_lt : ∀ {w : Nat} (x : Fin w → Bool), bitsToNat x < 2 ^ w
  | 0, _ => by simp [bitsToNat]
  | w + 1, x => by
    have := bitsToNat_lt (Fin.init x)
    cases hx : x (Fin.last w) <;> simp [bitsToNat, hx, Nat.pow_succ] <;> omega

public inductive AffineLUTOp where
  | gate (op : Gf2Op)
  /-- A `w`-input lookup table; input `i` is bit `i` of the row index. -/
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

/-! ### Pricing a lookup table -/

/-- The rows of a table whose top input is `0`. -/
@[expose] public def lutLo {w : Nat} (t : BitVec (2 ^ (w + 1))) : BitVec (2 ^ w) :=
  t.extractLsb' 0 (2 ^ w)

/-- The rows of a table whose top input is `1`. -/
@[expose] public def lutHi {w : Nat} (t : BitVec (2 ^ (w + 1))) : BitVec (2 ^ w) :=
  t.extractLsb' (2 ^ w) (2 ^ w)

/--
The size of a GF(2) circuit computing a table, built by Shannon expansion on the top input:
`f = f₀ ⊕ (top ∧ (f₀ ⊕ f₁))` with `f₀`, `f₁` the two halves. Cheaper forms are used when the
halves are related: equal halves ignore `top`, complementary halves give `f₀ ⊕ top`, and a zero
half gives `top ∧ f₁` or `f₀ ⊕ (top ∧ f₀)`. A table with no inputs is one constant gate.
-/
@[expose] public def lutCost : {w : Nat} → BitVec (2 ^ w) → Nat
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

/-- `lutCost t` GF(2) gates compute the table `t` read at any `w` of the inputs. The proof follows
the cases of `lutCost`, building each half first and then combining them. -/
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
    · -- equal halves: the top input is irrelevant
      have : (fun x => if top x then f₁ x else f₀ x) = f₀ := by
        funext x; simp [f₀, f₁, hsame]
      rw [this]; exact h₀
    · -- the table is the top input itself
      have : (fun x => if top x then f₁ x else f₀ x) = top := by
        funext x; cases top x <;> simp [f₀, f₁, hproj.1, hproj.2, hlt]
      rw [this]; exact Synthesis.of_mem htop
    · -- complementary halves: `f₀ ⊕ top`
      have : (fun x => if top x then f₁ x else f₀ x) = fun x => f₀ x ^^ top x := by
        funext x; cases top x <;> simp [f₀, f₁, hnot, hlt]
      rw [this]
      exact h₀.trans (synthesis_xor (f := f₀) (g := top) (by simp) (by simp [htop]))
    · -- zero low half: `top ∧ f₁`
      have : (fun x => if top x then f₁ x else f₀ x) = fun x => top x && f₁ x := by
        funext x; cases top x <;> simp [f₀, hlo]
      rw [this]
      exact h₁.trans (synthesis_and (f := top) (g := f₁) (by simp [htop]) (by simp))
    · -- zero high half: `f₀ ⊕ (top ∧ f₀)`
      have : (fun x => if top x then f₁ x else f₀ x) = fun x => f₀ x ^^ (top x && f₀ x) := by
        funext x; cases top x <;> simp [f₁, hhi]
      rw [this]
      exact h₀.trans ((synthesis_and (f := top) (g := f₀) (by simp [htop]) (by simp)).trans
        (synthesis_xor (f := f₀) (g := fun x => top x && f₀ x) (by simp) (by simp)))
    · -- general case: `f₀ ⊕ (top ∧ (f₀ ⊕ f₁))`
      have : (fun x => if top x then f₁ x else f₀ x) =
          fun x => f₀ x ^^ (top x && (f₀ x ^^ f₁ x)) := by
        funext x; cases top x <;> cases f₀ x <;> simp
      rw [this]
      exact ((h₀.union h₁).trans
        ((synthesis_xor (f := f₀) (g := f₁) (by simp) (by simp)).trans
        ((synthesis_and (f := top) (g := fun x => f₀ x ^^ f₁ x) (by simp [htop]) (by simp)).trans
        (synthesis_xor (f := f₀) (g := fun x => top x && (f₀ x ^^ f₁ x)) (by simp) (by simp)))
        )).mono subset_rfl subset_rfl (by omega)

/-- The price of each affine+LUT gate: one for a GF(2) gate, `lutCost` for a table. -/
@[expose] public def affineLUTCost : AffineLUTOp → Nat
  | .gate _ => 1
  | .lut _ t => lutCost t

/-- Every affine+LUT gate can be replaced by GF(2) gates within its price. -/
public theorem gf2_simulatesWithCost :
    gf2Interp.SimulatesWithCost affineLUTInterp affineLUTCost
  | .gate op => ⟨⟨.gate .empty ⟨op, Wire.input⟩, fun _ => .gate 0⟩, fun _ => rfl, le_rfl⟩
  | .lut _ t => (synthesis_lut t id).exists_circuit

/-- An affine+LUT circuit has an equivalent GF(2) circuit no larger than its weighted cost. -/
public theorem LUTCircuit.exists_gf2 {n m : Nat} (c : LUTCircuit n m) :
    ∃ d : Gf2Circuit n m, d.eval gf2Interp = c.eval affineLUTInterp ∧
      d.size ≤ c.program.cost affineLUTCost :=
  c.exists_simulationWithCost affineLUTCost gf2_simulatesWithCost

/-! ## Unranker inputs -/

/--
The raw bits of an observation. The encoding is fixed once per observation type and is part of
the trusted specification: an unranker that could choose its own encoding could hide
computation in it.
-/
public class RawBits (α : Type) (width : outParam Nat) where
  toBits : α → BitVec width

public instance {n : Nat} : RawBits (BitVec n) n := ⟨id⟩

/-- A pair is read as `a ++ b`: the second component supplies the low bits. -/
public instance {α β : Type} {a b : Nat} [RawBits α a] [RawBits β b] :
    RawBits (α × β) (a + b) :=
  ⟨fun p => RawBits.toBits p.1 ++ RawBits.toBits p.2⟩

@[expose] public def bvOfFn {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

@[simp]
public lemma getLsbD_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) :
    (bvOfFn f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false := by
  simp only [bvOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

@[simp]
public lemma getElem_bvOfFn {n : Nat} (f : Fin n → Bool) (i : Nat) (hi : i < n) :
    (bvOfFn f)[i] = f ⟨i, hi⟩ := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_bvOfFn]
  simp [hi]

/-- Wires holding the digits for the radices `rs`: `⌈log₂ r⌉` for each radix `r`. -/
@[expose] public def digitWidth : List Nat → Nat
  | [] => 0
  | r :: rs => Nat.clog 2 r + digitWidth rs

/--
The mixed-radix digits of a guess index, most significant first, each in little-endian binary.
Enumerating the indices in order is a nest of loops, one per radix, so these wires are free:
this is how `AllowsRawUnrank`'s loop counter generalizes to radices that are not powers of two.
-/
@[expose] public def digitBits : (rs : List Nat) → Fin rs.prod → Fin (digitWidth rs) → Bool
  | [], _ => Fin.elim0
  | r :: rs, g =>
    Fin.append (fun i => (g.val / rs.prod).testBit i) (digitBits rs (Fin.modNat (m := r) g))

/-- The input wires of an unranker circuit: the observation's raw bits, then the digits. -/
@[expose] public def inputWires {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) : Fin (w + digitWidth rs) → Bool :=
  Fin.append (fun i => (RawBits.toBits o).getLsbD i) (digitBits rs g)

public theorem inputWires_natAdd {Obs : Type} {w : Nat} [RawBits Obs w] (rs : List Nat)
    (o : Obs) (g : Fin rs.prod) (j : Fin (digitWidth rs)) :
    inputWires rs o g (Fin.natAdd w j) = digitBits rs g j :=
  Fin.append_right _ _ j

/-- With a single radix the digit is the index itself. -/
public theorem digitBits_singleton (r : Nat) (g : Fin [r].prod) (j : Fin (digitWidth [r])) :
    digitBits [r] g j = g.val.testBit j := by
  change Fin.append _ Fin.elim0 j = _
  rw [Fin.append_elim0]
  simp [digitWidth]

/-! ## Affine+LUT unrankers -/

/--
An unranker written as an affine+LUT circuit that reads the observation's raw bits and the
digits of the guess index for the radices `rs`. Its price `gateCost` is computed from the
circuit, never declared.
-/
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

/--
The yardstick: `f` is computed, on every observation and guess index, by a GF(2) circuit of at
most `G` gates reading the raw bits and the digits for some factorization `N = rs.prod`.
-/
@[expose] public def Gf2Fast (Obs : Type) {w : Nat} [RawBits Obs w] (G : Nat) :
    UnrankerClass Obs :=
  fun N k f => ∃ (rs : List Nat) (h : rs.prod = N) (c : Gf2Circuit (w + digitWidth rs) k),
    c.size ≤ G ∧ ∀ o g, bvOfFn (c.eval gf2Interp (inputWires rs o g)) = f o (g.cast h)

/-- `f` is computed by an affine+LUT unranker whose computed price is at most `maxGates`. -/
public abbrev ConcreteUFast (Obs : Type) {w : Nat} [RawBits Obs w] (maxGates : Nat) :
    UnrankerClass Obs :=
  fun N k f => ∃ (rs : List Nat) (h : rs.prod = N) (spec : AffineLUTSpec Obs rs k),
    spec.gateCost ≤ maxGates ∧ ∀ o g, spec.eval o g = f o (g.cast h)

/--
A sound cost class at budget `maxGates`: reading a loop counter is allowed, and everything the
class accepts really is computed by a GF(2) circuit within the budget. The inclusion points
from the class to the cheap functions, so the class can hide no expensive computation.
-/
@[expose] public def ConcreteCostClass {Obs : Type} {w : Nat} [RawBits Obs w]
    (ConcreteUFast : UnrankerClass Obs) (maxGates : Nat) : Prop :=
  AllowsRawUnrank ConcreteUFast ∧
  ∀ (N k : Nat) (f : Obs → Fin N → BitVec k), ConcreteUFast N k f → Gf2Fast Obs maxGates N k f

section
variable {Obs : Type} {w : Nat} [RawBits Obs w]

/-- An affine+LUT unranker's computed price bounds its GF(2) circuit size. -/
public theorem concreteUFast_gf2Fast {maxGates N k : Nat} {f : Obs → Fin N → BitVec k} :
    ConcreteUFast Obs maxGates N k f → Gf2Fast Obs maxGates N k f := by
  rintro ⟨rs, h, spec, hcost, hf⟩
  obtain ⟨d, hd, hsize⟩ := spec.circuit.exists_gf2
  exact ⟨rs, h, d, hsize.trans hcost, fun o g => by rw [hd]; exact hf o g⟩

/-- Reading the guess index in binary is pure wiring, so it costs no gates. -/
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
@[expose] public def ast (sys : ArxGf2System) {f : State → Obs}
    (model : prngToBitReconstructor sys f) : perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (circ : Circuit) (h : circ.check sys = true)
      (hN : 2 ^ circ.guesses.length = N),
      decode = fun out g =>
        (model.mkReconstructor circ h).reconstruct out (BitVec.ofFin (g.cast hN.symm))

@[expose] public def PrunedCircuitIRFast (sys : ArxGf2System) {f : State → Obs}
    (model : prngToBitReconstructor sys f) (UFast : UnrankerClass Obs) :
    perGuessCostClass State Obs :=
  fun N decode =>
    ∃ (k : Nat) (circ : Circuit) (h : circ.check sys = true)
      (hk : circ.guesses.length = k)
      (unrank : Obs → Fin N → BitVec k),
      UFast N k unrank ∧
      decode = fun out g =>
        (hk ▸ model.mkReconstructor circ h).reconstruct out (unrank out g)

variable {sys : ArxGf2System} {f : State → Obs}

public theorem haveToGuessXTimes_of_checkedCircuit (model : prngToBitReconstructor sys f)
    (circ : Circuit) (h : circ.check sys = true) :
    HaveToGuessXTimes f (ast sys model) (2 ^ circ.guesses.length) := by
  let sol := model.mkReconstructor circ h
  exact ⟨{
    reconstruct := fun y g => sol.reconstruct y (BitVec.ofFin g)
    witness     := fun x => (sol.witness x).toFin
    complete    := fun x => sol.complete x
    complexity  := ⟨circ, h, rfl, rfl⟩
  }, trivial⟩

public theorem ast_to_pruned (model : prngToBitReconstructor sys f) {UFast : UnrankerClass Obs}
    (hraw : AllowsRawUnrank UFast) {N : Nat} :
    HaveToGuessXTimes f (ast sys model) N →
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N := by
  have hsub : ∀ {N decode}, ast sys model N decode →
      PrunedCircuitIRFast sys model UFast N decode := by
    rintro _ _ ⟨circ, hcheck, hN, rfl⟩
    subst hN
    exact ⟨circ.guesses.length, circ, hcheck, rfl, fun _ => BitVec.ofFin, hraw _, rfl⟩
  rintro ⟨rec, -⟩
  exact ⟨{ rec with complexity := hsub rec.complexity }, trivial⟩

public theorem haveToGuessXTimes_of_verifiedUnranker (model : prngToBitReconstructor sys f)
    {UFast : UnrankerClass Obs} {N k : Nat}
    (circ : Circuit) (h : circ.check sys = true)
    (hk : circ.guesses.length = k)
    (U : VerifiedUnranker f (hk ▸ model.mkReconstructor circ h).witness N)
    (hfast : UFast N k U.unrank) :
    HaveToGuessXTimes f (PrunedCircuitIRFast sys model UFast) N :=
  let sol := hk ▸ model.mkReconstructor circ h
  have hex s := U.unrank_surj _ _ (U.witness_valid s)
  ⟨{
    reconstruct := fun out g => sol.reconstruct out (U.unrank out g)
    witness     := fun s => (hex s).choose
    complete    := fun s => by rw [(hex s).choose_spec]; exact sol.complete s
    complexity  := ⟨k, circ, h, hk, U.unrank, hfast, rfl⟩
  }, trivial⟩
