# Blueprint: circuit_basic_and_obs_lt_five
Revision: 1

## 1. Statement

Fix `obs : u64 → u64`, `rs : List ℕ`, write `D := digitWidth rs`, and let
`c : Gf2Circuit (64 + D) 64` be a GF(2) circuit (gates `const b`, `xor`, `and`) with 64
observation inputs `x_0..x_63`, `D` guess inputs `x_64..x_{63+D}`, and 64 outputs.
Assume

* `hobs : DecObsProps11 obs` (the eight numeric properties of the observation map),
* `hsize : c.size ≤ 3`,
* `hinv : CircuitInverts obs rs c`, i.e. for every seed `w` there is a guess `g < rs.prod`
  with `ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w`.

Prove the conjunction of

1. `Function.Injective c.outputs`;
2. every output wire has nonempty (syntactic) input support;
3. `2 ^ |S_guess c| ≤ rs.prod`;
4. `|S_obs c| + |S_guess c| + |S_mix c| = 64`;
5. `|S_mix c| ≤ |G_mix c|`;
6. `S_obs c ⊆ {0,1,2,3,4}`: no output whose support contains only observation inputs can
   compute a seed bit `w_k` with `k ≥ 5`.

This is exactly the formal signature of §2 of the briefing; nothing is changed. The
statement and all definitions (`boolBin`, `seed64`, `DecObsProps11`, `wireUsesObs`,
`wireUsesGuess`, `G_*`, `S_*`, `CircuitInverts`) are the parent's shared definitions block.

**Calibration.** Conjuncts 1–5 are a port of `circuitInverts_basic`, `output_classes_card` and
`S_mix_card_le` from `Minecraft/Decoration/Example_1_0.lean` (about 250 lines there); they are
textbook-level finite combinatorics (a pigeonhole/surjection count and a partition count).
Conjunct 6 is the only new mathematics: a complete classification of the Boolean functions of
the observation bits computable by a guess-free gate in a circuit with at most 3 gates
(244 truth tables on 4 variables, found by exhaustive search in §4) into three explicit
"shapes", plus a refutation of each shape against `w_k` using `DecObsProps11`. Comparable to
a medium Putnam-B1-style case analysis plus a linear-algebra lemma; well below the root
theorem. I expect it to split into about nine genuinely separable claims: two basic-invariant
lemmas, one capacity count, one circuit-plumbing lemma, one shape-conversion lemma, two
Boolean case tables (AND final gate, XOR final gate), and two refutation lemmas (one via
`lin_indep`, one via the pattern properties). Each is small; the plan is wide rather than
deep, which is cheap because the children are independent and run in parallel.

## 2. Strategy

Conjuncts 1–5 follow from the *trace specification* `htr : ∀ w k, trace(X w)(outputs k) = w_k`
(with `X w := inputWires rs (obs w) (g w)` for a chosen guess function `g`) by evaluating at
`2^k`, `0`, `allOnes`, and by a surjection `Fin rs.prod ↠ (S_guess → Bool)`.

Conjunct 6 uses a **representation change**: a guess-free gate of a circuit with at most 3
gates is, as a function of the input vector, a *3-step straight-line program over observation
coordinates* (`ObsSLP3`): `F0` is a gate over obs bits, `F1` a gate over obs bits and `F0`, and
the target a gate over obs bits, `F0`, `F1` (unused slots are filled with constant functions).
This turns circuit plumbing (one lemma, `s5`) into pure Boolean-function algebra on an arbitrary
type `α` with coordinate map `o : α → Fin 64 → Bool`. Every such program satisfies
`ObsShape3`, a disjunction of three clauses:

* **(Aff)** `F = o_{L₁} ⊕ … ⊕ o_{Lₙ} ⊕ b` with `n ≤ 4`;
* **(CondAff)** on `{o_a = 0}`, `F = xorList L b` with `|L| ≤ 1`, or `|L| = 2 ∧ b = false`;
* **(CondZero)** on `{o_a = 0 ∧ o_{a'} = 0}`, `F = 0`.

The idea behind (CondAff)/(CondZero) is the gate-elimination restriction (Williams,
*CS294 lecture notes on gate elimination*, https://people.csail.mit.edu/rrw/cs294-2018/gate-elimination.pdf):
setting one input of an AND gate to 0 kills it, after which at most two XOR gates remain. The
three-clause shape is the parent blueprint's five-clause `ObsCone3Shape`
(step `[s4]` of `decoration_seed_1_1_3_2pow58_impossible`) with clauses 2 and 3 folded into
clause 5 (clause 2 is clause 5 with `a' = a`; clause 3 implies clause 5 because `o_a = o_{a'} = 0`
forces `o_a = o_{a'}`). §4 shows all three remaining clauses are needed.

Finally `w_k` (`k ≥ 5`) has none of the three shapes: on the 64 seeds `seed64 r`, `w_k = [32 ≤ r]`,
so (Aff) would be a GF(2) relation of weight `≤ 4 + 1 + 1 = 6`, which `lin_indep` forbids, and
(CondAff)/(CondZero) are refuted by one witness seed each from `pair_pattern_lo/hi`,
`pair_not_imp_hi_b`, `triple_not_imp_hi`. The difficulty is spread over `s5` (Cslib plumbing),
`s7`/`s8` (case tables) and `s9` (linear algebra); `s8` is tagged `[CRUX]` because it is the only
place where the conditional clauses (CondAff with `|L| = 2`, CondZero with `a ≠ a'`) are
genuinely forced.

## 3. Proof

### 3.0 New definitions (to be placed in this node's definitions block)

All parent definitions are kept verbatim. New, obs-independent definitions (Lean syntax given so
that the children's statements are exact):

```lean
/-- XOR of the observation coordinates listed in `L`, seeded with `b`:
`obsXorList o [i₁, …, iₙ] b x = o x i₁ ^^ (o x i₂ ^^ (… ^^ (o x iₙ ^^ b)))`. -/
def obsXorList {α : Type} (o : α → Fin 64 → Bool) (L : List (Fin 64)) (b : Bool) (x : α) : Bool :=
  L.foldr (fun i acc => o x i ^^ acc) b

/-- `u` reads observation coordinate `i`. -/
def IsObsArg {α : Type} (o : α → Fin 64 → Bool) (u : α → Bool) : Prop :=
  ∃ i : Fin 64, u = fun x => o x i

/-- `F` is one GF(2) gate (`const b`, or `xor`/`and` of two admissible arguments). -/
def GateOver {α : Type} (Arg : (α → Bool) → Prop) (F : α → Bool) : Prop :=
  (∃ b : Bool, ∀ x, F x = b) ∨
  ∃ (isXor : Bool) (u v : α → Bool), Arg u ∧ Arg v ∧ ∀ x, F x = boolBin isXor (u x) (v x)

/-- Three-step straight-line program over observation coordinates. -/
def ObsSLP3 {α : Type} (o : α → Fin 64 → Bool) (F : α → Bool) : Prop :=
  ∃ F0 F1 : α → Bool,
    GateOver (IsObsArg o) F0 ∧
    GateOver (fun u => IsObsArg o u ∨ u = F0) F1 ∧
    GateOver (fun u => IsObsArg o u ∨ u = F0 ∨ u = F1) F

/-- The three possible first gates. -/
def ObsShapeA {α : Type} (o : α → Fin 64 → Bool) (F0 : α → Bool) : Prop :=
  (∃ b : Bool, ∀ x, F0 x = b) ∨
  (∃ p q : Fin 64, ∀ x, F0 x = (o x p ^^ o x q)) ∨
  (∃ p q : Fin 64, ∀ x, F0 x = (o x p && o x q))

/-- Coarse shape of a second gate that may read `F0`. -/
def ObsShapeB {α : Type} (o : α → Fin 64 → Bool) (F0 F1 : α → Bool) : Prop :=
  (∃ b : Bool, ∀ x, F1 x = b) ∨
  (∃ i j : Fin 64, ∀ x, F1 x = (o x i ^^ o x j)) ∨
  (∃ a : Fin 64, ∀ x, o x a = false → F1 x = false) ∨
  (∃ i : Fin 64, ∀ x, F1 x = (o x i ^^ F0 x)) ∨
  (∀ x, F1 x = F0 x)

/-- The three shapes of a guess-free gate in a circuit with at most three gates. -/
def ObsShape3 {α : Type} (o : α → Fin 64 → Bool) (F : α → Bool) : Prop :=
  (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 4 ∧ ∀ x, F x = obsXorList o L b x) ∨
  (∃ (a : Fin 64) (L : List (Fin 64)) (b : Bool),
      (L.length ≤ 1 ∨ (L.length = 2 ∧ b = false)) ∧
      ∀ x, o x a = false → F x = obsXorList o L b x) ∨
  (∃ a a' : Fin 64, ∀ x, o x a = false → o x a' = false → F x = false)
```

Names used below: the three disjuncts of `ObsShapeA` are **A1** (const `b₀`), **A2** (`o_p ⊕ o_q`),
**A3** (`o_p ∧ o_q`); of `ObsShapeB` **B1** (const `b₁`), **B2** (`o_i ⊕ o_j`), **B3** (zero on
`o_a = 0`), **B4** (`o_i ⊕ F0`), **B5** (`F0`); of `ObsShape3` **Aff(L, b)**, **CondAff(a, L, b)**,
**CondZero(a, a')**. Throughout, `o_i` abbreviates `o x i` at the point `x` under discussion and
`xl(L, b)` abbreviates `obsXorList o L b x`; by definition `xl([], b) = b`, `xl([i], b) = o_i ⊕ b`,
`xl([i, j], b) = o_i ⊕ (o_j ⊕ b)`, `xl([i, j, l], b) = o_i ⊕ (o_j ⊕ (o_l ⊕ b))`, and so on.
`w_k` abbreviates `w.getLsbD k.val`.

### 3.1 Steps

1. [s1] [ELEM] trace_spec : from `hinv` obtain `g : u64 → Fin rs.prod` with `∀ w k, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) = w.getLsbD k.val`.

   `choose g hg using hinv`, so `hg w : BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (g w))) = w`.
   For `k : Fin 64` apply `congrArg (fun v => v.getLsbD k.val)` to `hg w`. The left side is,
   by `BitVec.getLsbD_ofFnLE` (verified: `(ofFnLE f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false`)
   and `dif_pos k.isLt`, equal to `c.eval gf2Interp (X w) ⟨k.val, _⟩`, and `Circuit.eval` is by
   definition `c.program.trace i x ∘ c.outputs` (Cslib `Circuit/Basic.lean`, line 156), so this is
   `c.program.trace gf2Interp (X w) (c.outputs k)` (`Fin.eta`). Call the result `htr` and write
   `X w := inputWires rs (obs w) (g w)`.

2. [s2] [LEMMA] trace_spec_injective_nonempty : For every `N : ℕ`, every `c : Gf2Circuit N 64`, and every `X : u64 → Fin N → Bool` with `∀ (w : u64) (k : Fin 64), c.program.trace gf2Interp (X w) (c.outputs k) = w.getLsbD k.val`, we have `Function.Injective c.outputs ∧ ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty`.

   *Proof sketch.* Injectivity: let `c.outputs k₁ = c.outputs k₂` and suppose `k₁ ≠ k₂`. Put
   `w := BitVec.twoPow 64 k₁.val`. By `BitVec.getLsbD_twoPow` (verified:
   `(twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`), `w_{k₁} = true` and
   `w_{k₂} = false` (as `k₁.val ≠ k₂.val`). But
   `w_{k₁} = trace(X w)(outputs k₁) = trace(X w)(outputs k₂) = w_{k₂}`: contradiction.
   Nonempty support: if `wireSupport (outputs k) = ∅`, `Program.trace_congr` (verified: traces
   agree when the two input vectors agree on the wire's support) applied to `X 0#64` and
   `X (allOnes 64)` gives equal traces (the agreement hypothesis is vacuous), hence
   `(0#64).getLsbD k = (allOnes 64).getLsbD k`, i.e. `false = decide (k < 64) = true`
   (`BitVec.getLsbD_zero`, `BitVec.getLsbD_allOnes`). Port of the first two bullets of
   `circuitInverts_basic` (Example_1_0.lean 2242–2262).

3. [s3] [LEMMA] output_class_bounds : For every `D : ℕ` and `c : Gf2Circuit (64 + D) 64` with `Function.Injective c.outputs` and `∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty`, we have `(S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧ (S_mix c).card ≤ (G_mix c).card`.

   *Proof sketch.* Write `O k := wireUsesObs c (c.outputs k)` and `G k := wireUsesGuess c (c.outputs k)`.
   Nonempty support gives an index `i`; either `i.val < 64` (so `O k`) or `64 ≤ i.val` (so `G k`):
   hence `∀ k, O k ∨ G k`. `Finset.card_filter_add_card_filter_not` on `univ` with `O` gives
   `|filter O| + |filter ¬O| = 64`; the same lemma on `filter O` with predicate `G`, plus
   `Finset.filter_filter`, gives `|filter O| = |S_mix| + |S_obs|`; and `filter ¬O = filter (¬O ∧ G) = S_guess`
   by `Finset.filter_congr` using `O k ∨ G k`. `omega` closes the sum.
   For the second conjunct: if `k ∈ S_mix` then `c.outputs k` is not an input wire (an input
   wire `input i` has support `{i}` by `Program.wireSupport_input`, and `i.val < 64 ∧ 64 ≤ i.val`
   is impossible), so `c.outputs k = gate r` and then `r ∈ G_mix c` (same two predicates). So
   `c.outputs` maps `S_mix` into `(G_mix c).image Wire.gate`, injectively by `hinj`;
   `Finset.card_le_card_of_injOn` and `Finset.card_image_of_injective` (with `Wire.gate.inj`)
   give `|S_mix| ≤ |G_mix|`. Port of `output_classes_card`, `S_mix_output_is_gate`,
   `S_mix_card_add_unused_le` with `R = ∅` (Example_1_0.lean 1989–2096).

4. [s4] [LEMMA] guess_capacity : For every `obs : u64 → u64`, `rs : List ℕ`, `c : Gf2Circuit (64 + digitWidth rs) 64` and `g : u64 → Fin rs.prod` with `∀ (w : u64) (k : Fin 64), c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) = w.getLsbD k.val`, we have `2 ^ (S_guess c).card ≤ rs.prod`.

   *Proof sketch.* Let `S := S_guess c` and `Ψ : Fin rs.prod → (S → Bool)`,
   `Ψ g' ⟨k, _⟩ := c.program.trace gf2Interp (inputWires rs 0#64 g') (c.outputs k)`.
   (i) Obs-independence: for `k ∈ S` and any `o, o' : u64`, `g'`,
   `trace (inputWires rs o g') (outputs k) = trace (inputWires rs o' g') (outputs k)`: by
   `Program.trace_congr` it suffices that the two input vectors agree on the support; every
   support index `i` has `¬ i.val < 64` (since `¬ wireUsesObs`), so `i = Fin.natAdd 64 ⟨i.val - 64, _⟩`
   and both sides equal `digitBits rs g' ⟨i.val - 64, _⟩` by `inputWires_natAdd` (verified).
   (ii) Surjectivity: for `f : S → Bool` put
   `w := BitVec.ofFnLE (fun k : Fin 64 => if h : k ∈ S then f ⟨k, h⟩ else false)`. Then for
   `⟨k, hk⟩ : S`, `Ψ (g w) ⟨k, hk⟩ = trace (inputWires rs (obs w) (g w)) (outputs k)` by (i)
   `= w_k` by the hypothesis `= f ⟨k, hk⟩` by `BitVec.getLsbD_ofFnLE`, `dif_pos k.isLt`, `dif_pos hk`.
   (iii) `Fintype.card_le_of_surjective Ψ` (verified) gives
   `Fintype.card (S → Bool) ≤ Fintype.card (Fin rs.prod)`; rewrite with `Fintype.card_fun`,
   `Fintype.card_bool`, `Fintype.card_coe`, `Fintype.card_fin` (all verified) to get
   `2 ^ |S| ≤ rs.prod`. Port of the third bullet of `circuitInverts_basic`.

5. [s5] [LEMMA] guessFree_gate_slp3 : For every `D : ℕ`, `c : Gf2Circuit (64 + D) 64` with `c.size ≤ 3`, and `r : Fin c.size` with `¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r)`, we have `ObsSLP3 (fun (x : Fin (64 + D) → Bool) (i : Fin 64) => x (Fin.castAdd D i)) (fun x => c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r))`.

   *Proof sketch.* Write `T j := fun x => c.program.trace gf2Interp x (gate j)`,
   `o x i := x (Fin.castAdd D i)`, `free j := ¬ wireUsesGuess c (gate j)`.
   (5a) *Wire order.* For any `p : Program gf2Sig n g`, gate `r` and argument slot `a`,
   `(p.lines r).wires a = gate j → j < r`; induction on `p` using `Program.lines_gate_last` and
   `Program.lines_gate_castSucc` (port of `program_wire_gate_lt`, Example_1_0.lean 2286).
   (5b) *Gate unfolding.* `trace x (gate r) = gf2Interp (p.lines r).op (fun a => trace x ((p.lines r).wires a))`
   and `wireSupport (gate r) = univ.biUnion (fun a => wireSupport ((p.lines r).wires a))`, both
   from `Program.lines_eval` (verified). Case on the op: `const b` (arity 0) gives the constant
   `b`; `xor`/`and` (arity 2) give `boolBin true/false (trace x w₀) (trace x w₁)` with
   support `supp w₀ ∪ supp w₁` (port of `gf2_gate_cases`).
   (5c) *Guess-free arguments.* If `free r` and `v` is an argument wire of gate `r`: if
   `v = input i` then `i ∈ supp (gate r)`, so `i.val < 64`, and by `Program.trace_input`,
   `(fun x => trace x v) = fun x => o x ⟨i.val, _⟩` (since `Fin.castAdd D ⟨i.val, h⟩ = i` by `Fin.ext`),
   an `IsObsArg`; if `v = gate j` then `j < r` by (5a) and `supp (gate j) ⊆ supp (gate r)`, so `free j`.
   (5d) *One-step lemma.* Hence for every `j` with `free j`:
   `GateOver (fun u => IsObsArg o u ∨ ∃ j', j' < j ∧ free j' ∧ u = T j') (T j)`.
   (5e) *Monotonicity.* `(∀ u, Arg u → Arg' u) → GateOver Arg F → GateOver Arg' F` (unfold).
   (5f) *Assembly.* Since `r.val < c.size ≤ 3`, `r.val ∈ {0, 1, 2}`. Let
   `Tg j := if free j then T j else fun _ => false` (classical `if`). For an index `j₀` with
   `j₀.val = 0`: `GateOver (IsObsArg o) (Tg j₀)` (if `free j₀`, (5d) has no `j' < j₀`; else `Tg j₀`
   is constant). For `j₁` with `j₁.val = 1`: `GateOver (fun u => IsObsArg o u ∨ u = Tg j₀) (Tg j₁)`
   (if `free j₁`, (5d) gives arguments that are obs or `T j'` with `j' < j₁`, i.e. `j' = j₀` and
   `free j₀`, so `T j' = Tg j₀` by `if_pos`; else constant). Now:
   * `r.val = 0`: witnesses `F0 = F1 = fun _ => false`; (5d) at `r` has no `j' < r`, so (5e) gives
     the last conjunct.
   * `r.val = 1`: witnesses `F0 = Tg j₀`, `F1 = fun _ => false`; (5d) at `r`: any `j' < r` is `j₀`
     with `free j₀`, so the argument is `Tg j₀ = F0`.
   * `r.val = 2`: witnesses `F0 = Tg j₀`, `F1 = Tg j₁`; any `j' < r` is `j₀` or `j₁` (by `omega`
     on values and `Fin.ext`), with `free j'`, so the argument is `F0` or `F1`.
   No Boolean content and no observation property is used; this is pure Cslib plumbing,
   ported from `gf2_gate_cases` and `guessFree_gate_cases` (Example_1_0.lean 2286–2450).

6. [s6] [LEMMA] gate_shapes : For every type `α`, `o : α → Fin 64 → Bool` and `F0 F1 : α → Bool` with `GateOver (IsObsArg o) F0` and `GateOver (fun u => IsObsArg o u ∨ u = F0) F1`, we have `ObsShapeA o F0 ∧ ObsShapeB o F0 F1`.

   *Proof sketch.* Unfold `boolBin isXor x y = if isXor then x ^^ y else x && y`.
   Part A: `const b₀` gives A1; `isXor = true` with arguments `o·p`, `o·q` gives A2;
   `isXor = false` gives A3.
   Part B (arguments `u, v ∈ {o·_, F0}`, `rcases` into 4 combinations per op):
   * `const b` gives B1(b).
   * xor: `(o_i, o_j)` gives B2(i, j); `(o_i, F0)` gives B4(i); `(F0, o_j)` gives B4(j) using
     `Bool.xor_comm`; `(F0, F0)` gives B1(false) using `Bool.xor_self`.
   * and: `(o_a, v)` gives B3(a) (`false && _ = false`); `(u, o_a)` gives B3(a)
     (`Bool.and_false`); `(F0, F0)` gives B5 (`Bool.and_self`).

7. [s7] [LEMMA] shape3_and_step : For every type `α`, `o : α → Fin 64 → Bool` and `F0 F1 u v : α → Bool` with `ObsShapeA o F0`, `ObsShapeB o F0 F1`, `IsObsArg o u ∨ u = F0 ∨ u = F1` and `IsObsArg o v ∨ v = F0 ∨ v = F1`, we have `ObsShape3 o (fun x => u x && v x)`.

   *Proof sketch (complete case table).* Two internal helpers, stated for any `G : α → Bool`
   pointwise equal to the relevant function (so no transport lemma from the parent is needed;
   this child must not cite s11, which lives in the parent's glue).
   **H_A** (`ObsShapeA o F0 → (∀ x, G x = F0 x) → ObsShape3 o G`): A1(b₀) gives Aff([], b₀); A2(p, q) gives Aff([p, q], false)
   since `xl([p,q], false) = o_p ⊕ (o_q ⊕ false)`; A3(p, q) gives CondZero(p, p) (`o_p = 0` makes `F0 = 0`).
   **H_B** (`ObsShapeA o F0 → ObsShapeB o F0 F1 → (∀ x, G x = F1 x) → ObsShape3 o G`): B1(b) gives Aff([], b);
   B2(i, j) gives Aff([i, j], false); B3(a) gives CondZero(a, a); B4(i) with A1(b₀) gives Aff([i], b₀),
   with A2(p, q) gives Aff([i, p, q], false), and with A3(p, q) gives CondAff(p, [i], false): on
   `o_p = 0`, `F0 = 0` and `F1 = o_i ⊕ 0 = xl([i], false)` (length 1); B5 gives H_A.
   Main table for `F = u ∧ v` (`rcases` `hu`, `hv` into 9 combinations):
   * (a) `u = o·a`: CondZero(a, a), since `o_a = 0 ⟹ false && v x = false`.
   * (b) `v = o·a`: CondZero(a, a), by `Bool.and_false`.
   * (c) `u = v = F0`: `F = F0` pointwise (`Bool.and_self`); apply H_A with `G := F`.
   * (d) `u = v = F1`: `F = F1` pointwise; apply H_B with `G := F`.
   * (e) `{u, v} = {F0, F1}` (`Bool.and_comm` reduces to `F = F0 ∧ F1`): A1(false) gives
     Aff([], false); A1(true) gives `F = F1` pointwise (`true && y = y`), then H_B with `G := F`; A2(p, q) gives CondZero(p, q), since
     `o_p = o_q = 0` makes `F0 = 0`; A3(p, q) gives CondZero(p, p).
   Every leaf is a pointwise identity in at most 5 Boolean variables, closed by `simp` with the
   rewriting hypotheses, or by `cases` on the Booleans.

8. [s8] [LEMMA] [CRUX] shape3_xor_step : For every type `α`, `o : α → Fin 64 → Bool` and `F0 F1 u v : α → Bool` with `ObsShapeA o F0`, `ObsShapeB o F0 F1`, `IsObsArg o u ∨ u = F0 ∨ u = F1` and `IsObsArg o v ∨ v = F0 ∨ v = F1`, we have `ObsShape3 o (fun x => u x ^^ v x)`.

   *Proof sketch (complete case table)* for `F = u ⊕ v` (`rcases` into 9 combinations;
   `Bool.xor_comm` merges symmetric ones):
   * (a) `u = v = F0` or `u = v = F1`: `F = 0`, so Aff([], false).
   * (b) `(o_i, o_j)`: Aff([i, j], false).
   * (c) `{o_i, F0}`: A1(b₀) gives Aff([i], b₀); A2(p, q) gives Aff([i, p, q], false); A3(p, q) gives
     CondAff(p, [i], false), since on `o_p = 0`, `F = o_i ⊕ 0`.
   * (d) `{o_m, F1}`:
     B1(b₁) gives Aff([m], b₁); B2(i, j) gives Aff([m, i, j], false); B3(a) gives CondAff(a, [m], false)
     (on `o_a = 0`, `F1 = 0` and `F = o_m`);
     B4(i) with A1(b₀) gives Aff([m, i], b₀) (`o_m ⊕ (o_i ⊕ b₀)`), with A2(p, q) gives
     Aff([m, i, p, q], false) (length exactly 4), and with A3(p, q) gives CondAff(p, [m, i], false)
     (on `o_p = 0`, `F = o_m ⊕ (o_i ⊕ 0)`, length 2 with `b = false`);
     B5 gives case (c) with `i := m`.
   * (e) `{F0, F1}` (`F = F0 ⊕ F1`):
     B1(b₁): A1 gives Aff([], b₀ ⊕ b₁); A2 gives Aff([p, q], b₁); A3 gives CondAff(p, [], b₁).
     B2(i, j): A1 gives Aff([i, j], b₀); A2 gives Aff([p, q, i, j], false); A3 gives
     CondAff(p, [i, j], false).
     B3(a): A1 gives CondAff(a, [], b₀) (on `o_a = 0`, `F1 = 0` and `F = b₀`); A2 gives
     CondAff(a, [p, q], false); A3 gives **CondZero(a, p)** (on `o_a = 0 ∧ o_p = 0`, both
     `F1 = 0` and `F0 = 0`).
     B4(i): `F = F0 ⊕ (o_i ⊕ F0) = o_i`, so Aff([i], false).
     B5: `F = F0 ⊕ F0 = 0`, so Aff([], false).
   Every leaf is a pointwise Boolean identity (at most 5 variables) under the clause premise.
   The `|L| = 2 ⟹ b = false` side condition of CondAff holds in every CondAff leaf
   (they are `[i]`, `[m]`, `[]`, `[m, i]`, `[i, j]`, `[p, q]`, all with `b = false` when
   `|L| = 2`), which is exactly what s10 can refute.

9. [s9] [LEMMA] refute_affine_high_bit : For every `obs : u64 → u64` with `DecObsProps11 obs`, every `k : Fin 64` with `5 ≤ k.val`, every `L : List (Fin 64)` with `L.length ≤ 4` and every `b : Bool`, it is not the case that `∀ w : u64, w.getLsbD k.val = obsXorList (fun w i => (obs w).getLsbD i.val) L b w`.

   *Proof sketch.* (i) `obsMask L := L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64`;
   by induction on `L`, using `gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit` (all verified) and
   `Bool.xor_assoc`: `gf2InnerProduct (obsMask L) v ^^ b = L.foldr (fun i acc => v.getLsbD i.val ^^ acc) b`.
   (ii) The weight `|{t | (obsMask L).getLsbD t}| ≤ L.length`, by induction using
   `Finset.card_le_card` and `Finset.card_insert_le` (port of `obsMask_weight_le`, Example_1_0.lean
   169–215). (iii) Seed bits: for `5 ≤ k < 64` and `r : Fin 64`, `(seed64 r).getLsbD k = decide (32 ≤ r.val)`:
   if `r < 32`, `getLsbD_ofNat` gives `r.testBit k = false` (`Nat.testBit_lt_two_pow`, since
   `r < 32 ≤ 2^k`); otherwise `getLsbD_xor`, `getLsbD_allOnes`, and the same fact for `r - 32 < 32`
   give `true ^^ false = true`. (iv) Assume the identity. At `w = seed64 r`, (i) and (iii) give
   `gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ b = decide (32 ≤ r.val)`, so
   `(gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ b ^^ (true && decide (32 ≤ r.val))) = d ^^ d = false`.
   The weight bound is `wt + b.toNat + true.toNat ≤ 4 + 1 + 1 = 6` by (ii) and `Bool.toNat_le`.
   `hobs.lin_indep (obsMask L) b true` then yields `true = false`.

10. [s10] [LEMMA] refute_conditional_high_bit : For every `obs : u64 → u64` with `DecObsProps11 obs` and every `k : Fin 64` with `5 ≤ k.val`, neither of the following holds: (CondAff) `∃ (a : Fin 64) (L : List (Fin 64)) (b : Bool), (L.length ≤ 1 ∨ (L.length = 2 ∧ b = false)) ∧ ∀ w : u64, (obs w).getLsbD a.val = false → w.getLsbD k.val = obsXorList (fun w i => (obs w).getLsbD i.val) L b w`; (CondZero) `∃ a a' : Fin 64, ∀ w : u64, (obs w).getLsbD a.val = false → (obs w).getLsbD a'.val = false → w.getLsbD k.val = false`.

    *Proof sketch.* Bit facts for `5 ≤ k < 64`, `r : Fin 32`: `(ofNat 64 r).getLsbD k = false` and
    `(allOnes 64 ^^^ ofNat 64 r).getLsbD k = true` (as in s9 (iii)); and
    `(seed64 r).getLsbD k = decide (32 ≤ r.val)` for `r : Fin 64`. For any `a` fix some `j ≠ a`
    (for example `j := if a.val = 0 then 1 else 0`).
    * CondZero(a, a'): if `a' ≠ a` take `j := a'`, else take any `j ≠ a`. `pair_pattern_hi a j false false`
      gives `r : Fin 32` and `w := allOnes ^^^ ofNat r` with `o_a(w) = false` and `o_j(w) = false`,
      hence `o_{a'}(w) = false` in both cases. The hypothesis gives `w_k = false`, but `w_k = true`.
    * CondAff(a, L, b), by cases on `L` (`L.length ≤ 1` gives `[]` or `[c]`, and `L.length = 2` gives `[c, d]`):
      - `L = []`, `b = false`: the same witness as CondZero(a, a) gives `w_k = false` against `true`.
      - `L = []`, `b = true`: `pair_pattern_lo a j false false` gives `w := ofNat r` (`r < 32`) with
        `o_a(w) = false`, so `w_k = true`, but `w_k = false`.
      - `L = [c]`: `pair_not_imp_hi_b b c a` gives `r : Fin 64` with
        `(o_c ⊕ b ⊕ [32 ≤ r]) = true` and `o_a = false` at `seed64 r`. The hypothesis gives
        `[32 ≤ r] = w_k = xl([c], b) = o_c ⊕ b`, so `o_c ⊕ b ⊕ [32 ≤ r] = false`: contradiction.
      - `L = [c, d]`, `b = false`: `triple_not_imp_hi c d a` gives `r` with
        `(o_c ⊕ o_d ⊕ [32 ≤ r]) = true` and `o_a = false`. The hypothesis gives
        `[32 ≤ r] = o_c ⊕ (o_d ⊕ false)`: contradiction.

11. [s11] [ELEM] obsShape3_transport : if `ObsShape3 o F`, `φ : β → α`, `∀ y i, o' y i = o (φ y) i` and `∀ y, F' y = F (φ y)`, then `ObsShape3 o' F'`.

    First, `obsXorList o' L b y = obsXorList o L b (φ y)` by induction on `L`: the `nil` case is `rfl`
    (both are `b`); the `cons i L` case unfolds `List.foldr_cons` to `o' y i ^^ (…) = o (φ y) i ^^ (…)`,
    closed by `ho` and the induction hypothesis. Then, clause by clause, keep the same witnesses:
    Aff: `F' y = F (φ y) = obsXorList o L b (φ y) = obsXorList o' L b y`. CondAff: from
    `o' y a = false` get `o (φ y) a = false` by `ho`, then argue as for Aff. CondZero: rewrite both
    premises with `ho` and conclude `F' y = F (φ y) = false`.

12. [s12] [ELEM] slp3_shape3 : `ObsSLP3 o F → ObsShape3 o F` for every `α`, `o`, `F`.

    Obtain `F0, F1, h0, h1, h2`; s6 gives `hA : ObsShapeA o F0` and `hB : ObsShapeB o F0 F1`.
    Case `h2`:
    * `∃ b, ∀ x, F x = b`: Aff([], b), since `obsXorList o [] b x = b` by `rfl`.
    * `isXor, u, v, hu, hv, hF`: if `isXor = false` then `F x = (u x && v x)` (unfold `boolBin`,
      `if_neg`), so s7 together with s11 (`φ = id`) applies. If `isXor = true`, then `F x = (u x ^^ v x)`
      and s8 with s11 applies.

13. [s13] [ELEM] guessFree_output_shape3 : for `k ∈ S_obs c`, `ObsShape3 (fun x i => x (Fin.castAdd D i)) (fun x => c.program.trace gf2Interp x (c.outputs k))`.

    `k ∈ S_obs c` gives `¬ wireUsesGuess c (c.outputs k)` (`Finset.mem_filter`). Case the wire:
    * `input i`: `wireSupport = {i}` (`Program.wireSupport_input`), so `¬ 64 ≤ i.val`, i.e. `h : i.val < 64`.
      Take Aff([⟨i.val, h⟩], false): `trace x (input i) = x i` (`Program.trace_input`) and
      `obsXorList o [i'] false x = x (Fin.castAdd D i') ^^ false = x i` because `Fin.castAdd D ⟨i.val, h⟩ = i` (`Fin.ext rfl`).
    * `gate r`: `free r` holds, so s5 (with `hsize`) gives `ObsSLP3`, and s12 gives the claim.

14. [s14] [ELEM] S_obs_subset : `S_obs c ⊆ {0, 1, 2, 3, 4}`.

    Let `k ∈ S_obs c` and suppose `k ∉ {0,…,4}`. Rewrite with `Finset.mem_insert`/`Finset.mem_singleton`
    and `Fin.ext_iff` to get `k.val ≠ 0, …, k.val ≠ 4`, hence `hk5 : 5 ≤ k.val` by `omega`. Apply s11 to s13 with
    `φ w := inputWires rs (obs w) (g w)`, `o' w i := (obs w).getLsbD i.val`, `F' w := w.getLsbD k.val`.
    Here `ho` is `inputWires_castAdd` (verified), and `RawBits.toBits = id` on `BitVec 64` (instance
    `⟨id⟩`, Unranker.lean line 614, so this is `rfl`); `hF` is `(htr w k).symm` from s1. We obtain
    `ObsShape3 o' F'`. Its Aff disjunct `⟨L, b, hL, h⟩` contradicts s9 (`hobs`, `hk5`), and its
    CondAff and CondZero disjuncts contradict s10 (`Or.inl` and `Or.inr`; the statements agree up to
    beta reduction of `o'` and `F'`).

15. [s15] [ELEM] assemble : the six conjuncts.

    s2 applied to `X` and `htr` (s1) gives `hinj, hne`. s3 applied to `hinj, hne` gives `hsum, hmix`.
    s4 applied to `g, htr` gives `hcap`, and s14 gives `hobsSub`. Then
    `exact ⟨hinj, hne, hcap, hsum, hmix, hobsSub⟩`.

## 4. Supporting Evidence & Positive Test Cases

All scripts live in this node's `scratch/` and run in under 4 seconds total.

**4.1 Semantic tables s6/s7/s8, checked against every 3-step program**
(`scratch/check_shapes.py`, part 1). Six symbolic observation variables (a 3-step program
reads at most 4 distinct ones, so 6 leaves room for every index coincidence pattern). There are
`|G0| = 74` first gates (2 constants and 2·6² binary gates), `|G1| = 100` second gates (arguments
from 6 obs and `F0`), and `128` binary third gates (arguments from 6 obs, `F0` and `F1`). For each of
the **947,200** programs, the script

* evaluates the s6 table and checks that `ObsShapeA F0` and `ObsShapeB F0 F1` hold as truth tables;
* evaluates the s7 table (for `and`) or the s8 table (for `xor`) to get the prescribed clause
  instance, and checks that the instance holds pointwise on all 64 assignments. There were 0
  failures. Leaves used: Aff 379,732, CondAff 98,328, CondZero 469,140;
* separately brute-forces `ObsShape3` membership of each of the 1,599 distinct final truth tables
  (clause parameters ranging over all 6 variables). There were 0 failures.

The two constant final gates are Aff([], b).

**4.2 Structural step s5, checked against real circuits** (`scratch/check_structural.py`, part 3).
All circuits with 3 gates over 4 observation inputs and 2 guess inputs (74·100·130 circuits;
circuits of size 1 and 2 are prefixes). For each gate whose syntactic support has no guess input
(**1,224,816** gates), its truth table lies in the set of `ObsSLP3` tables over the 4
observation variables. That set has exactly **244** elements, matching the parent's count of
3-gate truth tables. There were 0 failures.

**4.3 Necessity of each clause** (part 4). Over the 244 tables: dropping Aff leaves 1 table
uncovered (`o_m ⊕ o_i ⊕ o_p ⊕ o_q`), dropping CondAff leaves 12, and dropping CondZero leaves 18. The
parent's clauses 2 and 3 are redundant (dropping either leaves 0 uncovered). This agrees with the
logical facts `clause 2 = CondZero(a, a)` and `clause 3 ⟹ CondZero(a, a')`.

**4.4 Real observation map** (`check_shapes.py`, part 2, `obs = decorationObs 1 1` reimplemented
in Python):
* `w_k = [32 ≤ r]` on `seed64 r` for every `k ∈ [5, 64)` and every `r` (used in s9 and s10);
* the `DecObsProps11` fields used by s10 hold: `pair_pattern_lo/hi` with `(false, false)` for all
  4,032 ordered pairs, `pair_not_imp_hi_b` for all `(b, l, i)`, and `triple_not_imp_hi` for all `(c, d, i)`;
* Aff: the obs matrix on the 64 seeds is invertible, so the unique masks `m` with
  `⟨m, obs(seed64 r)⟩ ⊕ b = [32 ≤ r]` have weights **35** (`b = 0`) and **31** (`b = 1`), both far above 4.
  This is the concrete reason `lin_indep` (weight ≤ 6) bites. The parent's findings report dual
  weights 28/35/31.
* CondAff and CondZero fail for `w_k` on `seed64` for every parameter choice (`a, a' ∈ [0, 64)`,
  `|L| ≤ 1`, and `|L| = 2` with `b = 0`).

**4.5 Small hand cases.**
* `c.size = 0`: every output is an input wire. An `S_obs` output is `input i` with `i < 64`, so s13
  gives Aff([i], false), and s9 refutes `w_k = o_i` for `k ≥ 5`. On real data, `o_i` differs from
  `[32 ≤ r]` on some seed for every `i`, since the weight-1 mask is not 35 or 31.
* One-gate example `F = o_p ∧ o_q`: CondZero(p, p). The witness `pair_pattern_hi p j false false`
  gives a seed `allOnes ^^^ ofNat r` with `o_p = 0` but `w_k = 1`.
* Three-gate example `F0 = o_p ∧ o_q`, `F1 = F0 ⊕ o_l` (B4), `F2 = F1 ⊕ o_m`: s8(d) B4/A3 gives
  CondAff(p, [m, l], false). Check: `o_p = 0 ⟹ F0 = 0 ⟹ F2 = o_l ⊕ o_m = o_m ⊕ (o_l ⊕ false)`. It is
  refuted by `triple_not_imp_hi m l p`.

**4.6 Massive-simplification evidence per child.** s2, s3 and s4 never mention `obs` properties or
gate counts. They are 20–40 line ports of existing compiled proofs (`circuitInverts_basic`,
`output_classes_card`, `S_mix_card_add_unused_le`). s5 has no Boolean content: it only reshapes Cslib
traces, and its analogue `guessFree_gate_cases` already compiles in Example_1_0. s6, s7 and s8 are
pure Boolean-function lemmas over an arbitrary type `α`, with no circuits, `BitVec` or `obs`: finite
case tables with 9, 7+9 and 9 top-level branches whose leaves are identities in at most 5 Boolean
variables. s9 and s10 are pure statements about `obs`, with no circuits. Each uses one or two
`DecObsProps11` fields and at most 4 witness instantiations. The parent goal needed all of these at
once plus the gluing. No child contains the target's quantifier over circuits *and* its quantifier
over observation maps.

## 5. Adversarial Refutation & Falsification Attempts

1. **Gate reads a guess-using gate.** Can a guess-free gate read a mixed or guess gate? No. The
   support of a gate is the union of its arguments' supports (5b), so an argument with a guess
   index makes the gate non-free. The 1,224,816-gate enumeration includes mixed and guess gates in
   earlier positions and found no counterexample.
2. **Gate semantically guess-independent but syntactically guess-using** (`g ⊕ g`). Such a gate is
   not free, and an output wired to it is in `S_mix` or `S_guess`, not `S_obs`, because `S_*` use
   syntactic support. This needs no special handling.
3. **Constant gates** (`const 1` used to build `¬o_i = o_i ⊕ 1`, or `x ∧ 1 = x`). These are covered:
   A1 with `b₀ = true` feeds B4 to give Aff([i], true) (s7 H_B, s8 (c)), and `x ∧ 1` is s7(e) A1(true)
   giving `F = F1`. The enumeration includes all constant placements.
4. **Index coincidences** (`p = q`, `i = p`, `m = i`, `a = a'`). The tables never assume distinct
   indices. Lists may repeat indices: `obsXorList` with repeats is still a valid Aff instance, and
   `obsMask` cancels duplicates, so its weight is still `≤ L.length`. s10's CondZero case splits on
   `a = a'`; s10's `L = [c, d]` case allows `c = d`, and `triple_not_imp_hi c c a` is then
   `(0 ⊕ [32 ≤ r]) = true ∧ o_a = 0`, still a valid witness. The check with 6 variables covers all
   coincidence patterns.
5. **CondAff with `|L| = 2` and `b = true`.** Could the tables ever need it? s10 has no property to
   refute `o_c ⊕ o_d ⊕ 1 = w_k` on `{o_a = 0}`. The table check shows it is never produced: every
   CondAff leaf with `|L| = 2` has `b = false`. Part 4 confirms the restricted form suffices.
6. **Aff with `|L| = 4` and `b = true`.** The weight is `4 + 1 + 1 = 6 ≤ 6`, so `lin_indep` still applies.
   The worst case Aff([m, i, p, q], false) has weight 5. No leaf has `|L| > 4`; the maximum is
   s8(d) B4/A2 and s8(e) B2/A2, both exactly 4.
7. **`c.size ∈ {0, 1, 2}`.** s5 is vacuous for `size 0`. For `size 1, 2`, `r.val ≤ 1` and only the
   `r.val = 0, 1` branches of (5f) are used. `hsize` is used only in (5f).
8. **`rs` degenerate** (`[]`, `[0]`, `[1]`). s1–s4 hold for every `rs`. If `rs.prod = 0` then
   `hinv` is unsatisfiable (no `g : Fin 0`), and `choose` still type-checks because `hinv` supplies
   witnesses. `D = 0` is allowed everywhere: `Fin.castAdd 0`, and `S_guess = ∅` makes s4 read `1 ≤ rs.prod`.
9. **Low bits `k < 5`.** The theorem *allows* `k ∈ S_obs` for `k < 5`, and indeed `w_k = o_k` by `low5`.
   The plan only refutes `k ≥ 5`, and s9/s10 use `5 ≤ k` exactly in the seed-bit facts
   (`r < 32 ≤ 2^k`). For `k = 4` the bit fact `(ofNat r).getLsbD 4 = false` fails at `r = 16`, so `5`
   is the sharp threshold. This is consistent.
10. **Is the target false?** A counterexample would need a guess-free gate of a ≤3-gate circuit
    equal to `w_k` on all seeds, `k ≥ 5`. That is excluded by 4.2 plus 4.4 for the real `obs`, and
    by the s9/s10 proofs for any `obs` satisfying `DecObsProps11`. No refutation is warranted.

## 6. Freshness & Anti-Recycling Audit

* §6 of `context.md`: no prior decomposition attempts; §5: 0 prior proof attempts; §7, §9 and §10 are
  empty. Nothing to recycle.
* `get_accessible_nodes` lists the siblings `decorationObs_1_1_props`, `mixed_radix_bounds`, and
  `regime_card56/57/58_impossible`, all unproved, none with a `findings.md`. **No step cites or
  depends on any of them.** In particular this plan uses `DecObsProps11 obs` only as a hypothesis,
  never the sibling lemma `decorationObs_1_1_props`.
* All nine children (`[LEMMA]` steps s2–s10) are fresh names with fresh statements. s7/s8 refine
  the parent's Step 4A into two independent Boolean tables over the new coarse `ObsShapeB`. s9/s10
  are the parent's Step 4B restated as standalone `obs` lemmas over the reduced three-clause shape.
* Every `[CITE]`-style name used inside sketches was confirmed with the `#check` probe
  (`scratch/probe.lean`, all resolved): `Fintype.card_le_of_surjective`,
  `Finset.card_le_card_of_injOn`, `Finset.card_filter_add_card_filter_not`,
  `Cslib.Circuits.Program.trace_congr`, `Program.lines_eval`, `Program.wireSupport_input`,
  `Program.trace_input`, `BitVec.getLsbD_ofFnLE`, `BitVec.getLsbD_twoPow`, `BitVec.getLsbD_allOnes`,
  `BitVec.getLsbD_xor`, `BitVec.getLsbD_ofNat`, `BitVec.getLsbD_zero`, `Finset.card_image_of_injective`,
  `Fintype.card_fun`, `Fintype.card_bool`, `Fintype.card_coe`, `Fintype.card_fin`,
  `Nat.testBit_lt_two_pow`, `gf2Dot_xor`, `gf2Dot_unit`, `gf2Dot_zero`, `inputWires_castAdd`,
  `inputWires_natAdd`, `Finset.card_le_card`, `Finset.card_insert_le`, `Wire.gate.inj`, and
  `BitVec.eq_of_getLsbD_eq`. A second probe confirmed `Bool.toNat_le`, `Bool.xor_self`,
  `Bool.and_self`, `Bool.and_false`, `Bool.xor_comm`, `Finset.not_nonempty_iff_eq_empty`,
  `Finset.filter_filter`, `Finset.filter_congr`, `Program.lines_gate_last`,
  `Program.lines_gate_castSucc`, `Wire.Renaming.castSucc_apply`, `Circuit.eval`,
  `Nat.pow_le_pow_right`, `RawBits.toBits`, and `Fin.eta`.
* Per the run README, `Example_1_0` is **not imported**. Every helper ported from it (`obsMask`,
  `program_wire_gate_lt`, `gf2_gate_cases`, …) is re-derived locally inside the child that needs it.

## 7. Open Risks

1. **s5 Cslib plumbing.** The wire-order induction (5a) depends on `Program.lines_gate_last` /
   `lines_gate_castSucc` and `Wire.Renaming.castSucc_apply`. These exist, because Example_1_0.lean
   2286–2318 compiles against the same Cslib, but the port must replicate that proof exactly. If the
   prover finds the case split on `r.val` awkward with `Fin c.size`, an alternative is to prove (5d)
   and then do induction on `r` with `Tg` as defined in (5f).
2. **Pointwise vs. function equality.** `IsObsArg` and the `u = F0` arguments use *function*
   equality, chosen so that s6, s7 and s8 can `subst`. s5 must therefore produce
   `(fun x => trace x (input i)) = fun x => x (Fin.castAdd D i')` by `funext` + `Program.trace_input`
   + `Fin.ext`. This is routine, but if forgotten the prover will meet a pointwise/funext mismatch.
3. **Helper-name clashes at assembly.** s9 and s10 both need the seed-bit fact
   `(seed64 r).getLsbD k = decide (32 ≤ r.val)` for `k ≥ 5`, and s7/s8 both need `xl` unfolding.
   Each child should give its local helpers child-specific names (e.g. `refuteAff_seed64_high`,
   `refuteCond_seed64_high`) so the assembled file has no duplicate declarations.
4. **s7/s8 length.** About 25 leaves each. Each leaf is `refine Or.inl ⟨[…], b, by simp, fun x => by simp [obsXorList, hF0 x, …]⟩`
   or similar. If `simp` normal forms of `^^` chains disagree, `cases` on the at most 5 Booleans
   closes any leaf (no circuit enumeration involved, so the file's `decide` restriction is respected).
5. **What would falsify the plan:** a guess-free gate of a ≤3-gate circuit outside the 244
   tables (excluded by the exhaustive 4.2), or a `DecObsProps11` field weaker than read here. The
   field texts in s9/s10 were copied from the parent's definitions block.
