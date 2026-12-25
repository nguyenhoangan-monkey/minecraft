# Blueprint: obsOnly_gate_bounds
Revision: 1

## 1. Statement

Fix `obs : u64 → u64` with `hobs : DecObsProps obs`, a radix list `rs` with `0 < rs.prod ≤ 2^58`,
and a GF(2) circuit `c : Gf2Circuit (64 + digitWidth rs) 64` (gates `const b`, `xor`, `and`) with
`c.size ≤ 3`. Assume `hinv : CircuitInverts obs rs c`: for every `w`, some guess `g` makes the 64
outputs on input `inputWires rs (obs w) g` spell `w`. Prove the four conjuncts:

1. `Function.Injective c.outputs`;
2. every output wire has nonempty syntactic support `c.program.wireSupport (c.outputs k)`;
3. `2 ^ (S_guess c).card ≤ rs.prod`;
4. the regime split exactly as in the formal signature (§2 of the briefing):
   `(|S_guess| = 58 ∧ ((S_obs = {0,1,2,3,4} ∧ n_c = 1 ∧ n_o = 1 ∧ n_g = 0 ∧ n_m = 1 ∧ |S_mix| = 1) ∨ (S_obs ⊆ {0,1,2,3} ∧ 2 ≤ n_m)))`
   `∨ (S_obs = {0,1,2,3} ∧ |S_guess| = 57 ∧ |S_mix| = 3 ∧ n_m = 3 ∧ n_c = n_o = n_g = 0)`,
   where `n_c, n_o, n_g, n_m` are the cards of `G_const c, G_obs c, G_guess c, G_mix c`.

No deviation from the formal signature. `hpos` is not needed (it is implied by `hinv` anyway).

Notation used throughout. `x(w,g) := inputWires rs (obs w) g`. For a wire `v`,
`O(v) := wireUsesObs c v` (some support index `< 64`) and `G(v) := wireUsesGuess c v` (some support
index `≥ 64`). `T := (S_obs c).filter (fun k => 4 ≤ k.val)` (obs-only outputs at bit ≥ 4).
`o_i(w) := (obs w).getLsbD i`, `w_k := w.getLsbD k`.

Calibration. This is a finite case analysis about circuits with at most three gates plus a
counting argument, comparable to a long olympiad combinatorics problem with an exhaustive case
split; there is no deep idea, but a lot of separable bookkeeping. I expect it to break into six or
seven genuinely separable claims: generic program facts, three semantic consequences of `hinv`,
the one-wire fact about obs inputs, two local "what can one gate compute" lemmas that use
`DecObsProps`, pure Finset counting, and one 3-gate bookkeeping lemma. The final arithmetic is
`omega`-level once those are in place.

## 2. Strategy

Classify every wire by its syntactic support (constant / obs-only / guess-only / mixed). The
semantic content enters only through the *valuation* `V v w := trace (x(w, g_w)) v` along a chosen
inverting guess `g_w`: then `V (outputs k) w = w_k`, `V (input i) w = o_i(w)` for `i < 64`, and every
gate satisfies `V (gate r) w = gf2Interp op (V ∘ args)`. An obs-only gate can read only obs inputs
and earlier constant/obs-only gates, so if at most one such earlier gate exists, the gate's
function is one of finitely many shapes (`o_i ⊕ o_j ⊕ o_l`, `o_i ⊕ b`, `f ⇒ o_i`,
`(o_i ∧ o_j) ⊕ o_l`, constants), and `DecObsProps` (GF(2) independence on 64 seeds, `not_one_B1_16`,
`pair_not_imp_hi/w4`) rules out every shape equal to `w_k` for `k ≥ 5`, and every constant-free
shape equal to `w_4`. Combined with `S_obsIn ⊆ {0..3}` and the capacity bound `|S_guess| ≤ 58`,
the counting identity `|S_obs| + |S_guess| + |S_mix| = 64` leaves exactly the two regimes. The
difficulty is distributed (no `[CRUX]`): the two local gate lemmas s4/s5 carry the `DecObsProps`
content, s7 carries the only multi-gate bookkeeping, the rest is routine.

This adapts the parent blueprint's step `[s5]`
(`nodes/decoration_seed_3_2pow58_impossible/scratch/blueprint.md`, Steps 5.1-5.6) but re-cuts it:
the classification is phrased per gate with an explicit "at most one earlier constant/obs gate"
hypothesis instead of "cones of size ≤ 2", which makes it formalizable without a cone notion. Web
search (general gate-elimination literature, e.g. R. Williams' lecture notes
https://people.csail.mit.edu/rrw/cs294-2018/gate-elimination.pdf) gives background only; no
external result is used.

## 3. Proof

### Shared facts (used inside several steps; each is 1-5 lines, written out here once)

* **(OUT)** From `hinv`: for all `w` there is `g` with `∀ k : Fin 64,
  c.program.trace gf2Interp (x(w,g)) (c.outputs k) = w.getLsbD k`. Proof: apply
  `congrArg (·.getLsbD k)` to `BitVec.ofFnLE (c.eval gf2Interp (x w g)) = w`, rewrite with
  `BitVec.getLsbD_ofFnLE` (`k < 64`) and `Circuit.eval = trace ∘ outputs` (definitional).
  In steps s4/s5 choose `gw : u64 → Fin rs.prod` with this property (`Classical.choose`) and set
  `V v w := c.program.trace gf2Interp (inputWires rs (obs w) (gw w)) v`.
* **(IN)** For `i : Fin (64 + digitWidth rs)` with `i.val < 64`:
  `inputWires rs o g i = o.getLsbD i.val` (rewrite `i = ⟨i.val, _⟩`, `append_val_lt` from
  `Unranker.lean`, `RawBits.toBits = id` on `BitVec`). For `64 ≤ i.val`:
  `inputWires rs o g i = digitBits rs g ⟨i.val - 64, _⟩` (`append_val_ge`), independent of `o`.
* **(Sd)** For `r : Fin 64` and `5 ≤ k < 64`: `(seed64 r).getLsbD k = decide (32 ≤ r.val)`.
  Proof: if `r < 32`, `(BitVec.ofNat 64 r).getLsbD k = r.testBit k = false` by
  `Nat.testBit_lt_two_pow` (`r < 32 = 2^5 ≤ 2^k`). If `r ≥ 32`, `getLsbD_xor`, `getLsbD_allOnes`,
  `getLsbD_ofNat` give `true ^^ (r-32).testBit k = true ^^ false = true`.
* **(B1)** For `r < 16` and `4 ≤ k < 64`: `(BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r).getLsbD k = true`
  (same computation, `r < 16 ≤ 2^k`).
* **(Supp)** `¬ G(v) ↔ ∀ i ∈ wireSupport v, i.val < 64`; `¬O(v) ∧ ¬G(v) ↔ wireSupport v = ∅`
  (every index is `< 64` or `≥ 64`). Hence `¬G(gate q) → q ∈ G_const c ∪ G_obs c`, and
  `G_const c`, `G_obs c` are disjoint (`Finset.disjoint_filter`, predicates `¬O` vs `O`).

### Steps

1. [s1] [LEMMA] program_trace_gate_lines : for every straight-line program, the value and the support of a gate wire are computed from its line, and a line only reads earlier gates.

   ```lean
   theorem program_trace_gate_lines {σ : Cslib.Circuits.Signature} {n g : ℕ}
       (p : Cslib.Circuits.Program σ n g) (r : Fin g) :
       (∀ (U : Type) (I : Cslib.Circuits.Interpretation σ U) (x : Fin n → U),
         p.trace I x (Cslib.Circuits.Wire.gate r) =
           I (p.lines r).op (fun a => p.trace I x ((p.lines r).wires a))) ∧
       p.wireSupport (Cslib.Circuits.Wire.gate r) =
         Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) ∧
       (∀ a (j : Fin g), (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r)
   ```

   *Proof sketch.* (i) `p.trace I x (.gate r) = Wire.elim x (p.eval I x) (.gate r) = p.eval I x r`
   by `rfl`; by `Program.lines_eval` this is `(p.lines r).eval I x (p.eval I x)`, which unfolds
   (`Line.eval`) to `I (p.lines r).op (Wire.elim x (p.eval I x) ∘ (p.lines r).wires)`, i.e. the
   claim since `trace = Wire.elim x (eval)` definitionally. (ii) Instance of (i) with
   `U = Finset (Fin n)`, `I = supportInterpretation σ n`, `x = fun i => {i}`:
   `wireSupport` is by definition this trace, and `supportInterpretation σ n op s = univ.biUnion s`.
   (iii) Induction on `p`. `empty`: `r : Fin 0` is absurd. `gate q line`: split `r` by
   `Fin.lastCases`. For `r = last`, `Program.lines_gate_last` gives
   `wires a = (line.wires a).castSucc` (`Line.mapWires_wires`, `Wire.Renaming.castSucc_apply`);
   cases on `line.wires a`: `input` maps to `input ≠ gate`; `gate j'` maps to `gate j'.castSucc`, so
   `j = j'.castSucc < last`. For `r = r'.castSucc`, `Program.lines_gate_castSucc` gives
   `wires a = ((q.lines r').wires a).castSucc`; the same case split plus the IH `j' < r'` gives
   `j'.castSucc < r'.castSucc`. Generic Cslib fact, independent of everything else.

2. [s2] [LEMMA] circuitInverts_basic : an inverting circuit has injective outputs, no output with empty support, and at least `2^|S_guess|` guesses.

   ```lean
   theorem circuitInverts_basic (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c) :
       Function.Injective c.outputs ∧
       (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
       2 ^ (S_guess c).card ≤ rs.prod
   ```

   *Proof sketch.* All three use (OUT).
   - Injective: if `c.outputs k₁ = c.outputs k₂`, take `w = BitVec.twoPow 64 k₁` and its `g`:
     `w_{k₁} = trace(outputs k₁) = trace(outputs k₂) = w_{k₂}`; by `BitVec.getLsbD_twoPow`
     `w_{k₁} = true` and `w_{k₂} = decide (k₁.val = k₂.val)`, so `k₁ = k₂` (`Fin.ext`).
   - Nonempty: if the support of `outputs k` is empty, `Program.trace_congr` (vacuous agreement)
     makes `trace (x(w,g)) (outputs k)` the same for all `(w,g)`; with `w = 0#64` (bit `false`) and
     `w = BitVec.allOnes 64` (bit `true`) this gives `false = true`.
   - Capacity: for `k ∈ S_guess c` every support index is `≥ 64` (`¬O`), where (IN) shows
     `x(w,g)` and `inputWires rs (0#64) g` agree; so by `trace_congr`,
     `trace (x(w,g)) (outputs k) = Ψ g k` with
     `Ψ g k := c.program.trace gf2Interp (inputWires rs (0#64) g) (c.outputs k)`.
     `Ψ : Fin rs.prod → (S_guess c → Bool)` (restricting `k` to the subtype) is surjective: given
     `f`, put `w := BitVec.ofFnLE (fun k => if h : k ∈ S_guess c then f ⟨k, h⟩ else false)`, take
     `g` from (OUT); then `Ψ g k = w_k = f k`. Finally
     `2 ^ |S_guess| = Fintype.card (S_guess c → Bool) ≤ Fintype.card (Fin rs.prod) = rs.prod`
     (`Fintype.card_fun`, `Fintype.card_bool`, `Fintype.card_coe`, `Fintype.card_le_of_surjective`).

3. [s3] [LEMMA] obsInput_output_lt_four : an output wired directly to an obs input carries one of bits 0-3.

   ```lean
   theorem obsInput_output_lt_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
       (k : Fin 64) (i : Fin (64 + digitWidth rs))
       (hk : c.outputs k = Cslib.Circuits.Wire.input i) (hi : i.val < 64) : k.val < 4
   ```

   *Proof sketch.* (OUT) + `Program.trace_input` + (IN) give `(H) ∀ w, o_i(w) = w_k`. Suppose
   `4 ≤ k`. Let `i' : Fin 64 := ⟨i.val, hi⟩`.
   - `k ≥ 5`: apply `hobs.lin_indep` with `mask = BitVec.twoPow 64 i`, `c1 = false`, `chi = true`.
     Weight: the filter `{t | mask.getLsbD t}` is `{i'}` (`getLsbD_twoPow`), so `1 + 0 + 1 ≤ 6`.
     Condition at seed `r`: `gf2InnerProduct (twoPow 64 i) o = o.getLsbD i` (`gf2Dot_unit`), which by
     (H) and (Sd) equals `decide (32 ≤ r)`; so `d ^^ false ^^ (true && d) = false`. Conclusion
     `chi = false` contradicts `chi = true`.
   - `k = 4`: by `low_eq4`, `w_4 = !o_4(w)`, so (H) reads `o_i ^^ o_4 ^^ true = false` everywhere.
     Apply `lin_indep` with `mask = twoPow 64 i ^^^ twoPow 64 4`, `c1 = true`, `chi = false`; the
     filter is contained in `{i', 4}` (card ≤ 2), total ≤ 3; `gf2Dot_xor` + `gf2Dot_unit` give the
     condition. Conclusion `c1 = false` is a contradiction. (`i = 4` gives `mask = 0`, still fine.)
   If `gf2Dot_xor`/`gf2Dot_unit` are not in scope (the run scaffold redefines `gf2InnerProduct`
   locally), reprove them by the same induction on `gf2DotAux` as in
   `Minecraft/Computability/CircuitIR.lean` lines 38-66.

4. [s4] [LEMMA] obsGate_cone_output_four : an obs-only gate with at most one earlier constant/obs-only gate cannot output a bit ≥ 5, and outputs bit 4 only if an earlier constant gate exists.

   ```lean
   theorem obsGate_cone_output_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
       (k : Fin 64) (hk : 4 ≤ k.val) (r : Fin c.size)
       (hout : c.outputs k = Cslib.Circuits.Wire.gate r) (hr : r ∈ G_obs c)
       (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
       k.val = 4 ∧ ∃ s ∈ G_const c, s < r
   ```

   *Proof sketch.* Choose `gw`, define `V` (shared facts). By (OUT), `(H) ∀ w, V (gate r) w = w_k`.
   Write `F := (G_const c ∪ G_obs c).filter (· < r)` and `L := c.program.lines r`.
   - (a) `L.op` is not `const b`: otherwise the arity is 0 and s1(ii) makes the support of `gate r`
     an empty `biUnion`, contradicting `O(gate r)` from `hr`. So `L.op ∈ {xor, and}`, with
     arguments `x₀ = L.wires 0`, `x₁ = L.wires 1` and, by s1(i), `V (gate r) w = V x₀ w ⊕ V x₁ w`
     resp. `V x₀ w ∧ V x₁ w`. (Destructure `L` as `⟨op, wires⟩` before `cases op`.)
   - (b) Each argument `x`: by s1(ii) `wireSupport x ⊆ wireSupport (gate r)`, so `¬G(x)`.
     If `x = input i` then `i.val < 64` and `V x w = o_i(w)` (IN). If `x = gate j` then `j < r`
     (s1(iii)) and `¬G(gate j)`, so `j ∈ F` (Supp).
   - (c) Since `F.card ≤ 1` (`Finset.card_le_one`), all gate arguments of `r` are one gate `s`.
   - (d) If `s` exists, every argument of `s` is an obs input: a gate argument `j'` of `s` would
     satisfy `j' < s < r` and `¬G(gate j')` (supports nest), so `j' ∈ F`, `j' ≠ s`, contradicting
     `F.card ≤ 1`; an input argument `i'` has `i' < 64` (supports nest). Hence either
     `lines s = const b` with `V (gate s) = b` and `s ∈ G_const c` (empty support), or
     `V (gate s) w = o_{i'}(w) ⊕ o_{j'}(w)` resp. `o_{i'}(w) ∧ o_{j'}(w)`.
   - (e) Exhaustive enumeration, using the three sub-lemmas E1-E3 below (all `hk : 4 ≤ k`):

     | `L.op` | arguments | `V (gate r) w` | killed by / outcome |
     |---|---|---|---|
     | xor | `o_i, o_j` | `o_i ⊕ o_j` | E1 with `[i,j]`, `b=false`: forces `b = true`, contradiction |
     | and | `o_i, o_j` | `o_i ∧ o_j` | E2 (implies `o_i`) |
     | xor | `o_l, s=const b` (either order) | `o_l ⊕ b` | E1 with `[l]`, `b`: gives `k = 4`; and `s ∈ G_const`, `s < r` — **conclusion holds** |
     | xor | `s, s`, any `s` | `false` | E1 with `[]`, `false`: contradiction |
     | and | `o_l, s` (any `s`) | implies `o_l` | E2 |
     | and | `s=const b, s` | `b` | E1 with `[]`, `b`: gives `k = 4`; conclusion holds |
     | xor | `o_l, s=o_{i'}⊕o_{j'}` | `o_{i'}⊕o_{j'}⊕o_l` | E1 with `[i',j',l]`, `false`: contradiction |
     | xor | `o_l, s=o_{i'}∧o_{j'}` | `(o_{i'}∧o_{j'})⊕o_l` | E3 |
     | and | `s, s`, `s=o_{i'}⊕o_{j'}` | `o_{i'}⊕o_{j'}` | E1 with `[i',j']`, `false`: contradiction |
     | and | `s, s`, `s=o_{i'}∧o_{j'}` | `o_{i'}∧o_{j'}` | E2 (implies `o_{i'}`) |

     Each "contradiction" row proves the goal by `exfalso`. Bool identities (`b ^^ b = false`,
     `b && b = b`, commuting arguments) are closed by `cases`/`simp`.

   **Sub-lemmas for s4 and s5** (the planners of s4 and s5 should propose these with exactly
   these statements so that they become one shared node each):

   ```lean
   theorem obs_affine_ne_bit (obs : u64 → u64) (hobs : DecObsProps obs)
       (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
       (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) :
       k.val = 4 ∧ b = true

   theorem obs_imp_ne_bit (obs : u64 → u64) (hobs : DecObsProps obs) (f : u64 → Bool)
       (i k : Fin 64) (hk : 4 ≤ k.val)
       (himp : ∀ w : u64, f w = true → (obs w).getLsbD i.val = true)
       (h : ∀ w : u64, f w = w.getLsbD k.val) : False

   theorem obs_and_xor_ne_bit (obs : u64 → u64) (hobs : DecObsProps obs) (i j l k : Fin 64)
       (hk : 4 ≤ k.val)
       (h : ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val)
         = w.getLsbD k.val) : False
   ```

   *E1 proof.* Let `mask L := L.foldr (fun i m => BitVec.twoPow 64 i ^^^ m) 0#64`. By induction on
   `L` (`gf2Dot_xor`, `gf2Dot_unit`, `gf2Dot_zero`):
   (M1) `gf2InnerProduct (mask L) v ^^ b = L.foldr (fun i acc => v.getLsbD i ^^ acc) b`;
   (M2) `{t | (mask L).getLsbD t}.card ≤ L.length` (the filter for `i :: L` is inside
   `insert i (filter for L)`, `Finset.card_insert_le`).
   Case `k ≥ 5`: `lin_indep (mask L) b true`; weight `≤ 4 + 1 + 1 = 6`; at seed `r` the condition is
   `(fold) ^^ (true && decide (32 ≤ r)) = (seed64 r)_k ^^ decide (32 ≤ r) = false` by (M1), `h`,
   (Sd). Conclusion `chi = false`: contradiction.
   Case `k = 4`: `lin_indep (mask L ^^^ twoPow 64 4) (!b) false`; weight `≤ 5 + 1 + 0 = 6` (the
   filter is inside `insert 4 (filter for L)`); condition at seed `w = seed64 r`, `o = obs w`:
   `gip(mask L, o) ^^ o_4 ^^ !b = (fold) ^^ o_4 ^^ true = w_4 ^^ !w_4 ^^ true = false`
   (`h`, `low_eq4`). Conclusion `!b = false`, i.e. `b = true`; and `k.val = 4`.

   *E2 proof.* `hobs.not_one_B1_16 i` gives `r < 16` with `o_i(W) = false` for
   `W = allOnes 64 ^^^ ofNat 64 r`. By (B1) `W_k = true`, so `f W = true` by `h`, so `o_i(W) = true`
   by `himp`. Contradiction.

   *E3 proof.* `k ≥ 5`: `hobs.pair_not_imp_hi l i` gives a seed `w = seed64 r` with
   `o_l ^^ decide (32 ≤ r) = true` and `o_i = false`. Then `h w` reads
   `false ^^ o_l = (seed64 r)_k = decide (32 ≤ r)` (Sd), i.e. `o_l ^^ decide (32 ≤ r) = false`.
   Contradiction. `k = 4`: same with `hobs.pair_not_imp_w4 l i` (`o_l ^^ w_4 = true`, `o_i = false`,
   and `h w` gives `o_l = w_4`).

5. [s5] [LEMMA] obsGate_after_w4_not_high : an obs-only gate whose gate arguments are the bit-4 output gate or constant gates cannot output a bit ≥ 5.

   ```lean
   theorem obsGate_after_w4_not_high (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
       (k : Fin 64) (hk : 5 ≤ k.val) (r : Fin c.size)
       (hout : c.outputs k = Cslib.Circuits.Wire.gate r)
       (hr : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))
       (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Cslib.Circuits.Wire.gate j →
         c.outputs 4 = Cslib.Circuits.Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b) :
       False
   ```

   *Proof sketch.* `V` as before; `(H) ∀ w, V (gate r) w = w_k`. Every argument `x` of `r` has
   value an *atom*: `x = input i` gives `i < 64` (supports nest, `hr`) and `V x = o_i`;
   `x = gate j` with `outputs 4 = gate j` gives `V x w = V (outputs 4) w = w_4 = o_4(w) ^^ true`
   (`low_eq4`); `x = gate j` with `(lines j).op = const b` gives `V x = b` (s1(i)). Encode the atoms as
   `(list, bool)` pairs `([i], false)`, `([4], true)`, `([], b)`, so `V x w = list.foldr (o-xor) bool`.
   - `L.op = const b`: `V (gate r) = b`; E1 with `[]` gives `k = 4`, contradicting `hk`.
   - `xor`: `V x₀ ⊕ V x₁` is `fold (L₀ ++ L₁) (b₀ ^^ b₁)` with `|L₀ ++ L₁| ≤ 2` (or just enumerate the
     3 × 3 atom pairs and give E1 the explicit list); E1 gives `k = 4`, contradiction.
   - `and`: if an argument is `o_i`, the gate implies `o_i`: E2. Otherwise both atoms are in
     `{w_4, b}`. If one is `w_4`, then `V (gate r) w = true → w_4 = true`; at `w = twoPow 64 k`,
     `w_k = true` but `w_4 = false` (`k ≠ 4`), contradiction. If both are constants, the gate is the
     constant `b && b'`; E1 with `[]` gives `k = 4`, contradiction.

6. [s6] [LEMMA] output_class_card_bounds : counting identities for the output and gate classes of a circuit with injective, nonconstant outputs.

   ```lean
   theorem output_class_card_bounds {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs)
       (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
       (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Cslib.Circuits.Wire.input i →
         i.val < 64 → k.val < 4) :
       (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧
       (S_mix c).card ≤ (G_mix c).card ∧
       ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ (G_obs c).card ∧
       (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card ∧
       (∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
         ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
       (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size
   ```

   *Proof sketch.* Pure Finset combinatorics, no `obs`.
   - Conj. 1: by `hne`, every output has `O ∨ G`; so `S_obs, S_guess, S_mix` are pairwise disjoint
     (contradictory filter predicates) with union `univ`; `card univ = 64`. Use
     `Finset.card_filter_add_card_filter_not` twice (split on `O`, then on `G`), the class with
     `¬O ∧ ¬G` being empty.
   - Conj. 5: for `k ∈ T`, if `outputs k = input i`, `O` and support `{i}` give `i < 64`, then `hlow`
     gives `k < 4`, contradicting `4 ≤ k`; so `outputs k = gate r`, and the `O ∧ ¬G` predicate on
     `outputs k = gate r` is exactly `r ∈ G_obs c`.
   - Conj. 2: same for `S_mix`: an input wire has singleton support, so it cannot be both `O` and
     `G`; hence `outputs k = gate r` with `r ∈ G_mix c`. Then
     `(S_mix c).image c.outputs ⊆ (G_mix c).image Wire.gate`, and `card_image_of_injective`
     (injectivity of `c.outputs` and of `Wire.gate`) gives the bound. Conj. 3 identically via conj. 5.
   - Conj. 4: `S_obs = S_obs.filter (· < 4) ∪ T`, `card_union_le`, and
     `S_obs.filter (·.val < 4) ⊆ univ.filter (fun k : Fin 64 => k.val < 4)`, which has card 4
     (`decide`).
   - Conj. 6: the four gate classes partition `univ : Finset (Fin c.size)` (same two-step filter
     split on `O(gate r)` and `G(gate r)`), and `card univ = c.size`.

7. [s7] [LEMMA] obsGates_three_high_card_le_one : if all three gates are constant or obs-only, at most one obs-only output sits at a bit ≥ 4.

   ```lean
   theorem obsGates_three_high_card_le_one (obs : u64 → u64) (hobs : DecObsProps obs)
       (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
       (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
       (hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
         c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4)
       (h3 : 3 ≤ (G_const c).card + (G_obs c).card) :
       ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1
   ```

   *Proof sketch.* Uses s1, s4, s5 — its planner should propose them as its own `[LEMMA]` steps
   with the exact statements above (a DAG edge, not a citation). Since `G_const, G_obs` are disjoint
   subsets of `univ : Finset (Fin c.size)`, `n_c + n_o ≤ c.size ≤ 3`, so `n_c + n_o = 3 = c.size` and
   `G_const c ∪ G_obs c = univ`. Suppose `1 < T.card`; `Finset.one_lt_card` gives `k₁ ≠ k₂ ∈ T`.
   As in s6 conj. 5 (`hlow`), `outputs kᵢ = gate rᵢ` with `rᵢ ∈ G_obs c`; `r₁ ≠ r₂` by `hinj`.
   By symmetry (prove a `have key` for `r₁ < r₂` and apply it to both orders) assume `r₁ < r₂`.
   - s4 at `(k₁, r₁)`: `hsmall` holds because every `s` in the filter has `s.val < r₁.val < r₂.val ≤ 2`,
     so `s.val = 0`; `Finset.card_le_one`. Hence `k₁.val = 4` and some `κ ∈ G_const c`, `κ < r₁`.
   - Counting: `n_c ≥ 1`, `n_o ≥ 2` (`r₁ ≠ r₂ ∈ G_obs`), sum 3, so `n_c = 1`, `n_o = 2`:
     `G_const c = {κ}` (`Finset.card_eq_one`), `G_obs c = {r₁, r₂}`
     (`Finset.eq_of_subset_of_card_le`).
   - `k₂ ≠ k₁` and `k₁.val = 4` give `5 ≤ k₂.val`.
   - s5 at `(k₂, r₂)`: `hr` from `r₂ ∈ G_obs`. For `hargs`, let `(lines r₂).wires a = gate j`; then
     `j < r₂` (s1(iii)) and `j ∈ univ = G_const ∪ G_obs`. If `j ∈ G_obs = {r₁, r₂}`, then `j = r₁`
     and `c.outputs 4 = c.outputs k₁ = gate r₁` (`k₁ = 4` by `Fin.ext`). If `j ∈ G_const = {κ}`,
     then `j = κ` and `(lines κ).op` is a `const`: if it were `xor`/`and`, its argument `0` is either
     `input i` — then `i ∈ wireSupport (gate κ)` (s1(ii)) although that support is empty (Supp) — or
     `gate j'` with `j' < κ` (s1(iii)) and empty support (subset of the empty support of `gate κ`),
     so `j' ∈ G_const = {κ}`, contradicting `j' < κ`.
   - s5 yields `False`. Hence `T.card ≤ 1`.

8. [s8] [ELEM] Assemble the four conjuncts.

   *Proof.* Obtain `⟨hinj, hne, hcap⟩ := s2`. `hlow := s3` (for all `k i`). Obtain from s6
   (`D := digitWidth rs`) `hsum, hmix, hT, hobsT, hTgate, hG`. From `hcap`, `hle` and
   `Nat.pow_le_pow_iff_right (1 < 2)`: `hS58 : (S_guess c).card ≤ 58`. Abbreviate
   `n_c, n_o, n_g, n_m, T` as in §1. Return `⟨hinj, hne, hcap, _⟩` and prove the split.

   **Case A: `3 ≤ n_c + n_o`.** s7 gives `T.card ≤ 1`. By `hG` and `hsize`, `n_m = 0`, so
   `|S_mix| = 0` by `hmix`. Then `hsum`, `hobsT`, `hS58` give `64 ≤ 5 + 58 + 0`: `omega`
   contradiction.

   **Case B: `n_c + n_o ≤ 2`.** First, *(C1)* every `k ∈ T` has `k.val = 4` and `1 ≤ n_c`: by
   `hTgate` take `r ∈ G_obs c` with `outputs k = gate r`; `hsmall` for s4 holds because the filter is
   contained in `(G_const c ∪ G_obs c).erase r` (`r` is not `< r`), whose card is
   `n_c + n_o - 1 ≤ 1` (`Finset.card_erase_of_mem`, `Finset.card_union_of_disjoint` with the
   disjointness from (Supp)). s4 gives `k.val = 4` and `κ ∈ G_const c`, so `1 ≤ n_c`
   (`Finset.card_pos`).
   - **B1: `T` nonempty.** By (C1), `1 ≤ n_c`, and `T ⊆ {4}` so `T.card ≤ 1`; `1 ≤ T.card ≤ n_o` by
     `hT`. With `n_c + n_o ≤ 2`: `n_c = n_o = 1`; by `hG`, `hsize`: `n_g + n_m ≤ 1`. Then
     `64 = |S_obs| + |S_guess| + |S_mix| ≤ 5 + 58 + n_m` forces (`omega`) `n_m = 1`, `n_g = 0`,
     `|S_obs| = 5`, `|S_guess| = 58`, `|S_mix| = 1`. `S_obs c ⊆ {0,1,2,3,4}`: for `k ∈ S_obs`, either
     `k.val < 4` or `k ∈ T`, hence `k.val = 4`; the target set has card 5 (`decide`), so
     `Finset.eq_of_subset_of_card_le` gives `S_obs c = {0,1,2,3,4}`. Left disjunct, first option.
   - **B2: `T = ∅`.** Every `k ∈ S_obs` has `k.val < 4`, so `S_obs c ⊆ {0,1,2,3}` and
     `|S_obs| ≤ 4`. `|S_mix| ≤ n_m ≤ c.size ≤ 3` (`hmix`, `hG`). From `hsum`:
     `|S_guess| + |S_mix| ≥ 60`.
     - If `|S_guess| = 58`: `|S_mix| ≥ 2`, so `2 ≤ n_m`: left disjunct, second option.
     - Otherwise `|S_guess| ≤ 57`: `omega` gives `|S_mix| = 3 = n_m`, `|S_obs| = 4`,
       `|S_guess| = 57`, and `n_c = n_o = n_g = 0` from `hG`, `hsize`. `S_obs c = {0,1,2,3}` by
       `Finset.eq_of_subset_of_card_le` (card 4 by `decide`). Right disjunct.

## 4. Supporting Evidence & Positive Test Cases

All computed by `scratch/check_plan.py` (exit status 0, "ALL CHECKS PASSED"), using the exact
`obsTable` words from `Minecraft/Slop.lean` (the 64 seeds `seed64 r`).

**4.1 `DecObsProps` fields used by the plan hold for the real observation** (sanity for the sibling
`decorationSeed_empirical_props`; this node's lemmas only assume the abstract structure):
`low_lt4`/`low_eq4` on all 64 seeds; `not_one_B1_16` 64/64; `pair_not_imp_hi` and
`pair_not_imp_w4` 4096/4096; `lin_indep` checked exhaustively by meet-in-the-middle for every mask
of weight ≤ 6 and every `c1, chi`: 0 dependencies (the parent's certificate gives minimum weight 29).
The largest weight the plan actually feeds `lin_indep` is 6 (E1, `k = 4`, `|L| = 4`, mask weight 5
plus `c1`); the plan's real uses have `|L| ≤ 3`, i.e. weight ≤ 5.

**4.2 Every gate form allowed in s4 and s5, evaluated on the 64 seeds** (columns as 64-bit ints;
`HI` = column of `w_k` for every `k ≥ 5`, which equals `decide (32 ≤ r)` for all 59 such `k`,
confirming (Sd); `W4` = column of `w_4` = `col_4 ⊕ 1`, confirming `low_eq4`):

| form family (s4 table rows) | # columns enumerated | hits `HI` | hits `W4` |
|---|---:|---:|---:|
| `o_i op o_j` | 4097 distinct | 0 | 0 |
| const-free 2-gate cones `s op o_l`, `s op s`, `s = o_i op o_j` | 4097·2·65 = 532,610 | 0 | 0 |
| const-using cones `s op o_l`, `s op s`, `s ∈ {0, 1}` | 260 | 0 | 1: `xor(const 1, o_4)` |
| s5 forms `X op Y`, `X, Y ∈ {o_i, 0, 1, W4}` | 2·67² = 8978 | 0 | — |

So the only small obs-only form hitting a high bit is `o_4 ⊕ 1 = w_4`, which uses a const gate —
exactly the exception in s4's conclusion (and the 1a regime `S_obs = {0..4}`, `n_c = n_o = 1`).

**4.3 Structural audit of the cone argument (s4 hypotheses → shapes).** All GF(2) programs with
1, 2, 3 gates over abstract inputs `{o0, o1, o2, o3, u0, u1}` (each gate `const 0/1`, or `xor`/`and`
of any two earlier wires): for every gate `r ∈ G_obs` satisfying `hsmall`, its truth table over the
four obs inputs lies in the class killed by E1-E3 (affine weight ≤ 3 without constant, or implies a
variable, or `(o_x ∧ o_y) ⊕ o_z`), and when some `G_const` gate precedes `r`, additionally in
affine-with-constant or constant. Checked 1,042,816 (program, gate) pairs: 0 violations.

**4.4 Final arithmetic (s8).** Enumerating all `(n_c, n_o, n_g, n_m)` with sum ≤ 3 and all
`|T| ≤ n_o`, `|S_obs| ≤ 4 + |T|`, `|S_guess| ≤ 58`, `|S_mix| = 64 − |S_obs| − |S_guess| ≤ n_m`,
subject to the classification facts (Case A: `|T| ≤ 1`; Case B: `T ≠ ∅ → |T| ≤ 1 ∧ n_c ≥ 1`), exactly
8 configurations survive and every one satisfies the target disjunction
(`(n_c,n_o,n_g,n_m) | T, S_obs, S_guess, S_mix`):

| configuration | regime |
|---|---|
| `(1,1,0,1) \| 1, 5, 58, 1` | 1a |
| `(0,0,0,2) \| 0, 4, 58, 2` | 1b |
| `(0,0,0,3) \| 0, 3, 58, 3` | 1b |
| `(0,0,0,3) \| 0, 4, 58, 2` | 1b |
| `(0,0,1,2) \| 0, 4, 58, 2` | 1b |
| `(0,1,0,2) \| 0, 4, 58, 2` | 1b |
| `(1,0,0,2) \| 0, 4, 58, 2` | 1b |
| `(0,0,0,3) \| 0, 4, 57, 3` | 2 |

**4.5 Small instances of the shared facts.** (Sd) at `r = 0`: `seed64 0 = 0`, bit 7 = 0 =
`decide (32 ≤ 0)`; at `r = 33`: `seed64 33 = 0xff…fe`, bit 7 = 1 = `decide (32 ≤ 33)`. (B1) at `r = 15`:
`allOnes ^^^ 15 = 0xff…f0`, bit 4 = 1. E1 at `L = [4]`, `b = true`, `k = 4`: `o_4 ⊕ 1 = w_4` is the
legitimate solution and E1's conclusion `k = 4 ∧ b = true` is consistent with it (E1 does not claim
a contradiction there).

**4.5b Statements elaborate.** Every Lean statement in §3 (s1-s7 and E1-E3) was checked as a
`#check ∀ …` proposition against `import Minecraft.Slop` (`scratch/probe.lean`): all elaborate with
no errors. All cited library names (`Program.lines_eval`, `Program.trace_congr`,
`Program.wireSupport_input`, `Program.lines_gate_last/castSucc`, `Wire.Renaming.castSucc_apply`,
`Line.mapWires_wires`, `BitVec.getLsbD_ofFnLE/twoPow/allOnes/xor/ofNat`, `Nat.testBit_lt_two_pow`,
`Fintype.card_le_of_surjective/card_fun/card_bool/card_coe`, `Finset.card_union_of_disjoint`,
`Finset.eq_of_subset_of_card_le`, `Finset.one_lt_card`, `Finset.card_le_one`, `Finset.card_eq_one`,
`Finset.card_pos`, `Finset.card_insert_le`, `Finset.card_erase_of_mem`, `Finset.card_image_of_injective`,
`Finset.card_filter_add_card_filter_not`, `Finset.disjoint_filter`, `Finset.subset_biUnion_of_mem`,
`Nat.pow_le_pow_iff_right`, `append_val_lt/ge`, `inputWires_castAdd/natAdd`, `gf2Dot_xor/unit`) were
confirmed by `#check`.

**4.6 Why each child is much easier than the target (audit 1B).**

| step | what it has to do | why it is much smaller than the target |
|---|---|---|
| s1 | three generic facts about Cslib `Program` | no Minecraft content; (i),(ii) are `lines_eval` + unfolding, (iii) one induction |
| s2 | injectivity, nonempty support, capacity | three standard consequences of `hinv`; no `DecObsProps`, no gate analysis |
| s3 | one wire equal to an obs input | a single `lin_indep` instance per case (`k ≥ 5`, `k = 4`) |
| s4 | one gate, at most one helper gate | ten-row table over a fixed local shape; E1-E3 are one `DecObsProps` field each |
| s5 | one gate, arguments among three atom kinds | nine atom pairs per op, each killed by E1/E2 or `twoPow` |
| s6 | cardinality bookkeeping | pure Finset; no semantics at all |
| s7 | the only multi-gate situation | with s4/s5 given, it is about 20 lines of membership reasoning on `Fin 3` |

The target combines all of these plus the final case split (s8); each child sees one ingredient.

## 5. Adversarial Refutation & Falsification Attempts

1. **Is the target even true for `c.size ≤ 2`?** The final arithmetic with `n_m ≤ 2` still leaves
   regime 1b (`(0,0,0,2)` etc.). That is not a contradiction for this node: 1b is the *input* of the
   sibling `mixed_regime_card58_impossible`. No requirement here fails.
2. **Constant gates that are not `const` ops.** `κ₁ = const 1`, `κ₂ = xor(κ₁, κ₁)`: both are in
   `G_const`. In s4, `hsmall` counts both, so at most one of them can precede an obs gate there;
   in s7, `n_c ≥ 2` forces `n_o ≤ 1` and two distinct obs gates are impossible, so the
   "`κ` is a `const` op" argument is only used when `n_c = 1`, where it is proved (the earliest
   `G_const` gate has no earlier `G_const` gate to read).
3. **Semantic degeneracies inside obs gates.** `xor(o_i, o_i) = 0`, `and(o_i, o_i) = o_i`,
   `xor(s, s) = 0`, `and(s, s) = s`, `xor(o_4, const 1) = w_4`, `and(κ, κ) = b`: all appear as
   rows of the s4 table / atoms of s5; the 4.3 brute force includes repeated arguments.
4. **An obs gate whose support is empty after all** (`xor(κ, κ)`): it is in `G_const`, not `G_obs`,
   so it never reaches s4 via `hr`; s4's step (a) only needs that a `const` op itself is not in
   `G_obs`.
5. **`E1` at `k = 4` with a constant only (`L = []`, `b = true`).** E1 then claims `k = 4 ∧ b = true`,
   which is *true* in that situation (it is vacuous since `true = w_4` is impossible, but E1 does not
   need to say so). In s4, the row `and(κ, κ)` therefore lands in "conclusion holds", and that is
   correct because `κ ∈ G_const`, `κ < r`. In s5 the same row is killed by `hk : 5 ≤ k`.
6. **Weight overflow in `lin_indep`.** Worst case: E1, `k = 4`, `|L| = 4`, `b = false`: mask weight
   `≤ 5`, `c1 = true`, `chi = false`, total 6 ≤ 6. `k ≥ 5`: `4 + 1 + 1 = 6`. s3: ≤ 3. OK.
7. **(Sd) off-by-one.** `seed64 r` for `r ≥ 32` is `allOnes ^^^ ofNat (r − 32)` with `r − 32 < 32`;
   bit `k ≥ 5` of `r − 32` is 0, so bit `k` of the seed is 1. For `k = 4` this fails (bit 4 of
   `r − 32` can be 1), which is why bit 4 is always handled through `low_eq4`/`pair_not_imp_w4`,
   never through (Sd). Verified numerically in 4.2 for all 59 `k ≥ 5`.
8. **`not_one_B1_16` for `k = 4`.** E2 uses (B1) with `r < 16`, where bit 4 of `ofNat r` is 0, so
   bit 4 of the seed is 1. Correct for `k = 4` too; that is why E2 allows `4 ≤ k`.
9. **s5's `and` row with `w_4`.** Using `twoPow 64 k` (bit `k` set, bit 4 clear since `k ≥ 5`)
   avoids `DecObsProps` entirely. A tempting wrong witness is `B1[:16]`, where `w_4 = true`.
10. **Order of the two high obs gates in s7.** Handled by symmetry (`key` lemma for `r₁ < r₂`,
    applied twice). The lower gate `r₁` has `r₁.val ≤ 1` because `r₂.val ≤ 2`; with `c.size = 3`.
11. **Could an S_mix output be an input wire?** No: an input's support is a singleton, which cannot
    contain both an index `< 64` and one `≥ 64`. Same reason `S_obs`, `S_guess` outputs that are
    inputs are obs resp. guess inputs.
12. **`T` vs `S_obsGate`.** The plan never needs `S_obsGate`; it uses `T` (bits ≥ 4). An obs gate
    output at a low bit (e.g. a gate computing `o_0`) is harmless: it is in `S_obs.filter (· < 4)`,
    bounded by 4 in s6 conj. 4.

No counterexample was found; every probe is either impossible or covered by a named row.

## 6. Freshness & Anti-Recycling Audit

- This is the first planning pass of `obsOnly_gate_bounds` (0 proof attempts, 0 decomposition
  attempts, no §6 retired subgoals, no §9 subtree, no own `findings.md`).
- None of s1-s7 is a restatement of the target; none recycles a failed subgoal (there are none).
- No step cites an unproved sibling. The accessible proved nodes (`concreteUFast_to_gf2Fast`,
  `digitBits_pow_two_bijective`) are not needed. The in-progress siblings
  (`decorationSeed_empirical_props`, `mixed_regime_card57/58_impossible`,
  `digitBits_allOnes_forcing`) are neither cited nor depended on: this node works for any `obs`
  with `DecObsProps obs`.
- s7 depends on s1, s4, s5, which are children of this same node; its planner records those as
  DAG edges by copying the statements above verbatim. The three E-lemmas are offered with exact
  statements so the planners of s4 and s5 share one node each.

## 7. Open Risks

- **Dependent `Line` destructuring (s4, s5, s7).** `(c.program.lines r).wires` has type
  `Fin (gf2Sig.Arity (c.program.lines r).op) → Wire …`; `cases` on the op directly may fail to
  generalize. Destructure `obtain ⟨op, wires⟩ := c.program.lines r` via a `generalize hL :
  c.program.lines r = L` first, then `cases op`; the arities reduce to `0` and `2` by `rfl`.
- **s1(iii) induction** goes through `Program.lines_gate_last/castSucc`; if `Fin.lastCases`
  elaboration is awkward, `Fin.lastCases` with `motive` explicit, or `induction r using
  Fin.lastCases`, works.
- **`gf2Dot_*` availability.** `Minecraft/Slop.lean` imports `CircuitIR` (lemmas available); the run
  scaffold redefines `gf2InnerProduct` locally, in which case E1/s3 must reprove `gf2Dot_xor`,
  `gf2Dot_unit`, `gf2Dot_zero` (10-line inductions, template in `CircuitIR.lean`).
- **s8 omega load.** The assembly has ~10 natural-number facts; `omega` handles them, but the
  prover should first `set` the cardinalities to plain variables.
- What would falsify the plan: a 1- or 2-gate obs-only shape outside the s4 table. 4.3 rules this
  out exhaustively over abstract programs; the s4 proof (steps b-d) rules it out in general.
