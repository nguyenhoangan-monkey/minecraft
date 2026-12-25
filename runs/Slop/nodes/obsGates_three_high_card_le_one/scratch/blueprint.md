# Blueprint: obsGates_three_high_card_le_one
Revision: 1

## 1. Statement

Fix `obs : u64 → u64` with `hobs : DecObsProps obs`, a radix list `rs`, and a GF(2) circuit
`c : Gf2Circuit (64 + digitWidth rs) 64` with `c.size ≤ 3` that inverts `obs`
(`hinv : CircuitInverts obs rs c`), has injective outputs (`hinj`), and never routes an obs input
(index `< 64`) directly to an output bit `≥ 4` (`hlow`). Assume `h3 : 3 ≤ |G_const c| + |G_obs c|`.
Show that `T := (S_obs c).filter (fun k => 4 ≤ k.val)` has at most one element: at most one output
bit `≥ 4` is obs-only.

No deviation from the formal signature. `h3` turns out to be **unused**: two high obs-only
outputs already force the three gates to be `const, obs, obs` (see s5 of the glue); the
hypothesis stays in the statement because the parent calls the lemma with it.

Notation. `O(v) := wireUsesObs c v` (some support index `< 64`), `G(v) := wireUsesGuess c v`
(some support index `≥ 64`), `w_k := w.getLsbD k`, `o_i(w) := (obs w).getLsbD i`. On the 64 seeds,
`w_k` for every `k ≥ 5` is the column `HI = [32 ≤ r]`, and `w_4 = o_4 ⊕ 1` (`low_eq4`).

Calibration. This is the parent's step s7, "the only multi-gate bookkeeping". Given the two local
one-gate lemmas (s4 = `obsGate_cone_output_four`, s5 = `obsGate_after_w4_not_high`) it is about
30 lines of membership and `Fin`-arithmetic reasoning, comparable to a routine Finset exercise.
The real content splits into three separable claims: a generic program fact (s1), the one-gate
lemma for the *first* high obs gate (s4, an existing sibling node), and the one-gate lemma for the
*second* high obs gate (s5). Three children plus an `[ELEM]` glue is the right size.

## 2. Strategy

Suppose two distinct bits `k₁ ≠ k₂ ≥ 4` are obs-only outputs. By `hlow` they are gate wires
`gate r₁`, `gate r₂` with `r₁, r₂ ∈ G_obs`, and `r₁ ≠ r₂` by `hinj`; order them so that `r₁ < r₂`.
Since `r₂ ≤ 2`, the lower gate has at most one earlier gate at all, so s4 applies to it and says:
its bit is 4 and some constant gate `κ` precedes it. Now `κ < r₁ < r₂ < 3` pins down
`κ = 0, r₁ = 1, r₂ = 2`, and the other bit is `≥ 5`. Every gate argument of gate 2 is therefore
either gate 1 (= output 4) or gate 0, and gate 0 is a literal `const` line (it has empty support
and no earlier gate to read). That is exactly the hypothesis of s5, which says such a gate
cannot output a bit `≥ 5`. The difficulty is distributed (no `[CRUX]`): the `DecObsProps`
content sits in the two one-gate lemmas s4 and s5, and the glue is index arithmetic.

This follows the parent blueprint's sketch for this step
(`nodes/obsOnly_gate_bounds/scratch/blueprint.md`, step s7), simplified: the parent's counting
step (`|G_const| = 1`, `|G_obs| = 2`, `G_const = {κ}`) is replaced by `Fin`-value arithmetic
`κ.val < r₁.val < r₂.val < c.size ≤ 3`, which makes `h3` unnecessary. There is no external source.
A web search on gate elimination (e.g. the Brown lecture notes
https://cs.brown.edu/courses/csci2560/lectures/lect.10.CircuitComplII.pdf) gives background
only. No result from it is used.

## 3. Proof

### Children

1. [s1] [LEMMA] program_trace_gate_lines : for every straight-line program, the value and the support of a gate wire are computed from its line, and a line only reads earlier gates.

   Statement (verbatim from the parent blueprint, so that it is one shared node with the s4
   planner if they propose it too):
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
   *Proof sketch.* (i) `p.trace I x (.gate r)` unfolds (`Program.trace`, `Wire.elim`) to
   `p.eval I x r`. By `Program.lines_eval` this equals `(p.lines r).eval I x (p.eval I x)`.
   `Line.eval` unfolds that to `I (p.lines r).op (Wire.elim x (p.eval I x) ∘ (p.lines r).wires)`,
   which is the claim because `trace = Wire.elim x (eval)` by definition.
   (ii) This is (i) with `U = Finset (Fin n)`, `I = supportInterpretation σ n`, `x = fun i => {i}`:
   `Program.wireSupport` is by definition that trace, and
   `supportInterpretation σ n op s = Finset.univ.biUnion s`.
   (iii) Induction on `p`. For `empty`, `r : Fin 0` is absurd. For `gate q line`, split `r` with
   `Fin.lastCases`. If `r = Fin.last _`, then `Program.lines_gate_last` and `Line.mapWires_wires`
   give `wires a = Wire.Renaming.castSucc.apply (line.wires a) = (line.wires a).castSucc`
   (`Wire.Renaming.castSucc_apply`). Case on `line.wires a`: `input i` maps to `input i ≠ gate j`;
   `gate j'` maps to `gate j'.castSucc`, so `j = j'.castSucc < Fin.last _`. If `r = r'.castSucc`,
   then `Program.lines_gate_castSucc` gives `wires a = ((q.lines r').wires a).castSucc`; the same
   case split plus the IH `j' < r'` gives `j'.castSucc < r'.castSucc`. All names were confirmed by
   `#check` (§4.4). This is a generic Cslib fact with no Minecraft content.

2. [s4] [LEMMA] obsGate_cone_output_four : an obs-only gate with at most one earlier constant/obs-only gate cannot output a bit ≥ 5, and outputs bit 4 only if an earlier constant gate exists.

   This is the **existing sibling node** `obsGate_cone_output_four` (status: processing). I take it
   as a `[LEMMA]` dependency (a DAG edge) and do not cite it as proved. Statement copied verbatim
   from `get_node_report`:
   ```lean
   theorem obsGate_cone_output_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
       (k : Fin 64) (hk : 4 ≤ k.val) (r : Fin c.size)
       (hout : c.outputs k = Cslib.Circuits.Wire.gate r) (hr : r ∈ G_obs c)
       (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
       k.val = 4 ∧ ∃ s ∈ G_const c, s < r
   ```
   *Proof sketch* (owned by that node; repeated from the parent blueprint s4 so the plan stands on
   its own). Choose inverting guesses `g_w` and let `V v w := trace (inputWires rs (obs w) g_w) v`,
   so `V (gate r) w = w_k`. Gate `r` is `xor`/`and` (a `const` line has empty support, which
   contradicts `O`). Its arguments are obs inputs `o_i` or gates in the filter, and by `hsmall` they
   are all one gate `s`. The arguments of `s` are obs inputs, or `s` is a `const` line. A ten-row
   table of shapes (`o_i ⊕ o_j`, `o_i ∧ o_j`, `o_l ⊕ b`, `(o_i∧o_j) ⊕ o_l`, `o_i ⊕ o_j ⊕ o_l`, ...)
   is killed by `lin_indep` (affine shapes), `not_one_B1_16` (shapes that imply some `o_i`) and
   `pair_not_imp_hi/w4` (`(o_i∧o_j)⊕o_l`). The only survivor is `o_4 ⊕ const 1 = w_4`, which gives
   `k = 4` and a constant gate `s < r`.

3. [s5] [LEMMA] obsGate_after_w4_not_high : an obs-only gate whose gate arguments are the bit-4 output gate or constant gates cannot output a bit ≥ 5.

   Statement (verbatim from the parent blueprint step s5; it elaborates, §4.4):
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
   *Proof sketch* (full; its planner may split off E1/E2 exactly as in the parent blueprint).
   - **Valuation.** For each `w` choose `g_w` from `hinv w` (`Classical.choose`). Put
     `x_w := inputWires rs (obs w) g_w` and `V v w := c.program.trace gf2Interp x_w v`.
     (OUT): for every output `m`, `V (c.outputs m) w = w_m`. Apply `congrArg (·.getLsbD m)` to
     `BitVec.ofFnLE (c.eval gf2Interp x_w) = w`, then `BitVec.getLsbD_ofFnLE` (`m < 64`) and
     `Circuit.eval = trace ∘ outputs` (by definition). So `(H)`: `V (gate r) w = w_k` for all `w`.
   - **Atoms.** Let `L := c.program.lines r`. Every argument `x = L.wires a` has a value of one of
     three kinds:
     * `x = input i`: by s1(ii), `i ∈ {i} = wireSupport (input i) ⊆ wireSupport (gate r)`
       (`Finset.mem_biUnion`), so `hr` forces `i.val < 64`. Then
       `V x w = x_w i = (obs w).getLsbD i.val` (`Program.trace_input`, then `inputWires` is
       `Fin.append`, `append_val_lt`, and `RawBits.toBits o = o` on `u64` by `rfl`, checked in
       §4.4). Atom `o_i`.
     * `x = gate j` with `c.outputs 4 = gate j`: `V x w = V (c.outputs 4) w = w_4` by (OUT).
       Atom `w_4`, and by `low_eq4` `w_4 = o_4(w) ⊕ true`.
     * `x = gate j` with `(lines j).op = const b`: by s1(i) at `j`,
       `V (gate j) w = gf2Interp (const b) _ = b`. Atom `b`.
   - **Case `L.op = const b`.** By s1(i), `V (gate r) w = b` for every `w`. Then `(H)` at
     `w = 0#64` gives `b = false` (`getLsbD_zero`) and at `w = BitVec.allOnes 64` gives `b = true`
     (`getLsbD_allOnes`, `k < 64`). Contradiction.
   - **Case `L.op = xor`** (arguments `A := V (L.wires 0)`, `B := V (L.wires 1)`, and
     `V (gate r) w = A w ^^ B w` by s1(i)). Each atom is `fold(list, bool)` with lists of length
     `≤ 1`: `o_i = ([i], false)`, `w_4 = ([4], true)`, `b = ([], b)`. So `V (gate r)` is
     `(o-xor over L₀ ++ L₁) ^^ (b₀ ^^ b₁)` with `|L₀ ++ L₁| ≤ 2`. E1 (parent blueprint, with
     `lin_indep` for mask `⊕_{i ∈ L} twoPow 64 i`, `c1 = b₀ ^^ b₁`, `chi = true`, weight `≤ 2+1+1`;
     at seed `r` the condition reads `fold ^^ [32 ≤ r] = (seed64 r)_k ^^ [32 ≤ r] = false` because
     bit `k ≥ 5` of `seed64 r` is `[32 ≤ r]`) gives `chi = false`, a contradiction. Equivalently,
     E1's conclusion `k.val = 4` contradicts `hk`.
   - **Case `L.op = and`** (`V (gate r) w = A w && B w`).
     * If one argument is an atom `o_i`: the gate implies `o_i`. E2 (parent blueprint): by
       `not_one_B1_16 i` take `r₀ < 16` and `W := allOnes 64 ^^^ ofNat 64 r₀` with `o_i(W) = false`.
       Bit `k ≥ 4` of `W` is `true` (bit `k` of `r₀ < 16` is 0), so `V (gate r) W = W_k = true`,
       hence `o_i(W) = true`. Contradiction.
     * Else if one argument is the atom `w_4`: at `w = BitVec.twoPow 64 k` we have `w_k = true`
       and `w_4 = false` (`getLsbD_twoPow`, `k ≠ 4`), so `(H)` gives
       `true = V (gate r) w = (w_4 && _) = false`. Contradiction.
     * Else both atoms are constants `b, b'`: `V (gate r) = b && b'` is constant, killed exactly
       as in the `const` case (`w = 0#64` versus `w = allOnes`).

### Glue

4. [s6] [ELEM] High obs-only outputs are obs-only gates: for `k ∈ T` there is `r ∈ G_obs c` with `c.outputs k = gate r`.

   From `k ∈ T`: `k ∈ S_obs c` and `4 ≤ k.val` (`Finset.mem_filter`). `S_obs` membership gives
   `O(c.outputs k) ∧ ¬G(c.outputs k)`. Case on `c.outputs k` (`cases hok : c.outputs k`):
   - `input i`: `O` gives `i' ∈ wireSupport (input i) = {i}` (`Program.wireSupport_input`,
     `Finset.mem_singleton`) with `i'.val < 64`, so `i' = i` and `i.val < 64`. Then
     `hlow k i hok` gives `k.val < 4`, contradicting `4 ≤ k.val`.
   - `gate r`: rewriting `hok` in the `S_obs` condition gives
     `O(gate r) ∧ ¬G(gate r)`, i.e. `r ∈ G_obs c` by `Finset.mem_filter` and `Finset.mem_univ`.

5. [s7] [ELEM] Key claim: there are no `ka, kb ∈ T` and `ra, rb ∈ G_obs c` with `ka ≠ kb`, `c.outputs ka = gate ra`, `c.outputs kb = gate rb` and `ra < rb`.

   Proof, assuming these data and deriving `False`:
   - (a) `rb.val < c.size ≤ 3` (`rb.isLt`, `hsize`) and `ra.val < rb.val` (`Fin.lt_def`), so
     `ra.val ≤ 1`.
   - (b) `hsmall` for s4 at `(ka, ra)`: by `Finset.card_le_one.mpr`, take `s, s'` in
     `(G_const c ∪ G_obs c).filter (· < ra)`. Then `s.val < ra.val ≤ 1` and `s'.val < ra.val ≤ 1`,
     so `s.val = s'.val = 0` and `s = s'` (`Fin.ext`).
   - (c) s4 with `hk := (Finset.mem_filter.mp hka).2`, `hout`, `hr := ra ∈ G_obs` and (b) gives
     `hka4 : ka.val = 4` and `κ ∈ G_const c` with `κ < ra`.
   - (d) `omega` on `κ.val < ra.val < rb.val < c.size ≤ 3` gives `κ.val = 0`, `ra.val = 1`,
     `rb.val = 2`. (If `c.size ≤ 2`, this is already a contradiction, and `omega` closes the goal.)
   - (e) `5 ≤ kb.val`: `4 ≤ kb.val` from `kb ∈ T`. If `kb.val = 4 = ka.val` then `kb = ka`
     (`Fin.ext`), contradicting `ka ≠ kb`.
   - (f) **Gate 0 is a literal constant line:** `∃ b, (c.program.lines κ).op = Gf2Op.const b`.
     Take s1 at `κ`: `hsupp : wireSupport (gate κ) = univ.biUnion (fun a => wireSupport ((lines κ).wires a))`
     and `hlt : ∀ a j', (lines κ).wires a = gate j' → j' < κ`. Generalize
     `c.program.lines κ = ⟨op, wires⟩` in `hsupp`, `hlt` and the goal (`generalize ... at`, then
     `obtain ⟨op, wires⟩`), and `cases op`:
     * `const b`: `⟨b, rfl⟩`.
     * `xor` or `and`: the arity is 2 by `rfl`; look at `wires 0` (`(0 : Fin 2)`, or
       `⟨0, by decide⟩`), and case on it:
       - `input i`: `i ∈ wireSupport (input i) = {i}`, so `i ∈ wireSupport (gate κ)` by `hsupp`
         and `Finset.mem_biUnion` (witness argument `0`, `Finset.mem_univ`). But `κ ∈ G_const c`
         says `¬O(gate κ) ∧ ¬G(gate κ)`. If `i.val < 64` this contradicts `¬O` (witness `i`).
         Otherwise `64 ≤ i.val` contradicts `¬G` (witness `i`).
       - `gate j'`: `hlt 0 j' rfl` gives `j' < κ`, i.e. `j'.val < κ.val = 0`. Contradiction.
   - (g) `hargs` for s5 at `(kb, rb)`: let `(c.program.lines rb).wires a = gate j`. s1(iii) at `rb`
     gives `j < rb`, so `j.val < 2`, and `j.val = 0` or `j.val = 1`.
     * `j.val = 1`: `j = ra` (`Fin.ext` with `ra.val = 1`). Since `ka = 4` (`Fin.ext hka4`;
       `(4 : Fin 64).val = 4` by `rfl`), `c.outputs 4 = c.outputs ka = gate ra = gate j`. Left
       disjunct.
     * `j.val = 0`: `j = κ` (`Fin.ext` with `κ.val = 0`). Right disjunct by (f).
   - (h) s5 with `hk := (e)`, `hout := (outputs kb = gate rb)`,
     `hr := (Finset.mem_filter.mp hrb).2.2` (the `¬G(gate rb)` conjunct of `rb ∈ G_obs c`) and
     `hargs := (g)` returns `False`.

6. [s8] [ELEM] Conclude `T.card ≤ 1`.

   `rw [Finset.card_le_one]`. Take `k₁ ∈ T`, `k₂ ∈ T`, and `by_contra hne : k₁ ≠ k₂`. By s6, get
   `r₁, r₂ ∈ G_obs c` with `c.outputs kᵢ = gate rᵢ`. Then `r₁ ≠ r₂`: if they were equal,
   `c.outputs k₁ = c.outputs k₂` and `hinj` gives `k₁ = k₂`. By `lt_or_gt_of_ne`, either `r₁ < r₂`
   (apply s7 to `(k₁, k₂, r₁, r₂)`) or `r₂ < r₁` (apply s7 to `(k₂, k₁, r₂, r₁)`, using
   `hne.symm`). Both give `False`.

   (State s7 as a local `have key : ∀ ka kb ra rb, ka ∈ T → kb ∈ T → ka ≠ kb → c.outputs ka = .gate ra → c.outputs kb = .gate rb → ra ∈ G_obs c → rb ∈ G_obs c → ra < rb → False`
   before the case split so that both orders reuse it. `h3` is not used anywhere.)

## 4. Supporting Evidence & Positive Test Cases

All computed by `scratch/check_s7.py` (0.2 s, prints "ALL CHECKS PASSED"), using the exact
`obsTable` words from `Minecraft/Slop.lean`.

**4.1 The target holds for the real observation, by exact search over all const/obs-only programs
with ≤ 3 gates on the 64 seeds.** Columns are 64-bit integers (bit `r` = value at `seed64 r`). On
the seeds, `w_k` has column `HI` for all 59 bits `k ≥ 5` (asserted) and `W4` for `k = 4`. So two
distinct high bits need a gate with column `HI` and another gate with column in `{HI, W4}`.

| stage | columns enumerated | hitting `HI` or `W4` |
|---|---:|---:|
| gate 0 (`const`, or `o_i op o_j`) | 4098 distinct | 0 |
| gate 1 given gate 0 (only pairs that read gate 0 can be new) | ≤ 4098·(2·64+4) | exactly one pair: gate 0 = `const 1`, gate 1 = `o_4 ⊕ 1 = W4` |
| gate 2 given (gate 0, gate 1) = (`const 1`, `W4`), any op of `{o_i, 1, W4}` | 4288 distinct | `HI`: **0** (`W4`: yes, e.g. `W4 ∧ W4`, but this would be a second bit-4 output, excluded by `ka ≠ kb`) |

This matches the plan exactly. The first high gate must be `xor(o_4, const 1)` at gate 1 with a
`const` line at gate 0 (s4's conclusion and (d), (f)). The second high gate at gate 2 can never
be `HI` (s5).

**4.2 Structural audit of the glue facts (d), (f), (g)** over abstract inputs `{o0, o1, u0}` (two
obs, one guess), all 3-gate programs, every op (`const 0/1`, `xor`/`and` of any earlier wires,
repeats allowed). In every configuration with `κ < r₁ < r₂`, `κ ∈ G_const`, `r₁, r₂ ∈ G_obs`,
we get `κ = 0, r₁ = 1, r₂ = 2`, line 0 is a `const` op, and every gate argument of line 2 is
gate 0 or 1. Checked 960 configurations, 0 violations.

**4.3 Small instances.** (i) `c.size = 3`, gate 0 = `const true`, gate 1 = `xor(input 4, gate 0)`,
gate 2 = `xor(input 0, gate 1)`, outputs `4 ↦ gate 1`, `7 ↦ gate 2`. Then
`V(gate 2) = o_0 ⊕ o_4 ⊕ 1`. s5's `xor` case: lists `[0] ++ [4]`, constant `false ^^ true`. E1
(`k = 7 ≥ 5`) says this cannot equal `w_7`, and indeed on seed `r = 0` it is
`0 ⊕ 1 ⊕ 1 = 0 = HI(0)`, but on seed `r = 1` (`seed64 1 = 1`, `o_0 = w_0 = 1`, `o_4 = !w_4 = 1`)
it is `1 ⊕ 1 ⊕ 1 = 1 ≠ HI(1) = 0`. (ii) `c.size = 2`: `κ.val < ra.val < rb.val < 2` is impossible,
so (d) closes by `omega`. This is the degenerate size, and it is covered.

**4.4 Lean probe** (`scratch/probe.lean`, `import Minecraft.Slop`, `#check` only, no errors). The
target, s1 and s5 statements elaborate as written. Confirmed names and shapes:
`Finset.card_le_one : s.card ≤ 1 ↔ ∀ a ∈ s, ∀ b ∈ s, a = b`, `Finset.mem_filter`,
`Finset.mem_biUnion`, `Finset.mem_singleton`, `Program.wireSupport_input`, `Program.trace_congr`,
`Program.lines_eval`, `Program.lines_gate_last`, `Program.lines_gate_castSucc`,
`Wire.Renaming.castSucc_apply`, `Line.mapWires_wires`, `Fin.ext`, `lt_or_gt_of_ne`,
`Wire.gate.inj`, `BitVec.getLsbD_ofFnLE/twoPow/allOnes/zero`, `append_val_lt`,
`inputWires_castAdd`, `gf2Dot_xor`, `gf2Dot_unit`, `DecObsProps.lin_indep/not_one_B1_16/low_eq4`.
Also `(4 : Fin 64).val = 4` and `RawBits.toBits o = o` (for `o : u64`) both hold by `rfl`.
A second probe (`scratch/probe2.lean`, `#print` only) confirms the definitions s1 unfolds:
`Program.wireSupport p = p.trace (supportInterpretation σ n) (fun i => {i})`,
`supportInterpretation σ n _ s = Finset.univ.biUnion s`,
`Program.trace p I x = Wire.elim x (p.eval I x)`,
`Line.eval l I xs gs = I l.op (Wire.elim xs gs ∘ l.wires)`, and
`Program.lines_eval : (p.lines g).eval I x (p.eval I x) = p.eval I x g`. So s1(i) and s1(ii)
are definitional unfolding plus one rewrite by `lines_eval`.

**4.5 Why each child is much easier than the target (audit 1B).**

| child | what it does | why it is much smaller |
|---|---|---|
| s1 | 3 generic facts about Cslib `Program` | no Minecraft or `obs` content; (i),(ii) are unfolding plus `lines_eval`, (iii) is one induction |
| s4 | one obs gate with ≤ 1 helper gate | local to one gate; an existing node shared with the parent's glue |
| s5 | one obs gate whose arguments are atoms `o_i`, `w_4`, `b` | at most 3×3 atom pairs per op, each killed by one `DecObsProps` field or the `twoPow k` witness; no multi-gate reasoning |

The target needs both of s4 and s5 together with the ordering, the index pinning and the
`const`-line argument. Each child sees one gate.

## 5. Adversarial Refutation & Falsification Attempts

1. **Is the target true at all?** 4.1 is an exact search over every const/obs-only program with
   ≤ 3 gates on the real observation: no two distinct high bits can be obs-only. Against the
   abstract `DecObsProps` hypothesis, the plan's proof covers it. No counterexample.
2. **`c.size < 3`.** Then `r₂ ≤ 1`, `r₁ = 0`, and s4 still applies (its filter is empty), but its
   conclusion `κ < r₁ = 0` is impossible. In the glue this is the `omega` contradiction in (d).
   `c.size = 0`: `T` contains no gate outputs, and s6 makes every `k ∈ T` a gate output, so
   `T = ∅`. Covered by s6 + s8 without special handling (`r : Fin 0` cannot exist).
3. **Both high outputs at bit 4?** Excluded: `k₁ ≠ k₂` (they are distinct elements of `T`).
   After (c) we know `ka = 4`, so `kb ≥ 5` by (e).
4. **The lower gate is the bit-≥5 one.** s4 applied to the lower gate already forces its bit to
   be 4, so the bit-≥5 output is always the higher gate. The WLOG `key` applies to the order of the
   *gates* (`ra < rb`), not to the order of the bits. Both orders of `r₁, r₂` are handled in s8.
5. **`G_const` gate that is not a `const` line** (e.g. `xor(κ', κ')`). At index 0 this cannot
   happen: (f) shows any line at gate 0 with empty support is a `const` line (its `xor`/`and`
   argument 0 would be an input, which has nonempty support, or an earlier gate, and there is none).
   4.2 confirms this.
6. **A gate argument of gate 2 that is gate 2 itself, or a later gate.** Excluded by s1(iii)
   (`j < rb`).
7. **The `and(w_4, ·)` case in s5.** The witness `twoPow 64 k` has bit 4 clear because `k ≠ 4`.
   The tempting witness `allOnes ^^^ r` has `w_4 = true` and would not work. Covered in the s5
   sketch.
8. **`xor(w_4, w_4)` / `and(w_4, w_4)` as gate 2.** These give the constant 0 / `w_4`. Constant 0
   is killed by E1 with the empty list (or `0#64` vs `allOnes`). `w_4` is killed by the
   `twoPow k` witness. In 4.1 the `W4` column does occur at gate 2, but only as bit 4, which is
   excluded.
9. **Weight budget for `lin_indep` in s5.** Mask weight `≤ 2`, `c1 ≤ 1`, `chi = 1`: total `≤ 4 ≤ 6`.
10. **Unused `h3`.** It is consistent with the plan: the plan derives the `const, obs, obs`
    structure itself. An unused hypothesis does not falsify anything.

No counterexample found.

## 6. Freshness & Anti-Recycling Audit

- First planning pass on this node: 0 proof attempts, 0 decomposition attempts, no §6 retired
  subgoals, no §9 subtree, no own `findings.md` before this pass.
- None of s1, s4, s5 restates the target. Each is a one-gate (or generic) fact.
- **Dependencies on unproved nodes, taken as `[LEMMA]` steps (DAG edges, not citations):**
  `obsGate_cone_output_four` (sibling, processing), needed by s7(c). Its statement is copied
  verbatim from `get_node_report`.
- s1 `program_trace_gate_lines` and s5 `obsGate_after_w4_not_high` are new nodes. Their
  statements are copied verbatim from the parent blueprint, which asked this node's planner to
  propose them with exactly these statements (so s1 merges with the s4 planner's copy if one
  exists).
- The `card57_gf2_gate_cases` node (another branch, unproved) has similar content to s1. It is
  not cited or used. s1 follows the parent's plan of record.

## 7. Open Risks

- **Dependent `Line` destructuring in (f).** `(c.program.lines κ).wires` has type
  `Fin (gf2Sig.Arity (c.program.lines κ).op) → Wire …`. Generalize `c.program.lines κ` (in `hsupp`,
  `hlt` and the goal) before `obtain ⟨op, wires⟩` and `cases op`. After `cases`, the arity reduces
  to `2` by `rfl`, so `wires 0` is accepted (or use `wires ⟨0, by decide⟩`).
- **`omega` with `Fin` values.** Pass `κ.val < ra.val`, `ra.val < rb.val`, `rb.val < c.size`,
  `c.size ≤ 3` as explicit hypotheses (`Fin.lt_def`/`Fin.val_fin_lt` turns `<` on `Fin` into
  `<` on values).
- **`c.outputs 4` vs `c.outputs ka`.** Rewrite with `ka = 4` obtained via
  `Fin.ext (by simp [hka4])` (or `Fin.ext hka4` after `show`). The literal `(4 : Fin 64)` has value
  4 by `rfl` (§4.4).
- **Dependency on s4's exact conclusion.** If the s4 node is refuted or restated, (c) changes.
  4.1 shows s4's conclusion holds for the real observation, so the risk lies only in s4's proof.
- What would falsify the plan: a 3-gate const/obs program with two high obs-only outputs at
  distinct bits. 4.1 rules this out on the real observation by exact search, and s4/s5 rule it out
  in general under `DecObsProps`.
