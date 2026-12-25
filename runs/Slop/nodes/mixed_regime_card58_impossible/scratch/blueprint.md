# Blueprint: mixed_regime_card58_impossible
Revision: 1

## 1. Statement

Let `obs : u64 → u64` satisfy `DecObsProps obs`, let `rs` be a radix list with `digitWidth rs = 58`
(also `rs.prod = 2^58` and `digitBits rs` bijective, **neither of which this plan uses**), and let
`c : Gf2Circuit (64 + digitWidth rs) 64` be a circuit with at most 3 gates (`const`/`xor`/`and`) such that

* `CircuitInverts obs rs c`: for every `w : u64` there is a guess `g` whose circuit output on the
  input wires `(o_0..o_63, u_0..u_57) = (bits of obs w, digitBits rs g)` is exactly `w`;
* `c.outputs` is injective and every output wire has nonempty input support;
* exactly 58 outputs are *guess-only* (`|S_guess c| = 58`);
* and either **regime A**: `S_obs = {0,1,2,3,4}`, `|G_const| = |G_obs| = |G_mix| = |S_mix| = 1`,
  `|G_guess| = 0`; or **regime B**: `S_obs ⊆ {0,1,2,3}` and `|G_mix| ≥ 2`.

Goal: `False`. This is exactly the formal target; no deviation.

Notation used throughout (all definitions are in `Minecraft/Slop.lean`):
`D := digitWidth rs`; an input index `i : Fin (64 + D)` is an *obs input* if `i.val < 64`
(value `o_i(w) := (obs w).getLsbD i`) and a *guess input* if `64 ≤ i.val` (value
`u_j := digitBits rs g j` with `j = i - 64`). Fix the witness `gw w := (hinv w).choose` and write
`V v w := c.program.trace gf2Interp (inputWires rs (obs w) (gw w)) v` for the value of wire `v`,
`w_k := w.getLsbD k`. Test words: `twoPow 64 a`; **B0[:16]** = `BitVec.ofNat 64 r` (`r < 16`, all bits
`≥ 4` are 0); **B1[:16]** = `allOnes 64 ^^^ BitVec.ofNat 64 r` (`r < 16`, all bits `≥ 4` are 1);
**B0hi** = `BitVec.ofNat 64 (16 + r)` (`r < 16`: bit 4 is 1, bits `≥ 5` are 0); **B0** = `ofNat 64 r`
(`r < 32`, bits `≥ 5` are 0); `seed64 r`.

**Calibration.** This is a finite but branching case analysis on 3-gate straight-line programs, at the
level of a hard olympiad combinatorics problem with a computer-certified table behind it
(`DecObsProps`). Comparable in Mathlib terms to nothing packaged; comparable in this project to the
sibling `mixed_regime_card57_impossible`. It breaks into **three kinds of separable claims**:
(i) generic circuit plumbing (gate semantics through `Program.lines`, output-class counting, guess-input
coverage) which is independent of `obs`; (ii) purely semantic "forbidden bit relations" for any
`obs` with `DecObsProps` (no circuits at all); (iii) four configuration lemmas (regime A and three
sub-cases of regime B), each of which is a short local gate analysis ending in one named contradiction.
I therefore expect 9 children plus an elementary combination step. Nine is on the high side, but the
pieces are genuinely independent (they can all be dispatched at once) and over-splitting is the cheap
mistake here.

## 2. Strategy

The witness `gw` turns every circuit wire into a Boolean function of `w`. Outputs give `V(outputs k) = w_k`.
Because `|S_guess| = 58 = D` and outputs are injective, the guess-only outputs that are input wires
**cover** the guess inputs, so (when there is no guess-only gate) every guess input satisfies
`u_j(gw w) = w_m` for some `m ∈ S_guess` (and `m` is never the index of a mixed output). Then look at the
**first mixed gate that is an output** (output index `a`): its two input wires are an obs-side wire and a
guess-side wire, so `w_a = L(w) op G(w)` with `G` a function of the `S_guess`-bits of `w` that vanishes when
those bits vanish. Every such identity is refuted by evaluating at one of the test words: `twoPow 64 a`
kills `and`; B0[:16] kills `xor` against a single obs bit when all involved indices are `≥ 4`; the
remaining relations (indices `< 4` possible, or two obs bits) are GF(2) relations of weight `≤ 6` on the
64 seeds and are killed by `lin_indep`, or are AND-relations killed by `pair_and_not_zero_B0` /
`not_one_B0_hi16` / `not_one_B1_16`. The difficulty is **distributed**: no single step is tagged `[CRUX]`;
the four configuration lemmas s6–s9 are of comparable size and each is a bounded case analysis.

Two simplifications relative to the parent blueprint's `[s6]` sketch (which this plan follows and
completes): (1) bijectivity of `digitBits rs` is **not needed** — in case B2 the dependence of the
guess-only gate on the uncovered guess input is obtained directly from `twoPow 64 k₀` evaluations;
(2) case B3 needs only that gates 0 and 1 are mixed and gate 1 is an output (not that gate 0 is hidden),
and the parent's `m₀ = 4` / `m₀ ≥ 5` split is unnecessary because B0[:16] has bit 4 equal to 0.

## 3. Proof

### Shared conventions for all steps

* `Circuit.eval I x = c.program.trace I x ∘ c.outputs` (unfold `Cslib.Circuits.Circuit.eval`).
* **(V-out)** From `hgw w : BitVec.ofFnLE (c.eval gf2Interp x_w) = w`, take `getLsbD k` of both sides and use
  `BitVec.getLsbD_ofFnLE` (`k < 64`): `V (c.outputs k) w = w.getLsbD k`.
* **(V-in)** `Program.trace_input`, `inputWires_castAdd`, `inputWires_natAdd` (verified by `#check`):
  `V (.input (Fin.castAdd D i)) w = (obs w).getLsbD i` (note `RawBits.toBits = id` on `BitVec 64`) and
  `V (.input (Fin.natAdd 64 j)) w = digitBits rs (gw w) j`. Every `idx : Fin (64 + D)` is one of these two
  forms (`Fin.addCases`, or `Fin.ext` with `idx.val < 64` / `idx.val - 64`).
* **(Supp-in)** `Program.wireSupport_input`: the support of `.input idx` is `{idx}`, so an input wire is
  obs-using iff `idx < 64` and guess-using iff `64 ≤ idx`; never both.
* **(Class)** Every gate `r` lies in exactly one of `G_const, G_obs, G_guess, G_mix` (case on the two
  Props `wireUsesObs c (.gate r)`, `wireUsesGuess c (.gate r)`); similarly outputs and
  `S_obs, S_guess, S_mix`. In particular `S_guess ∩ S_mix = ∅`, `S_obs ∩ S_mix = ∅`,
  `S_obs ∩ S_guess = ∅`.
* **Bit facts** (each a one-liner from `BitVec.getLsbD_ofNat`, `BitVec.getLsbD_xor`,
  `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_twoPow`, `Nat.testBit_lt_two_pow`,
  `Nat.testBit_two_pow_add_eq`, all verified by `#check`; alternatively `revert r; decide` on `Fin 16`):
  - (BF0) `(twoPow 64 a).getLsbD k = decide (a = k)` for `a, k < 64`.
  - (BF1) `r < 16`, `4 ≤ k` ⟹ `(ofNat 64 r).getLsbD k = false` (since `r < 2^k`).
  - (BF2) `r < 16`, `4 ≤ k < 64` ⟹ `(allOnes 64 ^^^ ofNat 64 r).getLsbD k = true`.
  - (BF3) `r < 32`, `5 ≤ k` ⟹ `(ofNat 64 r).getLsbD k = false`.
  - (BF4) `r < 16` ⟹ `(ofNat 64 (16 + r)).getLsbD 4 = true` (`16 + r = 2^4 + r`, `r.testBit 4 = false`).
  - (SF1) `5 ≤ k < 64` ⟹ `(seed64 r).getLsbD k = decide (32 ≤ r.val)` (unfold `seed64`; for `r < 32` use
    BF3, for `r ≥ 32` use `getLsbD_xor`, `getLsbD_allOnes` and `r - 32 < 32 ≤ 2^k`).

Children s6–s9 should take s1, s2, s3 (and s4/s5 where named) as `[LEMMA]` dependencies by copying the
statements below verbatim; this adds DAG edges, not copies.

---

1. [s1] [LEMMA] gf2_program_lines_spec : for every `p : Cslib.Circuits.Program gf2Sig n s` and `r : Fin s`, the value and the support of gate `r` are computed from the widened line `p.lines r`, and that line only reads gates strictly before `r`.

   ```lean
   lemma gf2_program_lines_spec {n s : ℕ} (p : Cslib.Circuits.Program gf2Sig n s) (r : Fin s) :
       (∀ x : Fin n → Bool, p.trace gf2Interp x (.gate r) =
           gf2Interp (p.lines r).op (fun a => p.trace gf2Interp x ((p.lines r).wires a))) ∧
       p.wireSupport (.gate r) =
           Finset.univ.biUnion (fun a => p.wireSupport ((p.lines r).wires a)) ∧
       (∀ (a : Fin (gf2Sig.Arity (p.lines r).op)) (r' : Fin s),
           (p.lines r).wires a = .gate r' → r' < r)
   ```

   *Proof sketch.* (i) `p.trace I x (.gate r) = p.eval I x r` by definition of `Program.trace`
   (`Wire.elim x (p.eval I x)`), and `Program.lines_eval p I x r` says
   `(p.lines r).eval I x (p.eval I x) = p.eval I x r`; `Line.eval l I x gates` unfolds to
   `I l.op (Wire.elim x gates ∘ l.wires)` and `Wire.elim x (p.eval I x) = p.trace I x`. So (i) is
   `(Program.lines_eval p gf2Interp x r).symm` up to definitional unfolding. (ii) is the same with
   `I := supportInterpretation gf2Sig n`, `x := fun i => {i}`, since `Program.wireSupport` is by definition
   that trace and `supportInterpretation _ _ op supports = Finset.univ.biUnion supports`.
   (iii) Induction on `p`. `empty`: `r : Fin 0` is absurd. `gate q line`: split `r` by `Fin.lastCases`.
   For `r = Fin.last g`, `Program.lines_gate_last` gives `lines r = line.mapWires castSucc`, so
   `wires a = (line.wires a).castSucc` (`Wire.Renaming.castSucc_apply`); if this is `.gate r'` then
   `line.wires a = .gate j` and `r' = j.castSucc < Fin.last g`. For `r = r₁.castSucc`,
   `Program.lines_gate_castSucc` gives `wires a = ((q.lines r₁).wires a).castSucc`; if it equals `.gate r'`
   then `(q.lines r₁).wires a = .gate j`, `r' = j.castSucc`, and the IH gives `j < r₁`, hence
   `j.castSucc < r₁.castSucc`. Generic, obs-free, `D`-free.

   *Corollaries used by s6–s9 (ELEM):* if `(p.lines r).op = .const b` the support of gate `r` is `∅`
   (biUnion over `Fin 0`); if the op is `.xor`/`.and`, with `X := wires 0`, `Y := wires 1`:
   `supp(gate r) = supp X ∪ supp Y` and `V(gate r) = V X ^^ V Y` resp. `V X && V Y`. Hence a gate whose
   wire uses obs (or guess) is never `const`, and `wireUsesObs (gate r) ↔ wireUsesObs X ∨ wireUsesObs Y`,
   same for guess. Both binary ops are commutative, so any "WLOG `X` is …" below is the swap `X ↔ Y`.

2. [s2] [LEMMA] wire_class_facts : output-class shapes and the counting identities for any `c : Gf2Circuit (64 + D) 64`.

   ```lean
   lemma wire_class_facts {D : ℕ} (c : Gf2Circuit (64 + D) 64) :
       (∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = .gate r) ∧
       (∀ k ∈ S_guess c, (∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) ∨
           ∃ r ∈ G_guess c, c.outputs k = .gate r) ∧
       (∀ k ∈ S_obs c, (∃ i : Fin 64, c.outputs k = .input (Fin.castAdd D i)) ∨
           ∃ r ∈ G_obs c, c.outputs k = .gate r) ∧
       (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size ∧
       ((∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) →
           (S_obs c).card + (S_guess c).card + (S_mix c).card = 64) ∧
       (Function.Injective c.outputs → ∀ R : Finset (Fin c.size), R ⊆ G_mix c →
           (∀ r ∈ R, ∀ k, c.outputs k ≠ .gate r) →
           (S_mix c).card + R.card ≤ (G_mix c).card)
   ```

   *Proof sketch.* Shapes: case on `c.outputs k`. An `.input idx` wire has support `{idx}` (Supp-in), so it
   is never in `S_mix`; it is in `S_guess` only if `64 ≤ idx` (write `idx = Fin.natAdd 64 ⟨idx - 64, _⟩`)
   and in `S_obs` only if `idx < 64` (`idx = Fin.castAdd D ⟨idx, _⟩`). A `.gate r` output in `S_mix`
   (resp. `S_guess`, `S_obs`) has exactly the defining predicates of `G_mix` (resp. `G_guess`, `G_obs`)
   for `r`. Gate count: the four filters partition `Finset.univ : Finset (Fin c.size)`; apply
   `Finset.card_filter_add_card_filter_not` twice (split on `wireUsesObs`, then on `wireUsesGuess`) and
   `Finset.card_fin`. Output count: same split of `Finset.univ : Finset (Fin 64)` gives four classes
   whose sum is 64; the class `¬obs ∧ ¬guess` is empty because a nonempty support contains some index `i`,
   which is `< 64` or `≥ 64`. Last item: by the first item pick for each `k ∈ S_mix` the gate `ρ k` with
   `c.outputs k = .gate (ρ k)`; `ρ` maps `S_mix` into `G_mix \ R` (an element of `R` is never an output)
   and is injective on `S_mix` because `c.outputs` is injective and `Wire.gate` is injective; so
   `|S_mix| ≤ |G_mix \ R| = |G_mix| - |R|` (`Finset.card_le_card_of_injOn`, `Finset.card_sdiff_of_subset`).
   Special cases used later: `R = ∅` gives `|S_mix| ≤ |G_mix|`; `R = {r₀}` with `r₀` not an output gives
   `|S_mix| + 1 ≤ |G_mix|`.

3. [s3] [LEMMA] guess_inputs_cover : injective outputs that are guess inputs, if there are `D` (resp. `D − 1`) of them, hit every guess input (resp. every guess input but one).

   ```lean
   lemma guess_inputs_cover {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs) (T : Finset (Fin 64))
       (hT : ∀ k ∈ T, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
       (T.card = D → ∀ j : Fin D, ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j)) ∧
       (T.card + 1 = D → ∃ j₀ : Fin D, ∀ j : Fin D, j ≠ j₀ →
           ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))
   ```

   *Proof sketch.* Let `Cov := Finset.univ.filter (fun j : Fin D => ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))`
   and `ι j := Wire.input (Fin.natAdd 64 j)` (injective). By `hT`, `T.image c.outputs ⊆ Cov.image ι`;
   hence `T.card = (T.image c.outputs).card ≤ (Cov.image ι).card ≤ Cov.card`
   (`Finset.card_image_of_injective`, `Finset.card_le_card`, `Finset.card_image_le`). (i) If `T.card = D`
   then `Cov.card ≥ D = Fintype.card (Fin D)`, so `Cov = univ` (`Finset.eq_univ_of_card`, with
   `Cov.card ≤ D`). (ii) If `T.card + 1 = D` then `(univ \ Cov).card = D - Cov.card ≤ 1`
   (`Finset.card_univ_sdiff`). If it is 0, `Cov = univ` and `j₀ := ⟨0, _⟩` (`D ≥ 1`) works; if it is 1,
   `Finset.card_eq_one` gives `univ \ Cov = {j₀}` and every `j ≠ j₀` lies in `Cov`.

4. [s4] [LEMMA] obs_linear_relations : three forbidden linear bit relations for any `obs` with `DecObsProps`.

   ```lean
   lemma obs_linear_relations (obs : u64 → u64) (hobs : DecObsProps obs) :
       (∀ i a m : Fin 64, a ≠ m →
         ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) ∧
       (∀ i j a m : Fin 64, a ≠ m → 4 ≤ a.val → 4 ≤ m.val →
         ¬ ∀ w : u64, ((obs w).getLsbD i.val ^^ (obs w).getLsbD j.val) =
             (w.getLsbD a.val ^^ w.getLsbD m.val)) ∧
       (∀ i : Fin 64, ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD 4)
   ```

   *Proof sketch.* Explicit machinery: for `k < 64` put
   `M k := if k < 5 then twoPow 64 k else 0#64`, `C k := decide (k = 4)`, `H k := decide (5 ≤ k)`.
   **Seed decomposition (SD):** for all `r : Fin 64`, `k < 64`, with `s := seed64 r`,
   `s.getLsbD k = gf2InnerProduct (M k) (obs s) ^^ C k ^^ (H k && decide (32 ≤ r.val))`.
   Proof: `k < 4`: `gf2Dot_unit` gives `(obs s).getLsbD k`, equal to `s.getLsbD k` by `hobs.low_lt4`;
   `k = 4`: `(obs s).getLsbD 4 ^^ true = !(!s.getLsbD 4)` by `hobs.low_eq4`; `k ≥ 5`: `gf2Dot_zero`, and
   SF1. Also `(obs s).getLsbD i = gf2InnerProduct (twoPow 64 i) (obs s)` (`gf2Dot_unit`).
   **Weight:** with `wt x := (univ.filter (fun t : Fin 64 => x.getLsbD t)).card`, `wt (x ^^^ y) ≤ wt x + wt y`
   (filter of xor ⊆ union of filters, `BitVec.getLsbD_xor`), `wt (twoPow 64 t) = 1`, `wt 0 = 0`, so
   `wt (M k) ≤ 1`.
   * (S3) Assume `∀ w, o_i(w) = w_a ^^ w_m`. At `w = seed64 r`, move everything to one side and apply SD and
     `gf2Dot_xor`; with `mask := twoPow 64 i ^^^ M a ^^^ M m`, `c1 := C a ^^ C m`, `chi := H a ^^ H m` we get
     `gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r)) = false` for all `r`
     (Bool identity `(H a && h) ^^ (H m && h) = (H a ^^ H m) && h`). Weight `≤ 3 + 1 + 1 ≤ 6`.
     `hobs.lin_indep` gives `mask = 0`, `C a = C m`, `H a = H m`. If `a, m ≥ 5`: `mask = twoPow 64 i`, whose
     bit `i` is set, contradiction. Otherwise `a, m ≤ 4`; `C a = C m` and `a ≠ m` force `a, m ≤ 3`, so
     `mask = e_i ^^^ e_a ^^^ e_m` (`e_t := twoPow 64 t`). Read one bit: if `i ∉ {a, m}` bit `i` is set; if
     `i = a` then `mask = e_m` (bit `m` set); if `i = m`, bit `a` set. Contradiction in all cases.
   * (S4) Assume `∀ w, o_i ^^ o_j = w_a ^^ w_m`, `a ≠ m`, `a, m ≥ 4`. Same move with
     `mask := e_i ^^^ e_j ^^^ M a ^^^ M m`, weight `≤ 4 + 1 + 1 = 6`. `lin_indep` gives `H a = H m`; since
     `a, m ≥ 4` and `a ≠ m` this forces `a, m ≥ 5` (else one is 4 and the other is `≥ 5`), so
     `M a = M m = 0` and `mask = e_i ^^^ e_j = 0`, i.e. `i = j` (if `i ≠ j`, bit `i` of `mask` is set).
     With `i = j` the hypothesis says `∀ w, false = w_a ^^ w_m`; at `w = twoPow 64 a` (BF0) the right side is
     `true ^^ false`. Contradiction.
   * (S6) Assume `∀ w, o_i(w) = w_4`. At `seed64 r`: `mask := e_i ^^^ e_4`, `c1 := true`, `chi := false`,
     weight `≤ 3`; `lin_indep` gives `c1 = false`. Contradiction.

5. [s5] [LEMMA] obs_and_relation : the AND of two obs bits is never `w_a ^^ w_m` for distinct `a, m ≥ 4`.

   ```lean
   lemma obs_and_relation (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ i j a m : Fin 64, a ≠ m → 4 ≤ a.val → 4 ≤ m.val →
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
             (w.getLsbD a.val ^^ w.getLsbD m.val)
   ```

   *Proof sketch.* If `a, m ≥ 5`: `hobs.pair_and_not_zero_B0 i j` gives `r : Fin 32` with both obs bits
   `true` at `w := ofNat 64 r`; there the right side is `false ^^ false` by BF3. Contradiction. Otherwise
   exactly one of `a, m` is 4 and the other is `≥ 5` (they are distinct and `≥ 4`); `hobs.not_one_B0_hi16 i`
   gives `r : Fin 16` with `o_i = false` at `w := ofNat 64 (16 + r)`, so the left side is `false`, while the
   right side is `true ^^ false` (BF4 for the index 4, BF3 for the other since `16 + r < 32`).
   Contradiction.

6. [s6] [LEMMA] card58_regimeA_impossible : regime A is impossible.

   ```lean
   lemma card58_regimeA_impossible (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
       (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
       (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
       (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
       (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False
   ```

   *Proof.* Setup (V-out, V-in). `G_guess = ∅`, so by s2 every `k ∈ S_guess` has
   `c.outputs k = .input (Fin.natAdd 64 j)`; s3(i) with `T = S_guess` and `hguessD`: **every guess input
   `u_j` satisfies `u_j(gw w) = w_{m}` for some `m ∈ S_guess`** (V-out at `m`, V-in). Since `S_obs = {0..4}`
   and the classes are disjoint, every `m ∈ S_guess` and every `b ∈ S_mix` has `m, b ≥ 5`.
   Let `S_mix = {b}`, `G_mix = {r_mix}`, `G_obs = {r_obs}` (`Finset.card_eq_one`). By s2 `c.outputs b = .gate r`
   with `r ∈ G_mix`, so `r = r_mix` and `V(gate r_mix) w = w_b`.
   *Output 4 is gate `r_obs`:* `4 ∈ S_obs`; by s2 either `c.outputs 4 = .input (castAdd i)`, giving
   `∀ w, o_i(w) = w_4`, refuted by s4 (S6); or `c.outputs 4 = .gate r` with `r ∈ G_obs`, so `r = r_obs` and
   **`V(gate r_obs) w = w_4`**.
   *Shape of `r_mix`:* by s1 it is not `const` (mixed); let `X, Y` be its wires. Each wire is an obs input,
   a guess input, or a gate `r' < r_mix` (s1(iii)); such `r'` is not `r_mix`, hence not in `G_mix`, not in
   `G_guess = ∅`, so it is not guess-using (Class). `r_mix` uses guess, so one wire, WLOG `X`, has a guess
   index in its support; it is therefore a guess input `u_j` with value `w_m`, `m ∈ S_guess`, `m ≠ b`
   (`c.outputs m` is an input, `c.outputs b` is a gate). `r_mix` uses obs and `supp X = {64 + j}`, so `Y`
   uses obs: `Y` is an obs input `o_i`, or a gate `r'` that uses obs and not guess, i.e. `r' ∈ G_obs`,
   i.e. `r' = r_obs`.
   * `and`: `w_b = V Y w && w_m`. At `w = twoPow 64 b`: left `true`, `w_m = false` (BF0, `m ≠ b`). Contradiction.
   * `xor`, `Y = o_i`: `o_i(w) = w_b ^^ w_m` for all `w`; at `w = ofNat 64 r`, `r < 16`, both `w_b`, `w_m`
     are `false` (BF1, `b, m ≥ 5`), so `o_i = false` on all of B0[:16], contradicting `hobs.not_zero_B0_16 i`.
   * `xor`, `Y = gate r_obs`: `w_b = w_4 ^^ w_m`; at `twoPow 64 b` this reads `true = false ^^ false`
     (`b ≠ 4`, `b ≠ m`). Contradiction.

7. [s7] [LEMMA] card58_firstMixedOutput_impossible : in regime B with no guess-only gate, the first mixed gate cannot be an output.

   ```lean
   lemma card58_firstMixedOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
       (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
       (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
       (hcount : (S_obs c).card + (S_mix c).card = 6)
       (hobsSub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)))
       (hsum3 : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card ≤ 3)
       (hGguess : (G_guess c).card = 0) (hGmix2 : 2 ≤ (G_mix c).card)
       (hmixle : (S_mix c).card ≤ (G_mix c).card)
       (r₀ : Fin c.size) (hr₀ : r₀ ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r₀ ≤ r)
       (a : Fin 64) (ha : c.outputs a = .gate r₀) : False
   ```

   *Proof.* Setup and coverage exactly as in s6 (`G_guess = ∅`, s2, s3(i)): every guess input has value `w_m`
   for some `m ∈ S_guess`. `a ∈ S_mix` (its wire is `gate r₀`, mixed), and `V(gate r₀) w = w_a`.
   *Shape:* `r₀` not `const`; wires `X, Y`. A gate wire `r' < r₀` satisfies `r' ∉ G_mix` (else `r₀ ≤ r'` by
   `hmin`) and `r' ∉ G_guess = ∅`, so it is not guess-using. As in s6: WLOG `X = u_j` with value `w_m`,
   `m ∈ S_guess`, `m ≠ a`; and `Y` is an obs input `o_i` or a gate `r' < r₀` with `r' ∈ G_obs`.
   * `and`: `w_a = V Y && w_m`; `twoPow 64 a` gives `true = _ && false`. Contradiction.
   * `xor`, `Y = o_i`: `∀ w, o_i(w) = w_a ^^ w_m` with `a ≠ m`: refuted by s4 (S3). (Here `a, m` may be `< 4`
     because `S_obs` may be smaller than `{0..3}`; S3 has no position restriction.)
   * `xor`, `Y = gate r'`, `r' ∈ G_obs`: then `|G_obs| ≥ 1`, and with `hGmix2`, `hsum3`:
     `|G_obs| = 1`, `|G_mix| = 2`, `|G_const| = 0`. By `hmixle` `|S_mix| ≤ 2`, so by `hcount` `|S_obs| ≥ 4`; with
     `hobsSub`, `S_obs = {0,1,2,3}` (`Finset.eq_of_subset_of_card_le`). Hence `a ≥ 4` and `m ≥ 4`.
     Shape of `r'`: not `const` (uses obs). A gate wire `r'' < r'` of `r'` would satisfy `r'' < r₀`, so
     `r'' ∉ G_mix`, and `r'' ∉ G_guess ∪ G_const` (both empty), so `r'' ∈ G_obs = {r'}`, contradicting
     `r'' < r'`. So both wires of `r'` are inputs; `r'` does not use guess, so both are obs inputs
     `o_p, o_q`, and `V(gate r') w = o_p(w) op' o_q(w)`. The relation is
     `o_p op' o_q = w_a ^^ w_m` with `a ≠ m`, `a, m ≥ 4`: if `op' = xor`, refuted by s4 (S4); if
     `op' = and`, refuted by s5.

8. [s8] [LEMMA] card58_oneGuessGate_impossible : in regime B with one guess-only gate, contradiction.

   ```lean
   lemma card58_oneGuessGate_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
       (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
       (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
       (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
       (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
       (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
       (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False
   ```

   *Proof.* Setup. Every gate is in `G_guess = {γ}` or `G_mix` (Class, the other two classes empty).
   Every `k ∈ S_guess` and every `k ∈ S_mix` satisfies `k ≥ 4` (disjoint from `S_obs = {0..3}`).
   Define `Z(w) :⇔ ∀ k ∈ S_guess c, w.getLsbD k = false`.

   **Step Z (vanishing of guess-only wires).** For every `w` with `Z(w)`: `u_j(gw w) = false` for every `j`,
   and `V(gate γ) w = false`.
   *Shape of γ:* not `const` (uses guess). A gate wire `r'' < γ` of γ is in `G_mix` (it is not γ), hence
   uses obs, and then γ would use obs (support of γ ⊇ support of the wire, s1(ii)), contradicting
   `γ ∈ G_guess`. So both wires are inputs, and since γ does not use obs, both are guess inputs `u_p, u_q`:
   `V(gate γ) w = u_p op_γ u_q` (abbreviating `u_t := u_t(gw w)`).
   *Case γ is not an output:* then no `k ∈ S_guess` has `c.outputs k = .gate γ`, so by s2 all of
   `S_guess` are guess inputs; s3(i) with `T = S_guess`: every `u_j = w_{m(j)}`, `m(j) ∈ S_guess`.
   Under `Z(w)` all `u_j` are `false`, and `V(gate γ) = false op_γ false = false`.
   *Case γ is an output:* `c.outputs k₀ = .gate γ`. Then `k₀ ∈ S_guess` (γ is guess-only),
   `V(gate γ) w = w_{k₀}`. Let `T := (S_guess c).erase k₀`; every `k ∈ T` is a guess-input output (by s2,
   the alternative `c.outputs k = .gate γ = c.outputs k₀` forces `k = k₀`), and `T.card + 1 = D`
   (`Finset.card_erase_of_mem`, `hguessD`). s3(ii) gives `j₀` with: for every `j ≠ j₀` there is
   `m(j) ∈ T` (so `m(j) ∈ S_guess`, `m(j) ≠ k₀`) with `u_j = w_{m(j)}`. Under `Z(w)`: `V(gate γ) = w_{k₀} = false`
   and `u_j = false` for `j ≠ j₀`. For `u_{j₀}` split on `op_γ` and on whether `p, q` equal `j₀`; the
   refutations evaluate at `w = twoPow 64 k₀`, where `w_{k₀} = true` and every `u_j = w_{m(j)} = false` for
   `j ≠ j₀` (BF0, `m(j) ≠ k₀`):
   - `and`, `p ≠ j₀`, `q ≠ j₀`: `true = false && false`. Contradiction.
   - `and`, exactly one of `p, q` is `j₀`: `true = u_{j₀} && false`. Contradiction.
   - `and`, `p = q = j₀`: `V(gate γ) = u_{j₀} && u_{j₀} = u_{j₀}`, so `u_{j₀} = w_{k₀}`, `false` under `Z`. ✓
   - `xor`, `p = q`: `V(gate γ) = false` identically; at `twoPow 64 k₀`: `true = false`. Contradiction.
   - `xor`, `p ≠ q`, both `≠ j₀`: `true = false ^^ false`. Contradiction.
   - `xor`, exactly one (say `p`) is `j₀`, `q ≠ j₀`: `w_{k₀} = u_{j₀} ^^ w_{m(q)}`, so
     `u_{j₀} = w_{k₀} ^^ w_{m(q)}`, `false` under `Z`. ✓

   **Main step.** Let `r₀ := (G_mix c).min'` (nonempty). By `hhit`, `c.outputs a = .gate r₀` for some `a`;
   `a ∈ S_mix`, so `a ≥ 4`, `a ∉ S_guess`, and `V(gate r₀) w = w_a`. Shape: not `const`; a gate wire
   `r' < r₀` is not in `G_mix` (minimality, `Finset.min'_le`), hence `r' = γ`. Guess inputs and `gate γ`
   do not use obs, so the obs index of `r₀` comes from an obs input: WLOG `X = o_i`. Then `supp X = {i}`
   with `i < 64`, so the guess index comes from `Y`, which is a guess input or `gate γ`; in both cases
   Step Z applies to `V Y`.
   * `and`: `w = twoPow 64 a` satisfies `Z` (every `k ∈ S_guess` differs from `a`; BF0), so `V Y = false`,
     and `true = w_a = o_i && false`. Contradiction.
   * `xor`: for `w = ofNat 64 r`, `r < 16`: `Z(w)` holds (every `k ∈ S_guess` is `≥ 4`; BF1), so `V Y = false`,
     and `w_a = false` (BF1, `a ≥ 4`). Hence `o_i(w) = w_a ^^ V Y = false` on all of B0[:16], contradicting
     `hobs.not_zero_B0_16 i`.

9. [s9] [LEMMA] card58_secondGateOutput_impossible : if gates 0 and 1 are mixed, gate 1 is an output and there is no guess-only gate, contradiction.

   ```lean
   lemma card58_secondGateOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
       (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
       (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
       (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
       (hGguess : (G_guess c).card = 0)
       (r₀ r₁ : Fin c.size) (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1)
       (hr₀mix : r₀ ∈ G_mix c) (hr₁mix : r₁ ∈ G_mix c)
       (a : Fin 64) (ha : c.outputs a = .gate r₁) : False
   ```

   *Proof.* Setup and coverage as in s6: every guess input `u_j` has value `w_m` with `m ∈ S_guess`; all
   such `m` are `≥ 4`; `a ∈ S_mix`, so `a ≥ 4`, and `m ≠ a` for every such `m`. `V(gate r₁) w = w_a`.
   *Gate 0:* by s1(iii) its wires reference no gate (`r' < r₀` impossible as `r₀.val = 0`), so both are
   inputs; it is mixed, so (Supp-in) one is an obs input and the other a guess input: WLOG
   `V(gate r₀) w = o_{i₀}(w) op₀ w_{m₀}` with `m₀ ≥ 4`, `m₀ ≠ a`. Write `γ0 := V(gate r₀)`.
   *Gate 1:* not `const`; each wire is an input or `gate r'` with `r' < r₁`, i.e. `r' = r₀`.
   * (a) Both wires inputs: mixed, so WLOG `w_a = o_i op w_m` (`m ≥ 4`, `m ≠ a`). `and`: `twoPow 64 a` gives
     `true = _ && false`. `xor`: on B0[:16], `o_i = w_a ^^ w_m = false ^^ false` (BF1), contradicting
     `not_zero_B0_16 i`.
   * (b) Both wires `gate r₀`: `xor` gives `w_a = γ0 ^^ γ0 = false`, refuted at `twoPow 64 a`; `and` gives
     `w_a = γ0 = o_{i₀} op₀ w_{m₀}`, refuted exactly as in (a).
   * (c) One wire `gate r₀` and the other (WLOG by commutativity) an input `Z`:
     - `Z = u_{j₁}` (value `w_{m₁}`, `m₁ ≥ 4`, `m₁ ≠ a`):
       `op₁ = and`: at `twoPow 64 a`, `w_{m₁} = false`, so `true = γ0 && false`. Contradiction.
       `op₁ = xor`, `op₀ = and`: at `twoPow 64 a`, `γ0 = o_{i₀} && false = false` and `w_{m₁} = false`, so
       `true = false`. Contradiction.
       `op₁ = xor`, `op₀ = xor`: `o_{i₀} = w_a ^^ w_{m₀} ^^ w_{m₁}`, which is `false` on B0[:16] (BF1),
       contradicting `not_zero_B0_16 i₀`.
     - `Z = o_{i₁}`:
       `op₁ = and`: on B1[:16], `w_a = true` (BF2, `a ≥ 4`), so `o_{i₁} = true` on all of B1[:16],
       contradicting `hobs.not_one_B1_16 i₁`.
       `op₁ = xor`, `op₀ = and`: on B0[:16], `w_{m₀} = false` so `γ0 = false`, and `w_a = false`, so
       `o_{i₁} = false` on B0[:16], contradicting `not_zero_B0_16 i₁`.
       `op₁ = xor`, `op₀ = xor`: `w_a = o_{i₀} ^^ w_{m₀} ^^ o_{i₁}`, i.e.
       `o_{i₀} ^^ o_{i₁} = w_a ^^ w_{m₀}` with `a ≠ m₀`, `a, m₀ ≥ 4`: refuted by s4 (S4).

10. [s10] [ELEM] Combine s2 and s6–s9 to close the target.

    *Proof.* From s2 (`wire_class_facts c`): `hsum : |G_const| + |G_obs| + |G_guess| + |G_mix| = c.size ≤ 3`
    (with `hsize`); `|S_obs| + |S_guess| + |S_mix| = 64` (with `hnonconst`), hence with `hguess`
    **`hcount : |S_obs| + |S_mix| = 6`**; `hguessD : (S_guess c).card = digitWidth rs` from `hguess`, `hw`.
    Let `cnt R` denote the last item of s2 for a finset `R`. `rcases hreg`:
    * **Regime A** `⟨hobsSet, -, hGobs, hGguess, hGmix, hSmix⟩`: apply s6.
    * **Regime B** `⟨hobsSub, hGmix2⟩`: `|S_obs| ≤ 4` (`Finset.card_le_card hobsSub`, `card {0,1,2,3} = 4` by
      `decide`).
      - If `(G_guess c).card ≠ 0`: by `hsum`, `hGmix2`, omega gives `|G_guess| = 1`, `|G_mix| = 2`,
        `|G_const| = |G_obs| = 0`. `cnt ∅`: `|S_mix| ≤ 2`, so `|S_obs| = 4` and `S_obs = {0,1,2,3}`
        (`Finset.eq_of_subset_of_card_le`), `|S_mix| = 2`. `hhit`: if some `r ∈ G_mix` were not an output,
        `cnt {r}` gives `|S_mix| + 1 ≤ 2`, contradiction. Apply s8.
      - If `(G_guess c).card = 0`: `G_mix` is nonempty; `r₀ := (G_mix c).min' _`, `hr₀ := Finset.min'_mem`,
        `hmin := fun r hr => Finset.min'_le _ r hr`. `by_cases ∃ a, c.outputs a = .gate r₀`.
        · Yes: apply s7 (`hsum3` from `hsum`, `hsize`; `hmixle := cnt ∅`).
        · No: `cnt {r₀}`: `|S_mix| + 1 ≤ |G_mix| ≤ 3`; with `hcount` and `|S_obs| ≤ 4`, omega gives
          `|G_mix| = 3`, `|S_mix| = 2`, `|S_obs| = 4`, `|G_const| = |G_obs| = 0`, `c.size = 3`. Then
          `S_obs = {0,1,2,3}` as above, and `G_mix = univ` (`Finset.eq_univ_of_card`, `Fintype.card_fin`).
          `r₀.val = 0`: `z := ⟨0, _⟩ ∈ G_mix`, so `r₀ ≤ z`. Let `r₁ := ⟨1, _⟩ ∈ G_mix`. If `r₁` were not an
          output, `cnt {r₀, r₁}` (`r₀ ≠ r₁`, both not outputs) gives `2 + 2 ≤ 3`, contradiction; so
          `c.outputs a = .gate r₁` for some `a`. Apply s9 (with `hr₀mix := hr₀`, `hr₁mix`).

    All arithmetic is `omega` on the named cardinalities.

## 4. Supporting Evidence & Positive Test Cases

Script: `scratch/check_relations.py` (output reproduced verbatim).

```
S3: tuples=258048, bad=0, max weight=4
S6: tuples=64, bad=0
S4: bad=0, zero triples (all with i==j)=219008, max weight=5
SF1=True BF1=True BF2=True BF3=True BF4=True
seed64 bit decomposition holds on table: True
S3 real: surviving relations=0
S6 real: surviving relations=0
S4 real: surviving=219008;  S5 real: surviving=0
not_zero_B0_16=True not_one_B1_16=True not_one_B0_hi16=True pair_and_not_zero_B0=True low bits=True
```

Interpretation:
* **Symbolic check of the s4 reduction (abstract `obs`).** For every `(i, a, m)` with `a ≠ m` (258 048
  tuples) the triple `(mask, c1, chi) = (e_i ⊕ M a ⊕ M m, C a ⊕ C m, H a ⊕ H m)` is nonzero and has weight
  `≤ 4 ≤ 6`, so `lin_indep` always applies (S3). For S6 all 64 triples are nonzero with weight `≤ 3`. For S4
  (`a ≠ m`, `a, m ≥ 4`, all `i, j`) the weight is `≤ 5 ≤ 6` and the triple is zero **only** when `i = j`
  (219 008 = 59·58·64 tuples, all with `a, m ≥ 5`), exactly the case the s4 sketch hands to `twoPow 64 a`.
* **Real-table check (concrete `obs = decorationObs 1 0`).** On the 64 seeds, no relation of type S3, S5, S6
  survives; the only surviving S4-type relations are exactly the 219 008 `i = j` ones
  `0 = w_a ⊕ w_m` (`a, m ≥ 5`), which hold on every seed because bits `≥ 5` of a seed are all equal — and
  these are refuted off the seeds by `twoPow 64 a`, as planned. So the two forms of the argument agree.
* **The seed decomposition (SD)** `s_k = ⟨M k, obs s⟩ ⊕ C k ⊕ (H k ∧ [32 ≤ r])` holds for all 64×64 `(r, k)`
  on the real table, and the bit facts SF1, BF1–BF4 hold exhaustively.
* **DecObsProps fields used by s5–s9** (`not_zero_B0_16`, `not_one_B1_16`, `not_one_B0_hi16`,
  `pair_and_not_zero_B0`, `low_lt4`, `low_eq4`) hold on the real table (independent re-check of the
  parent's certificate).
* **Small worked instances.** (s3) `D = 3`, `T = {k₁, k₂}` with outputs `u_0, u_2`: `T.card + 1 = 3`, `Cov = {0, 2}`,
  `j₀ = 1`. (s2, last item) `|G_mix| = 3`, gate 0 not an output, `|S_mix| = 2`: `R = {r₀}` gives `2 + 1 ≤ 3` ✓;
  `R = {r₀, r₁}` would need `2 + 2 ≤ 3` ✗, which is how s10 shows gate 1 is an output.
  (s8, Step Z) `γ = u_{j₀} ^^ u_q`, output `k₀`, `u_q = w_{m}`: then `u_{j₀} = w_{k₀} ^^ w_m`; at `w = 0`
  (which satisfies `Z`) this is `false` ✓; at `twoPow 64 k₀` it is `true`, consistent with `Z` failing there.

**Why each child is massively easier than the target.** s1 and s3 are generic facts about programs and
injections (no `obs`, no case analysis; one induction resp. one cardinality argument). s2 is bookkeeping
over two Boolean predicates. s4/s5 are circuit-free statements about one `obs`, each closed by a single
`DecObsProps` field after a fixed algebraic rewrite. Each of s6–s9 treats **one** configuration with all
counts fixed as hypotheses and reaches a contradiction after at most two gate inspections and at most six
leaf cases, each leaf being one evaluation at a named test word or one call of s4/s5. The target itself
has to discover which configuration it is in (s10) and then do all four.

## 5. Adversarial Refutation & Falsification Attempts

1. **Exhaustiveness of the regime-B split (s10).** Possible `(|G_const|, |G_obs|, |G_guess|, |G_mix|)` with
   `|G_mix| ≥ 2`, sum `≤ 3`: `(0,0,0,2), (1,0,0,2), (0,1,0,2), (0,0,1,2), (0,0,0,3)`. `(0,0,1,2)` → s8. With
   `|G_guess| = 0`: the first mixed gate is either an output (→ s7, covers `(0,0,0,2)`, `(1,0,0,2)`,
   `(0,1,0,2)` where both mixed gates are outputs, `(0,0,0,3)` with `|S_mix| = 3`, and `(0,0,0,3)` with
   `|S_mix| = 2` and gate 0 an output) or not (→ forced `(0,0,0,3)`, `|S_mix| = 2`, gate 0 hidden, gate 1
   an output → s9). No configuration falls through.
2. **Semantically degenerate gates.** `o_i ^^ o_i` (G_obs gate of value 0) in s7: covered, since `p = q` is
   allowed in s4 (S4 with `i = j` is refuted by `twoPow 64 a`) and in s5 (`o_i && o_i = o_i`; the s5 proof
   never assumes `i ≠ j`; `pair_and_not_zero_B0 i i` and `not_one_B0_hi16 i` still apply). `u_p ^^ u_p` as
   the guess gate in s8: value `false`, which satisfies Step Z trivially in the non-output case and is
   refuted at `twoPow 64 k₀` in the output case. `γ0 ^^ γ0`, `γ0 && γ0` in s9: case (b).
3. **Small indices in s7.** If `|S_obs| = 3` then `|S_mix| = 3`, `|G_mix| = 3`, `|G_obs| = 0`; then `Y` must be
   an obs input and `a, m` can be in `{0,1,2,3}`. Probe: `o_0 = w_1 ^^ w_2`? S3 handles it via
   `mask = e_0 ⊕ e_1 ⊕ e_2` (weight 3, nonzero). Probe: `i = a < 4`: `o_a = w_a ^^ w_m` reduces to
   `w_m = 0`; S3's `mask = e_m` (or `M m = 0` with `chi = 1` if `m ≥ 5`) is nonzero. The one genuinely
   dangerous pattern, `(o_0 ^^ o_1) ^^ u_j = w_0` with `u_j = w_1` (a valid identity when `a, m < 4`!),
   needs a `G_obs` gate, which forces `S_obs = {0,1,2,3}` and hence `a, m ≥ 4` — this is why s7 derives
   `S_obs = {0..3}` before invoking S4/S5, and why S4/S5 carry the hypotheses `4 ≤ a, 4 ≤ m`.
4. **Is S4 false without `4 ≤ a, m`?** Yes: `o_0 ^^ o_1 = w_0 ^^ w_1` holds for every `w` by `low_lt4`. The
   hypotheses are therefore necessary and are present in the statement and at every call site (s7: after
   deriving `S_obs = {0..3}`; s9: `a, m₀ ≥ 4` from `hobsSet`).
5. **Is S5 false without `a ≠ m`?** For `a = m`, the right side is constantly `false` and the claim would
   need `o_i && o_j ≠ 0` somewhere — true by `pair_and_not_zero_B0`, but the proof's case split uses
   `a ≠ m`; the hypothesis is kept and is always available (`m ∈ S_guess`, `a ∈ S_mix`).
6. **Regime A, output 4 as an obs input.** If `c.outputs 4 = .input i` with `i < 64` then `o_i = w_4`; S6
   refutes it (for `i = 4`, `o_4 = !w_4`, mask `0` but `c1 = true`). So the identification
   `V(gate r_obs) = w_4` is sound.
7. **Bijectivity of `digitBits rs` dropped.** Checked that no step uses it: coverage (s3) uses only
   injectivity of outputs and `|S_guess| = D`; s8 recovers the needed dependence on the uncovered guess
   input from `twoPow 64 k₀`. The unused hypotheses `hrs`, `hbij`, `hsize` (beyond `hsum`) are harmless.
8. **B0[:16] vs bit 4.** Every B0[:16] argument needs all involved `w`-indices `≥ 4` (BF1 needs `4 ≤ k`). Checked
   at each use: s6 (`b, m ≥ 5`), s8 (`a ≥ 4`, `S_guess ⊆ {4..}`), s9 (`a, m, m₀, m₁ ≥ 4`). In s7 with possibly
   small indices B0[:16] is **not** used (S3 instead).
9. **Order of wires / commutativity.** `gf2Interp .xor x = x 0 ^^ x 1`, `.and = x 0 && x 1`: both commutative,
   so every "WLOG X is …" is a swap of the two wires; the formalizer should prove each gate analysis as a
   local lemma over an ordered pair `(X, Y)` and call it twice.
10. **`D = 0` edge in s3(ii).** `T.card + 1 = D` forces `D ≥ 1`, so `⟨0, _⟩ : Fin D` exists when needed.

No counterexample found; every leaf of the case tree ends in an explicit contradiction.

## 6. Freshness & Anti-Recycling Audit

* Revision 1 of this node; §5/§6 of the briefing list no prior attempts and no retired decompositions, and
  the node has no `findings.md` yet. Nothing is recycled.
* No step cites an unproved node. Proved nodes in scope (`concreteUFast_to_gf2Fast`,
  `digitBits_pow_two_bijective`, `digitBits_allOnes_forcing`) are not needed.
* The siblings `obsOnly_gate_bounds` and `mixed_regime_card57_impossible` (in progress) will likely need
  facts like s1–s3; their planners may take s1/s2/s3 as `[LEMMA]` dependencies by copying the statements.
  This plan does not depend on them.
* All `[CITE]`-style library names used in sketches were confirmed by `#check` in
  `scratch/probe.lean`: `Program.lines_eval`, `Program.lines_gate_last`, `Program.lines_gate_castSucc`,
  `Program.wireSupport_input`, `Program.trace_input`, `supportInterpretation`, `inputWires_castAdd`,
  `inputWires_natAdd`, `gf2Dot_xor`, `gf2Dot_unit`, `gf2Dot_zero`, `BitVec.getLsbD_ofNat`,
  `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_twoPow`, `BitVec.getLsbD_ofFnLE`,
  `Nat.testBit_lt_two_pow`, `Nat.testBit_two_pow_add_eq`, `Finset.eq_univ_of_card`, `Finset.card_eq_one`,
  `Finset.eq_of_subset_of_card_le`, `Finset.card_le_card_of_injOn`, `Finset.card_image_of_injective`,
  `Finset.card_sdiff_of_subset`, `Finset.card_univ_diff` (deprecated alias of `Finset.card_univ_sdiff`),
  `Finset.card_erase_of_mem`, `Finset.mem_biUnion`, `Finset.min'_le`, `Finset.min'_mem`,
  `Finset.card_filter_add_card_filter_not`, `Fin.addCases`, `Wire.input.inj`.

## 7. Open Risks

* **s1(iii) dependent types.** `a : Fin (gf2Sig.Arity (p.lines r).op)` changes type when `lines r` is
  rewritten by `lines_gate_last`/`lines_gate_castSucc`; the `mapWires` op is definitionally the old op, so
  `simp only [Line.mapWires_op]`/`show` should align it. If this is painful, state (iii) as
  `∀ r', (∃ a, (p.lines r).wires a = .gate r') → r' < r`.
* **Destructuring a line.** In s6–s9 the formalizer must case on `(c.program.lines r).op` while the wires'
  domain depends on it; recommended: `generalize hl : c.program.lines r = l` after recording the s1 facts
  about `l`, then `obtain ⟨op, wires⟩ := l; cases op`.
* **s8 Step Z bookkeeping** is the longest leaf set (six `op_γ`/`p, q` sub-cases); all are one evaluation at
  `twoPow 64 k₀`. If the formalizer finds it long, it can be split off as its own lemma with the hypotheses
  "γ's wires are guess inputs `p, q`; outputs `k₀ ↦ gate γ`; every `j ≠ j₀` covered by `m(j) ≠ k₀`".
* **`decide` cost** for `card {0,1,2,3} = 4` in `Finset (Fin 64)` and for BF facts over `Fin 16` is tiny;
  no `native_decide` is needed anywhere.
