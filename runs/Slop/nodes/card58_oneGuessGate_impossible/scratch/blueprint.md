# Blueprint: card58_oneGuessGate_impossible
Revision: 1

## 1. Statement

Let `obs : u64 → u64` satisfy `DecObsProps obs`, let `rs : List ℕ`, `D := digitWidth rs`, and let
`c : Gf2Circuit (64 + D) 64` be a GF(2) straight-line circuit (gates `const` / `xor` / `and`) with
`CircuitInverts obs rs c`: for every `w : u64` some guess `g : Fin rs.prod` makes the 64 circuit
outputs, on input wires `(o_0..o_63, u_0..u_{D-1}) = (bits of obs w, digitBits rs g)`, spell out `w`.
Assume further: `c.outputs` injective; `|S_guess c| = D`; `S_obs c = {0,1,2,3}`;
`|G_const| = |G_obs| = 0`, `|G_guess| = 1`, `|G_mix| = 2`; every mixed gate is an output.
Goal: `False`. This is exactly the formal target; no deviation. (`D` is **not** fixed to 58 here and the
plan never needs it.)

Notation. Fix a witness function `gw : u64 → Fin rs.prod` with
`hgw w : BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w` (`choose` on `hinv`).
`x_w := inputWires rs (obs w) (gw w)`, `V v w := c.program.trace gf2Interp x_w v` (value of wire `v`),
`w_k := w.getLsbD k`, `o_i(w) := (obs w).getLsbD i`, `U w j := digitBits rs (gw w) j`.
`Z(w) :⇔ ∀ k ∈ S_guess c, w_k = false` ("all guess-only output bits of `w` vanish").

**Calibration.** This is one configuration of the parent's case tree (parent blueprint step `[s8]`,
`nodes/mixed_regime_card58_impossible/scratch/blueprint.md`): a bounded local analysis of two gates of a
3-gate circuit plus one Boolean case table, at the level of a medium olympiad case-bash. It is easier than
the parent (no configuration discovery) and comparable to the siblings `card58_firstMixedOutput_impossible`
/ `card58_secondGateOutput_impossible`. It separates into five genuinely independent claims (a generic gate
shape lemma that already exists as a node, a generic counting lemma, a semantics bookkeeping lemma, a guess-
gate shape lemma, a pure Boolean case table) plus two assembly lemmas (Step Z and the main step) and an
elementary final combination.

## 2. Strategy

Every wire becomes a Boolean function of `w` through the witness `gw`. **Step Z**: under `Z(w)` every
guess input and the unique guess-only gate `γ` evaluate to `false` — because, by injectivity and
`|S_guess| = D`, the guess-only outputs that are guess inputs cover all guess inputs (all but at most one,
`j₀`, when `γ` itself is an output), and the uncovered one is pinned down by the output identity
`w_{k₀} = u_p op u_q` of `γ` (a Boolean case table refuted or solved at `twoPow 64 k₀`). **Main step**:
the first mixed gate `r₀` is an output `a ≥ 4`, and its wires are an obs input `o_i` and a guess-side wire
`Y` (guess input or `γ`) with `V Y = 0` under `Z`. `and` dies at `w = twoPow 64 a`; `xor` forces
`o_i ≡ 0` on `B0[:16] = {ofNat 64 r | r < 16}`, contradicting `hobs.not_zero_B0_16 i`.
The crux is Step Z (`[s6]`); its only non-bookkeeping content is the Boolean table `[s5]`, split off.
Source: this follows and completes the parent blueprint's `[s8]` sketch (same mechanism), restructured so
that every piece has a self-contained statement.

## 3. Proof

### Shared conventions
* `c.eval gf2Interp x k` is definitionally `c.program.trace gf2Interp x (c.outputs k)` (checked by an `rfl`
  probe). `RawBits.toBits (x : u64) = x` definitionally (checked by an `rfl` probe).
* `Cslib.Circuits.Program.wireSupport_input : p.wireSupport (.input i) = {i}`;
  `Cslib.Circuits.Program.trace_input : p.trace I x (.input i) = x i`;
  `inputWires_castAdd : inputWires rs o g (Fin.castAdd (digitWidth rs) i) = (RawBits.toBits o).getLsbD i`;
  `inputWires_natAdd : inputWires rs o g (Fin.natAdd w j) = digitBits rs g j` (all verified by `#check`).
* **Index split.** Every `idx : Fin (64 + D)` is `Fin.castAdd D ⟨idx, h⟩` if `idx.val < 64` and
  `Fin.natAdd 64 ⟨idx - 64, _⟩` if `64 ≤ idx.val` (`Fin.ext` + `omega`, or `Fin.addCases`).
* **Class split.** `wireUsesObs` / `wireUsesGuess` are `abbrev`s (unfold with `simp only [wireUsesObs,
  wireUsesGuess]` before rewriting supports). Each gate `r` lies in `G_const`, `G_obs`, `G_guess` or
  `G_mix` according to the two Props `wireUsesObs c (.gate r)`, `wireUsesGuess c (.gate r)`
  (`Finset.mem_filter`, `Finset.mem_univ`); likewise outputs and `S_obs`/`S_guess`/`S_mix`. With
  `G_const = G_obs = ∅` (`Finset.card_eq_zero`): **a gate not using obs is in `G_guess`, a gate using obs
  and guess is in `G_mix`, and every gate uses obs or guess.**
* **Bit facts.** (BF0) for `a k : Fin 64`: `(BitVec.twoPow 64 a).getLsbD k = decide (a = k)`
  (`BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`). (BF1) for
  `r < 16` and `4 ≤ k`: `(BitVec.ofNat 64 r).getLsbD k = false` (`BitVec.getLsbD_ofNat`, then
  `Nat.testBit_lt_two_pow` with `r < 16 = 2^4 ≤ 2^k`, `Nat.pow_le_pow_right`).
* **Small-index facts.** If `k ∉ {0,1,2,3} : Finset (Fin 64)` then `4 ≤ k.val` (`simp [Fin.ext_iff]` +
  `omega`). Every `k ∈ S_guess` has `¬wireUsesObs (outputs k)`, hence `k ∉ S_obs = {0,1,2,3}`, hence
  `4 ≤ k.val`. Every `k ∈ S_mix` has `wireUsesGuess (outputs k)`, hence `k ∉ S_obs`, `4 ≤ k.val`, and
  `k ∉ S_guess`.

---

1. [s1] [LEMMA] card57_gf2_gate_cases : every gate of a GF(2) program is either a constant with empty support, or a binary `xor`/`and` of two earlier wires whose supports union to its support.

   Dependency on the existing (unproved) node `card57_gf2_gate_cases` of the sibling branch
   `mixed_regime_card57_impossible`; statement copied verbatim from `get_node_report` (this adds a DAG edge,
   not a copy):
   ```lean
   theorem card57_gf2_gate_cases {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) :
       (p.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
         ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
       ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n g),
         (∀ k : Fin g, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
         (∀ k : Fin g, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
         p.wireSupport (Cslib.Circuits.Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
         ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
           (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
            else (p.trace gf2Interp x v && p.trace gf2Interp x v'))
   ```
   *Proof sketch (for completeness; owned by that node).* `Program.lines_eval` gives
   `(p.lines r).eval I x (p.eval I x) = p.eval I x r`; unfold `Line.eval` and case on `(p.lines r).op`
   (`const b` / `xor` / `and`). Support is the same trace for `supportInterpretation` (biUnion over the
   arity: `∅` for `const`, `S0 ∪ S1` for binary). Wires reference only earlier gates by induction on `p`
   using `lines_gate_last` / `lines_gate_castSucc`.

2. [s2] [LEMMA] card58_wire_values : for an inversion witness `gw`, outputs carry the bits of `w`, obs inputs carry the bits of `obs w`, guess inputs carry `digitBits rs (gw w)`.

   ```lean
   theorem card58_wire_values (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
       (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w) :
       (∀ (w : u64) (k : Fin 64),
         c.program.trace gf2Interp (inputWires rs (obs w) (gw w)) (c.outputs k) = w.getLsbD k.val) ∧
       (∀ (w : u64) (i : Fin 64),
         c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
           (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val) ∧
       (∀ (w : u64) (j : Fin (digitWidth rs)),
         c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
           (Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) = digitBits rs (gw w) j)
   ```
   *Proof.* (i) Apply `congrArg (fun bv => bv.getLsbD k.val)` to `hgw w`; the left side is
   `if h : k.val < 64 then c.eval gf2Interp x_w ⟨k, h⟩ else false` (`BitVec.getLsbD_ofFnLE`), which is
   `c.eval gf2Interp x_w k` (`k.isLt`, `dif_pos`), definitionally `trace x_w (c.outputs k)`
   (unfold `Cslib.Circuits.Circuit.eval`, `Function.comp_apply` — exactly the `simp only` set used in the
   root integration code). (ii) `Program.trace_input` then `inputWires_castAdd`; `RawBits.toBits` on `u64`
   is the identity (`rfl`). (iii) `Program.trace_input` then `inputWires_natAdd`.
   *Why separate:* used by s6 and s7; it is pure unfolding, no case analysis.

3. [s3] [LEMMA] guess_inputs_cover : injective outputs that are guess inputs, if there are `D` (resp. `D − 1`) of them, hit every guess input (resp. every guess input but one).

   Statement copied verbatim from the parent blueprint's `[s3]` (never made a node there):
   ```lean
   theorem guess_inputs_cover {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs) (T : Finset (Fin 64))
       (hT : ∀ k ∈ T, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
       (T.card = D → ∀ j : Fin D, ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j)) ∧
       (T.card + 1 = D → ∃ j₀ : Fin D, ∀ j : Fin D, j ≠ j₀ →
           ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))
   ```
   *Proof.* `ι j := Cslib.Circuits.Wire.input (Fin.natAdd 64 j)` is injective (`Wire.input.inj`,
   `Fin.natAdd` injective via `Fin.ext`/`omega`). `Cov := Finset.univ.filter (fun j => ∃ k ∈ T,
   c.outputs k = ι j)`. By `hT`, `T.image c.outputs ⊆ Cov.image ι` (for `k ∈ T` pick `j` from `hT`; then
   `j ∈ Cov` witnessed by `k`). Hence `T.card = (T.image c.outputs).card` (`Finset.card_image_of_injective`,
   `hinj`) `≤ (Cov.image ι).card` (`Finset.card_le_card`) `= Cov.card` (`card_image_of_injective`).
   (i) `T.card = D` gives `D ≤ Cov.card ≤ D = Fintype.card (Fin D)`, so `Cov = univ`
   (`Finset.eq_univ_of_card`), i.e. every `j` is covered. (ii) `T.card + 1 = D` gives
   `(univ \ Cov).card = D - Cov.card ≤ 1` (`Finset.card_univ_sdiff`, `Fintype.card_fin`). If it is `0`,
   `univ \ Cov = ∅`, every `j` is covered and `j₀ := ⟨0, _⟩` (`D ≥ 1`) works. If it is `1`,
   `Finset.card_eq_one` gives `univ \ Cov = {j₀}`; any `j ≠ j₀` is not in `univ \ Cov`, so `j ∈ Cov`.
   Worked instance: `D = 3`, `T = {k₁, k₂}` with outputs `u_0, u_2`: `Cov = {0, 2}`, `j₀ = 1`.

4. [s4] [LEMMA] card58_guessGate_inputs : a guess-only gate all of whose earlier gates use obs is `u_p xor u_q` or `u_p and u_q` of two guess inputs.

   ```lean
   theorem card58_guessGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64) (γ : Fin c.size)
       (hγ : γ ∈ G_guess c)
       (hbelow : ∀ r : Fin c.size, r < γ → wireUsesObs c (Cslib.Circuits.Wire.gate r)) :
       ∃ (isXor : Bool) (p q : Fin D), ∀ x : Fin (64 + D) → Bool,
         c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate γ) =
           (if isXor then (x (Fin.natAdd 64 p) ^^ x (Fin.natAdd 64 q))
            else (x (Fin.natAdd 64 p) && x (Fin.natAdd 64 q)))
   ```
   *Proof.* From `hγ` (`Finset.mem_filter`): `hno : ¬∃ i ∈ supp(gate γ), i < 64` and
   `hyes : ∃ i ∈ supp(gate γ), 64 ≤ i`. Apply s1 to `c.program`, `γ`.
   * Constant branch: `supp(gate γ) = ∅` contradicts `hyes`.
   * Binary branch `⟨isXor, v, v', hv, hv', hsupp, hval⟩`. **Claim:** each `t ∈ {v, v'}` equals
     `.input (Fin.natAdd 64 j)` for some `j`. Case on `t`:
     - `t = .gate k`: `hv k rfl : k.val < γ.val`, so `hbelow k` gives `i ∈ supp(gate k)`, `i < 64`; since
       `supp(gate k) ⊆ supp(gate γ)` (`hsupp`, `Finset.subset_union_left/right`), this contradicts `hno`.
     - `t = .input idx` with `idx.val < 64`: `idx ∈ {idx} = supp t ⊆ supp(gate γ)` contradicts `hno`.
     - `t = .input idx` with `64 ≤ idx.val`: `idx = Fin.natAdd 64 ⟨idx - 64, _⟩` (index split). ✓
     So `v = .input (natAdd 64 p)`, `v' = .input (natAdd 64 q)`; rewrite `hval` with
     `Program.trace_input` to get the conclusion with this `isXor, p, q`.

5. [s5] [LEMMA] card58_guessGate_bool : the Boolean case table for an output guess gate — if `w_{k₀} = U p op U q` identically and every `U j` with `j ≠ j₀` is a bit `w_m` with `m ∈ S`, `m ≠ k₀`, then `U j₀` vanishes whenever all `S`-bits of `w` vanish.

   ```lean
   theorem card58_guessGate_bool {D : ℕ} (U : u64 → Fin D → Bool) (S : Finset (Fin 64))
       (k₀ : Fin 64) (hk₀ : k₀ ∈ S) (j₀ : Fin D)
       (hcov : ∀ j : Fin D, j ≠ j₀ → ∃ m ∈ S, m ≠ k₀ ∧ ∀ w : u64, U w j = w.getLsbD m.val)
       (isXor : Bool) (p q : Fin D)
       (hγ : ∀ w : u64, w.getLsbD k₀.val =
         (if isXor then (U w p ^^ U w q) else (U w p && U w q)))
       (w : u64) (hZ : ∀ k ∈ S, w.getLsbD k.val = false) : U w j₀ = false
   ```
   *Proof.* Let `e := BitVec.twoPow 64 k₀`. By BF0, `e.getLsbD k₀ = true` and for `j ≠ j₀`, with `m` from
   `hcov j`, `U e j = e.getLsbD m = decide (k₀ = m) = false` (as `m ≠ k₀`) — call this (E). For `j ≠ j₀`
   and our `w`: `U w j = w.getLsbD m = false` by `hZ m` — call this (W). Also `w.getLsbD k₀ = false` by
   `hZ k₀ hk₀` — call this (K). Case on `isXor`, `p = j₀ ?`, `q = j₀ ?`, `p = q ?`:
   - `and`, `p ≠ j₀`: `hγ e`: `true = U e p && U e q = false && _ = false` by (E). Contradiction.
   - `and`, `p = j₀`, `q ≠ j₀`: `hγ e`: `true = U e j₀ && false = false` by (E). Contradiction.
   - `and`, `p = q = j₀`: `hγ w`: `w_{k₀} = U w j₀ && U w j₀ = U w j₀` (`Bool.and_self`), so
     `U w j₀ = w_{k₀} = false` by (K). ✓
   - `xor`, `p = q`: `hγ e`: `true = U e p ^^ U e p = false` (`Bool.xor_self`). Contradiction.
   - `xor`, `p ≠ q`, `p ≠ j₀`, `q ≠ j₀`: `hγ e`: `true = false ^^ false` by (E). Contradiction.
   - `xor`, `p = j₀`, `q ≠ j₀`: `hγ w`: `false = w_{k₀} = U w j₀ ^^ U w q = U w j₀ ^^ false` by (K), (W);
     so `U w j₀ = false`. ✓
   - `xor`, `q = j₀`, `p ≠ j₀`: symmetric: `false = U w p ^^ U w j₀ = false ^^ U w j₀`. ✓
   (The cases are exhaustive: `and` splits on `p = j₀`, then on `q = j₀`; `xor` splits on `p = q`, then
   on `p = j₀`, then `q = j₀`.) No circuits, no `obs`; exhaustively validated in a scaled model (§4).

6. [s6] [LEMMA] [CRUX] card58_guessWires_vanish : with no const/obs-only gates and exactly one guess-only gate, whenever all guess-only output bits of `w` vanish, every guess input and the guess-only gate evaluate to `false` on the inversion witness.

   ```lean
   theorem card58_guessWires_vanish (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
       (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w)
       (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
       (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
       (hGguess : (G_guess c).card = 1)
       (w : u64) (hZ : ∀ k ∈ S_guess c, w.getLsbD k.val = false) :
       (∀ j : Fin (digitWidth rs), digitBits rs (gw w) j = false) ∧
       (∀ r ∈ G_guess c, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
           (Cslib.Circuits.Wire.gate r) = false)
   ```
   *Proof.* Let `D := digitWidth rs`, `⟨hout, hin_obs, hin_guess⟩ := s2 … hgw` and
   `U w' j := digitBits rs (gw w') j`.
   (a) `G_guess c = {γ}` (`Finset.card_eq_one`). For `r < γ`: `r ≠ γ` so `r ∉ G_guess`; `r ∉ G_const`,
   `r ∉ G_obs` (empty); if `¬wireUsesObs (gate r)` then `r ∈ G_const` or `r ∈ G_guess` (split on
   `wireUsesGuess`), contradiction; so `hbelow` holds. s4 gives `isXor, p, q` and `hform`.
   (b) **Value of γ.** For every `w'`: `V (gate γ) w' = if isXor then U w' p ^^ U w' q else U w' p && U w' q`
   (instantiate `hform` at `x := x_{w'}` and rewrite `inputWires_natAdd`).
   (c) **Guess outputs.** By `wire_class_facts c` (second conjunct), every `k ∈ S_guess` has
   `c.outputs k = .input (natAdd 64 j)` for some `j`, or `c.outputs k = .gate r` with `r ∈ G_guess`, i.e.
   `r = γ`.
   (d) **Coverage gives values.** If `k ∈ S_guess` and `c.outputs k = .input (natAdd 64 j)` then for all
   `w'`: `U w' j = V (.input (natAdd 64 j)) w' = V (c.outputs k) w' = w'_k` (`hin_guess`, `hout`).
   Now split on `∃ k₀, c.outputs k₀ = .gate γ`.
   * **γ not an output.** Then in (c) the gate alternative is impossible, so `T := S_guess` satisfies the
     hypothesis of s3, and `T.card = D` (`hguessD`). s3(i): every `j` has `k ∈ S_guess` with
     `c.outputs k = .input (natAdd 64 j)`, so by (d) `U w j = w_k = false` (`hZ`). First conclusion ✓.
     For `r ∈ G_guess`, `r = γ` and by (b) `V (gate γ) w = op(false, false) = false` (both `Bool` cases). ✓
   * **γ is the output `k₀`.** `k₀ ∈ S_guess` (the `S_guess` filter predicate for `c.outputs k₀ = gate γ`
     is exactly the `G_guess` predicate of `γ`). By `hout`, `V (gate γ) w' = w'_{k₀}` for all `w'`.
     Let `T := (S_guess c).erase k₀`. For `k ∈ T` (`Finset.mem_erase`: `k ≠ k₀`, `k ∈ S_guess`), (c) gives
     a guess input, since `c.outputs k = .gate γ = c.outputs k₀` would give `k = k₀` (`hinj`). Also
     `T.card + 1 = D` (`Finset.card_erase_of_mem`, `hguessD`, and `1 ≤ |S_guess|` because `k₀ ∈ S_guess`).
     s3(ii) gives `j₀` such that each `j ≠ j₀` has `m ∈ T` with `c.outputs m = .input (natAdd 64 j)`; so
     `m ∈ S_guess`, `m ≠ k₀`, and by (d) `∀ w', U w' j = w'_m`. This is `hcov` of s5 with
     `S := S_guess c`. `hγ` of s5: `w'_{k₀} = V (gate γ) w' = op(U w' p, U w' q)` by `hout` and (b).
     s5 yields `U w j₀ = false`; for `j ≠ j₀`, `U w j = w_m = false` (`hZ`). First conclusion ✓. For
     `r ∈ G_guess`, `r = γ`, `V (gate γ) w = w_{k₀} = false` by `hZ k₀`. ✓

7. [s7] [LEMMA] card58_minMixGate_contra : the earliest mixed gate cannot be an output when all gates below it are guess-only and guess-side wires vanish under `Z`.

   ```lean
   theorem card58_minMixGate_contra (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
       (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w)
       (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
       (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
       (r₀ : Fin c.size) (hr₀ : r₀ ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r₀ ≤ r)
       (a : Fin 64) (ha : c.outputs a = Cslib.Circuits.Wire.gate r₀)
       (hvan : ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
         (∀ j : Fin (digitWidth rs), digitBits rs (gw w) j = false) ∧
         (∀ r ∈ G_guess c, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
             (Cslib.Circuits.Wire.gate r) = false)) : False
   ```
   *Proof.* `⟨hout, hin_obs, hin_guess⟩ := s2 … hgw`.
   (a) **Positions.** `a ∈ S_mix` (rewrite `ha`; the predicates are those of `r₀ ∈ G_mix`), so
   `4 ≤ a.val` and `a ∉ S_guess`; every `k ∈ S_guess` has `4 ≤ k.val` (Small-index facts).
   `hout` at `a`: `V (gate r₀) w = w_a` for all `w`.
   (b) **Shape.** s1 on `c.program`, `r₀`. Constant branch: `supp = ∅` contradicts `wireUsesObs (gate r₀)`
   (from `hr₀`). Binary branch `⟨isXor, v, v', hv, hv', hsupp, hval⟩`.
   (c) **Wire trichotomy.** Call a wire `t` *guess-side* if `t = .input (natAdd 64 j)` or `t = .gate k` with
   `k ∈ G_guess`. For `t ∈ {v, v'}`: if `t = .gate k` then `k.val < r₀.val`; `k ∉ G_mix` (else `hmin k`
   gives `r₀ ≤ k`); `k ∉ G_const ∪ G_obs` (empty); so `k ∈ G_guess` (it uses guess, else it would be
   const/obs... precisely: by the Class split, `¬obs ∧ guess` is the only remaining class). If
   `t = .input idx`: `idx.val < 64` gives `t = .input (castAdd D i)` (*obs input*), else guess input.
   So each `t` is an obs input or guess-side. Facts: guess-side `t` has `¬∃ i ∈ supp t, i < 64` (for
   `.input (natAdd 64 j)` the support is `{natAdd 64 j}`, value `≥ 64`; for `k ∈ G_guess` it is the
   filter predicate); under `Z(w)`, guess-side `t` has `V t w = false` (`hin_guess` + `hvan.1`, or
   `hvan.2 k hk`). An obs input `.input (castAdd D i)` has support `{castAdd D i}` with value `< 64`, so it
   has no index `≥ 64`.
   (d) **Orientation.** `wireUsesObs (gate r₀)` gives `i ∈ supp v ∪ supp v'` with `i < 64`, so `v` or `v'`
   is an obs input (guess-side wires have no such index). WLOG `v = .input (castAdd D i)`: otherwise
   `v'` is, and swapping `v ↔ v'` preserves `hsupp` (`Finset.union_comm`) and `hval`
   (`Bool.xor_comm`, `Bool.and_comm`); the formalizer should prove the remainder as a local `have` over an
   ordered pair and apply it twice. `wireUsesGuess (gate r₀)` gives `i' ∈ supp v ∪ supp v'` with
   `64 ≤ i'`; not in `supp v`, so in `supp v'`; hence `v'` is not an obs input, so `v'` is guess-side.
   With `hin_obs`: for all `w`, `w_a = if isXor then o_i(w) ^^ V v' w else o_i(w) && V v' w`.
   (e) **`and` (`isXor = false`).** `w := BitVec.twoPow 64 a`. `Z(w)`: for `k ∈ S_guess`, `k ≠ a`, so
   `w_k = decide (a = k) = false` (BF0). So `V v' w = false`, the right side is `o_i(w) && false = false`,
   but `w_a = true` (BF0). Contradiction.
   (f) **`xor` (`isXor = true`).** `hobs.not_zero_B0_16 i` gives `r : Fin 16` with
   `(obs (BitVec.ofNat 64 r)).getLsbD i = true`. Put `w := BitVec.ofNat 64 r`. `Z(w)`: every `k ∈ S_guess`
   has `4 ≤ k`, so `w_k = false` (BF1). So `V v' w = false`, and `w_a = false` (BF1, `4 ≤ a`). The identity
   reads `false = true ^^ false = true`. Contradiction.

8. [s8] [ELEM] Assemble.

   `choose gw hgw using hinv` (`hinv : ∀ w, ∃ g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w`).
   `hvan := fun w hZ => card58_guessWires_vanish obs rs c gw hgw hinj hguessD hGconst hGobs hGguess w hZ`.
   `hne : (G_mix c).Nonempty := Finset.card_pos.mp (by omega)` (from `hGmix`). `r₀ := (G_mix c).min' hne`,
   `hr₀ := Finset.min'_mem _ hne`, `hmin := fun r hr => Finset.min'_le _ r hr`.
   `obtain ⟨a, ha⟩ := hhit r₀ hr₀`.
   `exact card58_minMixGate_contra obs hobs rs c gw hgw hobsSet hGconst hGobs r₀ hr₀ hmin a ha hvan`.

## 4. Supporting Evidence & Positive Test Cases

**All seven child statements elaborate** as Props against `Minecraft.Slop` (`scratch/probe.lean`,
verifier `is_valid: true`, only unused-variable warnings). Every library name above was confirmed by
`#check`: `inputWires_castAdd`, `inputWires_natAdd`, `digitBits : (rs : List ℕ) → Fin rs.prod →
Fin (digitWidth rs) → Bool`, `Program.trace_input`, `Program.wireSupport_input`, `Circuit.eval`,
`BitVec.getLsbD_ofFnLE`, `BitVec.getLsbD_twoPow`, `BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`,
`Nat.pow_le_pow_right`, `Finset.card_eq_one`, `card_erase_of_mem`, `eq_univ_of_card`, `card_univ_sdiff`,
`card_image_of_injective`, `card_image_le`, `min'_le`, `min'_mem`, `card_pos`, `card_eq_zero`,
`mem_erase`, `Wire.input.inj`, `Wire.gate.inj`, `DecObsProps.not_zero_B0_16`, `Fin.addCases`; and the two
definitional facts `RawBits.toBits (x : u64) = x` and `c.eval I x k = c.program.trace I x (c.outputs k)`
hold by `rfl`.

**s5 exhaustive check** (`scratch/test_cases.py`, scaled model: words of `n = 3` bits, all `S`, `k₀ ∈ S`,
`j₀`, all maps `m : (j ≠ j₀) → S \ {k₀}` with repeats, all `isXor, p, q`, and **all 256 functions** for the
uncovered coordinate `U · j₀`):

```
s5 n=3 D=1: configs=6144,   counterexamples=0, consistent shapes=[and p=q=j0]
s5 n=3 D=2: configs=49152,  counterexamples=0, consistent shapes=[and p=q=j0, xor p!=j0 q=j0, xor p=j0 q!=j0]
s5 n=3 D=3: configs=248832, counterexamples=0, consistent shapes=[and p=q=j0, xor p!=j0 q=j0, xor p=j0 q!=j0]
BF0=True BF1=True
```
The surviving (consistent) shapes are exactly the two "✓" leaves of the s5 case table; every other leaf
is inconsistent, as the proof claims.

**Worked instances.**
* s6, γ an output: `γ = u_{j₀} ^^ u_q` output at `k₀`, `u_q = w_m`. Then `u_{j₀} = w_{k₀} ^^ w_m`; at
  `w = 0` (`Z` holds) it is `false` ✓; at `twoPow 64 k₀` it is `true`, consistent since `Z` fails there.
* s6, γ not an output: `D = 58`, all 58 guess-only outputs are guess inputs, `γ = u_3 && u_7`,
  `u_3 = w_{10}`, `u_7 = w_{20}` with `10, 20 ∈ S_guess`: under `Z` both are `0`, `γ = 0` ✓.
* s7: `r₀ = o_5 ^^ u_j` output at `a = 40`, `u_j = w_{12}`: on `B0[:16]` both `w_40`, `w_12` are `0` so
  `o_5 ≡ 0` there, refuted by `not_zero_B0_16 5` (true on the real table: parent's
  `scratch/check_relations.py`, line `not_zero_B0_16=True`). `r₀ = o_5 && γ`: at `twoPow 64 40`,
  `γ = 0` by Step Z, so `w_40 = 0`, but it is `1`.

**Why each child is massively easier than the target.** s1, s3 are generic (no `obs`, no witness);
s2 is pure unfolding; s4 inspects one gate with three wire cases; s5 is a 7-leaf Boolean table with no
circuits; s6 is bookkeeping that chains s2/s3/s4/s5 for one gate (no `DecObsProps`); s7 inspects one gate,
takes the vanishing as a hypothesis, and ends in two evaluations. The target needs all of them at once.

## 5. Adversarial Refutation & Falsification Attempts

1. **Are s5's hypotheses all needed?** Scaled-model probes dropping each one find counterexamples:
   dropping `k₀ ∈ S` (72), dropping `m ≠ k₀` (5076), dropping `m ∈ S` (48). So the statement is tight and
   s6 must (and does) supply all three: `k₀ ∈ S_guess`; `m ∈ T = S_guess.erase k₀` gives both `m ∈ S_guess`
   and `m ≠ k₀`.
2. **`D` arbitrary.** Nothing uses `D = 58`. `D = 0`: then `S_guess = ∅`, and `γ ∈ G_guess` would need a
   support index `≥ 64` in `Fin 64`, impossible — s4's proof derives `False` in that case automatically
   (no wire can be a guess input), so no special case is needed. s3(ii) with `T.card + 1 = D` forces
   `D ≥ 1`, so `⟨0, _⟩ : Fin D` exists.
3. **Degenerate guess gates.** `γ = u_p ^^ u_p` (value `0`): non-output case fine (Step Z trivially); output
   case refuted at `twoPow 64 k₀` (`xor, p = q` leaf). `γ = u_p && u_p = u_p`: non-output fine; output case
   with `p = j₀` is the `and, p = q = j₀` ✓ leaf (`u_{j₀} = w_{k₀}`), with `p ≠ j₀` refuted. Note
   `u_p && u_p` as an output means outputs `k₀` and (if `p` covered) `m` both equal `u_p` semantically but
   are distinct wires — consistent with syntactic injectivity, handled.
4. **γ below or above `r₀`.** If `γ > r₀`, `r₀`'s gate wires (all `< r₀`) cannot be `γ`, so they are inputs
   only; the plan covers both (gate wires of `r₀` are in `G_guess` whatever their position). The second
   mixed gate is never inspected, and `G_guess` gates of `r₀` are handled by `hvan.2` for **every**
   `r ∈ G_guess`, not only `γ`, so s7 does not need `|G_guess| = 1`.
5. **Could `r₀`'s gate wire be the other mixed gate?** No: it would be `< r₀` and in `G_mix`, contradicting
   minimality. Could it be a `G_obs`/`G_const` gate? No: those classes are empty.
6. **B0[:16] needs indices `≥ 4`.** s7(f) uses BF1 at `a` and at every `k ∈ S_guess`; both are `≥ 4`
   because they are disjoint from `S_obs = {0,1,2,3}` (`a ∈ S_mix`). This is where `hobsSet` is used.
   If `S_obs` were smaller, `Z(ofNat 64 r)` could fail — the hypothesis is necessary for this route.
7. **`and` at `twoPow 64 a` needs `a ∉ S_guess`.** True since `a ∈ S_mix` and the classes are disjoint.
8. **`hvan` instantiated at the right `gw`.** s6 and s7 both take the same `gw`/`hgw`; s8 obtains `gw` once
   by `choose`. No mismatch between witnesses is possible.
9. **Order of `v, v'` in s1's output.** Handled by the explicit swap in s7(d); in s4 both wires are treated
   by the same claim. `if isXor then … else …` is the form s1 produces; s4's and s5's conclusions use the
   same form so no conversion is needed.

No counterexample found; every leaf ends in an explicit contradiction or the required vanishing.

## 6. Freshness & Anti-Recycling Audit

* Revision 1; this node has no prior attempts, no retired decompositions (§5, §6 empty) and no previous
  `findings.md`. Nothing is recycled.
* s1 is a **dependency** on the existing unproved node `card57_gf2_gate_cases` (sibling branch under
  `mixed_regime_card57_impossible`), statement copied verbatim from `get_node_report`. It is needed by
  s4 and s7. This is a DAG edge, not a citation.
* s3 `guess_inputs_cover` copies the parent blueprint's `[s3]` statement verbatim (the parent's prover did not
  create it as a node; its findings explicitly ask s6–s9 provers to declare it with the verbatim statement).
* `wire_class_facts` (used in s6(c)) is `FORMAL_PROVED` (§10) and is cited, not re-proved.
* No step cites an unproved sibling. Siblings `card58_firstMixedOutput_impossible`,
  `card58_secondGateOutput_impossible`, `card58_regimeA_impossible` are independent of this plan.

## 7. Open Risks

* **s1 is not yet proved.** If `card57_gf2_gate_cases` turns out hard to formalize (dependent arity type of
  `(p.lines r).wires`), s4 and s7 wait on it. It is generic and true (it is a restatement of
  `Program.lines_eval` plus the well-founded wire ordering), so this is a schedule risk, not a soundness risk.
* **s7(d) WLOG swap.** If the formalizer does not factor the post-orientation argument into a lemma over an
  ordered pair, the proof doubles in length; recommended `have key : ∀ t t', (t obs input) → (t' guess-side)
  → … → False` applied to `(v, v')` and `(v', v)`.
* **s6 "γ is an output" membership `k₀ ∈ S_guess`.** Requires rewriting `c.outputs k₀` inside the `abbrev`
  predicates; use `simp only [S_guess, G_guess, Finset.mem_filter, ha]` rather than `rw` under binders.
* **Bit facts BF1** need `r.val < 2 ^ k` from `r.val < 16` and `4 ≤ k`; `Nat.pow_le_pow_right (by norm_num)`
  then `omega`, or `interval_cases`-free `Nat.lt_of_lt_of_le`.
