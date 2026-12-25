# Blueprint: card58_firstMixedOutput_impossible
Revision: 1

## 1. Statement

Let `obs : u64 → u64` satisfy `DecObsProps obs`, `rs : List ℕ`, `D := digitWidth rs`, and
`c : Gf2Circuit (64 + D) 64` with `CircuitInverts obs rs c`, injective `c.outputs`,
`|S_guess c| = D`, `|S_obs| + |S_mix| = 6`, `S_obs ⊆ {0,1,2,3}`,
`|G_const| + |G_obs| + |G_guess| + |G_mix| ≤ 3`, `|G_guess| = 0`, `2 ≤ |G_mix|`, `|S_mix| ≤ |G_mix|`.
Let `r₀` be the least gate of `G_mix`, and suppose output `a` is the wire `gate r₀`. Goal: `False`.
This is exactly the formal target (no deviation). Hypothesis `hGmix2` is used only through
`hsum3` arithmetic; `hinj` is used only in the coverage lemma.

**Calibration.** One leaf of the parent's case tree (parent blueprint step s7). It is a bounded local
gate analysis: inspect one gate (`r₀`), possibly one more (`r'`), and end each of four leaves with one
forbidden "bit relation" for `obs`. Comparable to a medium olympiad case-bash once the circuit
semantics are packaged. Genuinely separable claims: (i) circuit plumbing (gate shape, guess-input
coverage, witness bits) — obs-free; (ii) three forbidden bit relations — circuit-free, each closed by
one or two `DecObsProps` fields; (iii) the combination. I expect 7 children (2 of them existing live
nodes taken as dependencies) plus an ELEM combination step.

Notation. For `w : u64`: `w_k := w.getLsbD k`, `o_i(w) := (obs w).getLsbD i`.
`twoPow := BitVec.twoPow 64`, `ofNat := BitVec.ofNat 64`, `allOnes := BitVec.allOnes 64`.

## 2. Strategy

The inversion witness turns every wire into a Boolean function of `w`: output `k` evaluates to `w_k`,
obs input `i` to `o_i(w)`. Because `G_guess = ∅`, `|S_guess| = D` and outputs are injective, every
guess input is itself an output wire `c.outputs m` with `m ∈ S_guess`, so it evaluates to `w_m`.
Gate `r₀` is the first mixed gate, so no earlier gate uses guess; hence `r₀ = u_j op Y` with `u_j` a
guess input (value `w_m`, `m ≠ a`) and `Y` an obs input or an obs-only gate `r' < r₀`. Thus
`w_a = w_m op V(Y)`; `and` dies at `w = twoPow a`, and the `xor` cases give forbidden relations
`o_i = w_a ^^ w_m`, `o_p ^^ o_q = w_a ^^ w_m`, `o_p && o_q = w_a ^^ w_m`, refuted by `DecObsProps`
fields. Counting supplies the position constraints these relations need (`4 ≤ a ∨ 4 ≤ m`, resp.
`a, m ≥ 4`). The difficulty is **distributed** (no `[CRUX]`): plumbing children and relation children
are each short and independent.

Source: this plan completes the parent blueprint
`nodes/mixed_regime_card58_impossible/scratch/blueprint.md` step s7, with one change: the parent's
`o_i = w_a ^^ w_m` refutation used `lin_indep` with no position restriction; here it uses the simpler
fields `not_zero_B0_16`, `pair_not_imp_hi`, `pair_not_imp_w4` and needs `4 ≤ a ∨ 4 ≤ m`, which is
derived by counting (`|S_obs| ≥ 3`).

## 3. Proof

### Shared conventions
* `Circuit.eval I x = c.program.trace I x ∘ c.outputs` (`#print` confirmed: definitional).
* `Program.trace_input : p.trace I x (.input i) = x i`; `Program.wireSupport_input : p.wireSupport (.input i) = {i}`.
* `inputWires_castAdd : inputWires rs o g (Fin.castAdd (digitWidth rs) i) = (RawBits.toBits o).getLsbD i`;
  `RawBits.toBits` on `BitVec 64` is `id` (`instRawBitsBitVec := { toBits := id }`, `#print` confirmed).
* `gf2Interp .xor x = x 0 ^^ x 1`, `.and x = x 0 && x 1`, `.const b _ = b`. Both binary ops commute
  (`Bool.xor_comm`, `Bool.and_comm`).
* `(Fin.natAdd 64 j).val = 64 + j.val`, `(Fin.castAdd D i).val = i.val`. Any `idx : Fin (64+D)` with
  `64 ≤ idx.val` equals `Fin.natAdd 64 ⟨idx.val - 64, _⟩` (`Fin.ext`, omega); with `idx.val < 64` it equals
  `Fin.castAdd D ⟨idx.val, _⟩`.
* **Bit facts** (from `BitVec.getLsbD_twoPow`, `BitVec.getLsbD_ofNat`, `BitVec.getLsbD_xor`,
  `BitVec.getLsbD_allOnes`, `Nat.testBit_lt_two_pow`, `Nat.testBit_two_pow_add_eq`, `Nat.pow_le_pow_right`,
  all `#check`-confirmed):
  - (BF0) for `a, k < 64`: `(twoPow a).getLsbD k = decide (a = k)`.
  - (BF1) `r < 16`, `4 ≤ k`: `(ofNat r).getLsbD k = false` (`r < 2^4 ≤ 2^k`).
  - (BF3) `r < 32`, `5 ≤ k`: `(ofNat r).getLsbD k = false` (`r < 2^5 ≤ 2^k`).
  - (BF4) `r < 16`: `(ofNat (16 + r)).getLsbD 4 = true` (`16 + r = 2^4 + r`, `testBit_two_pow_add_eq`,
    `r.testBit 4 = false`).
  - (SF1) `r : Fin 64`, `5 ≤ k < 64`: `(seed64 r).getLsbD k = decide (32 ≤ r.val)`. Unfold `seed64`: if
    `r < 32` it is `ofNat r`, use BF3; else `allOnes ^^^ ofNat (r - 32)`, bit `k` is `true ^^ false`
    since `r - 32 < 32 ≤ 2^k`.

---

1. [s1] [LEMMA] card57_gf2_gate_cases : every gate is a constant with empty support, or a binary xor/and of two earlier wires whose support is the union of theirs.

   **Existing live node — taken as a dependency, statement copied verbatim from `get_node_report`.**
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
   *Proof sketch (owned by that node).* `Program.lines_eval` gives the value of gate `r` from its widened
   line `p.lines r`; `wireSupport` is the trace under `supportInterpretation` (biUnion of supports over the
   arity); case on the op: `const b` (arity 0, empty biUnion, value `b`), `xor`/`and` (arity 2, wires
   `l.wires 0`, `l.wires 1`). Earlier-gate property by induction on `p` using `lines_gate_last` /
   `lines_gate_castSucc`.

2. [s2] [LEMMA] card58_guess_cover : with no guess-only gate, injective outputs and `D` guess-only outputs, every guess input is the wire of some guess-only output.

   ```lean
   lemma card58_guess_cover {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs) (hGguess : (G_guess c).card = 0)
       (hguessD : (S_guess c).card = D) :
       ∀ j : Fin D, ∃ m ∈ S_guess c, c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)
   ```
   *Proof.* `G_guess c = ∅` (`Finset.card_eq_zero`). By `wire_class_facts c` (second conjunct; §10,
   FORMAL_PROVED), every `k ∈ S_guess c` has `∃ j, c.outputs k = .input (Fin.natAdd 64 j)` (the gate
   alternative needs `r ∈ G_guess c = ∅`). Let `φ k hk := (that witness).choose : Fin D`. `φ` is injective
   on `S_guess`: `φ k₁ = φ k₂` ⟹ `c.outputs k₁ = c.outputs k₂` ⟹ `k₁ = k₂` (`hinj`). Apply
   `Finset.surj_on_of_inj_on_of_card_le` with `s := S_guess c`, `t := Finset.univ : Finset (Fin D)`,
   `t.card = D ≤ s.card` (`Finset.card_univ`, `Fintype.card_fin`, `hguessD`): each `j` equals `φ m hm` for
   some `m ∈ S_guess`, so `c.outputs m = .input (Fin.natAdd 64 j)` by `choose_spec`.
   (Same argument as the `hJcard` block in the root proof, `Finset.card_bij`, already compiled there.)

3. [s3] [LEMMA] card58_witness_bits : for every `w` there is an input assignment on which every output `k` evaluates to `w_k` and every obs input `i` carries `o_i(w)`.

   ```lean
   lemma card58_witness_bits (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c) (w : u64) :
       ∃ x : Fin (64 + digitWidth rs) → Bool,
         (∀ k : Fin 64, c.program.trace gf2Interp x (c.outputs k) = w.getLsbD k.val) ∧
         (∀ i : Fin 64, x (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val)
   ```
   *Proof.* `obtain ⟨g, hg⟩ := hinv w`; `x := inputWires rs (obs w) g`. Outputs: apply
   `congrArg (fun bv : u64 => bv.getLsbD k.val) hg`, rewrite `BitVec.getLsbD_ofFnLE` with `k.isLt`
   (`↓reduceDIte`), and unfold `Circuit.eval`/`Function.comp_apply` (exactly the `hbit`/`hlhs` steps of the
   root proof). Obs inputs: `inputWires_castAdd` and `RawBits.toBits = id` (`rfl`).

4. [s4] [LEMMA] card58_firstMixed_shape : a mixed gate all of whose predecessors avoid guess inputs is `u_j op Y` with `Y` an obs input or an earlier obs-only gate.

   ```lean
   lemma card58_firstMixed_shape {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r₀ : Fin c.size)
       (hr₀ : r₀ ∈ G_mix c)
       (hprev : ∀ k : Fin c.size, k < r₀ → ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate k)) :
       ∃ (isXor : Bool) (j : Fin D) (Y : Cslib.Circuits.Wire (64 + D) c.size),
         ((∃ i : Fin 64, Y = Cslib.Circuits.Wire.input (Fin.castAdd D i)) ∨
           ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = Cslib.Circuits.Wire.gate r') ∧
         ∀ x : Fin (64 + D) → Bool,
           c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r₀) =
             (if isXor then (x (Fin.natAdd 64 j) ^^ c.program.trace gf2Interp x Y)
              else (x (Fin.natAdd 64 j) && c.program.trace gf2Interp x Y))
   ```
   *Proof.* From `hr₀` (`Finset.mem_filter`): `hO : ∃ i ∈ supp(gate r₀), i.val < 64`,
   `hG : ∃ i ∈ supp(gate r₀), 64 ≤ i.val`. Apply s1 to `c.program`, `r₀`.
   * Const case: support `= ∅` contradicts `hO`.
   * Binary case: `isXor, v, v', hv, hv', hsupp, htr`. **Claim A** (for a wire `u` with
     `hu : ∀ k, u = .gate k → k.val < r₀.val` and some `idx ∈ supp u` with `64 ≤ idx.val`): `u = .input idx`.
     Proof: `cases u`; `.input i`: `supp = {i}` so `idx = i`; `.gate k`: `k < r₀` (`Fin.lt_def`, `hu`), so
     `hprev k` says no support index `≥ 64`, contradiction with `idx`.
     From `hG` and `hsupp`, `idx ∈ supp v ∨ idx ∈ supp v'`. By symmetry (if in `supp v'`, swap `v ↔ v'`
     and rewrite `htr` with `Bool.xor_comm`/`Bool.and_comm`; best done by proving the rest as a local
     statement for an ordered pair `(v, v')` and calling it twice) assume `idx ∈ supp v`; Claim A gives
     `v = .input idx`; put `j := ⟨idx.val - 64, _⟩`, so `idx = Fin.natAdd 64 j` and
     `trace x v = x (Fin.natAdd 64 j)` (`trace_input`).
     From `hO`: `i₀ ∈ supp v ∪ supp v'` with `i₀.val < 64`; `supp v = {idx}` and `idx.val ≥ 64`, so
     `i₀ ∈ supp v'`. Set `Y := v'`. `cases v'`:
     - `.input i₁`: `supp = {i₁}` so `i₁ = i₀`, `i₁.val < 64`; `Y = .input (Fin.castAdd D ⟨i₁.val, _⟩)`
       (`Fin.ext`). Left disjunct.
     - `.gate k`: `k < r₀` (`hv'`), `k` uses obs (`i₀ ∈ supp(gate k)`), and not guess (`hprev k`), so
       `k ∈ G_obs c` (`Finset.mem_filter`). Right disjunct with `r' := k`.
     The trace identity is `htr` with `trace x v` rewritten.

5. [s5] [LEMMA] card58_obsGate_inputs : an obs-only gate with no gate below it is `o_p op o_q` for two obs inputs.

   ```lean
   lemma card58_obsGate_inputs {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r' : Fin c.size)
       (hr' : r' ∈ G_obs c) (hbot : ∀ k : Fin c.size, ¬ k < r') :
       ∃ (isXor : Bool) (p q : Fin 64), ∀ x : Fin (64 + D) → Bool,
         c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r') =
           (if isXor then (x (Fin.castAdd D p) ^^ x (Fin.castAdd D q))
            else (x (Fin.castAdd D p) && x (Fin.castAdd D q)))
   ```
   *Proof.* `hr'`: gate `r'` uses obs and not guess. s1 on `c.program`, `r'`. Const: support `∅`
   contradicts "uses obs". Binary `isXor, v, v'`: if `v = .gate k` then `k.val < r'.val`, i.e. `k < r'`,
   contradicting `hbot k`; so `v = .input idx`, likewise `v' = .input idx'`. `idx ∈ supp v ⊆ supp(gate r')`
   (`hsupp`, `Finset.mem_union_left`); if `64 ≤ idx.val`, gate `r'` uses guess — contradiction; so
   `idx.val < 64` and `idx = Fin.castAdd D p` with `p := ⟨idx.val, _⟩`. Same for `idx'` → `q`. Rewrite
   `htr` by `trace_input`.

6. [s6] [LEMMA] card58_obs_xor_relation : an obs bit is never `w_a ^^ w_m` for distinct `a, m` at least one of which is `≥ 4`.

   ```lean
   lemma card58_obs_xor_relation (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i a m : Fin 64), a ≠ m → (4 ≤ a.val ∨ 4 ≤ m.val) →
         ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)
   ```
   *Proof.* Assume `H : ∀ w, o_i(w) = w_a ^^ w_m`. The statement is symmetric in `(a, m)`
   (`Bool.xor_comm`), so three cases:
   * `4 ≤ a`, `4 ≤ m`: `hobs.not_zero_B0_16 i` gives `r : Fin 16` with `o_i(ofNat r) = true`; by BF1
     `(ofNat r)_a = (ofNat r)_m = false`, so `H (ofNat r)` reads `true = false`.
   * `a < 4 ≤ m` (the case `m < 4 ≤ a` is the swap). Then `w_a = o_a(w)` for all `w`
     (`hobs.low_lt4 w a`). Write `s := seed64 r`.
     - `m = 4`: `hobs.pair_not_imp_w4 a i` gives `r` with `(o_a(s) ^^ s_4) = true` and `o_i(s) = false`.
       `H s`: `o_i(s) = s_a ^^ s_4 = o_a(s) ^^ s_4 = true`. Contradiction.
     - `m ≥ 5`: `hobs.pair_not_imp_hi a i` gives `r` with `(o_a(s) ^^ decide (32 ≤ r)) = true` and
       `o_i(s) = false`. By SF1 `s_m = decide (32 ≤ r)`. `H s`: `o_i(s) = o_a(s) ^^ s_m = true`. Contradiction.
   (The proof never uses `a ≠ m`: with `a = m ≥ 4` the first case still applies. It is kept because the
   call site has it. The disjunction `4 ≤ a ∨ 4 ≤ m` is what lets the proof use only the listed fields;
   for `a, m < 4` the relation becomes `o_i = o_a ^^ o_m` on all `w`, which would need `lin_indep`.)

7. [s7] [LEMMA] card57_obs_pair_highBits : the xor of two obs bits is never `w_a ^^ w_b` for distinct `a, b ≥ 4`.

   **Existing live node — taken as a dependency, statement copied verbatim from `get_node_report`.**
   ```lean
   theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
         ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
           (w.getLsbD a.val ^^ w.getLsbD b.val)
   ```
   *Proof sketch (owned by that node; from the parent blueprint s4 (S4)).* If `i₀ = i₁` the left side is
   `false`, refuted at `w = twoPow a` (BF0). Otherwise evaluate on the 64 seeds: by `low_eq4`
   `s_4 = o_4(s) ^^ true`, by SF1 `s_k = decide (32 ≤ r)` for `k ≥ 5`, and `o_t(s) = gf2InnerProduct (twoPow t) (obs s)`
   (`gf2Dot_unit`, `gf2Dot_xor`). If `a, b ≥ 5` the seed relation is `⟨e_{i₀} ⊕ e_{i₁}, obs s⟩ = 0`, and
   `lin_indep` (weight 2) gives `e_{i₀} ⊕ e_{i₁} = 0`, contradicting `i₀ ≠ i₁`. If one of `a, b` is 4 the
   relation has `c1 = true` (and `chi = true`), weight `≤ 3 + 2`, and `lin_indep` gives `c1 = false`.

8. [s8] [LEMMA] card58_obs_and_pair : the AND of two obs bits is never `w_a ^^ w_m` for distinct `a, m ≥ 4`.

   ```lean
   lemma card58_obs_and_pair (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i j a m : Fin 64), a ≠ m → 4 ≤ a.val → 4 ≤ m.val →
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
           (w.getLsbD a.val ^^ w.getLsbD m.val)
   ```
   *Proof.* Assume `H`.
   * `a ≥ 5`, `m ≥ 5`: `hobs.pair_and_not_zero_B0 i j` gives `r : Fin 32` with `o_i = o_j = true` at
     `w := ofNat r`; by BF3 `w_a = w_m = false`; `H w`: `true = false`.
   * Otherwise, as `a ≠ m` and both `≥ 4`, one is `4` and the other is `≥ 5`; by `Bool.xor_comm` assume
     `a = 4`, `m ≥ 5`. `hobs.not_one_B0_hi16 i` gives `r : Fin 16` with `o_i = false` at
     `w := ofNat (16 + r)`; left side `false && _ = false`; right side `w_4 ^^ w_m = true ^^ false = true`
     (BF4; BF3 since `16 + r < 32`). Contradiction.

9. [s9] [ELEM] Combine s2–s8 to close the target.

   *Setup.*
   - (F0) `G_guess c = ∅` (`Finset.card_eq_zero.mp hGguess`).
   - (F1) `hprev : ∀ k < r₀, ¬ wireUsesGuess c (.gate k)`: if `k` used guess, then either it uses obs and
     `k ∈ G_mix` so `r₀ ≤ k` by `hmin` (contradiction with `k < r₀`), or it does not and `k ∈ G_guess = ∅`.
   - (F2) s4 with `hr₀`, `hprev`: `isXor, j, Y, hY, htr`.
   - (F3) s2 (`hinj`, `hGguess`, `hguessD`) at `j`: `m ∈ S_guess c` with `c.outputs m = .input (Fin.natAdd 64 j)`.
   - (F4) `a ∈ S_mix c`: `Finset.mem_filter`, rewrite `ha`, both predicates come from `hr₀`.
     `a ∉ S_obs` (S_obs requires ¬guess, `a` uses guess); `m ∉ S_obs` (S_guess requires ¬obs, S_obs
     requires obs). `a ≠ m`: else `.gate r₀ = c.outputs a = c.outputs m = .input _`, constructor clash
     (`Wire.noConfusion` / `cases`). Hence also `a.val ≠ m.val` (`Fin.ext`).
   - (F5) Main identity. For each `w`, s3 gives `x` with `hout`, `hin`. Then
     `x (Fin.natAdd 64 j) = trace x (.input (natAdd 64 j)) = trace x (c.outputs m) = w_m`
     (`trace_input`, (F3), `hout m`) and `trace x (.gate r₀) = trace x (c.outputs a) = w_a` (`ha`, `hout a`).
     So with `T := trace x Y`: `w_a = if isXor then (w_m ^^ T) else (w_m && T)`.
   - (F6) Counting: `|G_mix| ≤ 3` (`hsum3`), so `|S_mix| ≤ 3` (`hmixle`), so `|S_obs| ≥ 3` (`hcount`); omega.

   *Case `isXor = false`.* Take `w := twoPow a`: `w_a = true`, `w_m = false` (BF0, `a ≠ m`), so (F5)
   reads `true = (false && T)`. Contradiction.

   *Case `isXor = true`, `Y = .input (Fin.castAdd D i)`.* `T = x (castAdd D i) = o_i(w)` (`trace_input`,
   `hin i`). So `∀ w, w_a = w_m ^^ o_i(w)`, equivalently `∀ w, o_i(w) = w_a ^^ w_m` (Bool: case on the three
   values, or `Bool.xor_left_inj`/`Bool.xor_assoc`). Position: suppose `a.val < 4` and `m.val < 4`. Then
   `insert a (insert m (S_obs c)) ⊆ {0,1,2,3}` (`hobsSub`; `a, m ∈ {0,1,2,3}` by `Fin.ext` and omega on
   the value), and `a ∉ insert m S_obs`, `m ∉ S_obs` (F4), so by `Finset.card_insert_of_notMem` twice and
   `Finset.card_le_card`, `|S_obs| + 2 ≤ 4`, contradicting (F6). Hence `4 ≤ a.val ∨ 4 ≤ m.val`; apply s6
   with `(i, a, m)`.

   *Case `isXor = true`, `Y = .gate r'` with `r' < r₀`, `r' ∈ G_obs`.*
   - `|G_obs| ≥ 1` (`Finset.card_pos.mpr ⟨r', _⟩`); with `hsum3`, `hGguess`, `hGmix2`, omega:
     `|G_obs| = 1`, `|G_mix| = 2`, `|G_const| = 0`. Then `|S_mix| ≤ 2`, `|S_obs| ≥ 4`, so
     `S_obs c = {0,1,2,3}` (`Finset.eq_of_subset_of_card_le hobsSub`, `card {0,1,2,3} = 4` by `decide`/`rfl`).
     Since `a, m ∉ S_obs`, `4 ≤ a.val` and `4 ≤ m.val` (if `a.val < 4` then `a ∈ {0,1,2,3}`).
   - `hbot : ∀ k, ¬ k < r'`: if `k < r'` then `k < r₀`, so `k` does not use guess (F1); `G_const = ∅`
     so `k` uses obs (else `k ∈ G_const`); so `k ∈ G_obs`; `Finset.card_le_one.mp` (|G_obs| ≤ 1) gives
     `k = r'`, contradicting `k < r'`.
   - s5 with `hr'`, `hbot`: `isXor', p, q, htr'`. With `hin`: `T = o_p(w) op' o_q(w)`.
     So `∀ w, w_a = w_m ^^ (o_p op' o_q)`, i.e. `(o_p op' o_q) = w_a ^^ w_m` (Bool algebra).
     - `isXor' = true`: `∀ w, (o_p ^^ o_q) = w_a ^^ w_m`, refuted by s7 at `(p, q, a, m)` with
       `4 ≤ a`, `4 ≤ m`, `a ≠ m`.
     - `isXor' = false`: `∀ w, (o_p && o_q) = w_a ^^ w_m`, refuted by s8 at `(p, q, a, m)`.

## 4. Supporting Evidence & Positive Test Cases

Script `scratch/test_cases.py` (real table `obs = decorationObs 1 0` on the 64 seeds), output:
```
fields: low_lt4 True low_eq4 True not_zero_B0_16 True not_one_B0_hi16 True pair_and_not_zero_B0 True pair_not_imp_hi True pair_not_imp_w4 True
SF1 True BF1 True BF3 True BF4 True
s4 tuples 257280 witness failures 0
s5 tuples 14499840 witness failures 0
count tuples [(0, 0, 2, 4, 2), (0, 0, 3, 3, 3), (0, 0, 3, 4, 2), (0, 1, 2, 4, 2), (1, 0, 2, 4, 2)]
So>=3 always True
Go>=1 => Go=1,Gc=0,Gm=2,So=4 True
pair survivors on seeds 219008 all i0==i1 and a,b>=5: True
```
* "s4 tuples" = the s6 proof path: for all 257 280 triples `(i, a, m)` with `a ≠ m`, not both `< 4`, the
  designated witness (`not_zero_B0_16` / `pair_not_imp_w4` / `pair_not_imp_hi`) actually violates
  `o_i = w_a ^^ w_m`. Zero failures.
* "s5 tuples" = the s8 proof path, all 14 499 840 tuples `(i, j, a, m)`: zero failures.
* Counting tuples `(Gc, Go, Gm, So, Sm)` allowed by the hypotheses: exactly five; `So ≥ 3` always (needed for
  the s6 position condition), and `Go ≥ 1` forces `Go=1, Gc=0, Gm=2, So=4` (the s7/s8 branch).
* s7 on the real table: the only seed-surviving pair relations are `i₀ = i₁`, `a, b ≥ 5` (constant
  `0 = w_a ^^ w_b` on seeds), all killed by `twoPow a`, as the s7 sketch says.
* Worked instance of (F5): if `r₀ = u_j ^^ o_i` with `u_j = c.outputs m`, then at `w = twoPow a` the
  identity reads `true = false ^^ o_i(twoPow a)`, i.e. `o_i(twoPow a) = true`, which is consistent — the
  contradiction in this leaf is NOT from `twoPow`; it is from s6 (B0[:16] or the pair fields), as planned.
* Lean-level grounding: all names used were `#check`ed (`scratch/probe.lean` runs): `inputWires_castAdd`,
  `inputWires_natAdd`, `Program.trace_input`, `Program.wireSupport_input`, `Circuit.eval` (`#print`:
  `c.program.trace i x ∘ c.outputs`), `instRawBitsBitVec` (`toBits := id`), `BitVec.getLsbD_ofFnLE`,
  `getLsbD_twoPow`, `getLsbD_ofNat`, `getLsbD_xor`, `getLsbD_allOnes`, `Nat.testBit_lt_two_pow`,
  `Nat.testBit_two_pow_add_eq`, `Finset.eq_of_subset_of_card_le`, `card_le_card`,
  `surj_on_of_inj_on_of_card_le`, `card_insert_of_notMem`, `card_le_one`, `card_pos`, `card_eq_zero`,
  `Wire.input.inj`, `Wire.gate.inj`, `Bool.xor_comm`, `Bool.and_comm`, `Bool.xor_left_inj`,
  `Bool.xor_assoc`, `Fin.lt_def`, and the `DecObsProps` fields `low_lt4`, `not_zero_B0_16`,
  `not_one_B0_hi16`, `pair_and_not_zero_B0`, `pair_not_imp_hi`, `pair_not_imp_w4`.
  (`wire_class_facts` is not in `Minecraft/Slop.lean`; it is FORMAL_PROVED in the graph, §10.)

**Why each child is massively easier than the target.** s2, s3 are single cardinality/unfolding facts.
s4, s5 inspect one gate via s1 with no `obs` and no counting. s6, s8 are circuit-free, each closed by one
or two `DecObsProps` witnesses plus bit facts. s1, s7 are existing nodes. The target needs all of these
plus the counting/case selection in s9.

## 5. Adversarial Refutation & Falsification Attempts

1. **Both `a, m < 4` in the `o_i` leaf.** Such relations `o_i = o_a ^^ o_m` are refutable only via
   `lin_indep` (the parent's route); to keep s6 to elementary fields it demands `4 ≤ a ∨ 4 ≤ m`, and s9
   derives it: `|S_obs| ≥ 3` and `a, m ∉ S_obs`, `a ≠ m` make `a, m < 4` impossible (`3 + 2 > 4`).
   Checked: count table, `So ≥ 3` always.
2. **Is s7 false without `a, b ≥ 4`?** Yes (`o_0 ^^ o_1 = w_0 ^^ w_1` by `low_lt4`). In s9 that branch has
   `S_obs = {0,1,2,3}`, giving `a, m ≥ 4`. The dangerous circuit `(o_0 ^^ o_1) ^^ u_j = w_0` with `u_j = w_1`
   needs a `G_obs` gate, which forces `S_obs = {0..3}`, so `a = 0` is impossible there.
3. **Is s8 false without `a ≠ m`?** With `a = m` the right side is `false`; `pair_and_not_zero_B0` would
   still refute, but the case split uses `a ≠ m`; it is always available (F4).
4. **Degenerate gates.** `p = q` in s5 (`o_p ^^ o_p = false`, `o_p && o_p = o_p`): s7 at `i₀ = i₁` is
   handled by its own `twoPow` branch; s8 never assumes `i ≠ j` (`pair_and_not_zero_B0 i i` fine).
   `v = v'` in s4 is impossible since one has a guess index and the other an obs index.
5. **Gate `r'` with predecessors.** If `r'` had a gate wire `k < r'`, `k` would have to be in `G_obs` (not
   const, not guess-using), but `|G_obs| = 1`. So `hbot` holds; the count `|G_const| = 0` is essential
   (a `const` gate below `r'` would give `r' = o_p xor const` — but that case has `|G_const| = 1, |G_obs| = 1,
   |G_mix| = 2`, sum 4 > 3, excluded).
6. **`and` leaf at `twoPow a`.** Needs `w_m = false` at `twoPow a`, i.e. `m ≠ a` as naturals: from
   `a ≠ m` in `Fin 64` (F4). Uses no position constraint, so `a < 4` is fine here.
7. **Witness dependence.** `x` in (F5) depends on `w` (chosen per `w` from s3); every use of (F5) is at
   one fixed `w` or under `∀ w` with `x` re-obtained inside — no uniformity across `w` is needed.
8. **`D = 0`.** Then `S_guess = ∅`; but `r₀` uses guess, so a guess index exists in `Fin (64 + 0)` with
   value `≥ 64` — impossible; in the proof, s4 still returns `j : Fin 0`, which is absurd, so all leaves
   are vacuous. No special handling needed.
9. **Wire order.** `gf2Interp .xor x = x 0 ^^ x 1`; the guess wire can be `x 1` — handled by the swap in
   s4 using commutativity.

No counterexample found.

## 6. Freshness & Anti-Recycling Audit

* §5/§6 of the briefing: no prior attempts, no retired decompositions; no own `findings.md` existed.
* Fresh children: `card58_guess_cover`, `card58_witness_bits`, `card58_firstMixed_shape`,
  `card58_obsGate_inputs`, `card58_obs_xor_relation`, `card58_obs_and_pair`.
* Dependencies on existing live nodes (taken as `[LEMMA]` steps, statements copied verbatim, NOT cited):
  `card57_gf2_gate_cases` (s1; needed by s4, s5) and `card57_obs_pair_highBits` (s7; needed by s9).
* Cited proved lemma: `wire_class_facts` (§10, FORMAL_PROVED) in s2.
* Nothing recycled from failed subgoals (none exist).

## 7. Open Risks

* **s4 symmetry bookkeeping**: the swap `v ↔ v'` must also swap the trace formula; recommended to prove
  an auxiliary `have` for an ordered pair and apply it twice. If heavy, split off Claim A as a local lemma.
* **s1 is unproved** (live node). If it is refuted or reshaped, s4/s5 must be re-sourced from
  `Program.lines_eval` directly. The statement is standard and the parent's s1 sketch proves the same.
* **s7 is unproved** (live node, needs `lin_indep` + `gf2InnerProduct` algebra). If it stalls, its content
  could alternatively come from a dedicated field-based argument; parent blueprint s4 (S4) has the proof.
* **Bool rearrangement** `w_a = w_m ^^ T ↔ T = w_a ^^ w_m`: trivial by `cases` on Bools; ensure it is done
  under the `∀ w` binder (`fun w => by have := H w; revert this; cases ...`).
