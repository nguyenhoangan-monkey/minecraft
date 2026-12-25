# Blueprint: obsGate_after_w4_not_high
Revision: 1

## 1. Statement

Fix `obs : u64 → u64` with `hobs : DecObsProps obs`, a radix list `rs`, and a GF(2) circuit
`c : Gf2Circuit (64 + digitWidth rs) 64` with `hinv : CircuitInverts obs rs c`: for every `w` some
guess `g` makes the 64 outputs on input `inputWires rs (obs w) g` spell `w`. Let `k : Fin 64` with
`5 ≤ k`, let output `k` be wired to `gate r`, and suppose
- (`hr`) the support of `gate r` contains no guess index (`≥ 64`), and
- (`hargs`) every gate argument `gate j` of line `r` is either the gate that output 4 is wired to
  (`c.outputs 4 = gate j`), or a line whose op is literally `Gf2Op.const b`.

Prove `False`. No deviation from the formal signature.

Note what is **not** assumed: `gate r` need not use an obs input. So line `r` may be a `const`
line, or read only gates. Those cases are real and are handled (s3, the `const` branch and the
invariance branch).

Notation. `T x v := c.program.trace gf2Interp x v`. `w_m := w.getLsbD m`.
`o_i(w) := (obs w).getLsbD i`. `L := c.program.lines r`.

Calibration. This is a one-gate elimination: the gate's two arguments are "atoms" (`o_i`, `w_4`
or a constant), and the gate is a const, xor or and of them. A 3 × 3 table per op, each entry
killed by one semantic fact. That is a medium olympiad case analysis plus circuit bookkeeping.
It has three separable pieces: (a) circuit plumbing that turns each argument into an atom (no
`obs` content), (b) the Boolean table over atoms (no circuits), and (c) the two semantic facts the
table consumes, one of which (`card57_obs_and_highBit`) is already proved. Four children and a
short glue is the right size.

## 2. Strategy

Evaluate the circuit along inverting guesses `gw w`. Then gate `r` computes `w ↦ w_k`, and each of
its arguments computes one of three atoms: `o_i` (an input argument, which must be an obs input
because `gate r` is guess-free), `w_4` (the bit-4 output gate), or a constant `b` (a `const` line).
Then use the circuit-free table lemma s3:
- **xor**: every atom is an obs-affine form of length ≤ 1 (`o_i = o_i ⊕ 0`,
  `w_4 = o_4 ⊕ 1` by `low_eq4`, `b = [] ⊕ b`). So the gate is an obs-affine form of length ≤ 2,
  and E1 (`obs_affine_ne_bit`, a `lin_indep` instance) says that such a form equals a high bit only
  for bit 4. But `k ≥ 5`.
- **and** with an `o_i` argument: the gate implies `o_i`, killed by `card57_obs_and_highBit`.
- **and** with arguments in `{w_4, b}`, and **const**: the gate takes the same value at
  `w = 0` and at `w = 2^k`, because bit 4 is 0 in both. But `w_k` is 0, resp. 1.

The difficulty is distributed (no `[CRUX]`). The semantic content sits in E1 (s1) and the AND fact
(s2, proved), the case analysis in s3, the circuit plumbing in s4. This is the parent blueprint's
s5 sketch (`nodes/obsGates_three_high_card_le_one/scratch/blueprint.md`, step 3), re-cut. The
table is made circuit-free with the semantic facts as hypotheses, and `and(w_4/b, w_4/b)` and
`const` are unified by the `0` versus `2^k` invariance. E1's statement and proof are copied from
the sibling blueprint `nodes/obsGate_cone_output_four/scratch/blueprint.md` (step s3), so the two
subtrees share one node. A web search on gate elimination (e.g. Schnorr-type bounds,
https://arxiv.org/abs/2604.23958) gave background only. No external result is used.

## 3. Proof

### Children

1. [s1] [LEMMA] obs_affine_ne_bit : an obs-affine form of at most four bits equals a high output bit `w_k` (`k ≥ 4`) only if `k = 4` and the constant term is `true`.

   Statement copied **verbatim** from the sibling blueprint
   (`nodes/obsGate_cone_output_four/scratch/blueprint.md`, step s3). The node does not exist yet.
   Whichever subtree creates it first, the other one links to it.
   ```lean
   theorem obs_affine_ne_bit (obs : u64 → u64) (hobs : DecObsProps obs)
       (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
       (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) :
       k.val = 4 ∧ b = true
   ```
   *Full proof* (as in the sibling blueprint). Write `gip := gf2InnerProduct` and
   `mask L := L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64`. In the run scaffold,
   `gf2InnerProduct` is defined locally, so first reprove, by induction on `gf2DotAux` (template:
   `Minecraft/Computability/CircuitIR.lean` lines 30-66):
   `gip 0#m v = false`, `gip (u ^^^ w) v = gip u v ^^ gip w v`, and
   `gip (twoPow n idx) v = v.getLsbD idx` (`idx : Fin n`).
   - (M1) `gip (mask L) v ^^ b = L.foldr (fun i acc => v.getLsbD i ^^ acc) b`, by induction on `L`.
     nil: `false ^^ b = b`. cons: `(v_i ^^ gip (mask L) v) ^^ b = v_i ^^ (gip (mask L) v ^^ b)`
     (`Bool.xor_assoc`), then the IH.
   - (M2) `(univ.filter (fun t : Fin 64 => (mask L).getLsbD t = true)).card ≤ L.length`, by
     induction. nil: `getLsbD_zero` makes the filter empty. cons: `(twoPow 64 i ^^^ m).getLsbD t =
     decide (i = t) ^^ m.getLsbD t` (`getLsbD_xor`, `getLsbD_twoPow`). So the filter is contained in
     `insert i (filter m)`, and `Finset.card_le_card` and `Finset.card_insert_le` finish.
   - (Sd) For `r : Fin 64` and `5 ≤ k < 64`: `(seed64 r).getLsbD k = decide (32 ≤ r.val)`.
     If `r < 32`, `getLsbD_ofNat` and `Nat.testBit_lt_two_pow` (`r < 2^5 ≤ 2^k`) give `false`.
     If `r ≥ 32`, `getLsbD_xor`, `getLsbD_allOnes`, and bit `k` of `r - 32 < 32` is `false`, so
     the bit is `true`.
   - Case `5 ≤ k`: apply `hobs.lin_indep (mask L) b true`. The weight is
     `≤ |L| + 1 + 1 ≤ 6`. The condition at seed `r`, with `w := seed64 r`, is
     `gip (mask L) (obs w) ^^ b ^^ (true && d)`. Here `gip (mask L) (obs w) ^^ b` equals the
     `foldr` (M1), which is `w_k` (`h w`), which is `d := decide (32 ≤ r)` (Sd). So the
     condition reads `d ^^ d = false`. The conclusion `true = false` is a contradiction.
   - Case `k = 4`: apply `hobs.lin_indep (mask L ^^^ twoPow 64 4) (!b) false`. The weight is
     `≤ 5 + 1 + 0`. Let `o := obs w`. Then `gip (mask L ^^^ twoPow 4) o = gip (mask L) o ^^ o_4`,
     `gip (mask L) o = w_4 ^^ b`, and `o_4 = !w_4` (`low_eq4`). So the condition is
     `(w_4 ^^ b ^^ !w_4) ^^ !b = false` (`cases w_4 <;> cases b <;> rfl`). The conclusion gives
     `!b = false`, so `b = true`.

   In this node only `L.length ≤ 2` and `k ≥ 5` are used (s3). That is the first case:
   mask weight ≤ 2, total weight ≤ 4.

2. [s2] [LEMMA] card57_obs_and_highBit : no function of the form `o_i ∧ Y` equals a high output bit.

   **Already proved** (status proved in `get_accessible_nodes`, §10). It is not in scope in
   scaffold headers, so it is taken as a `[LEMMA]` step with the statement copied verbatim. This
   is a DAG edge to the proved node and costs nothing.
   ```lean
   theorem card57_obs_and_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val
   ```
   (Proof, for completeness: `not_one_B1_16 i` gives `W = allOnes ^^^ ofNat r₀`, `r₀ < 16`, with
   `o_i(W) = false`. Bit `x ≥ 4` of `W` is `true`, so `false && Y W = true`, a contradiction.)

3. [s3] [LEMMA] gf2Gate_atoms_ne_highBit : a GF(2) gate whose arguments are atoms `o_i`, `w_4` or constants never computes a bit `w_k` with `k ≥ 5`, given E1, the AND fact and `low_eq4` as hypotheses.

   ```lean
   theorem gf2Gate_atoms_ne_highBit (obs : u64 → u64)
       (hlow4 : ∀ w : u64, (obs w).getLsbD 4 = !(w.getLsbD 4))
       (hAff : ∀ (L : List (Fin 64)), L.length ≤ 4 → ∀ (b : Bool) (k : Fin 64), 4 ≤ k.val →
         (∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) →
         k.val = 4 ∧ b = true)
       (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
       (k : Fin 64) (hk : 5 ≤ k.val) (op : Gf2Op) (A : Fin (gf2Sig.Arity op) → u64 → Bool)
       (hA : ∀ a, (∃ i : Fin 64, ∀ w : u64, A a w = (obs w).getLsbD i.val) ∨
         (∀ w : u64, A a w = w.getLsbD 4) ∨ ∃ b : Bool, ∀ w : u64, A a w = b)
       (h : ∀ w : u64, gf2Interp op (fun a => A a w) = w.getLsbD k.val) : False
   ```
   (Elaborates, §4.4.) The statement has no circuits and no `DecObsProps`. `hAff` has exactly the
   type of `obs_affine_ne_bit obs hobs`, `hAnd` that of `card57_obs_and_highBit obs hobs`, and
   `hlow4` that of `hobs.low_eq4`.

   *Full proof.* Let `tp := BitVec.twoPow 64 k.val`. Two bit facts:
   - (B0) `(0#64).getLsbD m = false` for every `m` (`BitVec.getLsbD_zero`).
   - (Bk) `tp.getLsbD k.val = true` and `tp.getLsbD 4 = false`. By `BitVec.getLsbD_twoPow`,
     `tp.getLsbD j = (decide (k.val < 64) && decide (k.val = j))`. With `k.val < 64` and
     `k.val ≠ 4` (from `hk`), this gives `true` and `false`.

   From (B0) and (Bk), `h 0#64 : … = false` and `h tp : … = true`.

   **(INV)** If `A a` is a `w_4` atom or a constant atom, then `A a 0#64 = A a tp`.
   For `w_4`: both sides are `false` (B0, Bk). For a constant `b`: both sides are `b`.

   `cases op` (with `op` a variable, so the arity reduces after `cases`):
   - **`const b0`.** `gf2Interp (.const b0) _ = b0` by `rfl` (definition of `gf2Interp`). So
     `h 0#64 : b0 = false` and `h tp : b0 = true`. Contradiction.
   - **`xor`.** The arity is `2`. Write `a₀ := (⟨0, by decide⟩ : Fin 2)` and `a₁ := ⟨1, by decide⟩`.
     `h w` is, by `change`/`rfl` from the definition of `gf2Interp`,
     `A a₀ w ^^ A a₁ w = w_k`.
     - (AF) For each `a`, there are `La : List (Fin 64)` and `ba : Bool` with `La.length ≤ 1` and
       `∀ w, A a w = La.foldr (f w) ba`, where `f w := fun i acc => (obs w).getLsbD i.val ^^ acc`.
       Case on `hA a`:
       * `o_i`: take `La = [i]`, `ba = false`. Then `[i].foldr (f w) false = o_i(w) ^^ false = o_i(w)`
         (`Bool.xor_false`).
       * `w_4`: take `La = [(4 : Fin 64)]`, `ba = true`. Then the `foldr` is
         `(obs w).getLsbD 4 ^^ true`. Here `(4 : Fin 64).val = 4` by `rfl`. By `hlow4 w` it equals
         `!w_4 ^^ true = w_4` (`cases w.getLsbD 4 <;> rfl`).
       * constant `b`: take `La = []`, `ba = b`. The `foldr` is `b`.
     - (FX) `∀ L b w, L.foldr (f w) b = (L.foldr (f w) false ^^ b)`, by induction on `L`.
       nil: `b = false ^^ b` (`Bool.false_xor`). cons `i :: L`:
       `o_i ^^ L.foldr b = o_i ^^ (L.foldr false ^^ b) = (o_i ^^ L.foldr false) ^^ b`
       (IH, `Bool.xor_assoc`).
     - Combine. Let `(L₀, b₀)` and `(L₁, b₁)` come from AF at `a₀` and `a₁`, and put
       `Fᵢ := Lᵢ.foldr (f w) false`. By `List.foldr_append` and FX twice,
       `(L₀ ++ L₁).foldr (f w) (b₀ ^^ b₁) = L₀.foldr (f w) (L₁.foldr (f w) (b₀ ^^ b₁)) =
        F₀ ^^ (F₁ ^^ (b₀ ^^ b₁))`. Also `A a₀ w ^^ A a₁ w = (F₀ ^^ b₀) ^^ (F₁ ^^ b₁)` (AF, FX).
       These are equal by associativity and commutativity of `^^` (close by generalizing the four
       Bools and `decide`, or `simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]`).
       Hence `∀ w, (L₀ ++ L₁).foldr (f w) (b₀ ^^ b₁) = w_k`.
     - `hAff (L₀ ++ L₁) (by simp [List.length_append]; omega) (b₀ ^^ b₁) k (by omega) this` gives
       `k.val = 4`, which contradicts `5 ≤ k.val` (`omega`).
   - **`and`.** `h w : A a₀ w && A a₁ w = w_k`.
     - If `hA a₀` gives `o_i` (`hi : ∀ w, A a₀ w = o_i(w)`), apply
       `hAnd i k (by omega) (A a₁)` to `fun w => by rw [← hi w]; exact h w`.
     - Else, if `hA a₁` gives `o_i`, apply `hAnd i k (by omega) (A a₀)` to
       `fun w => by rw [← hi w, Bool.and_comm]; exact h w`.
     - Otherwise both `A a₀` and `A a₁` are `w_4` or constant atoms. By INV,
       `A a₀ 0#64 && A a₁ 0#64 = A a₀ tp && A a₁ tp`. The left side is `false` (`h 0#64`, B0) and
       the right side is `true` (`h tp`, Bk). Contradiction.

   (Implementation hint: `rcases hA a₀ with ⟨i, hi⟩ | h4 | ⟨b, hb⟩` and similarly for `a₁`. Then
   there are 9 leaves per op, and INV is a local `have` taking the disjunction
   `(∀ w, A a w = w.getLsbD 4) ∨ ∃ b, ∀ w, A a w = b`.)

4. [s4] [LEMMA] w4ConstGate_arg_atoms : along inverting guesses, every argument of a guess-free line whose gate arguments are the bit-4 output gate or `const` lines evaluates to an atom `o_i`, `w_4` or a constant.

   ```lean
   theorem w4ConstGate_arg_atoms (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64) (gw : u64 → Fin rs.prod)
       (hgw : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w)
       (r : Fin c.size)
       (hr : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))
       (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Cslib.Circuits.Wire.gate j →
         c.outputs 4 = Cslib.Circuits.Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b)
       (a : Fin (gf2Sig.Arity (c.program.lines r).op)) :
       (∃ i : Fin 64, ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
           ((c.program.lines r).wires a) = (obs w).getLsbD i.val) ∨
       (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
           ((c.program.lines r).wires a) = w.getLsbD 4) ∨
       ∃ b : Bool, ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
           ((c.program.lines r).wires a) = b
   ```
   (Elaborates, §4.4.) The statement has no `DecObsProps`. Write `x w := inputWires rs (obs w) (gw w)`.

   *Full proof.* Three local facts:
   - (OUT) `∀ (m : Fin 64) w, T (x w) (c.outputs m) = w.getLsbD m.val`. Apply
     `congrArg (fun bv : u64 => bv.getLsbD m.val)` to `hgw w`, then
     `simp only [BitVec.getLsbD_ofFnLE, m.isLt, ↓reduceDIte]`. This gives
     `c.eval gf2Interp (x w) m = w.getLsbD m.val` (the `⟨m.val, _⟩` is `m` by `Fin.eta`), and
     `c.eval gf2Interp x m = T x (c.outputs m)` holds definitionally (`Circuit.eval`,
     `Function.comp_apply`, §4.4). This is the same pattern as `hbit`/`hlhs` in the root proof.
   - (SUP) `c.program.wireSupport (gate r) = Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a))`.
     Proof: `show c.program.eval _ _ r = _; rw [← Cslib.Circuits.Program.lines_eval]; rfl`. The
     parent prover's `hsupp` compiled exactly this way.
   - (TR) For every `j : Fin c.size` and `x`,
     `T x (gate j) = gf2Interp (c.program.lines j).op (fun a => T x ((c.program.lines j).wires a))`.
     Proof: `show c.program.eval gf2Interp x j = _; rw [← Cslib.Circuits.Program.lines_eval]; rfl`.
     This works because `trace p I x = Wire.elim x (p.eval I x)` and
     `Line.eval l I xs gs = I l.op (Wire.elim xs gs ∘ l.wires)`, both confirmed by `#print` in the
     parent's `probe2.lean`.

   Main case split: `cases hv : (c.program.lines r).wires a with`
   - **`input i`.** First, `i ∈ c.program.wireSupport (gate r)`: rewrite with SUP and use
     `Finset.mem_biUnion` with witness `a` (`Finset.mem_univ`). The goal is then
     `i ∈ wireSupport ((lines r).wires a)`, and `rw [hv, Program.wireSupport_input]` and
     `Finset.mem_singleton_self` close it. If `64 ≤ i.val`, then `hr ⟨i, this, h⟩` is a
     contradiction. So `hi : i.val < 64`. Then
     `obtain ⟨i', rfl⟩ : ∃ i' : Fin 64, i = Fin.castAdd (digitWidth rs) i' := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩`.
     Take the left disjunct with witness `i'`. For each `w`:
     `T (x w) (input (castAdd _ i')) = x w (castAdd _ i')` (`Program.trace_input`)
     `= (RawBits.toBits (obs w)).getLsbD i'.val` (`inputWires_castAdd`)
     `= (obs w).getLsbD i'.val` (`RawBits.toBits o = o` on `u64` by `rfl`, confirmed in the parent
     probe).
   - **`gate j`.** `rcases hargs a j hv with h4 | ⟨b, hb⟩`.
     * `h4 : c.outputs 4 = gate j`. Take the middle disjunct. For each `w`, OUT at `m = 4` gives
       `T (x w) (c.outputs 4) = w.getLsbD (4 : Fin 64).val`. Rewrite with `h4`, and note
       `(4 : Fin 64).val = 4` by `rfl`.
     * `hb : (c.program.lines j).op = Gf2Op.const b`. Take the right disjunct with `b`. For each
       `w`, rewrite with TR at `j`. The goal becomes
       `gf2Interp (c.program.lines j).op (fun a' => …) = b`. Rewriting `hb` directly would not
       typecheck, because the argument type depends on `op`. So use the helper
       `have key : ∀ (op : Gf2Op) (args : Fin (gf2Sig.Arity op) → Bool), op = Gf2Op.const b → gf2Interp op args = b := by rintro op args rfl; rfl`
       and close with `key _ _ hb`.

### Glue

5. [s5] [ELEM] Valuation along inverting guesses, then apply s3 with the atoms from s4.

   *Full proof.*
   - `choose gw hgw using hinv`. Then `hgw : ∀ w, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w`.
     Let `x w := inputWires rs (obs w) (gw w)`.
   - (H) `∀ w, T (x w) (gate r) = w.getLsbD k.val`. This is OUT (as in s4) at `m = k`, rewritten
     with `hout`: `congrArg (fun bv : u64 => bv.getLsbD k.val) (hgw w)`, then
     `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte]`, then the definitional
     `c.eval gf2Interp x k = T x (c.outputs k)`, then `hout`.
   - (TR) at `r`, as in s4:
     `T x (gate r) = gf2Interp (c.program.lines r).op (fun a => T x ((c.program.lines r).wires a))`.
   - Close with
     ```
     exact gf2Gate_atoms_ne_highBit obs hobs.low_eq4 (obs_affine_ne_bit obs hobs)
       (card57_obs_and_highBit obs hobs) k hk (c.program.lines r).op
       (fun a w => c.program.trace gf2Interp (inputWires rs (obs w) (gw w)) ((c.program.lines r).wires a))
       (fun a => w4ConstGate_arg_atoms obs rs c gw hgw r hr hargs a)
       (fun w => (TR (x w)).symm.trans (H w))
     ```
     `hA` and `h` match up to β-reduction of `A a w`.

## 4. Supporting Evidence & Positive Test Cases

**4.1 The target holds on the real observation, exhaustively over atom gates.**
`scratch/test_cases.py` (0.1 s, "ALL CHECKS PASSED") uses the exact `obsTable` from
`Minecraft/Slop.lean` on the 64 seeds `seed64 r`. Columns are 64-bit masks (bit `r` = value at
seed `r`).
- For all 59 `k ≥ 5`, the column of `w_k` is `HI = [32 ≤ r]` (asserted).
- `o_4 = ¬w_4` on all seeds (`low_eq4` sanity check).
- Atoms: 64 `o_i`, `w_4`, `const 0`, `const 1` (67 atoms). Gate forms: `xor` and `and` over all
  67² ordered pairs, plus `const 0/1`: **8980 forms, 0 equal to `HI`**.

Equality to `w_k` for all `w` would imply equality on the seeds, so no atom gate computes any
`w_k` with `k ≥ 5`. This is exactly the target's conclusion for the real `obs`.

**4.2 The semantic facts the table uses, restricted to this use.**
- E1 for `|L| ≤ 2` and `k ≥ 5`: all lists `()`, `(i)`, `(i, j)` with both constants. **0 hits on
  `HI`**.
- AND fact: for every `i` there is a seed with `HI = 1` and `o_i = 0` (asserted for all 64 `i`).
- INV: for `k = 5..63`, bit 4 of `0` and of `2^k` is 0, bit `k` of `0` is 0, and bit `k` of `2^k`
  is 1 (asserted).
- Atom affine encodings: `o_4 ⊕ 1 = w_4` on all seeds (asserted).

**4.3 Worked instances.**
- `L = xor(input 4, gate 0)` with gate 0 = `const true`. Atoms `o_4` and `b = true`. AF gives
  `L₀ = [4], b₀ = false, L₁ = [], b₁ = true`, so the form is `[4].foldr (true) = o_4 ⊕ 1 = w_4`.
  E1 returns `k = 4`, which contradicts `k ≥ 5`. Correct: this gate computes `w_4`, not `w_k`.
- `L = and(gate 1, gate 1)` with `c.outputs 4 = gate 1`. Atoms `w_4, w_4`. INV:
  `w_4(0) ∧ w_4(0) = 0 = w_4(2^k) ∧ w_4(2^k)`, but `w_k` is 0, resp. 1. Killed.
- `L = and(input 7, gate 1)`, `c.outputs 4 = gate 1`. The `o_7` atom is first, so `hAnd 7 k`
  with `Y = w_4` applies. Killed.
- `L = xor(input 0, gate 1)`, `c.outputs 4 = gate 1`. AF gives `[0] ++ [4]` with constant
  `false ^^ true`, i.e. `o_0 ⊕ o_4 ⊕ 1`. E1 gives `k = 4`, a contradiction. (The parent blueprint
  4.3(i) evaluated this at seed 1: value 1, but `HI(1) = 0`.)
- `L = const true` (a `const` line at `r`). `h 0#64` gives `true = false`. Killed.

**4.4 Lean probe** (`scratch/probe.lean`, `import Minecraft.Slop`, `#check` only, `is_valid: true`).
- The statements of s1, s3, s4 elaborate as written (`#check ∀ …`).
- Names and shapes confirmed:
  - `Program.lines_eval`
  - `Program.trace_input : trace I x (input i) = x i`
  - `Program.wireSupport_input : = {input}`
  - `BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`
  - `BitVec.getLsbD_zero`
  - `BitVec.getLsbD_ofFnLE : = if h : i < n then f ⟨i, h⟩ else false`
  - `inputWires_castAdd : inputWires rs o g (castAdd _ i) = (RawBits.toBits o).getLsbD i`
  - `List.foldr_append : foldr f b (l ++ l') = foldr f (foldr f b l') l`
  - `Bool.xor_assoc`, `Bool.and_comm`, `Finset.mem_biUnion`, `Classical.choose_spec`,
    `DecObsProps.low_eq4`
- `c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)` elaborates as a `Prop`. The
  parent's proof uses it by unfolding (`simp only [Circuit.eval, Function.comp_apply]`).
- The `SUP`/`TR` recipe (`show … eval …; rw [← lines_eval]; rfl`) compiled in the parent's glue
  (`hsupp`).

**4.5 Why each child is massively easier than the target (audit 1B).**

| child | content | why much smaller |
|---|---|---|
| s1 | two `lin_indep` instances | no circuits; two list inductions and one bit computation; shared with the sibling subtree |
| s2 | one `not_one_B1_16` instance | already proved |
| s3 | 3 ops × 3 × 3 atom table | no circuits, no `DecObsProps`; pure Bool reasoning from three hypotheses |
| s4 | each argument of one line is an atom | no `obs` semantics; three definitional facts and a two-way case split |
| s5 | `choose` plus one application | five lines |

The target needs all of these at once: circuit evaluation, guess-freeness, `hargs`, `low_eq4`,
`lin_indep` and `not_one_B1_16`.

## 5. Adversarial Refutation & Falsification Attempts

1. **Is the target true at all?** By 4.1, no atom gate equals `w_k` (`k ≥ 5`) on the real
   observation. In general, s3's case table is complete: every op (`const`, `xor`, `and`) and every
   pair of atom kinds is covered by AF + E1 (xor), the AND fact (and with an obs atom), or INV
   (const; and with no obs atom).
2. **Line `r` is a `const` line.** `hr` holds trivially (empty support), and `hargs` is vacuous
   (arity 0). Handled by s3's `const` case, so the `wireUsesObs` assumption that the target lacks
   is not needed.
3. **Line `r` reads only gates** (e.g. `xor(gate 1, gate 0)` = `w_4 ⊕ b`). xor: AF gives
   `[4]` with constant `true ^^ b`, and E1 gives `k = 4`, a contradiction. Correct.
   and: INV. Both covered.
4. **Repeated arguments** (`xor(v, v) = 0`, `and(v, v) = v`). Nothing assumes distinct arguments.
   `xor(o_i, o_i)` gives `L = [i, i]`, `b = false`, the zero form, and E1 then demands `k = 4`.
   `and(o_i, o_i)` is an AND with an obs atom.
5. **A gate argument `gate j` that is both the bit-4 gate and a `const` line.** `hargs` gives a
   disjunction, and either branch yields a valid atom. No consistency between them is needed.
6. **Input argument with a guess index.** Excluded by `hr` and SUP (s4, `input` case). This is the
   only place guess-freeness is used.
7. **`k = 4` would break INV and E1.** `hk : 5 ≤ k` is used in Bk (`tp.getLsbD 4 = false` needs
   `k ≠ 4`) and in the final `omega` against E1's `k.val = 4`. At `k = 4` the target would indeed
   be false (`xor(o_4, const 1) = w_4`), which shows `hk` is necessary and correctly used.
8. **Off-by-one in `(4 : Fin 64).val`.** It is `4` by `rfl` (parent probe). `hlow4` and `hargs`
   both use literal 4, consistently.
9. **Dependent arity after `cases op`.** In s3, `op` is a variable, so `cases op` rewrites the type
   of `A`. Use `⟨0, by decide⟩ : Fin 2`, and `change` on `h` if the literal `0` in `gf2Interp`
   differs syntactically (it is definitionally equal). In s4, the `const` line `j` is handled by
   the `key` helper, never by rewriting `op` inside a dependent function.
10. **`D = digitWidth rs = 0`.** Nothing uses a guess input. `castAdd 0` is fine.
11. **Weight budget in E1** for our use: mask weight ≤ 2, `c1 ≤ 1`, `chi = 1`: 4 ≤ 6.

No counterexample found.

## 6. Freshness & Anti-Recycling Audit

- First planning pass: 0 proof attempts, 0 decomposition attempts, no §6 retired subgoals, no §9
  subtree, no own `findings.md` before this pass.
- No child restates the target. s3 is circuit-free and s4 has no semantics.
- **Dependencies, not citations:**
  - s2 `card57_obs_and_highBit` is a proved node (another branch). It is taken as a `[LEMMA]` with
    the verbatim statement because proved peer lemmas are not in scope in scaffold headers.
  - s1 `obs_affine_ne_bit` is planned by the sibling `obsGate_cone_output_four` (in formal, no
    children yet). The statement is copied verbatim from that blueprint so that the two subtrees
    share one node.
- s3 `gf2Gate_atoms_ne_highBit` and s4 `w4ConstGate_arg_atoms` are new names, not in
  `get_accessible_nodes`.
- `card57_gf2_gate_cases` (unproved, other branch) is deliberately **not** used: it forgets the
  link between its wires `v, v'` and `(c.program.lines r).wires a`, which is what `hargs` is
  stated about.

## 7. Open Risks

- **s1 statement drift.** If the sibling's prover creates `obs_affine_ne_bit` with a different
  statement, this node's prover gets `SIGNATURE MISMATCH`. Fix: rename this node's copy (for
  example `obs_affine_ne_bit_le4`) and keep the statement above. s3 only needs `hAff` with this
  exact type.
- **Dependent types in s3** (`A : Fin (gf2Sig.Arity op) → …` after `cases op`). Mitigation: `op`
  is a plain variable in s3, so `cases op` is clean. Use explicit `⟨0, by decide⟩`/`⟨1, by decide⟩`
  and `change` to expose `A a₀ w ^^ A a₁ w`.
- **`Fin.eta` in OUT**: after `simp only [BitVec.getLsbD_ofFnLE, m.isLt, ↓reduceDIte]` the term
  is `c.eval gf2Interp x ⟨m.val, _⟩`. `Fin.eta` (`simp`) turns it back into `m`. The root proof's
  `hbit`/`hlhs` shows the pattern works.
- What would falsify the plan: an atom gate equal to `w_k` with `k ≥ 5`. 4.1 rules this out on the
  real observation, and s3 rules it out under the hypotheses.
