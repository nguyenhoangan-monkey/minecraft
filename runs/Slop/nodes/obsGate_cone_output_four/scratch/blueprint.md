# Blueprint: obsGate_cone_output_four
Revision: 1

## 1. Statement

Fix `obs : u64 → u64` with `hobs : DecObsProps obs`, a radix list `rs`, and a GF(2) circuit
`c : Gf2Circuit (64 + digitWidth rs) 64` with `hinv : CircuitInverts obs rs c` (for every `w` some
guess `g` makes the 64 outputs on input `inputWires rs (obs w) g` spell `w`). Let `k : Fin 64` with
`4 ≤ k`, and let output `k` be wired to gate `r`, where `r ∈ G_obs c` (the support of `gate r`
contains an obs index `< 64` and no guess index `≥ 64`). Assume
`F := (G_const c ∪ G_obs c).filter (· < r)` has at most one element. Prove `k.val = 4` and some
`s ∈ G_const c` with `s < r`.

No deviation from the formal signature in §2 of the briefing.

Calibration. This is "one gate plus at most one helper gate" elimination. The difficulty splits
cleanly into a purely syntactic half (which functions a guess-free gate with ≤ 1 earlier
constant/obs-only gate can compute: no `obs`, no `hinv`) and a purely semantic half (three
`DecObsProps` facts saying none of those functions equals a high output bit, except `o_4 ⊕ 1`).
That is comparable to a medium-length olympiad case analysis plus three one-line applications of
structure fields. I expect four children: one syntactic shape lemma and three semantic
elimination lemmas (one of which, E2, already exists as a node), with a short `[ELEM]` glue.

## 2. Strategy

Separate syntax from semantics. **Syntax (s2):** an obs-only gate `r` with `|F| ≤ 1` computes,
*as a function of the raw input vector `x`*, one of three shapes:
(S-aff) `x_{i₁} ⊕ … ⊕ x_{i_m} ⊕ b` with `m ≤ 3`, and `b = true` only if a constant gate precedes `r`;
(S-and) `x_i ∧ Y(x)`; (S-ax) `(x_i ∧ x_j) ⊕ x_l` — where `x_i` means `x (Fin.castAdd D i)`, an
obs input. **Semantics:** along a chosen inverting guess `g_w`, gate `r` evaluates to `w_k`, and
`x_i = o_i(w) := (obs w).getLsbD i`. Then E1 (`lin_indep`) shows an affine form equals `w_k` only
for `k = 4`, `b = true`; E2 (`not_one_B1_16`) kills `o_i ∧ Y`; E3 (`pair_not_imp_hi/w4`) kills
`(o_i ∧ o_j) ⊕ o_l`. The difficulty is distributed (no `[CRUX]`): s2 carries the circuit case
analysis, E1 the only linear-algebra content.

This is exactly the parent blueprint's step s4
(`nodes/obsOnly_gate_bounds/scratch/blueprint.md`, step 4, sub-lemmas E1-E3), re-cut so that the
table of shapes becomes a self-contained obs-free lemma stated with an arbitrary input vector `x`.
No external source is used (gate-elimination background only).

## 3. Proof

Notation. `p := c.program`, `D := digitWidth rs` in the glue (arbitrary `D` in s2),
`T x v := p.trace gf2Interp x v`, `x_i := x (Fin.castAdd D i)` for `i : Fin 64`,
`O(v) := wireUsesObs c v`, `G(v) := wireUsesGuess c v`, `F := (G_const c ∪ G_obs c).filter (· < r)`.

1. [s1] [LEMMA] card57_gf2_gate_cases : every gate of a GF(2) program is either a constant with empty support, or an xor/and of two earlier wires whose supports union to its support.

   Existing node (another branch, unproved, status `formal_statement`); taken as a DAG edge, not
   cited. Statement copied verbatim from `get_node_report`:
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
   It is used only inside s2 (the s2 planner should take it as its own `[LEMMA]`, same
   statement). If the prover of this node does not need it directly, it may leave it out of this
   node's subgoal block. Proof sketch (for completeness): destructure `p.lines r = ⟨op, wires⟩`;
   `const b`: arity 0, `trace (gate r) = gf2Interp (const b) _ = b` (`Program.lines_eval`), support
   is an empty `biUnion`; `xor`/`and`: `v := wires 0`, `v' := wires 1`, the trace is
   `gf2Interp op (T ∘ wires)`, the support is `biUnion` over `Fin 2` = union of the two, and
   gate arguments of line `r` point to earlier gates (induction on the program, via
   `Program.lines_gate_last/castSucc`).

2. [s2] [LEMMA] obsGate_small_cone_shapes : an obs-only gate with at most one earlier constant/obs-only gate computes an obs-affine form of length ≤ 3 (with constant term only if a constant gate precedes it), or `x_i ∧ Y x`, or `(x_i ∧ x_j) ⊕ x_l`.

   ```lean
   theorem obsGate_small_cone_shapes {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
       (hr : r ∈ G_obs c)
       (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
       (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 3 ∧
           (b = true → ∃ s ∈ G_const c, s < r) ∧
           ∀ x : Fin (64 + D) → Bool,
             c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
               L.foldr (fun i acc => x (Fin.castAdd D i) ^^ acc) b) ∨
       (∃ (i : Fin 64) (Y : (Fin (64 + D) → Bool) → Bool), ∀ x : Fin (64 + D) → Bool,
             c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
               (x (Fin.castAdd D i) && Y x)) ∨
       (∃ (i j l : Fin 64), ∀ x : Fin (64 + D) → Bool,
             c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
               ((x (Fin.castAdd D i) && x (Fin.castAdd D j)) ^^ x (Fin.castAdd D l)))
   ```

   *Full proof.* No `obs`, no `hinv`: pure circuit structure.

   **(A1) Guess-free gate cases.** Recommended as the s2 planner's own `[LEMMA]` (name
   `guessFree_gate_cases`; statement elaborates, see §4.4):
   ```lean
   theorem guessFree_gate_cases {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
       (hr : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r)) :
       (c.program.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
         ∃ b : Bool, ∀ x : Fin (64 + D) → Bool,
           c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
       ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire (64 + D) c.size),
         (∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
           (if isXor then (c.program.trace gf2Interp x v ^^ c.program.trace gf2Interp x v')
            else (c.program.trace gf2Interp x v && c.program.trace gf2Interp x v'))) ∧
         ((∃ i : Fin 64, v = Cslib.Circuits.Wire.input (Fin.castAdd D i)) ∨
           ∃ j : Fin c.size, v = Cslib.Circuits.Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c) ∧
         ((∃ i : Fin 64, v' = Cslib.Circuits.Wire.input (Fin.castAdd D i)) ∨
           ∃ j : Fin c.size, v' = Cslib.Circuits.Wire.gate j ∧ j < r ∧ j ∈ G_const c ∪ G_obs c)
   ```
   Proof of A1. Apply s1 to `c.program`, `r`. First disjunct: return it. Second disjunct:
   `⟨isXor, v, v', hv, hv', hsupp, htr⟩`; keep `htr`. Classify `v` (same for `v'`, with
   `mem_union_right`) by `cases v`:
   - `v = input idx`: `idx ∈ {idx} = p.wireSupport (input idx)` (`Program.wireSupport_input`), so
     `idx ∈ p.wireSupport (gate r)` (`hsupp`, `Finset.mem_union_left`). If `64 ≤ idx.val`, this is a
     witness of `G(gate r)`, contradicting `hr`. So `idx.val < 64`; put `i := ⟨idx.val, _⟩ : Fin 64`;
     `Fin.castAdd D i = idx` by `Fin.ext rfl`. Left alternative.
   - `v = gate j`: `j < r` from `hv j rfl` and `Fin.lt_def`. `¬G(gate j)`: a witness
     `t ∈ p.wireSupport (gate j)`, `64 ≤ t` lies in `p.wireSupport (gate r)` by `hsupp`, contradicting
     `hr`. By `by_cases O(gate j)`: if yes, `j ∈ G_obs c` (`Finset.mem_filter`, `mem_univ`);
     else `j ∈ G_const c`. Either way `j ∈ G_const c ∪ G_obs c` (`Finset.mem_union`). Right alternative.

   **(A2) Atoms.** Let `s ∈ F`. Then `s` is one of three atoms:
   (C) `s ∈ G_const c` and `∃ b, ∀ x, T x (gate s) = b`;
   (X) `∃ i j : Fin 64, ∀ x, T x (gate s) = (x_i ^^ x_j)`;
   (A) `∃ i j : Fin 64, ∀ x, T x (gate s) = (x_i && x_j)`.
   Proof. `s ∈ F` gives `s < r` and `s ∈ G_const ∪ G_obs`, so `¬G(gate s)` (both filters contain
   `¬G`). Apply A1 at `s`.
   - First disjunct (`supp = ∅`, constant `b`): `s ∈ G_const c` because both `O(gate s)` and
     `G(gate s)` need an element of the empty support (`Finset.notMem_empty`). Atom (C).
   - Second disjunct `⟨isXor', u, u', htr', hu, hu'⟩`. If `u = gate j'` with `j' < s` and
     `j' ∈ G_const ∪ G_obs`, then `j' < r` (`lt_trans`), so `j' ∈ F`; with `s ∈ F` and `hsmall`
     (`Finset.card_le_one.mp`) `j' = s`, contradicting `j' < s` (`lt_irrefl`). Hence
     `u = input (castAdd D i)`, likewise `u' = input (castAdd D j)`, and by
     `Program.trace_input`, `T x (gate s) = if isXor' then x_i ^^ x_j else x_i && x_j`.
     `cases isXor'`: `true` gives (X), `false` gives (A).

   **(A3) Gate `r`.** From `hr` (`Finset.mem_filter`): `O(gate r)` and `¬G(gate r)`. Apply A1 at `r`.
   The first disjunct is impossible: `O(gate r)` provides an element of the support, which is `∅`.
   So take `⟨isXor, v, v', htr, hv, hv'⟩`. Write `I(i)` for "argument `= input (castAdd D i)`"
   (then its trace is `x_i` by `Program.trace_input`) and `Gt(s)` for "argument `= gate s` with
   `s < r`, `s ∈ G_const ∪ G_obs`" (then `s ∈ F` by `Finset.mem_filter`). Case table (every row is
   closed by rewriting `htr` and a Bool identity: `Bool.xor_false`, `Bool.xor_comm`,
   `Bool.and_comm`, `Bool.xor_self`, `Bool.and_self`):

   | `isXor` | `v` | `v'` | `T x (gate r)` | output shape |
   |---|---|---|---|---|
   | xor | `I(i)` | `I(j)` | `x_i ^^ x_j` | S-aff `L = [i, j]`, `b = false` (`x_i ^^ (x_j ^^ false)`) |
   | and | `I(i)` | any `v'` | `x_i && T x v'` | S-and `i`, `Y := fun x => T x v'` |
   | and | any `v` (in `Gt(s)`) | `I(l)` | `T x v && x_l` | S-and `l`, `Y := fun x => T x v` (`Bool.and_comm`) |
   | xor | `I(l)` | `Gt(s)`, atom C(`b`) | `x_l ^^ b` | S-aff `L = [l]`, `b`; `b = true →` witness `s ∈ G_const`, `s < r` |
   | xor | `I(l)` | `Gt(s)`, atom X(`i,j`) | `x_l ^^ (x_i ^^ x_j)` | S-aff `L = [l, i, j]`, `b = false` |
   | xor | `I(l)` | `Gt(s)`, atom A(`i,j`) | `x_l ^^ (x_i && x_j)` | S-ax `(i, j, l)` (`Bool.xor_comm`) |
   | xor | `Gt(s)` | `I(l)` | `T x (gate s) ^^ x_l` | rewrite `Bool.xor_comm`, then the three rows above |
   | xor | `Gt(s)` | `Gt(s')` | `s = s'` (both in `F`, `card_le_one`): `V ^^ V = false` | S-aff `L = []`, `b = false` |
   | and | `Gt(s)` | `Gt(s')` | `s = s'`: `V && V = V` | by atom of `s`: C(`b`) → S-aff `[]`, `b` (witness `s`); X(`i,j`) → S-aff `[i,j]`, `false`; A(`i,j`) → S-and `i`, `Y := fun x => x_j` |

   All 2 × 2 × 2 combinations of (`isXor`, class of `v`, class of `v'`) appear. In every S-aff row
   `L.length ≤ 3`, and `b = true` occurs only in rows with an atom C gate `s`, which supplies
   `s ∈ G_const c` and `s < r`; when `b = false` the implication is vacuous (`Bool.false_ne_true`).
   The `foldr` unfolds definitionally: `[l, i, j].foldr f b = x_l ^^ (x_i ^^ (x_j ^^ b))`.

3. [s3] [LEMMA] obs_affine_ne_bit : an obs-affine form of at most four bits equals a high output bit `w_k` (`k ≥ 4`) only if `k = 4` and the constant term is `true`.

   ```lean
   theorem obs_affine_ne_bit (obs : u64 → u64) (hobs : DecObsProps obs)
       (L : List (Fin 64)) (hL : L.length ≤ 4) (b : Bool) (k : Fin 64) (hk : 4 ≤ k.val)
       (h : ∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) :
       k.val = 4 ∧ b = true
   ```
   (Statement verbatim from the parent blueprint "E1"; the sibling subtree
   `obsGates_three_high_card_le_one → obsGate_after_w4_not_high` may propose the same statement and
   then shares this node.)

   *Full proof.* Let `mask L := L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64`, and
   `gip := gf2InnerProduct`. In the run scaffold `gf2InnerProduct` is defined locally, so first
   reprove (template `Minecraft/Computability/CircuitIR.lean` lines 30-66, induction on
   `gf2DotAux`): `gf2Dot_zero : gip 0#m v = false`, `gf2Dot_xor : gip (u ^^^ w) v = gip u v ^^ gip w v`,
   `gf2Dot_unit : gip (twoPow n idx) v = v.getLsbD idx` (`idx : Fin n`).
   - (M1) `gip (mask L) v ^^ b = L.foldr (fun i acc => v.getLsbD i ^^ acc) b`. Induction on `L`.
     nil: `gip 0 v ^^ b = false ^^ b = b`. cons `i :: L`: `gip (twoPow i ^^^ mask L) v ^^ b =
     (v_i ^^ gip (mask L) v) ^^ b = v_i ^^ (gip (mask L) v ^^ b) = v_i ^^ foldr L b` (`Bool.xor_assoc`).
   - (M2) `(univ.filter (fun t : Fin 64 => (mask L).getLsbD t = true)).card ≤ L.length`. Induction:
     nil: `getLsbD_zero` makes the filter empty. cons: `(twoPow 64 i ^^^ m).getLsbD t =
     decide (i = t) ^^ m.getLsbD t` (`getLsbD_xor`, `getLsbD_twoPow`, `i < 64`), so if it is `true`
     then `t = i` or `m.getLsbD t = true`: filter ⊆ `insert i (filter m)`; `Finset.card_le_card` and
     `Finset.card_insert_le`.
   - (Sd) For `r : Fin 64` and `5 ≤ k < 64`: `(seed64 r).getLsbD k = decide (32 ≤ r.val)`. Unfold
     `seed64`. If `r < 32`: `getLsbD_ofNat` gives `decide (k < 64) && r.testBit k`, and
     `Nat.testBit_lt_two_pow` (`r < 32 = 2^5 ≤ 2^k`, `Nat.pow_le_pow_right`) gives `false`; and
     `decide (32 ≤ r) = false`. If `r ≥ 32`: `getLsbD_xor`, `getLsbD_allOnes` (`true`), and bit `k`
     of `r - 32 < 32` is `false`, so the bit is `true = decide (32 ≤ r)`.
   - Case `5 ≤ k.val`. Apply `hobs.lin_indep (mask L) b true`. Weight:
     `card ≤ |L| ≤ 4`, `b.toNat ≤ 1`, `true.toNat = 1`: total `≤ 6`. Condition at seed `r`, with
     `w := seed64 r`: `gip (mask L) (obs w) ^^ b = foldr = w_k` (M1, `h w`) `= decide (32 ≤ r)` (Sd),
     and `true && d = d`, so the expression is `d ^^ d = false` (regroup with `Bool.xor_assoc`).
     Conclusion `true = false` — contradiction (`exfalso` closes the goal).
   - Case `k.val = 4` (from `4 ≤ k` and `¬ 5 ≤ k`, `omega`). Apply
     `hobs.lin_indep (mask L ^^^ twoPow 64 4) (!b) false`. Weight: filter ⊆
     `insert ⟨4,_⟩ (filter (mask L))`, card `≤ 5`; `(!b).toNat ≤ 1`; `0`: total `≤ 6`. Condition at
     `w = seed64 r`, `o := obs w`: `gip (mask L ^^^ twoPow 4) o = gip (mask L) o ^^ o_4`;
     `gip (mask L) o = w_4 ^^ b` (M1 and `h w`, with `k.val = 4`); `o_4 = !w_4` (`hobs.low_eq4`). So
     the expression is `(w_4 ^^ b ^^ !w_4) ^^ !b ^^ (false && _) = true ^^ true = false`
     (finish by `cases w_4 <;> cases b <;> rfl`). Conclusion `!b = false`, i.e. `b = true`; with
     `k.val = 4` this is the goal.

4. [s4] [LEMMA] card57_obs_and_highBit : no function of the form `o_i ∧ Y` equals a high output bit.

   Existing node (another branch, in progress); DAG edge. Statement verbatim from
   `get_node_report`:
   ```lean
   theorem card57_obs_and_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val
   ```
   *Proof sketch.* `hobs.not_one_B1_16 i` gives `r₀ : Fin 16` with `o_i(W) = false` for
   `W := allOnes 64 ^^^ ofNat 64 r₀`. Bit `x ≥ 4` of `W` is `true ^^ r₀.testBit x = true ^^ false`
   (`r₀ < 16 ≤ 2^x`). The hypothesis at `W` reads `false && Y W = true`, contradiction.

5. [s5] [LEMMA] obs_and_xor_ne_bit : no function `(o_i ∧ o_j) ⊕ o_l` equals a high output bit.

   ```lean
   theorem obs_and_xor_ne_bit (obs : u64 → u64) (hobs : DecObsProps obs) (i j l k : Fin 64)
       (hk : 4 ≤ k.val)
       (h : ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val)
         = w.getLsbD k.val) : False
   ```
   (Statement verbatim from the parent blueprint "E3".)

   *Full proof.* Case `5 ≤ k.val`: `hobs.pair_not_imp_hi l i` gives `r` with
   `(o_l ^^ decide (32 ≤ r)) = true` and `o_i = false` at `w := seed64 r`. Then `h w` reads
   `(false && o_j) ^^ o_l = o_l = w_k = decide (32 ≤ r)` (by (Sd) as in s3), so
   `o_l ^^ decide (32 ≤ r) = false` (`Bool.xor_self`), contradiction. Case `k.val = 4`:
   `hobs.pair_not_imp_w4 l i` gives `r` with `(o_l ^^ w_4) = true` and `o_i = false` at
   `w := seed64 r`; `h w` gives `o_l = w.getLsbD 4`, so `o_l ^^ w_4 = false`, contradiction.

6. [s6] [ELEM] Glue: valuation along inverting guesses, then dispatch the three shapes.

   *Full proof.*
   - (OUT) For each `w`, `hinv w : ∃ g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w`.
     Put `gw w := Classical.choose (hinv w)`, `xw w := inputWires rs (obs w) (gw w)`. Applying
     `congrArg (fun bv => bv.getLsbD k.val)` to `Classical.choose_spec (hinv w)` and
     `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte]`, then
     `c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)` (`rfl`, §4.4) and `hout`:
     **(H)** `∀ w, c.program.trace gf2Interp (xw w) (gate r) = w.getLsbD k.val`.
     (Same pattern as `hbit`/`hlhs` in the root proof sketch.)
   - (IN) `xw w (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val` by `inputWires_castAdd`
     and `RawBits.toBits o = o` (`rfl` on `u64`, §4.4).
   - Apply s2 with `D := digitWidth rs` to `c r hr hsmall`; `rcases` the three shapes.
     * S-aff `⟨L, b, hL, hb, hf⟩`: for each `w`, `h w : L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val`
       is obtained from `(H) w` and `hf (xw w)`, after rewriting the folded function with
       (IN) (`simp only [inputWires_castAdd]` under the binder, or `funext` + `congrArg`).
       s3 with `hL.trans (by norm_num : 3 ≤ 4)` gives `⟨hk4, hbt⟩`; answer `⟨hk4, hb hbt⟩`.
     * S-and `⟨i, Y, hf⟩`: `exfalso`; apply `card57_obs_and_highBit obs hobs i k hk (fun w => Y (xw w))`;
       for each `w`, `((obs w).getLsbD i && Y (xw w)) = w.getLsbD k` by `(H) w`, `hf (xw w)`, (IN).
     * S-ax `⟨i, j, l, hf⟩`: `exfalso`; `obs_and_xor_ne_bit obs hobs i j l k hk` with `h w` from
       `(H) w`, `hf (xw w)` and (IN) three times.

## 4. Supporting Evidence & Positive Test Cases

**4.1 Structural check of s2 (exact disjunction) — `scratch/test_cases.py`, Part A.** All GF(2)
programs with 1, 2, 3 gates over 4 abstract obs inputs and 1 guess input (each gate `const 0/1`, or
`xor`/`and` of any two earlier wires, repetitions allowed). For every gate `r` that is obs-only and
satisfies `hsmall`, its truth table is tested against (S-aff with `|L| ≤ 3` and `b = 1` only if a
constant-support gate precedes `r`) ∨ (implies some `x_i`, i.e. `f = x_i ∧ f`) ∨ (S-ax).
Result: **559,552 (program, gate) pairs, 0 violations**; first matching shapes: aff 336,184,
and 216,600, ax 6,768.

**4.2 Controls (the hypotheses are necessary).** `scratch/control_no_const.py` drops the
"`b = 1` only after a constant gate" allowance: 1,128 violations (e.g. `r = xor(o_l, const 1)`).
`scratch/control_no_hsmall.py` drops `hsmall`: 2,496 violations (e.g. 3-gate cones
`o ⊕ o ⊕ o ⊕ o` or `(o∧o)∧(o⊕o)` shapes). So s2's statement is tight in both hypotheses.

**4.3 Semantic check on the real observation (Part B, exact `obsTable` from `Minecraft/Slop.lean`,
64 seeds).** Column of `w_k` equals `HI = decide (32 ≤ r)` for all 59 `k ≥ 5` (confirms (Sd)), and
`w_4 = col_4 ⊕ 1` (confirms `low_eq4`). E1: all affine forms with `|L| ≤ 4` (meet in the middle)
hitting a `w_k` column, `k ≥ 4`: exactly one, `('w4', b = 1, L = (4,))`, i.e. `o_4 ⊕ 1 = w_4` —
consistent with E1's conclusion `k = 4 ∧ b = true`. E2: for every `i` a seed with `w_k = 1`,
`o_i = 0` exists (both for `k ≥ 5` and `k = 4`). E3: `(o_i ∧ o_j) ⊕ o_l` hits no `w_k`, `k ≥ 4`
(262,144 triples, 0 hits). "ALL CHECKS PASSED".

**4.4 Statements elaborate (`scratch/probe.lean`, `import Minecraft.Slop`, `is_valid: true`).**
s2, A1, s3, s5 and the existing s1/s4 statements as `#check ∀ …`; all cited names
(`inputWires_castAdd`, `BitVec.getLsbD_ofFnLE` (`if h : i < n then f ⟨i,h⟩ else false`),
`Program.trace_input`, `Program.wireSupport_input` (`= {input}`), `Finset.card_le_one`
(`↔ ∀ a ∈ s, ∀ b ∈ s, a = b`), `Finset.card_insert_le`, `BitVec.getLsbD_ofNat/xor/allOnes/twoPow/zero`,
`Nat.testBit_lt_two_pow`, `Fin.lt_def`, `Bool.xor_comm/xor_self/and_self/and_comm/xor_false`,
`gf2Dot_xor/unit/zero`) exist; `RawBits.toBits o = o` and
`c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)` hold by `rfl`.

**4.5 Small worked instances.**
- s2 row "xor, `I(4)`, atom C(true)" with gate 0 = `const 1`, gate 1 = `xor(o_4, gate 0)`, `r = 1`:
  `F = {0}`, card 1; shape S-aff `[4]`, `b = true`, witness `s = 0 ∈ G_const`. Semantically
  `o_4 ⊕ 1 = w_4`, and E1 returns `k = 4 ∧ b = true` — the target's conclusion holds (`k = 4`,
  `s = 0`). This is the regime-1a configuration of the parent.
- s2 row "and, `Gt(s)`,`Gt(s)`, atom A": gate 0 = `and(o_1, o_2)`, gate 1 = `and(g0, g0)`:
  value `o_1 ∧ o_2`, S-and with `i = 1`, `Y = x_2`; E2 kills it.
- (Sd) at `r = 0`: `seed64 0 = 0`, bit 7 = 0 = `decide (32 ≤ 0)`; at `r = 33`:
  `seed64 33 = allOnes ^^^ 1`, bit 7 = 1 = `decide (32 ≤ 33)`.
- E1 weight bound at the worst case `|L| = 4`, `k = 4`: mask weight `≤ 5`, `c1 = !b ≤ 1`,
  `chi = 0`: `≤ 6` exactly the budget. Our use has `|L| ≤ 3`, so `≤ 5`.

**4.6 Why each child is massively easier than the target (audit 1B).**

| step | content | why much smaller |
|---|---|---|
| s1 | generic one-gate fact about `Program` | no Minecraft content; existing node |
| s2 | which Boolean functions a guess-free gate with `|F| ≤ 1` computes | no `obs`, no `hinv`, no `DecObsProps`, no BitVec; finite case table of 9 rows over an arbitrary input vector |
| s3 | one `lin_indep` instance per case (`k ≥ 5`, `k = 4`) | no circuits at all; two list inductions + one bit computation |
| s4 | one `not_one_B1_16` instance | 5-line semantic fact; existing node |
| s5 | one `pair_not_imp_hi/w4` instance per case | 5-line semantic fact |
| s6 | glue | `Classical.choose` + three `rcases` branches |

## 5. Adversarial Refutation & Falsification Attempts

1. **Constant gate that is not a `const` line** (`κ₀ = const 1`, `κ₁ = xor(κ₀, κ₀)`, both in
   `G_const`). If both precede `r`, `|F| ≥ 2`, `hsmall` fails — s2 not applicable, fine. If only
   `κ₁`-like gates could be in `F` alone: a non-`const` gate with empty support must read an earlier
   empty-support gate, which would also be in `F`; A2's second disjunct rules exactly this out
   (`j' ∈ F`, `j' = s`, contradiction). So an atom-C gate in `F` is always constant-valued (A1 first
   disjunct), never more.
2. **Repeated arguments** `xor(o_i, o_i) = 0`, `and(o_i,o_i) = o_i`, `xor(s,s) = 0`,
   `and(s,s) = s`: rows (xor, I, I) give S-aff `[i,i]`, `false`, which is the constant 0 (still an
   S-aff form; E1 then forces `b = true`, contradiction since `b = false` — correct, as `0 ≠ w_k`).
   `and(o_i,o_i)` is S-and. Covered by the 4.1 brute force (repetitions allowed).
3. **`r` itself a `const` line in `G_obs`?** Impossible: `const` has empty support, but `hr` gives
   `O(gate r)`. A3 handles this explicitly.
4. **Two different gate arguments `s ≠ s'` of `r`.** Both lie in `F` (each is `< r` and guess-free
   const/obs), so `hsmall` forces `s = s'`. Covered.
5. **Argument gate `s` of `r` with a guess input.** Impossible: `supp(gate s) ⊆ supp(gate r)`
   (A1, via `hsupp`), and `¬G(gate r)`.
6. **`k = 4` with constant only (`L = []`, `b = true`).** E1 claims `k = 4 ∧ b = true`, which is
   vacuously consistent (no `w` makes `true = w_4` for all `w`, but E1 does not need to say so); the
   target's conclusion then holds via the atom-C witness. Correct.
7. **Off-by-one in (Sd) at `k = 4`.** Bit 4 of `seed64 r` is not `decide (32 ≤ r)` (bit 4 of
   `r mod 32` varies), which is why `k = 4` always goes through `low_eq4`/`pair_not_imp_w4`, never
   (Sd). The case split `5 ≤ k` / `k = 4` is explicit in s3 and s5.
8. **Weight overflow in `lin_indep`.** Max used weight 6 (see 4.5). OK.
9. **`D = 0` (no guess inputs).** s2 is stated for all `D`; nothing uses `D > 0`.
10. **Is the target false for some legitimate `obs`?** Part B of 4.3 shows the target's
    hypotheses-to-conclusion implication is consistent with the real observation; the only
    surviving form is `o_4 ⊕ 1 = w_4`, which satisfies the conclusion.

No counterexample found.

## 6. Freshness & Anti-Recycling Audit

- First recorded planning pass on this node (0 proof attempts, 0 decomposition attempts, no §6
  retired subgoals, no §9 subtree, no own `findings.md` before this pass).
- No step restates the target. s2 is obs-free, s3/s4/s5 are circuit-free.
- Dependencies on unproved existing nodes, taken as `[LEMMA]` steps (DAG edges, not citations):
  `card57_gf2_gate_cases` (s1, needed by s2) and `card57_obs_and_highBit` (s4, needed by s6). Both
  statements copied verbatim from `get_node_report`.
- New nodes: `obsGate_small_cone_shapes` (s2), `obs_affine_ne_bit` (s3), `obs_and_xor_ne_bit` (s5);
  s3/s5 statements verbatim from the parent blueprint (E1/E3). The parent's E2
  (`obs_imp_ne_bit`) is replaced by the existing node `card57_obs_and_highBit` with the same
  content, to avoid proving it twice.

## 7. Open Risks

- **s2 case explosion in Lean.** 2 (`isXor`) × 2 × 2 argument classes × 3 atom kinds. Mitigation:
  prove A1 and A2 as separate `have`s/lemmas first; then the main case split is `rcases` on two
  A1 classes and the A2 atom. If too long, the s2 planner may split A1 off as its own node.
- **`foldr` rewriting under the binder in s6** (`x (Fin.castAdd _ i)` → `(obs w).getLsbD i`).
  `simp only [inputWires_castAdd]` should rewrite inside the lambda; otherwise prove the two folded
  functions equal by `funext i acc` and `congrArg`.
- **`gf2Dot_*` in the scaffold** (s3): must be reproved locally (≈ 30 lines, template known).
- **`Classical.choose` unfolding in (H)**: keep `gw` as a `have`-introduced function with its spec
  (`choose`/`choose_spec`, or `Classical.axiomOfChoice`-style `obtain ⟨gw, hgw⟩ : ∃ gw : u64 → Fin rs.prod, ∀ w, … := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩`).
- What would falsify the plan: an obs-only gate with `|F| ≤ 1` outside the three shapes. 4.1
  rules this out for all ≤ 3-gate programs on abstract inputs; A1-A3 prove it in general.
