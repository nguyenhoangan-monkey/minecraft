# Blueprint: card57_allMix_gate0Out_D58_impossible
Revision: 1

## 1. Statement

Notation: for `w : u64`, write `w_k := w.getLsbD k.val`, `o_i(w) := (obs w).getLsbD i.val`,
`J := guessInIndices c`, `D := digitWidth rs`, `T(w, v) := W.tr w v` (trace of wire `v` on
environment `W.env w`), `B0 r := BitVec.ofNat 64 r.val` and `B1 r := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`
for `r : Fin 32`, `2^k := BitVec.twoPow 64 k.val`.

Hypotheses (exactly the formal signature, nothing added or dropped):
- `obs` satisfies `DecObsProps11`; `c` is a GF(2) circuit with `c.size ≤ 3`, every gate mixed (`hGmix`);
- `W : InvWitness obs rs c` (so the circuit outputs `w` from `obs w` and guess `W.guess w`);
- `D ≤ 58`, `|J| = 57`; every `j ∈ J` has `m` with `5 ≤ m`, `m ≠ b`, `W.digit w j = w_m` for all `w`;
- output `a` (`5 ≤ a`) is gate 0; output `b` (`5 ≤ b`, `b ≠ a`) is gate `r_b` with `1 ≤ r_b`;
- `α₀ ∉ J` and `W.digit w α₀ = w_a ⊕ o_{i₀}(w)` for all `w`.

Goal: `False`. In words: with gate 0 already spent on `w_a`, no 1- or 2-gate continuation over the
available wires {`o_i`, `w_m` (m ≥ 5, m ≠ b), `w_a`, `w_a ⊕ o_{i₀}`} can compute `w_b`.

**Calibration.** This is one rigid configuration of a 3-gate circuit lower bound: a finite case
analysis (gate `r_b ∈ {1,2}`, each gate AND/XOR, each argument in one of 3 shapes or gate 1), closed by
three reusable barriers (AND-factor barrier, GF(2) linear barrier via `lin_indep`, and a
`B0 ∪ {2^b}` five-shape barrier). It is comparable to one of the `mixed_*` regime lemmas of
`Minecraft/Decoration/Example_1_0.lean` and strictly easier than the sibling `s4/s6/s7` configurations
(Gate 0 is fully solved here). I expect **no genuinely separable child**: every piece is a short,
local Boolean/bit computation; the plan is all `[ELEM]`/`[CITE]`, with helper lemmas placed in the
`-- [START_DEFINITIONS]` block (not graph children). Total formal size estimate: ~300–400 lines,
half of which (wire/gate infrastructure) can be copied verbatim from the compiled parent scaffold.

## 2. Strategy

Every wire available before gate 1 has one of three *shapes* (`IsC0`): an observation bit `o_i`, a
high seed bit `w_m` with `5 ≤ m ≠ b` (this includes gate 0 = `w_a`), or the extra digit
`w_a ⊕ o_{i₀}` (the unique guess input outside `J`, by `D ≤ 58`). Each shape is (i) never an AND-factor
of `w_b` (test words `B1`, `2^b`), (ii) GF(2)-affine in obs with weight ≤ 1 plus a "high part" that is
`p·[32 ≤ r]` on `seed64 r` and vanishes at `2^b`, so XORs of ≤ 5 shapes cannot equal `w_b` by
`lin_indep` (`GoodLin` barrier), and (iii) on `S_b = B0 ∪ {2^b}` equal to `0` or a single `o_p`.
Gate `r_b = 1` then dies by (i)/(ii); gate `r_b = 2` dies by (i) (AND at gate 2 forces both args to be
gate 1, reducing to the `r_b = 1` analysis), (ii) (XOR/XOR) or (iii) (XOR at gate 2 over AND at gate 1,
giving the five obs-only shapes `0, o_l, o_p⊕o_q, o_p∧o_q, (o_p∧o_q)⊕o_l` on `S_b`). The difficulty is
distributed over the three barriers; no step is a `[CRUX]` and no child node is needed. Source: the
parent blueprint `nodes/card57_allMix_impossible/scratch/blueprint.md` step s3 (reviewer-approved);
here the linear barrier is re-engineered as the closure predicate `GoodLin` (no lists).

## 3. Proof

All helper lemmas below should be stated in `-- [START_DEFINITIONS]` with a unique prefix (suggested
`g0D58_`) to avoid name clashes at assembly, parameterized over `obs`, `a`, `b`, `i₀` as needed. They use
only `DecObsProps11` fields, BitVec bit lemmas, `gf2Dot_*` (public in `Minecraft.Computability.CircuitIR`),
and the immutable-context definitions `seed64`, `boolBin`.

Verified names (all `#check`ed, `scratch/probe.lean`): `gf2Dot_zero : gf2InnerProduct 0#m v = false`,
`gf2Dot_xor : gf2InnerProduct (u ^^^ w) v = (gf2InnerProduct u v ^^ gf2InnerProduct w v)`,
`gf2Dot_unit : gf2InnerProduct (BitVec.twoPow n idx.val) v = v.getLsbD idx.val`,
`BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`,
`BitVec.getLsbD_ofNat : (ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`,
`BitVec.getLsbD_allOnes`, `BitVec.getLsbD_xor`, `BitVec.getLsbD_zero`, `Nat.testBit_lt_two_pow`,
`Finset.card_union_le`, `Finset.card_le_card`, `Finset.card_le_univ`, `Finset.card_insert_of_notMem`,
`Finset.card_singleton`, `Cslib.Circuits.Program.trace_input`, `Cslib.Circuits.Program.lines_eval`,
`Cslib.Circuits.Program.wireSupport_input`, `BitVec.getLsbD_ofFnLE`.

### Part A — bit facts

1. [s1] [ELEM] Bit facts. For `r : Fin 32`, `k : Fin 64` with `5 ≤ k.val`:
   (a) `(B0 r).getLsbD k.val = false`; (b) `(B1 r).getLsbD k.val = true`;
   (c) for `r : Fin 64`, `(seed64 r).getLsbD k.val = decide (32 ≤ r.val)`;
   (d) for `k, t : Fin 64`, `(2^k).getLsbD t.val = decide (k = t)`; in particular `(2^b)_b = true` and
   `(2^b)_t = false` for `t ≠ b`.

   (a): `getLsbD_ofNat` gives `decide (k < 64) && r.testBit k`; `r.val < 32 = 2^5 ≤ 2^k`
   (`Nat.pow_le_pow_right`), so `Nat.testBit_lt_two_pow` gives `false`. (Parent's compiled `hofNat_false`.)
   (b): `getLsbD_xor`, `getLsbD_allOnes` (`decide (k < 64) = true`), then (a): `true ^^ false = true`.
   (Parent's compiled `hallOnes_xor_true`.)
   (c): unfold `seed64`, split on `r.val < 32`. If `r < 32`: `seed64 r = ofNat 64 r.val`, value
   `false` exactly as in (a) (with `r.val < 32 ≤ 2^k`), and `decide (32 ≤ r.val) = false` (omega).
   Else `seed64 r = allOnes ^^^ ofNat 64 (r.val - 32)` with `r.val - 32 < 32`, value `true` as in (b), and
   `decide (32 ≤ r.val) = true`.
   (d): `getLsbD_twoPow`, `k.isLt`, and `decide (k.val = t.val) = decide (k = t)` (`Fin.ext_iff`).

### Part B — the three shapes and three barriers (pure `obs` lemmas)

Definition (may be a `def` in the definitions block, or inlined as an explicit disjunction):
```
IsC0 obs a b i₀ (f : u64 → Bool) : Prop :=
  (∃ i : Fin 64, ∀ w, f w = (obs w).getLsbD i.val) ∨
  (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w, f w = w.getLsbD m.val) ∨
  (∀ w, f w = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))
```
Standing assumptions for Part B: `hobs : DecObsProps11 obs`, `5 ≤ a.val`, `5 ≤ b.val`, `a ≠ b`.

2. [s2] [ELEM] **AND-factor barrier.** `IsC0 f → ¬ ∀ w, w.getLsbD b.val = (f w && Y w)` for any `Y : u64 → Bool`.

   Suppose `H : ∀ w, w_b = (f w && Y w)`.
   - `f = o_i`: `hobs.pair_00_B1 i i` gives `r : Fin 32` with `o_i(B1 r) = false`. `H (B1 r)`: LHS `= true`
     by s1(b) (`5 ≤ b`); RHS `= false && _ = false`. Contradiction.
   - `f = w_m` (`m ≠ b`): `H (2^b)`: LHS `true` (s1(d)); RHS `(2^b)_m && _ = false && _ = false` (s1(d), `b ≠ m`).
   - `f = w_a ⊕ o_{i₀}`: `hobs.pair_11_B1 i₀ i₀` gives `r` with `o_{i₀}(B1 r) = true`. `H (B1 r)`: LHS
     `true`; `f (B1 r) = true ^^ true = false` (s1(b) at `a`), RHS `false`. Contradiction.

3. [s3] [ELEM] **`GoodLin` predicate and closure.** Define
   ```
   GoodLin obs b (n : ℕ) (f : u64 → Bool) : Prop :=
     ∃ (M : u64) (h : u64 → Bool) (p : Bool),
       (Finset.univ.filter (fun i : Fin 64 => M.getLsbD i.val = true)).card ≤ n ∧
       (∀ w, f w = (gf2InnerProduct M (obs w) ^^ h w)) ∧
       (∀ r : Fin 64, h (seed64 r) = (p && decide (32 ≤ r.val))) ∧
       h (BitVec.twoPow 64 b.val) = false
   ```
   Write `wt M` for the filter cardinality. Facts:
   - (3a) `wt (M₁ ^^^ M₂) ≤ wt M₁ + wt M₂`: the filter of `M₁ ^^^ M₂` is a subset of
     `filter M₁ ∪ filter M₂` (if `(M₁ ^^^ M₂)_t = M₁_t ^^ M₂_t = true` then `M₁_t = true ∨ M₂_t = true`, by
     `getLsbD_xor` and `cases` on the two Bools), then `Finset.card_le_card` and `Finset.card_union_le`.
   - (3b) `wt (2^i) ≤ 1`: filter `⊆ {i}` by s1(d), then `card_le_card`, `card_singleton`.
     `wt 0#64 = 0`: filter is empty by `getLsbD_zero` (`simp`).
   - (3c) Atom `o_i`: `GoodLin 1 (fun w => o_i(w))` with `M = 2^i`, `h = fun _ => false`, `p = false`:
     `gf2Dot_unit` gives `gf2InnerProduct (2^i) (obs w) = o_i(w)`, `^^ false` by `Bool.xor_false`;
     seed clause `false = (false && _)`; `h (2^b) = false`.
   - (3d) Atom `w_m` (`5 ≤ m`, `m ≠ b`): `GoodLin 0 (fun w => w_m)` with `M = 0#64`, `h = fun w => w_m`,
     `p = true`: `gf2Dot_zero`, `Bool.false_xor`; seed clause is s1(c) and `(true && v) = v`;
     `h (2^b) = (2^b)_m = false` by s1(d).
   - (3e) Closure: `GoodLin n f → GoodLin n' g → GoodLin (n + n') (fun w => f w ^^ g w)` using
     `M = M₁ ^^^ M₂`, `h = fun w => h₁ w ^^ h₂ w`, `p = p₁ ^^ p₂`. Weight by (3a). Value:
     `f w ^^ g w = (G₁ ^^ h₁ w) ^^ (G₂ ^^ h₂ w) = (G₁ ^^ G₂) ^^ (h₁ w ^^ h₂ w)` (Bool AC, e.g. `cases`/
     `Bool.xor_assoc`/`Bool.xor_comm` or `revert; decide` on the four Bools) and `gf2Dot_xor`.
     Seed clause: `(p₁ && v) ^^ (p₂ && v) = ((p₁ ^^ p₂) && v)` (truth table, verified in §4).
     `h (2^b) = false ^^ false = false`.
   - (3f) Monotone: `n ≤ n' → GoodLin n f → GoodLin n' f` (weight `le_trans`). Extensional:
     `(∀ w, f w = g w) → GoodLin n f → GoodLin n g` (rewrite the value clause).
   - (3g) `IsC0 f → GoodLin 1 f`: `o_i` by (3c); `w_m` by (3d)+(3f); `w_a ⊕ o_{i₀}` by (3e) applied to
     (3d) at `m = a` (`5 ≤ a`, `a ≠ b`) and (3c) at `i₀` (weight `0 + 1 = 1`) — the closure produces
     literally `fun w => w_a ^^ o_{i₀}(w)`; then (3f) extensionality to `f`.

4. [s4] [ELEM] **Linear barrier.** `n ≤ 5 → GoodLin n f → ¬ ∀ w, w.getLsbD b.val = f w`.
   (Uses `hobs.lin_indep` and `5 ≤ b.val`.)

   Take `M, h, p` from `GoodLin` and suppose `H : ∀ w, w_b = f w`. For each `r : Fin 64` put
   `x := seed64 r`, `v := decide (32 ≤ r.val)`, `G := gf2InnerProduct M (obs x)`. Then
   `v = x_b` (s1(c), `5 ≤ b`) `= f x = G ^^ h x = G ^^ (p && v)`. The Bool identity
   `v = (G ^^ (p && v)) → (G ^^ false ^^ ((!p) && v)) = false` (truth table over `G, p, v`, §4) yields
   the `lin_indep` premise
   `∀ r, (gf2InnerProduct M (obs (seed64 r)) ^^ false ^^ ((!p) && decide (32 ≤ r.val))) = false`.
   The weight premise: `wt M + false.toNat + (!p).toNat ≤ 5 + 0 + 1 = 6`
   (`Bool.toNat_le` / `cases p`). `hobs.lin_indep M false (!p)` returns `M = 0` (and `!p = false`).
   Now `H (2^b)`: LHS `= true` (s1(d)); RHS `= gf2InnerProduct 0#64 _ ^^ h (2^b) = false ^^ false = false`
   (`gf2Dot_zero`). Contradiction.

5. [s5] [ELEM] **`S_b` five-shape barrier.** Let `Sb w := (∃ r : Fin 32, w = B0 r) ∨ w = 2^b` and
   ```
   SbVal f := (∀ w, Sb w → f w = false) ∨ ∃ p : Fin 64, ∀ w, Sb w → f w = (obs w).getLsbD p.val.
   ```
   (5a) `IsC0 f → SbVal f`: `o_i` → right, `p = i`. `w_m` (`5 ≤ m ≠ b`) → left: on `B0 r` by s1(a), at
   `2^b` by s1(d). `w_a ⊕ o_{i₀}` → right with `p = i₀`: `w_a = false` on `Sb` (same two facts at `a`),
   `false ^^ o_{i₀} = o_{i₀}`.

   (5b) `SbVal f₁ → SbVal g₁ → SbVal e → ¬ ∀ w, w.getLsbD b.val = ((f₁ w && g₁ w) ^^ e w)`.
   On `Sb`: `w_b = false` at every `B0 r` (s1(a)), `w_b = true` at `2^b` (s1(d)). Suppose `H`.
   Membership: `Sb (B0 r)` by `Or.inl ⟨r, rfl⟩`, `Sb (2^b)` by `Or.inr rfl`.
   - `f₁` zero on `Sb` (or `g₁` zero on `Sb`): then `∀ w ∈ Sb, w_b = e w`
     (`false && _ = false`, `_ && false = false`, `false ^^ x = x`).
     - `e` zero: at `2^b`, `true = false`.
     - `e = o_l`: `hobs.pair_11_B0 l l` gives `r` with `o_l(B0 r) = true`; at `B0 r`, `false = true`.
   - `f₁ = o_p`, `g₁ = o_q` on `Sb`:
     - `e` zero: `w_b = o_p && o_q` on `Sb`; `hobs.pair_11_B0 p q` gives `r` with both `true`:
       `false = true`.
     - `e = o_l`, `w_b = (o_p && o_q) ^^ o_l` on `Sb`. `by_cases hpl : p = l`.
       - `p ≠ l`: `hobs.pair_01_B0 p l hpl` gives `r`: `o_p = false`, `o_l = true`; at `B0 r`:
         `false = (false && o_q) ^^ true = true`.
       - `p = l` (subst), `by_cases hql : q = l`.
         - `q ≠ l`: `hobs.pair_01_B0 q l hql`: `o_q = false`, `o_l = true`; at `B0 r`:
           `false = (true && false) ^^ true = true`.
         - `q = l`: at `2^b`: `true = (o_l && o_l) ^^ o_l = false` (`Bool.and_self`, `Bool.xor_self`).

6. [s6] [ELEM] **Key lemma K (one gate over shapes).**
   `IsC0 f → IsC0 g → ¬ ∀ w, w.getLsbD b.val = boolBin X (f w) (g w)`.
   `cases X`: `boolBin false x y = (x && y)` — s2 with `Y = g`. `boolBin true x y = (x ^^ y)` — s3(3g) gives
   `GoodLin 1 f`, `GoodLin 1 g`, (3e) gives `GoodLin 2 (fun w => f w ^^ g w)`, s4 with `n = 2 ≤ 5`.

### Part C — circuit facts (copy from compiled parent scaffold)

7. [s7] [ELEM] Circuit infrastructure, copied verbatim from the compiled `card57_allMix_impossible`
   proof in `nodes/card57_allMix_impossible/proof_scaffold.lean` (lines ~269–400): `htr_out`
   (`T(w, c.outputs k) = w_k`, from `W.eval_eq` + `BitVec.getLsbD_ofFnLE`), `htr_obs`
   (`T(w, .input (Fin.castAdd D i)) = o_i(w)`), `htr_guess` (`T(w, .input (Fin.natAdd 64 j)) = W.digit w j`),
   `hinput_class` (every input index is `castAdd i` or `natAdd j`), `hwire_gate_lt` (a gate only reads
   strictly earlier gates), `hgf2_nonempty` (a gate `r` whose wire uses obs or guess is
   `boolBin isXor v v'` with `v, v'` reading only gates `< r`, for every environment `x`). In the parent
   these were built for a `W` defined by `choice`; here `W` is a hypothesis, and the proofs only use
   `W.eval_eq`, so they transfer unchanged. Gate mixedness: `(Finset.mem_filter.mp (hGmix r)).2.1` is
   `wireUsesObs c (.gate r)`, feeding `hgf2_nonempty r (Or.inl _)`. Specialize trace equations at
   `x := W.env w` to get `T(w, .gate r) = boolBin isXor (T(w, v)) (T(w, v'))`.

8. [s8] [ELEM] **Uniqueness of the outside digit.** `∀ j : Fin D, j ∉ J → j = α₀`.
   If `j ≠ α₀`, then `j ∉ insert α₀ J`, so `(insert j (insert α₀ J)).card = 57 + 2 = 59`
   (`Finset.card_insert_of_notMem` twice, with `hα₀`, `hJcard`), but it is `≤ Fintype.card (Fin D) = D ≤ 58`
   (`Finset.card_le_univ`). omega. (Same proof as `eq_of_two_notMem_of_card_le` in Example_1_0.lean.)

9. [s9] [ELEM] **Classification before gate 1.** For every wire `v` with
   `∀ k : Fin c.size, v = .gate k → k.val < 1`: `IsC0 obs a b i₀ (fun w => T(w, v))`.
   - `v = .input idx`, `idx = castAdd i`: first disjunct with `i` (`htr_obs`).
   - `idx = natAdd j`, `j ∈ J`: `hJ j` gives `m` with `5 ≤ m`, `m ≠ b`, `W.digit w j = w_m`; second disjunct
     (`htr_guess`).
   - `idx = natAdd j`, `j ∉ J`: `j = α₀` by s8; third disjunct by `htr_guess`, `hα₀_val`.
   - `v = .gate k`: `k.val < 1` so `k = ⟨0, hr0⟩` (`Fin.ext`); `T(w, .gate ⟨0,hr0⟩) = T(w, c.outputs a)`
     (rewrite `ha_out`) `= w_a` (`htr_out`); second disjunct with `m = a` (`ha`, `hab`).

10. [s10] [ELEM] **Classification before gate 2** (only used when `1 < c.size`). For `g1 := ⟨1, h1⟩` and
    every wire `v` with `∀ k, v = .gate k → k.val < 2`: either `∀ k, v = .gate k → k.val < 1` (hence
    `IsC0` by s9) or `v = .gate g1`. Proof: `cases v`; `input` → first; `gate k`: if `k.val = 0` first
    (any `k'` with `.gate k = .gate k'` has `k' = k`, `Wire.gate.inj`), else `k.val = 1`, `k = g1` by
    `Fin.ext`.

### Part D — main case analysis

11. [s11] [ELEM] **Gate `r_b`.** From `hGmix r_b` and s7: `X`, `u`, `v` with
    `∀ k, u = .gate k → k.val < r_b.val` (same for `v`) and, using `htr_out w b` and `hb_out`,
    `HB : ∀ w, w_b = boolBin X (T(w,u)) (T(w,v))`. Since `1 ≤ r_b.val < c.size ≤ 3`,
    `r_b.val = 1 ∨ r_b.val = 2` (omega).

12. [s12] [ELEM] **Case `r_b.val = 1`.** The bounds read `k.val < 1`, so s9 gives `IsC0` for `T(·,u)` and
    `T(·,v)`; s6 applied to `HB` gives `False`.

13. [s13] [ELEM] **Case `r_b.val = 2`.** Then `1 < c.size`; let `g1 := ⟨1, _⟩`. From `hGmix g1` and s7:
    `X₁`, `u₁`, `v₁` with bounds `< 1` and `HG1 : ∀ w, T(w, .gate g1) = boolBin X₁ (f₁ w) (g₁ w)`, where
    `f₁ := T(·,u₁)`, `g₁ := T(·,v₁)` are `IsC0` (s9). Apply s10 to `u` and to `v`, and `cases X`:
    - **`X = false` (AND at gate 2).**
      - `u` is before gate 1: `T(·,u)` is `IsC0`; s2 with `Y = T(·,v)` refutes `HB`.
      - `v` is before gate 1: rewrite `HB` with `Bool.and_comm`; s2 with `f = T(·,v)`, `Y = T(·,u)`.
      - `u = v = .gate g1`: `HB` becomes `w_b = G1 w && G1 w = G1 w` (`Bool.and_self`), and with `HG1`
        `∀ w, w_b = boolBin X₁ (f₁ w) (g₁ w)`; s6 refutes.
    - **`X = true` (XOR at gate 2).**
      - both before gate 1: s6 with `X = true` refutes `HB`.
      - `u = v = .gate g1`: `HB (2^b)` gives `true = G1 ^^ G1 = false` (`Bool.xor_self`, s1(d)).
      - exactly one equals `.gate g1`, the other `e := T(·, ·)` is `IsC0` (if it is `v = .gate g1`, first
        rewrite `HB` with `Bool.xor_comm`), so `∀ w, w_b = (G1 w ^^ e w)`. `cases X₁`:
        - `X₁ = true`: `∀ w, w_b = ((f₁ w ^^ g₁ w) ^^ e w)`. s3(3g)+(3e): `GoodLin (1+1+1) (fun w =>
          (f₁ w ^^ g₁ w) ^^ e w)`; s4 with `n = 3 ≤ 5` refutes.
        - `X₁ = false`: `∀ w, w_b = ((f₁ w && g₁ w) ^^ e w)`; s5(5a) gives `SbVal` for `f₁, g₁, e`;
          s5(5b) refutes.

All branches end in `False`. Exhaustiveness: `r_b ∈ {1,2}`; `X, X₁ ∈ Bool`; each argument of gate 2 is
before gate 1 or gate 1 (s10); the "exactly one is gate 1" branch covers both orders.

## 4. Supporting Evidence & Positive Test Cases

`scratch/test_cases.py` (uses the bit-exact Xoroshiro128++ `decorationObs 1 1` model copied from the
parent's `verify_allMix.py`; functions are encoded as bitmasks on the test set
`T = seed64 (= B0 ++ B1) ++ [2^b]`, exactly the words the proof evaluates at). Output:
```
[EVIDENCE] Bool identities (barrier rearrangement, closure) PASS
[EVIDENCE] single-bit B0/B1 non-constancy PASS
[EVIDENCE] a=5,b=6 exhaustive over all i0, all obs atoms: 37897472 configs, 0 survivors
[EVIDENCE] a=63,b=5: 2960740 configs, 0 survivors
[EVIDENCE] a=40,b=33: 2368592 configs, 0 survivors
```
"Configs" = every `r_b = 1` choice `boolBin X f g` with `f, g ∈ C0` (all 64 obs bits, every high bit
`m ≥ 5, m ≠ b`, and `w_a ⊕ o_{i₀}`), and every `r_b = 2` choice: gate-1 value from `C0 × C0 × {∧,⊕}`,
gate 2 over `(C0 ∪ {G1})²` (pairs inside `C0` are the `r_b = 1` check). No configuration agrees with
`w_b` on `T`, confirming both the target and that the test words used by the proof
(`B0`, `B1`, `seed64`, `2^b`) suffice. `2^a` is never needed.

Truth tables (also checked in the script):
- `v = G ⊕ (p ∧ v)` ⇒ `G ⊕ 0 ⊕ (¬p ∧ v) = 0`: rows `(G,p,v)`: (0,0,0) ok, (0,1,0) ok, (0,1,1) ok
  [v=1=0⊕1], (1,0,1) ok [1 = 1⊕0, then 1⊕1=0]; the other four rows violate the premise.
- `(p₁∧v) ⊕ (p₂∧v) = (p₁⊕p₂)∧v`: all 8 rows.

Small worked instance of s4 (the `X₁ = true` branch): `G1 = o_3 ⊕ (w_a ⊕ o_{i₀})`, `e = o_7`:
`M = 2^3 ⊕ 2^{i₀} ⊕ 2^7` (`wt ≤ 3`), `h = w_a`, `p = true`. On `seed64 r`, `w_b = v`, `h = v`, so `G = 0`
for all 64 seeds, i.e. `lin_indep` premise with `chi = !p = false`; it forces `M = 0`; at `2^b`,
`w_b = 1` but `f = 0 ⊕ (2^b)_a = 0`. (If `i₀ = 3`, `M = 2^7` and the same argument applies.)

## 5. Adversarial Refutation & Falsification Attempts

1. **`r_b = 2` with both gate-2 args equal to gate 1** (AND gives `G1`, XOR gives `0`): handled
   explicitly (AND reduces to s6, XOR dies at `2^b`). The S_b shape abstraction alone would lose the fact
   that both are the *same* AND gate (it would give `(o_p∧o_q) ⊕ (o_p'∧o_q')`, not covered); that is why
   the both-gate-1 case is split off before s5.
2. **Degenerate indices** `p = q`, `p = l`, `q = l`, `i₀ = i`: `pair_01_B0` is only invoked under an
   explicit `≠` hypothesis; the all-equal case `(o_l∧o_l) ⊕ o_l = 0` dies at `2^b`. In `GoodLin`, repeated
   indices just cancel in `M` (weight only decreases), so no distinctness is needed.
3. **`m = a` for a `J`-digit** (`hJ` gives only `m ≠ b`): every use of a high bit needs only
   `5 ≤ m` and `m ≠ b`; `m = a` is allowed throughout (and gate 0 is itself classified as `w_a`).
4. **`c.size = 2`**: then `r_b.val = 1` (s11 omega), s13 is never entered; gate `g1` is only built under
   `r_b.val = 2`, which gives `1 < c.size`.
5. **`D = 58` vs smaller**: s8 needs only `D ≤ 58`, `|J| = 57`, `α₀ ∉ J`; if `D = 58` then `J ∪ {α₀}`
   is everything; no `D = 58` equality is assumed.
6. **Weight budget in `lin_indep`**: largest use is `n = 3`, plus `chi = !p ≤ 1`, `c1 = false`: `4 ≤ 6`.
7. **Could gate 0 be read through an input wire with a different value?** Gate 0 is classified via
   `ha_out` and `htr_out` only; `hα₀_val` is used only for the guess input `α₀`. No circularity.
8. **Hypothesis `hGmix` needed?** Yes, only to know gates `r_b` and `1` are non-constant so that
   `hgf2_nonempty` applies (a constant gate would make `HB` constant, which also dies, but we avoid
   needing that case).
9. **Sanity on falsity**: exhaustive search in §4 found no surviving circuit; the target is not
   refutable under the real obs.

## 6. Freshness & Anti-Recycling Audit

- §5/§6 of context: 0 prior attempts, 0 retired decompositions; no `findings.md` existed for this node.
- No `[LEMMA]` steps: nothing can recycle a failed subgoal, and no unproved sibling is cited. The four
  §10 proved lemmas are not needed. Helper lemmas (s2–s6, s8) live in the definitions block, not the graph.
- The barrier structure is adapted from the reviewer-approved parent step s3; the linear barrier is
  reformulated as the closure predicate `GoodLin` instead of the parent's list-based
  `obs_linear_ne_highBit` to avoid list/foldr bookkeeping (no `obsMask` needed).

## 7. Open Risks

- s7 transfer: the parent's `htr_out`/`hgf2_nonempty` were proven inside a theorem where `W` was a
  `let`; here `W` is a variable. Their proofs use only `W.eval_eq`/`InvWitness` abbrevs, so they should
  compile unchanged, but the `show c.program.eval _ _ r = _` steps in `hgf2_nonempty` depend on the
  defeq `trace (.gate r) = eval r`, which held in the parent.
- s4: `hobs.lin_indep` expects the premise in the exact form
  `(gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false`; with
  `c1 = false` the prover must keep the literal `^^ false` (do not `simp` it away before `exact`).
- `simp` rewrites `getLsbD` into `[·]` notation (parent pitfall); `rw` the bit facts first.
- s3(3e): the value clause needs Bool reassociation of four terms; `cases` on the four Bools is safe.
