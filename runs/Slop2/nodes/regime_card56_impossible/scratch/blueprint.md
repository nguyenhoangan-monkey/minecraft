# Blueprint: regime_card56_impossible
Revision: 2 (recovery revision; follows the proof recovered from git revision 103f043)

> **Instruction to the formal prover (read first).**
> A complete Lean proof of this node already exists. It was recovered by the user from git revision
> `103f043` and is saved byte-for-byte at
> `nodes/regime_card56_impossible/scratch/recovered_proof.lean`
> (sha256 `d5f446cc27fa018ad5984423ec85be3cbe0a61b3f6bf9bf11577ebf33ba88460`, 62834 bytes, identical to
> `proof_scaffold.lean` as it stood when this blueprint was written).
> **Start from `scratch/recovered_proof.lean`.** Do these four things:
> 1. Compare its `[START_IMMUTABLE_CONTEXT] … [END_IMMUTABLE_CONTEXT]` block with the current
>    `proof_scaffold.lean`. When this blueprint was written they were identical, and identical to the
>    immutable block of `regime_card57_impossible/proof_scaffold.lean`. If the scaffold has been
>    regenerated, keep the scaffold's immutable block and paste the recovered
>    `[START_DEFINITIONS]` and `[START_PROOF]` block contents into it unchanged.
> 2. Check the theorem header against §2 of `context.md`. It matches up to whitespace and one binder
>    rename (`hcap` → `_hcap`, because the hypothesis is unused). If the checker wants the exact binder
>    name, rename it back to `hcap`. That only costs an unused-variable linter warning.
> 3. Compile with `lean_verifier_tool_bin --target_name=regime_card56_impossible` and confirm that
>    the axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. The user reports this; it
>    has **not** been re-verified in this informal dispatch, because the informal role does not compile.
> 4. Submit it. **No new graph nodes.** The four helper lemmas below are proved in full inside the
>    DEFINITIONS block. They are local `[ELEM]` steps, not `[LEMMA]` children.
>
> Only if step 3 fails should you repair the proof locally, using the step-by-step mathematics
> below. Each step id names the Lean declaration (or the `have`) that carries it.

## 1. Statement

Let `obs : u64 → u64` satisfy `DecObsProps11`, let `rs` be a radix list with `∏ rs ≤ 2^58`, and let
`c` be a GF(2) circuit (gates `xor`, `and`, `const`) with `64 + D` inputs (`D = digitWidth rs`:
inputs `0..63` are the bits of `obs w`, inputs `64..64+D-1` are the digit bits of a guess
`g : Fin (∏ rs)`) and 64 outputs. Assume:
- `c` has at most 3 gates;
- `c` inverts `obs`: for every `w` there is a guess `g` such that the outputs equal the bits of `w`;
- the outputs are pairwise distinct wires;
- every output depends on at least one input;
- every output that reads only observation bits is one of bits `0..4`;
- exactly 56 outputs read only guess digits.

Then we reach a contradiction. The formal signature is exactly §2 of `context.md`. Two of its
hypotheses are unused: `hcap` (true but not needed) and the semantic content of `hnonconst`
beyond the partition count `hsum`.

**Calibration.** This is a finite but real theorem. It combines a counting argument (circuit shape)
with a semantic argument about Boolean functions on `u64` (no XOR or AND of "known" wires can equal
a high seed bit) and a mixed-radix capacity count. The comparable sibling `regime_card57_impossible`
needed a large tree. This node splits into four separable claims (structure, one-gate semantics,
fresh-digit exclusion, final count) plus the mixed-radix support bound. All five are already proved
in the recovered file, so no graph children are needed.

## 2. Strategy

The counts force the shape: `|S_obs| = 5`, `|S_mix| = |G_mix| = c.size = 3`, every gate is the
output of a distinct mixed bit `a, b, e ≥ 5`, and the 56 guess-only outputs are 56 distinct digit
inputs `J`. Call a Boolean function on seeds *t-known* if it has the form `s` or `s ⊕ o_i`, where
`s` vanishes on the lower seeds `0..31`, vanishes at `2^t`, and is constant on the upper seeds
`allOnes ^^^ r` (`r < 32`). Using only the pair-pattern fields of `DecObsProps11`, no AND with a
t-known argument and no XOR of two t-known wires equals `w_t` for `t ≥ 5`. So each of the three
gates must read a fresh digit `α ∉` (previous digits) satisfying `U_α = w_t ⊕ (obs bit or earlier
gate bit)`. That makes `59 ≤ D` digits. Then:
- if `α1` or `α2` contains an obs bit, an upper seed makes 58 digits true, which the strict
  mixed-radix bound (`58 < D` and `∏ ≤ 2^58`) forbids;
- otherwise 58 "pure seed" digits surject onto `Bool^58`, hence biject. Two lower seeds that differ
  only in `o_{i0}` then collide on all 58 coordinates but differ at `α0`.

No external source. The argument is the repository's own, recovered from 103f043.

## 3. Proof

All steps are `[ELEM]`: each has a complete Lean proof in `scratch/recovered_proof.lean`. The
mathematics below matches that proof line for line, so that a local repair is possible.

Notation: `w_k := w.getLsbD k`, `o_i(w) := (obs w).getLsbD i`, `U w j := digitBits rs (G w) j`.
Lower seed `L_r := BitVec.ofNat 64 r`. Upper seed `H_r := allOnes ^^^ BitVec.ofNat 64 r`
(`r : Fin 32`). Seed facts:
- **SF1**: `(L_r)_k = 0` for `k ≥ 5`, because `r < 32 ≤ 2^k` (`BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`).
- **SF2**: `(H_r)_k = 1` for `k ≥ 5`, by SF1 with `getLsbD_xor` and `getLsbD_allOnes`.
- **SF3/SF4**: `(2^t)_k = [k = t]` (`BitVec.getLsbD_twoPow`).

0. [s0a] [ELEM] pair_pattern_lo / pair_pattern_hi : for `i ≠ j` and any `bi, bj : Bool` there is `r : Fin 32` with `o_i(L_r) = bi ∧ o_j(L_r) = bj`, and likewise for `H_r`.

   Four cases on `(bi, bj)`: `(0,0)` is `pair_00_B*`, `(0,1)` is `pair_01_B* i j`, `(1,0)` is
   `pair_01_B* j i` with the components swapped, and `(1,1)` is `pair_11_B*`. **Partner trick**,
   used throughout: every `i : Fin 64` has some `i' ≠ i` (`1` if `i = 0`, else `0`). So
   prescribing a single bit `o_i = b` reduces to a pair pattern on `(i, i')`.

1. [s0b] [ELEM] digitBits_support_bound : for every `g : Fin (∏ rs)`, with `n := |trueBits rs g|` (number of digit bits equal to 1): `2^n ≤ ∏ rs`, and `n < digitWidth rs → 2^n < ∏ rs`.

   (a) For all `c, d`: `2^{#{i < c : d.testBit i}} ≤ d mod 2^c + 1`. Induction on `c`. The base case
   is `1 ≤ d mod 1 + 1`. Step: `d mod 2^{c+1} = d mod 2^c + 2^c·(d/2^c mod 2)` (`Nat.mod_pow_succ`).
   If bit `c` is 0, the count and the right side are unchanged. If bit `c` is 1, then
   `2^{n+1} = 2·2^n ≤ 2(d mod 2^c + 1) ≤ d mod 2^c + 2^c + 1`, since `d mod 2^c < 2^c`.
   (b) For a single radix `r` and `d < r`, with `C := clog₂ r`: `2^{n_d} ≤ d mod 2^C + 1 ≤ d + 1 ≤ r`.
   If `n_d < C` then `2^{n_d} < r` by `Nat.lt_clog_iff_pow_lt`.
   (c) Induction on `rs`. For `[]`: `n = 0` and `∏ = 1`, and the strict part is vacuous (`0 < 0` is
   false). For `r :: rs'`: put `P := ∏ rs'`. Then `0 < P` (otherwise `Fin (r·0)` is empty),
   `d := g / P < r`, and the true digits split as head block plus tail
   (`digitBits_cons_castAdd`/`_natAdd`, `Fin.sum_univ_add`): `n = n_d + n_tail`, where the tail is
   taken at `g mod P` (`Fin.modNat`). Multiply (b) by the IH to get `2^n ≤ r·P`. For strictness,
   `n < C + width(rs')` means either `n_d < C` (strict head times non-strict tail, with `P > 0`) or
   `n_tail < width(rs')` (non-strict head times strict tail, with `r > 0`).
   This supplies `hsupp` in the main theorem.

2. [s0c] [ELEM] hsum and hmixle (inside the main theorem) : `|S_obs| + |S_guess| + |S_mix| = 64` and `|S_mix| ≤ |G_mix|`.

   `hsum`: split `univ` by "uses obs", then each half by "uses guess". The class "uses neither"
   is empty because `hnonconst k` provides a support index `i`, which is `< 64` (obs) or `≥ 64`
   (guess). `hmixle`: a mixed output cannot be an input wire, since an input's support is the
   singleton `{idx}` and `idx` cannot be both `< 64` and `≥ 64`. So it is `gate r` with
   `r ∈ G_mix`. Then `c.outputs` (injective) maps `S_mix` into `gate '' G_mix`, and `gate` is
   injective.

3. [s1] [ELEM] card56_structure : under `c.size ≤ 3`, `hinj`, `hsum`, `hmixle`, `S_obs ⊆ {0..4}` and `|S_guess| = 56`, we have `c.size = 3`, `G_mix = univ`, `S_obs = {0,1,2,3,4}`, every gate `r` equals `c.outputs k` for some `k ∈ S_mix`, and there is `J : Finset (Fin D)` with `|J| = 56` such that the outputs in `S_guess` are exactly the digit inputs `Fin.natAdd 64 j` for `j ∈ J`.

   Counting: `|S_obs| ≤ 5` and `|S_mix| ≤ |G_mix| ≤ c.size ≤ 3`, with total 64 and `|S_guess| = 56`.
   This forces `|S_obs| = 5`, `|S_mix| = |G_mix| = c.size = 3` (omega). Then `G_mix = univ`
   (`Finset.eq_univ_of_card`) and `S_obs = {0..4}` (`Finset.eq_of_subset_of_card_le`). Mixed outputs
   are gates (as in s0c). The image of the 3 mixed outputs is a 3-element subset of the 3 gate wires,
   so it is all of them: every gate is a mixed output. A guess-only output is not a gate, since every
   gate is in `G_mix` and so uses obs. Hence it is `input idx` with `idx ≥ 64`, i.e.
   `input (natAdd 64 j)`. Define `J := {j | ∃ k ∈ S_guess, c.outputs k = input (natAdd 64 j)}`. Then
   `|J| = |S_guess| = 56` by `Finset.card_bij` (choose `j` for each `k`; injective by `hinj`;
   surjective by `Wire.input.inj` with `Fin.val_natAdd`).

4. [s2] [ELEM] mixed_gate_semantics : given inverting guesses `G` (`hG`) and `out : Fin c.size → Fin 64` with `c.outputs (out r) = gate r`, for each `r ∈ G_mix` there are `isXor` and argument functions `f, f'` with `w_{out r} = boolBin isXor (f w) (f' w)` for all `w`. Each argument is an obs bit `o_i`, an earlier gate bit `w_{out q}` (`q < r`), or a digit `U w j`, and at least one argument is an obs bit or an earlier gate bit.

   (i) Topological order: a wire `gate j` read by line `r` has `j < r`. Proof by induction on the
   `Program`, using `lines_gate_last`/`lines_gate_castSucc` and `Renaming.castSucc_apply`. (ii) T1:
   inversion gives `trace (c.outputs k) = w_k` (`BitVec.getLsbD_ofFnLE`). (iii) Support and value of
   `gate r` come from its line (`Program.lines_eval`). (iv) Classify each argument wire: `input ι`
   with `ι < 64` gives `o_ι` (`inputWires_castAdd`); `input ι` with `ι ≥ 64` gives a digit
   (`inputWires_natAdd`), and its support is `{ι}`, which does not use obs; `gate q` with `q < r`
   gives `w_{out q}` by T1 and `hout q`. (v) Case on the op. `const b` has arity 0, so the support is
   empty, contradicting "uses obs". For `xor` and `and` (arity 2), the support is the union of the
   two arguments' supports, so one argument uses obs, and by (iv) that argument is an obs bit or an
   earlier gate. `boolBin true = xor`, `boolBin false = and`.

5. [s3] [ELEM] gate_step_extra_wire : let `t ≥ 5`, `Gs` a set of bits each `≥ 5` and `≠ t`, `K` a set of digits each with a t-known certificate (`U_j = s` or `U_j = s ⊕ o_i` with `s(L_r) = 0`, `s(2^t) = 0`, `s(H_r) = ε` constant). Suppose `w_t = boolBin isXor (f w) (f' w)`, where each of `f, f'` is an obs bit, a bit in `Gs`, or a digit, and at least one is an obs bit or a bit in `Gs`. Then some `α ∉ K` has `U_α = w_t ⊕ o_i` or `U_α = w_t ⊕ w_g` (`g ∈ Gs`).

   Certificates (K1-K3). `o_i` is t-known (`s ≡ 0`). `w_g` for `g ∈ Gs` is t-known (`s = w_g`:
   SF1, SF3 since `g ≠ t`, and SF2 with `ε = 1`). Digits in `K` are t-known by hypothesis.
   **andF**: if `h` is t-known, `w_t = h ∧ h'` is impossible. If `h = s`, evaluate at `2^t`:
   `1 = 0 ∧ _`. If `h = s ⊕ o_i`, choose `r` with `o_i(H_r) = ε` (pair_pattern_hi with a partner).
   Then `h(H_r) = ε ⊕ ε = 0`, while `(H_r)_t = 1` by SF2.
   **xorF**: if `h, h'` are both t-known, `w_t = h ⊕ h'` is impossible.
   - Both pure: at `2^t`, `1 = 0 ⊕ 0`.
   - Exactly one has an obs part `o_k`: choose a lower seed with `o_k = 1`. There `w_t = 0` (SF1)
     but `h ⊕ h' = 1`.
   - Both have obs parts with `i = k`: at `2^t`, `1 = o_i ⊕ o_i = 0`.
   - Both have obs parts with `i ≠ k`: choose a lower seed with `o_i = 1, o_k = 0`. Then `0 = 1`.
   **core**: let `b` be the obs-or-`Gs` argument (it is t-known) and `a` the other one. For AND,
   andF gives a contradiction (AND is commutative). For XOR: if `a` is an obs bit, a `Gs` bit or a
   digit in `K`, xorF gives a contradiction. Otherwise `a = U_j` with `j ∉ K`, and
   `U_j = w_t ⊕ b`. Return `α := j`. Finally, `hobsUse` says which side is `b`; swap using
   commutativity if needed.

6. [s4] [ELEM] Assembly of the three gates (inside the main theorem) : there are distinct `a = out r0`, `b = out r1`, `e = out r2`, all `≥ 5` and outside `S_guess`, and digits `α0 ∉ J`, `α1 ∉ J ∪ {α0}`, `α2 ∉ J ∪ {α0, α1}` with `U_{α0} = w_a ⊕ o_{i0}`, `U_{α1} ∈ {w_b ⊕ o_{i1}, w_b ⊕ w_a}` and `U_{α2} ∈ {w_e ⊕ o_{i2}, w_e ⊕ w_a, w_e ⊕ w_b}`.

   `choose G hG using hinv`. A digit output `c.outputs k = input (natAdd 64 j)` gives
   `U_j = w_k` (`hdigit`). `choose out` on s1's gate clause; `out` is injective (`Wire.gate.inj`).
   Mixed outputs are not in `S_obs = {0..4}`, so `out r ≥ 5`, and they are not in `S_guess`. Gates
   have indices `r0, r1, r2` with values `0, 1, 2`.
   `step` = s2 composed with s3, where an earlier-gate argument `q < r` becomes `out q ∈ Gs`.
   - Gate 0: `Gs = ∅`, `K = J`. Each `j ∈ J` has certificate `s = w_k` (its guess output `k`;
     `k ≠ a` because `a ∉ S_guess`). The `Gs` branch is empty, so `U_{α0} = w_a ⊕ o_{i0}`.
   - Gate 1: `Gs = {a}`, `K = insert α0 J`. The certificate of `α0` is `s = w_a` in the form
     `s ⊕ o_{i0}` (`a ≠ b`).
   - Gate 2: `Gs = {a, b}`, `K = insert α1 (insert α0 J)`. The certificate of `α1` is `s = w_b` with
     form `s ⊕ o_{i1}`, or `s = w_b ⊕ w_a`: zero on lower seeds, zero at `2^e` (`a, b ≠ e`), and
     `ε = 1 ⊕ 1 = 0` on upper seeds.

7. [s5] [ELEM] card56_final_count : with `hprod`, `hsupp` (s0b), the data of s4, `hJ` (each `j ∈ J` equals `w_k` for some `k ∈ S_guess`), and `hcov` (each `k ∈ S_guess` has a digit equal to `w_k`): False.

   - **Width.** The 59 digits `J ∪ {α0, α1, α2}` are distinct, so `59 ≤ D`.
   - **Capacity.** No `g` has a set `T` of 58 true digits. Otherwise `58 ≤ n` and
     `2^n ≤ ∏ ≤ 2^58`, so `n = 58 < 59 ≤ D`. The strict half of s0b then gives `2^58 < ∏ ≤ 2^58`.
   - **upper(x, β, i).** If `U_β = w_x ⊕ o_i` with `x ≥ 5`, choose `r` with `o_{i0}(H_r) = 0` and
     `o_i(H_r) = 0` (pair_pattern_hi; use a partner if `i = i0`). At `H_r`: `U_β = 1 ⊕ 0`,
     `U_{α0} = 1 ⊕ 0`, and `U_j = w_k = 1` for `j ∈ J` (SF2, `k ≥ 5`). So 58 digits are true.
   - **Case A** (`α1` has an obs bit): apply upper to `insert α1 (insert α0 J)`, which has 58
     elements. Capacity gives a contradiction.
   - **Case B** (`α2` has an obs bit): apply upper to `insert α2 (insert α0 J)`, which has 58
     elements because `α2 ∉ insert α0 J`. Capacity gives a contradiction.
   - **Case C** (`U_{α1} = w_b ⊕ w_a` and `U_{α2} = w_e ⊕ w_x` with `x ∈ {a, b}`): define
     `P g := ((U-digit jk(k) of g)_{k ∈ S_guess}, digit α1, digit α2) ∈ Bool^56 × Bool × Bool`,
     which has cardinality `2^58`.
     - *Surjective*: for target `(y, e1, e2)`, take `w := ofFnLE` with `w_k = y_k` on `S_guess`,
       `w_b = e1`, `w_e = (x = b ? e2 ⊕ e1 : e2)`, and 0 elsewhere (so `w_a = 0`). This is
       consistent because `a, b, e` are pairwise distinct and outside `S_guess`. Then
       `P(G w) = (y, e1 ⊕ 0, w_e ⊕ w_x) = (y, e1, e2)`.
     - Since `2^58 ≤ ∏ ≤ 2^58` (`Fintype.card_le_of_surjective`), the cardinalities are equal and
       `P` is bijective (`Fintype.bijective_iff_surjective_and_card`).
     - Every lower seed maps to `(0, 0, 0)` (SF1 on bits `≥ 5`). Choose `r0, r1` with
       `o_{i0}(L_{r0}) = 0` and `o_{i0}(L_{r1}) = 1` (pair_pattern_lo with a partner). Injectivity
       gives `G L_{r0} = G L_{r1}`, but `U_{α0}` is `0 ⊕ 0 = 0` at `r0` and `0 ⊕ 1 = 1` at `r1`.
       Contradiction.

8. [s6] [ELEM] regime_card56_impossible : chain s0b, s0c, s1, s4 and s5. The `exact card56_final_count …` call closes the goal.

## 4. Supporting Evidence & Positive Test Cases

All produced by `scratch/evidence.py` (output reproduced):
- **E1** (s0b(a)): `2^{popcount_c(d)} ≤ d mod 2^c + 1` for `c ≤ 10`, `d < 3000`: **0 violations**.
- **E2** (s0b): the mixed-radix support bound (both halves), checked against a Python model of
  `digitBits` built from the shapes of `digitBits_cons_castAdd`/`_natAdd` (head block = low
  `clog₂ r` bits of `g / ∏ tail`; tail at `g mod ∏ tail`), for all `rs` with entries `1..9`, length
  `≤ 3`, and every `g`: **93,196 cases, 0 violations**.
- **E3**: `rs = [3, 5, 2^54]` has width `2 + 3 + 54 = 59` and product `15·2^54 < 2^58`. So
  `D ≥ 59` together with `∏ ≤ 2^58` is consistent, and the strict half of s0b is essential: without
  it Case A/B would not close.
- **E4** (Case C surjectivity): for `x ∈ {a, b}` and all `(e1, e2) ∈ Bool²`, the seed
  `w_a = 0, w_b = e1, w_e = (x = b ? e2 ⊕ e1 : e2)` gives `(w_b ⊕ w_a, w_e ⊕ w_x) = (e1, e2)`:
  **0 violations**.
- **E5** (andF/xorF): toy model on 65 test points (32 lower, 32 upper, `2^t`). Random obs tables are
  rejection-sampled to satisfy all pair-pattern fields; then random t-known `h, h'` are drawn.
  Neither `h ∧ w_t` (the most favourable partner) nor `h ⊕ h'` equals `w_t`:
  **4000 trials, 0 counterexamples**.
- **Mathlib/project names** used by the recovered proof were confirmed with a `#check` probe
  (`scratch/probe.lean`, `is_valid: true`): `Finset.card_insert_of_notMem`,
  `Finset.eq_empty_of_forall_notMem`, `Nat.lt_clog_iff_pow_lt`, `Nat.mod_pow_succ`,
  `Nat.testBit_eq_decide_div_mod_eq`, `Fintype.bijective_iff_surjective_and_card`,
  `Fintype.card_le_of_surjective`, `BitVec.getLsbD_ofFnLE`, `BitVec.getLsbD_twoPow`,
  `Nat.testBit_lt_two_pow`, `Finset.card_filter_add_card_filter_not`,
  `Cslib.Circuits.Program.{lines_eval, wireSupport_input, trace_input, lines_gate_last, lines_gate_castSucc}`,
  `Cslib.Circuits.Wire.Renaming.castSucc_apply`, `inputWires_natAdd`, `inputWires_castAdd`,
  `digitBits_cons_castAdd`, `digitBits_cons_natAdd`, `Nat.pow_le_pow_iff_right`, `Fin.sum_univ_add`,
  `Fin.sum_univ_castSucc`, `Finset.eq_of_subset_of_card_le`, `Finset.eq_univ_of_card`,
  `Finset.card_image_of_injective`, `Finset.card_bij`.
- **Signature check** (`scratch/compare_context.py`): the recovered theorem header equals §2 of
  `context.md` up to whitespace and `hcap → _hcap`. The recovered file contains no `sorry`. Its one
  `native_decide` occurrence is inside the immutable doc comment ("NO `native_decide`"), not in code.

## 5. Adversarial Refutation & Falsification Attempts

- **c.size < 3.** Then `|S_mix| ≤ |G_mix| ≤ 2` and `|S_obs| ≤ 5`, so the sum is `≤ 63 < 64`; omega
  closes it in s1. No gap.
- **A gate of type `const`.** Its support is empty, so it is not in `G_mix`, contradicting
  `G_mix = univ`. s2 handles this explicitly.
- **Two gates with the same output bit.** Impossible: `out` is injective because `c.outputs (out r) = gate r`.
- **`i0 = i` in upper; `i = k` in xorF.** Both handled: the first by a partner index, the second by
  evaluating at `2^t`.
- **`jk k` coinciding with `α1` or `α2` in Case C.** Harmless. `P` is just a function, and its
  surjectivity is proved coordinate by coordinate from equations that all hold for every `w`.
- **Strictness.** Without the strict half of `hsupp`, Cases A/B fail: E3 shows a width-59 radix list
  with product below `2^58`, where a guess with 58 true digits is not excluded by the non-strict
  bound alone. The recovered proof proves the strict half (s0b(b),(c)).
- **Field drift.** The 103f043 proof used fields `pair_pattern_lo/hi`, which no longer exist. The
  recovery re-derives them from the current `pair_{00,01,11}_B{0,1}` fields (s0a), so the proof
  uses only fields present in the current immutable `DecObsProps11`.
- **Statement drift.** The 103f043 statement assumed `hsum`, `hmixle` and `hsupp`. The current one
  does not, and the recovery proves all three inline (s0b, s0c).
- **Name clashes at assembly** (`scratch/name_clash.py`): no other node's scaffold declares
  `trueBits`, `pair_pattern_lo/hi`, `digitBits_support_bound`, `card56_structure`,
  `mixed_gate_semantics`, `gate_step_extra_wire` or `card56_final_count`.
  (`digitBits_allOnes_forcing_k` uses the name `digitBits_support_bound` only as a local `have`.)
  If assembly later reports a clash, rename locally, e.g. with a `card56_` prefix.

No counterexample to the target was found. The target is a consequence of a recovered,
user-reported kernel-checked proof.

## 6. Freshness & Anti-Recycling Audit

§6 of `context.md` lists no retired decompositions, and §9 has no live subtree. This plan proposes
**no** `[LEMMA]` children. The revision-1 formal decomposition (four subgoals with these names, see
`findings.md`) is not being re-proposed as graph nodes: those four statements are now proved inside
the DEFINITIONS block of the recovered file. No step cites an unproved sibling. §10 lemmas are not
needed.

## 7. Open Risks

- **Compilation under the current toolchain.** The user reports a successful check with axioms
  `propext, Classical.choice, Quot.sound`, but this informal dispatch did not re-run it. Fragile
  spots to look at first if it fails:
  - `simp` calls in s0b's induction step (`decide_false`/`ite_true` lemma names);
  - `hge5` (two `simp` calls followed by `omega`);
  - `show c.program.eval _ _ r = _` in s2, which relies on `trace (gate r)` unfolding to
    `program.eval`.
- **`_hcap` binder name**, if the submission checker compares the header textually (see the
  instruction box, step 2).
- **`set_option maxHeartbeats 4000000`** is in the immutable header. If the scaffold is regenerated
  without it, the large `simp`/`omega` blocks may need it locally.
