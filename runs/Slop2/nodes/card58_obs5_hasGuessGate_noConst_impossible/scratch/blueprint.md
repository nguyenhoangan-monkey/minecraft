# Blueprint: card58_obs5_hasGuessGate_noConst_impossible
Revision: 1

## 1. Statement

The target is verbatim §2 of the briefing (`card58_obs5_hasGuessGate_noConst_impossible`, conclusion `False`).
Plain mathematics: `c` is a GF(2) program with at most 3 gates (`const`/`xor`/`and` of earlier wires), 64 obs inputs `O_i(w) = (obs w)_i` and 58 guess inputs. It inverts `obs`, has no constant gates and at least one guess-only gate. Output bits 0..4 are obs-only and exactly one output bit `b` is mixed. `hzero` says that a seed which is zero on `S_guess c` makes every obs-free wire `false`. Only `pair_pattern_lo/hi`, `hsize`, `hinv`, `hobsEq`, `hmixCard`, `hGg`, `hGc0` and `hzero` are used.

Calibration: a finite case analysis over 3 gates, the same size as sibling `card58_obsLt5_hasGuessGate_impossible`. It splits into four separable pieces:
- one structural gate lemma (no obs),
- one gate-shape lemma (no obs, no witness),
- two bit-level kill lemmas (no circuit),
- plus glue.

## 2. Strategy

Choose inverting guesses `G`, and write `tr w v` for the trace of `v` at `inputWires rs (obs w) (G w)`. Because `b ≥ 5` and `b ∉ S_guess`, `hzero` applies at the seeds `2^b` and `lo r = ofNat r` (`r < 32`). So every obs-free wire is "ZoT" (zero on tests). The output gate `rO` of `b` reads obs bits, ZoT functions, or at most one other non-guess gate `j`. That gate has shape `O_p ⊙ O_q` if `j ∈ G_obs`, or `O_i ⊙ U` with `U` ZoT if `j ∈ G_mix`. Each resulting identity `w_b = F` is refuted on the seeds `2^b`, `lo r` and `hi r = allOnes ^^^ ofNat r` using only pair patterns. The single shape that pair patterns cannot refute, `(O_p ⊙ O_q) ⊙ O_l`, is excluded by support: it reads no guess, but `rO` must. The difficulty is spread across the pieces, so no step is tagged `[CRUX]`.

## 3. Proof

Notation:
- `boolBin_comm`: `cases x <;> simp [boolBin, Bool.xor_comm, Bool.and_comm]`.
- Bits of `2^b := BitVec.twoPow 64 b.val`: use `BitVec.getLsbD_twoPow`. Only bit `b` is set.
- Bits of `lo r := BitVec.ofNat 64 r.val`: use `getLsbD_ofNat` and `Nat.testBit_lt_two_pow`. Every bit `k ≥ 5` is false.
- Bits of `hi r := allOnes ^^^ lo r`: use `getLsbD_xor` and `getLsbD_allOnes`. Every bit `k` with `5 ≤ k < 64` is true.
- `U` is ZoT if `U(2^b) = false` and `U(lo r) = false` for all `r`.
- (H0-lo/hi): set `j := if i.val = 0 then 1 else 0`, so `j ≠ i`. Then `pair_pattern_lo/hi i j v false` gives an `r` with `O_i(lo r) = v` (resp. `O_i(hi r) = v`).

1. [s1] [LEMMA] gf2_gate_line_cases : for any gate `r` of `c : Gf2Circuit n m`, either (a) gate `r` has empty support and a constant trace, or (b) it is `boolBin isXor` of two wires `v, v'`, each with gate index `< r`, and its support is the union of theirs.
   ```lean
   lemma gf2_gate_line_cases {n m : ℕ} (c : Gf2Circuit n m) (r : Fin c.size) :
       (∃ b : Bool, c.program.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
         ∀ x : Fin n → Bool, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
       ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n c.size),
         (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k < r) ∧
         (∀ k : Fin c.size, v' = Cslib.Circuits.Wire.gate k → k < r) ∧
         c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
           c.program.wireSupport v ∪ c.program.wireSupport v' ∧
         ∀ x : Fin n → Bool, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
           boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v')
   ```
   Proof: copy the `wire_lt`, `hs` and `hv` blocks of the proved node `nodes/mixed_gate_semantics/proof_scaffold.lean`; they use `Program.lines_eval`. Then `generalize c.program.lines r = L; obtain ⟨op, ws⟩ := L; cases op`:
   - `const b`: the arity is 0, so the `biUnion` over `Fin 0` is `∅`.
   - `xor` / `and`: take `v := ws 0` and `v' := ws 1`. Prove the support equation with `ext t; simp [Fin.exists_fin_two]`. The value is `boolBin true/false` by `simp [boolBin, gf2Interp]`.

2. [s2] [LEMMA] lowGate_shape_of_below_guess : if every gate below `t` is in `G_guess c`, then:
   - a `t ∈ G_obs c` computes `boolBin isXor (x (castAdd p)) (x (castAdd q))`;
   - a `t ∈ G_mix c` computes `boolBin isXor (x (castAdd i)) (trace x u)` for some wire `u` with `¬ wireUsesObs c u`.
   ```lean
   lemma lowGate_shape_of_below_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) (t : Fin c.size)
       (hlow : ∀ j : Fin c.size, j < t → j ∈ G_guess c) :
       (t ∈ G_obs c → ∃ (isXor : Bool) (p q : Fin 64), ∀ x : Fin (64 + D) → Bool,
           c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate t) =
             boolBin isXor (x (Fin.castAdd D p)) (x (Fin.castAdd D q))) ∧
       (t ∈ G_mix c → ∃ (isXor : Bool) (i : Fin 64) (u : Cslib.Circuits.Wire (64 + D) c.size),
           ¬ wireUsesObs c u ∧ ∀ x : Fin (64 + D) → Bool,
           c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate t) =
             boolBin isXor (x (Fin.castAdd D i)) (c.program.trace gf2Interp x u))
   ```
   Proof: take `[s1]` as your own `[LEMMA]`, with the statement copied verbatim.
   - `t` uses obs, so the constant branch is impossible.
   - Classify each argument `a`:
     - (O) `a = input (castAdd i)`, with support `{castAdd i}`: it uses obs and does not use guess. This is the case `input ι` with `ι < 64`.
     - (F) `a` is obs-free and uses guess. This covers `input ι` with `ι ≥ 64`, and `gate k` with `k < t`, since then `k ∈ G_guess` by `hlow`.
   - Case `t ∈ G_obs`: `t` uses no guess, so neither argument is (F). Both are (O).
   - Case `t ∈ G_mix`: `t` uses obs, so some argument is (O). `t` uses guess, so some argument is (F). That gives one argument of each kind. Use `boolBin_comm` to put them in order.

3. [s3] [LEMMA] obs_pairGate_zeroOnTests_ne_highBit :
   ```lean
   lemma obs_pairGate_zeroOnTests_ne_highBit {obs : u64 → u64} (hobs : DecObsProps11 obs)
       (b : Fin 64) (hb : 5 ≤ b.val) (U : u64 → Bool)
       (hU2 : U (BitVec.twoPow 64 b.val) = false)
       (hUlo : ∀ r : Fin 32, U (BitVec.ofNat 64 r.val) = false)
       (isXor isXor' : Bool) (p q : Fin 64) :
       ¬ ∀ w : u64, w.getLsbD b.val =
         boolBin isXor (boolBin isXor' ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)) (U w)
   ```
   Proof. Write `Y := boolBin isXor' O_p O_q`.
   - `isXor = false`: at `2^b` the identity reads `true = Y && false`. Contradiction.
   - `isXor = true`: at every `lo r` it gives `Y(lo r) = false` (★).
     - and, `p ≠ q`: `pair_pattern_lo p q true true` contradicts ★.
     - and, `p = q`: then `Y = O_p`, and (H0-lo) contradicts ★.
     - xor, `p ≠ q`: `pair_pattern_lo p q true false` contradicts ★.
     - xor, `p = q`: then `Y ≡ false`, and at `2^b` the identity reads `true = U(2^b) = false`.

   Special case (K1): take `isXor' = false` and `p = q = i`. Then `boolBin false O_i O_i = O_i`, so `¬ ∀ w, w_b = boolBin isXor O_i(w) (U w)`.

4. [s4] [LEMMA] obs_mixChain_zeroOnTests_ne_highBit :
   ```lean
   lemma obs_mixChain_zeroOnTests_ne_highBit {obs : u64 → u64} (hobs : DecObsProps11 obs)
       (b : Fin 64) (hb : 5 ≤ b.val) (U0 X : u64 → Bool)
       (hU02 : U0 (BitVec.twoPow 64 b.val) = false)
       (hU0lo : ∀ r : Fin 32, U0 (BitVec.ofNat 64 r.val) = false)
       (isXor0 isXor1 : Bool) (i0 : Fin 64)
       (hX : (∃ l : Fin 64, ∀ w : u64, X w = (obs w).getLsbD l.val) ∨
         (X (BitVec.twoPow 64 b.val) = false ∧
           ∀ r : Fin 32, X (BitVec.ofNat 64 r.val) = false) ∨
         (∀ w : u64, X w = boolBin isXor0 ((obs w).getLsbD i0.val) (U0 w))) :
       ¬ ∀ w : u64, w.getLsbD b.val =
         boolBin isXor1 (boolBin isXor0 ((obs w).getLsbD i0.val) (U0 w)) (X w)
   ```
   Proof. Write `R0 := boolBin isXor0 O_i0 U0`.
   - Facts about `R0`:
     - If `isXor0 = false`, then `R0` vanishes at `2^b` and at every `lo r`.
     - If `isXor0 = true`, then `R0(lo r) = O_i0(lo r)`.
   - `isXor1 = false` (and):
     - `X = O_l`: at every `hi r`, `w_b = 1` forces `O_l(hi r) = 1`. (H0-hi) contradicts this.
     - `X` ZoT: at `2^b` the identity reads `1 = R0(2^b) && 0`. Contradiction.
     - `X = R0`: then `F = R0`. If `isXor0 = false`, evaluate at `2^b`. If `isXor0 = true`, then `O_i0 ≡ 0` on the `lo` seeds, which (H0-lo) contradicts.
   - `isXor1 = true` (xor):
     - `X = R0`: `F ≡ 0`, which fails at `2^b`.
     - `X` ZoT: at `2^b`, `R0(2^b) = 1`. That is impossible if `isXor0 = false`. If `isXor0 = true`, the `lo` seeds force `O_i0 ≡ 0`, which (H0-lo) contradicts.
     - `X = O_l` with `isXor0 = false`: `O_l ≡ 0` on the `lo` seeds, which (H0-lo) contradicts.
     - `X = O_l` with `isXor0 = true` and `i0 = l`: `F = U0`, which fails at `2^b`.
     - `X = O_l` with `isXor0 = true` and `i0 ≠ l`: `pair_pattern_lo i0 l true false` gives a `lo` seed where `F = 1` but `w_b = 0`.

5. [s5] [ELEM] Setup.
   - `choose G hG using hinv`.
   - `T1 : tr w (c.outputs k) = w.getLsbD k`, by `getLsbD_ofFnLE` as in `mixed_gate_semantics`.
   - `hobsIn : x_w (castAdd i) = (obs w).getLsbD i`, by `inputWires_castAdd` then `rfl`.
   - Take `b ∈ S_mix` from `hmixCard`. Then:
     - `b ∉ S_obs = {0..4}`, so `5 ≤ b`;
     - `b ∉ S_guess`;
     - `c.outputs b = gate rO` with `rO ∈ G_mix`, by the parent's `hmixGate` argument;
     - `hF : tr w (gate rO) = w_b`.
   - `hSg5 : ∀ k ∈ S_guess, 5 ≤ k`, because `k ∉ S_obs`.
   - `hZ`: for every obs-free `u`, `tr (2^b) u = false` and `tr (lo r) u = false`. This is `(hzero w (G w) (hG w) _).2 u hu`. The clear-bits hypothesis holds at `2^b` because every `k ∈ S_guess` has `k ≠ b`. It holds at `lo r` because every `k ∈ S_guess` has `k ≥ 5`.

6. [s6] [ELEM] Counting.
   - `hgate_card`: copy it verbatim from the parent scaffold.
   - Then `|G_obs| + |G_mix| ≤ 2`.
   - `hclass`: every gate lies in `G_guess`, `G_obs` or `G_mix`, because `G_const = ∅`.
   - `huniq`: any two gates `≠ rO` in `G_obs ∪ G_mix` are equal. Otherwise three distinct elements would sit in a disjoint union of card ≤ 2, which is impossible (`Finset.card_le_card`, `card_union_of_disjoint`).

7. [s7] [ELEM] Case A (every gate below `rO` is in `G_guess`).
   - `[s2].2 hrO` gives `w_b = boolBin isXor O_i (tr w u)` with `u` obs-free.
   - That function is ZoT by `hZ`, so (K1) gives the contradiction.

8. [s8] [ELEM] Case B (some `j < rO` with `j ∉ G_guess`).
   - By `hclass` and `huniq`, every non-guess gate `≠ rO` equals `j`.
   - `hlowj : ∀ j' < j, j' ∈ G_guess`.
   - Apply `[s1]` to `rO`. The constant branch contradicts the fact that `rO` uses obs.
   - Classify each argument as one of:
     - (O) an obs input;
     - (F) an obs-free wire, which is ZoT;
     - (J) `gate j`.
   - B-obs (`j ∈ G_obs`):
     - `[s2].1` gives `gate j = boolBin isXor' O_p O_q`.
     - Neither `gate j` nor an obs input uses guess. Since `rO` uses guess, some argument is (F); with `boolBin_comm`, call it `v'`.
     - `rO` uses obs, so `v` uses obs and is (O) or (J).
     - If `v` is (O), (K1) gives the contradiction. If `v` is (J), `[s3]` does.
   - B-mix (`j ∈ G_mix`):
     - `[s2].2` gives `gate j = R0 = boolBin isXor0 O_i0 U0`, with `U0` ZoT.
     - If either argument is `gate j`, use `boolBin_comm` and then `[s4]`, where `X` is the other argument: (O), (F) or (J).
     - Otherwise both arguments are (O) or (F). The guess-using argument is (F) and the other is (O), so (K1) applies.

9. [s9] [ELEM] Close with `by_cases hA : ∀ j, j < rO → j ∈ G_guess c`: `[s7]` handles the positive branch. In the negative branch, `push_neg` gives the `j` used in `[s8]`.

## 4. Supporting Evidence & Positive Test Cases

- **Probe.** `scratch/probe.lean` (`#check` only) compiled cleanly. Every name used above exists with the stated shape, including `getLsbD_twoPow = (decide (i<w) && decide (i=j))`, `getLsbD_ofNat`, `getLsbD_allOnes`, `Nat.testBit_lt_two_pow`, `inputWires_castAdd` and `Program.lines_eval`.
- **`scratch/check_kills.py`.** This is an abstract three-seed-family model with pair-pattern constraints, run over every index-equality pattern:

  | family | shapes | unrefuted |
  |---|---|---|
  | K1 | 8 | 0 |
  | K2 | 64 | 0 |
  | K3 | 192 | 0 |
  | control `(O_p⊙O_q)⊙O_l` | 256 | 24 survive |

  The control row shows that this shape really does need the support exclusion; pair patterns alone do not refute it.
- **`scratch/check_profiles.py`.** All 17 gate layouts fall into Case A, or into Case B with a unique `j` whose predecessors are all guess gates.

## 5. Adversarial Refutation & Falsification Attempts

- `p = q` and `i0 = l`: handled by separate degenerate branches.
- `v = v' = gate j`: handled by `[s4]` with `X = R0`.
- `gate j` reading `rO` or another non-guess gate: impossible by topological order and `huniq`.
- `hzero` preconditions at `2^b` and at `lo r`: both verified in `[s5]`.
- The H0 partner index always differs from `i`.
- The `hi`-seed bit `b` uses `5 ≤ b < 64`.
- No counterexample was found.

## 6. Freshness & Anti-Recycling Audit

- There are no prior attempts.
- All four lemma names were checked as absent from the graph.
- No unproved node is cited. `[s2]`'s prover should take `[s1]` as a DAG dependency.

## 7. Open Risks

- `[s1]`: turning a `Fin 2` `biUnion` into a binary union may need `ext; simp [Fin.exists_fin_two]`.
- `[s6]`: the insert-card lemma may be named `card_insert_of_notMem`; check it with `#check`.
- The glue in `[s7]`–`[s9]` is long, an estimated 150–200 lines.
