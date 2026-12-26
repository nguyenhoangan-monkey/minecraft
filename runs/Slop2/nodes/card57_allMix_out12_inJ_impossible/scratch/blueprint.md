# Blueprint: card57_allMix_out12_inJ_impossible
Revision: 1

## 1. Statement

Exactly the formal target (no deviation):

```lean
theorem card57_allMix_out12_inJ_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ m₀ : Fin 64} {isXor₀ : Bool}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (hm₀ : 5 ≤ m₀.val) (hm₀a : m₀ ≠ a) (hm₀b : m₀ ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD m₀.val))
    (hforceJ : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False
```

Plain mathematics. A 3-gate GF(2) circuit (gates 0, 1, 2, every gate both obs- and guess-using)
inverts `obs`: on input `(obs w, guess(w))` its outputs reproduce `w`. Output bit `a` is gate 1,
output bit `b` is gate 2 (`a ≠ b`, both `≥ 5`). Gate 0 evaluates to
`g0(w) := boolBin isXor₀ o_{i₀}(w) w_{m₀}` with `m₀ ≥ 5`, `m₀ ∉ {a, b}`. Every guess digit
`j ∈ J := guessInIndices c` (|J| = 57) equals a seed bit `w_m` with `m ≥ 5`, `m ∉ {a, b}`.
Either `D := digitWidth rs ≤ 58`, or "all digits in J equal 1 forces all digits outside J to be 0".
Contradiction.

Notation used throughout:
- `o_i(w) := (obs w).getLsbD i.val`, `w_t := w.getLsbD t.val`, `d_j(w) := W.digit w j`,
  `g0(w) := boolBin isXor₀ (o_{i₀} w) (w_{m₀})`.
- Test words: `B0(r) := BitVec.ofNat 64 r.val` and `B1(r) := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`
  for `r : Fin 32`; `Pa := BitVec.twoPow 64 a.val`; `Pb := BitVec.twoPow 64 b.val`.
- "`v` is before gate `n`" means `∀ k : Fin c.size, v = Wire.gate k → k.val < n`.

**Calibration.** This is a single finite case analysis of a fixed 3-gate topology: comparable to
the inline `s5` block of the parent `card57_allMix_impossible` (18 cases closed by one `first`
combinator over test words, already compiled), roughly twice its size. It is "one solid lemma"
with no genuinely separable mathematical claim: every step is a gate-unpacking plus evaluation at
one explicit test word. So the plan has **zero `[LEMMA]` children**; all steps are `[ELEM]` with
full proofs written below (~250-350 lines of Lean, most of the infrastructure copyable verbatim
from the compiled parent proof).

## 2. Strategy

Restriction method (gate elimination by evaluating at chosen inputs; cf. the standard
restriction technique in circuit lower bounds, e.g. the course notes
https://cs.uwaterloo.ca/~eblais/cs365/w26/formulas). (1) Gate 1 computes `w_a`; evaluating at
`B0`, `B1`, `2^a` kills every choice of gate-1 arguments except an XOR of an obs-using wire `P`
(`o_{i₁}` or gate 0) with a guess input `α₁ ∉ J`; this solves `d_{α₁} = w_a ⊕ P`.
(2) In the forcing branch, on `B1` every `J`-digit is 1, so `d_{α₁} = 0`, i.e. `P ≡ 1` on `B1`,
contradicted by `pair_00_B1` / `pair_11_B1`. (3) In the `D ≤ 58` branch, `α₁` is the only digit
outside `J`; on the restriction set `S_b := B0 ∪ {2^b}` every seed bit `t ≥ 5, t ≠ b` vanishes,
so every wire before gate 2 collapses to `0` or a single `o_q`, and no `AND`/`XOR` of two such
functions equals `w_b` on `S_b` (`w_b = 0` on `B0`, `= 1` at `2^b`). The plan follows the parent
blueprint's step `s4` sketch (`nodes/card57_allMix_impossible/scratch/blueprint.md`), but replaces
the parent's use of the linear barrier `obs_linear_ne_highBit` (via `lin_indep`) in case
`(G0, O i)` by a two-line `by_cases i₁ = i₀` with `pair_01_B0`, so **`lin_indep` is never used**.
Difficulty is mild and concentrated in Step A (`s3`, tagged `[CRUX]` only as the largest block).

## 3. Proof

All steps are `have`s inside the single theorem; no child nodes.

1. [s1] [ELEM] Infrastructure: copy the compiled helpers from the parent proof and add four bit/wire facts.

   Copy **verbatim** from the compiled proof of `card57_allMix_impossible`
   (`nodes/card57_allMix_impossible/proof_scaffold.lean`, the same text is reproduced in §3 of this
   node's `context.md`, lines ~217-345): `hboolBin_comm`, `hofNat_false`, `hallOnes_xor_true`,
   `htr_out`, `htr_obs`, `htr_guess`, `hinput_class`, `hwire_gate_lt`, `hgf2_nonempty`.
   The only change: there `W` was a `let` built from `hinv`; here `W` is the argument, and
   `htr_out` uses `W.eval_eq w` exactly the same way. Their statements:
   - `hofNat_false : ∀ (r : Fin 32) (k : Fin 64), 5 ≤ k.val → (B0 r).getLsbD k.val = false`
     (proof: `BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow` since `r < 32 = 2^5 ≤ 2^k`).
   - `hallOnes_xor_true : ∀ r k, 5 ≤ k.val → (B1 r).getLsbD k.val = true`
     (`BitVec.getLsbD_xor`, `getLsbD_allOnes`, then `hofNat_false`).
   - `htr_out : ∀ w (k : Fin 64), W.tr w (c.outputs k) = w.getLsbD k.val`.
   - `htr_obs : ∀ w i, W.tr w (.input (Fin.castAdd D i)) = o_i(w)`.
   - `htr_guess : ∀ w j, W.tr w (.input (Fin.natAdd 64 j)) = d_j(w)`.
   - `hinput_class : ∀ idx, (∃ i, idx = Fin.castAdd D i) ∨ (∃ j, idx = Fin.natAdd 64 j)`.
   - `hgf2_nonempty : ∀ r : Fin c.size, (wireUsesObs c (.gate r) ∨ wireUsesGuess c (.gate r)) →
      ∃ isXor v v', (v before r) ∧ (v' before r) ∧ supp(.gate r) = supp v ∪ supp v' ∧
      ∀ x, trace x (.gate r) = boolBin isXor (trace x v) (trace x v')`.

   New small facts (each 1-3 lines):
   - `htwoPow : ∀ k t : Fin 64, (BitVec.twoPow 64 k.val).getLsbD t.val = decide (k.val = t.val)`:
     `BitVec.getLsbD_twoPow` gives `decide (k.val < 64) && decide (k.val = t.val)`; `k.isLt` closes.
     Consequences: `Pa_a = true`; `Pa_t = false` for `t ≠ a` (as `Fin`, so `t.val ≠ a.val` by
     `Fin.ext`); likewise for `Pb`.
   - `hwa : ∀ w, W.tr w (.gate ⟨1,_⟩) = w_a` := `ha_out ▸ htr_out w a`;
     `hwb : ∀ w, W.tr w (.gate ⟨2,_⟩) = w_b` := `hb_out ▸ htr_out w b`.
   - `hnat_noObs : ∀ j (t ∈ supp (.input (Fin.natAdd 64 j))), ¬ t.val < 64`:
     `wireSupport_input` makes the support `{Fin.natAdd 64 j}`, whose value is `64 + j.val`.
   - Bool facts used repeatedly: from `x = (p ^^ d)` derive `d = (x ^^ p)` (case on the three
     Bools); `(x ^^ x) = false` (`Bool.xor_self`); `(x ^^ (x ^^ y)) = y`.

2. [s2] [ELEM] Values of the wires that can feed gate 1.

   Let `v` be before gate 1. Then exactly one of:
   - (O) `v = .input (Fin.castAdd D i)`, value `o_i(w)` (`htr_obs`);
   - (M) `v = .input (Fin.natAdd 64 j)` with `j ∈ J`: by `hJ`, `m` with `5 ≤ m`, `m ≠ a`, `m ≠ b`,
     value `w_m` (`htr_guess` + `hJ`);
   - (A) `v = .input (Fin.natAdd 64 j)` with `j ∉ J`: value `d_j(w)` (unknown);
   - (G0) `v = .gate k` with `k.val < 1`, hence `k = ⟨0,_⟩` (`Fin.ext`, omega), value `g0(w)` (`hg0`).
   (Case split: `cases v`; for `input idx` use `hinput_class idx` and `by_cases j ∈ J`.)

3. [s3] [ELEM] [CRUX] Step A — gate 1 is `P ⊕ d_{α₁}` with `α₁ ∉ J` and `P ∈ {o_{i₁}, g0}`.

   **Target of this step** (`hα₁`):
   `∃ α₁ : Fin D, α₁ ∉ J ∧ ((∃ i₁ : Fin 64, ∀ w, d_{α₁}(w) = (w_a ^^ o_{i₁}(w))) ∨ (∀ w, d_{α₁}(w) = (w_a ^^ g0(w))))`.

   **Unpack gate 1.** `hGmix ⟨1,_⟩` gives `wireUsesObs (.gate 1) ∧ wireUsesGuess (.gate 1)`.
   `hgf2_nonempty ⟨1,_⟩ (Or.inl _)` gives `isXor₁, u₁, v₁` before gate 1, `supp(.gate 1) = supp u₁ ∪ supp v₁`,
   and with `hwa`: `hgate1 : ∀ w, w_a = boolBin isXor₁ (W.tr w u₁) (W.tr w v₁)` (instantiate the
   trace equation at `x := W.env w`).

   **Orientation.** From `wireUsesObs (.gate 1)`: `t ∈ supp u₁ ∪ supp v₁` with `t.val < 64`.
   If `t ∈ supp u₁` apply the sub-claim `hP` below to `(P, V) := (u₁, v₁)`; if `t ∈ supp v₁`,
   apply it to `(P, V) := (v₁, u₁)` after rewriting `hgate1` with `hboolBin_comm`.

   **Sub-claim `hP`.** For wires `P, V` before gate 1 and `X : Bool`, if `∃ t ∈ supp P, t.val < 64`
   and `∀ w, w_a = boolBin X (W.tr w P) (W.tr w V)`, then the target `hα₁` holds.

   *Proof of `hP`.* By s2, `P` is (O) or (G0): an (M)/(A) wire is a `natAdd` input, excluded by
   `hnat_noObs`. So there is `pv : u64 → Bool` with `∀ w, W.tr w P = pv w` and either
   `pv = o_{i₁}` for some `i₁` (P is (O)) or `pv = g0` (P is (G0)). Write `y(w) := W.tr w V`.

   **(X = false, AND).** `w_a = pv(w) && y(w)` for all `w`. Evaluate at a `B1(r)` word where `pv = false`;
   there `w_a = true` (`hallOnes_xor_true r a ha`), so `true = false && y = false`:
   - `pv = o_{i₁}`: `r` from `hobs.pair_00_B1 i₁ i₁` (`o_{i₁}(B1 r) = false`).
   - `pv = g0`, `isXor₀ = false`: `r` from `pair_00_B1 i₀ i₀`: `g0 = (false && _) = false`.
   - `pv = g0`, `isXor₀ = true`: `r` from `pair_11_B1 i₀ i₀`: `o_{i₀} = true`, `w_{m₀} = true`
     (`hallOnes_xor_true r m₀ hm₀`), so `g0 = (true ^^ true) = false`.

   **(X = true, XOR).** `w_a = pv(w) ^^ y(w)`. Split on the s2 class of `V`:
   - **V = (O) `o_i`.**
     - `pv = o_{i₁}`: `w_a = o_{i₁} ^^ o_i`. If `i₁ = i`: RHS is `false` for every `w`; at `Pa`, LHS
       `= true`. If `i₁ ≠ i`: `r` from `pair_01_B0 i₁ i` (`o_{i₁} = false`, `o_i = true`) at `B0 r`:
       LHS `= false` (`hofNat_false r a ha`), RHS `= false ^^ true = true`.
     - `pv = g0`: `w_a = g0 ^^ o_i = o_i ^^ g0` (`Bool.xor_comm`); handled exactly as the case
       "`pv = o_{i₁}`, V = (G0)" below with `i₁ := i`.
   - **V = (M) `w_m`** (`m ≥ 5`, `m ≠ a`).
     - `pv = o_{i₁}`: `r` from `pair_11_B0 i₁ i₁` at `B0 r`: LHS `w_a = false`, RHS `= true ^^ w_m = true ^^ false = true`.
     - `pv = g0`, `isXor₀ = false`: at `Pa`: `w_{m₀} = false` (`m₀ ≠ a`), so `g0 = (o_{i₀} && false) = false`;
       `w_m = false` (`m ≠ a`); LHS `= true`, RHS `= false`.
     - `pv = g0`, `isXor₀ = true`: `r` from `pair_11_B0 i₀ i₀` at `B0 r`: `g0 = (true ^^ false) = true`,
       `w_m = false`; LHS `= false`, RHS `= true`.
   - **V = (A) `d_j`, `j ∉ J`.** SURVIVOR. Take `α₁ := j`. From `w_a = pv ^^ d_j` derive
     `d_j = (w_a ^^ pv)` for every `w`; give the left disjunct (`pv = o_{i₁}`) or the right disjunct (`pv = g0`).
   - **V = (G0) `g0`.**
     - `pv = o_{i₁}`, `isXor₀ = false`: `r` from `pair_11_B0 i₁ i₁` at `B0 r`: `g0 = (o_{i₀} && false) = false`,
       LHS `= false`, RHS `= true ^^ false = true`.
     - `pv = o_{i₁}`, `isXor₀ = true`: `w_a = o_{i₁} ^^ (o_{i₀} ^^ w_{m₀})`.
       If `i₁ = i₀`: RHS `= w_{m₀}` for every `w`; at `Pa`: LHS `= true`, RHS `= false` (`m₀ ≠ a`).
       If `i₁ ≠ i₀`: `r` from `pair_01_B0 i₁ i₀` at `B0 r`: LHS `= false`,
       RHS `= false ^^ (true ^^ false) = true`.
     - `pv = g0`: `w_a = g0 ^^ g0 = false` (`Bool.xor_self`); at `Pa`: LHS `= true`.

   Each refutation is "instantiate the hypothesis at one test word, rewrite the seed bits with
   `hofNat_false` / `hallOnes_xor_true` / `htwoPow` and the obs bits with the pair property, then `simp`".
   The parent's pitfall notes apply: rewrite obs-bit facts **before** `simp` (simp turns `getLsbD`
   into `[·]`), and in a `first | … | …` combinator give every branch the same bound names.

4. [s4] [ELEM] Step C(i) — the forcing branch of `hforceJ` is impossible.

   Assume `hzero : ∀ g, (∀ j ∈ J, digitBits rs g j = true) → ∀ e ∉ J, digitBits rs g e = false`.
   Take `α₁, pv` from s3. Fix `r : Fin 32`, `w := B1 r`. For every `j ∈ J`, `hJ` gives `m ≥ 5` with
   `d_j(w) = w_m = true` (`hallOnes_xor_true`). Since `d_j(w)` is by definition
   `digitBits rs (W.guess w) j`, `hzero (W.guess w) _ α₁ hα₁J` gives `d_{α₁}(w) = false`. With
   `d_{α₁}(w) = (w_a ^^ pv(w))` and `w_a = true`: `pv(w) = true` for every `r`. Contradiction:
   - `pv = o_{i₁}`: `r` from `pair_00_B1 i₁ i₁` gives `pv = false`.
   - `pv = g0`, `isXor₀ = false`: `r` from `pair_00_B1 i₀ i₀`: `g0 = false && _ = false`.
   - `pv = g0`, `isXor₀ = true`: `r` from `pair_11_B1 i₀ i₀`: `g0 = true ^^ true = false`.
   (This mirrors the parent's compiled `hzero` branch of s2, lines ~557-567 of the parent glue.)

5. [s5] [ELEM] Step C(ii).1 — under `hD : D ≤ 58`, `α₁` is the only digit outside `J`.

   `huniq : ∀ e : Fin D, e ∉ J → e = α₁`. Suppose `e ≠ α₁`. Then `e ∉ insert α₁ J`
   (`Finset.mem_insert`), so by `Finset.card_insert_of_notMem` twice,
   `(insert e (insert α₁ J)).card = 57 + 1 + 1 = 59`; `Finset.card_le_univ` gives
   `59 ≤ Fintype.card (Fin D) = D ≤ 58` (`Fintype.card_fin`); `omega`.

6. [s6] [ELEM] Step C(ii).2 — on `S_b` every wire before gate 2 is `0` or a single obs bit.

   Define `Sb (w : u64) : Prop := (∃ r : Fin 32, w = B0 r) ∨ w = Pb`.
   - `hSb_bit : ∀ w, Sb w → ∀ t : Fin 64, 5 ≤ t.val → t ≠ b → w_t = false`
     (B0: `hofNat_false`; Pb: `htwoPow` with `b.val ≠ t.val`). In particular `w_a = false`
     (`ha`, `hab`) and `w_{m₀} = false` (`hm₀`, `hm₀b`) on `Sb`.
   - `hcls2 : ∀ v before gate 2, ∃ q : Fin 64, (∀ w, Sb w → W.tr w v = false) ∨ (∀ w, Sb w → W.tr w v = o_q(w))`.
     Cases on `v`:
     - `.input (castAdd i)`: `q := i`, right (`htr_obs`).
     - `.input (natAdd j)`, `j ∈ J`: `hJ` gives `m ≥ 5`, `m ≠ b`, `d_j = w_m = false` on `Sb`; left.
     - `.input (natAdd j)`, `j ∉ J`: `j = α₁` (`huniq`), `d_{α₁} = (w_a ^^ pv) = (false ^^ pv) = pv` on `Sb`.
       `pv = o_{i₁}`: right with `q := i₁`. `pv = g0`: if `isXor₀ = false`, `g0 = (o_{i₀} && false) = false`, left;
       if `isXor₀ = true`, `g0 = (o_{i₀} ^^ false) = o_{i₀}`, right with `q := i₀`.
     - `.gate k`, `k.val < 2`: if `k.val = 0`, value `g0` (`hg0`), which on `Sb` is `false` (`isXor₀ = false`, left) or
       `o_{i₀}` (`isXor₀ = true`, right, `q := i₀`); if `k.val = 1`, value `w_a` (`hwa`), `false` on `Sb`, left.
       (`k = ⟨0,_⟩` / `⟨1,_⟩` via `Fin.ext` and omega.)

7. [s7] [ELEM] Step C(ii).3 — gate 2 cannot compute `w_b`.

   `hGmix ⟨2,_⟩` and `hgf2_nonempty ⟨2,_⟩` give `isXor₂, u₂, v₂` before gate 2 and, with `hwb`,
   `∀ w, w_b = boolBin isXor₂ (W.tr w u₂) (W.tr w v₂)`. Apply `hcls2` to `u₂` (`p, hf`) and `v₂` (`q, hg`).
   Facts: `Pb ∈ Sb` with `Pb_b = true`; `B0 r ∈ Sb` with `(B0 r)_b = false` (`hofNat_false r b hb`).
   Eight cases:
   - `hf` zero, `hg` zero (either gate): at `Pb`: `true = boolBin _ false false = false`.
   - `hf` zero, `hg = o_q`: AND: at `Pb`, `true = false && _`. XOR: `r` from `pair_11_B0 q q` at `B0 r`: `false = false ^^ true`.
   - `hf = o_p`, `hg` zero: AND: at `Pb`, `true = _ && false`. XOR: `r` from `pair_11_B0 p p`: `false = true ^^ false`.
   - `hf = o_p`, `hg = o_q`: AND: `r` from `pair_11_B0 p q`: `false = true && true`.
     XOR: if `p = q`: at `Pb`, `true = (o_p ^^ o_p) = false`; if `p ≠ q`: `r` from `pair_01_B0 p q`: `false = false ^^ true`.

8. [s8] [ELEM] Assembly.

   Obtain `hα₁` (s3). `rcases hforceJ with hD | hzero`: `hzero` → s4; `hD` → s5, s6, s7.

## 4. Supporting Evidence & Positive Test Cases

**Mechanical check of the full case table** (`scratch/check_cases.py`, exit 0, "ALL CASES PASS").
The script models every refutation abstractly: each test word fixes only what the blueprint uses
(B0: all seed bits `≥ 5` are 0; B1: all are 1; `Pa`/`Pb`: one seed bit 1; the pair property fixes
two obs bits; **every other obs bit is free**), enumerates every coincidence pattern of the
symbolic obs indices (`i₀, i₁, i, p, q`) consistent with the `by_cases` guards, and both `m = m₀`
and `m ≠ m₀`, and asserts the gate equation is false for every free assignment:

| Block | Cases | Result |
|---|---|---|
| s3 AND (P = O i₁ / G0 with isXor₀ = 0,1; V arbitrary) | 4 | PASS (56 assignments) |
| s3 XOR (O,O) with i₁ = i / i₁ ≠ i | 2 | PASS |
| s3 XOR (O,M), (G0,M) isXor₀ = 0,1 | 3 | PASS |
| s3 XOR (O,G0) and (G0,O), isXor₀ = 0; isXor₀ = 1 with i₁ = i₀ / i₁ ≠ i₀ | 6 | PASS |
| s3 XOR (G0,G0), isXor₀ = 0,1 | 2 | PASS |
| s4 forcing: pv = o_{i₁}, g0 (isXor₀ = 0,1) | 3 | PASS |
| s6 wire values on S_b (B0 and Pb) | all | PASS: every wire is 0 or o_q |
| s7 gate 2: (0,0) ×2 gates, (0,o_q), (o_p,0), (o_p,o_q) with p = q / p ≠ q | 9 | PASS |

**Concrete hand trace** (`a = 5`, `b = 6`, `m₀ = 7`, `m = 8`, `isXor₀ = true`):
- s3 XOR, V = (G0), `pv = o_{i₁}` with `i₁ = i₀`: `w_a = o ⊕ (o ⊕ w_7) = w_7`; at `Pa = 2^5 = 32`:
  `w_5 = 1`, `w_7 = 0`, so `1 = 0`. ✓
- s3 XOR, V = (M), `pv = g0`: at `B0 r` with `o_{i₀} = 1`: `w_5 = w_7 = w_8 = 0`, RHS `= (1 ⊕ 0) ⊕ 0 = 1 ≠ 0`. ✓
- s6/s7: on `Pb = 64`: `w_5 = w_7 = w_8 = 0`, `w_6 = 1`; on `B0 r` (`r < 32`): bits 5..63 all 0, so
  `w_6 = 0`. A gate-2 XOR of `0` and `o_q` must equal `0` on all of `B0`, but `pair_11_B0 q q` gives
  an `r` with `o_q = 1`. ✓

**Empirical validity of the hypotheses used.** Only the fields `pair_11_B0`, `pair_01_B0`,
`pair_00_B1`, `pair_11_B1` of `DecObsProps11` are used; all four were checked on all 64×64 index
pairs against the bit-exact `decorationObs 1 1` in the parent's
`nodes/card57_allMix_impossible/scratch/verify_allMix.py` (0 failures).

**Lean names probed** (`scratch/probe.lean`, all resolve with the expected shapes):
`BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`,
`BitVec.getLsbD_ofNat`, `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_xor`, `Nat.testBit_lt_two_pow`,
`Finset.card_le_card`, `Finset.card_le_univ`, `Finset.card_insert_of_notMem`, `Finset.card_pair`,
`Cslib.Circuits.Program.trace_input`, `Cslib.Circuits.Program.lines_eval`,
`Cslib.Circuits.Program.wireSupport_input`, `BitVec.getLsbD_ofFnLE`, `Bool.xor_comm`,
`Bool.xor_assoc`, `Bool.xor_self`, `Bool.and_comm`.

## 5. Adversarial Refutation & Falsification Attempts

1. **`D = 57` (J = everything).** Step A (s3) produces `α₁ ∉ J` without using `hforceJ`, so `D = 57`
   is refuted inside s3 automatically (no survivor exists). No step assumes `D = 58`.
2. **`pair_01` needs distinct indices.** Every use (`(O,O)`, `(O,G0)` with `isXor₀ = 1`, gate-2 XOR
   `(o_p, o_q)`) sits behind a `by_cases` on index equality; the equal branch collapses (`xor_self`)
   to a function refuted at `Pa` or `Pb`. Checked in the script with all coincidence patterns.
3. **`m = m₀`, `i = i₀`, `i₁ = i₀` in the non-guarded cases.** The script enumerates all coincidence
   patterns; every non-guarded refutation uses only `pair_00`/`pair_11` (valid for `i = j`) or test
   words `Pa`, `Pb` that never read obs bits.
4. **Gate 1 reading two unknown digits (A, A) or (A, M), (M, M).** Excluded before any evaluation:
   gate 1 uses obs, and natAdd inputs have support `{64 + j}` (`hnat_noObs`), so one argument is
   (O) or (G0). This is the only place mixedness of a gate beyond "non-constant" is used.
5. **Gate 2 reading a second unknown digit `e ≠ α₁`.** Only possible if `D ≥ 59`; in the `D ≤ 58`
   branch `huniq` forces `e = α₁`; in the forcing branch gate 2 is never examined.
6. **Gate 2 reading gate 1 or gate 0 twice / both.** Covered by `hcls2` (gate 1 ↦ 0 on `Sb`; gate 0
   ↦ 0 or `o_{i₀}`), and s7's eight cases are agnostic to which wire produced each shape.
7. **Is `isXor₀`'s guess input `m₀` itself relevant at `Pa`?** `m₀ ≠ a` is a hypothesis (`hm₀a`), used
   exactly in s3 `(G0, M)` with `isXor₀ = 0` and `(O, G0)` with `i₁ = i₀`. `m₀ ≠ b` (`hm₀b`) is used in
   s6. Dropping either makes those cases fail, so they are genuinely needed and are present.
8. **Hypothesis use audit.** Every hypothesis is used: `hcsize` (typing of gates 0..2 and `k.val < 2`
   enumeration), `hGmix` (gates 1, 2 non-constant; gate 1 obs-using), `hJcard` + `hD` (s5),
   `hJ` (s2, s4, s6), `ha`, `hb`, `hab`, `hm₀`, `hm₀a`, `hm₀b`, `ha_out`, `hb_out`, `hg0`, `hforceJ`.

## 6. Freshness & Anti-Recycling Audit

- §6 of context: no prior decomposition history; §5: 0 attempts. Nothing to recycle.
- No `[LEMMA]` steps at all, so no sibling is cited or depended on. The siblings
  `card57_allMix_gate0Out_D58_impossible`, `..._outJ_D58_and_impossible`, `..._outJ_D58_xor_impossible`
  are independent and not used.
- §10 lemmas are not needed (`digitBits_allOnes_forcing_k` was already consumed upstream into `hforceJ`).

## 7. Open Risks

- **Formalization volume, not mathematics.** s3 has ~13 leaf cases and s7 has 8; each is one test-word
  instantiation. Risk: `simp` normal-form drift (`getLsbD` ↦ `[·]`). Mitigation already documented in
  the parent findings: `rw` the obs/seed bit facts before `simp`, and use a `first | … | …` combinator
  with uniform bound names as in the parent's compiled s5 block.
- **Dependent `Fin c.size` literals** (`⟨1, by omega⟩` needs `hcsize` in scope). Gate identification
  `k.val < 2 → k = ⟨0,_⟩ ∨ k = ⟨1,_⟩` via `Fin.ext` + omega, as in the parent's `hcls` (`hk : k = ⟨0, hc0⟩`).
- **Orientation of s3** relies on `hgf2_nonempty`'s support equation; the swapped application needs
  `hboolBin_comm` on the hypothesis, which the parent glue already uses in the same way.
