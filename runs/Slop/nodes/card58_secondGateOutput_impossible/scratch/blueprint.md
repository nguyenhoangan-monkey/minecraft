# Blueprint: card58_secondGateOutput_impossible
Revision: 1

## 1. Statement

Let `obs : u64 → u64` satisfy `DecObsProps obs`, `rs : List ℕ`, `D := digitWidth rs`, and
`c : Gf2Circuit (64 + D) 64` with `CircuitInverts obs rs c` and `c.outputs` injective. Assume
`|S_guess c| = D`, `S_obs c = {0,1,2,3}`, `G_guess c = ∅` (card 0), gates `r₀, r₁` with
`r₀.val = 0`, `r₁.val = 1`, both in `G_mix c` (each uses an obs input and a guess input), and an
output `a` with `c.outputs a = .gate r₁`. Goal: `False`. This is exactly the formal target (no
deviation). `c.size` is not fixed; only gates 0 and 1 are inspected.

**Calibration.** A bounded local case analysis on two gates of a GF(2) straight-line program, the
same size as the already-compiled glue of `mixed_regime_card57_impossible` (which inspects the same
two gates under almost the same hypotheses) plus a Boolean case table comparable to the sibling
child `card57_gate1_extra`. Separable claims: (i) a generic guess-input coverage fact
(cardinality), (ii) the generic gate-shape fact (already a node), (iii) two `DecObsProps`
consequences (already nodes), (iv) one circuit-free Boolean case table. The circuit plumbing that
glues them is an `[ELEM]` step with a compiled precedent. Five children, one of which is new and
carries the case analysis.

## 2. Strategy

Fix the inversion witness `gw w`; every wire becomes a Boolean function of `w`, and output `k`
evaluates to `w_k := w.getLsbD k`. Because `G_guess = ∅`, every guess-only output is a guess input,
and `|S_guess| = D` plus injectivity makes these outputs **cover** every guess input: each guess
value `U w j := digitBits rs (gw w) j` equals `w_m` for some `m ∈ S_guess`, so `m ≥ 4` and `m ≠ a`.
Gate 0 reads two inputs, hence is `o_{i₀} op₀ U_{j₀}`; gate 1 reads inputs and gate 0 and equals `w_a`.
Every resulting identity is killed by one of four mechanisms: evaluate at `twoPow 64 a` (only bit
`a` set), restrict to `B0[:16] = {ofNat 64 r : r < 16}` (all bits ≥ 4 vanish, so some obs bit
would vanish identically, contradicting `not_zero_B0_16`), the AND lemma `card57_obs_and_highBit`,
or the pair lemma `card57_obs_pair_highBits`. This follows the parent blueprint's `[s9]` sketch
(`nodes/mixed_regime_card58_impossible/scratch/blueprint.md`) and completes it. The difficulty is
the case table, isolated circuit-free in s5 (`[CRUX]`).

## 3. Proof

### Notation
`w_k := w.getLsbD k`, `o_i(w) := (obs w).getLsbD i`. `X w := inputWires rs (obs w) (gw w)`.
`tw := BitVec.twoPow 64 a.val`; `b0 r := BitVec.ofNat 64 r.val` for `r : Fin 16`.

**Bit facts** (one-liners, verified names by `#check`):
- (T1) for `k : Fin 64`: `(BitVec.twoPow 64 a.val).getLsbD k.val = decide (a.val = k.val)`
  (`BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`, `a.isLt`).
  So `tw_a = true` and `tw_m = false` for `m ≠ a` (`Fin.val_ne_of_ne` / `Fin.ext`).
- (T2) for `r : Fin 16`, `k : Fin 64`, `4 ≤ k.val`: `(BitVec.ofNat 64 r.val).getLsbD k.val = false`
  (`BitVec.getLsbD_ofNat : (ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`, then
  `Nat.testBit_lt_two_pow` with `r < 16 = 2^4 ≤ 2^k`, `Nat.pow_le_pow_right`).

### Steps

1. [s1] [LEMMA] guess_inputs_cover : injective outputs that are guess inputs, if there are `D` (resp. `D − 1`) of them, hit every guess input (resp. every guess input but one).

   Statement copied verbatim from the parent blueprint's `[s3]` (so siblings that copy it share one node):
   ```lean
   theorem guess_inputs_cover {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs) (T : Finset (Fin 64))
       (hT : ∀ k ∈ T, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)) :
       (T.card = D → ∀ j : Fin D, ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j)) ∧
       (T.card + 1 = D → ∃ j₀ : Fin D, ∀ j : Fin D, j ≠ j₀ →
           ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))
   ```
   *Proof sketch.* `classical`. `Cov := Finset.univ.filter (fun j : Fin D => ∃ k ∈ T, c.outputs k = .input (Fin.natAdd 64 j))`,
   `ι j := Wire.input (Fin.natAdd 64 j)`; `ι` is injective (`Wire.input.inj`, `Fin.natAdd` injective:
   compare `.val`). By `hT`, `T.image c.outputs ⊆ Cov.image ι` (for `k ∈ T`, `hT` gives `j` with
   `c.outputs k = ι j`, and that `j ∈ Cov` with witness `k`). Hence
   `T.card = (T.image c.outputs).card` (`Finset.card_image_of_injective _ hinj`)
   `≤ (Cov.image ι).card` (`Finset.card_le_card`) `≤ Cov.card` (`Finset.card_image_le`).
   (i) If `T.card = D`: `Cov.card ≥ D = Fintype.card (Fin D)` and `Cov.card ≤ D`
   (`Finset.card_le_univ`), so `Cov = univ` (`Finset.eq_univ_of_card`); membership of `j` in `Cov`
   is the claim. (ii) If `T.card + 1 = D`: `(univ \ Cov).card = D − Cov.card ≤ 1`
   (`Finset.card_univ_sdiff`, `Fintype.card_fin`, omega). If it is 0, `Cov = univ` and take
   `j₀ := ⟨0, by omega⟩` (`D ≥ 1`). If it is 1, `Finset.card_eq_one` gives `univ \ Cov = {j₀}`; for
   `j ≠ j₀`, `j ∉ univ \ Cov`, so `j ∈ Cov`. Only part (i) is used here; part (ii) is kept verbatim
   for the sibling `card58_oneGuessGate_impossible`.

2. [s2] [LEMMA] card57_gf2_gate_cases : every gate of a Gf2 program is either a constant with empty support, or an xor/and of two wires that are inputs or strictly earlier gates, with support the union of theirs.

   **Existing node (unproved, dependency edge, not a citation)**; statement copied verbatim from
   `get_accessible_nodes`:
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
   *Proof sketch* (from `nodes/mixed_regime_card57_impossible/scratch/blueprint.md` `[s4]`):
   `Program.lines_eval` for the value, the same with `supportInterpretation` for the support,
   induction on the program with `Program.lines_gate_last` / `lines_gate_castSucc` for the order fact;
   then `cases` on the op (`const` ↦ arity 0, empty biUnion; `xor`/`and` ↦ `wires 0`, `wires 1`).

3. [s3] [LEMMA] card57_obs_and_highBit : an AND with an obs bit never equals a high bit.

   **Existing node**, statement verbatim:
   ```lean
   theorem card57_obs_and_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val
   ```
   *Proof sketch.* `hobs.not_one_B1_16 i` gives `r` with `o_i = false` at
   `w := allOnes 64 ^^^ ofNat 64 r`; there LHS `= false`, RHS `= w_x = true` (bit `x ≥ 4` of `w` is 1).

4. [s4] [LEMMA] card57_obs_pair_highBits : no XOR of two obs bits equals `w_a ⊕ w_b` for distinct `a, b ≥ 4`.

   **Existing node**, statement verbatim:
   ```lean
   theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
         ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
           (w.getLsbD a.val ^^ w.getLsbD b.val)
   ```
   *Proof sketch* (card57 blueprint `[s3]`): `i₀ = i₁` ⇒ evaluate at `twoPow 64 a`; otherwise
   `hobs.lin_indep` with `mask = e_{i₀} ⊕ e_{i₁}` (`a, b ≥ 5`) or `e_{i₀} ⊕ e_{i₁} ⊕ e_4`,
   `c1 = chi = true` (one of `a, b` is 4).

5. [s5] [LEMMA] [CRUX] card58_gate01_table : the circuit-free case table for "gate 0 = `o_{i₀} op₀ U_{j₀}`, gate 1 built from gate 0, obs bits and guess bits, gate 1 = `w_a`" is contradictory.

   ```lean
   theorem card58_gate01_table (obs : u64 → u64)
       (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
       (hPair : ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
         ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
           (w.getLsbD a.val ^^ w.getLsbD b.val))
       (hB0 : ∀ i : Fin 64, ∃ r : Fin 16,
         (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true)
       {D : ℕ} (U : u64 → Fin D → Bool) (a : Fin 64) (ha : 4 ≤ a.val)
       (hU : ∀ j : Fin D, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
         ∀ w : u64, U w j = w.getLsbD m.val)
       (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin D)
       (V : u64 → Option (Fin 64 ⊕ Fin D) → Bool)
       (hVnone : ∀ w : u64, V w none =
         (if isXor₀ then ((obs w).getLsbD i₀.val ^^ U w j₀)
          else ((obs w).getLsbD i₀.val && U w j₀)))
       (hVobs : ∀ (w : u64) (i : Fin 64), V w (some (Sum.inl i)) = (obs w).getLsbD i.val)
       (hVguess : ∀ (w : u64) (j : Fin D), V w (some (Sum.inr j)) = U w j)
       (isXor : Bool) (d d' : Option (Fin 64 ⊕ Fin D))
       (hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨
         (∃ i, d' = some (Sum.inl i)))
       (hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨
         (∃ j, d' = some (Sum.inr j)))
       (hval : ∀ w : u64, w.getLsbD a.val =
         (if isXor then (V w d ^^ V w d') else (V w d && V w d'))) :
       False
   ```
   (Elaborated as a `Prop` by `#check` against `Minecraft.Slop`: no errors.)

   Descriptor meaning: `none` = gate 0 (value `G0 w := V w none`), `some (inl i)` = obs input `o_i`,
   `some (inr j)` = guess input `U_j`. No `DecObsProps` is needed: the three obs facts are hypotheses.

   *Full proof.* Preliminary facts:
   - (U-tw) `∀ j, U tw j = false`: `hU j` gives `m` with `m ≠ a`, `U tw j = tw_m = false` (T1).
   - (U-b0) `∀ j (r : Fin 16), U (b0 r) j = false`: `hU j` gives `m ≥ 4`, T2.
   - (A) `tw_a = true` (T1); `(b0 r)_a = false` (T2, `ha`).
   - (G-and) if `isXor₀ = false`: `V tw none = (o_{i₀}(tw) && false) = false` and
     `V (b0 r) none = false` (hVnone, U-tw, U-b0, `Bool.and_false`).
   - (G-xor) if `isXor₀ = true`: `V (b0 r) none = o_{i₀}(b0 r)` (hVnone, U-b0, `Bool.xor_false`).

   `cases isXor`.

   **AND (`isXor = false`)**: `hval w : w_a = V w d && V w d'`.
   - (A1) `d = some (inl i)`: `hAnd i a ha (fun w => V w d') (fun w => by rw [← hVobs w i]; exact (hval w).symm)`.
   - (A2) `d' = some (inl i)`: same with `Bool.and_comm` applied to `hval w`.
   - (A3) otherwise, if `d = some (inr j)` or `d' = some (inr j)`: at `w := tw`, `V tw (some (inr j)) = U tw j = false`
     (hVguess, U-tw), so RHS `= false` (`Bool.and_false`/`Bool.false_and`) while LHS `= true` (A). Contradiction.
   - (A4) `d = d' = none`. If `isXor₀ = false`: at `tw`, RHS `= false && false` (G-and), LHS `true`.
     If `isXor₀ = true`: `obtain ⟨r, hr⟩ := hB0 i₀`; at `w := b0 r`: LHS `false` (A), RHS
     `= G ∧ G = G = o_{i₀}(b0 r)` (`Bool.and_self`, G-xor) `= true` by `hr`. Contradiction.
   (Exhaustive: any `inl` → A1/A2; else any `inr` → A3; else both `none` → A4.)

   **XOR (`isXor = true`)**: `hval w : w_a = V w d ^^ V w d'`. Split `d`, `d'` over the three
   constructors (`rcases d with _ | (i | j)`), nine ordered shapes:
   - (X1) `(inl, inl)`: `hguessUse` is false (each disjunct contradicts by `Option.some_ne_none`
     / `Sum.inl_ne_inr` after `simp`). Contradiction.
   - (X2) `(inr, inr)`: `hobsUse` is false likewise. Contradiction.
   - (X3) `(inl i, inr j)` or `(inr j, inl i)`: `obtain ⟨r, hr⟩ := hB0 i`; at `w := b0 r`: LHS `false`
     (A), RHS `= o_i(b0 r) ^^ false` (U-b0) `= true` (hr) (resp. `false ^^ o_i`). Contradiction.
   - (X4) `(none, none)`: RHS `= G ^^ G = false` (`Bool.xor_self`); at `tw` LHS is `true`. Contradiction.
   - (X5) `(none, inr j)` or `(inr j, none)`. If `isXor₀ = false`: at `tw`, RHS `= false ^^ false` (G-and, U-tw),
     LHS `true`. If `isXor₀ = true`: `obtain ⟨r, hr⟩ := hB0 i₀`; at `b0 r`: LHS `false`, RHS
     `= o_{i₀}(b0 r) ^^ false = true` (G-xor, U-b0, hr). Contradiction.
   - (X6) `(none, inl i₁)` or `(inl i₁, none)`. If `isXor₀ = false`: `obtain ⟨r, hr⟩ := hB0 i₁`; at `b0 r`:
     LHS `false`, RHS `= false ^^ o_{i₁}(b0 r) = true` (G-and, hr). Contradiction.
     If `isXor₀ = true`: `obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀`. For every `w`,
     `w_a = (o_{i₀}(w) ^^ w_{m₀}) ^^ o_{i₁}(w)` (hval, hVnone, hm₀, hVobs; for the swapped order use
     `Bool.xor_comm`), hence `o_{i₀}(w) ^^ o_{i₁}(w) = w_a ^^ w_{m₀}` (Bool identity
     `x = (y ^^ z) ^^ t → (y ^^ t) = (x ^^ z)`, closed by `cases x <;> cases y <;> cases z <;> cases t <;> simp_all`
     or `decide` after reverting). Then `hPair i₀ i₁ a m₀ ha hm₀4 (Ne.symm hm₀a)` gives `False`.
   (The nine shapes: X1, X2, X3×2, X4, X5×2, X6×2.)

   *Why massively easier than the target:* no circuits, no witness, no `Finset` cardinalities, no
   `DecObsProps`; it is a 13-leaf Boolean table where each leaf is one evaluation at a named word or
   one call of a hypothesis. Symbolic exhaustive check in §4.

6. [s6] [ELEM] Assembly of the target from s1–s5 (plumbing follows the compiled glue of
   `mixed_regime_card57_impossible`, `nodes/mixed_regime_card57_impossible/proof_scaffold.lean`,
   lines 209–409, which the prover should reuse almost verbatim).

   Write `D := digitWidth rs`.
   1. `classical`. `choose gw hg using hinv`. `hbit : ∀ w (k : Fin 64), c.program.trace gf2Interp (X w) (c.outputs k) = w.getLsbD k.val`
      (from `congrArg (fun bv : u64 => bv.getLsbD k.val) (hg w)`, `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at h`).
      Input values: `hobsIn : X w (Fin.castAdd D i) = (obs w).getLsbD i.val` (`rw [inputWires_castAdd]; rfl`),
      `hguessIn : X w (Fin.natAdd 64 j) = digitBits rs (gw w) j` (`inputWires_natAdd`),
      `hsupp_in ι : c.program.wireSupport (.input ι) = {ι}` (`Program.wireSupport_input`),
      `hsplit ι : (∃ i, ι = Fin.castAdd D i) ∨ ∃ j, ι = Fin.natAdd 64 j` (split on `ι.val < 64`, `Fin.ext`, omega).
      Put `U w j := digitBits rs (gw w) j`.
   2. **High indices.** `hhigh : ∀ k : Fin 64, wireUsesGuess c (c.outputs k) → 4 ≤ k.val`: if `k ∈ S_obs c`
      then by `Finset.mem_filter` `¬ wireUsesGuess c (c.outputs k)`, contradiction; so `k ∉ S_obs c`,
      rewrite `hobsSet`, `simp [Fin.ext_iff]` gives `k.val ≠ 0, 1, 2, 3`; omega.
      From `hr₀mix`, `hr₁mix` (`Finset.mem_filter`): `hO₀ : wireUsesObs c (.gate r₀)`, `hG₀ : wireUsesGuess c (.gate r₀)`,
      `hO₁`, `hG₁` likewise for `r₁`. `ha4 : 4 ≤ a.val := hhigh a (by rw [ha]; exact hG₁)`.
      `hgv1 : ∀ w, c.program.trace gf2Interp (X w) (.gate r₁) = w.getLsbD a.val` (`rw [← ha]; exact hbit w a`).
   3. **Coverage.** `hT : ∀ k ∈ S_guess c, ∃ j : Fin D, c.outputs k = .input (Fin.natAdd 64 j)`: from
      `(wire_class_facts c).2.1 k hk` (§10, proved): left disjunct is the claim; right disjunct gives
      `r ∈ G_guess c`, impossible since `G_guess c = ∅` (`Finset.card_eq_zero.mp hGguess`, `Finset.notMem_empty`).
      `hcov := (guess_inputs_cover c hinj (S_guess c) hT).1 hguessD : ∀ j, ∃ k ∈ S_guess c, c.outputs k = .input (Fin.natAdd 64 j)`.
      Then `hU : ∀ j, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w, U w j = w.getLsbD m.val`: take `m := k` from `hcov j`;
      `4 ≤ m` by `hhigh m` (membership in `S_guess` gives `wireUsesGuess c (c.outputs m)`, `Finset.mem_filter`);
      `m ≠ a`: if `m = a` then `.input _ = c.outputs a = .gate r₁` (`cases` on the equation);
      `U w j = w_m`: `rw [← hbit w m, hmo, Program.trace_input, hguessIn]`.
   4. **Gate 0.** `obtain ⟨isXor₀, i₀, j₀, hg0⟩ : ∃ (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin D), ∀ w,
      c.program.trace gf2Interp (X w) (.gate r₀) = (if isXor₀ then (o_{i₀}(w) ^^ U w j₀) else (o_{i₀}(w) && U w j₀))`:
      `rcases card57_gf2_gate_cases c.program r₀ with ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩`.
      Constant: `hO₀` gives `t ∈ wireSupport (.gate r₀) = ∅`, absurd. Binary: `v` is not a gate
      (`hvlt k rfl : k.val < r₀.val = 0`, omega with `hr₀`), so `v = .input ι`; likewise `v' = .input ι'`.
      `simp only [wireUsesObs, wireUsesGuess, hsupp, hsupp_in] at hO₀ hG₀`. Split `ι, ι'` with `hsplit`:
      `(castAdd, castAdd)` contradicts `hG₀` (`Fin.val_castAdd` < 64); `(natAdd, natAdd)` contradicts `hO₀`;
      `(castAdd i, natAdd j)`: `⟨isXor, i, j, fun w => by rw [htr, Program.trace_input, Program.trace_input, hobsIn, hguessIn]⟩`;
      `(natAdd j, castAdd i)`: same plus `cases isXor <;> simp [Bool.xor_comm, Bool.and_comm]`.
      (This is card57 glue lines 286–329 with the conclusion replaced by the gate formula.)
   5. **Gate 1 descriptors.** `V w e := e.elim (c.program.trace gf2Interp (X w) (.gate r₀)) (Sum.elim (fun i => (obs w).getLsbD i.val) (fun j => U w j))`.
      `desc` exactly as card57 glue lines 334–364 with `⟨0, h0lt⟩` replaced by `r₀`: for a wire `v` with
      `∀ k, v = .gate k → k.val < 1`, produce `e` with (D1) `∀ w, trace (X w) v = V w e`,
      (D2) obs-use ⇒ `e = none ∨ ∃ i, e = some (inl i)`, (D3) guess-use ⇒ `e = none ∨ ∃ j, e = some (inr j)`.
      Gate wire `k`: `k.val < 1`, so `k = r₀` (`Fin.ext`, `hr₀`), `e := none`, (D1) by `rfl`.
      Input `castAdd i`: `e := some (inl i)`, (D3) vacuous (support `{castAdd i}` has value `< 64`).
      Input `natAdd 64 j`: `e := some (inr j)`, (D2) vacuous.
   6. **Gate 1.** `rcases card57_gf2_gate_cases c.program r₁ with ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩`;
      constant branch contradicts `hO₁`. Binary: `hvlt`, `hv'lt` give `k.val < 1` (by `hr₁`); `desc` gives
      `d, d'`; `hobsUse`, `hguessUse` from `hO₁`, `hG₁`, `hsupp`, `Finset.mem_union`, (D2)/(D3) (card57 glue
      lines 381–402 verbatim); `hval w : w_a = if isXor then (V w d ^^ V w d') else (V w d && V w d')` by
      `rw [← hgv1 w, htr, hd1, hd1']`.
   7. **Close.** `exact card58_gate01_table obs (card57_obs_and_highBit obs hobs) (card57_obs_pair_highBits obs hobs)
      hobs.not_zero_B0_16 U a ha4 hU isXor₀ i₀ j₀ V (fun w => hg0 w) (fun _ _ => rfl) (fun _ _ => rfl)
      isXor d d' hobsUse hguessUse hval`.
      (`hVnone w` : `V w none` is definitionally `trace (X w) (.gate r₀)`, so `hg0 w` has the right type,
      possibly after `show`.)

## 4. Supporting Evidence & Positive Test Cases

**Exhaustive symbolic check of s5** (`scratch/table_check.py`, output verbatim):
```
configurations x equality patterns checked: 1700
closed by mechanism: {'TP': 915, 'B0': 665, 'AND': 60, 'PAIR': 60}
T1 (twoPow bits) = True  T2 (B0[:16] high bits zero) = True
```
Model: all `(isXor₀, isXor, d, d')` with descriptors in {gate 0, two obs wires, two guess wires}
allowed by `hobsUse ∧ hguessUse`, times every equality pattern among the obs indices
`{i₀, i₁, i₁'}` and among the guess positions `{m₀, m₁, m₁'}` (all `≥ 4`, `≠ a`), obs bits free.
Every configuration is closed by one of: TP (relation fails at `twoPow a` for **all** obs values),
B0 (relation with all high bits zero forces some `o_i = 0` for all values of the other obs bits,
contradicting `hB0 i`), AND (`isXor = false` with an obs argument: literally the `hAnd` shape), PAIR
(relation pointwise equivalent to `o_{i₀} ⊕ o_{i₁} = w_a ⊕ w_{m₀}`, the `hPair` shape). No
configuration is left open. This matches the hand table A1–A4, X1–X6.

**Worked instances.**
- (X6, `isXor₀ = true`) gate 0 `= o_2 ⊕ U_{j₀}`, `U_{j₀} = w_7`, gate 1 `= gate0 ⊕ o_5 = w_9`:
  `o_2 ⊕ o_5 = w_9 ⊕ w_7`, `9 ≠ 7`, both `≥ 4` → `hPair 2 5 9 7`.
- (X5, `isXor₀ = true`) gate 1 `= gate0 ⊕ U_j` with `U_j = w_7 = U_{j₀}` (same `m`!): `w_a = o_{i₀} ⊕ w_7 ⊕ w_7 = o_{i₀}`;
  at `b0 r`: `false = o_{i₀}(b0 r)`, contradicting `hB0 i₀`. (The equality pattern `m₀ = m₁` is covered.)
- (A4, `isXor₀ = true`) gate 1 `= gate0 ∧ gate0 = gate0`: `w_a = o_{i₀} ⊕ w_{m₀}` → on `B0[:16]`, `o_{i₀} = 0`.
- (s1(i), `D = 3`) `T = {k₁, k₂, k₃}` with outputs `u_2, u_0, u_1`: `Cov = {0,1,2} = univ`.
- (s6.2) `S_obs = {0,1,2,3}`, `a` with `c.outputs a = gate r₁` mixed ⇒ `a ∉ S_obs` ⇒ `a ≥ 4`.

**Validity of the dependencies.** s3, s4 were verified on the real table by
`nodes/mixed_regime_card57_impossible/scratch/test_cases.py` (all True) and the parent's
`check_relations.py` (S4/S5 rows). s2 is generic. s1 is a pigeonhole fact.

## 5. Adversarial Refutation & Falsification Attempts

1. **Degenerate gates.** `gate1 = gate0 ⊕ gate0` (X4), `gate0 ∧ gate0` (A4), `o_i ⊕ o_i` impossible
   here (X1: no guess use), `U_j ⊕ U_j` (X2: no obs use). All covered.
2. **Coinciding guess positions.** Two different guess inputs `j ≠ j'` map to different outputs, hence
   different `m`, but `j = j'` (same input read twice, or gate 1 reading `U_{j₀}`) gives the same `m`.
   The script enumerates all equality patterns among `m₀, m₁, m₁'`; e.g. `gate0 ⊕ U_{j₀} = o_{i₀}` is
   closed by B0. No leaf needs the `m`'s distinct.
3. **Coinciding obs indices.** `i₁ = i₀` in X6 with `isXor₀ = true`: `o ⊕ o = 0 = w_a ⊕ w_{m₀}`; `hPair i₀ i₀ a m₀`
   still applies (card57 s4 handles `i₀ = i₁` via `twoPow a`). Script includes it.
4. **Bit 4.** B0[:16] needs every involved `w`-index `≥ 4`: `a ≥ 4` (s6.2), every `m ≥ 4` (s6.3). `hPair`
   needs `a, m₀ ≥ 4` and `a ≠ m₀`: both provided. Without `S_obs = {0..3}` this would fail
   (`o_0 ⊕ o_1 = w_0 ⊕ w_1` holds by `low_lt4`), which is why `hobsSet` is in the target.
5. **Is `m ≠ a` sound?** `c.outputs m` is an input wire, `c.outputs a` a gate wire; equal indices would
   equate them. Sound.
6. **Gate 1 reading a gate other than gate 0.** Only gates with index `< 1` can be read, i.e. gate 0
   (`card57_gf2_gate_cases` order clause). Gate 1 cannot read gates `≥ 1`.
7. **`D = 0`.** Then gate 0 cannot be mixed (no guess input); in the proof, s6.4 produces `j₀ : Fin 0`
   only in branches whose existence already contradicts — no special handling needed, all steps are
   uniform in `D`.
8. **`c.size > 3`.** The target does not bound `c.size`; nothing in the plan uses it.
9. **Order of wires.** Both ops commutative; every swapped shape is listed explicitly (X3, X5, X6 ×2,
   A2) or handled by `Bool.xor_comm`/`Bool.and_comm`.
10. **Could the target be false?** Each leaf ends in a contradiction from hypotheses that hold for the
    real `obs` (`decorationSeed_empirical_props` is proved). No counterexample found.

## 6. Freshness & Anti-Recycling Audit

- First revision on this node; §5/§6 of the briefing list no prior attempts or retired decompositions.
- New children: `guess_inputs_cover` (verbatim parent `[s3]`, never dispatched, not failed) and
  `card58_gate01_table` (fresh).
- Dependencies on existing unproved nodes (DAG edges, not citations; statements copied verbatim from
  `get_accessible_nodes`): `card57_gf2_gate_cases` (s2), `card57_obs_and_highBit` (s3),
  `card57_obs_pair_highBits` (s4). None of them has a path back to this node (they are children of
  `mixed_regime_card57_impossible`, a different branch).
- Only `FORMAL_PROVED` lemma cited: `wire_class_facts` (§10), in s6.3. `DecObsProps.not_zero_B0_16` is a
  structure field.

## 7. Open Risks

- s6.5/6.6 replace the card57 glue's concrete `⟨0, h0lt⟩` by the variable `r₀` with `hr₀ : r₀.val = 0`;
  the `desc` gate case then needs `k = r₀` from `k.val < 1` via `Fin.ext (by omega)` — straightforward.
- `hVnone` in s6.7: `V w none` must reduce to `trace (X w) (.gate r₀)` by `rfl` (`Option.elim none x f = x`
  is definitional); if `exact` balks, use `fun w => by simp only [V, Option.elim]; exact hg0 w`.
- s5 leaf X6 (`isXor₀ = true`) needs the 4-variable Bool identity; if `simp_all` loops, `revert` the four
  Bools into a `∀`-statement and use `decide`.
- Dependencies s2–s4 are unproved nodes in another branch; if one of them were refuted, s3 and s4 can be
  re-derived from `DecObsProps` exactly as in the card57 blueprint (they are true on the real table and
  symbolically).
