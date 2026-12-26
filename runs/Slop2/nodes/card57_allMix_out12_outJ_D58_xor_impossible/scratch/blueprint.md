# Blueprint: card57_allMix_out12_outJ_D58_xor_impossible
Revision: 1

## 1. Statement

Formal target (verbatim from context §2):
```lean
theorem card57_allMix_out12_outJ_D58_xor_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) :
    False
```

Notation used throughout: for `w : u64`, `w_k := w.getLsbD k`, `o_i(w) := (obs w).getLsbD i`,
`U(w) := W.digit w α₀`, `J := guessInIndices c`, `D := digitWidth rs`,
`B0 := {BitVec.ofNat 64 r | r : Fin 32}` (all bits `≥ 5` clear), `B1 := {allOnes ^^^ ofNat r | r : Fin 32}`
(all bits `≥ 5` set), `2^k := BitVec.twoPow 64 k`.

Plain mathematics: a 3-gate GF(2) circuit whose gates are all mixed, gate 0 = `o_{i₀} ⊕ U`,
gate 1 outputs seed bit `a ≥ 5`, gate 2 outputs seed bit `b ≥ 5` (`a ≠ b`), every guess digit in `J`
is a copy of a seed bit `m ≥ 5` with `m ∉ {a, b}`, and the only guess digit outside `J` is `α₀`
(because `|J| = 57`, `α₀ ∉ J`, `D ≤ 58`). Such a circuit cannot reproduce `w_a` and `w_b` for all `w`.
The plan proves exactly the formal statement (no variant).

**Calibration.** This is a finite case analysis comparable to the sibling `card57_obs4_mix3_impossible`
(proved directly in one ~700-line scaffold) but narrower: gate 0 is already solved and only gates 1
and 2 remain. It separates into one circuit-plumbing extraction (no `obs` facts), three pure
`DecObsProps11` barriers, and one pure bookkeeping lemma — five independent children plus a short
Boolean glue. Each child is a single-idea lemma (15–150 lines of Lean).

## 2. Strategy

Separate the circuit from the observation function. (i) **Circuit extraction** (`s1`): every wire
before gate 1 is one of four *classes* `o_i`, `w_m` (`m ≥ 5`, `m ≠ a, b`), `U`, `o_{i₀} ⊕ U`; wires
before gate 2 additionally may be `w_a` (gate 1). Gates 1 and 2 are `boolBin` of two such wires.
(ii) **Solve gate 1 for `U`** (`s2`): of the 32 (op, class, class) configurations, 22 are refuted by
one test word each, and the 10 survivors force `U = w_a ⊕ ζ ⊕ (ε ∧ o_{i₀})` with
`ζ ∈ {0, o_i, w_m}`. Consequently *every* wire before gate 2 lies in a 5-shape family `WireForm`
(and `o_{i₀} ⊕ U` is the same shape with `ε` flipped). (iii) **Refute gate 2**: if it is AND, its
first argument is a `WireForm` AND-factor of `w_b`, refuted on `B1 ∪ {2^b}` (`s3`); if it is XOR,
`w_b` equals `⟨M, obs w⟩ ⊕ τ(w)` with mask weight `≤ 4` and `τ` an XOR of high seed bits `≠ b`
(`s5`), which the `lin_indep` field forbids (`s4`).

Difficulty is distributed: `s1` carries the Lean circuit plumbing (code exists in the parent
scaffold), `s2` the main Boolean case analysis, `s4` the only use of `lin_indep`. No step is tagged
`[CRUX]`. Source: the parent blueprint `nodes/card57_allMix_impossible/scratch/blueprint.md` step s7
(6-shape family); this revision re-derives it, observes that gate 1's mixedness is **not needed**
(the non-mixed configurations are either refuted or are additional survivors `AND(U,U)`,
`XOR(w_m,U)` that stay inside the family), and replaces the list-based linear barrier with a
mask-based one that consumes `lin_indep` directly.

## 3. Proof

### Shared vocabulary (spelled out inside each statement; no new definitions)

**Class4 for gate-1 arguments** of a function `f : u64 → Bool` (parameters `a b i₀`, `U`):
```
(∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
(∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
(∀ w : u64, f w = U w) ∨
(∀ w : u64, f w = ((obs w).getLsbD i₀.val ^^ U w))
```
**Class5 for gate-2 arguments** = Class4 `∨ (∀ w : u64, f w = w.getLsbD a.val)`.

**WireForm** of `f` (parameters `a b i₀`):
```
(∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨                                     -- W1
(∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨                       -- W2
(∃ ε : Bool, ∀ w : u64, f w = (w.getLsbD a.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨           -- W3
(∃ (ε : Bool) (i : Fin 64), ∀ w : u64,
    f w = (w.getLsbD a.val ^^ (obs w).getLsbD i.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨     -- W4
(∃ (ε : Bool) (m : Fin 64), 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64,
    f w = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (ε && (obs w).getLsbD i₀.val)))             -- W5
```
(`^^` is left-associative, so `x ^^ y ^^ z = (x ^^ y) ^^ z`.)

**Bit facts** used by several children (all compiled already in
`nodes/card57_obs4_mix3_impossible/proof_scaffold.lean` lines 201–245, copy verbatim):
- `tp_self k : (2^k).getLsbD k = true`; `tp_ne k m : m ≠ k → (2^k).getLsbD m = false`
  (from `BitVec.getLsbD_twoPow`).
- `ofNat_hi n k : n < 32 → 5 ≤ k → (ofNat 64 n).getLsbD k = false`
  (`BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`, `32 ≤ 2^k`).
- `allOnes_hi n k : n < 32 → 5 ≤ k → k < 64 → (allOnes ^^^ ofNat 64 n).getLsbD k = true`.
- `seed_hi r k : 5 ≤ k → k < 64 → (seed64 r).getLsbD k = decide (32 ≤ r.val)` (unfold `seed64`,
  split on `r < 32`, the second branch uses `r - 32 < 32`).
- `wt2 i₁ i₂ : weight (2^{i₁} ^^^ 2^{i₂}) ≤ 2` where
  `weight M := (Finset.univ.filter (fun t : Fin 64 => M.getLsbD t.val = true)).card`.

### Steps

1. [s1] [LEMMA] xorD58_circuit_extract : under the target's circuit hypotheses, gates 1 and 2 are `boolBin` of Class4 (resp. Class5) argument functions.

   ```lean
   theorem xorD58_circuit_extract {obs : u64 → u64} {rs : List ℕ}
       {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
       {a b i₀ : Fin 64} {α₀ : Fin (digitWidth rs)}
       (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
       (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
       (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
         ∀ w : u64, W.digit w j = w.getLsbD m.val)
       (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
       (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
       (hα₀ : α₀ ∉ guessInIndices c)
       (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
         ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) :
       ∃ (isXor₁ : Bool) (f₁ g₁ : u64 → Bool) (isXor₂ : Bool) (f₂ g₂ : u64 → Bool),
         (∀ w : u64, w.getLsbD a.val = boolBin isXor₁ (f₁ w) (g₁ w)) ∧
         (∀ w : u64, w.getLsbD b.val = boolBin isXor₂ (f₂ w) (g₂ w)) ∧
         ((∃ i : Fin 64, ∀ w : u64, f₁ w = (obs w).getLsbD i.val) ∨
           (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, f₁ w = w.getLsbD m.val) ∨
           (∀ w : u64, f₁ w = W.digit w α₀) ∨
           (∀ w : u64, f₁ w = ((obs w).getLsbD i₀.val ^^ W.digit w α₀))) ∧
         ((∃ i : Fin 64, ∀ w : u64, g₁ w = (obs w).getLsbD i.val) ∨
           (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, g₁ w = w.getLsbD m.val) ∨
           (∀ w : u64, g₁ w = W.digit w α₀) ∨
           (∀ w : u64, g₁ w = ((obs w).getLsbD i₀.val ^^ W.digit w α₀))) ∧
         ((∃ i : Fin 64, ∀ w : u64, f₂ w = (obs w).getLsbD i.val) ∨
           (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, f₂ w = w.getLsbD m.val) ∨
           (∀ w : u64, f₂ w = W.digit w α₀) ∨
           (∀ w : u64, f₂ w = ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) ∨
           (∀ w : u64, f₂ w = w.getLsbD a.val)) ∧
         ((∃ i : Fin 64, ∀ w : u64, g₂ w = (obs w).getLsbD i.val) ∨
           (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, g₂ w = w.getLsbD m.val) ∨
           (∀ w : u64, g₂ w = W.digit w α₀) ∨
           (∀ w : u64, g₂ w = ((obs w).getLsbD i₀.val ^^ W.digit w α₀)) ∨
           (∀ w : u64, g₂ w = w.getLsbD a.val))
   ```

   **Why massively easier**: no `DecObsProps11`, no Boolean refutation, no seed words — pure
   structural unfolding of a fixed 3-gate program. All required `have`s are already compiled in
   `nodes/card57_allMix_impossible/proof_scaffold.lean` (lines 291–395: `htr_out`, `htr_obs`,
   `htr_guess`, `hinput_class`, `hwire_gate_lt`, `hgf2_nonempty`) and its class lemma `hcls`
   (line 655) is the template for step 3 below.

   **Proof sketch.**
   1. Copy `htr_out` (`W.tr w (c.outputs k) = w_k`, from `W.eval_eq` and `BitVec.getLsbD_ofFnLE`),
      `htr_obs` (`W.tr w (.input (Fin.castAdd D i)) = o_i(w)`, from `trace_input`, `inputWires_castAdd`),
      `htr_guess` (`W.tr w (.input (Fin.natAdd 64 j)) = W.digit w j`, from `inputWires_natAdd`),
      `hinput_class` (every input index is `castAdd i` or `natAdd 64 j`), `hwire_gate_lt` and
      `hgf2_nonempty` (a gate in `G_mix` is `boolBin isXor v v'` of two wires whose gate indices are
      strictly smaller, with `trace` equation for every input assignment).
   2. **Pigeonhole** `hout : ∀ j : Fin D, j ∉ J → j = α₀`. If `j ≠ α₀` then `j ∉ insert α₀ J`, so
      `(insert j (insert α₀ J)).card = 57 + 1 + 1 = 59` (`Finset.card_insert_of_notMem` twice, using
      `hα₀` and `hJcard`), while `Finset.card_le_univ` and `Fintype.card_fin` give `≤ D ≤ 58`; `omega`.
      (Same code as `card57_obs4_mix3_impossible/proof_scaffold.lean` ≈ lines 690–696.)
   3. **Class of a wire before gate 1.** For `v` with `∀ k, v = .gate k → k.val < 1`, the function
      `fun w => W.tr w v` satisfies Class4 (with `U = W.digit · α₀`):
      - `v = .input (castAdd i)`: first disjunct with `i` (`htr_obs`).
      - `v = .input (natAdd 64 j)`, `j ∈ J`: `hJ j` gives `m` with `5 ≤ m`, `m ≠ a`, `m ≠ b`,
        `W.digit w j = w_m`; second disjunct (`htr_guess` then `hmd`).
      - `v = .input (natAdd 64 j)`, `j ∉ J`: `hout` gives `j = α₀`; third disjunct (`htr_guess`).
      - `v = .gate k`: `k.val < 1` so `k = ⟨0, _⟩` (`Fin.ext`); fourth disjunct by `hg0`.
   4. **Class of a wire before gate 2.** For `v` with `∀ k, v = .gate k → k.val < 2`: inputs as in
      step 3; `.gate k` with `k.val = 0` as in step 3; `.gate k` with `k.val = 1`: `k = ⟨1, _⟩` and
      `W.tr w v = W.tr w (c.outputs a) = w_a` (rewrite `← ha_out`, `htr_out w a`): fifth disjunct.
   5. **Gate 1.** `hgf2_nonempty ⟨1, _⟩ (Or.inl (Finset.mem_filter.mp (hGmix ⟨1, _⟩)).2.1)` gives
      `isXor₁, u, u'` (indices `< 1`) and `∀ x, trace x (.gate ⟨1,_⟩) = boolBin isXor₁ (trace x u) (trace x u')`.
      Put `f₁ := fun w => W.tr w u`, `g₁ := fun w => W.tr w u'`. Then
      `w_a = W.tr w (c.outputs a) = W.tr w (.gate ⟨1,_⟩) = boolBin isXor₁ (f₁ w) (g₁ w)` (instantiate
      the trace equation at `x := W.env w`). Classes from step 3.
   6. **Gate 2.** Same with `⟨2, _⟩`, `hb_out`, `htr_out w b`, classes from step 4.
   7. Pack the existential.

2. [s2] [LEMMA] xorD58_gate1_solve : if `w_a = boolBin X f g` with `f, g` in Class4, then `U = w_a ⊕ ζ ⊕ (ε ∧ o_{i₀})` with `ζ ∈ {0, o_i, w_m (m ≥ 5, m ≠ b)}`.

   ```lean
   theorem xorD58_gate1_solve {obs : u64 → u64} (hobs : DecObsProps11 obs)
       {a b i₀ : Fin 64} (ha : 5 ≤ a.val) (U : u64 → Bool) (isXor₁ : Bool) (f g : u64 → Bool)
       (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
         (∀ w : u64, f w = U w) ∨
         (∀ w : u64, f w = ((obs w).getLsbD i₀.val ^^ U w)))
       (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
         (∀ w : u64, g w = U w) ∨
         (∀ w : u64, g w = ((obs w).getLsbD i₀.val ^^ U w)))
       (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor₁ (f w) (g w)) :
       (∃ ε : Bool, ∀ w : u64, U w = (w.getLsbD a.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨
       (∃ (ε : Bool) (i : Fin 64), ∀ w : u64,
         U w = (w.getLsbD a.val ^^ (obs w).getLsbD i.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨
       (∃ (ε : Bool) (m : Fin 64), 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64,
         U w = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (ε && (obs w).getLsbD i₀.val)))
   ```

   **Why massively easier**: no circuits, no guess digits, no gate 2; a two-argument Boolean case
   split (2 ops × 4 × 4 classes = 32 configurations) using only `pair_*` fields and `2^a`.

   **Full case table** (write `O i`, `M m`, `A` (= `U`), `G` (= `o_{i₀} ⊕ U`) for the classes; the
   test words below give contradictions `true = false` after `rw` with the class equations, the
   word's bit values, and `simp [boolBin]`). Let `T_B1(r) := allOnes ^^^ ofNat 64 r`,
   `T_B0(r) := ofNat 64 r`; on `T_B1(r)`: `w_a = w_m = true` (`allOnes_hi`), on `T_B0(r)`:
   `w_a = w_m = false` (`ofNat_hi`); at `2^a`: `w_a = true`, `w_m = false` for `m ≠ a` (`tp_self`, `tp_ne`).

   **AND (`isXor₁ = false`, `w_a = f ∧ g`)**:
   | args | result | witness |
   |---|---|---|
   | `O i` on either side | refuted | `hobs.pair_00_B1 i i` → `T_B1(r)`: `w_a = true`, `o_i = false`, RHS `false` |
   | `M m` on either side (other side not `O`) | refuted | `2^a`: `w_a = true`, `w_m = false` |
   | `(A, G)` or `(G, A)` | refuted | `hobs.pair_11_B1 i₀ i₀` → `T_B1(r)`: `o_{i₀} = true`, RHS `U ∧ ¬U = false ≠ true` |
   | `(A, A)` | **survives**: `U = w_a` | disjunct 1, `ε = false` |
   | `(G, G)` | **survives**: `U = w_a ⊕ o_{i₀}` | disjunct 1, `ε = true` |

   **XOR (`isXor₁ = true`, `w_a = f ⊕ g`)**:
   | args | result | witness |
   |---|---|---|
   | `(O i, O i')`, `i = i'` | refuted | `2^a`: RHS `o ⊕ o = false ≠ true` |
   | `(O i, O i')`, `i ≠ i'` | refuted | `hobs.pair_01_B0 i i' h` → `T_B0(r)`: `w_a = false`, RHS `false ⊕ true = true` |
   | `(O i, M m)` / `(M m, O i)` | refuted | `hobs.pair_11_B0 i i` → `T_B0(r)`: `w_a = w_m = false`, `o_i = true` |
   | `(M m, M m')` | refuted | `2^a`: `true = false ⊕ false` |
   | `(A, A)` / `(G, G)` | refuted | `2^a`: RHS `x ⊕ x = false` |
   | `(A, G)` / `(G, A)` | refuted | RHS `= o_{i₀}`; `hobs.pair_11_B0 i₀ i₀` → `T_B0(r)`: `false = true` |
   | `(O i, A)` / `(A, O i)` | **survives**: `U = w_a ⊕ o_i` | disjunct 2, `ε = false`, `i` |
   | `(O i, G)` / `(G, O i)` | **survives**: `U = w_a ⊕ o_i ⊕ o_{i₀}` | disjunct 2, `ε = true`, `i` |
   | `(M m, A)` / `(A, M m)` | **survives**: `U = w_a ⊕ w_m` | disjunct 3, `ε = false`, `m` (`5 ≤ m`, `m ≠ b`) |
   | `(M m, G)` / `(G, M m)` | **survives**: `U = w_a ⊕ w_m ⊕ o_{i₀}` | disjunct 3, `ε = true`, `m` |

   Solving a survivor: from `∀ w, w_a = x ⊕ U` (or `U ⊕ x`, or with `G`: `x ⊕ o_{i₀} ⊕ U`) one gets
   `U w = w_a ⊕ x` by Boolean algebra on each `w` (`cases` on the finitely many Bool atoms and
   `simp`/`decide`); `ε && o` is `false` for `ε = false` and `o` for `ε = true`. For AND survivors:
   `(A, A)`: `w_a = U ∧ U = U`; `(G, G)`: `w_a = G ∧ G = o_{i₀} ⊕ U`, so `U = w_a ⊕ o_{i₀}`.
   Lean organisation: `rcases hf` × `rcases hg` × `cases isXor₁` gives 32 goals; a `first` combinator
   over the five witness patterns closes the 22 refuted ones (pattern from the parent glue
   `card57_allMix_impossible/proof_scaffold.lean` lines ~680–710); the 10 survivors are closed by
   explicit `refine Or.inl ⟨false, fun w => ?_⟩` etc. plus `rw [hval w, hf w, hg w]; cases ... <;> rfl`.
   Note: no `m ≠ a` is needed in survivors, but `m ≠ a` **is** needed in the `2^a` refutations.

3. [s3] [LEMMA] xorD58_wireForm_and_barrier : a `WireForm` function is never an AND-factor of `w_b`.

   ```lean
   theorem xorD58_wireForm_and_barrier {obs : u64 → u64} (hobs : DecObsProps11 obs)
       {a b i₀ : Fin 64} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b) (f Y : u64 → Bool)
       (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
         (∃ ε : Bool, ∀ w : u64, f w = (w.getLsbD a.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨
         (∃ (ε : Bool) (i : Fin 64), ∀ w : u64,
           f w = (w.getLsbD a.val ^^ (obs w).getLsbD i.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨
         (∃ (ε : Bool) (m : Fin 64), 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64,
           f w = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (ε && (obs w).getLsbD i₀.val))))
       (hval : ∀ w : u64, w.getLsbD b.val = (f w && Y w)) : False
   ```

   **Why massively easier**: one function, no circuit, 12 leaf cases each closed by one test word.

   **Proof.** It suffices to find `w` with `w_b = true` and `f w = false` (then `true = false && Y w`).
   On `T_B1(r)`: `w_a = w_b = w_m = true`; at `2^b`: `w_b = true`, `w_a = false` (`a ≠ b`), `w_m = false` (`m ≠ b`).
   - W1 `o_i`: `hobs.pair_00_B1 i i` → `T_B1(r)`, `f = false`.
   - W2 `w_m`: `2^b`, `f = false`.
   - W3, `ε = false` (`f = w_a`): `2^b`. W3, `ε = true` (`f = w_a ⊕ o_{i₀}`): `hobs.pair_11_B1 i₀ i₀` → `T_B1(r)`, `f = true ⊕ true = false`.
   - W4, `ε = false` (`f = w_a ⊕ o_i`): `hobs.pair_11_B1 i i`, `f = false`.
     W4, `ε = true`, `i = i₀` (`f = w_a ⊕ o ⊕ o = w_a`): `2^b`.
     W4, `ε = true`, `i ≠ i₀`: `hobs.pair_01_B1 i i₀ hne` → `o_i = false`, `o_{i₀} = true`, `f = true ⊕ false ⊕ true = false`.
   - W5, `ε = false` (`f = w_a ⊕ w_m`): `2^b`, `f = false ⊕ false`.
     W5, `ε = true` (`f = w_a ⊕ w_m ⊕ o_{i₀}`): `hobs.pair_00_B1 i₀ i₀` → `T_B1(r)`, `f = true ⊕ true ⊕ false = false`.

4. [s4] [LEMMA] highBit_ne_gf2Linear : a high seed bit `w_b` is never `⟨M, obs w⟩ ⊕ τ(w)` with `weight M ≤ 5` and `τ` behaving like a parity of high bits `≠ b`.

   ```lean
   theorem highBit_ne_gf2Linear {obs : u64 → u64} (hobs : DecObsProps11 obs)
       {b : Fin 64} (hb : 5 ≤ b.val) (M : u64)
       (hM : (Finset.univ.filter (fun i : Fin 64 => M.getLsbD i.val = true)).card ≤ 5)
       (τ : u64 → Bool) (n : Bool)
       (hτseed : ∀ r : Fin 64, τ (seed64 r) = (n && decide (32 ≤ r.val)))
       (hτb : τ (BitVec.twoPow 64 b.val) = false)
       (hval : ∀ w : u64, w.getLsbD b.val = (gf2InnerProduct M (obs w) ^^ τ w)) : False
   ```

   **Why massively easier**: a single application of `hobs.lin_indep` plus one evaluation; ~15 lines.

   **Proof.** Fix `r : Fin 64` and put `v := decide (32 ≤ r.val)`, `ip := gf2InnerProduct M (obs (seed64 r))`.
   `hval (seed64 r)`, `seed_hi r b`, and `hτseed r` give `v = ip ^^ (n && v)`. Claim
   `(ip ^^ false ^^ (!n && v)) = false`: Bool cases on `ip, n, v` (if `v = false`: `ip = false`;
   if `v = true`: `ip = !n`, so `ip ^^ !n = false`). Apply
   `hobs.lin_indep M false (!n) (h : weight M + 0 + (!n).toNat ≤ 6)` — the bound is `hM` plus
   `Bool.toNat ≤ 1` (`cases n` then `simp; omega`). Its first component gives `M = 0`. Now
   `hval (2^b)`: LHS `= true` (`tp_self b`), RHS `= gf2InnerProduct 0#64 _ ^^ τ (2^b) = false ^^ false`
   (`gf2Dot_zero`, `hτb`). Contradiction.

5. [s5] [LEMMA] xorD58_wireForm_pair_linRep : the XOR of two `WireForm` functions is `⟨M, obs w⟩ ⊕ τ(w)` with `weight M ≤ 4` and `τ` a high-bit parity vanishing at `2^b`.

   ```lean
   theorem xorD58_wireForm_pair_linRep {obs : u64 → u64} {a b i₀ : Fin 64}
       (ha : 5 ≤ a.val) (hab : a ≠ b) (f g : u64 → Bool)
       (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
         (∃ ε : Bool, ∀ w : u64, f w = (w.getLsbD a.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨
         (∃ (ε : Bool) (i : Fin 64), ∀ w : u64,
           f w = (w.getLsbD a.val ^^ (obs w).getLsbD i.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨
         (∃ (ε : Bool) (m : Fin 64), 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64,
           f w = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (ε && (obs w).getLsbD i₀.val))))
       (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
         (∃ ε : Bool, ∀ w : u64, g w = (w.getLsbD a.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨
         (∃ (ε : Bool) (i : Fin 64), ∀ w : u64,
           g w = (w.getLsbD a.val ^^ (obs w).getLsbD i.val ^^ (ε && (obs w).getLsbD i₀.val))) ∨
         (∃ (ε : Bool) (m : Fin 64), 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64,
           g w = (w.getLsbD a.val ^^ w.getLsbD m.val ^^ (ε && (obs w).getLsbD i₀.val)))) :
       ∃ (M : u64) (n : Bool) (τ : u64 → Bool),
         (Finset.univ.filter (fun i : Fin 64 => M.getLsbD i.val = true)).card ≤ 4 ∧
         (∀ r : Fin 64, τ (seed64 r) = (n && decide (32 ≤ r.val))) ∧
         τ (BitVec.twoPow 64 b.val) = false ∧
         ∀ w : u64, (f w ^^ g w) = (gf2InnerProduct M (obs w) ^^ τ w)
   ```

   **Why massively easier**: no `DecObsProps11` at all; pure BitVec/Bool bookkeeping.

   **Proof.** First a single-function version `single : WireForm h → ∃ M n τ, weight M ≤ 2 ∧
   hτseed ∧ τ(2^b) = false ∧ ∀ w, h w = ⟨M, obs w⟩ ⊕ τ w`, with the explicit witnesses
   (write `E := if ε then 2^{i₀} else 0#64`; `gf2InnerProduct E v = (ε && v_{i₀})` by `cases ε`,
   `gf2Dot_unit`, `gf2Dot_zero`):
   | form | `M` | `n` | `τ w` | identity check |
   |---|---|---|---|---|
   | W1 `o_i` | `2^i` | `false` | `false` | `gf2Dot_unit` |
   | W2 `w_m` | `0#64` | `true` | `w_m` | `gf2Dot_zero`; `seed_hi r m`; `tp_ne b m` |
   | W3 `w_a ⊕ (ε ∧ o_{i₀})` | `E` | `true` | `w_a` | `seed_hi r a`; `tp_ne b a` |
   | W4 `w_a ⊕ o_i ⊕ (ε ∧ o_{i₀})` | `2^i ^^^ E` | `true` | `w_a` | `gf2Dot_xor`, `gf2Dot_unit` |
   | W5 `w_a ⊕ w_m ⊕ (ε ∧ o_{i₀})` | `E` | `false` | `w_a ⊕ w_m` | on `seed64 r`: `v ⊕ v = false = (false && v)` |
   In every row the set bits of `M` are contained in `{i, i₀}` (or `{i₀}`, `{i}`, `∅`), so
   `weight M ≤ 2` by `Finset.card_le_card` into `{i, i₀}` and `Finset.card_le_two` (as in `wt2`).
   `τ (2^b) = false` uses `a ≠ b`, `m ≠ b` via `tp_ne`. The identity `h w = ⟨M, obs w⟩ ⊕ τ w`
   is a Bool rearrangement after rewriting the inner product (`cases` on the atoms, `simp`).

   **Pair.** From `single hf = (M₁, n₁, τ₁)`, `single hg = (M₂, n₂, τ₂)` take
   `M := M₁ ^^^ M₂`, `n := n₁ ^^ n₂`, `τ w := τ₁ w ^^ τ₂ w`.
   - weight: the filter for `M₁ ^^^ M₂` is a subset of the union of the two filters
     (`BitVec.getLsbD_xor`: if both bits are false the xor is false), so
     `weight ≤ weight M₁ + weight M₂ ≤ 4` (`Finset.card_le_card`, `Finset.card_union_le`).
   - seed: `(n₁ && v) ^^ (n₂ && v) = ((n₁ ^^ n₂) && v)` (Bool cases).
   - `τ (2^b) = false ^^ false = false`.
   - identity: `(ip₁ ^^ τ₁) ^^ (ip₂ ^^ τ₂) = (ip₁ ^^ ip₂) ^^ (τ₁ ^^ τ₂)` and `gf2Dot_xor M₁ M₂`.

6. [s6] [ELEM] Glue: assemble `s1`–`s5` into `False`.

   1. `obtain ⟨X₁, f₁, g₁, X₂, f₂, g₂, hv₁, hv₂, hf₁, hg₁, hf₂, hg₂⟩ :=
      xorD58_circuit_extract W hcsize hGmix hD hJcard hJ ha_out hb_out hα₀ hg0`.
   2. `hU := xorD58_gate1_solve hobs ha (fun w => W.digit w α₀) X₁ f₁ g₁ hf₁ hg₁ hv₁`
      (the Class4 hypotheses of `s1` are syntactically those of `s2` with `U := fun w => W.digit w α₀`,
      up to beta-reduction; if `exact` balks, `simpa using`).
   3. `toForm : ∀ h : u64 → Bool, Class5 h → WireForm h` (with `U = W.digit · α₀`). Cases on Class5:
      - `O i` → W1 `⟨i, _⟩`.
      - `M m` (`5 ≤ m`, `m ≠ a`, `m ≠ b`) → W2 `⟨m, h5, hmb, _⟩`.
      - `w_a` → W3 with `ε = false`: `w_a = w_a ^^ (false && _)` by `simp`.
      - `U` → by `rcases hU` with the same `ε` and parameter, `fun w => (hh w).trans (hUw w)`.
      - `o_{i₀} ⊕ U` → by `rcases hU`, same form with `!ε`: for every `w`,
        `o ^^ (x ^^ ζ ^^ (ε && o)) = (x ^^ ζ ^^ (!ε && o))` (Bool: `cases ε <;> cases o <;> simp`,
        or `cases` on all four atoms and `decide`).
   4. `cases X₂`:
      - `false`: `hv₂ w : w_b = boolBin false (f₂ w) (g₂ w) = (f₂ w && g₂ w)` (`simp [boolBin]` or `rfl`);
        `exact xorD58_wireForm_and_barrier hobs ha hb hab f₂ g₂ (toForm f₂ hf₂) hv₂'`.
      - `true`: `obtain ⟨M, n, τ, hM, hτs, hτb, hrep⟩ :=
        xorD58_wireForm_pair_linRep ha hab f₂ g₂ (toForm f₂ hf₂) (toForm g₂ hg₂)`;
        `exact highBit_ne_gf2Linear hobs hb M (by omega) τ n hτs hτb
          (fun w => (hv₂ w).trans (by simp [boolBin]; exact hrep w))` (here
        `boolBin true x y = (x ^^ y)` definitionally).

## 4. Supporting Evidence & Positive Test Cases

All checks are in `scratch/verify_xor.py` (uses the bit-exact `decorationObs(1,1)` model copied into
`scratch/obs11.py` from the parent's `verify_allMix.py`); output `ALL CHECKS PASSED`.

**Part A (s2), symbolic truth tables over atoms `w_a, w_m, w_m', o_i, o_i', o_{i₀}, U`.** For each
of the 32 `(op, class_f, class_g)` triples:
- refuted triples: under the named witness constraints (e.g. `B1_00(i)`: `w_a = w_m = 1, o_i = 0`;
  `2^a`: `w_a = 1, w_m = w_m' = 0`), the equation `w_a = op(f, g)` fails for **every** assignment of
  the remaining atoms (including `U`). `(O,O)` XOR checked both with `o_i' := o_i` at `2^a` and with
  `pair_01_B0` constraints.
- surviving triples: `w_a = op(f, g)` ⟺ `U = claim` for **all** 2^7 assignments.
Result: **22 refuted, 10 surviving** (`AND(A,A)`, `AND(G,G)`, `XOR(O,A)×2`, `XOR(O,G)×2`,
`XOR(M,A)×2`, `XOR(M,G)×2`), exactly the table in s2.

Hand trace of one survivor, `XOR(G, M m)`: `w_a = (o_{i₀} ⊕ U) ⊕ w_m` ⇒ `U = w_a ⊕ w_m ⊕ o_{i₀}`;
e.g. `w_a = 1, w_m = 0, o_{i₀} = 1` gives `U = 0` and indeed `(1 ⊕ 0) ⊕ 0 = 1 = w_a`.

**Part B (s3).** All 12 leaves (form × ε × `i = i₀`?) refuted symbolically for every value of `Y`
and of the unconstrained atoms. Example W4, `ε = 1`, `i ≠ i₀` on `T_B1(r)` from `pair_01_B1 i i₀`:
`f = 1 ⊕ 0 ⊕ (1 ∧ 1) = 0`, so `w_b = 1 ≠ 0 ∧ Y`.

**Part C (s4/s5).** For all 10 (form, ε) pairs the representation table of s5 satisfies the identity
on all 16 assignments of `(w_a, w_m, o_i, o_{i₀})`, `|M| ≤ 2`, `τ(v, v) = n ∧ v` for `v ∈ {0,1}`,
`τ(0, 0) = 0`. The pair rule `(n₁∧v) ⊕ (n₂∧v) = (n₁⊕n₂)∧v` and the s4 algebra
`v = ip ⊕ (n∧v) ⇒ ip ⊕ (¬n ∧ v) = 0` checked on all 8 assignments.

**Part D (real obs).** `pair_11_B0, pair_11_B1, pair_00_B1, pair_01_B0, pair_01_B1` hold for all
64×64 index pairs; the 64×64 GF(2) matrix of obs bits on `seed64` has **rank 64** (so `lin_indep`,
which `s4` consumes, is consistent); 4000 random `WireForm` XOR pairs (random `a ≠ b ≥ 5`, `i₀`,
shapes, `ε`, `i`, `m ≠ b`) are all refuted on `seed64 ∪ {2^b, 2^a, 2^a ⊕ 2^b}`.

## 5. Adversarial Refutation & Falsification Attempts

1. **Is gate 1's mixedness needed?** The parent sketch used `⟨1,_⟩ ∈ G_mix c` to drop `(O,O)`,
   `(M,M)`, `(M,A)`, `(A,A)`. Probe: drop it. `(O,O)` XOR is refuted by `2^a`/`pair_01_B0`,
   `(M,M)` by `2^a`, `(A,A)` XOR by `2^a`; `(M,A)` XOR and `(A,A)` AND *survive* but land in
   disjunct 3 (`U = w_a ⊕ w_m`) and disjunct 1 (`U = w_a`). Part A confirms all 32. So s2 is true
   without mixedness — fewer hypotheses, less Lean (no wire-support computation at gate 1).
2. **`i = i'`, `i = i₀`, `m = m'` coincidences.** `pair_01_*` require distinct indices; every use is
   guarded (`(O i, O i')` XOR splits on `i = i'`; W4 `ε = true` splits on `i = i₀`). All other
   witnesses use `pair_00_*`/`pair_11_*`, valid for equal indices, or `2^a`/`2^b`, which only need
   `m ≠ a`/`m ≠ b`. `m = m'` is harmless at `2^a` (both bits `0`).
3. **Duplicate mask bits in s5.** `M₁ ^^^ M₂` may cancel bits (e.g. `U ⊕ G = o_{i₀}`): weight only
   decreases, and the union bound is an upper bound, so `≤ 4` still holds. `gf2Dot_xor` is exact.
4. **Parity of `τ` in s4.** Both `n = true` (odd number of high bits, e.g. `w_m`) and `n = false`
   (even, e.g. `w_a ⊕ w_m`, or `τ = 0`) are handled by `chi := !n`; weight budget `5 + 0 + 1 = 6`.
   With `n = true` and `M = 0` (`w_b = w_m`), lin_indep gives `chi = !true = false`, `M = 0`, and the
   `2^b` evaluation still contradicts. With `n = false`, `chi = true` and `lin_indep`'s third output
   `chi = false` already contradicts; using the first component plus `2^b` covers both uniformly.
5. **`D = 57`?** Impossible here: `α₀ ∉ J` and `|J| = 57` force `D ≥ 58`; the pigeonhole in s1 only
   needs `D ≤ 58`, valid for `D = 58`.
6. **Gate 2 reading gate 1 twice / gate 0 twice.** `AND(G1,G1)`: `f₂ = w_a` is W3 `ε=false`, refuted at
   `2^b`. `XOR(x, x)`: `f ⊕ f = 0`: s5 gives `M = M₁ ^^^ M₁` (weight `≤ 4`), `τ = τ₁ ⊕ τ₁`; s4 refutes
   (`M = 0` and `w_b(2^b) = 1 ≠ 0`). Covered.
7. **Constant gates.** Excluded: `hgf2_nonempty` needs `wireUsesObs ∨ wireUsesGuess`, supplied by
   `hGmix`; a `const` line has empty support (handled inside the copied `hgf2_nonempty`).
8. **Index type of `⟨1, by omega⟩`.** The statements of s1 and the target both bind `hcsize` before
   use, so `by omega` elaborates identically; the glue passes `ha_out`, `hb_out`, `hg0` unchanged.

No counterexample found; every leaf of every case split has a named contradiction.

## 6. Freshness & Anti-Recycling Audit

- §5/§6 of the briefing: 0 prior attempts, no retired or failed subgoals here.
- The five `[LEMMA]` names are new (`xorD58_*`, `highBit_ne_gf2Linear`); none appear in
  `get_accessible_nodes`. They are not copies of unproved siblings: `oneObs_r1_xor_linear_impossible`
  and `oneObs_r1_and_impossible` (unproved, another branch) state different shape families
  (`Y₀`-based) and are **not** cited. No step cites an unproved node.
- No `§10` lemma applies (`digitBits_allOnes_forcing_k` etc. concern other regimes; `hforce` is not
  needed since `hD` is given).

## 7. Open Risks

- **s1 Lean plumbing** is the longest child; risk is only in transcription (copying
  `hgf2_nonempty`/`hwire_gate_lt` from the compiled parent scaffold). The mathematics is trivial.
- **s2 `first`-combinator closure**: the parent findings warn that an unknown identifier inside
  `first | … | …` is an error, not a failure; each branch must bind the same names. The 10 survivor
  goals should be closed explicitly, not by `first`.
- **Beta-reduction mismatch** between s1's Class4 (`W.digit w α₀`) and s2's (`U w`) in the glue:
  harmless (`fun w => W.digit w α₀` applied to `w` beta-reduces); use `simpa using` if needed.
- **s4 `M = 0` vs `0#64`**: `lin_indep` returns `M = 0` with `(0 : u64)`, while `gf2Dot_zero` is
  stated for `0#m`. These are definitionally equal; after `subst` use `simp` (which knows
  `gf2Dot_zero` as a simp lemma) or `show gf2InnerProduct 0#64 _ = _`. The obs4 scaffold
  (lines ~713–718) handles the same mask equation via `congrArg (·.getLsbD i)`.
- **s5 weight lemmas**: bounding `weight (2^i ^^^ E)` needs a small subset argument; template `wt2`
  exists. If awkward, the prover can prove `single` per-row with explicit `{i, i₀}` subsets.
