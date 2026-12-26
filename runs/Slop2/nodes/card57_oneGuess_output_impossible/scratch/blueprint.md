# Blueprint: card57_oneGuess_output_impossible
Revision: 1

## 1. Statement
We must prove:
```lean
theorem card57_oneGuess_output_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGg1 : (G_guess c).card = 1)
    (hout : ∃ r ∈ G_guess c, ∃ k : Fin 64, c.outputs k = Cslib.Circuits.Wire.gate r)
    (hforce2 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 56 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ →
          ¬ (digitBits rs g e₁ = true ∧ digitBits rs g e₂ = true)) : False
```
In plain mathematics: suppose `obs : u64 → u64` satisfies the 10-field empirical and 2-adic specification `DecObsProps11`, and a 3-gate GF(2) circuit `c` over 64 observation bits and `D = digitWidth rs` mixed-radix guess bits inverts `obs` with injective outputs. Suppose the 5 obs-only outputs are `S_obs c = {0, 1, 2, 3, 4}`, there are 57 guess-only outputs and 2 mixed outputs, there is a unique guess-only gate `γ ∈ G_guess c` which is itself wired to some output `k₀`, and the `k = 2` all-ones forcing property `hforce2` holds for every 56-element subset `J ⊆ Fin D`. Then `False`.

**Calibration**: This is a substantial, self-contained 3-gate circuit refutation roughly comparable to `mixed_allThree_impossible` in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) (lines 3545–3601), except that `γ` can sit at any gate index (`0`, `1`, or `2`), `|J| = 56` introduces two-extra-wire slack (`hforce2`), and `Minecraft/Decoration/Example_1_0.lean` is a `module` whose internal Layer-3 wire helpers are private. A monolithic formalization would run ~620 lines mixing four distinct mathematical layers (circuit/program wire extraction, GF(2) linear/AND-factor barriers on `DecObsProps11`, second-mixed-gate linear-vs-third-wire elimination, and the 4-form `hforce2` refutation). Accordingly, the theorem breaks cleanly into **four genuinely independent, parallel `[LEMMA]` subgoals** (`s1`–`s4`) plus a ~15-line integration step (`s5`), with difficulty genuinely distributed across the four orthogonal layers.

## 2. Strategy
We decouple the circuit syntax, the GF(2) empirical barriers, the second-mixed-gate elimination, and the `hforce2` combinatorial refutation via a single unifying abstraction — **high-bit linear wire forms**:
1. **Circuit-to-semantics extraction (`s1`)**: From `hsize`, `hinj`, `hobsEq`, `h57`, `hmix2`, `hGg1`, `hout`, the gate partition forces `c.size = 3`, `G_const = G_obs = ∅`, `G_guess = {γ}`, and `G_mix = {r₀, r₁}` with `r₀ < r₁` outputting pairwise distinct high bits `k₀, a, b ≥ 5`. The 56 remaining guess-only outputs `T := (S_guess c).erase k₀` biject onto `J := guessInIndices c` (`|J| = 56`). Regardless of whether `γ` sits at index `0`, `1`, or `2`, `unique_guessGate_shape` forces `γ` to combine two guess inputs, `earliestMixGate_arg_of_oneGuessGate` forces `r₀` to combine an obs bit `o_{i₀}` with `w_{k₀}` or a guess input, and every wire before `r₁` is an obs bit, `w_a` (obs-using), `w_{k₀}` (obs-free), or a guess input (obs-free). This eliminates all `Cslib.Circuits` / `Gf2Circuit` syntax from the rest of the proof.
2. **Unified high-bit linear and `AND`-factor barriers (`s2`)**: Define a high-linear form `linEval obs L T' w := L.foldr (o_i ⊕ ·) (T'.foldr (w_x ⊕ ·) false)` where every `x ∈ T'` satisfies `5 ≤ x ∧ x ≠ b`. Using `DecObsProps11.lin_indep` on `seed64` (weight `≤ |L| + 1 ≤ 3 ≤ 6`) followed by evaluation at `BitVec.twoPow 64 b.val`, no such form with `|L| ≤ 2` can equal `w_b`. Using `BitVec.twoPow 64 b.val` (when `L = []`) and `pair_00_B1` / `pair_11_B1` on `B₁` (when `L = [i]`), no such form with `|L| ≤ 1` can be an `AND`-factor of `w_b`.
3. **Second-mixed-gate third-wire forcing (`s3`)**: Whenever two extra wires `e₁, e₂` both admit high-linear representations (`|L| ≤ 1`, high bits `≠ b`), every wire before `r₁` inside `J ∪ {e₁, e₂}` is also high-linear with `|L| ≤ 1`. Hence if `r₁` reads no wire outside `J ∪ {e₁, e₂}`, `r₁` is immediately refuted by `s2` (`XOR` gives `|L| ≤ 2`, `AND` gives an `|L| ≤ 1` factor) — collapsing all 49 wire-pair cases into one uniform argument. Therefore `r₁` must read a third extra wire `α₁ ∉ J ∪ {e₁, e₂}` paired with an obs-using wire (`o_{i₁}` or `w_a`), forcing `α₁ = w_b ⊕ o_{i₁}` or `α₁ = w_b ⊕ w_a`.
4. **4-form `hforce2` refutation (`s4`)**: `r₀` immediately forces `α₀ ∉ J` with `α₀ = w_a ⊕ o_{i₀}`. Gate `γ` splits exhaustively into four forms: Form (1) `β = w_{k₀}`, Form (2) `β = w_{k₀} ⊕ w_{m₀}`, Form (3) `w_{k₀} = β₁ ∧ β₂`, Form (4) `w_{k₀} = β₁ ⊕ β₂`. In every form (using `s3` when only two extra wires are present), we obtain three pairwise distinct wires outside `J` (ruling out `digitWidth rs ≤ 58` by cardinality `56 + 3 = 59 > 58`) and exhibit an explicit seed in `H = {w : ∀ m ∈ T, w_m = true}` — namely `allOnes`, a `pair_00_B1` seed, `allOnes ⊕ 2^a`, or `allOnes ⊕ 2^a ⊕ 2^{k₀}` — where two distinct extra wires are simultaneously `true`, contradicting `hforce2`.

Difficulty is genuinely distributed across the four orthogonal, mutually independent subgoals `s1`–`s4`, so no single step is tagged `[CRUX]`. Architecture and Layer-3 wire-helper patterns are adapted from [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) and the parent blueprint [nodes/regime_card57_impossible/scratch/blueprint.md](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/regime_card57_impossible/scratch/blueprint.md).

## 3. Proof

1. `[s1]` `[LEMMA]` `card57_oneGuess_output_structure : ∀ {obs : u64 → u64} {rs : List ℕ} {c : Gf2Circuit (64 + digitWidth rs) 64}, c.size ≤ 3 → CircuitInverts obs rs c → Function.Injective c.outputs → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_guess c).card = 1 → (∃ r ∈ G_guess c, ∃ k : Fin 64, c.outputs k = Cslib.Circuits.Wire.gate r) → ∃ (g : u64 → Fin rs.prod) (T : Finset (Fin 64)) (J : Finset (Fin (digitWidth rs))) (k₀ a b : Fin 64), J.card = 56 ∧ 5 ≤ k₀.val ∧ 5 ≤ a.val ∧ 5 ≤ b.val ∧ k₀ ≠ a ∧ k₀ ≠ b ∧ a ≠ b ∧ k₀ ∉ T ∧ a ∉ T ∧ b ∉ T ∧ (∀ m ∈ T, 5 ≤ m.val) ∧ (∀ j ∈ J, ∃ m ∈ T, ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val) ∧ (∃ (isXor_γ : Bool) (p q : Fin (digitWidth rs)), ∀ w : u64, w.getLsbD k₀.val = boolBin isXor_γ (digitBits rs (g w) p) (digitBits rs (g w) q)) ∧ (∃ (isXor₀ : Bool) (i₀ : Fin 64), (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD k₀.val)) ∨ (∃ α₀ : Fin (digitWidth rs), ∀ w : u64, w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (digitBits rs (g w) α₀))) ∧ (∃ (isXor₁ : Bool) (u v : u64 → Bool) (uObs vObs : Prop), (uObs ∨ vObs) ∧ (∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (u w) (v w)) ∧ ((∃ i : Fin 64, ∀ w, u w = (obs w).getLsbD i.val) ∨ (∀ w, u w = w.getLsbD a.val) ∨ (¬ uObs ∧ ∀ w, u w = w.getLsbD k₀.val) ∨ (¬ uObs ∧ ∃ j : Fin (digitWidth rs), ∀ w, u w = digitBits rs (g w) j)) ∧ ((∃ i : Fin 64, ∀ w, v w = (obs w).getLsbD i.val) ∨ (∀ w, v w = w.getLsbD a.val) ∨ (¬ vObs ∧ ∀ w, v w = w.getLsbD k₀.val) ∨ (¬ vObs ∧ ∃ j : Fin (digitWidth rs), ∀ w, v w = digitBits rs (g w) j)))`

   **Why massively simpler than the parent goal**: Pure circuit/program syntax-to-semantics extraction; contains zero `DecObsProps11` properties, zero `obsMask`/`gf2InnerProduct`/`lin_indep`, zero `hforce2`, and zero test-seed refutations.

   **Complete Bedrock Proof**:
   - **Witness & input trace formulas**: From `hinv`, instantiate `W : InvWitness obs rs c := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩` and set `g := W.guess`. By `BitVec.getLsbD_ofFnLE`, `∀ w k, W.tr w (c.outputs k) = w.getLsbD k.val`. By `Cslib.Circuits.Program.trace_input`, `inputWires_castAdd`, and `inputWires_natAdd` (all public in `Minecraft/Computability/Unranker.lean`):
     - `W.tr w (.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val`,
     - `W.tr w (.input (Fin.natAdd 64 j)) = digitBits rs (g w) j`.
   - **Gate-class partition & rigid counts**:
     - Using `Finset.card_filter_add_card_filter_not` three times on `Finset.univ : Finset (Fin c.size)` (exactly as in `regime_card57_impossible`), `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size`.
     - Every `k ∈ S_mix c` has `wireUsesObs` and `wireUsesGuess`. Its output wire `c.outputs k` cannot be `.input idx`, since `Program.wireSupport (.input idx) = {idx}` (`Cslib.Circuits.Program.wireSupport_input`) cannot contain both an index `< 64` and an index `≥ 64`. Thus `c.outputs k = .gate r` with `r ∈ G_mix c`.
     - By `Finset.card_le_card`, `Finset.card_image_of_injective` (with `hinj` and `Cslib.Circuits.Wire.gate.inj`), `(S_mix c).card ≤ (G_mix c).card`.
     - Combined with `hmix2 : (S_mix c).card = 2`, `hGg1 : (G_guess c).card = 1`, and `hsize : c.size ≤ 3`, arithmetic (`omega`) yields `c.size = 3`, `(G_mix c).card = 2`, `G_const c = ∅`, and `G_obs c = ∅`.
   - **Unique `γ`, ordered `r₀ < r₁`, and outputs `k₀, a, b`**:
     - Unpack `hout` to obtain `γ ∈ G_guess c` and `k₀ : Fin 64` with `c.outputs k₀ = .gate γ`. Since `(G_guess c).card = 1`, `G_guess c = {γ}` (`Finset.card_eq_one` + membership). Since `γ ∈ G_guess c`, `k₀ ∈ S_guess c`.
     - Since `(G_mix c).card = 2`, `G_mix c` is nonempty; set `r₀ := (G_mix c).min' hne`. Then `r₀ ∈ G_mix c` (`Finset.min'_mem`) and `∀ r ∈ G_mix c, r₀ ≤ r` (`Finset.min'_le`). The erased set `(G_mix c).erase r₀` has card `1` (`Finset.card_erase_of_mem`); pick its unique element `r₁`. Then `r₁ ∈ G_mix c`, `r₁ ≠ r₀`, hence `r₀ < r₁` and `G_mix c = {r₀, r₁}`.
     - Since `(S_mix c).image c.outputs ⊆ (G_mix c).image .gate` and both finsets have card `2`, `Finset.eq_of_subset_of_card_le` gives equality. Hence there exist `a ∈ S_mix c` with `c.outputs a = .gate r₀` and `b ∈ S_mix c` with `c.outputs b = .gate r₁`.
   - **High-bit and distinctness bounds**:
     - Set `T := (S_guess c).erase k₀`. Every `x ∈ S_guess c` satisfies `¬ wireUsesObs c (c.outputs x)`, hence `x ∉ S_obs c = {0, 1, 2, 3, 4}`, so `5 ≤ x.val`. Every `x ∈ S_mix c` satisfies `wireUsesGuess c (c.outputs x)`, hence `x ∉ S_obs c = {0, 1, 2, 3, 4}`, so `5 ≤ x.val`. Thus `5 ≤ k₀.val`, `5 ≤ a.val`, `5 ≤ b.val`, and `∀ m ∈ T, 5 ≤ m.val`.
     - Since `r₀ ≠ r₁`, `c.outputs a ≠ c.outputs b`, so `a ≠ b`. Since `S_guess c` (`¬ wireUsesObs`) and `S_mix c` (`wireUsesObs`) are disjoint, `k₀ ≠ a`, `k₀ ≠ b`, `a ∉ T`, `b ∉ T`. By `Finset.notMem_erase`, `k₀ ∉ T`.
   - **Bijection between `T` and `J := guessInIndices c` (`J.card = 56`)**:
     - For any `m ∈ T`: `m ∈ S_guess c` and `m ≠ k₀`. Case-splitting `c.outputs m`:
       - If `.gate r`: then `r ∈ G_guess c = {γ}`, so `r = γ` and `c.outputs m = .gate γ = c.outputs k₀`, whence `m = k₀` by `hinj`, contradicting `m ∈ T`.
       - If `.input idx`: `wireUsesGuess` gives `64 ≤ idx.val`, so `idx = Fin.natAdd 64 j` for `j := ⟨idx.val - 64, by omega⟩`, proving `j ∈ J`.
     - Conversely, for any `j ∈ J`, unpack `m : Fin 64` with `c.outputs m = .input (Fin.natAdd 64 j)`. Then `¬ wireUsesObs` and `wireUsesGuess` hold for `c.outputs m`, so `m ∈ S_guess c`; and `m ≠ k₀` (since `.input _ ≠ .gate γ`), so `m ∈ T`, and `digitBits rs (g w) j = W.tr w (.input (Fin.natAdd 64 j)) = W.tr w (c.outputs m) = w.getLsbD m.val`.
     - By `Finset.card_bij` sending `m ∈ T` to its unique `j ∈ J` (injective by `hinj`, surjective by the converse above), `J.card = T.card = (S_guess c).card - 1 = 56`.
   - **Local GF(2) gate-decomposition helpers** (directly following `Minecraft/Decoration/Example_1_0.lean` lines 2285–2387):
     - `program_wire_gate_lt`: by induction on `p : Program gf2Sig n g` using `Fin.lastCases`, `Program.lines_gate_last`, `Program.lines_gate_castSucc`, any line `r` reading `.gate j` satisfies `j < r`.
     - `program_trace_gate` and `program_wireSupport_gate`: immediate from `Program.lines_eval`.
     - `gf2_gate_nonempty_cases`: for any gate `r` with `wireUsesObs` or `wireUsesGuess`, `(c.program.lines r).op` cannot be `.const _` (empty support), so `∃ isXor v v'` with both wires referencing only gates `< r`, `wireSupport (.gate r) = wireSupport v ∪ wireSupport v'`, and `trace x (.gate r) = boolBin isXor (trace x v) (trace x v')`.
   - **Gate `γ` (`w_{k₀}`)**:
     - Apply `gf2_gate_nonempty_cases` to `γ ∈ G_guess c`, obtaining `isXor_γ, v, v'`.
     - For any argument `u ∈ {v, v'}`: `wireSupport u ⊆ wireSupport (.gate γ)`, so `¬ wireUsesObs c u`. If `u = .gate k`, then `k < γ`, and `¬ wireUsesObs c (.gate k)` forces `k ∈ G_const c ∪ G_guess c = {γ}`, contradicting `k < γ`. If `u = .input ι`, `¬ wireUsesObs` forces `64 ≤ ι.val`, so `ι = Fin.natAdd 64 j`.
     - Hence `v = .input (Fin.natAdd 64 p)` and `v' = .input (Fin.natAdd 64 q)`, giving `∀ w, w.getLsbD k₀.val = boolBin isXor_γ (digitBits rs (g w) p) (digitBits rs (g w) q)`.
   - **Earliest mixed gate `r₀` (`w_a`)**:
     - Apply `gf2_gate_nonempty_cases` to `r₀ ∈ G_mix c`, obtaining `isXor₀, v, v'`.
     - Every wire `u` before `r₀` satisfies: if `u = .input ι`, either `ι = Fin.castAdd D i` (obs input) or `ι = Fin.natAdd 64 j` (obs-free guess input); if `u = .gate k`, then `k < r₀`, so `k ∉ G_mix c` (by minimality of `r₀`) and `G_const = G_obs = ∅` forces `k ∈ G_guess c = {γ}`, i.e. `u = .gate γ` (obs-free).
     - Since `wireUsesObs c (.gate r₀)`, at least one of `v, v'` must be an obs input `.input (Fin.castAdd D i₀)` (swap via `boolBin_comm` if it is `v'`). Since `wireUsesGuess c (.gate r₀)` and obs inputs do not use guess, the other wire cannot be an obs input, so it is either `.gate γ` (evaluating to `w.getLsbD k₀.val`) or `.input (Fin.natAdd 64 α₀)` (evaluating to `digitBits rs (g w) α₀`).
   - **Second mixed gate `r₁` (`w_b`)**:
     - Apply `gf2_gate_nonempty_cases` to `r₁ ∈ G_mix c`, obtaining `isXor₁, w₁, w₂`.
     - Set `u := fun w => W.tr w w₁`, `v := fun w => W.tr w w₂`, `uObs := wireUsesObs c w₁`, `vObs := wireUsesObs c w₂`. Since `wireUsesObs c (.gate r₁)` and `wireSupport (.gate r₁) = wireSupport w₁ ∪ wireSupport w₂`, `uObs ∨ vObs` holds.
     - For any wire `w_arg ∈ {w₁, w₂}` before `r₁`:
       - `.input (Fin.castAdd D i)` yields Disjunct 1 (`∀ w, W.tr w w_arg = (obs w).getLsbD i.val`);
       - `.input (Fin.natAdd 64 j)` yields Disjunct 4 (`¬ wireUsesObs c w_arg` and `∀ w, W.tr w w_arg = digitBits rs (g w) j`);
       - `.gate k` has `k < r₁`, and since `G_const = G_obs = ∅`, `G_guess = {γ}`, `G_mix = {r₀, r₁}`, either `k = r₀` (Disjunct 2: `∀ w, W.tr w w_arg = w.getLsbD a.val`) or `k = γ` (Disjunct 3: `¬ wireUsesObs c (.gate γ)` and `∀ w, W.tr w w_arg = w.getLsbD k₀.val`).

2. `[s2]` `[LEMMA]` `card57_obs_highLinear_barriers : ∀ {obs : u64 → u64}, DecObsProps11 obs → ∀ (b : Fin 64), 5 ≤ b.val → (∀ (L T' : List (Fin 64)), L.length ≤ 2 → (∀ x ∈ T', 5 ≤ x.val ∧ x ≠ b) → ¬ ∀ w : u64, w.getLsbD b.val = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) ∧ (∀ (L T' : List (Fin 64)) (Y : u64 → Bool), L.length ≤ 1 → (∀ x ∈ T', 5 ≤ x.val ∧ x ≠ b) → ¬ ∀ w : u64, w.getLsbD b.val = (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false) && Y w))`

   **Why massively simpler than the parent goal**: Pure `BitVec` / `List` / `DecObsProps11` algebra; contains zero circuits, zero `rs`, zero `digitBits`, and zero `hforce2`.

   **Complete Bedrock Proof**:
   - **Helper lemmas** (all elementary 3–15 line inductions/rewrites):
     - `twoPow_getLsbD_self k : (BitVec.twoPow 64 k.val).getLsbD k.val = true` and `twoPow_getLsbD_ne k m (h : m ≠ k) : (BitVec.twoPow 64 k.val).getLsbD m.val = false` (from `BitVec.getLsbD_twoPow`).
     - `allOnes_xor_ofNat_getLsbD_true` for `r : Fin 32` and `5 ≤ x.val < 64`: `(BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD x.val = true` (from `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`).
     - `seed64_high_bit` for `r : Fin 64` and `5 ≤ x.val < 64`: `(seed64 r).getLsbD x.val = decide (32 ≤ r.val)` (split on `r.val < 32`, using `Nat.testBit_lt_two_pow` and `allOnes_xor_ofNat_getLsbD_true`).
     - `gf2Dot_obsMask L c v : (gf2InnerProduct (obsMask L) v ^^ c) = L.foldr (fun i acc => v.getLsbD i.val ^^ acc) c` (induction on `L` using public `gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit` from `Minecraft/Computability/CircuitIR.lean`).
     - `obsMask_weight_le L : (Finset.univ.filter (fun t : Fin 64 => (obsMask L).getLsbD t.val = true)).card ≤ L.length` (induction on `L` using `Finset.card_insert_le` and `twoPow_getLsbD_ne`).
     - `foldr_xor_twoPow_false T' (hT' : ∀ x ∈ T', x ≠ b) : T'.foldr (fun x acc => (BitVec.twoPow 64 b.val).getLsbD x.val ^^ acc) false = false` (induction on `T'` using `twoPow_getLsbD_ne`).
   - **Part 1 (Linear XOR barrier, `|L| ≤ 2`)**:
     - Assume `heq : ∀ w, w.getLsbD b.val = L.foldr (o_i ⊕ ·) (T'.foldr (w_x ⊕ ·) false)`.
     - Prove by induction on `T'` that for all `r : Fin 64`:
       `T'.foldr (fun x acc => (seed64 r).getLsbD x.val ^^ acc) false = (decide (T'.length % 2 = 1) && decide (32 ≤ r.val))` (using `seed64_high_bit` and case analysis on `decide (32 ≤ r.val)`).
     - Set `χ := decide (T'.length % 2 = 0)`. For every `r : Fin 64`, evaluating `heq` at `seed64 r` and rewriting `L.foldr` via `gf2Dot_obsMask` gives
       `decide (32 ≤ r.val) = (gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ (decide (T'.length % 2 = 1) && decide (32 ≤ r.val)))`,
       whence by Boolean truth table (checking `T'.length % 2` and `decide (32 ≤ r.val)`):
       `(gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ false ^^ (χ && decide (32 ≤ r.val))) = false`.
     - By `obsMask_weight_le L`, `weight(obsMask L) + false.toNat + χ.toNat ≤ L.length + 0 + 1 ≤ 2 + 1 = 3 ≤ 6`.
     - Apply `hobs.lin_indep (obsMask L) false χ` to obtain `hmask0 : obsMask L = 0#64` (note: this handles duplicate indices in `L` and odd `|T'|` cleanly without ever needing `obsMask L ≠ 0` or `χ = true`!).
     - Therefore, for EVERY `w : u64`, by `gf2Dot_obsMask` and `gf2Dot_zero`:
       `L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false) = gf2InnerProduct 0#64 (obs w) ^^ T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false = T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false`.
     - Evaluating `heq` at `w := BitVec.twoPow 64 b.val` gives `true = false` by `twoPow_getLsbD_self` and `foldr_xor_twoPow_false`, contradiction.
   - **Part 2 (Linear `AND`-factor barrier, `|L| ≤ 1`)**:
     - Assume `heq : ∀ w, w.getLsbD b.val = (L.foldr (o_i ⊕ ·) (T'.foldr (w_x ⊕ ·) false) && Y w)`.
     - Match on `L`:
       - `L = []`: evaluate `heq` at `w := BitVec.twoPow 64 b.val`. LHS is `true`; `T'.foldr` is `false` by `foldr_xor_twoPow_false`, so RHS is `false && Y w = false`, contradiction.
       - `L = [i]`: prove by induction on `T'` that for all `r : Fin 32`, with `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`, `T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false = decide (T'.length % 2 = 1)` (since every `x ∈ T'` has `w.getLsbD x.val = true`). Also `w.getLsbD b.val = true`. Thus `heq w` forces `(obs w).getLsbD i.val ^^ decide (T'.length % 2 = 1) = true` for all `r : Fin 32`.
         - If `T'.length % 2 = 0`: `∀ r : Fin 32, (obs (allOnes 64 ^^^ ofNat 64 r.val)).getLsbD i.val = true`, contradicting `hobs.pair_00_B1 i i`.
         - If `T'.length % 2 = 1`: `∀ r : Fin 32, (obs (allOnes 64 ^^^ ofNat 64 r.val)).getLsbD i.val = false`, contradicting `hobs.pair_11_B1 i i`.
       - `L = _ :: _ :: _`: impossible since `L.length ≤ 1`.

3. `[s3]` `[LEMMA]` `card57_oneGuess_r1_third_wire : ∀ {obs : u64 → u64} {rs : List ℕ} (g : u64 → Fin rs.prod) (T : Finset (Fin 64)) (J : Finset (Fin (digitWidth rs))) (k₀ a b : Fin 64), 5 ≤ k₀.val → 5 ≤ a.val → k₀ ≠ b → a ≠ b → b ∉ T → (∀ m ∈ T, 5 ≤ m.val) → (∀ j ∈ J, ∃ m ∈ T, ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val) → (∃ (isXor₁ : Bool) (u v : u64 → Bool) (uObs vObs : Prop), (uObs ∨ vObs) ∧ (∀ w : u64, w.getLsbD b.val = boolBin isXor₁ (u w) (v w)) ∧ ((∃ i : Fin 64, ∀ w, u w = (obs w).getLsbD i.val) ∨ (∀ w, u w = w.getLsbD a.val) ∨ (¬ uObs ∧ ∀ w, u w = w.getLsbD k₀.val) ∨ (¬ uObs ∧ ∃ j : Fin (digitWidth rs), ∀ w, u w = digitBits rs (g w) j)) ∧ ((∃ i : Fin 64, ∀ w, v w = (obs w).getLsbD i.val) ∨ (∀ w, v w = w.getLsbD a.val) ∨ (¬ vObs ∧ ∀ w, v w = w.getLsbD k₀.val) ∨ (¬ vObs ∧ ∃ j : Fin (digitWidth rs), ∀ w, v w = digitBits rs (g w) j))) → (∀ (L T' : List (Fin 64)), L.length ≤ 2 → (∀ x ∈ T', 5 ≤ x.val ∧ x ≠ b) → ¬ ∀ w : u64, w.getLsbD b.val = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) → (∀ (L T' : List (Fin 64)) (Y : u64 → Bool), L.length ≤ 1 → (∀ x ∈ T', 5 ≤ x.val ∧ x ≠ b) → ¬ ∀ w : u64, w.getLsbD b.val = (L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false) && Y w)) → ∀ (e₁ e₂ : Fin (digitWidth rs)), (∃ L₁ T₁ : List (Fin 64), L₁.length ≤ 1 ∧ (∀ x ∈ T₁, 5 ≤ x.val ∧ x ≠ b) ∧ ∀ w : u64, digitBits rs (g w) e₁ = L₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T₁.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) → (∃ L₂ T₂ : List (Fin 64), L₂.length ≤ 1 ∧ (∀ x ∈ T₂, 5 ≤ x.val ∧ x ≠ b) ∧ ∀ w : u64, digitBits rs (g w) e₂ = L₂.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T₂.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) → ∃ α₁ : Fin (digitWidth rs), α₁ ∉ J ∧ α₁ ≠ e₁ ∧ α₁ ≠ e₂ ∧ ((∃ i₁ : Fin 64, ∀ w : u64, digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨ (∀ w : u64, digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val)))`

   **Why massively simpler than the parent goal**: Pure Boolean/List elimination of gate `r₁`; contains zero circuits, zero `DecObsProps11`, zero `hforce2`, and zero `BitVec` test seeds.

   **Complete Bedrock Proof**:
   - Let `linEval L T' w := L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T'.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)`, and say `IsLin f` if `∃ L T', L.length ≤ 1 ∧ (∀ x ∈ T', 5 ≤ x.val ∧ x ≠ b) ∧ ∀ w, f w = linEval L T' w`.
   - **XOR homomorphism of `linEval`**: By simple list inductions (`foldr_xor_shift : L.foldr (f · ⊕ ·) (c₁ ⊕ c₂) = L.foldr (f · ⊕ ·) c₁ ⊕ c₂` and `foldr_xor_append : (L₁ ++ L₂).foldr (f · ⊕ ·) c = L₁.foldr (f · ⊕ ·) false ⊕ L₂.foldr (f · ⊕ ·) c`), we have
     `linEval L₁ T₁ w ^^ linEval L₂ T₂ w = linEval (L₁ ++ L₂) (T₁ ++ T₂) w`.
   - **Helper `both_lin_impossible`**: If `IsLin u` (with `L_u, T_u`) and `IsLin v` (with `L_v, T_v`) and `∀ w, w.getLsbD b.val = boolBin isXor₁ (u w) (v w)`:
     - `isXor₁ = false` (`AND`): apply `hand L_u T_u v` directly (`L_u.length ≤ 1`), contradiction.
     - `isXor₁ = true` (`XOR`): apply `hlin (L_u ++ L_v) (T_u ++ T_v)` (`(L_u ++ L_v).length = L_u.length + L_v.length ≤ 2`, and `∀ x ∈ T_u ++ T_v, 5 ≤ x.val ∧ x ≠ b`), contradiction.
   - **Helper `extract_third`**: Suppose `∀ w, w.getLsbD b.val = boolBin isXor₁ (digitBits rs (g w) α₁) (other w)` with `α₁ ∉ J ∧ α₁ ≠ e₁ ∧ α₁ ≠ e₂` and `otherObs : Prop`, where `(other, otherObs)` satisfies the 4-way `WireAtom` predicate and `otherObs` holds:
     - Disjuncts 3 and 4 of `WireAtom` carry `¬ otherObs`, contradicting `otherObs`.
     - Disjunct 1 (`other w = (obs w).getLsbD i₁.val`):
       - If `isXor₁ = false`: `w_b = o_{i₁} && digit α₁` (`Bool.and_comm`), refuted by `hand [i₁] [] (fun w => digitBits rs (g w) α₁)`.
       - If `isXor₁ = true`: `w_b = digit α₁ ^^ o_{i₁}`, so `digit α₁ = w_b ^^ o_{i₁}`, returning `Or.inl ⟨i₁, _⟩`.
     - Disjunct 2 (`other w = w.getLsbD a.val`):
       - If `isXor₁ = false`: `w_b = w_a && digit α₁` (`Bool.and_comm`), refuted by `hand [] [a] (fun w => digitBits rs (g w) α₁)`.
       - If `isXor₁ = true`: `w_b = digit α₁ ^^ w_a`, so `digit α₁ = w_b ^^ w_a`, returning `Or.inr _`.
   - **Classify any `WireAtom (f, fObs)`**: Every `WireAtom (f, fObs)` satisfies EITHER `IsLin f` OR `(¬ fObs ∧ ∃ α₁, α₁ ∉ J ∧ α₁ ≠ e₁ ∧ α₁ ≠ e₂ ∧ ∀ w, f w = digitBits rs (g w) α₁)`:
     - Disjunct 1 (`o_i`): `IsLin` via `L = [i], T' = []`.
     - Disjunct 2 (`w_a`): `IsLin` via `L = [], T' = [a]` (`5 ≤ a.val, a ≠ b`).
     - Disjunct 3 (`w_{k₀}`): `IsLin` via `L = [], T' = [k₀]` (`5 ≤ k₀.val, k₀ ≠ b`).
     - Disjunct 4 (`¬ fObs`, `digit j`): if `j ∈ J`, obtain `m ∈ T` via `hJmap` (`5 ≤ m.val`, `m ≠ b` since `b ∉ T`), giving `IsLin` via `L = [], T' = [m]`; if `j = e₁`, `IsLin` via `(L₁, T₁)`; if `j = e₂`, `IsLin` via `(L₂, T₂)`; otherwise `j ∉ J ∧ j ≠ e₁ ∧ j ≠ e₂`, giving the right branch!
   - **Close `s3`**: Apply the classification to `(u, uObs)` and `(v, vObs)`:
     - `IsLin u` and `IsLin v` $\implies$ `both_lin_impossible`.
     - `u` is a 3rd extra wire `α₁` with `¬ uObs` $\implies$ `uObs ∨ vObs` gives `vObs` $\implies$ `extract_third` on `(α₁, v, vObs)`.
     - `v` is a 3rd extra wire `α₁` with `¬ vObs` $\implies$ `uObs ∨ vObs` gives `uObs` $\implies$ swap via `boolBin_comm` and apply `extract_third` on `(α₁, u, uObs)`.

4. `[s4]` `[LEMMA]` `card57_oneGuess_forms_impossible : ∀ {obs : u64 → u64} {rs : List ℕ}, DecObsProps11 obs → (∀ J : Finset (Fin (digitWidth rs)), J.card = 56 → digitWidth rs ≤ 58 ∨ ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) → ∀ e₁ e₂ : Fin (digitWidth rs), e₁ ∉ J → e₂ ∉ J → e₁ ≠ e₂ → ¬ (digitBits rs g e₁ = true ∧ digitBits rs g e₂ = true)) → ∀ (g : u64 → Fin rs.prod) (T : Finset (Fin 64)) (J : Finset (Fin (digitWidth rs))) (k₀ a b : Fin 64), J.card = 56 → 5 ≤ k₀.val → 5 ≤ a.val → 5 ≤ b.val → k₀ ≠ a → k₀ ≠ b → a ≠ b → k₀ ∉ T → a ∉ T → b ∉ T → (∀ m ∈ T, 5 ≤ m.val) → (∀ j ∈ J, ∃ m ∈ T, ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val) → (∃ (isXor_γ : Bool) (p q : Fin (digitWidth rs)), ∀ w : u64, w.getLsbD k₀.val = boolBin isXor_γ (digitBits rs (g w) p) (digitBits rs (g w) q)) → (∃ (isXor₀ : Bool) (i₀ : Fin 64), (∀ w : u64, w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (w.getLsbD k₀.val)) ∨ (∃ α₀ : Fin (digitWidth rs), ∀ w : u64, w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (digitBits rs (g w) α₀))) → (∀ (e₁ e₂ : Fin (digitWidth rs)), (∃ L₁ T₁ : List (Fin 64), L₁.length ≤ 1 ∧ (∀ x ∈ T₁, 5 ≤ x.val ∧ x ≠ b) ∧ ∀ w : u64, digitBits rs (g w) e₁ = L₁.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T₁.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) → (∃ L₂ T₂ : List (Fin 64), L₂.length ≤ 1 ∧ (∀ x ∈ T₂, 5 ≤ x.val ∧ x ≠ b) ∧ ∀ w : u64, digitBits rs (g w) e₂ = L₂.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T₂.foldr (fun x acc => w.getLsbD x.val ^^ acc) false)) → ∃ α₁ : Fin (digitWidth rs), α₁ ∉ J ∧ α₁ ≠ e₁ ∧ α₁ ≠ e₂ ∧ ((∃ i₁ : Fin 64, ∀ w : u64, digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨ (∀ w : u64, digitBits rs (g w) α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val)))) → False`

   **Why massively simpler than the parent goal**: Pure combinatorial `hforce2` refutation of the four explicit forms of gate `γ`; contains zero circuits, zero `obsMask`/`gf2InnerProduct`/`lin_indep`/`seed64`, and zero `r₁` casework.

   **Complete Bedrock Proof**:
   - **Helper 1 (`H`-membership)**: For any `w : u64`, if `∀ m ∈ T, w.getLsbD m.val = true`, then by `hJmap`, `∀ j ∈ J, digitBits rs (g w) j = true`. In particular:
     - Every `w ∈ B₁` (`BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`, `r : Fin 32`) satisfies `∀ m ∈ T, w_m = true` (since `∀ m ∈ T, 5 ≤ m.val`).
     - `BitVec.allOnes 64` satisfies `∀ m ∈ T, w_m = true`.
     - `BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val` satisfies `∀ m ∈ T, w_m = true` (since `a ∉ T`).
     - `BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 k₀.val` satisfies `∀ m ∈ T, w_m = true` (since `a ∉ T` and `k₀ ∉ T`).
   - **Helper 2 (`hF_of_three`)**: Given three pairwise distinct elements `x, y, z : Fin (digitWidth rs)` with `x ∉ J`, `y ∉ J`, `z ∉ J`:
     - Applying `hforce2 J hJcard`, the left disjunct `digitWidth rs ≤ 58` is impossible because `insert x (insert y (insert z J))` has cardinality `56 + 3 = 59` (by three applications of `Finset.card_insert_of_notMem`), contradicting `Finset.card_le_univ` (`≤ digitWidth rs ≤ 58`).
     - Hence the right disjunct `hF` holds: for any `w` with `∀ m ∈ T, w_m = true` and any distinct `e₁, e₂ ∉ J`, `¬ (digitBits rs (g w) e₁ = true ∧ digitBits rs (g w) e₂ = true)`.
   - **Solve gate `r₀` (`α₀ ∉ J` with `digitBits rs (g w) α₀ = w_a ⊕ o_{i₀}`)**:
     - Unpack `hr₀` to get `isXor₀, i₀`.
     - If `isXor₀ = false` (`AND`): on `B₁` (using `hobs.pair_00_B1 i₀ i₀`), `w_a = true` (since `5 ≤ a.val`) and `o_{i₀}(w) = false`, giving `true = false && _ = false`, contradiction.
     - Hence `isXor₀ = true` (`XOR`).
     - Left branch (`w_a = o_{i₀} ^^ w_{k₀}`): on `B₀` (using `hobs.pair_11_B0 i₀ i₀`), `w_a = w_{k₀} = false` (`5 ≤ a.val, 5 ≤ k₀.val`) and `o_{i₀}(w) = true`, giving `false = true ^^ false = true`, contradiction.
     - Right branch (`∃ α₀, ∀ w, w_a = o_{i₀} ^^ digitBits rs (g w) α₀`):
       - If `α₀ ∈ J`: `hJmap` gives `m ∈ T` (`5 ≤ m.val`) with `digitBits rs (g w) α₀ = w_m`. On `B₀` (`hobs.pair_11_B0 i₀ i₀`), `w_a = w_m = false` and `o_{i₀}(w) = true`, giving `false = true ^^ false = true`, contradiction.
       - Thus `α₀ ∉ J` and `∀ w, digitBits rs (g w) α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)`.
     - Notice `α₀` satisfies the `IsLin` premise of `hr₁_third` with `L₁ = [i₀]`, `T₁ = [a]` (`5 ≤ a.val`, `a ≠ b`).
   - **Shared killer for `α₁ = w_b ⊕ o_{i₁}`**:
     - Whenever `hF` holds and `α₁ ∉ J` with `α₁ ≠ α₀` satisfies `∀ w, digitBits rs (g w) α₁ = w_b ^^ o_{i₁}(w)`: obtain `r : Fin 32` from `hobs.pair_00_B1 i₀ i₁` (works even when `i₀ = i₁`), set `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`. Then `w ∈ H`, `w_a = w_b = true`, `o_{i₀}(w) = o_{i₁}(w) = false`, so `digit α₀ = true` and `digit α₁ = true`, contradicting `hF` on `(α₀, α₁)`.
   - **Classify gate `γ` (`w_{k₀} = boolBin isXor_γ (digit w p) (digit w q)`) into Forms (1)–(4)**:
     - **Case `p ∈ J` and `q ∈ J`**: `hJmap` gives `m_p, m_q ∈ T` (`m_p ≠ k₀`, `m_q ≠ k₀` since `k₀ ∉ T`). Evaluate at `BitVec.twoPow 64 k₀.val`: `true = boolBin isXor_γ false false = false`, contradiction.
     - **Case `p ∉ J, q ∈ J` (and symmetrically `p ∈ J, q ∉ J` via `boolBin_comm`)**: set `β := p ∉ J` and pick `m₀ ∈ T` (`5 ≤ m₀.val`, `m₀ ≠ k₀`, `m₀ ≠ b`) with `digit w q = w_{m₀}`.
       - `isXor_γ = false` (`AND`): evaluate at `BitVec.twoPow 64 k₀.val`: `true = _ && false = false`, contradiction.
       - `isXor_γ = true` (`XOR`): `∀ w, digitBits rs (g w) β = w_{k₀} ^^ w_{m₀}` (**Form (2)**).
         - Prove `α₀ ≠ β`: if `α₀ = β`, evaluate on `B₀` (`hobs.pair_11_B0 i₀ i₀`): `w_a = w_{k₀} = w_{m₀} = false` and `o_{i₀}(w) = true` give `true = false`, contradiction.
         - Invoke `hr₁_third α₀ β` (`L₁ = [i₀], T₁ = [a]`; `L₂ = [], T₂ = [k₀, m₀]`, using `hbT` for `m₀ ≠ b`) to obtain `α₁ ∉ J` with `α₁ ≠ α₀`, `α₁ ≠ β`.
         - `hF_of_three α₀ β α₁` gives `hF`.
         - If `α₁ = w_b ^^ o_{i₁}`: closed by the shared `pair_00_B1` killer.
         - If `α₁ = w_b ^^ w_a`: evaluate at `w* := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 k₀.val`. Since `a ∉ T`, `k₀ ∉ T`, `w* ∈ H` and `w*_{m₀} = true`; since `a ≠ k₀`, `w*_a = false` and `w*_{k₀} = false`; since `b ≠ a`, `b ≠ k₀`, `w*_b = true`. Thus `digit w* α₁ = true ^^ false = true` and `digit w* β = false ^^ true = true`, contradicting `hF` on `(α₁, β)`.
     - **Case `p ∉ J, q ∉ J, p = q`**: set `β := p ∉ J`.
       - `isXor_γ = true` (`XOR`): `w_{k₀} = digit β ^^ digit β = false`, contradicting evaluation at `BitVec.twoPow 64 k₀.val`.
       - `isXor_γ = false` (`AND`): `∀ w, digitBits rs (g w) β = w_{k₀}` (**Form (1)**).
         - Prove `α₀ ≠ β`: if `α₀ = β`, on `B₀` (`hobs.pair_11_B0 i₀ i₀`), `w_a = w_{k₀} = false` and `o_{i₀}(w) = true` give `true = false`, contradiction.
         - Invoke `hr₁_third α₀ β` (`L₁ = [i₀], T₁ = [a]`; `L₂ = [], T₂ = [k₀]`) to obtain `α₁ ∉ J` with `α₁ ≠ α₀`, `α₁ ≠ β`.
         - `hF_of_three α₀ β α₁` gives `hF`.
         - If `α₁ = w_b ^^ o_{i₁}`: closed by the shared `pair_00_B1` killer.
         - If `α₁ = w_b ^^ w_a`: evaluate at `w* := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val`. Since `a ∉ T`, `w* ∈ H`; `w*_a = false`, `w*_b = true` (`a ≠ b`), `w*_{k₀} = true` (`k₀ ≠ a`). Thus `digit w* α₁ = true` and `digit w* β = true`, contradicting `hF` on `(α₁, β)`.
     - **Case `p ∉ J, q ∉ J, p ≠ q`**: set `β₁ := p, β₂ := q` (`β₁ ≠ β₂`, `β₁ ∉ J`, `β₂ ∉ J`).
       - **`isXor_γ = false` (`AND`) — Form (3)** (`w_{k₀} = digit β₁ && digit β₂`):
         - If `α₀ = β₁`: on `B₁` (`hobs.pair_11_B1 i₀ i₀`), `w_{k₀} = w_a = true` and `o_{i₀}(w) = true` give `digit α₀ = false`, so `true = false && _ = false`, contradiction.
         - If `α₀ = β₂`: symmetric (by `Bool.and_comm`), same contradiction with `hobs.pair_11_B1 i₀ i₀`.
         - Otherwise `α₀ ≠ β₁` and `α₀ ≠ β₂`: `hF_of_three α₀ β₁ β₂` gives `hF`. Evaluate at `w* := BitVec.allOnes 64 ∈ H`: `w*_{k₀} = true` forces `digit w* β₁ = true` and `digit w* β₂ = true`, contradicting `hF` on `(β₁, β₂)`.
       - **`isXor_γ = true` (`XOR`) — Form (4)** (`w_{k₀} = digit β₁ ^^ digit β₂`):
         - If `α₀ ≠ β₁` and `α₀ ≠ β₂`: `hF_of_three α₀ β₁ β₂` gives `hF`. Take `w ∈ B₁ ⊆ H` from `hobs.pair_00_B1 i₀ i₀`: `w_a = w_{k₀} = true`, `o_{i₀}(w) = false`, so `digit w α₀ = true` and `digit w β₁ ^^ digit w β₂ = true`. Thus at least one of `digit w β₁`, `digit w β₂` is `true`, contradicting `hF` on `(α₀, β₁)` or `(α₀, β₂)`.
         - Otherwise `α₀ = β₁` or `α₀ = β₂`: by swapping `(β₁, β₂)` via `Bool.xor_comm`, WLOG `α₀ = β₁`. Then `digit w β₁ = w_a ^^ o_{i₀}(w)` and `digit w β₂ = w_{k₀} ^^ (w_a ^^ o_{i₀}(w))`.
           - Invoke `hr₁_third β₁ β₂` (`L₁ = [i₀], T₁ = [a]`; `L₂ = [i₀], T₂ = [k₀, a]`, noting `o_{i₀} ^^ (w_{k₀} ^^ (w_a ^^ false)) = w_{k₀} ^^ (w_a ^^ o_{i₀})`) to obtain `α₁ ∉ J` with `α₁ ≠ β₁`, `α₁ ≠ β₂`.
           - `hF_of_three β₁ β₂ α₁` gives `hF`.
           - If `α₁ = w_b ^^ o_{i₁}`: closed by the shared `pair_00_B1` killer (with `β₁ = α₀` and `α₁`).
           - If `α₁ = w_b ^^ w_a`: evaluate at `w* := BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val ∈ H`: `w*_a = false`, `w*_b = true`, `w*_{k₀} = true`, so `digit w* α₁ = true` and `digit w* β₁ ^^ digit w* β₂ = true`, forcing one of `digit w* β₁, digit w* β₂` to be `true`, contradicting `hF` on `(α₁, β₁)` or `(α₁, β₂)`.

5. `[s5]` `[ELEM]` Combine `s1`, `s2`, `s3`, and `s4` to discharge `card57_oneGuess_output_impossible`.

   Invoke `s1` on `hsize, hinv, hinj, hobsEq, h57, hmix2, hGg1, hout` to extract `g, T, J, k₀, a, b` and the semantic equations `hγ, hr₀, hr₁`. Invoke `s2` on `hobs, b, hb5` to obtain `hlin` and `hand`. Partially apply `s3` to `g, T, J, k₀, a, b, ..., hr₁, hlin, hand` to obtain `hr₁_third`. Pass `hobs, hforce2, g, T, J, k₀, a, b, ..., hγ, hr₀, hr₁_third` directly to `s4` to conclude `False`.

## 4. Supporting Evidence & Positive Test Cases
All empirical primitives, linear/AND-factor barriers, pigeonhole bounds, and algebraic test seeds were verified programmatically in `scratch/verify_oneGuess_output.py` against the exact `Xoroshiro128++` `decorationObs 1 1` from `Minecraft/Reference.lean` (cross-checked bit-for-bit: `obsTable11[0] = 0xa7b093feab808800`, `obsTable11[63] = 0xaeb59e2ee1f8a540`).

### Table 1: Exhaustive Verification of Every `DecObsProps11` Primitive Used in `s2` & `s4`
| Primitive / Barrier | Domain Tested | Total Cases | Failures | Used In |
|---|---|---:|---:|---|
| `pair_11_B0 i i` (`not_zero_B0`) | `i ∈ Fin 64` | 64 | 0 | `s4` |
| `pair_00_B1 i i` (`not_one_B1`) | `i ∈ Fin 64` | 64 | 0 | `s2`, `s4` |
| `pair_11_B1 i i` (`not_zero_B1`) | `i ∈ Fin 64` | 64 | 0 | `s2`, `s4` |
| `pair_00_B1 i j` (including `i = j`) | `(i, j) ∈ Fin 64 × Fin 64` | 4,096 | 0 | `s4` |
| `lin_indep` (`\|L\| ≤ 2, c1 = 0, χ ∈ {0, 1}`) | all `L` of size `≤ 2`, `χ ∈ {0, 1}` | 4,161 | 0 | `s2` |
| Unified `linear_and_factor_ne_highBit` (`b = 6`) | `L ∈ {[], [i]}` × `T' ∈ {[], [5], [7], [8], [7,8], [7,5]}` | 390 | 0 | `s2`, `s3` |

### Table 2: Concrete Verification of Algebraic Test Seeds (`a = 5, b = 6, k₀ = 7, m₀ = 8, T = {5..63} \ {5, 6, 7}`)
| Case / Form | Test Seed `w*` | `w* ∈ H` (`∀ m ∈ T, w*_m = 1`) | Wire 1 Value at `w*` | Wire 2 Value at `w*` | Contradiction |
|---|---|---:|---:|---:|---|
| Form (3) (`w_{k₀} = β₁ ∧ β₂`) | `allOnes 64` | `true` | `β₁ = 1` | `β₂ = 1` | `hF (β₁, β₂)` |
| Form (1) (`β = w_{k₀}`, `α₁ = w_b ⊕ w_a`) | `allOnes 64 ^^^ 2^5` | `true` | `α₁ = 1 ⊕ 0 = 1` | `β = 1` | `hF (α₁, β)` |
| Form (4) (`α₀ = β₁`, `α₁ = w_b ⊕ w_a`) | `allOnes 64 ^^^ 2^5` | `true` | `α₁ = 1 ⊕ 0 = 1` | `β₁ ⊕ β₂ = 1` | `hF (α₁, β₁/β₂)` |
| Form (2) (`β = w_{k₀} ⊕ w_{m₀}`, `α₁ = w_b ⊕ w_a`) | `allOnes 64 ^^^ 2^5 ^^^ 2^7` | `true` | `α₁ = 1 ⊕ 0 = 1` | `β = 0 ⊕ 1 = 1` (all 56 `m₀ ∈ T`) | `hF (α₁, β)` |

### Table 3: Boundary Pigeonhole Check for `hF_of_three` (`|J| = 56`)
| Width `D = digitWidth rs` | `\|Fin D \ J\|` | 3 Distinct Extra Wires Possible? | `D ≤ 58`? | Branch Taken |
|---:|---:|---:|---:|---|
| 56 | 0 | No | Yes | Refuted by `59 ≤ D` |
| 57 | 1 | No | Yes | Refuted by `59 ≤ D` |
| 58 | 2 | No | Yes | Refuted by `59 ≤ D` |
| 59 | 3 | Yes | No | `hF` holds |
| 60 | 4 | Yes | No | `hF` holds |

## 5. Adversarial Refutation & Falsification Attempts
We actively attacked every step `s1`–`s4` on degenerate inputs, index collisions, and gate orderings:

1. **Attack 1 — Arbitrary index of `γ ∈ {0, 1, 2}` (`s1`)**:
   If a proof assumed `γ = 0`, it would fail whenever `r₀ = 0, γ = 1, r₁ = 2` or `r₀ = 0, r₁ = 1, γ = 2`.
   *Resolution*: `s1` never constrains `γ.val`. Because `G_const = ∅` and `G_guess = {γ}`, `unique_guessGate_shape` forbids `γ` from reading ANY earlier gate at any index; `r₀ := (G_mix c).min'` guarantees no earlier gate is in `G_mix`, so any gate `< r₀` must be `γ`; and any gate `< r₁` lies in `{r₀, γ}` regardless of whether `γ < r₁` or `r₁ < γ`.

2. **Attack 2 — Duplicate indices `L = [i, i]` with odd `|T'|` in `s2` (`obs_linear_ne_highBit`)**:
   When `L = [i, i]` and `T' = [a]`, we have `obsMask L = 0` and `χ = decide (1 % 2 = 0) = false`, so `lin_indep` is vacuously satisfied on `seed64` and does NOT directly derive `False`!
   *Resolution*: `s2` does NOT derive `False` from `χ = false`; instead, `lin_indep` forces `obsMask L = 0`, which via `gf2Dot_obsMask` + `gf2Dot_zero` collapses `L.foldr` to `false` on ALL `w : u64`, leaving `w_b = T'.foldr (w_x ⊕ ·) false`, which is refuted unconditionally at `BitVec.twoPow 64 b.val` (since `∀ x ∈ T', x ≠ b`).

3. **Attack 3 — Diagonal collision `i₀ = i₁` in the shared `pair_00_B1` killer (`s4`)**:
   If `α₀ = w_a ⊕ o_{i₀}` and `α₁ = w_b ⊕ o_{i₁}` share the same observation bit `i₀ = i₁`, a lemma requiring `i₀ ≠ i₁` would fail.
   *Resolution*: `DecObsProps11.pair_00_B1` is universally quantified over all `(i, j) : Fin 64 × Fin 64` with no distinctness hypothesis, verified on all 4,096 pairs including all 64 diagonal pairs `i = j` (0 failures).

4. **Attack 4 — Wire collisions `α₀ = β` (Forms 1, 2) and `α₀ ∈ {β₁, β₂}` (Forms 3, 4) (`s4`)**:
   Without ruling out or handling these collisions, we would not have 3 distinct extra wires outside `J`, and `D ≤ 58` would survive.
   *Resolution*: In Forms (1) and (2), `α₀ = β` is refuted immediately on `B₀` via `pair_11_B0 i₀ i₀`. In Form (3), `α₀ = β₁` or `α₀ = β₂` is refuted immediately on `B₁` via `pair_11_B1 i₀ i₀`. In Form (4), `α₀ ∈ {β₁, β₂}` (WLOG `α₀ = β₁`) expresses `β₂ = w_{k₀} ⊕ w_a ⊕ o_{i₀}` and invokes `hr₁_third` (`s3`) to produce a third extra wire `α₁ ∉ J ∪ {β₁, β₂}`.

5. **Attack 5 — Wrong test seed `allOnes ⊕ 2^a` in Form (2) (`s4`)**:
   Python verified that in Form (2) (`β = w_{k₀} ⊕ w_{m₀}`), evaluating at `w = allOnes ⊕ 2^a` yields `β = 1 ⊕ 1 = 0` (failing to trigger `hF`).
   *Resolution*: Form (2) explicitly uses `w* = allOnes 64 ^^^ BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 k₀.val`. Because `a ∉ T` and `k₀ ∉ T`, `w* ∈ H` (so `w*_{m₀} = 1` for all `m₀ ∈ T`), while `w*_a = w*_{k₀} = 0` and `w*_b = 1`, setting both `α₁ = 1` and `β = 1`.

6. **Attack 6 — Missing `m₀ ≠ b` in Form (2) when invoking `hr₁_third` (`s4`)**:
   Calling `hr₁_third` on `β = w_{k₀} ⊕ w_{m₀}` with `T₂ = [k₀, m₀]` requires `∀ x ∈ [k₀, m₀], 5 ≤ x.val ∧ x ≠ b`, hence `m₀ ≠ b`.
   *Resolution*: `hbT : b ∉ T` is explicitly included in the output of `s1` and the hypotheses of both `s3` and `s4`, giving `m₀ ≠ b` immediately from `m₀ ∈ T`.

## 6. Freshness & Anti-Recycling Audit
- **Prior attempts / retired subgoals**: None (`Proof Attempts: 0`, `Decomposition Attempts: 0`; §6 and §9 of `context.md` are empty).
- **Accessible peers**: `--action=get_accessible_nodes` returned 10 in-progress nodes (`card57_allMix_impossible`, `card57_obs4_mix3_impossible`, `card57_oneConst_impossible`, `card57_oneGuess_nonOutput_impossible`, `card57_oneObs_impossible`, `digitBits_allOnes_forcing_k`, `decorationSeed_1_1_empirical_props`, `obs_only_regime_bounds`, `regime_card56_impossible`, `regime_card58_impossible`). None of `s1`–`s4` duplicates or cites any peer node.
- **Public definitions & library verification**: All referenced definitions (`DecObsProps11`, `boolBin`, `obsMask`, `seed64`, `wireUsesObs`, `wireUsesGuess`, `G_const`, `G_obs`, `G_guess`, `G_mix`, `S_obs`, `S_guess`, `S_mix`, `guessInIndices`, `CircuitInverts`, `InvWitness`) are in scope from the root scaffold, and all cited public theorems (`inputWires_castAdd`, `inputWires_natAdd`, `gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit`) were verified directly in `Minecraft/Computability/Unranker.lean` and `Minecraft/Computability/CircuitIR.lean`.
- **No recycling & massive simplification**: All four `[LEMMA]` steps (`s1`–`s4`) are fresh, mutually independent, self-contained, and strictly smaller than `card57_oneGuess_output_impossible` (each removing entire layers of the problem).

## 7. Open Risks
- **Layer-3 boilerplate in `s1`**: Because `Minecraft/Decoration/Example_1_0.lean` is a `module` with private Layer-3 helpers, `s1` must prove `program_wire_gate_lt`, `program_trace_gate`, `program_wireSupport_gate`, and `gf2_gate_nonempty_cases` locally (~100 lines, directly modeled on `Example_1_0.lean` lines 2285–2387). Total size of `s1` is ~240–270 lines, well within a single formal prover dispatch.
- **Tool availability note**: `lean_search_tool_bin` failed due to sandbox network restrictions and `lean_verifier_tool_bin` reported no configured local Lean project env var in the informal phase; all workspace declarations and public lemmas were verified directly against `Minecraft/Computability/CircuitIR.lean`, `Minecraft/Computability/Unranker.lean`, and `Minecraft/Decoration/Example_1_0.lean`.
