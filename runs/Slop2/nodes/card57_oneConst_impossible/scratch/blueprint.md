# Blueprint: card57_oneConst_impossible
Revision: 1

## 1. Statement
We must prove:
```lean
theorem card57_oneConst_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsEq : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (h57 : (S_guess c).card = 57) (hmix2 : (S_mix c).card = 2)
    (hGc1 : (G_const c).card = 1)
    (hforce1 : ∀ J : Finset (Fin (digitWidth rs)), J.card = 57 →
      digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ J, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ J → digitBits rs g e = false) : False
```
In plain mathematics: let `obs : u64 → u64` satisfy `DecObsProps11`, let `rs : List ℕ` be a mixed-radix base list satisfying the $M = 57, k = 1$ all-ones forcing property `hforce1`, and let `c` be a GF(2) circuit of size `≤ 3` inverting `obs` with injective outputs, exact obs-only output set `S_obs c = {0, 1, 2, 3, 4}`, `|S_guess c| = 57`, `|S_mix c| = 2`, and exactly one constant (empty-support) gate `|G_const c| = 1`. Then `False`.

**Calibration**: This is one of the six rigid 3-gate topological leaves of `regime_card57_impossible`, comparable to a single regime sub-lemma in [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) (e.g. `mixed_allThree_impossible` at lines 3545–3601), though slightly cleaner semantically because `G_obs = G_guess = ∅` and the unique constant gate `κ` only adds an affine offset `b₀ : Bool`. Because `Example_1_0.lean` is a `module` whose helper lemmas are private, formalizing this node directly from the root scaffold requires two completely independent foundational blocks (pure `DecObsProps11` GF(2) affine exclusion and pure `Gf2Circuit` topological/support decomposition) plus a clean ~110-line cross-domain semantic refutation. Accordingly, the target naturally decomposes into **two genuinely independent, orthogonal `[LEMMA]` subgoals** (`s1`, `s2`), with difficulty distributed across `s1`, `s2`, and the semantic synthesis glue `s3`–`s6`.

## 2. Strategy
We decouple the circuit combinatorics from the GF(2) linear-algebra barrier and combine them through `hinv` and `hforce1`:
1. **Pure GF(2) affine barrier (`s1`)**: Over `DecObsProps11`, no high seed bit `w_b` (`5 ≤ b.val`) can agree for all `w : u64` with an affine GF(2) combination of at most 4 observation bits, arbitrarily many other high seed bits `m ∈ T` (`5 ≤ m.val ∧ m ≠ b`), and a constant `c₀ : Bool`. Restricting to `seed64` turns every `w_m` (`m ≥ 5`) and `w_b` into `decide (32 ≤ r.val)`, so `hobs.lin_indep` (total weight `≤ 4 + 1 + 1 = 6`) forces `obsMask L = 0#64` and `c₀ = false`; evaluating at `w = BitVec.twoPow 64 b.val` then yields `true = false`.
2. **Pure `Gf2Circuit` topological structure (`s2`)**: From `c.size ≤ 3`, `|S_mix| = 2 ≤ |G_mix|`, and `|G_const| = 1`, we get `c.size = 3`, `|G_mix| = 2`, `G_obs = G_guess = ∅`, `G_const = {κ}` (evaluating to a constant `b₀` by `Program.trace_congr`), and `|J| = |guessInIndices c| = 57` with every `j ∈ J` corresponding to a direct guess-input output `m ∈ S_guess c` (`5 ≤ m.val`). Ordering `G_mix = {r₀, r₁}` with `r₀ < r₁` gives distinct mixed outputs `a, b ∈ S_mix c` (`5 ≤ a, b`) at `r₀, r₁`; the earliest mixed gate `r₀` cannot use `κ` (empty support) and cannot use any other gate (`k < r₀ → k = κ`), so `r₀` reads one obs input `i₀` and one guess input `α₀`; the second mixed gate `r₁` reads only inputs or earlier gates in `{κ, r₀}`.
3. **Cross-domain semantic refutation (`s3`–`s6`)**: On `r₀`, `AND` fails on `B₁` via `hobs.pair_00_B1 i₀ i₀`, and `α₀ ∈ J` fails on `B₀` via `hobs.pair_11_B0 i₀ i₀`, forcing `α₀ ∉ J` and `W.digit w α₀ = w_a ^^ o_{i₀}(w)`. Applying `hforce1` to `J` kills the all-ones forcing branch on `B₁` via `hobs.pair_00_B1 i₀ i₀`, leaving `digitWidth rs ≤ 58`, so `insert α₀ J = Finset.univ` (`∀ j, j ∈ J ∨ j = α₀`). Thus every wire before `r₁` evaluates to one of five explicit functions `{o_i, w_m, w_a ^^ o_{i₀}, b₀, w_a}`: if `r₁` is `AND`, every non-`κ` wire fails as an `AND`-factor of `w_b` (`pair_00_B1`, `2^b`, `pair_11_B1`) and `(.gate κ, .gate κ)` makes `w_b` constant (`0#64` vs `2^b`); if `r₁` is `XOR`, both arguments are affine with `≤ 1` obs bit so `w_b` is affine with `≤ 2 ≤ 4` obs bits, refuted immediately by `s1`.

Difficulty is genuinely distributed across `s1`, `s2`, and the semantic synthesis `s3`–`s6`, so no single step is tagged `[CRUX]`. Architecture and conventions are adapted from [Minecraft/Decoration/Example_1_0.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Decoration/Example_1_0.lean) and the parent blueprint [nodes/regime_card57_impossible/scratch/blueprint.md](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/runs/Slop2/nodes/regime_card57_impossible/scratch/blueprint.md).

## 3. Proof

1. `[s1]` `[LEMMA]` `oneConst_obs_affine_ne_highBit : ∀ {obs : u64 → u64}, DecObsProps11 obs → ∀ (b : Fin 64), 5 ≤ b.val → ∀ (L : List (Fin 64)), L.length ≤ 4 → ∀ (T : List (Fin 64)), (∀ m ∈ T, 5 ≤ m.val ∧ m ≠ b) → ∀ (c₀ : Bool), ¬ ∀ w : u64, w.getLsbD b.val = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T.foldr (fun m acc => w.getLsbD m.val ^^ acc) c₀)`

   **Why massively simpler than the parent goal**: Pure `DecObsProps11` + `BitVec` GF(2) linear algebra. Completely eliminates `Gf2Circuit`, `Cslib.Circuits.Program`, `rs`, `digitBits`, `CircuitInverts`, and `hforce1`.

   **Complete Bedrock Proof**:
   Assume `heq : ∀ w : u64, w.getLsbD b.val = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T.foldr (fun m acc => w.getLsbD m.val ^^ acc) c₀)`.
   1. **Mask-dot identity (`gf2Dot_obsMask`)**: Prove by induction on `L : List (Fin 64)` that for every `v : u64` and `acc : Bool`,
      $$L.\mathrm{foldr}\ (\lambda i\, a \Rightarrow v.\mathrm{getLsbD}\ i.\mathrm{val} \oplus a)\ acc = \mathrm{gf2InnerProduct}\ (\mathrm{obsMask}\ L)\ v \oplus acc.$$
      - Base `L = []`: `obsMask [] = 0#64`, so `gf2InnerProduct 0#64 v = false` by `gf2Dot_zero` (public in `Minecraft.Computability.CircuitIR`), and `false ^^ acc = acc`.
      - Step `L = i :: L'`: `obsMask (i :: L') = BitVec.twoPow 64 i.val ^^^ obsMask L'`. By `gf2Dot_xor` and `gf2Dot_unit` (both public in `Minecraft.Computability.CircuitIR`),
        `gf2InnerProduct (obsMask (i :: L')) v = v.getLsbD i.val ^^ gf2InnerProduct (obsMask L') v`.
        Combining with the induction hypothesis and `Bool.xor_assoc` closes the step.
   2. **Mask Hamming-weight bound (`obsMask_weight_le`)**: Prove by induction on `L` that
      $$|\{j : \mathrm{Fin}\ 64 \mid (\mathrm{obsMask}\ L).\mathrm{getLsbD}\ j.\mathrm{val} = \mathrm{true}\}| \le L.\mathrm{length}.$$
      - Base `L = []`: `(0#64).getLsbD j.val = false` (`BitVec.getLsbD_zero`), so the filtered finset is `∅`, cardinality `0 ≤ 0`.
      - Step `L = i :: L'`: show `Finset.univ.filter (fun j => (BitVec.twoPow 64 i.val ^^^ obsMask L').getLsbD j.val = true) ⊆ insert i (Finset.univ.filter (fun j => (obsMask L').getLsbD j.val = true))`. Indeed, for any `j : Fin 64`, if `j = i` then `j ∈ insert i _`; if `j ≠ i` then `(BitVec.twoPow 64 i.val).getLsbD j.val = false` (by `BitVec.getLsbD_twoPow` and `Fin.val_ne_of_ne`), so `(BitVec.twoPow 64 i.val ^^^ obsMask L').getLsbD j.val = (obsMask L').getLsbD j.val` (by `BitVec.getLsbD_xor`), hence `j` lies in the tail filter. Applying `Finset.card_le_card`, `Finset.card_insert_le`, and the IH gives `card ≤ L'.length + 1 = (i :: L').length`.
   3. **Uniform high bits on `seed64` (`seed64_getLsbD_ge5`)**: For every `r : Fin 64` and `m : Fin 64` with `5 ≤ m.val`, prove `(seed64 r).getLsbD m.val = decide (32 ≤ r.val)`.
      - If `r.val < 32`: `seed64 r = BitVec.ofNat 64 r.val`. Since `r.val < 2^5 ≤ 2^m.val`, `BitVec.getLsbD_ofNat` and `Nat.testBit_lt_two_pow` give `(BitVec.ofNat 64 r.val).getLsbD m.val = false = decide (32 ≤ r.val)`.
      - If `¬ r.val < 32` (so `32 ≤ r.val < 64` and `r.val - 32 < 32 = 2^5`): `seed64 r = BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)`. By `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes` (`m.isLt`), and the same `Nat.testBit_lt_two_pow` bound for `r.val - 32 < 2^5 ≤ 2^m.val`, bit `m` equals `true ^^ false = true = decide (32 ≤ r.val)`.
   4. **Constant-bit XOR fold (`foldr_xor_const`)**: Prove by induction on `T : List (Fin 64)` that for any `x c₀ : Bool`,
      $$T.\mathrm{foldr}\ (\lambda \_\, acc \Rightarrow x \oplus acc)\ c_0 = c_0 \oplus (\mathrm{decide}(T.\mathrm{length} \bmod 2 = 1) \land x).$$
      - Base `T = []`: `c₀ = c₀ ^^ (false && x)`.
      - Step `T = _ :: T'`: by IH, `x ^^ (c₀ ^^ (decide (T'.length % 2 = 1) && x))`; case-split `T'.length % 2 = 0` vs `= 1` (using `omega`) and check the 4 truth values of `(x, c₀)` by `cases x <;> cases c₀ <;> rfl`.
   5. **Apply `hobs.lin_indep`**: Define `χ : Bool := decide (T.length % 2 = 0)`. For every `r : Fin 64`, specialize `heq (seed64 r)`:
      - LHS equals `decide (32 ≤ r.val)` by `hb` and Step 3.
      - By list induction on `T` using `hT` and Step 3, `T.foldr (fun m acc => (seed64 r).getLsbD m.val ^^ acc) c₀ = T.foldr (fun _ acc => decide (32 ≤ r.val) ^^ acc) c₀ = c₀ ^^ (decide (T.length % 2 = 1) && decide (32 ≤ r.val))` (Step 4).
      - Rewriting `L.foldr` by Step 1 gives:
        `decide (32 ≤ r.val) = gf2InnerProduct (obsMask L) (obs (seed64 r)) ^^ (c₀ ^^ (decide (T.length % 2 = 1) && decide (32 ≤ r.val)))`.
      - Let `g := gf2InnerProduct (obsMask L) (obs (seed64 r))` and `v := decide (32 ≤ r.val)`. Noting that `decide (T.length % 2 = 1) = !χ` (since `T.length % 2 ∈ {0, 1}`), direct Boolean case split on `(g, c₀, χ, v)` yields `(g ^^ c₀ ^^ (χ && v)) = false`.
      - Weight bound: `obsMask_weight_le L` gives `wt ≤ L.length ≤ 4`; since `c₀.toNat ≤ 1` and `χ.toNat ≤ 1`, `wt + c₀.toNat + χ.toNat ≤ 6`.
      - Applying `hobs.lin_indep (obsMask L) c₀ χ (by omega)` yields `hmask : obsMask L = 0#64` and `hc₀ : c₀ = false` (and `χ = false`).
   6. **Evaluate at `w = BitVec.twoPow 64 b.val`**:
      Specialize `heq (BitVec.twoPow 64 b.val)`.
      - LHS: `(BitVec.twoPow 64 b.val).getLsbD b.val = true` (by `BitVec.getLsbD_twoPow` and `b.isLt`).
      - RHS: rewrite `L.foldr` by Step 1, `hmask`, `gf2Dot_zero`, and `hc₀` to get
        `false ^^ T.foldr (fun m acc => (BitVec.twoPow 64 b.val).getLsbD m.val ^^ acc) false`.
      - Prove by induction on `T` using `hT` that since every `m ∈ T` has `m ≠ b`, `(BitVec.twoPow 64 b.val).getLsbD m.val = false` (by `BitVec.getLsbD_twoPow` and `Fin.val_ne_of_ne`), so `T.foldr ... false = false`.
      - Thus `true = false`, contradiction.

2. `[s2]` `[LEMMA]` `oneConst_circuit_structure : ∀ {D : ℕ} {c : Gf2Circuit (64 + D) 64}, c.size ≤ 3 → Function.Injective c.outputs → S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) → (S_guess c).card = 57 → (S_mix c).card = 2 → (G_const c).card = 1 → (guessInIndices c).card = 57 ∧ (∀ j ∈ guessInIndices c, ∃ m ∈ S_guess c, 5 ≤ m.val ∧ c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧ ∃ (κ r₀ r₁ : Fin c.size) (a b : Fin 64) (b₀ isXor₀ isXor₁ : Bool) (i₀ : Fin 64) (α₀ : Fin D) (u v : Cslib.Circuits.Wire (64 + D) c.size), a ∈ S_mix c ∧ b ∈ S_mix c ∧ a ≠ b ∧ 5 ≤ a.val ∧ 5 ≤ b.val ∧ c.outputs a = Cslib.Circuits.Wire.gate r₀ ∧ c.outputs b = Cslib.Circuits.Wire.gate r₁ ∧ (∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate κ) = b₀) ∧ (∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r₀) = boolBin isXor₀ (x (Fin.castAdd D i₀)) (x (Fin.natAdd 64 α₀))) ∧ (∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k = κ ∨ k = r₀) ∧ (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k = κ ∨ k = r₀) ∧ (∀ x : Fin (64 + D) → Bool, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r₁) = boolBin isXor₁ (c.program.trace gf2Interp x u) (c.program.trace gf2Interp x v))`

   **Why massively simpler than the parent goal**: Pure `Gf2Circuit` / `Cslib.Circuits.Program` structural and support combinatorics. Completely eliminates `obs`, `DecObsProps11`, `rs`, `digitBits`, `CircuitInverts`, and `hforce1`.

   **Complete Bedrock Proof**:
   1. **Gate-class partition & cardinalities**:
      - Applying `Finset.card_filter_add_card_filter_not` three times on `Finset.univ : Finset (Fin c.size)` (first on `wireUsesObs c (.gate r)`, then on `wireUsesGuess c (.gate r)` inside each half) yields:
        `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size`.
      - For every `k ∈ S_mix c`, `wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k)`. Case-splitting `c.outputs k`: if `.input idx`, then `Program.wireSupport_input` forces `idx.val < 64 ∧ 64 ≤ idx.val`, contradiction; hence `c.outputs k = .gate r` with `r ∈ G_mix c`.
      - Thus `(S_mix c).image c.outputs ⊆ (G_mix c).image Wire.gate`. By `Finset.card_le_card`, `Finset.card_image_of_injective _ hinj`, and `Finset.card_image_of_injective _ (fun _ _ h => Wire.gate.inj h)`, we get `2 = (S_mix c).card ≤ (G_mix c).card`.
      - Combined with `hGc1 : (G_const c).card = 1` and `hsize : c.size ≤ 3`, `omega` gives:
        `c.size = 3`, `(G_mix c).card = 2`, `(G_obs c).card = 0` (`G_obs c = ∅`), and `(G_guess c).card = 0` (`G_guess c = ∅`).
   2. **Bijection `S_guess c ≃ guessInIndices c` and high-bit property**:
      - For every `k ∈ S_guess c`, `¬ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k)`. If `c.outputs k = .gate r`, then `r ∈ G_guess c = ∅`, contradiction. So `c.outputs k = .input idx` with `64 ≤ idx.val`, giving `j := ⟨idx.val - 64, by omega⟩ : Fin D` with `c.outputs k = .input (Fin.natAdd 64 j)` (`hSin k hk`).
      - Prove `(guessInIndices c).card = (S_guess c).card = 57` by `Finset.card_bij (fun k hk => (hSin k hk).choose)` using `hinj` for injectivity and `Wire.input.inj` + `Fin.val_natAdd` for surjectivity (noting any `j ∈ guessInIndices c` has `k` with `c.outputs k = .input (Fin.natAdd 64 j)`, which satisfies `¬ wireUsesObs` and `wireUsesGuess`, so `k ∈ S_guess c`).
      - For any `j ∈ guessInIndices c`, unpack `m` with `c.outputs m = .input (Fin.natAdd 64 j)`. As above `m ∈ S_guess c`. If `m.val < 5`, then `m ∈ ({0, 1, 2, 3, 4} : Finset (Fin 64)) = S_obs c` (by `hobsEq`), giving `wireUsesObs c (c.outputs m)`, contradicting `m ∈ S_guess c`. Thus `5 ≤ m.val`.
   3. **Extracting `κ`, `b₀`, ordered `r₀ < r₁`, and `a, b ∈ S_mix c`**:
      - From `(G_const c).card = 1` (`Finset.card_eq_one`), obtain `κ : Fin c.size` with `G_const c = {κ}` (so `κ ∈ G_const c`).
      - Since `κ ∈ G_const c`, `¬ wireUsesObs c (.gate κ) ∧ ¬ wireUsesGuess c (.gate κ)`. Hence `c.program.wireSupport (.gate κ) = ∅` (if `t ∈ wireSupport (.gate κ)`, either `t.val < 64` or `64 ≤ t.val`, contradicting one conjunct). Set `b₀ := c.program.trace gf2Interp (fun _ => false) (.gate κ)`. For any `x : Fin (64 + D) → Bool`, `Cslib.Circuits.Program.trace_congr` vacuously gives `c.program.trace gf2Interp x (.gate κ) = b₀`.
      - From `(G_mix c).card = 2` (`Finset.card_eq_two`), obtain `r', r''` with `r' ≠ r''` and `G_mix c = {r', r''}`. By `lt_or_gt_of_ne`, orient them as `r₀ < r₁` with `G_mix c = {r₀, r₁}`.
      - Every `k : Fin c.size` belongs to `G_const c ∪ G_mix c` (since `G_obs c = ∅` and `G_guess c = ∅`), so `k = κ ∨ k = r₀ ∨ k = r₁`. Consequently:
        - `∀ k : Fin c.size, k < r₀ → k = κ` (since `k ≠ r₀` and `k < r₀ < r₁ → k ≠ r₁`);
        - `∀ k : Fin c.size, k < r₁ → k = κ ∨ k = r₀` (since `k ≠ r₁`).
      - Since `(S_mix c).image c.outputs ⊆ (G_mix c).image Wire.gate` and both have cardinality `2`, `Finset.eq_of_subset_of_card_le` gives equality. As `r₀, r₁ ∈ G_mix c`, we obtain `a, b ∈ S_mix c` with `c.outputs a = .gate r₀` and `c.outputs b = .gate r₁`. Since `r₀ < r₁` implies `r₀ ≠ r₁`, `a ≠ b`. Since `a, b ∈ S_mix c`, both satisfy `wireUsesGuess`, so neither belongs to `S_obs c = {0, 1, 2, 3, 4}`, hence `5 ≤ a.val` and `5 ≤ b.val`.
   4. **GF(2) gate decomposition of `r₁` and `r₀`**:
      - Prove `program_wire_gate_lt : ∀ {g} (p : Program gf2Sig (64 + D) g) (r : Fin g) idx (k : Fin g), (p.lines r).wires idx = .gate k → k < r` by induction on `p` using `Fin.lastCases`, `Program.lines_gate_last`, `Program.lines_gate_castSucc`, and `Wire.Renaming.castSucc_apply` (matching `Example_1_0.lean` lines 2286–2320).
      - Prove `gf2_gate_nonempty_cases` for any `r ∈ G_mix c`: using `Program.lines_eval` on `c.program.lines r`, `.const b` would yield `wireSupport (.gate r) = ∅` (contradicting `wireUsesObs c (.gate r)`), so the op is `.xor` (`isXor = true`) or `.and` (`isXor = false`), giving two argument wires `w₁, w₂` with `(∀ k, w₁ = .gate k → k < r)`, `(∀ k, w₂ = .gate k → k < r)`, `wireSupport (.gate r) = wireSupport w₁ ∪ wireSupport w₂`, and `∀ x, trace x (.gate r) = boolBin isXor (trace x w₁) (trace x w₂)`.
      - Applying this to `r₁ ∈ G_mix c` directly yields `isXor₁, u, v` satisfying `(∀ k, u = .gate k → k = κ ∨ k = r₀)`, `(∀ k, v = .gate k → k = κ ∨ k = r₀)`, and the trace equation for `r₁`.
      - Applying this to `r₀ ∈ G_mix c` yields `isXor₀, w₁, w₂` with gate-index bound `k < r₀` (hence `k = κ`) and `wireSupport (.gate r₀) = wireSupport w₁ ∪ wireSupport w₂`.
        - Neither `w₁` nor `w₂` can satisfy both `wireUsesObs` and `wireUsesGuess`: an `.input idx` has singleton support `{idx}`, while `.gate k` has `k < r₀`, forcing `k = κ`, whose support is `∅`.
        - Since `wireUsesObs c (.gate r₀)` (`↔ wireUsesObs c w₁ ∨ wireUsesObs c w₂`) and `wireUsesGuess c (.gate r₀)` (`↔ wireUsesGuess c w₁ ∨ wireUsesGuess c w₂`), one of `(w₁, w₂)` satisfies `wireUsesObs ∧ ¬ wireUsesGuess` and the other satisfies `¬ wireUsesObs ∧ wireUsesGuess`.
        - Any wire `w` with `wireUsesObs c w ∧ ¬ wireUsesGuess c w` cannot be `.gate k` (else `k ∈ G_obs c = ∅`), so `w = .input (Fin.castAdd D i₀)` for some `i₀ : Fin 64`.
        - Any wire `w` with `¬ wireUsesObs c w ∧ wireUsesGuess c w` cannot be `.gate k` (else `k ∈ G_guess c = ∅`), so `w = .input (Fin.natAdd 64 α₀)` for some `α₀ : Fin D`.
        - By `Program.trace_input` (and `boolBin_comm` if `w₁` is the guess wire and `w₂` is the obs wire), `∀ x, c.program.trace gf2Interp x (.gate r₀) = boolBin isXor₀ (x (Fin.castAdd D i₀)) (x (Fin.natAdd 64 α₀))`.

3. `[s3]` `[ELEM]` Instantiate `oneConst_circuit_structure` (`s2`) and the inverting witness `W : InvWitness obs rs c` to obtain the semantic trace equations for `r₀`, `r₁`, `κ`, and `J := guessInIndices c`.

   Invoke `oneConst_circuit_structure hsize hinj hobsEq h57 hmix2 hGc1` to unpack `hJcard`, `hJmem`, `κ, r₀, r₁, a, b, b₀, isXor₀, isXor₁, i₀, α₀, u, v` and all their properties. Define:
   ```lean
   let W : InvWitness obs rs c := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩
   ```
   Establish the four 2-line evaluation identities (using `BitVec.getLsbD_ofFnLE`, `Program.trace_input`, `inputWires_castAdd`, `inputWires_natAdd`):
   - `htr_out (w : u64) (k : Fin 64) : W.tr w (c.outputs k) = w.getLsbD k.val`;
   - `htr_obs (w : u64) (i : Fin 64) : W.tr w (.input (Fin.castAdd _ i)) = (obs w).getLsbD i.val`;
   - `htr_guess (w : u64) (j : Fin (digitWidth rs)) : W.tr w (.input (Fin.natAdd 64 j)) = W.digit w j`;
   - `hJ_bit (j : Fin (digitWidth rs)) (hj : j ∈ guessInIndices c) : ∃ m ∈ S_guess c, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, W.digit w j = w.getLsbD m.val`. (Here `m ≠ a` and `m ≠ b` follow immediately because `m ∈ S_guess c` gives `¬ wireUsesObs c (c.outputs m)` while `a, b ∈ S_mix c` give `wireUsesObs`.)
   Specializing the trace equations of `r₀`, `r₁`, `κ` at `x := W.env w` gives, for all `w : u64`:
   - `hr₀_eq w : w.getLsbD a.val = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀)`;
   - `hr₁_eq w : w.getLsbD b.val = boolBin isXor₁ (W.tr w u) (W.tr w v)`;
   - `hκ_eq w : W.tr w (.gate κ) = b₀`.

4. `[s4]` `[ELEM]` Extract `α₀ ∉ guessInIndices c`, `W.digit w α₀ = w_a ^^ o_{i₀}(w)`, refute the all-ones forcing branch of `hforce1`, and deduce `∀ j : Fin (digitWidth rs), j ∈ guessInIndices c ∨ j = α₀`.

   - **Eliminate `isXor₀ = false`**: Suppose `isXor₀ = false`. By `hobs.pair_00_B1 i₀ i₀`, obtain `r : Fin 32` such that for `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`, `(obs w).getLsbD i₀.val = false`. Since `r.val < 32 = 2^5` and `5 ≤ a.val < 64`, `w.getLsbD a.val = true` (by `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_ofNat`, `Nat.testBit_lt_two_pow`). Substituting into `hr₀_eq w` yields `true = (false && W.digit w α₀) = false`, contradiction.
   - **Hence `isXor₀ = true`**: `∀ w : u64, w.getLsbD a.val = ((obs w).getLsbD i₀.val ^^ W.digit w α₀)`.
   - **Eliminate `α₀ ∈ guessInIndices c`**: Suppose `hmem : α₀ ∈ guessInIndices c`. By `hJ_bit α₀ hmem`, obtain `m` with `5 ≤ m.val` and `∀ w, W.digit w α₀ = w.getLsbD m.val`. By `hobs.pair_11_B0 i₀ i₀`, obtain `r : Fin 32` such that for `w := BitVec.ofNat 64 r.val`, `(obs w).getLsbD i₀.val = true`. Since `r.val < 32 = 2^5`, `5 ≤ a.val`, and `5 ≤ m.val`, both `w.getLsbD a.val = false` and `w.getLsbD m.val = false`. Substituting into `hr₀_eq w` yields `false = (true ^^ false) = true`, contradiction.
   - **Explicit formula for `α₀`**: Thus `hα₀_not_J : α₀ ∉ guessInIndices c`, and Boolean XOR rearrangement of `hr₀_eq` gives `hα₀_eq : ∀ w : u64, W.digit w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)`.
   - **Apply `hforce1 (guessInIndices c) hJcard`**:
     - *Right branch (all-ones forcing `hF`)*: By `hobs.pair_00_B1 i₀ i₀`, obtain `r : Fin 32` such that `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val` satisfies `(obs w).getLsbD i₀.val = false`. For every `j ∈ guessInIndices c`, `hJ_bit j hj` gives `m` with `5 ≤ m.val` and `digitBits rs (W.guess w) j = W.digit w j = w.getLsbD m.val = true` (since `r.val < 2^5` and `5 ≤ m.val < 64`). Hence `hF (W.guess w) _ α₀ hα₀_not_J` forces `W.digit w α₀ = false`. Yet `w.getLsbD a.val = true` (`5 ≤ a.val < 64`), so `hα₀_eq w` gives `W.digit w α₀ = true ^^ false = true`, contradiction.
     - *Left branch (`hD58 : digitWidth rs ≤ 58`)*: Let `S := insert α₀ (guessInIndices c)`. Since `α₀ ∉ guessInIndices c`, `S.card = (guessInIndices c).card + 1 = 58`. Since `S.card ≤ (Finset.univ : Finset (Fin (digitWidth rs))).card = digitWidth rs ≤ 58`, we have `digitWidth rs = 58`, so `S.card = Fintype.card (Fin (digitWidth rs))` and `Finset.eq_univ_of_card` gives `S = Finset.univ`. Therefore `hcover : ∀ j : Fin (digitWidth rs), j ∈ guessInIndices c ∨ j = α₀`.

5. `[s5]` `[ELEM]` Refute `r₁` in the `AND` case (`isXor₁ = false`).

   Assume `isXor₁ = false`, so `∀ w : u64, w.getLsbD b.val = (W.tr w u && W.tr w v)`.
   First prove the 25-line local helper: for any wire `z : Wire (64 + digitWidth rs) c.size` with `(∀ k, z = .gate k → k = κ ∨ k = r₀)` and `z ≠ .gate κ`, there exists `w : u64` with `w.getLsbD b.val = true ∧ W.tr w z = false`:
   - `z = .input idx`: split `idx.val < 64` vs `64 ≤ idx.val`:
     - If `idx.val < 64`: write `idx = Fin.castAdd _ i` (`i : Fin 64`), so `W.tr w z = (obs w).getLsbD i.val`. Pick `r : Fin 32` from `hobs.pair_00_B1 i i` and set `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`: `w.getLsbD b.val = true` (`5 ≤ b.val < 64`, `r.val < 2^5`) and `(obs w).getLsbD i.val = false`.
     - If `64 ≤ idx.val`: write `idx = Fin.natAdd 64 j` (`j : Fin (digitWidth rs)`), so `W.tr w z = W.digit w j`. Split `hcover j`:
       - `j ∈ guessInIndices c`: `hJ_bit` gives `m ≠ b` with `W.digit w j = w.getLsbD m.val`. Set `w := BitVec.twoPow 64 b.val`: `w.getLsbD b.val = true` and `w.getLsbD m.val = false`.
       - `j = α₀`: `W.digit w α₀ = w.getLsbD a.val ^^ (obs w).getLsbD i₀.val`. Pick `r : Fin 32` from `hobs.pair_11_B1 i₀ i₀` and set `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`: `w.getLsbD b.val = true`, `w.getLsbD a.val = true` (`5 ≤ a.val < 64`), and `(obs w).getLsbD i₀.val = true`, so `W.digit w α₀ = true ^^ true = false`.
   - `z = .gate k`: since `k = κ ∨ k = r₀` and `z ≠ .gate κ`, we have `k = r₀`, so `W.tr w z = W.tr w (c.outputs a) = w.getLsbD a.val`. Since `a ≠ b`, set `w := BitVec.twoPow 64 b.val`: `w.getLsbD b.val = true` and `w.getLsbD a.val = false`.
   Now split on `u = .gate κ` and `v = .gate κ`:
   - If `u ≠ .gate κ`: apply the helper to `u` to get `w` with `w.getLsbD b.val = true` and `W.tr w u = false`; `hr₁_eq w` yields `true = (false && _) = false`, contradiction.
   - If `v ≠ .gate κ`: apply the helper to `v` to get `w` with `w.getLsbD b.val = true` and `W.tr w v = false`; `hr₁_eq w` yields `true = (_ && false) = false`, contradiction.
   - If `u = .gate κ ∧ v = .gate κ`: then `∀ w : u64, w.getLsbD b.val = (b₀ && b₀)`. Evaluating at `0#64` (`false = (b₀ && b₀)`) and at `BitVec.twoPow 64 b.val` (`true = (b₀ && b₀)`) yields `true = false`, contradiction.

6. `[s6]` `[ELEM]` Refute `r₁` in the `XOR` case (`isXor₁ = true`) via `oneConst_obs_affine_ne_highBit` (`s1`).

   Assume `isXor₁ = true`, so `∀ w : u64, w.getLsbD b.val = (W.tr w u ^^ W.tr w v)`.
   First prove the 25-line local helper: for any wire `z : Wire (64 + digitWidth rs) c.size` with `(∀ k, z = .gate k → k = κ ∨ k = r₀)`, there exist `Lz Tz : List (Fin 64)` and `cz : Bool` such that `Lz.length ≤ 1`, `∀ m ∈ Tz, 5 ≤ m.val ∧ m ≠ b`, and `∀ w : u64, W.tr w z = Lz.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (Tz.foldr (fun m acc => w.getLsbD m.val ^^ acc) cz)`:
   - `z = .input (Fin.castAdd _ i)`: `(Lz, Tz, cz) = ([i], [], false)` (`length = 1 ≤ 1`).
   - `z = .input (Fin.natAdd 64 j)` with `j ∈ guessInIndices c` (witness `m ∈ S_guess c` from `hJ_bit`, so `5 ≤ m.val ∧ m ≠ b`): `(Lz, Tz, cz) = ([], [m], false)` (`length = 0 ≤ 1`).
   - `z = .input (Fin.natAdd 64 α₀)`: `(Lz, Tz, cz) = ([i₀], [a], false)` (`length = 1 ≤ 1`, `5 ≤ a.val ∧ a ≠ b`).
   - `z = .gate κ`: `(Lz, Tz, cz) = ([], [], b₀)` (`length = 0 ≤ 1`).
   - `z = .gate r₀`: `(Lz, Tz, cz) = ([], [a], false)` (`length = 0 ≤ 1`, `5 ≤ a.val ∧ a ≠ b`).
   Apply this helper to `u` and `v` to obtain `(Lu, Tu, cu)` and `(Lv, Tv, cv)`.
   Using the 4-line list-XOR homomorphism `(A ++ B).foldr (fun x acc => f x ^^ acc) (p ^^ q) = (A.foldr (fun x acc => f x ^^ acc) p) ^^ (B.foldr (fun x acc => f x ^^ acc) q)` (induction on `A` via `Bool.xor_assoc` and `Bool.xor_comm`), we obtain for every `w : u64`:
   $$w.\mathrm{getLsbD}\ b.\mathrm{val} = (L_u ++ L_v).\mathrm{foldr}\ (\lambda i\, acc \Rightarrow (\mathrm{obs}\ w).\mathrm{getLsbD}\ i.\mathrm{val} \oplus acc)\ \bigl((T_u ++ T_v).\mathrm{foldr}\ (\lambda m\, acc \Rightarrow w.\mathrm{getLsbD}\ m.\mathrm{val} \oplus acc)\ (c_u \oplus c_v)\bigr).$$
   Here `(Lu ++ Lv).length = Lu.length + Lv.length ≤ 1 + 1 = 2 ≤ 4`, and `∀ m ∈ Tu ++ Tv, 5 ≤ m.val ∧ m ≠ b` (by `List.mem_append`). Applying `oneConst_obs_affine_ne_highBit hobs b hb5 (Lu ++ Lv) (by omega) (Tu ++ Tv) _ (cu ^^ cv)` closes `False`.

## 4. Supporting Evidence & Positive Test Cases
All supporting evidence was computed directly via `scratch/verify_oneConst.py` against the exact bit-level `decorationObs 1 1` from [Minecraft/Reference.lean](file:///Users/nguyenhoangan/Documents/GitHub/minecraft/Minecraft/Reference.lean) (`obs(seed64 0) = 0xa7b093feab808800`, `obs(seed64 31) = 0xfe791cea328539bf`, `obs(seed64 32) = 0x047c8f328c29847f`, `obs(seed64 63) = 0xaeb59e2ee1f8a540`):

1. **Empirical witnesses for `DecObsProps11` fields used in `s4`, `s5`**:
   Every `i ∈ {0..63}` has explicit witnesses in `B₀` and `B₁` for `not_zero_B0` (`pair_11_B0 i i`), `not_one_B1` (`pair_00_B1 i i`), and `not_zero_B1` (`pair_11_B1 i i`), with 0/64 failures. Sample witnesses for `i ∈ {0..5}`:

   | `i` | `not_zero_B0` (`r < 32`) | `not_one_B1` (`r < 32`) | `not_zero_B1` (`r < 32`) |
   |---|---|---|---|
   | `0` | `r = 1` | `r = 1` | `r = 0` |
   | `1` | `r = 2` | `r = 2` | `r = 0` |
   | `2` | `r = 4` | `r = 4` | `r = 0` |
   | `3` | `r = 8` | `r = 8` | `r = 0` |
   | `4` | `r = 16` | `r = 16` | `r = 0` |
   | `5` | `r = 2` | `r = 1` | `r = 0` |

2. **Exhaustive check of `s1` (`oneConst_obs_affine_ne_highBit`)**:
   - On `decorationObs 1 1`, all **8,580** tuples `(L, c₀, χ)` with `L.length ≤ 2` (including `L = []`, `L = [i]`, `L = [i, j]` with `i = j` and `i < 5`) were tested on `seed64`: the ONLY vanishing tuples satisfy `obsMask L = 0#64`, `c₀ = false`, `χ = false`, confirming Step 1.5 with 0 exceptions.
   - Concrete weight calculation for `s6`: every wire `z` before `r₁` has `Lz.length ≤ 1`:
     - `o_i`: `Lz = [i]` (`len 1`), `Tz = []`, `cz = false`
     - `w_m`: `Lz = []` (`len 0`), `Tz = [m]`, `cz = false`
     - `w_a ^^ o_{i₀}`: `Lz = [i₀]` (`len 1`), `Tz = [a]`, `cz = false`
     - `b₀` (`.gate κ`): `Lz = []` (`len 0`), `Tz = []`, `cz = b₀`
     - `w_a` (`.gate r₀`): `Lz = []` (`len 0`), `Tz = [a]`, `cz = false`
     Thus `(Lu ++ Lv).length ≤ 2 ≤ 4`, giving total weight `wt(obsMask (Lu ++ Lv)) + (cu ^^ cv).toNat + χ.toNat ≤ 2 + 1 + 1 = 4 ≤ 6`.

3. **Exhaustive enumeration of `s2` (`oneConst_circuit_structure`) across all 3-gate DAGs**:
   Enumerating all 3-gate DAG support skeletons over abstract input classes `{'O', 'G'}` yields exactly **50** valid skeletons with `|G_const| = 1, |G_mix| = 2`:

   | Position of `κ` | Valid skeletons | `r₀` strictly `bin(O, G)` | `r₁` gate args in `{κ, r₀}` | Non-`const` opcode at `κ` |
   |---|---|---|---|---|
   | `κ = 0` (`r₀ = 1, r₁ = 2`) | 18 | 18 / 18 | 18 / 18 | 0 |
   | `κ = 1` (`r₀ = 0, r₁ = 2`) | 18 | 18 / 18 | 18 / 18 | 0 |
   | `κ = 2` (`r₀ = 0, r₁ = 1`) | 14 | 14 / 14 | 14 / 14 | 0 |
   | **Total** | **50** | **50 / 50** | **50 / 50** | **0** |

4. **Exhaustive semantic verification of all 25 `(u, v)` wire pairs and both opcodes (`AND`, `XOR`) for `r₁`**:
   Across `a = 5, b = 6, m = 7`, all `i₀ ∈ {0, 4, 5, 63}`, all `i ∈ {0, 4, 5, i₀, 63}`, and both `b₀ ∈ {false, true}`, all `25 × 2 = 50` `(u, v, op)` combinations for `r₁` are concretely falsified on `seed64 ∪ {2^b}` with **0 survivors**.

## 5. Adversarial Refutation & Falsification Attempts
We actively attacked every lemma and step on boundary and degenerate inputs:

1. **Missing `hnonconst` hypothesis in `card57_oneConst_impossible` and `s2`**:
   - *Attack*: What if some output `c.outputs k` equals `.gate κ` (so `c.outputs k` has empty support)?
   - *Resolution*: `S_obs c`, `S_guess c`, `S_mix c` are pairwise disjoint subsets of `Fin 64` of cardinalities `5` (`hobsEq`), `57` (`h57`), and `2` (`hmix2`), summing to `64 = |Fin 64|`. Even without explicitly using `S_obs ∪ S_guess ∪ S_mix = univ`, `s2` never needs `hnonconst`: `gate_classes_card`, `S_mix_card_le`, and `guessInIndices_card_eq` depend only on `c.size ≤ 3`, `hinj`, `hGc1`, `hmix2`, and `h57`!
2. **Arbitrary placement of `κ` (`κ.val ∈ {0, 1, 2}`) and non-`const` opcode at `κ`**:
   - *Attack*: If `κ = 0` (`r₀ = 1`), could `r₀` read `.gate κ`? And if `κ ∈ {1, 2}`, could `κ` have opcode `xor` or `and` instead of `Gf2Op.const b`?
   - *Resolution*: First, `r₀` CANNOT read `κ`: since `wireSupport (.gate κ) = ∅`, `wireSupport (.gate r₀) = wireSupport w₂`, forcing `w₂` alone to use both obs and guess — impossible for any input wire (singleton support) or gate `< r₀` (which can only be `κ`). Second, we never assume `(c.program.lines κ).op = .const b`: `κ ∈ G_const c` directly implies `wireSupport (.gate κ) = ∅`, which via `Program.trace_congr` forces `trace x (.gate κ) = b₀` for ALL `x` regardless of opcode.
3. **Degenerate `D` values (`D < 57`, `D = 57`, `D = 58`, `D ≥ 59`)**:
   - *Attack*: Does `s2` fail when `D = 57` (no extra guess wire exists outside `J`) or `D < 57`?
   - *Resolution*: If `D < 57`, `57 = (guessInIndices c).card ≤ D` is vacuously impossible. At `D = 57`, `s2` STILL HOLDS because `s2` only claims `∃ α₀ : Fin D` (without asserting `α₀ ∉ J`). Then `s4` proves `α₀ ∉ J` (using `pair_11_B0`), which immediately makes `58 = (insert α₀ J).card ≤ D` contradict `D = 57`, while at `D = 58` it forces `insert α₀ J = Finset.univ` (`∀ j, j ∈ J ∨ j = α₀`).
4. **Low-bit observation indices `i₀ < 5` or `i < 5` (where `o_i(w) = w_i`)**:
   - *Attack*: What if `i₀ ∈ {0..4}` (so `o_{i₀}(w) = w_{i₀}`)? Does `α₀ ∈ J` or `not_one_B1 i₀` or `not_zero_B1 i₀` or `s1` fail?
   - *Resolution*: On `B₀ = {0..31}` and `B₁ = {allOnes ^^^ 0..allOnes ^^^ 31}`, every low bit `i < 5` takes BOTH values `false` and `true` (16 times each!), so `pair_00_B1 i i`, `pair_11_B0 i i`, and `pair_11_B1 i i` all hold (verified in Section 4 table for `i = 0..4`). And `hobs.lin_indep` applies to ALL 64 bits of `mask` including bits `< 5`, so `s1` requires NO restriction on `L`.
5. **Duplicate elements in `L` (`L = [i, i]`) or `T` (`T = [m, m]`), or empty `L = []` / `T = []` in `s1`**:
   - *Attack*: If `r₁ = XOR(o_i, w_a ^^ o_i)` (`i = i₀`), then `Lu ++ Lv = [i, i]`, so `obsMask [i, i] = 0#64` and `L` cancels out! Does `lin_indep` fail to give a contradiction when `obsMask L = 0#64`, `c₀ = false`, and `T.length = 1` (`χ = false`)?
   - *Resolution*: This is why Step 1.6 of `s1` is essential! Even when `lin_indep` only returns `obsMask L = 0#64 ∧ c₀ = false ∧ χ = false` (no direct contradiction from `lin_indep` alone, e.g. `w_b = w_a` from `o_i ^^ (w_a ^^ o_i)`), `obsMask L = 0#64` forces the `L`-fold to vanish for **every** `w : u64` via `gf2Dot_obsMask` + `gf2Dot_zero`, and evaluating at `w = BitVec.twoPow 64 b.val` kills `w_b = T.foldr ... false` because every `m ∈ T` satisfies `m ≠ b` (`true = false`).
6. **Necessity of `5 ≤ b.val` and `m ≠ b` in `s1`**:
   - *Counterexample check*: If `b < 5`, `L = [b], T = [], c₀ = false` satisfies `w_b = o_b` by `hobs.low_lt5` (so `5 ≤ b.val` is strictly necessary). If `m = b ∈ T`, `L = [], T = [b], c₀ = false` satisfies `w_b = w_b` (so `m ≠ b` is strictly necessary). Both hypotheses are present explicitly in `s1` and satisfied in `s6` (`b ∈ S_mix c ⊆ {5..63}`, `a ≠ b`, and `m ∈ S_guess c` is disjoint from `S_mix c`).
7. **`r₁ = AND(.gate κ, z)` with `b₀ = true`, and `r₁ = AND(.gate κ, .gate κ)`**:
   - *Attack*: When `u = .gate κ` and `b₀ = true`, `u` never evaluates to `false`, so `u` cannot be refuted as an `AND`-factor.
   - *Resolution*: In `s5`, whenever `u = .gate κ` and `v ≠ .gate κ`, `v` alone is refuted as an `AND`-factor (`∃ w, w_b = true ∧ W.tr w v = false`, which forces `true = (b₀ && false) = false` even for `b₀ = true`). The only remaining case is `u = .gate κ ∧ v = .gate κ`, where `w_b = (b₀ && b₀)` is constant and immediately refuted by comparing `w = 0#64` (`false`) with `w = BitVec.twoPow 64 b.val` (`true`).

## 6. Freshness & Anti-Recycling Audit
- **Prior failed/retired subgoals**: None (`Proof Attempts: 0`, `Decomposition Attempts: 0` in §5 of `context.md`). No failed subgoals are recycled.
- **Unproved sibling nodes**: None of our steps cite any unproved sibling or cousin node (`card57_*`, `digitBits_allOnes_forcing_k`, `regime_card*`, `obs_only_regime_bounds`, `decorationSeed_1_1_empirical_props`). Both `[LEMMA]` steps (`oneConst_obs_affine_ne_highBit`, `oneConst_circuit_structure`) are fresh, dedicated, self-contained helper lemmas strictly smaller than `card57_oneConst_impossible`.
- **Mathlib / workspace citations**: All cited external lemmas (`gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit`, `inputWires_castAdd`, `inputWires_natAdd`, `Cslib.Circuits.Program.trace_congr`, `Program.trace_input`, `Program.wireSupport_input`, `Program.lines_eval`, `Program.lines_gate_last`, `Program.lines_gate_castSucc`, `Wire.Renaming.castSucc_apply`, `Finset.card_filter_add_card_filter_not`, `Finset.card_bij`, `Finset.card_le_card`, `Finset.card_image_of_injective`, `Finset.card_insert_le`, `Finset.eq_univ_of_card`, `Finset.card_eq_one`, `Finset.card_eq_two`, `BitVec.getLsbD_*`, `Nat.testBit_lt_two_pow`) were verified directly against the compiling workspace files `Minecraft/Decoration/Example_1_0.lean`, `Minecraft/Computability/CircuitIR.lean`, and `Minecraft/Computability/Unranker.lean`.

## 7. Open Risks
- **Lean 4.37 / `Cslib.Circuits` boilerplate in `s2`**: Proving `program_wire_gate_lt` and `gf2_gate_nonempty_cases` inside `s2` requires reproducing ~50 lines of `Cslib.Circuits.Program` API glue from `Example_1_0.lean` (lines 2286–2386, since `Example_1_0.lean` is a `module` with private lemmas). The exact proof terms are already known and compiling in `Example_1_0.lean`, so the risk is purely mechanical and very low.
- **Existential unpacking ergonomics between `s2` and `s3`**: `oneConst_circuit_structure` returns a flat conjunction + existential tuple (`κ, r₀, r₁, a, b, b₀, isXor₀, isXor₁, i₀, α₀, u, v`); unpacking with `obtain ⟨hJcard, hJmem, κ, r₀, r₁, a, b, b₀, isXor₀, isXor₁, i₀, α₀, u, v, ...⟩` keeps `-- [START_DEFINITIONS]` empty (avoiding any extra structure definitions) while cleanly passing all structural facts to `s3`–`s6`.
