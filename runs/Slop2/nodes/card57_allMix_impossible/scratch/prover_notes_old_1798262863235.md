# Informal Proof Notes: `card57_allMix_impossible`

## Core Mathematical Idea
We use structural wire-support classification + mixed-radix capacity/forcing (`J := guessInIndices c`, `|J| = 57`) + low-degree / GF(2)-linear empirical barriers from `DecObsProps11` on the test families `B0`, `B1`, `seed64`, `2^a`, `2^b`, `2^a ^^^ 2^b`, and `allOnes ^^^ 2^a`.

We can prove `card57_allMix_impossible` directly in a single self-contained Lean proof (realizing all steps `s1`–`s8` of `scratch/blueprint.md` inline without spawning 5 child nodes that would each have to duplicate the shared helper block), OR fall back to the blueprint's 5-way decomposition (`s3`–`s7`) if a single declaration runs into elaboration/heartbeat pressure.

## Complete Closed Informal Proof

Let `D := digitWidth rs`, `W := ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩ : InvWitness obs rs c`, and `J := guessInIndices c`.

### Part 0: Shared Corollaries of `DecObsProps11` and Circuit Infrastructure
1. **Bit evaluations on test words**:
   - `B0 r := BitVec.ofNat 64 r.val` (`r : Fin 32`): for `k : Fin 64` with `5 ≤ k.val`, `(B0 r).getLsbD k.val = false` (since `r.val < 32 = 2^5 ≤ 2^k.val`).
   - `B1 r := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val` (`r : Fin 32`): for `k : Fin 64` with `5 ≤ k.val`, `(B1 r).getLsbD k.val = true`.
   - `seed64 s` (`s : Fin 64`): for `k : Fin 64` with `5 ≤ k.val`, `(seed64 s).getLsbD k.val = decide (32 ≤ s.val)`.
   - `BitVec.twoPow 64 k.val`: bit `k` is `true`, bit `t ≠ k` is `false`.
   - `BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val` (`a ≠ b`): bits `a, b` are `true`, bit `t ∉ {a, b}` is `false`.
   - `BitVec.allOnes 64 ^^^ BitVec.twoPow 64 a.val`: bit `a` is `false`, bit `t ≠ a` is `true`.

2. **Single-bit non-constancy**:
   - `not_zero_B0 i`, `not_one_B0 i`, `not_zero_B1 i`, `not_one_B1 i` follow immediately from `pair_11_B0 i i`, `pair_00_B0 i i`, `pair_11_B1 i i`, `pair_00_B1 i i`.
   - `obs_and_ne_highBit`: if `5 ≤ k.val`, `∀ w, ((obs w).getLsbD i.val && Y w) = w.getLsbD k.val` is refuted at `B1 r` from `not_one_B1 i`.
   - `highBit_ne_bit_and`: if `m ≠ k`, `∀ w, w.getLsbD k.val = (w.getLsbD m.val && Y w)` is refuted at `BitVec.twoPow 64 k.val`.
   - `obs_ne_xor_highBits`: if `5 ≤ a.val, 5 ≤ m.val`, `∀ w, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)` is refuted at `B0 r` from `not_zero_B0 i`.

3. **Universal GF(2)-linear barrier `obs_linear_ne_highBit`**:
   Given `k : Fin 64` (`5 ≤ k.val`), `L : List (Fin 64)` (`L.length ≤ 4`), `b : Bool`, `T : List (Fin 64)` (`∀ t ∈ T, 5 ≤ t.val ∧ t ≠ k`), suppose `∀ w, w.getLsbD k.val = L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) (T.foldr (fun t acc => w.getLsbD t.val ^^ acc) b)`.
   - By induction on `L`, `L.foldr (fun i acc => v.getLsbD i.val ^^ acc) c = gf2InnerProduct (obsMask L) v ^^ c` (using `gf2Dot_zero`, `gf2Dot_xor`, `gf2Dot_unit`), and `wt(obsMask L) ≤ L.length ≤ 4`.
   - By induction on `T`, when every `t ∈ T` has `w.getLsbD t.val = v`, `T.foldr (fun t acc => w.getLsbD t.val ^^ acc) b = (decide (T.length % 2 = 1) && v) ^^ b`.
   - Evaluating at `w = seed64 s` (`s : Fin 64`) with `chi := decide (T.length % 2 = 0)` gives `gf2InnerProduct (obsMask L) (obs (seed64 s)) ^^ b ^^ (chi && decide (32 ≤ s.val)) = false`.
   - Since `wt(obsMask L) + b.toNat + chi.toNat ≤ 4 + 1 + 1 = 6`, `hobs.lin_indep` forces `obsMask L = 0`, `b = false`, `chi = false`.
   - Evaluating at `w = BitVec.twoPow 64 k.val` yields `true = gf2InnerProduct 0#64 (obs w) ^^ false = false`, contradiction.

4. **Universal `B0 ∪ {2^b}` barrier `B0_twoPow_obs_shape_impossible`**:
   For `5 ≤ b.val` and `S_b w := (∃ r : Fin 32, w = B0 r) ∨ w = BitVec.twoPow 64 b.val`, `w.getLsbD b.val` cannot agree on `S_b` with:
   - `false`: refuted at `2^b`.
   - `o_i`: refuted at `B0 r` from `not_zero_B0 i`.
   - `o_i ^^ o_j`: if `i = j` refuted at `2^b`; if `i ≠ j` refuted by `pair_01_B0 i j hij`.
   - `o_i && o_j`: refuted by `pair_11_B0 i j`.
   - `(o_i && o_j) ^^ o_l`: if `i ≠ l` refuted by `pair_01_B0 i l hil`; else if `j ≠ l` refuted by `pair_01_B0 j l hjl`; else `(o_l && o_l) ^^ o_l = false`, refuted at `2^b`.

5. **Circuit helpers**:
   - `program_wire_gate_lt`: every wire read by gate `r` that is `.gate j` satisfies `j < r`.
   - `gf2_gate_nonempty_cases`: every gate with `wireUsesObs ∨ wireUsesGuess` is `boolBin isXor v v'` with `v, v'` strictly before `r` and support `wireSupport v ∪ wireSupport v'`.
   - `eq_of_two_notMem_of_card_le`: if `J : Finset (Fin D)` has `J.card = 57`, `D ≤ 58`, `α ∉ J`, `j ∉ J`, then `j = α`.

### Part 1: Rigid All-Mixed Structure (`s1`)
- Gate class partition `(G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size` plus `hGc, hGo, hGg` gives `(G_mix c).card = c.size`, hence `∀ r : Fin c.size, r ∈ G_mix c`.
- Every `k ∈ S_mix c` is `.gate r` with `r ∈ G_mix c`; injectivity of `c.outputs` gives `2 = (S_mix c).card ≤ c.size ≤ 3`.
- Since `(G_guess c).card = 0`, every `k ∈ S_guess c` is `.input (Fin.natAdd 64 j)`. By `Finset.card_bij`, `J.card = (S_guess c).card = 57`.
- Every `j ∈ J` has `m : Fin 64` with `c.outputs m = .input (Fin.natAdd 64 j)`, hence `m ∈ S_guess c`, so `m ∉ S_obs c = {0,1,2,3,4}` (`5 ≤ m.val`), `m ∉ S_mix c`, and `∀ w, W.digit w j = w.getLsbD m.val`.
- Unpacking `hmix2` gives distinct `a, b ∈ S_mix c` (`5 ≤ a.val, 5 ≤ b.val`) with distinct gates `r_a, r_b : Fin c.size`; swapping if `r_b.val < r_a.val`, we get `r_a.val < r_b.val < c.size ≤ 3`, so `r_a.val = 0 ∨ (r_a.val = 1 ∧ r_b.val = 2 ∧ c.size = 3)`.
- Unpacking Gate 0 (`g0 := ⟨0, by omega⟩ ∈ G_mix c`) via `gf2_gate_nonempty_cases` gives two `.input` wires (no gate `< 0`), one obs (`i₀`) and one guess (`α₀`), so `W.tr w (.gate g0) = boolBin isXor₀ ((obs w).getLsbD i₀.val) (W.digit w α₀)`.
- Specialize `hforce1 J hJcard` to obtain `hforceJ : D ≤ 58 ∨ all-ones forcing on J`.

### Part 2: `r_a.val = 0` (`s2` + `s3`)
- Gate 0 outputs `w_a`, so `isXor₀ = false` fails by `obs_and_ne_highBit`; hence `isXor₀ = true` and `W.digit w α₀ = w_a ^^ o_{i₀}`.
- `α₀ ∈ J` gives `o_{i₀} = w_a ^^ w_m`, failing `obs_ne_xor_highBits`; so `α₀ ∉ J`.
- All-ones forcing on `J` fails at `B1 r` from `pair_00_B1 i₀ i₀` (`W.digit w α₀ = false` vs `true ^^ false = true`).
- Thus `D ≤ 58`, so `α₀` is the unique index outside `J`.
- Every wire strictly before Gate 1 is `o_i`, `w_m` (`5 ≤ m, m ≠ b`), `w_a`, or `w_a ^^ o_{i₀}`:
  - Helper A: none is an AND-factor of `w_b` (`not_one_B1`, `2^b`, `not_zero_B1`).
  - Helper B: each is linear with `|L| ≤ 1, const = false, T ⊆ {≥ 5, ≠ b}`.
  - Helper C: on `S_b = B0 ∪ {2^b}`, each is `false` or `o_p`.
- `r_b.val = 1`: `AND` killed by Helper A; `XOR` killed by `obs_linear_ne_highBit` (`|L| ≤ 2`).
- `r_b.val = 2` (`c.size = 3`):
  - `isXor₂ = false`: either arg `< Gate 1` is killed by Helper A; else `u₂ = v₂ = .gate g1`, reducing to `r_b.val = 1`.
  - `isXor₂ = true, isXor₁ = true`: `w_b` is linear with `|L| ≤ 4`, killed by `obs_linear_ne_highBit`.
  - `isXor₂ = true, isXor₁ = false`: on `S_b`, `g1` is `false` or `o_p && o_q`, so `w_b = u₂ ^^ v₂` matches one of the 5 shapes of `B0_twoPow_obs_shape_impossible`.

### Part 3: `(r_a, r_b) = (1, 2)`, `c.size = 3`, `α₀ ∈ J` (`s4`)
- `g0 = boolBin isXor₀ o_{i₀} w_{m₀}` (`5 ≤ m₀, m₀ ≠ a, m₀ ≠ b`).
- Gate 1 (`w_a = boolBin isXor₁ u₁ v₁`) must read an extra wire `α₁ ∉ J`:
  - Otherwise each of `u₁, v₁` is `O i`, `M m`, or `G0`; `AND` is killed (`not_one_B1`, `2^a`, or `w_a = g0` killed at `2^a`/`B0`), and `XOR` is killed on all 4 mixed pairs `(G0,G0)` (`2^a`), `(O,M)` (`B0`), `(G0,O)` (`B0` or `obs_linear_ne_highBit`), `(G0,M)` (`2^a` or `B0`).
- WLOG `v₁ = .input (natAdd 64 α₁)` with `α₁ ∉ J`; since `⟨1,_⟩ ∈ G_mix c`, `u₁` is `O i₁` or `G0`.
- `isXor₁ = false` fails (`not_one_B1`, `2^a`, or `not_zero_B1`), so `isXor₁ = true` and `W.digit w α₁ = w_a ^^ W.tr w u₁`.
- Under all-ones forcing: on `B1`, `W.digit w α₁ = false ⇒ W.tr w u₁ = true`, failing `not_one_B1` / `not_zero_B1`.
- Under `D ≤ 58`: `α₁` is unique outside `J`. On `S_b`, every wire `< Gate 2` is `false` or `o_p`, so Gate 2 (`w_b`) is `false`, `o_p`, `o_p ^^ o_q`, or `o_p && o_q`, killed by `B0_twoPow_obs_shape_impossible`.

### Part 4: `(r_a, r_b) = (1, 2)`, `c.size = 3`, `α₀ ∉ J`, all-ones forcing (`s5`)
- On `H w := ∀ j ∈ J, W.digit w j = true` (which contains all `B1 r` where `w_a = true`, and `allOnes ^^^ 2^a` where `w_a = false`), every wire `< Gate 1` evaluates to `false`, `true`, or `o_i`.
- Every `boolBin isXor₁ u₁ v₁` over `{false, true, o_i}` is `false`, `true`, `o_i`, `!o_i`, `o_i && o_j`, or `o_i ^^ o_j`, killed by `B1 0`, `allOnes ^^^ 2^a`, `not_one_B1`, `not_zero_B1`, or `pair_00_B1`.

### Part 5: `(r_a, r_b) = (1, 2)`, `c.size = 3`, `α₀ ∉ J`, `D ≤ 58`, `isXor₀ = false` (`s6`)
- `U w := W.digit w α₀`, `g0 = o_{i₀} && U`. Every wire `< Gate 1` is `O i`, `M m`, `A`, or `G0`.
- Gate 1: `AND` fails (`not_one_B1`, `2^a`, `(A, A)` not mixed). `XOR` leaves only `(O i₁, A)` and `(G0, M m)` (others killed by `not_zero_B0`, `2^a`, `pair_00_B1`, `pair_11_B1`):
  - `(O i₁, A)`: `U = w_a ^^ o_{i₁}`, `g0 = o_{i₀} && (w_a ^^ o_{i₁})`. Gate 2 `AND` fails on all 5 wire classes (`not_one_B1`, `2^b`, `not_zero_B1`). Gate 2 `XOR` on `S_b` falls into `B0_twoPow_obs_shape_impossible`.
  - `(G0, M m)`: `o_{i₀} && U = w_a ^^ w_m`. Gate 2 `AND` fails (`not_one_B1`, `2^b`, `(A, A)` not mixed). Gate 2 `XOR`: neither `A` ⇒ `obs_linear_ne_highBit`; both `A` ⇒ `2^b`; one `A` ⇒ `U = w_b ^^ u₂` with `u₂ ∈ {O i₂, M m', G1, G0}` killed at `B0` (`pair_11_B0`), `2^a`, `2^a ^^^ 2^b`, `2^a ^^^ 2^b`.

### Part 6: `(r_a, r_b) = (1, 2)`, `c.size = 3`, `α₀ ∉ J`, `D ≤ 58`, `isXor₀ = true` (`s7`)
- `g0 = o_{i₀} ^^ U`. Define `WireShape6 f` (`o_i`, `w_m`, `w_a ^^ o_p`, `w_a ^^ o_p ^^ o_q`, `w_a ^^ w_m`, `w_a ^^ w_m ^^ o_p`, all `5 ≤ m, m ≠ b`).
- Gate 1: `AND` kills `O i`, `M m`, `(A, A)`, `(G0, A)` (`pair_11_B1`), leaving `(G0, G0)` (`U` is S3, `g0 = w_a` is S2). `XOR` kills `(O, M)`, `(G0, G0)`, `(G0, A)`, leaving `(O i₁, A)`, `(G0, O i₁)`, `(G0, M m)`, all placing both `U` and `g0` in `WireShape6`.
- Gate 2: `XOR` of two `WireShape6` wires is linear with `|L| ≤ 4`, killed by `obs_linear_ne_highBit`. `AND` has first arg in `WireShape6`, each of S1–S6 killed by `not_one_B1`, `2^b`, `not_zero_B1`, or `pair_01_B1`.
