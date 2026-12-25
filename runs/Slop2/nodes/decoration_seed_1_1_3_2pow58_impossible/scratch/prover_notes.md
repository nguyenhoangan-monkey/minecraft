# Prover Notes: `decoration_seed_1_1_3_2pow58_impossible`

## 1. Mathematical Core Idea & Proof Architecture

We prove `¬ DecorationSeedTheorem 1 1 3 (2 ^ 58)` by combining four mathematical mechanisms:
1. **Cryptographic Decoupling (`DecObsProps`)**: Abstract all arithmetic/2-adic/pseudorandom properties of `obs := decorationObs 1 1` into a 7-field predicate `DecObsProps obs` certified on 128 concrete seeds (`s2`: `decObsProps_1_1`), keeping the circuit and unranker lower bound completely free of `decorationSeed` internals.
2. **Syntactic Wire-Support Partition & Counting Invariants**: Simulate the affine-LUT decoder by a `Gf2Circuit` `c` of size `≤ 3` (`s1`), establish output injectivity, and partition `Fin 64` into four disjoint sets `(J_obs, J_dir, J_pgate, J_mixed)`.
   - `s4` (`no_three_gate_single_bit_match`) forces `J_obs ⊆ {0, 1, 2, 3, 4}`, hence `|J_obs| ≤ 5`.
   - Pure-guess surjectivity (`Program.trace_congr`) gives `2 ^ |J_dir ∪ J_pgate| ≤ rs.prod ≤ 2 ^ 58`, hence `M + |J_pgate| ≤ 58`.
   - For `K = 3` (where `c.size = 3` and all 3 gates are outputs `j : Fin 3 → Fin 64`), **triangular locally-guess surjectivity** strengthens this to `2 ^ (M + n_lg) ≤ rs.prod`, where `n_lg` is the number of gates `ℓ : Fin 3` with `¬ isLocallyMixed c.program isObs ℓ`: fixing `w_m = false` outside `J_dir ∪ {j ℓ | ¬ isLocallyMixed ℓ}`, strong induction on `ℓ ∈ {0, 1, 2}` reconstructs all `M + n_lg` bits purely from `g = witness w : Fin rs.prod`.
3. **Mixed-Radix All-Ones Fiber Structure (`s3`)**: Restricting surjectivity to `S_dir ⊆ Fin (digitWidth rs)` (`|S_dir| = M`) gives `1 ≤ k`, `2 ^ M * k ≤ rs.prod`, power-of-two exactness (`rs.prod = 2 ^ B → digitWidth rs = B ∧ 2 ^ M * k = 2 ^ B`), and the `k ∈ {1, 2, 3}` initial-segment extra-bit structure on `F₁ = allOnesFiber rs S_dir` (`mixedRadix_allOnes_fiber_structure`).
4. **Exhaustive 3-Gate Obstructions (`s4`, `s5`, `s6`)**: From `|J_obs| + M + K = 64`, `|J_obs| ≤ 5`, `M ≤ 58`, `K ≤ 3`, and `2 ^ M * k ≤ 2 ^ 58`, only four `(M, |J_obs|, K)` regimes survive, and each is killed cleanly by `s4` (`M = 58`), `s5` (`M = 57, K = 2, |J_obs| = 5`), or `s6` (`M = 57, K = 3, |J_obs| = 4` and `M = 56, K = 3, |J_obs| = 5`).

Because `s2`, `s3`, `s4`, `s5`, `s6` are five large, completely independent mathematical theorems matching the Plan of Record (`scratch/blueprint.md`), we realize the blueprint directly with `s2`–`s6` in `-- [START_SUBGOALS]` and the full simulation, partition, counting/triangular-surjectivity invariants, and case split in `-- [START_PROOF]`.

---

## 2. Closed Informal Proof of `-- [START_PROOF]` (`s1` + `s7`)

Assume `h : DecorationSeedTheorem 1 1 3 (2 ^ 58)`.

### Step 1: Reduction to `Gf2Circuit` (`s1`)
Unfolding `DecorationSeedTheorem` and `HaveToGuessXTimes`, we obtain `N : Nat`, `hN : N ≤ 2 ^ 58`, `R : GuessInversion (decorationObs 1 1) (Fin N)`, and `hdec : CircuitDecoder u64 u64 3 N R.reconstruct`.
Since `u64 = BitVec 64`, `circuitDecoder_bitVec_iff.mp hdec` gives `ConcreteUFast u64 3 N 64 R.reconstruct`, and `concreteUFast_gf2Fast` yields:
- `rs : List Nat`, `hrs : rs.prod = N` (so `rs.prod ≤ 2 ^ 58`),
- `c : Gf2Circuit (64 + digitWidth rs) 64` with `hc_size : c.size ≤ 3`,
- `heval : ∀ o g, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs o g)) = R.reconstruct o (g.cast hrs)`.

Define:
- `obs := decorationObs 1 1`, `hobs : DecObsProps obs := decObsProps_1_1` (`s2`),
- `D := digitWidth rs`,
- `witness (w : u64) : Fin rs.prod := (R.witness w).cast hrs.symm`,
- `env (w : u64) : Fin (64 + D) → Bool := inputWires rs (obs w) (witness w)`,
- `isObs (x : Fin (64 + D)) : Prop := x.val < 64`.

For every `w : u64` and `j : Fin 64`:
```
c.program.trace gf2Interp (env w) (c.outputs j)
  = c.eval gf2Interp (env w) j
  = (BitVec.ofFnLE (c.eval gf2Interp (env w))).getLsbD j.val      (BitVec.getLsbD_ofFnLE)
  = (R.reconstruct (obs w) ((witness w).cast hrs)).getLsbD j.val  (heval)
  = (R.reconstruct (obs w) (R.witness w)).getLsbD j.val           (Fin.cast_trans)
  = w.getLsbD j.val.                                              (R.complete w)
```
Call this `hrec : ∀ w j, c.program.trace gf2Interp (env w) (c.outputs j) = w.getLsbD j.val`.

Also check wire semantics:
- If `isObs x` (`x.val < 64`): set `i : Fin 64 := ⟨x.val, hx⟩`; then `x = Fin.castAdd D i`, so `env w x = (obs w).getLsbD i.val` (`inputWires_castAdd`, since `RawBits.toBits = id` on `BitVec 64`). Call this `hobsEnv`.
- If `¬ isObs x` (`64 ≤ x.val`): set `d : Fin D := ⟨x.val - 64, by omega⟩`; then `x = Fin.natAdd 64 d`, so `env w x = digitBits rs (witness w) d` (`inputWires_natAdd`).

### Step 2: Output Injectivity
If `c.outputs j₁ = c.outputs j₂` with `j₁ ≠ j₂`, evaluating `hrec` at `w := BitVec.twoPow 64 j₁.val` gives:
`true = w.getLsbD j₁.val = c.program.trace ... (c.outputs j₁) = c.program.trace ... (c.outputs j₂) = w.getLsbD j₂.val = false`, contradiction!
Hence `hout_inj : Function.Injective c.outputs`.

### Step 3: Four-Way Partition of `Fin 64`
Define decidable predicates (using `isObsDec (x : Fin (64 + D)) : Bool := decide (x.val < 64)`):
- `J_obs := Finset.univ.filter fun j : Fin 64 => ∀ x ∈ c.program.wireSupport (c.outputs j), x.val < 64`
- `J_dir := Finset.univ.filter fun j : Fin 64 => ∃ d : Fin D, c.outputs j = .input (Fin.natAdd 64 d)`
- `J_gate := Finset.univ.filter fun j : Fin 64 => (∃ ℓ : Fin c.size, c.outputs j = .gate ℓ) ∧ (∃ x ∈ c.program.wireSupport (c.outputs j), ¬ x.val < 64)`
- `J_pgate := J_gate.filter fun j => ∀ x ∈ c.program.wireSupport (c.outputs j), ¬ x.val < 64`
- `J_mixed := J_gate.filter fun j => ∃ x ∈ c.program.wireSupport (c.outputs j), x.val < 64`
- `J_guess := J_dir ∪ J_pgate`.

Check partition properties:
1. `J_obs`, `J_dir`, `J_gate` are pairwise disjoint:
   - `j ∈ J_dir` has `c.outputs j = .input (Fin.natAdd 64 d)`, so `wireSupport (c.outputs j) = {Fin.natAdd 64 d}` (`wireSupport_input`), which has `val = 64 + d ≥ 64`, hence `j ∉ J_obs`; and `.input ≠ .gate`, so `j ∉ J_gate`.
   - `j ∈ J_gate` has `∃ x ∈ wireSupport, ¬ x.val < 64`, hence `j ∉ J_obs`.
2. `J_obs ∪ J_dir ∪ J_gate = Finset.univ`:
   - For any `j : Fin 64`, case split on `c.outputs j`:
     - `.input x`: if `x.val < 64`, `wireSupport = {x}`, so `j ∈ J_obs`; if `64 ≤ x.val`, `x = Fin.natAdd 64 ⟨x.val - 64, _⟩`, so `j ∈ J_dir`.
     - `.gate ℓ`: if `∀ x ∈ wireSupport, x.val < 64`, `j ∈ J_obs`; else `∃ x ∈ wireSupport, ¬ x.val < 64`, so `j ∈ J_gate`.
3. `J_pgate` and `J_mixed` partition `J_gate` (`J_pgate ∪ J_mixed = J_gate`, disjoint), and `J_dir`, `J_pgate` are disjoint.
4. Cardinality identity: `J_obs.card + J_dir.card + J_gate.card = 64`, with `J_gate.card = J_pgate.card + J_mixed.card` and `J_guess.card = J_dir.card + J_pgate.card`.
5. Gate bound `K := J_gate.card ≤ c.size ≤ 3`:
   Map `J_gate` into `Finset.univ : Finset (Fin c.size)` via the unique `ℓ` with `c.outputs j = .gate ℓ`; by `hout_inj`, this map is injective on `J_gate`, so `K ≤ c.size ≤ 3`.
6. Direct-guess index map `dOf`: for each `j ∈ J_dir`, let `dOf j : Fin D` be the unique `d` with `c.outputs j = .input (Fin.natAdd 64 d)`. Define `S_dir : Finset (Fin D) := J_dir.attach.image (fun j => dOf j.1 j.2)`.
   By `hout_inj` and injectivity of `Wire.input` and `Fin.natAdd 64`, `dOf` is injective on `J_dir`, so `S_dir.card = J_dir.card = M`.
   Moreover, for every `j ∈ J_dir` and `w : u64`:
   `digitBits rs (witness w) (dOf j) = env w (Fin.natAdd 64 (dOf j)) = c.program.trace gf2Interp (env w) (c.outputs j) = w.getLsbD j.val`.
   Conversely, for every `d ∈ S_dir`, there is a unique `m ∈ J_dir` with `dOf m = d`, so `∀ w, digitBits rs (witness w) d = w.getLsbD m.val`.

### Step 4: Obs-Pure Bound (`J_obs ⊆ {0, 1, 2, 3, 4}`, `|J_obs| ≤ 5`)
For any `j ∈ J_obs`, suppose `5 ≤ j.val`. Every `x ∈ c.program.wireSupport (c.outputs j)` satisfies `isObs x`, hence the first branch of `no_three_gate_single_bit_match` (`s4`). Applying `s4` to `(obs, hobs, hc_size, c.program, c.outputs j, j, hj, env)` contradicts `fun w => hrec w j`!
Thus `∀ j ∈ J_obs, j.val < 5`, so `J_obs ⊆ Finset.univ.filter (fun j : Fin 64 => j.val < 5)` (which has cardinality 5), giving `J_obs.card ≤ 5`.

### Step 5: Pure-Guess Surjectivity (`M + |J_pgate| ≤ 58`) & Fiber Structure (`s3`)
For any `j ∈ J_guess = J_dir ∪ J_pgate`, every `x ∈ c.program.wireSupport (c.outputs j)` has `¬ x.val < 64`, so `inputWires rs (obs w) g x = inputWires rs 0 g x` (both equal `digitBits rs g ⟨x.val - 64, _⟩`). By `Program.trace_congr`, `c.eval gf2Interp (inputWires rs 0 (witness w)) j = c.eval gf2Interp (env w) j = w.getLsbD j.val`.
Hence `Φ : Fin rs.prod → (J_guess → Bool)` defined by `Φ g j := c.eval gf2Interp (inputWires rs 0 g) j.1` is surjective: given `α : J_guess → Bool`, take `w := BitVec.ofFnLE fun j : Fin 64 => if h : j ∈ J_guess then α ⟨j, h⟩ else false`; then `Φ (witness w) = α`!
By `Fintype.card_le_of_surjective`:
`2 ^ J_guess.card = Fintype.card (J_guess → Bool) ≤ Fintype.card (Fin rs.prod) = rs.prod ≤ 2 ^ 58`.
Hence `M + J_pgate.card = J_guess.card ≤ 58` (by `Nat.pow_le_pow_iff_right`), and `M ≤ 58`.

Similarly, `π_S : Fin rs.prod → (S_dir → Bool)` sending `g ↦ fun i => digitBits rs g i.1` is surjective: given `β : S_dir → Bool`, set `w := BitVec.ofFnLE fun m : Fin 64 => if hm : m ∈ J_dir then β ⟨dOf m hm, _⟩ else false`; then for any `i ∈ S_dir` (coming from `m ∈ J_dir` with `dOf m hm = i.1`), `digitBits rs (witness w) i.1 = w.getLsbD m.val = β i`!
Applying `mixedRadix_allOnes_fiber_structure rs S_dir hsurj_S` (`s3`) yields (with `F₁ := allOnesFiber rs S_dir` and `k := F₁.card`):
- `hk_pos : 1 ≤ k`,
- `hcap : 2 ^ M * k ≤ rs.prod` (and `rs.prod ≤ 2 ^ 58`),
- `hpow2 : ∀ B, rs.prod = 2 ^ B → D = B ∧ 2 ^ M * k = 2 ^ B`,
- `hk1`, `hk2`, `hk3` characterizing extra bits on `F₁` for `k = 1, 2, 3`.

Also note a useful helper for `seedTop`:
- If `∀ m ∈ J_dir, 5 ≤ m.val`, then for EVERY `k : Fin 32`, `witness (seedTop k) ∈ F₁` (because for every `d ∈ S_dir`, `d = dOf m`, `digitBits rs (witness (seedTop k)) d = (seedTop k).getLsbD m.val = true` since `5 ≤ m.val`).
- If `bStar : Fin 5` and `∀ m ∈ J_dir, 5 ≤ m.val ∨ m.val = bStar.val`, then for every `k : Fin 32` with `(seedTop k).getLsbD bStar.val = true`, `witness (seedTop k) ∈ F₁`.

### Step 6: Exhaustive Arithmetic Case Split on `(M, |J_obs|, K)`
We have `J_obs.card + M + K = 64`, `J_obs.card ≤ 5`, `M ≤ 58`, `K ≤ 3`. By `omega`, there are ONLY **four** possible triples `(M, J_obs.card, K)`:
1. **`M = 58`** (`K ≥ 1`, since `J_obs.card ≤ 5` implies `K = 64 - 58 - J_obs.card ≥ 1`):
   - From `hcap` and `hk_pos`, `2 ^ 58 ≤ 2 ^ 58 * k ≤ rs.prod ≤ 2 ^ 58`, so `rs.prod = 2 ^ 58`.
   - By `hpow2 58`, `D = 58`, so `S_dir.card = 58 = Fintype.card (Fin D)`, hence `S_dir = Finset.univ` (`∀ d : Fin D, d ∈ S_dir`)!
   - Pick `jStar ∈ J_gate` with `5 ≤ jStar.val`: why does one exist? The set `Hi := Finset.univ.filter (fun j : Fin 64 => 5 ≤ j.val)` has cardinality `59`. Since `J_obs ⊆ Hiᶜ` (`∀ j ∈ J_obs, j.val < 5`), we have `Hi ⊆ J_dir ∪ J_gate`. Since `J_dir.card = 58 < 59 = Hi.card`, `Hi` cannot be contained in `J_dir`, so there exists `jStar ∈ Hi` with `jStar ∉ J_dir`, hence `jStar ∈ J_gate`!
   - Check `henv` for `s4`: for EVERY `x : Fin (64 + D)`:
     - If `x.val < 64`: `isObs x`, first branch of `henv` via `hobsEnv`.
     - If `64 ≤ x.val`: `x = Fin.natAdd 64 d` with `d ∈ S_dir` (since `S_dir = univ`), so `∃ m ∈ J_dir, ∀ w, env w x = w.getLsbD m.val` (and `m ≠ jStar` since `J_dir` and `J_gate` are disjoint!).
       - If `m.val < 5`: by `hobs.low5 w ⟨m.val, _⟩`, `w.getLsbD m.val = (obs w).getLsbD m.val`, giving the first branch of `henv`!
       - If `5 ≤ m.val`: gives the second branch of `henv`!
   - Applying `no_three_gate_single_bit_match` (`s4`) to `(obs, hobs, hc_size, c.program, c.outputs jStar, jStar, hjStar, env, henv)` contradicts `fun w => hrec w jStar`!

2. **`M = 57, J_obs.card = 5, K = 2`**:
   - Since `J_obs ⊆ {j | j.val < 5}` and both have cardinality 5, `J_obs = {j | j.val < 5}`, so EVERY `j ∈ J_dir ∪ J_gate` satisfies `5 ≤ j.val`!
   - Since `J_gate.card = 2`, write `J_gate = {j₁, j₂}` with `j₁ ≠ j₂`, `5 ≤ j₁.val`, `5 ≤ j₂.val`, and `c.outputs j₁ = .gate ℓ₁`, `c.outputs j₂ = .gate ℓ₂` (`ℓ₁ ≠ ℓ₂` by `hout_inj`). Also `hguess₁`, `hguess₂` hold by definition of `J_gate`.
   - From `hcap`: `2 ^ 57 * k ≤ rs.prod ≤ 2 ^ 58 = 2 ^ 57 * 2`, so `k ≤ 2`, hence `k = 1` or `k = 2`.
   - **Subcase `k = 1`**:
     - `J_pgate.card < 2` (since `57 + J_pgate.card ≤ 58`), so `J_mixed.card = 2 - J_pgate.card ≥ 1`. Hence at least one of `j₁, j₂` lies in `J_mixed`, giving `(∃ x ∈ wireSupport (.gate ℓ₁), isObs x) ∨ (∃ x ∈ wireSupport (.gate ℓ₂), isObs x)`.
     - For every `x` with `¬ isObs x`, write `x = Fin.natAdd 64 d`: if `d ∈ S_dir`, `env w x = w.getLsbD m.val` with `m ∈ J_dir` (`5 ≤ m.val`, `m ≠ j₁`, `m ≠ j₂`); if `d ∉ S_dir`, by `hk1`, `∀ k : Fin 32, env (seedTop k) x = digitBits rs (witness (seedTop k)) d = false` (since `witness (seedTop k) ∈ F₁`).
     - Apply `no_three_gate_m57_k2_obstruction` (`s5`, left disjunct) → `False`!
   - **Subcase `k = 2`**:
     - `2 ^ 58 = 2 ^ 57 * 2 ≤ rs.prod ≤ 2 ^ 58`, so `rs.prod = 2 ^ 58`.
     - By `hpow2 58`, `D = 58`, so `(Finset.univ \ S_dir).card = 58 - 57 = 1`, giving a unique `d₁ : Fin D` with `d₁ ∉ S_dir` and `∀ d : Fin D, d ∈ S_dir ∨ d = d₁`.
     - Set `e (w : u64) : Bool := digitBits rs (witness w) d₁`. Every `x` with `¬ isObs x` is either in `S_dir` (direct high world wire `m ≠ j₁, j₂`) or `Fin.natAdd 64 d₁` (`env w x = e w`).
     - Apply `no_three_gate_m57_k2_obstruction` (`s5`, right disjunct) → `False`!

3. **Helper for `K = 3` (Cases 3 & 4): Program Size 3 & Triangular Locally-Guess Surjectivity**:
   When `K = 3`, we have `3 = K ≤ c.size ≤ 3`, so `hsize3 : c.size = 3`.
   Transport `c.program` along `hsize3` to `p : Program gf2Sig (64 + D) 3` (keeping `c.outputs` transported to `outs : Fin 64 → Wire (64 + D) 3` with `p.trace gf2Interp (env w) (outs j) = w.getLsbD j.val`).
   Since `J_gate.card = 3 = Fintype.card (Fin 3)` and the gate map `J_gate → Fin 3` is injective, it is bijective! Its inverse gives an injective map `j : Fin 3 → Fin 64` with `∀ ℓ, j ℓ ∈ J_gate ∧ outs (j ℓ) = .gate ℓ`. Thus:
   - `hj_inj : Function.Injective j`,
   - `hrec3 : ∀ w ℓ, p.trace gf2Interp (env w) (.gate ℓ) = w.getLsbD (j ℓ).val`,
   - `hguess3 : ∀ ℓ, ∃ x ∈ p.wireSupport (.gate ℓ), ¬ isObs x`.
   Now prove the **Triangular Locally-Guess Surjectivity Lemma**:
   Let `G_lg : Finset (Fin 3) := Finset.univ.filter fun ℓ => ¬ isLocallyMixed p isObs ℓ` (using classical decidability), with `n_lg := G_lg.card`.
   First prove the 4-line DAG lemma `lines_gate_lt : ∀ {σ n g} (q : Program σ n g) (ℓ : Fin g) a (ℓ' : Fin g), (q.lines ℓ).wires a = .gate ℓ' → ℓ'.val < ℓ.val` by induction on `q`.
   Define `F (g : Fin rs.prod) : Fin 3 → Bool` by recursion on `0, 1, 2` (or strong recursion on `ℓ.val`):
   - If `isLocallyMixed p isObs ℓ`: `F g ℓ := false`.
   - If `¬ isLocallyMixed p isObs ℓ`: `F g ℓ := gf2Interp (p.lines ℓ).op (fun a => match (p.lines ℓ).wires a with | .input x => if h : x.val < 64 then false else digitBits rs g ⟨x.val - 64, _⟩ | .gate ℓ' => if h' : ℓ'.val < ℓ.val then F g ℓ' else false)`.
   Define `J_lg := G_lg.image j` (`J_lg.card = n_lg`, disjoint from `J_dir` since `J_lg ⊆ J_gate`).
   For any `β : (J_dir ∪ J_lg : Finset (Fin 64)) → Bool`, define `w(β) := BitVec.ofFnLE fun m : Fin 64 => if hm : m ∈ J_dir ∪ J_lg then β ⟨m, hm⟩ else false`.
   By strong induction on `ℓ.val` (`ℓ ∈ {0, 1, 2}`), `F (witness (w(β))) ℓ = (w(β)).getLsbD (j ℓ).val`:
   - If `isLocallyMixed p isObs ℓ`: then `j ℓ ∉ J_dir ∪ J_lg` (since `j` is injective and `J_dir ∩ J_gate = ∅`), so `(w(β)).getLsbD (j ℓ).val = false = F (witness (w(β))) ℓ`.
   - If `¬ isLocallyMixed p isObs ℓ`: by `Program.lines_eval`, `(w(β)).getLsbD (j ℓ).val = (p.lines ℓ).eval gf2Interp (env (w(β))) (p.eval gf2Interp (env (w(β))))`. Every wire `(p.lines ℓ).wires a` is either `.input x` (where `¬ isObs x`, so `64 ≤ x.val` and `env (w(β)) x = digitBits rs (witness (w(β))) ⟨x.val - 64, _⟩`) or `.gate ℓ'` (where `ℓ'.val < ℓ.val` by `lines_gate_lt`, so `p.eval gf2Interp (env (w(β))) ℓ' = (w(β)).getLsbD (j ℓ').val = F (witness (w(β))) ℓ'` by IH). Hence both sides agree!
   Therefore the map `g ↦ fun m : (J_dir ∪ J_lg) => if hm : m.1 ∈ J_dir then digitBits rs g (dOf m.1 hm) else F g (ℓ_of m)` is **surjective** onto `(J_dir ∪ J_lg) → Bool`, giving:
   **`2 ^ (M + n_lg) ≤ rs.prod ≤ 2 ^ 58`!**

4. **Case `M = 57, J_obs.card = 4, K = 3`**:
   - Since `J_obs ⊆ {j | j.val < 5}` of size 4, there is a unique `bStar : Fin 5` with `⟨bStar.val, by omega⟩ ∉ J_obs`, and every `m ∈ J_dir ∪ J_gate` satisfies `5 ≤ m.val ∨ m.val = bStar.val`.
   - From `hcap`, `2 ^ 57 * k ≤ 2 ^ 58`, so `k = 1` or `k = 2`.
   - **Subcase `k = 2`**: `rs.prod = 2 ^ 58`, so by `hpow2 58`, `D = 58`, unique `d₁ ∉ S_dir`. Set `e w := digitBits rs (witness w) d₁`, apply `no_three_gate_k3_obstruction` (`s6`, branch `a2`) → `False`!
   - **Subcase `k = 1`**: First note `rs.prod ≠ 2 ^ 58` (else `hpow2 58` gives `2 ^ 57 * 1 = 2 ^ 58`, absurd!).
     - *Subcase 3A*: `∃ ℓ' : Fin 3, (j ℓ').val = bStar.val`.
       - Then `⟨bStar.val, _⟩ ∈ J_gate`, so every `m ∈ J_dir` has `5 ≤ m.val` (and `witness (seedTop k) ∈ F₁`, so every extra wire is `false` on `seedTop k` by `hk1`).
       - By triangular surjectivity, `2 ^ (57 + n_lg) ≤ rs.prod < 2 ^ 58`, so `n_lg = 0`, meaning `∀ ℓ : Fin 3, isLocallyMixed p isObs ℓ`!
       - Apply `no_three_gate_k3_obstruction` (`s6`, branch `a1A`) → `False`!
     - *Subcase 3B*: `∀ ℓ' : Fin 3, (j ℓ').val ≠ bStar.val`.
       - Then `∀ ℓ : Fin 3, 5 ≤ (j ℓ).val`, and `⟨bStar.val, _⟩ ∈ J_dir`, say with direct guess wire `dStar := dOf ⟨bStar.val, _⟩`.
       - On `seedTop k` with `(seedTop k).getLsbD bStar.val = true`, `witness (seedTop k) ∈ F₁`, so every extra wire is `false` by `hk1`.
       - We prove Gate 0 (`p.lines 0`) MUST have an input wire `.input x` with `isObs x` carrying `(obs w).getLsbD idx.val` for some `idx ≠ bStar`:
         Suppose not! Every wire `(p.lines 0).wires a` cannot be `.gate ℓ'` (since `ℓ'.val < 0` is impossible by `lines_gate_lt`!), so it is `.input x`. By contradiction hypothesis, either `¬ isObs x` (so `env w x = digitBits rs (witness w) ⟨x.val - 64, _⟩`), or `isObs x` with `x.val = bStar.val` (in which case `env w x = (obs w).getLsbD bStar.val = w.getLsbD bStar.val = digitBits rs (witness w) dStar` by `hobs.low5`!).
         Thus `f₀ (g : Fin rs.prod) : Bool := gf2Interp (p.lines 0).op (fun a => match (p.lines 0).wires a with | .input x => if h : x.val < 64 then digitBits rs g dStar else digitBits rs g ⟨x.val - 64, _⟩ | .gate _ => false)` satisfies `f₀ (witness w) = w.getLsbD (j 0).val` for ALL `w : u64`!
         Since `j 0 ∉ J_dir`, `g ↦ (fun m ∈ J_dir => digitBits rs g (dOf m), f₀ g)` surjects `Fin rs.prod` onto `(insert (j 0) J_dir) → Bool` (size `58`), forcing `2 ^ 58 ≤ rs.prod ≤ 2 ^ 58`, contradicting `rs.prod ≠ 2 ^ 58`!
       - Apply `no_three_gate_k3_obstruction` (`s6`, branch `a1B`) → `False`!

5. **Case `M = 56, J_obs.card = 5, K = 3`**:
   - Here `J_obs = {j | j.val < 5}`, so `∀ m ∈ J_dir, 5 ≤ m.val`, `∀ ℓ : Fin 3, 5 ≤ (j ℓ).val`, and `∀ k : Fin 32, witness (seedTop k) ∈ F₁`.
   - From `hcap`, `2 ^ 56 * k ≤ 2 ^ 58 = 2 ^ 56 * 4`, so `k ∈ {1, 2, 3, 4}`.
   - From triangular surjectivity, `2 ^ (56 + n_lg) ≤ rs.prod ≤ 2 ^ 58`, so `n_lg ≤ 2`.
   - **Subcase `k = 4`**:
     - `2 ^ 58 = 2 ^ 56 * 4 ≤ rs.prod ≤ 2 ^ 58 ⇒ rs.prod = 2 ^ 58`.
     - By `hpow2 58`, `D = 58`, so `(Finset.univ \ S_dir).card = 58 - 56 = 2`, giving `d₁ ≠ d₂` outside `S_dir` with `∀ d, d ∈ S_dir ∨ d = d₁ ∨ d = d₂`.
     - Since `n_lg ≤ 2 < 3`, there exists `ℓ₀ : Fin 3` with `isLocallyMixed p isObs ℓ₀`.
     - Set `e₁ w := digitBits rs (witness w) d₁`, `e₂ w := digitBits rs (witness w) d₂`, apply `no_three_gate_k3_obstruction` (`s6`, branch `b4`) → `False`!
   - **Subcase `k ∈ {1, 2, 3}`**:
     - Note `rs.prod ≠ 2 ^ 58` (else `hpow2 58` gives `2 ^ 56 * k = 2 ^ 58 ⇒ k = 4`, contradiction!).
     - Hence `2 ^ (56 + n_lg) ≤ rs.prod < 2 ^ 58`, so `n_lg ≤ 1`, which means `(Finset.univ \ G_lg).card ≥ 2`, giving `ℓ₁ ≠ ℓ₂ : Fin 3` with `isLocallyMixed p isObs ℓ₁ ∧ isLocallyMixed p isObs ℓ₂`!
     - Construct `e₁, e₂ : u64 → Bool` with `∀ k : Fin 32, ¬(e₁ (seedTop k) = true ∧ e₂ (seedTop k) = true)`:
       - If `k = 1`: `e₁ := fun _ => false`, `e₂ := fun _ => false`, every extra wire is dead on `seedTop` by `hk1`.
       - If `k = 2`: `hk2` gives `d₁ ∉ S_dir` with all other `d ∉ S_dir` dead on `seedTop`; set `e₁ w := digitBits rs (witness w) d₁`, `e₂ := fun _ => false`.
       - If `k = 3`: `hk3` gives `d₁ ≠ d₂ ∉ S_dir` with all other `d ∉ S_dir` dead on `seedTop` and `¬(bit d₁ = true ∧ bit d₂ = true)` on `F₁`; set `e₁ w := digitBits rs (witness w) d₁`, `e₂ w := digitBits rs (witness w) d₂`.
     - Apply `no_three_gate_k3_obstruction` (`s6`, branch `b123`) → `False`!

All cases lead to `False`. QED!

---

## 3. Mandatory 4-Point Semantic Self-Audit of Proposed Subgoals (`s2`–`s6`)

1. **`decObsProps_1_1`**:
   - Boundary: checked `S = ∅` (excluded when `c = false ∧ useT = false`), `a = b` and `c = d` in `no_quad_xor_target64`, `a < 5` in `no_xor_imply`, `j = 5` boundary.
   - Hypothesis completeness: closed statement.
   - Anti-tautology: pure 128-seed cryptographic + GF(2) inverse matrix theorem.
   - Strict typing: no Nat subtraction/division.

2. **`mixedRadix_allOnes_fiber_structure`**:
   - Boundary: checked `rs = []`, `0 ∈ rs` (ruled out by `hsurj`), `1 ∈ rs`, `S = ∅`, `S = univ`.
   - Hypothesis completeness: `hsurj` explicitly included.
   - Anti-tautology: pure combinatorics on `List Nat` and `digitBits`.
   - Strict typing: replaced `k = 2 ^ (B - S.card)` by `2 ^ S.card * k = 2 ^ B` to avoid Nat subtraction completely!

3. **`no_three_gate_single_bit_match`**:
   - Boundary: checked `n = 0`, `g ∈ {0, 1, 2, 3}`, `wireSupport = ∅`, repeated obs/world wires.
   - Hypothesis completeness: `DecObsProps obs`, `g ≤ 3`, `5 ≤ jStar.val`, `henv` all explicit.
   - Anti-tautology: single-output 3-gate GF(2) lower bound, decoupled from `rs`, `digitBits`, `decorationSeed`.
   - Strict typing: clean.

4. **`no_three_gate_m57_k2_obstruction`**:
   - Boundary: checked `g ∈ {0, 1, 2, 3}`, `n = 0`, `ℓ₁ < ℓ₂` vs `ℓ₂ < ℓ₁`, repeated obs/world wires, `e`-independent outputs.
   - Hypothesis completeness: added `hguess₁`, `hguess₂` (strictly available from `J_gate`, avoids degenerate 3-obs cases in `s5(a)`).
   - Anti-tautology: two-output 3-gate GF(2) obstruction, decoupled from `rs`, `digitBits`, `decorationSeed`.
   - Strict typing: clean.

5. **`no_three_gate_k3_obstruction`**:
   - Boundary: caught and fixed soundness bug in blueprint `s6(b)` where `wireSupport`-based `n_pg ≤ 1` failed when gate 1 read `.gate 0` (`o_0 ⊕ e_1`) and `e_d`! Replaced by `isLocallyMixed p isObs ℓ` (direct line inputs), strengthened by triangular surjectivity in `-- [START_PROOF]`. Also simplified `s6(a1)` into clean `a1A` (`∀ ℓ, isLocallyMixed`) and `a1B` (direct non-`bStar` obs input on `p.lines 0`). Verified every single subcase (`a1A`, `a1B`, `a2`, `b123`, `b4`) by hand with zero survivors.
   - Hypothesis completeness: `hj_inj`, `hrec`, `hobsEnv`, `hguess`, and all case hypotheses explicit.
   - Anti-tautology: zero-hidden-gate 3-output obstruction, decoupled from `rs`, `digitBits`, `decorationSeed`.
   - Strict typing: clean.
