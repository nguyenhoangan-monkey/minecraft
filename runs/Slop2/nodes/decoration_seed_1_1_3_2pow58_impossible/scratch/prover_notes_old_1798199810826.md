# Prover Notes: `decoration_seed_1_1_3_2pow58_impossible`

## 1. Core Mathematical Ideas
We prove $\neg\,\mathrm{DecorationSeedTheorem}\ 1\ 1\ 3\ (2^{58})$ by combining:
1. **Circuit simulation & syntactic wire-support partition**: Convert the assumed affine-LUT decoder into a `Gf2Circuit` $c$ of size $\le 3$ over mixed-radix wires `inputWires rs (obs w) (witness w)` with `rs.prod ≤ 2 ^ 58`. Partition `Fin 64` into obs-pure ($J_{\mathrm{obs}}$), direct-guess ($J_{\mathrm{dir}}$, size $M$), pure-guess gates ($J_{\mathrm{pgate}}$), and mixed gates ($J_{\mathrm{mixed}}$).
2. **Cryptographic/2-adic abstraction (`DecObsProps obs`)**: Certify 7 concrete properties of `obs := decorationObs 1 1` on 128 concrete seeds (`seedBot`, `seedTop`, `seed64`, `seedExtra`) with an explicit $64 \times 64$ $\mathbb{F}_2$ inverse matrix `V_inv`.
3. **Mixed-radix all-ones fiber minimization & initial-segment structure**: Using surjectivity onto $S_{\mathrm{dir}}$ ($|S_{\mathrm{dir}}| = M$), show the all-ones fiber $F_1 = \pi_{S_{\mathrm{dir}}}^{-1}(\vec{1})$ has minimum size $k = |F_1| \ge 1$, $2^M \cdot k \le rs.\mathrm{prod} \le 2^{58}$, exact power-of-two width when $rs.\mathrm{prod} = 2^B$, and an explicit initial-segment characterization of active extra bits on $F_1$ for $k \le 4$.
4. **Triangular locally-guess surjectivity** (critical refinement discovered during adversarial self-audit of `s6`): In the $K = 3$ zero-hidden-gate regime (`c.size = 3`), define a gate $\ell \in \mathrm{Fin}\ 3$ to be **locally mixed** (`isLocallyMixed p isObs ℓ`) iff at least one of its direct line inputs `(p.lines ℓ).wires a` is `.input x` with `isObs x`. Every non-locally-mixed gate $\ell$ satisfies an acyclic triangular equation
   $$w_{j_\ell} \oplus \bigoplus_{\ell' \in P_\ell} w_{j_{\ell'}} = \varphi_\ell(\mathrm{witness}\ w)$$
   with $P_\ell \subseteq \{\ell' < \ell\}$ ($|P_\ell| \le 1$). Solving for $w_{j_0}, w_{j_1}, w_{j_2}$ in increasing order of $\ell$ proves surjectivity of $\mathrm{Fin}\ rs.\mathrm{prod} \to (J_{\mathrm{dir}} \to \mathrm{Bool}) \times (L_{\mathrm{lg}} \to \mathrm{Bool})$, forcing
   $$2^{M + n_{\mathrm{lg}}} \le rs.\mathrm{prod} \le 2^{58}.$$
   In particular, for $M = 56, K = 3$: $n_{\mathrm{lg}} \le 2$ always (at least 1 locally-mixed gate), and if $k \in \{1, 2, 3\}$ then $rs.\mathrm{prod} < 2^{58}$ (else $k = 4$), forcing $n_{\mathrm{lg}} \le 1$ (at least 2 locally-mixed gates).
5. **Small-circuit Boolean obstructions**: Close all single-output (`J_obs` and $M = 58$), two-output ($M = 57, K = 2$), and three-output ($K = 3$) regimes against `DecObsProps obs`.

## 2. Closed Glue Proof (`s1` + `s7`) Given `s2`–`s6`

### Step A: Simulation (`s1`)
Assume `h : DecorationSeedTheorem 1 1 3 (2 ^ 58)`. Unfolding `DecorationSeedTheorem` and `HaveToGuessXTimes`, we obtain $N \le 2^{58}$ and $R : \mathrm{GuessInversion}\ (\mathrm{decorationObs}\ 1\ 1)\ (\mathrm{Fin}\ N)$ with `CircuitDecoder u64 u64 3 N R.reconstruct`. Applying `circuitDecoder_bitVec_iff` and `concreteUFast_gf2Fast` gives `rs : List Nat`, `hrs : rs.prod = N`, and `c : Gf2Circuit (64 + digitWidth rs) 64` with `hc_size : c.size ≤ 3` such that
$$\forall o\ g,\ \mathrm{BitVec.ofFnLE}\ (c.\mathrm{eval}\ \mathrm{gf2Interp}\ (\mathrm{inputWires}\ rs\ o\ g)) = R.\mathrm{reconstruct}\ o\ (g.\mathrm{cast}\ hrs).$$
Define:
- `obs := decorationObs 1 1`, with `hobs : DecObsProps obs := decObsProps_1_1`,
- `D := digitWidth rs`,
- `witness (w : u64) : Fin rs.prod := (R.witness w).cast hrs.symm`,
- `env (w : u64) : Fin (64 + D) → Bool := inputWires rs (obs w) (witness w)`,
- `isObs (x : Fin (64 + D)) : Prop := x.val < 64`.

For every `w : u64` and `j : Fin 64`, `R.complete w` and `BitVec.getLsbD_ofFnLE` yield:
$$c.\mathrm{program.trace}\ \mathrm{gf2Interp}\ (\mathrm{env}\ w)\ (c.\mathrm{outputs}\ j) = w.\mathrm{getLsbD}\ j.\mathrm{val}.$$
For every `x : Fin (64 + D)`:
- if `x.val < 64`, `x = Fin.castAdd D ⟨x.val, hx⟩`, so `env w x = (obs w).getLsbD x.val` (`inputWires_castAdd`);
- if `¬ x.val < 64`, `x = Fin.natAdd 64 ⟨x.val - 64, _⟩`, so `env w x = digitBits rs (witness w) ⟨x.val - 64, _⟩` (`inputWires_natAdd`).

### Step B: Output Injectivity and 4-Way Partition
1. **Injectivity of `c.outputs`**: If `c.outputs j₁ = c.outputs j₂` with `j₁ ≠ j₂`, evaluating the reconstruction equation at `w := BitVec.twoPow 64 j₁.val` yields `true = false`, contradiction.
2. **Partition of `Finset.univ : Finset (Fin 64)`** (using `classical`):
   - `J_obs := Finset.univ.filter fun j => ∀ x ∈ c.program.wireSupport (c.outputs j), isObs x`
   - `J_dir := Finset.univ.filter fun j => ∃ d : Fin D, c.outputs j = .input (Fin.natAdd 64 d)`
   - `J_pgate := Finset.univ.filter fun j => (∃ ℓ, c.outputs j = .gate ℓ) ∧ (∀ x ∈ c.program.wireSupport (c.outputs j), ¬ isObs x) ∧ (∃ x ∈ c.program.wireSupport (c.outputs j), ¬ isObs x)`
     (Wait: note if `c.outputs j = .gate ℓ` and `wireSupport` is empty, `∀ x ∈ ∅, isObs x` holds vacuously, so `j ∈ J_obs`! Hence for `j ∉ J_obs`, `∃ x ∈ wireSupport, ¬ isObs x` holds automatically!)
   - `J_mixed := Finset.univ.filter fun j => (∃ ℓ, c.outputs j = .gate ℓ) ∧ (∃ x ∈ c.program.wireSupport (c.outputs j), ¬ isObs x) ∧ (∃ x ∈ c.program.wireSupport (c.outputs j), isObs x)`
   - Set `J_gate := J_pgate ∪ J_mixed` and `J_guess := J_dir ∪ J_pgate`.
   Check partition:
   - Pairwise disjoint:
     - `J_obs ∩ J_dir = ∅` since for `j ∈ J_dir`, `wireSupport (.input (Fin.natAdd 64 d)) = {Fin.natAdd 64 d}` and `¬ isObs (Fin.natAdd 64 d)`.
     - `J_obs ∩ J_pgate = ∅` and `J_obs ∩ J_mixed = ∅` since both have `∃ x ∈ wireSupport, ¬ isObs x`.
     - `J_dir ∩ J_pgate = ∅` and `J_dir ∩ J_mixed = ∅` since `.input _ ≠ .gate _`.
     - `J_pgate ∩ J_mixed = ∅` since `J_pgate` has `∀ x, ¬ isObs x` while `J_mixed` has `∃ x, isObs x`.
   - Exhaustive (`J_obs ∪ J_dir ∪ J_pgate ∪ J_mixed = univ`):
     - Case `c.outputs j = .input x`: if `x.val < 64` then `wireSupport = {x}` gives `j ∈ J_obs`; else `x = Fin.natAdd 64 ⟨x.val - 64, _⟩` gives `j ∈ J_dir`.
     - Case `c.outputs j = .gate ℓ`: if `∀ x ∈ wireSupport, isObs x` then `j ∈ J_obs`; else `∃ x ∈ wireSupport, ¬ isObs x`, and by LEM either `∀ x ∈ wireSupport, ¬ isObs x` (`j ∈ J_pgate`) or `∃ x ∈ wireSupport, isObs x` (`j ∈ J_mixed`).
   Thus `J_obs.card + J_dir.card + J_pgate.card + J_mixed.card = 64`, and setting `M := J_dir.card`, `K := J_gate.card = J_pgate.card + J_mixed.card`, we have `J_obs.card + M + K = 64`.
3. **Bounds on `K` and `S_dir`**:
   - Each `j ∈ J_gate` has a unique `ℓ : Fin c.size` with `c.outputs j = .gate ℓ`. By injectivity of `c.outputs`, this map `J_gate → Fin c.size` is injective, so `K ≤ c.size ≤ 3`.
   - Each `j ∈ J_dir` has a unique `d_of j : Fin D` with `c.outputs j = .input (Fin.natAdd 64 (d_of j))`, and `digitBits rs (witness w) (d_of j) = w.getLsbD j.val` for all `w`. By injectivity of `c.outputs`, `d_of` is injective on `J_dir`, so its image `S_dir : Finset (Fin D)` satisfies `S_dir.card = M`, and conversely every `d ∈ S_dir` corresponds to a unique `m ∈ J_dir` with `∀ w, digitBits rs (witness w) d = w.getLsbD m.val`.

### Step C: Obs-Pure Bound (`J_obs ⊆ {0..4}`)
For any `j ∈ J_obs`: every `x ∈ c.program.wireSupport (c.outputs j)` has `isObs x`, so `env w x = (obs w).getLsbD x.val`. If `5 ≤ j.val`, then `no_three_gate_single_bit_match` (`s4`) immediately gives `False`. Hence `j.val < 5`, so `J_obs ⊆ Finset.univ.filter (fun j : Fin 64 => j.val < 5)` and `J_obs.card ≤ 5`.

### Step D: Pure-Guess Surjectivity (`|J_guess| ≤ 58`) and Fiber Structure (`s3`)
1. For every `j ∈ J_guess`, every `x ∈ c.program.wireSupport (c.outputs j)` satisfies `¬ isObs x`, so `inputWires rs (obs w) g x = inputWires rs 0 g x`. By `Program.trace_congr`, `c.eval gf2Interp (inputWires rs 0 (witness w)) j = w.getLsbD j.val`.
2. Define `f_guess : Fin rs.prod → (J_guess → Bool)` by `g ↦ fun j => c.eval gf2Interp (inputWires rs 0 g) j.1`. Given any `α : J_guess → Bool`, take `w := BitVec.ofFnLE fun b => if hb : b ∈ J_guess then α ⟨b, hb⟩ else false`; then `f_guess (witness w) = α`. Thus `f_guess` is surjective.
3. By `Fintype.card_le_of_surjective`: `2 ^ J_guess.card ≤ rs.prod ≤ 2 ^ 58`, so `M + J_pgate.card = J_guess.card ≤ 58` and `M ≤ 58`.
4. Similarly, `π_{S_dir} : Fin rs.prod → (S_dir → Bool)` is surjective: given `v : S_dir → Bool`, take `w := BitVec.ofFnLE fun b => if hb : b ∈ J_dir then v ⟨d_of b hb, _⟩ else false`; then `π_{S_dir} (witness w) = v`.
5. Applying `mixedRadix_allOnes_fiber_structure` (`s3`) to `(rs, S_dir)` yields `F₁ := allOnesFiber rs S_dir`, `k := F₁.card` with:
   - `1 ≤ k`, `2 ^ M * k ≤ rs.prod ≤ 2 ^ 58`,
   - exactness `rs.prod = 2 ^ 58 → D = 58 ∧ k = 2 ^ (58 - M)`,
   - initial-segment extra-bit characterization for `k = 1, 2, 3, 4`.

### Step E: Arithmetic Case Split (`M ∈ {56, 57, 58}`)
From `J_obs.card + M + K = 64`, `J_obs.card ≤ 5`, `M ≤ 58`, `K ≤ 3`, we get `M = 58`, `M = 57` (`(|J_obs|, K) ∈ {(5, 2), (4, 3)}`), or `M = 56` (`(|J_obs|, K) = (5, 3)`):

1. **Case `M = 58`**:
   - `2 ^ 58 ≤ 2 ^ 58 * k ≤ rs.prod ≤ 2 ^ 58` forces `rs.prod = 2 ^ 58`, so by `s3(b)` `D = 58`, hence `S_dir = Finset.univ` (`∀ d : Fin D, d ∈ S_dir`).
   - Since `J_obs ⊆ {0..4}` and `|{5..63}| = 59 > 58 = M`, there exists `jStar ∈ J_gate` with `5 ≤ jStar.val`.
   - Every `x : Fin (64 + D)` is either obs (`x < 64`), or `Fin.natAdd 64 d` (`d ∈ S_dir`), corresponding to `m ∈ J_dir` (`m ≠ jStar`); if `m.val < 5`, `hobs.low5` rewrites `w.getLsbD m.val = (obs w).getLsbD m.val`; if `5 ≤ m.val`, it is a high world wire `≠ jStar`.
   - Apply `s4` (`no_three_gate_single_bit_match`) → `False`.

2. **Case `M = 57, |J_obs| = 5, K = 2`**:
   - `J_obs = {0..4}`, so `∀ j ∈ J_dir ∪ J_gate, 5 ≤ j.val`.
   - `J_gate` has card 2, giving `j₁ ≠ j₂` with `5 ≤ j₁.val, 5 ≤ j₂.val` and `ℓ₁ ≠ ℓ₂ : Fin c.size` reconstructing `j₁, j₂`.
   - `2 ^ 57 * k ≤ 2 ^ 58` and `1 ≤ k` give `k = 1` or `k = 2`.
   - If `k = 1`: `rs.prod < 2 ^ 58` (else `s3(b)` gives `k = 2`), so `J_pgate.card = 0`, hence `j₁ ∈ J_mixed` (has an obs wire in `wireSupport`). On every `seedTop r`, all bits `≥ 5` are `true`, so `witness (seedTop r) ∈ F₁`, hence every `d ∉ S_dir` evaluates to `false` on `seedTop r` (`s3(c)`). Apply `s5(a)` → `False`.
   - If `k = 2`: `rs.prod = 2 ^ 58`, so `D = 58` (`s3(b)`), leaving a unique `d₁ ∉ S_dir`. Setting `e w := digitBits rs (witness w) d₁`, apply `s5(b)` → `False`.

3. **Case `M = 57, |J_obs| = 4, K = 3`**:
   - `3 = K ≤ c.size ≤ 3` gives `hc3 : c.size = 3`. Casting `c.program` along `hc3` gives `p : Program gf2Sig (64 + D) 3` and injective `j : Fin 3 → Fin 64` with `hrec` and `hguess`.
   - `J_obs ⊂ {0..4}` of card 4 leaves a unique `bStar : Fin 5` outside `J_obs`, so every `m ∈ J_dir ∪ J_gate` has `5 ≤ m.val ∨ m.val = bStar.val`.
   - `k ∈ {1, 2}`:
     - If `k = 1`: `rs.prod < 2 ^ 58`, so `J_pgate.card = 0` (`∀ ℓ, ∃ x ∈ p.wireSupport (.gate ℓ), isObs x`).
       - If `∃ ℓ', (j ℓ').val = bStar.val`: then `bStar ∉ J_dir`, so `J_dir ⊆ {5..63}`, hence `witness (seedTop r) ∈ F₁` for all `r`, and every extra wire is `false` on `seedTop r`. Apply `s6(a1)` Subcase A → `False`.
       - If `∀ ℓ', (j ℓ').val ≠ bStar.val`: then `bStar ∈ J_dir` (say `d_bStar ∈ S_dir`). On `seedTop r` with `(seedTop r).getLsbD bStar.val = true`, `witness (seedTop r) ∈ F₁`, so every extra wire is `false` on that subcube. Moreover, if every `x ∈ p.wireSupport (.gate 0)` were either `¬ isObs x` or `env w x = (obs w).getLsbD bStar.val = digitBits rs (witness w) d_bStar`, then by `Program.trace_congr`, `w.getLsbD (j 0).val` would depend only on `witness w`, giving a surjection `Fin rs.prod → (insert (j 0) J_dir → Bool)` and `2 ^ 58 ≤ rs.prod`, contradicting `rs.prod < 2 ^ 58`! Hence `∃ x ∈ p.wireSupport (.gate 0), isObs x ∧ ∃ a, a.val ≠ bStar.val ∧ ∀ w, env w x = (obs w).getLsbD a.val`. Apply `s6(a1)` Subcase B → `False`.
     - If `k = 2`: `rs.prod = 2 ^ 58`, `D = 58`, unique `d₁ ∉ S_dir`. Apply `s6(a2)` → `False`.

4. **Case `M = 56, |J_obs| = 5, K = 3`**:
   - `c.size = 3`, `J_obs = {0..4}`, `∀ m ∈ J_dir ∪ J_gate, 5 ≤ m.val`, injective `j : Fin 3 → Fin 64` with `hrec` and `hguess`.
   - **Triangular locally-guess surjectivity**: Let `L_lg := Finset.univ.filter fun ℓ : Fin 3 => ¬ isLocallyMixed p isObs ℓ`. For each `ℓ ∈ L_lg`:
     - `(p.lines ℓ).op ≠ .const b` (else `w_{j ℓ}` constant);
     - if `.and`: neither wire can be `.gate ℓ'` (contradicted by `twoPow 64 (j ℓ)` since `j ℓ' ≠ j ℓ`), nor `.input x` with `isObs x` (by `ℓ ∈ L_lg`), so both are `.input (Fin.natAdd 64 d)`, giving `w_{j ℓ} = φ_ℓ (witness w)` (`opt_ℓ = none`);
     - if `.xor`: each wire is `.input (Fin.natAdd 64 d)` or `.gate ℓ'` (`ℓ' < ℓ`); they cannot both be `.gate` (contradicted by `twoPow 64 (j ℓ)`), so either `w_{j ℓ} = φ_ℓ (witness w)` (`opt_ℓ = none`) or `w_{j ℓ} ^^ w_{j ℓ'} = φ_ℓ (witness w)` (`opt_ℓ = some ℓ'` with `ℓ' < ℓ`).
     Solving for `w_{j 0}, w_{j 1}, w_{j 2}` in increasing order yields a surjection `Fin rs.prod → (J_dir → Bool) × (L_lg → Bool)`, hence `2 ^ (56 + L_lg.card) ≤ rs.prod ≤ 2 ^ 58`.
     Thus `L_lg.card ≤ 2` (so `∃ ℓ₁, isLocallyMixed p isObs ℓ₁`), and whenever `rs.prod < 2 ^ 58`, `L_lg.card ≤ 1` (so `∃ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ ∧ isLocallyMixed p isObs ℓ₁ ∧ isLocallyMixed p isObs ℓ₂`).
   - Since `2 ^ 56 * k ≤ rs.prod ≤ 2 ^ 58` and `1 ≤ k`, we have `k ∈ {1, 2, 3, 4}`, and `witness (seedTop r) ∈ F₁` for all `r : Fin 32`.
     - If `k ∈ {1, 2, 3}`: `rs.prod < 2 ^ 58` (else `s3(b)` gives `k = 4`), so `∃ ℓ₁ ≠ ℓ₂` both locally mixed. By `s3(c)` we supply `e₁, e₂ : u64 → Bool` with `¬(e₁ ∧ e₂)` on `seedTop` (setting unused ones to `fun _ => false`) and all remaining extra wires `false` on `seedTop`. Apply `s6(b123)` → `False`.
     - If `k = 4`: `rs.prod = 2 ^ 58`, so `D = 58` (`s3(b)`), `(univ \ S_dir).card = 2`, giving `d₁ ≠ d₂` covering all extra wires (zero dead bits!), and `∃ ℓ₁` locally mixed. Apply `s6(b4)` → `False`.

## 3. 4-Point Semantic Self-Audit of All 5 Subgoals
1. **Boundary & Counterexample**:
   - Caught a genuine counterexample to the blueprint's `s6(b2)/(b3)` using `wireSupport`-based `n_pg`: Gate 0 `w_61 = o_0 ⊕ e_1`, Gate 1 `w_62 = (.gate 0) ⊕ e_d`, Gate 2 `w_63 = w_5 ⊕ e_2` had `n_pg = 1 ≤ 1` yet satisfied all hypotheses of `s6(b3)`! Fixed by upgrading `n_pg` to `isLocallyMixed` (`n_lg`) via triangular surjectivity in `s7` — verified zero counterexamples remain.
   - Caught a subtle point in `s5(a)`: if `ℓ_2` reads `ℓ_1` which is mixed, pick the *earliest* mixed gate `ℓ_mix ∈ {ℓ₁, ℓ₂}` so replacing `ℓ_other` preserves an obs wire; also noted 3-obs XOR `o_a ⊕ o_b ⊕ o_c` is closed by `no_small_affine64`. Statement of `s5` is 100% sound.
   - Checked `rs = []`, `0 ∈ rs`, `1 ∈ rs`, `g = 0`, `n = 0`, `wireSupport = ∅`, repeated obs/world indices across `s3`, `s4`, `s5`, `s6`.
2. **Hypothesis Completeness**: Every distinctness (`j₁ ≠ j₂`, `ℓ₁ ≠ ℓ₂`, `Function.Injective j`, `m ≠ jStar`), range (`5 ≤ j.val`, `g ≤ 3`), and surjectivity hypothesis is explicit in the Lean signatures. Avoided `Classical` / `Decidable` pollution in `s6` by stating `n_lg ≤ 1` as `∃ ℓ₁ ≠ ℓ₂, isLocallyMixed ...` and `n_lg ≤ 2` as `∃ ℓ₁, isLocallyMixed ...`.
3. **Anti-Tautology & Genuine Progress**: 5 mutually independent subgoals separating cryptographic certification (`s2`), mixed-radix combinatorics (`s3`), single-output (`s4`), two-output (`s5`), and three-output (`s6`) small-circuit elimination. No subgoal restates the target; every subgoal is cited in `-- [START_PROOF]`.
4. **Strict Typing**: No `Nat` division/subtraction hazards in any statement (`B - S.card` in `s3(b)` has `S.card ≤ B` forced by `2 ^ S.card ≤ rs.prod = 2 ^ B`).
