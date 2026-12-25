# Blueprint: circuitInverts_basic
Revision: 1

## 1. Statement

Let `obs : u64 → u64`, `rs : List ℕ`, and `c : Gf2Circuit (64 + digitWidth rs) 64` be a GF(2)
circuit with `64 + D` inputs (`D := digitWidth rs`; inputs `0..63` are the observation bits,
inputs `64..63+D` are the digit bits of the guess) and 64 outputs. Assume

`hinv : CircuitInverts obs rs c`, i.e. `∀ w : u64, ∃ g : Fin rs.prod,
BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w`.

Prove the conjunction

1. `Function.Injective c.outputs` (no two output positions share a wire);
2. `∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty` (no output wire is constant
   syntactically);
3. `2 ^ (S_guess c).card ≤ rs.prod`, where `S_guess c` is the set of output positions whose wire's
   support contains no index `< 64` and at least one index `≥ 64`.

No deviation from the formal signature.

Calibration. This is a textbook-level exercise: three independent pigeonhole / "a function that
reads only these inputs cannot distinguish those situations" facts. Comparable to an easy lemma in
Mathlib's `Fintype` cardinality API plus one use of `Program.trace_congr`. It splits naturally into
three separable claims (one per conjunct) sharing one 3-line preprocessing step; the capacity
conjunct is the largest (~30 Lean lines), the other two are ~10 lines each.

## 2. Strategy

First convert `hinv` into a bitwise statement (OUT): for every `w` there is `g` with
`c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k` for all `k : Fin 64`. Then:
(1) *injectivity* — feeding `w = twoPow 64 k₁` makes output `k₁` read `true` and any other output
read `false`, so two positions with the same wire are equal; (2) *nonempty support* — an output
with empty support computes the same value on every input (`Program.trace_congr`, vacuous
hypothesis), but it must read `false` at `w = 0` and `true` at `w = allOnes`; (3) *capacity* — an
output in `S_guess` reads only guess inputs, so its value is a function `Ψ g k` of the guess alone
(again `trace_congr`, the guess digits of `inputWires` do not depend on the observation);
the map `g ↦ (k ↦ Ψ g k) : Fin rs.prod → (S_guess c → Bool)` is surjective because every pattern on
`S_guess` is realised by some `w`, and `Fintype.card_le_of_surjective` gives
`2 ^ |S_guess| ≤ rs.prod`. This is the parent blueprint's step `[s2]`
(`nodes/obsOnly_gate_bounds/scratch/blueprint.md`), confirmed and expanded to bedrock.

Shape: three independent `[LEMMA]` children (one per conjunct), each taking the bitwise form (OUT)
as hypothesis `hout`, so they share no dependency and are dispatched in parallel; the parent derives
(OUT) inline (s1) and assembles (s5). The capacity child s4 carries the most work and is tagged
`[CRUX]`, though the overall difficulty is low and roughly distributed.

No external literature is used (web search for the counting step returned only generic
pigeonhole/circuit-counting material, e.g. https://ar5iv.arxiv.org/html/0912.3730, which is
background only).

## 3. Proof

Notation. `x(w,g) := inputWires rs (obs w) g : Fin (64 + digitWidth rs) → Bool`.
Definitional fact (checked by `rfl` in `scratch/probe.lean`):
`c.eval I x k = c.program.trace I x (c.outputs k)` — call this (EV).

The common hypothesis of the three children (written once here, copied verbatim into each):

```lean
(hout : ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
  c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val)
```

1. [s1] [ELEM] From `hinv` derive `hout` (the bitwise form above).

   *Proof.* Fix `w`; obtain `⟨g, hg⟩ := hinv w` with
   `hg : BitVec.ofFnLE (c.eval gf2Interp (x(w,g))) = w`. Use this `g`. Fix `k : Fin 64`.
   Apply `congrArg (fun v : u64 => v.getLsbD k.val)` to `hg`:
   `(BitVec.ofFnLE (c.eval gf2Interp x(w,g))).getLsbD k.val = w.getLsbD k.val`.
   Rewrite the left side by `BitVec.getLsbD_ofFnLE`:
   `(if h : k.val < 64 then c.eval gf2Interp x(w,g) ⟨k.val, h⟩ else false)`; the condition holds by
   `k.isLt`, so it is `c.eval gf2Interp x(w,g) ⟨k.val, k.isLt⟩ = c.eval gf2Interp x(w,g) k`
   (`Fin.eta`). In Lean: `simpa [BitVec.getLsbD_ofFnLE, k.isLt] using hbit`, or
   `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte, Fin.eta] at hbit; exact hbit`
   (this exact `simp only` set is already used in the ancestor sketch for `hsurj`).

2. [s2] [LEMMA] circuitOutputs_injective_of_bits : a 64-output circuit that reproduces every word bitwise (for some guess) has injective outputs.

   ```lean
   theorem circuitOutputs_injective_of_bits (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64)
       (hout : ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
         c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val) :
       Function.Injective c.outputs
   ```

   *Proof sketch (complete).* Let `k₁ k₂ : Fin 64` with `heq : c.outputs k₁ = c.outputs k₂`.
   Put `w := BitVec.twoPow 64 k₁.val` and obtain `⟨g, hg⟩ := hout w`.
   - `hg k₁ : c.eval gf2Interp x k₁ = (twoPow 64 k₁).getLsbD k₁ =
     (decide (k₁.val < 64) && decide (k₁.val = k₁.val)) = true` (`BitVec.getLsbD_twoPow`,
     `k₁.isLt`, `simp`).
   - `hg k₂ : c.eval gf2Interp x k₂ = (decide (k₁.val < 64) && decide (k₁.val = k₂.val))
     = decide (k₁.val = k₂.val)`.
   - By (EV) and `heq`: `c.eval gf2Interp x k₁ = c.program.trace gf2Interp x (c.outputs k₁)
     = c.program.trace gf2Interp x (c.outputs k₂) = c.eval gf2Interp x k₂`
     (`show … ; rw [heq]`, or `simp only [Cslib.Circuits.Circuit.eval, Function.comp_apply, heq]`).
   Chaining: `true = decide (k₁.val = k₂.val)`, so `k₁.val = k₂.val` (`decide_eq_true_iff` /
   `simp` at the hypothesis), and `Fin.ext` closes `k₁ = k₂`.

3. [s3] [LEMMA] circuitOutputs_support_nonempty_of_bits : in such a circuit every output wire has nonempty syntactic support.

   ```lean
   theorem circuitOutputs_support_nonempty_of_bits (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64)
       (hout : ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
         c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val) :
       ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty
   ```

   *Proof sketch (complete).* Fix `k`; by contradiction assume `¬ Nonempty`, i.e.
   `hemp : c.program.wireSupport (c.outputs k) = ∅` (`Finset.not_nonempty_iff_eq_empty`).
   Obtain `⟨g₀, h₀⟩ := hout 0#64` and `⟨g₁, h₁⟩ := hout (BitVec.allOnes 64)`.
   - `h₀ k : c.eval gf2Interp x(0#64, g₀) k = (0#64).getLsbD k = false` (`BitVec.getLsbD_zero`).
   - `h₁ k : c.eval gf2Interp x(allOnes, g₁) k = (allOnes 64).getLsbD k = decide (k.val < 64)
     = true` (`BitVec.getLsbD_allOnes`, `k.isLt`).
   - `Program.trace_congr c.program gf2Interp x(0#64,g₀) x(allOnes,g₁) (c.outputs k) H` with
     `H : ∀ input ∈ wireSupport (c.outputs k), … ` proved vacuously: `rw [hemp]` turns membership
     into `input ∈ ∅`, closed by `Finset.notMem_empty` (or `simp [hemp]`). So the two traces agree,
     hence by (EV) the two `c.eval … k` agree.
   Chaining: `false = true`, contradiction (`Bool.false_ne_true`, or `simp_all`/`cases`).

4. [s4] [LEMMA] [CRUX] guessOutputs_capacity_of_bits : in such a circuit, the outputs that read only guess inputs can carry at most `log₂ rs.prod` bits: `2 ^ |S_guess| ≤ rs.prod`.

   ```lean
   theorem guessOutputs_capacity_of_bits (obs : u64 → u64) (rs : List ℕ)
       (c : Gf2Circuit (64 + digitWidth rs) 64)
       (hout : ∀ w : u64, ∃ g : Fin rs.prod, ∀ k : Fin 64,
         c.eval gf2Interp (inputWires rs (obs w) g) k = w.getLsbD k.val) :
       2 ^ (S_guess c).card ≤ rs.prod
   ```

   *Proof sketch (complete).* Write `S := S_guess c`, `D := digitWidth rs`.

   (a) **Guess digits do not depend on the observation.** For `o o' : u64`, `g : Fin rs.prod`,
   `i : Fin (64 + D)` with `64 ≤ i.val`: `inputWires rs o g i = inputWires rs o' g i`.
   Proof: let `j : Fin D := ⟨i.val - 64, by omega⟩` (uses `i.isLt : i.val < 64 + D`). Then
   `i = Fin.natAdd 64 j` (`Fin.ext`; `(Fin.natAdd 64 j).val = 64 + (i.val - 64) = i.val` by
   `Fin.natAdd_mk`/`simp` and `omega`). Rewrite both sides with `inputWires_natAdd`:
   both equal `digitBits rs g j`. (Alternative: `obtain ⟨iv, hiv⟩ := i`, unfold `inputWires`
   (it is `@[expose]`) and use `append_val_ge` on both sides.) Note: no unfolding of
   `RawBits.toBits` is needed.

   (b) **Outputs in `S` read only guess digits.** For `k ∈ S`, `Finset.mem_filter` gives
   `¬ wireUsesObs c (c.outputs k)`, i.e. `¬ ∃ i ∈ wireSupport (c.outputs k), i.val < 64`; so every
   `i ∈ wireSupport (c.outputs k)` has `64 ≤ i.val` (`push_neg`/`not_lt`). Hence by
   `Program.trace_congr` with (a), for all `w`, `g`:
   `c.program.trace gf2Interp (x(w,g)) (c.outputs k) =
    c.program.trace gf2Interp (inputWires rs (0#64) g) (c.outputs k)`, i.e. by (EV)
   `(⋆) c.eval gf2Interp x(w,g) k = c.eval gf2Interp (inputWires rs (0#64) g) k`.
   (`obs w` plays the role of `o`, `0#64` of `o'`.)

   (c) **Surjectivity.** Define
   `Ψ : Fin rs.prod → (↥S → Bool)`, `Ψ g := fun k => c.eval gf2Interp (inputWires rs (0#64) g) k.val`.
   Claim `Function.Surjective Ψ`. Given `f : ↥S → Bool`, put
   `w := BitVec.ofFnLE (fun k : Fin 64 => if h : k ∈ S then f ⟨k, h⟩ else false)`
   and obtain `⟨g, hg⟩ := hout w`. Show `Ψ g = f` by `funext ⟨k, hk⟩`:
   `Ψ g ⟨k,hk⟩ = c.eval gf2Interp (inputWires rs 0#64 g) k`
   `= c.eval gf2Interp x(w,g) k` (by (⋆), symmetric, using `hk`)
   `= w.getLsbD k.val` (`hg k`)
   `= if h : k ∈ S then f ⟨k,h⟩ else false` (`BitVec.getLsbD_ofFnLE`, `k.isLt`, `Fin.eta`)
   `= f ⟨k, hk⟩` (`dif_pos hk` / `simp [hk]`).

   (d) **Counting.** `Fintype.card_le_of_surjective Ψ hsurj :
   Fintype.card (↥S → Bool) ≤ Fintype.card (Fin rs.prod)`. Rewrite
   `Fintype.card (↥S → Bool) = Fintype.card Bool ^ Fintype.card ↥S = 2 ^ S.card`
   (`Fintype.card_fun`, `Fintype.card_bool`, `Fintype.card_coe`) and
   `Fintype.card (Fin rs.prod) = rs.prod` (`Fintype.card_fin`). Done. (`simpa using` the
   inequality should also work, since all four are simp lemmas.)

   Degenerate cases are automatic: if `rs.prod = 0`, `hout 0` already produces `g : Fin 0`
   (absurd), and the argument above never needs a case split; if `S = ∅` the bound is `1 ≤ rs.prod`,
   which still follows from the surjection (there is one function `∅ → Bool`, and its preimage
   is a `g`).

5. [s5] [ELEM] Assemble: `exact ⟨circuitOutputs_injective_of_bits obs rs c hout,
   circuitOutputs_support_nonempty_of_bits obs rs c hout, guessOutputs_capacity_of_bits obs rs c hout⟩`
   with `hout` from s1.

## 4. Supporting Evidence & Positive Test Cases

**4.1 Statement elaboration and names** (`scratch/probe.lean`, `lean_verifier_tool_bin`, valid, no
errors): all three child statements and the s1 bitwise form elaborate against `import
Minecraft.Slop`; (EV) `c.eval gf2Interp x k = c.program.trace gf2Interp x (c.outputs k)` is
accepted by `rfl`. Confirmed shapes:
- `Program.trace_congr (program) (interpretation) (left right) (wire) :
  (∀ input ∈ program.wireSupport wire, left input = right input) → trace … left wire = trace … right wire`
- `Program.wireSupport_input : wireSupport (.input i) = {i}`; `Program.trace_input`
- `BitVec.getLsbD_ofFnLE f i : (ofFnLE f).getLsbD i = if h : i < n then f ⟨i,h⟩ else false`
- `BitVec.getLsbD_twoPow i j : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`
- `BitVec.getLsbD_allOnes : (allOnes v).getLsbD i = decide (i < v)`; `BitVec.getLsbD_zero`
- `Fintype.card_le_of_surjective f : Surjective f → card β ≤ card α`; `Fintype.card_fun`
  (needs `DecidableEq α`, available for a Finset subtype of `Fin 64`), `Fintype.card_bool`,
  `Fintype.card_coe`, `Fintype.card_fin`
- `inputWires_natAdd rs o g j : inputWires rs o g (Fin.natAdd w j) = digitBits rs g j`;
  `append_val_ge`; `Fin.natAdd_mk`; `Fin.ext`; `Finset.not_nonempty_iff_eq_empty`;
  `Bool.false_ne_true`; `Finset.mem_filter`.

**4.2 Toy-scale brute force** (`scratch/toy_check.py`, exit 0, "ALL ASSERTIONS PASSED"). Same model
with word width `n` in place of 64, `inputWires` = `n` obs bits ++ `digitBits rs g` (implemented
exactly as `Unranker.lean`: most significant radix first, each digit little-endian), gates
`const 0/1`, `xor`, `and` over earlier wires, all output assignments. For every inverting
(circuit, outputs) pair it asserts the three conjuncts.

| n | rs | obs | gates | (circuit, outputs) checked | inverting | max \|S_guess\| | N = prod |
|---|---|---|---|---:|---:|---:|---:|
| 3 | [8] | identity | ≤1 | 15308 | 2010 | 3 | 8 |
| 3 | [8] | zero | ≤1 | 15308 | 378 | 3 | 8 |
| 3 | [3,3] | zero | ≤1 | 30039 | 0 | 0 | 9 |
| 3 | [5] | random | ≤1 | 15308 | 4 | 2 | 5 |
| 3 | [2,4] | perm | ≤1 | 15308 | 378 | 3 | 8 |
| 3 | [2,2] | w xor 5 | ≤1 | 7037 | 88 | 2 | 4 |
| 3 | [16] | zero | ≤1 | 30039 | 1920 | 3 | 16 |
| 2 | [4] | perm | ≤2 | 25910 | 2694 | 2 | 4 |
| 2 | [2,2] | zero | ≤2 | 25910 | 2558 | 2 | 4 |
| 2 | [3] | identity | ≤2 | 25910 | 5561 | 1 | 3 |

Tight cases appear (`[8]`, `|S_guess| = 3`, `2^3 = 8`; `[5]`, `2^2 = 4 ≤ 5`; `[3]`, `2^1 ≤ 3` but
`2^2 > 3`, and indeed max is 1), confirming the inequality is the right one and is not off by one.

**4.3 Hand instances.** s2 at `k₁ = 3, k₂ = 7`: `twoPow 64 3` has bit 3 = 1 and bit 7 = 0, so outputs 3
and 7 cannot be the same wire. s3: `0#64` bit k = 0, `allOnes 64` bit k = 1 for all `k < 64`. s4 with
`rs = [2^58]`: `digitWidth = 58`, and the bound reads `|S_guess| ≤ 58`, exactly what the parent's
`hS58` uses.

**4.4 Why each child is massively easier than the target (audit 1B).** The target is the
conjunction of three unrelated facts; each child proves exactly one of them from the already
bit-sliced hypothesis, with a fixed witness (`twoPow`, `0`/`allOnes`, or `ofFnLE` of a pattern) and
at most one `trace_congr`. s2 and s3 are ~10-line proofs; s4 is the only one with a construction
(surjection + `Fintype` cardinality), ~30 lines. None needs `DecObsProps`, gate structure or
induction.

## 5. Adversarial Refutation & Falsification Attempts

1. **`rs = []`.** `rs.prod = 1`, `digitWidth = 0`, no guess inputs; every support index is `< 64`,
   so `S_guess = ∅` and the bound is `1 ≤ 1`. In (a) the hypothesis `64 ≤ i.val < 64 + 0` is
   impossible, so (a) is vacuous. No issue.
2. **`rs` containing `0`.** `rs.prod = 0`; `hout` (hence `hinv`) is then unsatisfiable (it produces
   `g : Fin 0`), so all three children are vacuous; the proofs obtain `g` from `hout` and need no
   special handling.
3. **Radices equal to 1.** `Nat.clog 2 1 = 0`, the digit contributes no bits; nothing in the proof
   depends on widths. Covered by the `[3,3]`/`[5]` non-power-of-two runs too.
4. **Repeated outputs that are semantically but not syntactically equal.** Injectivity is about
   wires (syntactic), and the proof shows the *values* differ at `twoPow`, which is stronger.
5. **Output wire is a gate `const b` vs. a gate with empty support such as `xor(κ,κ)`.** s3 only uses
   that the support is empty, never the op, so both are excluded uniformly.
6. **Output whose support mixes obs and guess indices.** Not in `S_guess`, so it is not part of the
   surjection codomain; s4 restricts to the subtype `↥S` and never claims anything about it.
7. **Off-by-one in `twoPow`/`getLsbD_ofFnLE`.** `getLsbD_twoPow` needs `decide (k₁ < 64)`, true by
   `k₁.isLt`; `getLsbD_ofFnLE` at index `k.val < 64` takes the `dite` true branch. Checked shapes in
   4.1.
8. **Could the counting step need `rs.prod` instead of `Fintype.card (Fin rs.prod)`?**
   `Fintype.card_fin` rewrites it; confirmed in 4.1.
9. **Could `inputWires` at an index `≥ 64` depend on `obs w` through `RawBits.toBits`?** No:
   `inputWires = Fin.append (obs bits) (digitBits rs g)`, and the right block is exactly
   `digitBits rs g` (`inputWires_natAdd`). The proof never unfolds `RawBits.toBits`, which avoids
   any `module`/`@[expose]` visibility problem with the `RawBits (BitVec n) n` instance.

No counterexample found; the toy brute force (4.2) found no violation among 15,591 inverting
(circuit, outputs) pairs.

## 6. Freshness & Anti-Recycling Audit

- First planning pass (0 proof attempts, 0 decomposition attempts, no §6 retired subgoals, no §9
  subtree, no own `findings.md`).
- The three children are new names (`circuitOutputs_injective_of_bits`,
  `circuitOutputs_support_nonempty_of_bits`, `guessOutputs_capacity_of_bits`); none appears in
  `get_accessible_nodes`, none restates the target (each is one conjunct, under the weaker bitwise
  hypothesis), none recycles a failed subgoal.
- No step cites an unproved node. The related in-progress peers (`wire_class_facts`,
  `output_class_card_bounds`) are about syntactic class bookkeeping and do not overlap.
- No §10 lemma is relevant (they concern `digitBits` and `ConcreteUFast`), so none is cited.

## 7. Open Risks

- **s1/s4 `getLsbD_ofFnLE` rewriting**: the `dite` must reduce; use
  `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte]` (already used successfully in the
  ancestor sketch) — if a `⟨k.val, _⟩` vs `k` mismatch remains, close with `Fin.eta` or `rfl`.
- **s4 `Fintype.card_fun`** requires `DecidableEq ↥S`; `Fin 64` has decidable equality and the
  subtype inherits it, so instance search succeeds. If the elaborated `Fintype (↥S → Bool)` instance
  differs from the one in `card_fun`, use `simp only [Fintype.card_fun, Fintype.card_bool,
  Fintype.card_coe, Fintype.card_fin] at h` (simp handles instance defeq) or `Fintype.card_congr`.
- **s4 (a) `Fin.natAdd` arithmetic**: `(Fin.natAdd 64 ⟨i.val - 64, _⟩).val = 64 + (i.val - 64)`;
  `omega` with `64 ≤ i.val` closes it.
- What would falsify the plan: a circuit inverting `obs` with `2^|S_guess| > rs.prod`. 4.2's brute
  force and the pigeonhole argument rule this out.
