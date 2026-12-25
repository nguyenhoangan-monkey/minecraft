# Blueprint: regime_card56_impossible
Revision: 1

## 1. Statement

Formal target (verbatim from the briefing, §2):
```lean
theorem regime_card56_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hcard56 : (S_guess c).card = 56) : False
```
All definitions (`boolBin`, `seed64`, `DecObsProps11`, `trueBits`, `wireUsesObs`,
`wireUsesGuess`, `G_*`, `S_*`, `CircuitInverts`) are the ones in the
`[START_DEFINITIONS]` block of
`nodes/decoration_seed_1_1_3_2pow58_impossible/proof_scaffold.lean`.

Plain mathematics. Write `D = digitWidth rs`. The circuit `c` has at most 3 gates over the inputs
`o_0..o_63` (the bits of `obs w`) and `d_0..d_{D-1}` (the mixed-radix digit bits of a guess
`g : Fin rs.prod`). For every seed `w` some guess `g` makes `c` output `w`. Suppose 56 outputs read
only guess inputs, every obs-only output is one of bits `0..4`, and at most 3 outputs are mixed.
Then `rs.prod ≤ 2^58` gives a contradiction. Of `DecObsProps11` only `pair_pattern_lo` and
`pair_pattern_hi` are used. `hne` is not needed.

Calibration. This is easier than the `(1,0)` lemma `mixed_allThree_impossible` in
`Minecraft/Decoration/Example_1_0.lean` (lines 3545-3595). That lemma does the same shape forcing
for gates 0 and 1 against the `+1` capacity bound. Here we need one more gate (gate 2), the `+2`
capacity bound, and one pigeonhole count. In difficulty it is a medium contest combinatorics
argument wrapped in heavy but routine circuit bookkeeping. It splits into **four independent
pieces**:
1. cardinality forcing of the circuit shape (syntactic);
2. the semantics of one mixed gate (syntactic plus evaluation);
3. one reusable "extra guess wire" step, used three times (semantic, over abstract functions);
4. the final capacity count (mixed-radix bound plus pigeonhole).

Each piece is a few-dozen-line lemma. The top-level assembly is glue.

## 2. Strategy

Cardinality forces a rigid shape: `S_obs = {0..4}`, three mixed gates, and each gate is the output
of a distinct high bit `a, b, e ≥ 5`. The 56 guess-only outputs are distinct digit wires
`J` (`|J| = 56`), with digit = `w_k`.

A single **extra-wire step lemma** handles each gate. Call a wire *known* if its value is
`s(w) ⊕ [o_i(w)]`, where `s` vanishes on the lower seeds `0..31`, vanishes at `2^t`, and is
constant on the upper seeds `allOnes ^^^ r`. Two known wires can never AND or XOR to `w_t`. This
uses only `pair_pattern_lo/hi`. So the gate must read a fresh digit `α ∉ K`, and that digit equals
`w_t ⊕ (obs bit or earlier gate output)`.

Applying the step to gates 0, 1 and 2 gives three fresh digits `α0, α1, α2` outside `J`, so
`D ≥ 59`. Two cases remain:
- **Some `α1` or `α2` contains an obs bit.** An upper seed on which the relevant obs bits vanish
  sets 58 digits to `1`. That is impossible by `hsupp`, since `58 < 59 ≤ D` and
  `rs.prod ≤ 2^58`.
- **No obs bit (`α1 = w_b ⊕ w_a`, `α2 = w_e ⊕ w_{a|b}`).** The 58 pure-seed digits
  `(J, α1, α2)` surject onto `Bool^58`. So `Fin rs.prod` (size `≤ 2^58`) maps onto them
  bijectively. But the two lower seeds where `o_{i0}` differs share all 58 coordinates and differ
  at `α0`. Contradiction.

The difficulty is spread over children s3 (step lemma) and s4 (count). No single crux.
Adapted, not imported, from `Minecraft/Decoration/Example_1_0.lean` (`gate0_extra_wire`,
`gate1_extra_wire`, `mixed_allThree_impossible`, `gf2_gate_cases`, `mix_outputs_onto_gates`,
`guessInIndices_card_eq`) and from the parent blueprint step [s7].

## 3. Proof

Notation used throughout:
- `o_i(w) := (obs w).getLsbD i`, `w_k := w.getLsbD k`.
- Lower seeds: `ℓ_r := BitVec.ofNat 64 r` (`r < 32`). Upper seeds: `υ_r := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r`.

**Seed facts (SF)** for `5 ≤ k < 64`, each proved by `BitVec.getLsbD_ofNat`,
`Nat.testBit_lt_two_pow` (`r < 32 ≤ 2^k`), `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes` and
`BitVec.getLsbD_twoPow`:
- `(ℓ_r)_k = false`;
- `(υ_r)_k = true`;
- `(2^t)_k = decide (t = k)` (`BitVec.twoPow 64 t`, `t < 64`).

The children re-derive SF locally; they are `[ELEM]`.

**Partner index.** For `i : Fin 64` let `i' := if i.val = 0 then 1 else 0`, so `i' ≠ i`. This
index feeds `pair_pattern_lo/hi i i' _ _` whenever only one obs bit's pattern matters.

---

1. [s1] [LEMMA] card56_structure : for any `D` and `c : Gf2Circuit (64 + D) 64` with
`c.size ≤ 3`, `Function.Injective c.outputs`,
`(S_obs c).card + (S_guess c).card + (S_mix c).card = 64`, `(S_mix c).card ≤ (G_mix c).card`,
`S_obs c ⊆ {0,1,2,3,4}` and `(S_guess c).card = 56`, the following all hold:
`c.size = 3`; `G_mix c = Finset.univ`; `S_obs c = {0,1,2,3,4}`;
`∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = Wire.gate r`; and
`∃ J : Finset (Fin D)` with `J.card = 56`,
`(∀ j ∈ J, ∃ k ∈ S_guess c, c.outputs k = Wire.input (Fin.natAdd 64 j))` and
`(∀ k ∈ S_guess c, ∃ j ∈ J, c.outputs k = Wire.input (Fin.natAdd 64 j))`.

   Lean statement for the scaffold:
   ```lean
   lemma card56_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hsize : c.size ≤ 3) (hinj : Function.Injective c.outputs)
       (hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64)
       (hmixle : (S_mix c).card ≤ (G_mix c).card)
       (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
       (hcard56 : (S_guess c).card = 56) :
       c.size = 3 ∧ G_mix c = Finset.univ ∧ S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)) ∧
       (∀ r : Fin c.size, ∃ k ∈ S_mix c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
       ∃ J : Finset (Fin D), J.card = 56 ∧
         (∀ j ∈ J, ∃ k ∈ S_guess c, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
         (∀ k ∈ S_guess c, ∃ j ∈ J, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))
   ```
   **Proof sketch (complete).**
   - *Counting.* `|S_obs| ≤ |{0..4}| = 5` (`Finset.card_le_card hobsSub`; the card is `5` by
     `decide`). `|G_mix| ≤ Fintype.card (Fin c.size) = c.size ≤ 3` (`Finset.card_le_univ`). With
     `hsum`, `hcard56` and `hmixle`, `omega` gives `|S_obs| = 5`, `|S_mix| = 3`, `|G_mix| = 3` and
     `c.size = 3`.
   - *`S_obs` and `G_mix`.* `S_obs = {0..4}` is `(Finset.eq_of_subset_of_card_le hobsSub (by omega))`.
     `G_mix = univ` is `Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)`.
   - *Every gate is a mixed output.* A mixed output is a gate: if `c.outputs k = .input ι` then
     `wireSupport = {ι}` (`Program.wireSupport_input`). So `wireUsesObs ↔ ι < 64` and
     `wireUsesGuess ↔ 64 ≤ ι`, which cannot both hold. Hence `T := (S_mix c).image c.outputs` is
     contained in `Gs := univ.image Wire.gate`. Here `|T| = 3` (`hinj`,
     `Finset.card_image_of_injective`) and `|Gs| = c.size = 3` (`Wire.gate` is injective). So
     `T = Gs` (`Finset.eq_of_subset_of_card_le`), and every `gate r` lies in `T`. This is exactly
     `mix_outputs_onto_gates` in `Example_1_0.lean` (lines 2218-2240); copy it.
   - *Guess-only outputs are digit wires.* Let `k ∈ S_guess`, so `¬wireUsesObs (outputs k)` and
     `wireUsesGuess (outputs k)`. If `outputs k = .gate r`, then `r ∈ G_mix = univ` gives
     `wireUsesObs (.gate r)`, a contradiction. So `outputs k = .input ι` with `64 ≤ ι`, i.e.
     `ι = Fin.natAdd 64 ⟨ι - 64, _⟩` (proved by `Fin.ext` and `omega`; see `S_guess_output_shape`,
     lines 2002-2016).
   - *`J`.* Set `J := univ.filter (fun j => ∃ k ∈ S_guess c, c.outputs k = .input (Fin.natAdd 64 j))`.
     The first membership property holds by definition. The second holds by the previous bullet.
     For `|J| = |S_guess| = 56`, use `Finset.card_bij` with `k ↦ (choice of j for k)`:
     - it maps into `J` by definition;
     - it is injective, because equal `j` give equal output wires, then equal `k` by `hinj`;
     - it is surjective, because for `j ∈ J` the witnessing `k` maps to `j`, since
       `Fin.natAdd 64` and `Wire.input` are injective.

     This is `guessInIndices_card_eq` (lines 2157-2176) with `G_guess = ∅` replaced by the
     previous bullet.

   **Simplification evidence.** No semantics, no `obs`, no `rs`: pure finset cardinality on
   output classes. Every ingredient has a compiled template in `Example_1_0.lean`. It is
   independent of s2-s4.

2. [s2] [LEMMA] mixed_gate_semantics : a mixed gate `r` of an inverting circuit, all of whose gates are outputs via `out`, computes `w_{out r} = boolBin isXor (f w) (f' w)`, where each argument is an obs bit, an earlier gate's output bit, or a digit, and at least one argument is an obs bit or an earlier gate.

   Lean statement for the scaffold:
   ```lean
   lemma mixed_gate_semantics {obs : u64 → u64} {rs : List ℕ}
       {c : Gf2Circuit (64 + digitWidth rs) 64}
       (G : u64 → Fin rs.prod)
       (hG : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (G w))) = w)
       (out : Fin c.size → Fin 64)
       (hout : ∀ r : Fin c.size, c.outputs (out r) = Cslib.Circuits.Wire.gate r)
       (r : Fin c.size) (hr : r ∈ G_mix c) :
       ∃ (isXor : Bool) (f f' : u64 → Bool),
         (∀ w : u64, w.getLsbD (out r).val = boolBin isXor (f w) (f' w)) ∧
         ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
           (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) ∨
           (∃ j : Fin (digitWidth rs), ∀ w : u64, f w = digitBits rs (G w) j)) ∧
         ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
           (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val) ∨
           (∃ j : Fin (digitWidth rs), ∀ w : u64, f' w = digitBits rs (G w) j)) ∧
         (((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
             (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val)) ∨
          ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
             (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val)))
   ```
   **Proof sketch (complete).**
   - *Syntactic gate decomposition.* Copy from `Example_1_0.lean`:
     - `program_wire_gate_lt` (2286-2321): induction on the program; line `r` reads only
       `gate q` with `q < r`.
     - `program_trace_gate` and `program_wireSupport_gate` (2323-2333): both via
       `Program.lines_eval`, once at `gf2Interp` and once at `supportInterpretation`.
     - `gf2_gate_cases` and `gf2_gate_nonempty_cases` (2335-2388): case on the line's op. A
       `const b` has arity 0, so its support is `∅`. That contradicts `wireUsesObs (.gate r)`
       from `hr` (`mem_G_mix`). For `xor`/`and` take `isXor := true/false`, `v := wires 0` and
       `v' := wires 1`. Then `trace x (.gate r) = boolBin isXor (trace x v) (trace x v')` and
       `wireSupport (.gate r) = wireSupport v ∪ wireSupport v'`.
     - `wireUsesObs_union_iff` (1934-1945): `wireUsesObs (.gate r) → wireUsesObs v ∨ wireUsesObs v'`.
   - *Semantics of a wire `u ∈ {v, v'}` under `x_w := inputWires rs (obs w) (G w)`.*
     Put `f w := c.program.trace gf2Interp x_w v`, and `f'` likewise for `v'`. Case on `u`:
     - `u = .input ι` with `ι < 64`. Then `ι = Fin.castAdd _ ⟨ι, _⟩`, and
       `trace = (obs w).getLsbD ι` (`Program.trace_input`, `inputWires_castAdd`; `RawBits.toBits`
       on `u64` is `id`, so `rfl`). First disjunct.
     - `u = .input ι` with `64 ≤ ι`. Then `ι = Fin.natAdd 64 j`, and
       `trace = digitBits rs (G w) j` (`inputWires_natAdd`). Third disjunct. Moreover
       `¬wireUsesObs c u`, since the support is `{ι}` with `64 ≤ ι`.
     - `u = .gate q`. Then `q < r` by the topological bullet, and
       `trace x_w (.gate q) = trace x_w (c.outputs (out q))` (by `hout q`)
       `= (c.eval gf2Interp x_w) (out q)` (`Circuit.eval` unfolds to `trace ∘ outputs`)
       `= w.getLsbD (out q)`. The last equality applies `congrArg (·.getLsbD (out q))` to `hG w`,
       then `BitVec.getLsbD_ofFnLE` with `(out q).isLt`; this is `InvWitness.tr_output`, lines
       1822-1828. Second disjunct.
   - *Obs-use clause.* Some `u ∈ {v, v'}` has `wireUsesObs c u`. By the case split it is not a
     guess input, so it is an obs input (first disjunct) or a gate `q < r` (second disjunct).

   **Simplification evidence.** One gate and one evaluation. No cardinality, no `DecObsProps11`,
   no mixed-radix facts. Fully templated by `Example_1_0.lean` (`gate1_mixed_decomp`,
   lines 2705-2737, already does this for `r = 1`).

3. [s3] [LEMMA] gate_step_extra_wire : if `w_t` (`t ≥ 5`) equals `boolBin isXor (f w) (f' w)`, where each argument is an obs bit, an earlier output bit `w_g` (`g ∈ Gs`, `g ≥ 5`, `g ≠ t`) or a digit `U · j`, at least one argument is an obs bit or earlier output, and every digit in `K` is "known", then some digit `α ∉ K` satisfies `U α = w_t ⊕ o_i` or `U α = w_t ⊕ w_g` with `g ∈ Gs`.

   Lean statement for the scaffold:
   ```lean
   lemma gate_step_extra_wire {obs : u64 → u64} (hobs : DecObsProps11 obs) {D : ℕ}
       (U : u64 → Fin D → Bool) (K : Finset (Fin D)) (Gs : Finset (Fin 64)) (t : Fin 64)
       (ht : 5 ≤ t.val) (hGs : ∀ g ∈ Gs, 5 ≤ g.val ∧ g ≠ t)
       (hK : ∀ j ∈ K, ∃ s : u64 → Bool,
         (∀ r : Fin 32, s (BitVec.ofNat 64 r.val) = false) ∧
         s (BitVec.twoPow 64 t.val) = false ∧
         (∃ ε : Bool, ∀ r : Fin 32,
           s (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val) = ε) ∧
         ((∀ w : u64, U w j = s w) ∨
           ∃ i : Fin 64, ∀ w : u64, U w j = (s w ^^ (obs w).getLsbD i.val)))
       (isXor : Bool) (f f' : u64 → Bool)
       (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
         (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val) ∨
         (∃ j : Fin D, ∀ w : u64, f w = U w j))
       (hf' : (∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
         (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val) ∨
         (∃ j : Fin D, ∀ w : u64, f' w = U w j))
       (hobsUse : ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
           (∃ g ∈ Gs, ∀ w : u64, f w = w.getLsbD g.val)) ∨
         ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
           (∃ g ∈ Gs, ∀ w : u64, f' w = w.getLsbD g.val)))
       (hval : ∀ w : u64, w.getLsbD t.val = boolBin isXor (f w) (f' w)) :
       ∃ α : Fin D, α ∉ K ∧
         ((∃ i : Fin 64, ∀ w : u64, U w α = (w.getLsbD t.val ^^ (obs w).getLsbD i.val)) ∨
          (∃ g ∈ Gs, ∀ w : u64, U w α = (w.getLsbD t.val ^^ w.getLsbD g.val)))
   ```
   **Proof sketch (complete).** Call `h : u64 → Bool` **known** if
   `∃ s, (lower: ∀ r<32, s ℓ_r = false) ∧ (s (2^t) = false) ∧ (upper: ∃ ε, ∀ r<32, s υ_r = ε) ∧
   (h = s ∨ ∃ i, h = s ⊕ o_i)` (pointwise).
   - (K1) `o_i` is known: `s = 0`, `ε = false`.
   - (K2) For `g ∈ Gs`, `w ↦ w_g` is known: `s = w_g`, without the obs part. It is lower-zero by
     SF (`g ≥ 5`), zero at `2^t` because `g ≠ t`, and upper-constant with `ε = true`.
   - (K3) `U · j` with `j ∈ K` is known, by `hK`.

   **(UX) Unified exclusion.** If `f, f'` are both known, then `hval` is false. Write
   `f = s ⊕ λ` and `f' = s' ⊕ λ'` with `λ, λ' ∈ {0, o_i}`.
   - `isXor = false` (AND). If `λ = 0`, evaluate at `w = 2^t`. There `w_t = true`
     (`getLsbD_twoPow`) but `f(2^t) = s(2^t) = false`, so the AND is `false`. If `λ = o_i`, let
     `ε` be the upper constant of `s`. `pair_pattern_hi i i' ε ε` gives `r < 32` with
     `o_i(υ_r) = ε`. Then `f(υ_r) = ε ⊕ ε = false`, while `(υ_r)_t = true` by SF.
   - `isXor = true` (XOR). On `ℓ_r` (`r < 32`) we have `w_t = false` and `s = s' = false`, so
     `λ(ℓ_r) = λ'(ℓ_r)` for all `r < 32`. Subcases:
     - (i) `λ = λ' = 0`: at `2^t`, `true = s(2^t) ⊕ s'(2^t) = false`.
     - (ii) exactly one is `o_i`: `o_i(ℓ_r) = false` for every `r < 32`, contradicting
       `pair_pattern_lo i i' true true`.
     - (iii) `λ = o_i`, `λ' = o_{i''}`, `i ≠ i''`: `pair_pattern_lo i i'' true false` gives an
       `r` with `o_i ≠ o_{i''}`. Contradiction.
     - (iv) `i = i''`: `λ ⊕ λ' = 0` everywhere, so (i) applies at `2^t`.

   **Main argument.** By `hobsUse`, possibly after swapping `f, f'` (`boolBin` is commutative:
   `cases isXor <;> simp [boolBin, Bool.and_comm, Bool.xor_comm]`), `f'` is `o_i` or `w_g` with
   `g ∈ Gs`. So `f'` is known by K1/K2. Case on `hf`:
   - `f = o_i` or `f = w_g`: known. UX gives a contradiction.
   - `f = U · j` with `j ∈ K`: known by K3. UX gives a contradiction.
   - `f = U · α` with `α ∉ K` (free):
     - If `isXor = false`, then `w_t = U α ∧ f'`.
       - If `f' = o_i`: `pair_pattern_hi i i' false false` gives `r` with `o_i(υ_r) = false`.
         Then the AND is `false`, but `(υ_r)_t = true`. Contradiction.
       - If `f' = w_g`: at `2^t`, `w_g = false` (`g ≠ t`) but `w_t = true`. Contradiction.
     - If `isXor = true`, then `w_t = U α ⊕ f'`, so `U α = w_t ⊕ f'` (Bool algebra:
       `a = b ^^ c → b = a ^^ c`, cf. `bool_xor_eq_left` in `Example_1_0.lean` line 54). Return
       `α`, with the first disjunct if `f' = o_i` and the second if `f' = w_g`.

   **Simplification evidence.** No circuit and no mixed radix at all: a statement about Boolean
   functions on `u64` using only two `DecObsProps11` fields. It is the common core of the
   `(1,0)` lemmas `gate0_extra_wire` and `gate1_extra_wire`, generalised to any finite list of
   earlier outputs. The toy-model check (§4.2) found 0 counterexamples to UX in 12,800 instances.

4. [s4] [LEMMA] card56_final_count : given 56 digit wires `J` copying the 56 bits of `Sg` (all `≥ 5`), three further distinct digits `α0 = w_a ⊕ o_{i0}`, `α1 ∈ {w_b ⊕ o_{i1}, w_b ⊕ w_a}` and `α2 ∈ {w_e ⊕ o_{i2}, w_e ⊕ w_a, w_e ⊕ w_b}` (distinct high `a, b, e ∉ Sg`), the bounds `rs.prod ≤ 2^58` and `hsupp` give `False`.

   Lean statement for the scaffold:
   ```lean
   lemma card56_final_count {obs : u64 → u64} (hobs : DecObsProps11 obs) {rs : List ℕ}
       (hprod : rs.prod ≤ 2 ^ 58)
       (hsupp : ∀ g : Fin rs.prod,
         2 ^ (trueBits rs g).card ≤ rs.prod ∧
         ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
       (G : u64 → Fin rs.prod) (Sg : Finset (Fin 64)) (hSgcard : Sg.card = 56)
       (hSg5 : ∀ k ∈ Sg, 5 ≤ k.val)
       (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 56)
       (hJ : ∀ j ∈ J, ∃ k ∈ Sg, ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val)
       (hcov : ∀ k ∈ Sg, ∃ j : Fin (digitWidth rs), ∀ w : u64,
         digitBits rs (G w) j = w.getLsbD k.val)
       (a b e : Fin 64) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (he : 5 ≤ e.val)
       (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (haS : a ∉ Sg) (hbS : b ∉ Sg) (heS : e ∉ Sg)
       (α0 α1 α2 : Fin (digitWidth rs)) (hα0 : α0 ∉ J) (hα1 : α1 ∉ insert α0 J)
       (hα2 : α2 ∉ insert α1 (insert α0 J)) (i0 : Fin 64)
       (h0 : ∀ w : u64, digitBits rs (G w) α0 = (w.getLsbD a.val ^^ (obs w).getLsbD i0.val))
       (h1 : (∃ i1 : Fin 64, ∀ w : u64,
           digitBits rs (G w) α1 = (w.getLsbD b.val ^^ (obs w).getLsbD i1.val)) ∨
         (∀ w : u64, digitBits rs (G w) α1 = (w.getLsbD b.val ^^ w.getLsbD a.val)))
       (h2 : (∃ i2 : Fin 64, ∀ w : u64,
           digitBits rs (G w) α2 = (w.getLsbD e.val ^^ (obs w).getLsbD i2.val)) ∨
         (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD a.val)) ∨
         (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD b.val))) :
       False
   ```
   **Proof sketch (complete).** Write `d_j(w) := digitBits rs (G w) j`.
   - *Width.* `J₃ := insert α2 (insert α1 (insert α0 J))` has card `56 + 3 = 59`
     (`Finset.card_insert_of_notMem` three times with `hα0, hα1, hα2`). `Finset.card_le_univ`
     with `Fintype.card_fin` then gives `59 ≤ digitWidth rs`.
   - *Forcing lemma (F).* Suppose `γ ∉ J` and `β ∉ insert γ J` (so `β ∉ J` and `β ≠ γ`), and
     some seed `w` has `d_j(w) = true` for all `j ∈ J`, `d_β(w) = true` and `d_γ(w) = true`.
     Then `False`.
     Proof: `T := insert β (insert γ J)` has card 58 and `T ⊆ trueBits rs (G w)` (`Finset.mem_filter`).
     So `58 ≤ n := (trueBits rs (G w)).card`.
     - `hsupp.1`: `2^n ≤ rs.prod ≤ 2^58`, so `n ≤ 58` (`Nat.pow_le_pow_iff_right`), hence `n = 58`.
     - `n = 58 < 59 ≤ digitWidth rs`, so `hsupp.2` gives `2^58 < rs.prod ≤ 2^58`. Contradiction.
   - *All of `J` is true on upper seeds.* For `j ∈ J`, `hJ` gives `k ∈ Sg` with `d_j = w_k`.
     Since `k ≥ 5`, SF gives `d_j(υ_r) = true` for all `r < 32`.
   - **Case A** (`h1` first disjunct, `d_{α1} = w_b ⊕ o_{i1}`). Get `r < 32` with
     `o_{i0}(υ_r) = o_{i1}(υ_r) = false`:
     - if `i0 ≠ i1`, use `pair_pattern_hi i0 i1 false false`;
     - if `i0 = i1`, use `pair_pattern_hi i0 i0' false false`.

     Then `d_{α0}(υ_r) = true ⊕ false = true` and `d_{α1}(υ_r) = true`. Apply (F) with
     `β = α1`, `γ = α0`: `α0 ∉ J`, `α1 ∉ insert α0 J`.
   - **Case B** (`h2` first disjunct, `d_{α2} = w_e ⊕ o_{i2}`). Same argument with `(α0, α2)`, using
     `α2 ∉ insert α0 J`, which follows from `hα2`.
   - **Case C** (`d_{α1} = w_b ⊕ w_a` and `d_{α2} = w_e ⊕ w_x`, `x ∈ {a, b}`).
     - *The map.* Define `P : Fin rs.prod → ({k // k ∈ Sg} → Bool) × Bool × Bool` by
       `P g := (fun k => digitBits rs g (j_k), digitBits rs g α1, digitBits rs g α2)`, where
       `j_k := (hcov k k.2).choose`.
     - *Cardinality.* `Fintype.card` of the codomain is `2^56 * 2 * 2 = 2^58` (`Fintype.card_prod`,
       `Fintype.card_fun`, `Fintype.card_bool`, `Fintype.card_coe`, `hSgcard`).
     - *Surjectivity.* Given `(y, e1, e2)`, put `e2' := e2` if `x = a`, and `e2' := e1 ^^ e2` if
       `x = b`. Let
       `w := BitVec.ofFnLE (fun k : Fin 64 => if hk : k ∈ Sg then y ⟨k, hk⟩ else if k = b then e1 else if k = e then e2' else false)`.
       By `BitVec.getLsbD_ofFnLE`:
       - `w_k = y k` for `k ∈ Sg`;
       - `w_a = false`, since `a ∉ Sg`, `a ≠ b` and `a ≠ e`;
       - `w_b = e1`;
       - `w_e = e2'`, using `e ∉ Sg` and `e ≠ b`.

       Hence `P (G w) = (y, e1 ^^ false, e2' ^^ w_x) = (y, e1, e2)`. For `x = b` the last
       coordinate is `(e1 ^^ e2) ^^ e1 = e2`. So `P` is surjective.
     - *Injectivity.* `Fintype.card_le_of_surjective` gives `2^58 ≤ rs.prod`. With `hprod` the
       cards are equal (`Fintype.card_fin`). Then `Fintype.bijective_iff_surjective_and_card`
       shows `P` is injective.
     - *Collision.* `pair_pattern_lo i0 i0' true true` gives `r₁ < 32` with `o_{i0}(ℓ_{r₁}) = true`.
       `pair_pattern_lo i0 i0' false false` gives `r₀ < 32` with `o_{i0}(ℓ_{r₀}) = false`. On any
       lower seed all bits `≥ 5` vanish (SF). So `P(G ℓ_{r₀}) = P(G ℓ_{r₁}) = (0, false, false)`:
       the `Sg`-coordinates are `w_k = false`, `α1` is `false ⊕ false` and `α2` is `false ⊕ false`.
       Injectivity gives `G ℓ_{r₀} = G ℓ_{r₁}`, so `d_{α0}` agrees on the two seeds. But
       `d_{α0}(ℓ_{r}) = false ⊕ o_{i0}(ℓ_r)` takes the values `false` and `true` there.
       Contradiction.
   - *Case split.* `rcases h1` and `rcases h2` give the four combinations. Any combination with
     `h1`'s first disjunct is Case A. Any with `h2`'s first disjunct is Case B. The rest are Case C,
     with `x = a` or `x = b`.

   **Simplification evidence.** No circuit at all: a finite counting statement about one guess map
   `G` and four digit formulas. It uses only `hsupp`, `hprod` and `pair_pattern_lo/hi`.
   Mixed-radix sanity (§4.3) confirms the `+2` forcing on 117 small fibres with 0 violations.
   `[3, 5, 2^54]` (product `15·2^54 < 2^58`, width `2+3+54 = 59`) shows `D ≥ 59` with
   `rs.prod ≤ 2^58` really occurs, so the strict half of `hsupp` is essential.

5. [s5] [ELEM] Assemble: obtain the shape from s1 and the semantics from s2, apply s3 to gates 0, 1 and 2, then close with s4.

   Full argument (glue only; every step is a direct application):
   1. **Shape.** `obtain ⟨hsz, hGmix, hSobs, hgates, J, hJcard, hJS, hSJ⟩ := card56_structure c hsize hinj hsum hmixle hobsSub hcard56`.
   2. **Inverting guess.** `G w := (hinv w).choose`, `hG w := (hinv w).choose_spec`. Put
      `tr w v := c.program.trace gf2Interp (inputWires rs (obs w) (G w)) v`. Then:
      - (T1) `tr w (c.outputs k) = w.getLsbD k` (from `hG w` via `BitVec.getLsbD_ofFnLE`, exactly as
        `InvWitness.tr_output`);
      - (T2) `tr w (.input (Fin.natAdd 64 j)) = digitBits rs (G w) j` (`Program.trace_input`,
        `inputWires_natAdd`).
   3. **Gate outputs.** `out r := (hgates r).choose`, so `hout r : c.outputs (out r) = .gate r`
      and `out r ∈ S_mix c`.
      - `out` is injective: `out r = out r'` gives `.gate r = .gate r'` via `hout`, so `r = r'`
        (`Wire.gate.inj`).
      - `5 ≤ (out r).val`. If `out r ∈ {0..4} = S_obs c`, then `S_obs` forces
        `¬wireUsesGuess (outputs (out r))`, while `S_mix` forces `wireUsesGuess`. So
        `out r ∉ {0,1,2,3,4}`, and `simp [Finset.mem_insert]` plus `omega` gives `5 ≤ val`.
      - `out r ∉ S_guess c`, since `S_guess` needs `¬wireUsesObs` and `S_mix` needs `wireUsesObs`.
      - For every `k ∈ S_guess c`, `5 ≤ k.val`: `k ∉ S_obs c` (the `wireUsesGuess` clause
        conflicts), so `k ∉ {0..4}`.

      Using `hsz : c.size = 3`, put `r0 := ⟨0,_⟩`, `r1 := ⟨1,_⟩`, `r2 := ⟨2,_⟩ : Fin c.size` and
      `a := out r0`, `b := out r1`, `e := out r2`. These are pairwise distinct by injectivity of
      `out`, all `≥ 5` and all `∉ S_guess`. Every `r_i ∈ G_mix c` because `hGmix` makes it `univ`.
   4. **Digit facts.** Put `U w j := digitBits rs (G w) j`.
      - `hJsem : ∀ j ∈ J, ∃ k ∈ S_guess c, ∀ w, U w j = w_k`, from `hJS`, T1 and T2.
      - `hcov : ∀ k ∈ S_guess c, ∃ j, ∀ w, U w j = w_k`, from `hSJ`, T1 and T2.
   5. **Known-wire certificates** (the `hK` inputs of s3). Here `t ∈ {a, b, e}`, so `t ∉ S_guess`.
      - For `j ∈ J` with `U · j = w_k` (`k ∈ S_guess`, `k ≥ 5`, `k ≠ t`): take `s := (· .getLsbD k)`
        with the left disjunct. By SF it is lower-zero, zero at `2^t` (`k ≠ t`), and
        upper-constant with `ε = true`.
      - For `α0` (once known, `U α0 = w_a ⊕ o_{i0}`) and target `t ∈ {b, e}`: `s := (· .getLsbD a)`
        with the right disjunct `i0`; `a ≠ t`.
      - For `α1` and target `e`: if `U α1 = w_b ⊕ o_{i1}`, take `s := w_b` (right disjunct). If
        `U α1 = w_b ⊕ w_a`, take `s := w ↦ w_b ^^ w_a` (left disjunct). That `s` is
        `false ^^ false` on lower seeds and at `2^e`, and `true ^^ true = false` on upper seeds
        (`ε = false`).
   6. **Gate 0.** Apply s2 at `r0` to get `isXor₀, f₀, f₀'`. Apply s3 with `U`, `K := J`,
      `Gs := ∅`, `t := a`. The second disjunct of s2 is impossible because `q.val < 0`, so `hf`,
      `hf'` and `hobsUse` follow from s2's clauses. The result is `α0 ∉ J` with
      `U α0 = w_a ⊕ o_{i0}`; the `Gs` branch is empty.
   7. **Gate 1.** Apply s2 at `r1`, then s3 with `K := insert α0 J`, `Gs := {a}`, `t := b`
      (`hGs`: `a ≥ 5`, `a ≠ b`). An earlier gate `q` with `q.val < 1` is `q = r0` (`Fin.ext`,
      `omega`), so `f = w_a` and `a ∈ {a}`. The result is `α1 ∉ insert α0 J` with
      `U α1 = w_b ⊕ o_{i1}` or `U α1 = w_b ⊕ w_a` (from `g ∈ {a}`, so `g = a`).
   8. **Gate 2.** Apply s2 at `r2`, then s3 with `K := insert α1 (insert α0 J)`, `Gs := {a, b}`,
      `t := e`. An earlier `q` with `q.val < 2` is `r0` or `r1`, so its output is `a` or `b`. The
      result is `α2 ∉ K` with `U α2 = w_e ⊕ o_{i2}`, `w_e ⊕ w_a` or `w_e ⊕ w_b`.
   9. **Close.** Apply `card56_final_count hobs hprod hsupp G (S_guess c) hcard56 (k ≥ 5 facts) J
      hJcard hJsem hcov a b e …` with the distinctness and `∉ S_guess` facts and
      `α0, α1, α2` with their formulas. Reorder `h1` from `∃ g ∈ {a}, …` to the `∀ w, … ^^ w_a`
      form with `Finset.mem_singleton`. Reorder `h2` with `Finset.mem_insert`. This gives `False`.

## 4. Supporting Evidence & Positive Test Cases

### 4.1 Cardinality forcing (s1)
Hypotheses give `|S_obs| ≤ 5`, `|S_mix| ≤ |G_mix| ≤ c.size ≤ 3` and `|S_obs| + 56 + |S_mix| = 64`.

| `|S_obs|` | `|S_mix|` needed | feasible? |
|---|---|---|
| 5 | 3 | yes (forces `|G_mix| = c.size = 3`) |
| 4 | 4 | no (`4 > 3`) |
| ≤ 3 | ≥ 5 | no |

So `S_obs = {0..4}`, `|S_mix| = |G_mix| = c.size = 3` and `G_const = G_obs = G_guess = ∅`. The
mixed outputs biject onto the 3 gates.

### 4.2 Unified exclusion and free-AND, toy model (`scratch/toy_check.py`)
The toy model has 7-bit seeds, high bits `3..6` and 4 obs bits. `obs` is random, conditioned on
all four patterns appearing for every obs pair on both the lower seeds (high bits 0) and the
upper seeds (high bits 1). It was found after 9 tries.
- For each target high bit `t`, every known wire was formed: an XOR of a subset of the other high
  bits, optionally XOR one obs bit (`8 × 5 = 40` wires per `t`). Every ordered pair under AND and
  XOR was tested: **12,800 instances, 0 equal `w_t`**.
- Free-AND: every obs-using `f'` (obs bit or other high bit) has a seed with `f' = 0` and
  `w_t = 1`: **0 failures**.

### 4.3 Mixed-radix capacity (s4 forcing step), exact Lean `digitBits`
Python reimplementation of `digitBits` (head digit = `(g / tail.prod).testBit i` for
`i < clog 2 r`, tail on `g % tail.prod`) on `[3,5]`, `[3,3,3]`, `[5,5,5]`, `[3,5,7]`,
`[1,3,5,1]`, `[3,3,3,3]`, `[6,5]`, `[7,9]`, `[3,11]` and `[2,3,5]`:
- `hsupp` (both halves) holds for every `g`: **0 violations**.
- `+2` forcing (`prod ≤ 2^{M+2}`, `D ≥ M+3`, all of `J` true implies at most one outside bit
  true): **117 fibres checked, 0 violations**.
  - Example `[3,5,7]`: `prod = 105 ≤ 128 = 2^{5+2}`, `D = 2+3+3 = 8 = M+3`.

### 4.4 Arithmetic of the final count
- Case A/B: `|J ∪ {α0, α_x}| = 56 + 2 = 58`. `2^58 ≤ prod ≤ 2^58` forces `n = 58`. Then
  `58 < 59 ≤ D` forces `2^58 < prod`. Contradiction.
- Case C: `|({k // k ∈ Sg} → Bool) × Bool × Bool| = 2^56 · 2 · 2 = 2^58 ≥ prod`, so the
  surjective `P` is a bijection. Two lower seeds with `o_{i0} = 0` and `1` collide in `P` but not
  in `α0`.
- Surjectivity witness, worked instance with `x = b`. Take `y ≡ 0`, `e1 = 1`, `e2 = 0`. Then
  `w = 2^b + 2^e`, since `e2' = e1 ⊕ e2 = 1`. This gives `α1 = w_b ⊕ w_a = 1`,
  `α2 = w_e ⊕ w_b = 1 ⊕ 1 = 0 = e2`, and all `Sg` coordinates `0`. ✓

### 4.5 Pigeonhole sanity
2,000 random maps `P : Fin N → C` with `N ≤ |C|`: none was surjective without being injective.

## 5. Adversarial Refutation & Falsification Attempts

1. **Could `α1`/`α2` avoid obs bits and dodge the forcing?** Yes: `α1 = w_b ⊕ w_a` and
   `α2 = w_e ⊕ w_a` are both `0` on every upper seed, so (F) never fires. That is exactly why
   Case C uses the pigeonhole instead. Checked: the 58 pure-seed coordinates
   `(Sg, b⊕a, e⊕x)` are linearly independent seed functionals, because `a, b, e, Sg` are
   distinct, so the surjectivity construction is valid for both `x = a` and `x = b` (§4.4).
2. **`D ≤ 58`?** Impossible inside this regime: s3 gives three fresh digits outside `J`, so
   `D ≥ 59` is proved, not assumed. No `D ≤ 58` branch is needed.
3. **Large `D` with small product** (`rs = [3,5,2^54]`, `D = 59`, `prod < 2^58`). This is the
   case that defeats a naive `D ≤ 58` argument. It is handled by the strict half of `hsupp`
   (Cases A/B) and by the pigeonhole, which never mentions `D` (Case C).
4. **Low obs bits `i < 5`** (where `o_i = w_i`). The step lemma treats every `o_i` uniformly.
   `pair_pattern_lo/hi` hold for all `i ≠ j`, including low ones. All targets and all `S_guess`
   bits are `≥ 5` (s1/s5), so no low bit is ever a target.
5. **`i0 = i1` in Case A.** The partner index `i0'` handles it (`pair_pattern_hi i0 i0'`).
6. **Degenerate gates.**
   - A `const` gate cannot be mixed: its support is empty (s2).
   - A gate reading the same wire twice (`v = v'`) is covered: UX allows `f = f'`, and the
     free case only needs `f'` obs-using.
   - Two digits as arguments are excluded by the obs-use clause; such a gate is not mixed.
7. **Known class too wide?** If a known `s` could contain `w_t`, then `w_t = w_t ∧ w_t` would
   break UX. The requirement `s(2^t) = false` prevents this. Every concrete certificate in s5.5
   meets it, because `k, a, b ≠ t`.
8. **`hne` unused, `low5`/`lin_indep` unused.** Harmless: fewer hypotheses consumed.

No counterexample was found. The plan stands.

## 6. Freshness & Anti-Recycling Audit
- §5/§6 of the briefing: 0 prior attempts, 0 retired decompositions. Nothing is recycled.
- No step cites an unproved node. `mixed_radix_bounds` is proved but not needed; `hsupp` arrives
  as a hypothesis.
- The four children are new statements. Their names (`card56_structure`, `mixed_gate_semantics`,
  `gate_step_extra_wire`, `card56_final_count`) match no accessible node.
- Lemmas copied from `Example_1_0.lean` are compiled code in the repository, reused as templates.
  They are not graph nodes. **Formalizers should give copied helpers node-specific names or
  `private` names, to avoid clashes with siblings that copy the same helpers.**

## 7. Open Risks
- **s2 (dependent-type plumbing).** Turning `c.program.lines r` into `boolBin` needs the
  `Program.lines_eval` route from `Example_1_0.lean`. The template compiles, so the risk is
  porting effort, not mathematics. If a binder name differs (e.g. `Wire.Renaming.castSucc` vs
  `.apply`), follow the current Cslib source in `.lake/packages/cslib/Cslib/Computability/Circuit/Program.lean`.
- **s4 Case C (`Fintype` instance juggling).** The codomain `({k // k ∈ Sg} → Bool) × Bool × Bool`
  needs `DecidableEq {k // k ∈ Sg}` for `Fintype.card_fun`; this is automatic for `Fin 64`
  subtypes. If `Fintype.card_coe` misfires, use `Finset.card_attach`/`Fintype.card_subtype`.
- **s5 glue length.** About 100 lines of bookkeeping (seed facts SF, `out`, reshaping the `Gs`
  disjuncts). It is elementary. To keep the top-level proof readable, the formalizer may move SF
  into a local helper lemma.
- The extra seed fact `(2^t)_k = decide (t = k)` needs `t < 64` for `getLsbD_twoPow`; `t : Fin 64`
  supplies it.
