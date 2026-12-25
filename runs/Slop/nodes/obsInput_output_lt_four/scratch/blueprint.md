# Blueprint: obsInput_output_lt_four
Revision: 1

## 1. Statement

Fix `obs : u64 → u64` with `hobs : DecObsProps obs`, a radix list `rs`, and a GF(2) circuit
`c : Gf2Circuit (64 + digitWidth rs) 64` with `hinv : CircuitInverts obs rs c`, i.e. for every
`w : u64` there is `g : Fin rs.prod` with
`BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w`.
Suppose output `k` is wired directly to input `i` (`c.outputs k = Wire.input i`) and `i.val < 64`
(an observation bit, not a guess bit). Then `k.val < 4`.

No deviation from the formal signature.

Calibration. This is a one-wire, one-witness argument: the output bit `k` is literally the
observation bit `o_i(w) := (obs w).getLsbD i`, so `w_k = o_i(w)` for every `w`; one field of
`DecObsProps` gives a single `w` at which this fails whenever `k ≥ 4`. It is easier than a typical
textbook exercise; it is "one short lemma", and the plan has no children (all `[ELEM]`/`[CITE]`).

Deviation from the parent plan's sketch (parent step s3). The parent proposed two `lin_indep`
instances (`k ≥ 5` and `k = 4`, with `gf2Dot_xor`/`gf2Dot_unit` reproved locally). That is sound
but unnecessary: the field `hobs.not_zero_B0_16` handles every `k ≥ 4` uniformly with one witness
and no inner-product algebra at all. Same statement, simpler proof, nothing the parent depends on
changes.

## 2. Strategy

Specialise `hinv` to the 16 small words `w = BitVec.ofNat 64 r`, `r < 16`. For these, every bit at
position `≥ 4` is `false`. `hobs.not_zero_B0_16 ⟨i.val, hi⟩` gives some `r < 16` with
`(obs (BitVec.ofNat 64 r)).getLsbD i.val = true`. Since output `k` copies observation bit `i`, the
inverting guess for that `w` makes bit `k` of `w` equal to `true`, so `k` must be one of `0..3`.
No external source is used.

## 3. Proof

Notation: `x(w,g) := inputWires rs (obs w) g : Fin (64 + digitWidth rs) → Bool`.

1. [s1] [ELEM] Argue by contradiction: assume `h4 : 4 ≤ k.val` (`by_contra` + `Nat.not_lt`, or
   `by_contra h; push_neg at h`). Goal becomes `False`.

2. [s2] [ELEM] Pick the witness. Let `i' : Fin 64 := ⟨i.val, hi⟩`.
   `obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i'`, so `r : Fin 16` and
   `hr : (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true`
   (`i'.val` is `i.val` definitionally). Set `w := BitVec.ofNat 64 r.val`.

3. [s3] [ELEM] Pick the inverting guess: `obtain ⟨g, hg⟩ := hinv w`, so
   `hg : BitVec.ofFnLE (c.eval gf2Interp (x(w,g))) = w`.

4. [s4] [CITE] BitVec.getLsbD_ofFnLE : `(BitVec.ofFnLE f).getLsbD n = if h : n < 64 then f ⟨n, h⟩ else false`.
   Apply `congrArg (fun bv : u64 => bv.getLsbD k.val)` to `hg` and rewrite the left side with
   `BitVec.getLsbD_ofFnLE` and `k.isLt` (`dif_pos` / `↓reduceDIte`; the `Fin` literal
   `⟨k.val, _⟩` is `k` by eta). Result:
   `hbit : c.eval gf2Interp (x(w,g)) k = w.getLsbD k.val`.
   (This is exactly the move used by the root proof sketch in `hsurj`:
   `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit`.)

5. [s5] [ELEM] Compute the left side of `hbit`:
   - `Circuit.eval` is by definition `c.program.trace gf2Interp x ∘ c.outputs`
     (probe: `#print Cslib.Circuits.Circuit.eval` gives `fun c i x => c.program.trace i x ∘ c.outputs`),
     so after `simp only [Cslib.Circuits.Circuit.eval, Function.comp_apply, hk]` the left side is
     `c.program.trace gf2Interp (x(w,g)) (Wire.input i)`.
   - `Cslib.Circuits.Program.trace_input` rewrites that to `x(w,g) i = inputWires rs (obs w) g i`.
   - Rewrite `i` as `Fin.castAdd (digitWidth rs) i'`: the equation
     `hi_eq : i = Fin.castAdd (digitWidth rs) i'` holds by `Fin.ext rfl` (both have value `i.val`;
     `Fin.castAdd` keeps the value). Then `inputWires_castAdd rs (obs w) g i'` gives
     `inputWires rs (obs w) g (Fin.castAdd _ i') = (RawBits.toBits (obs w)).getLsbD i'.val`,
     and `RawBits.toBits (obs w) = obs w` holds by `rfl` for `u64 = BitVec 64` (probe: the term
     `fun (o : u64) => (rfl : RawBits.toBits o = o)` elaborates).
   Hence `hbit` becomes `(obs w).getLsbD i.val = w.getLsbD k.val`.
   (Alternative to `inputWires_castAdd`: unfold `inputWires` to `Fin.append` and use
   `append_val_lt (u) (v) i.val i.isLt hi`, which exists in the project with exactly that shape.)

6. [s6] [ELEM] Compute the right side of `hbit`: by `BitVec.getLsbD_ofNat`,
   `(BitVec.ofNat 64 r.val).getLsbD k.val = (decide (k.val < 64) && r.val.testBit k.val)`.
   `r.val < 16 = 2^4 ≤ 2^k.val` (`Nat.pow_le_pow_right (by norm_num) h4`), so
   `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false` gives `r.val.testBit k.val = false`,
   and the right side is `false` (`Bool.and_false`).

7. [s7] [ELEM] Combine: `hr` says the left side is `true`, s6 says the right side is `false`; so
   `hbit` reads `true = false`, contradiction (`Bool.true_eq_false` / `simp_all` / `absurd`).

Expected Lean shape (guide only, the prover owns the details):
```
by_contra h; push_neg at h      -- h : 4 ≤ k.val
obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 ⟨i.val, hi⟩
obtain ⟨g, hg⟩ := hinv (BitVec.ofNat 64 r.val)
have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) hg
simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
have hi_eq : i = Fin.castAdd (digitWidth rs) ⟨i.val, hi⟩ := Fin.ext rfl
simp only [Cslib.Circuits.Circuit.eval, Function.comp_apply, hk,
  Cslib.Circuits.Program.trace_input] at hbit
rw [hi_eq, inputWires_castAdd] at hbit
-- hbit : (RawBits.toBits (obs _)).getLsbD i.val = (BitVec.ofNat 64 r.val).getLsbD k.val
have hlt : r.val < 2 ^ k.val := lt_of_lt_of_le r.isLt (by
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ k.val := Nat.pow_le_pow_right (by norm_num) h)
rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hlt, Bool.and_false] at hbit
exact absurd (hbit ▸ hr) (by simp)   -- or: change ... ; simp_all
```
Caveat for the prover: `rw [hi_eq]` may also rewrite `i` inside `hk`/types; if it fails with
"motive is not type correct", instead `have := inputWires_castAdd rs (obs w) g ⟨i.val, hi⟩` and
`rw [← hi_eq] at this`, then `rw [this] at hbit`.

## 4. Supporting Evidence & Positive Test Cases

- **Probe results** (`scratch/probe.lean`, compiled with `lean_verifier_tool_bin`, no errors):
  - `inputWires rs o g = Fin.append (fun i => (RawBits.toBits o).getLsbD i) (digitBits rs g)`.
  - `inputWires_castAdd : inputWires rs o g (Fin.castAdd (digitWidth rs) i) = (RawBits.toBits o).getLsbD ↑i`.
  - `Circuit.eval = fun c i x => c.program.trace i x ∘ c.outputs`.
  - `Program.trace_input : program.trace I x (Wire.input s) = x s`.
  - `BitVec.getLsbD_ofFnLE : (ofFnLE f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false`.
  - `BitVec.getLsbD_ofNat : (ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)`.
  - `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false`.
  - `Nat.pow_le_pow_right : n > 0 → i ≤ j → n ^ i ≤ n ^ j`.
  - `RawBits.toBits o = o` for `o : u64` by `rfl`.
  - `Fin.castAdd m : Fin n → Fin (n + m)`, `append_val_lt` exists.
  - (`Nat.testBit_eq_false_of_lt` does NOT exist; do not use it.)
- **Bit fact** (`scratch/test_cases.py`, output `OK`): for all `r < 16` and `4 ≤ k < 64`, bit `k`
  of `r` is `0` (0 violations out of 960 pairs); bits `0..3` are each hit by some `r < 16`, so the
  witness family cannot rule out `k < 4`, consistent with the conclusion being sharp.
- **Field availability.** `not_zero_B0_16 : ∀ i : Fin 64, ∃ r : Fin 16, (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true`
  is a field of `DecObsProps` in the immutable context, and the sibling
  `decorationSeed_empirical_props` (which proves `DecObsProps (decorationObs 1 0)`) records "All 7
  table facts hold (0 failures)" and is formally proved, so the field is not vacuous.
- **Sanity on consistency with the root use.** For `k < 4` the target places no constraint; indeed
  `low_lt4` says `o_k(w) = w_k`, so `c.outputs k = input k` for `k < 4` is a genuine inverting
  wiring, matching the regimes `S_obs ⊆ {0,1,2,3}` in the parent.

## 5. Adversarial Refutation & Falsification Attempts

- **Could the target be false?** A counterexample needs a circuit with `outputs k = input i`,
  `i < 64`, `k ≥ 4`, inverting `obs`. Then `o_i(w) = w_k` for all `w`, in particular at
  `w = ofNat r`, `r < 16`, where `w_k = false`; `not_zero_B0_16` forbids `o_i` being identically
  zero on those 16 words. So no counterexample exists under `DecObsProps`.
- **`k = 4` edge.** `r ≤ 15 < 16 = 2^4`, so bit 4 of `r` is 0. Covered (test script includes
  `k = 4`).
- **`i = k` / `i = 4`.** No special case: the argument never compares `i` with `k`.
- **`digitWidth rs = 0`, `rs = []` (`rs.prod = 1`).** `g : Fin 1` exists; `hi` still makes `i`
  an obs index; `Fin.castAdd 0 i'` has value `i.val`, `Fin.ext rfl` still works.
- **`c.size = 0`.** Irrelevant: only `Wire.input` is evaluated.
- **Off-by-one in `Fin 16`.** `r : Fin 16` gives `r.val < 16`; the bound needed is
  `r.val < 2^k.val`, from `16 = 2^4 ≤ 2^k.val`.
- **`getLsbD_ofNat` guard.** It produces `decide (k.val < 64) && ...`; we kill the second
  conjunct, so the guard is irrelevant.

## 6. Freshness & Anti-Recycling Audit

- First planning attempt on this node (§5: 0 attempts; §6: no retired decompositions; §9: no
  subtree; no own `findings.md` before this revision).
- No `[LEMMA]` steps; nothing is recycled; no unproved sibling is cited. The only non-Mathlib
  names used are `inputWires_castAdd` / `append_val_lt` (project library, `Minecraft.Computability`)
  and fields of the hypothesis `hobs`, all in scope in the scaffold's imports.

## 7. Open Risks

- **Elaboration of `hbit` after `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte]`.** The
  root proof sketch uses this exact combination successfully on the same kind of goal; if the
  `Fin` literal `⟨k.val, k.isLt⟩` is not syntactically `k`, `Fin.eta` closes it.
- **`rw [hi_eq]` motive issue** — see caveat at the end of §3; workaround given.
- **`RawBits.toBits (obs w)` vs `obs w`**: definitional (`rfl` probe); if a `simp`/`rw` needs the
  syntactic form, use `show` or `change` to restate `hbit`.
Nothing here can falsify the mathematics; the risks are only tactic plumbing.
