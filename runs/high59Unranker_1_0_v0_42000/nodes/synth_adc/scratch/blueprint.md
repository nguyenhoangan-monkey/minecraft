# Blueprint: synth_adc
Revision: 1

## 1. Statement

For Boolean functions on `Fin n → Bool`, write `S := wordBits A ∪ wordBits B ∪ {cin}` (the
bits of the two addends plus the carry-in). The goal: the `w` bits of
`A x + B x + (BitVec.ofBool (cin x)).setWidth w` can be computed from `S` with at most `5 * w`
XOR/AND gates (`Synthesis gf2Interp`). This is exactly the formal signature. Note that
`(BitVec.ofBool c).setWidth w` is `BitVec.setWidth w (BitVec.ofBool c)`, which is the form
used by `BitVec.getLsbD_add_add_bool` (probe-confirmed: the elaborated statement prints it
that way).

Calibration: this is the textbook ripple-carry adder: five gates per full adder, `w` full
adders. It is comparable to the proved sibling `synth_xorWord`, plus an induction over the
carry chain. I expect two separable claims: (i) a pure gate-level full adder with 5 gates,
and (ii) the carry-chain induction that uses BitVec carry semantics. The parent combination
is three lines.

## 2. Strategy

Ripple-carry adder. Let `c_k x := BitVec.carry k (A x) (B x) (cin x)`. Core gives
`c_0 = cin` (`BitVec.carry_zero`), `c_{k+1} = atLeastTwo a_k b_k c_k` (`BitVec.carry_succ`),
and for `k < w`, sum bit `k` equals `a_k ^^ (b_k ^^ c_k)` (`BitVec.getLsbD_add_add_bool`).
The induction invariant over `k ≤ w`: from `S`, with `5k` gates, we have the carry `c_k` and
the sum bits `j < k`. One full adder (5 gates) extends `k` to `k+1`.

The split: the full adder (s2) is a generic gate fact about arbitrary Boolean functions
`a b c`. The prefix induction (s3) takes the full adder as a **hypothesis** `hFA`, so s2 and
s3 do not depend on each other and are dispatched in parallel. The parent (s4) applies s3 at
`k = w` with `hFA := synth_fullAdder` and drops the carry with `Synthesis.mono`. The difficulty
is spread over the two children, so there is no crux.

Source: standard textbook ripple-carry adder. The root blueprint
(`nodes/high59Unranker_1_0_v0/scratch/blueprint.md`, step s6) has the same sketch.

## 3. Proof

Notation used throughout (Lean names):
- `a_k := fun x => (A x).getLsbD k`, `b_k := fun x => (B x).getLsbD k`.
- `c_k := fun x => BitVec.carry k (A x) (B x) (cin x)`.
- `sum_k := fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD k`.
- `T_k := {c_k} ∪ {f | ∃ j < k, f = sum_j}`.

1. [s1] [CITE] Core BitVec carry API (all confirmed by `#check`, see Section 4):
   - `BitVec.carry_zero : BitVec.carry 0 x y c = c` (implicit args, `@[simp]`).
   - `BitVec.carry_succ (i) (x y : BitVec w) (c) : BitVec.carry (i + 1) x y c = (x.getLsbD i).atLeastTwo (y.getLsbD i) (BitVec.carry i x y c)`.
   - `BitVec.getLsbD_add_add_bool {w i} (i_lt : i < w) (x y : BitVec w) (c : Bool) : (x + y + BitVec.setWidth w (BitVec.ofBool c)).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ BitVec.carry i x y c))`.
   - `Bool.atLeastTwo a b c := a && b || a && c || b && c` (an `abbrev`).
   - Cslib: `Synthesis.of_mem`, `Synthesis.of_subset`, `Synthesis.binary`, `Synthesis.union`,
     `Synthesis.comp`, `Synthesis.mono` (shapes in Section 4).

2. [s2] [LEMMA] synth_fullAdder : a full adder costs five gates.

```lean
theorem synth_fullAdder {n : ℕ} (a b c : (Fin n → Bool) → Bool) :
    Synthesis gf2Interp {a, b, c}
      {fun x => a x ^^ (b x ^^ c x), fun x => Bool.atLeastTwo (a x) (b x) (c x)} 5
```

   Proof. Let `s := {a, b, c}`. Gates, in order:
   - `g1 := fun x => b x ^^ c x` (xor of `b`, `c`),
   - `sm := fun x => a x ^^ g1 x` (xor of `a`, `g1`) — this is the sum `a ^^ (b ^^ c)`,
   - `u := fun x => b x && c x` (and of `b`, `c`),
   - `v := fun x => a x && g1 x` (and of `a`, `g1`),
   - `mj := fun x => u x ^^ v x` (xor of `u`, `v`).

   Boolean identity: `Bool.atLeastTwo a b c = ((b && c) ^^ (a && (b ^^ c)))` for all
   `a b c : Bool`. Proof: 8 cases (`cases a <;> cases b <;> cases c <;> rfl`, or `decide`).
   Check: if `b = c` the right side is `b ^^ (a && false) = b`, which is the majority. If
   `b ≠ c` it is `false ^^ (a && true) = a`, which is again the majority.

   Each single gate is produced by the pattern already used in the proved `synth_xorConstWord`:
   ```
   have h := Synthesis.binary (I := gf2Interp) (Synthesis.of_mem hf) (Synthesis.of_mem hg) Gf2Op.xor
   refine h.mono subset_rfl ?_ le_rfl   -- cost 0 + 0 + 1 ≤ 1
   rintro f rfl; funext x; simp [gf2Interp]
   ```
   `Synthesis.binary` outputs `fun x => gf2Interp op (fun i => if ↑i = 0 then f x else g x)`.
   `simp [gf2Interp]` reduces this to `f x ^^ g x` (for `.xor`) or `f x && g x` (for `.and`).
   The cost is `0 + 0 + 1`, and `mono` needs `0 + 0 + 1 ≤ 1` (`le_rfl` or `by norm_num`).

   Assembly:
   - (A) `h1 : Synthesis gf2Interp s {g1} 1`. Membership facts: `b ∈ s`, `c ∈ s`
     (`by simp` or `Or.inr (Or.inl rfl)`, `Or.inr (Or.inr rfl)`).
   - Let `s1 := s ∪ {g1}`. Then `a, b, c, g1 ∈ s1`.
   - (B) `h2 : Synthesis gf2Interp s1 {sm} 1`, `h3 : Synthesis gf2Interp s1 {u} 1`,
     `h4 : Synthesis gf2Interp s1 {v} 1`, each a single gate.
     `h234 := (h2.union h3).union h4 : Synthesis gf2Interp s1 ({sm} ∪ {u} ∪ {v}) (1 + 1 + 1)`.
   - (C) Let `s2 := s1 ∪ ({sm} ∪ {u} ∪ {v})`. Then `u, v ∈ s2`, and
     `h5 : Synthesis gf2Interp s2 {mj} 1`, one xor gate.
   - (D) `h234.comp h5 : Synthesis gf2Interp s1 (({sm} ∪ {u} ∪ {v}) ∪ {mj}) (1 + 1 + 1 + 1)`.
     Then `h1.comp (h234.comp h5) : Synthesis gf2Interp s ({g1} ∪ ((({sm} ∪ {u} ∪ {v}) ∪ {mj}))) (1 + (1 + 1 + 1 + 1))`.
   - (E) `mono subset_rfl ?_ (by norm_num)` (cost `5 ≤ 5`). For the target inclusion
     `{fun x => a x ^^ (b x ^^ c x), fun x => atLeastTwo (a x) (b x) (c x)} ⊆ …`: the first
     element is `sm` exactly (definitional: `sm x = a x ^^ (b x ^^ c x)`). The second equals
     `mj` by `funext x` and the identity above, applied to `a x, b x, c x`. So
     `rintro f (rfl | rfl)`; in case 1 give membership of `sm`. In case 2 rewrite
     `(fun x => atLeastTwo ..) = mj` (via `funext`, then `cases a x <;> cases b x <;> cases c x <;> rfl`
     after `simp only`, or `Bool` `decide` on generalized values) and give membership of `mj`.
     Membership in nested unions is `by simp` or explicit `Or.inr (Or.inl (Or.inl (Or.inl rfl)))`-style terms.

   Why this is much easier than the goal: no BitVec, no induction, five explicit gates.

3. [s3] [LEMMA] synth_adc_prefix : the ripple-carry prefix invariant, assuming a 5-gate full adder.

```lean
theorem synth_adc_prefix {n w : ℕ} (A B : (Fin n → Bool) → BitVec w) (cin : (Fin n → Bool) → Bool)
    (hFA : ∀ a b c : (Fin n → Bool) → Bool, Synthesis gf2Interp {a, b, c}
      {fun x => a x ^^ (b x ^^ c x), fun x => Bool.atLeastTwo (a x) (b x) (c x)} 5)
    (k : ℕ) (hk : k ≤ w) :
    Synthesis gf2Interp (wordBits A ∪ wordBits B ∪ {cin})
      ({fun x => BitVec.carry k (A x) (B x) (cin x)} ∪
        {f | ∃ j < k, f = fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD j})
      (5 * k)
```

   Proof. Induction on `k` (`induction k with`, keeping `hk` general: state as
   `∀ k, k ≤ w → …` or revert `hk`).

   - **Base `k = 0`.** Use `Synthesis.of_subset` (cost `0 = 5 * 0`; may need
     `simpa using`/`show … 0` or `(Synthesis.of_subset _).mono subset_rfl subset_rfl (by simp)`).
     Need `T_0 ⊆ S`. Take `f ∈ T_0`:
     - `f = c_0`: then `c_0 = cin` by `funext x; exact BitVec.carry_zero` (or `simp`). And
       `cin ∈ S` is `Or.inr rfl` (`S = (wordBits A ∪ wordBits B) ∪ {cin}`).
     - `f ∈ {f | ∃ j < 0, …}`: `j < 0` is impossible (`omega` / `Nat.not_lt_zero`).
   - **Step `k → k + 1`** with `hk : k + 1 ≤ w`, so `hkw : k < w`. The IH at `k`
     (`k ≤ w` by `omega`) gives `ih : Synthesis gf2Interp S T_k (5 * k)`.
     - Memberships in `S ∪ T_k`: `a_k ∈ wordBits A` as `⟨⟨k, hkw⟩, rfl⟩`, so `a_k ∈ S ∪ T_k`
       (`Or.inl (Or.inl (Or.inl _))`). `b_k ∈ wordBits B` similarly (`Or.inl (Or.inl (Or.inr _))`).
       `c_k ∈ T_k` as `Or.inr (Or.inl rfl)`.
     - `fa := (hFA a_k b_k c_k).mono hsub subset_rfl le_rfl`, where
       `hsub : {a_k, b_k, c_k} ⊆ S ∪ T_k` (`rintro f (rfl | rfl | rfl)` with the three
       memberships). So `fa : Synthesis gf2Interp (S ∪ T_k) {sm_k, mj_k} 5`, where
       `sm_k = fun x => a_k x ^^ (b_k x ^^ c_k x)` and
       `mj_k = fun x => atLeastTwo (a_k x) (b_k x) (c_k x)`.
     - `ih.comp fa : Synthesis gf2Interp S (T_k ∪ {sm_k, mj_k}) (5 * k + 5)`.
     - `mono subset_rfl ?_ (by omega)` (`5 * k + 5 ≤ 5 * (k + 1)`; `ring_nf`/`omega` both work).
       Target inclusion `T_{k+1} ⊆ T_k ∪ {sm_k, mj_k}`. Take `f ∈ T_{k+1}`:
       * `f = c_{k+1}`. Then `c_{k+1} = mj_k` by `funext x; exact BitVec.carry_succ k (A x) (B x) (cin x)`.
         So `f ∈ {sm_k, mj_k}` (right, second element).
       * `f = sum_j` with `j < k + 1`. Case split `j < k` or `j = k` (`omega`):
         - `j < k`: `f ∈ T_k` (left, right part, witness `⟨j, hj, rfl⟩`).
         - `j = k`: `sum_k = sm_k` by `funext x; exact BitVec.getLsbD_add_add_bool hkw (A x) (B x) (cin x)`.
           The left side of `getLsbD_add_add_bool` is
           `(A x + B x + BitVec.setWidth w (BitVec.ofBool (cin x))).getLsbD k`. This is
           syntactically the same as `sum_k x`: `(BitVec.ofBool c).setWidth w` is dot notation
           for `BitVec.setWidth w (BitVec.ofBool c)`. The right side is
           `(A x).getLsbD k ^^ ((B x).getLsbD k ^^ BitVec.carry k (A x) (B x) (cin x))`,
           which is `sm_k x`. So `f ∈ {sm_k, mj_k}` (right, first element).

   Why this is much easier than the goal: the gate construction is abstracted into `hFA`. What
   is left is one induction whose step is three citation-level function equalities and set
   bookkeeping.

4. [s4] [ELEM] Combine.
   ```
   have h := synth_adc_prefix A B cin (fun a b c => synth_fullAdder a b c) w le_rfl
   refine h.mono subset_rfl ?_ le_rfl
   rintro _ ⟨i, rfl⟩
   exact Or.inr ⟨i.val, i.isLt, rfl⟩
   ```
   The goal's target is `wordBits (fun x => A x + B x + …)`, which is
   `Set.range fun i : Fin w => fun x => (A x + B x + (BitVec.ofBool (cin x)).setWidth w).getLsbD i`.
   An element `fun x => (…).getLsbD ↑i` lies in the right part of `T_w`, with witness
   `j = ↑i`, `↑i < w`, `rfl`. The source sets agree syntactically. The cost is `5 * w`, the
   same on both sides. If the `rfl` in the membership fails because of the coercion
   `Fin w → ℕ` inside `getLsbD`, use `⟨i, i.isLt, by funext x; rfl⟩`. `wordBits` is `Set.range`,
   and `rintro _ ⟨i, rfl⟩` works on it, as in the proved `synth_xorWord`.

## 4. Supporting Evidence & Positive Test Cases

**Lean API (scratch/probe.lean, `#check` only, compiled clean):**
- `BitVec.carry : {w : ℕ} → ℕ → BitVec w → BitVec w → Bool → Bool`
- `BitVec.carry_zero : ∀ {w} {x y : BitVec w} {c : Bool}, BitVec.carry 0 x y c = c`
- `BitVec.carry_succ : ∀ {w} (i) (x y : BitVec w) (c), BitVec.carry (i + 1) x y c = (x.getLsbD i).atLeastTwo (y.getLsbD i) (BitVec.carry i x y c)`
- `BitVec.getLsbD_add_add_bool : ∀ {w i}, i < w → ∀ (x y : BitVec w) (c : Bool), (x + y + BitVec.setWidth w (BitVec.ofBool c)).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ BitVec.carry i x y c))`
- `Synthesis.binary : Synthesis I s {f} a → Synthesis I s {g} b → ∀ op, Synthesis I s {fun x => I op fun i => if ↑i = 0 then f x else g x} (a + b + 1)`
- `Synthesis.comp : Synthesis I s t a → Synthesis I (s ∪ t) t₁ b → Synthesis I s (t ∪ t₁) (a + b)`
- `Synthesis.union : Synthesis I s t a → Synthesis I s t₁ b → Synthesis I s (t ∪ t₁) (a + b)`
- `Synthesis.of_subset : t ⊆ s → Synthesis I s t 0`, `Synthesis.of_mem : f ∈ s → Synthesis I s {f} 0`
- `Synthesis.mono : Synthesis I s t a → s ⊆ s' → t' ⊆ t → a ≤ b → Synthesis I s' t' b`
- `Gf2Op.xor`, `Gf2Op.and` exist. `gf2Interp .xor x = x 0 ^^ x 1`, `gf2Interp .and x = x 0 && x 1`.
- Both child statements (s2, s3, with `wordBits` inlined as `Set.range`) **elaborate** as Props.

**Full-adder identities (scratch/test_cases.py), all 8 inputs:**

| a b c | g1=b⊕c | sm=a⊕g1 | u=b∧c | v=a∧g1 | mj=u⊕v | atLeastTwo |
|---|---|---|---|---|---|---|
| 0 0 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 0 0 1 | 1 | 1 | 0 | 0 | 0 | 0 |
| 0 1 0 | 1 | 1 | 0 | 0 | 0 | 0 |
| 0 1 1 | 0 | 0 | 1 | 0 | 1 | 1 |
| 1 0 0 | 0 | 1 | 0 | 0 | 0 | 0 |
| 1 0 1 | 1 | 0 | 0 | 1 | 1 | 1 |
| 1 1 0 | 1 | 0 | 0 | 1 | 1 | 1 |
| 1 1 1 | 0 | 1 | 1 | 0 | 1 | 1 |

**Ripple-carry invariant (scratch/test_cases.py):** for every `w ∈ {0,…,5}`, all `x, y < 2^w`
and `c ∈ {0,1}` (2730 cases), the script simulates the 5-gate chain. It checks that the
running carry equals Lean's `carry k x y c = decide (x%2^k + y%2^k + c ≥ 2^k)` at every `k`,
that `sm_k` equals bit `k` of `(x + y + c) mod 2^w`, and that `mj_k = carry (k+1)`. It also
checks that the total gate count is exactly `5w`. All pass.

Hand example `w = 2`, `x = 3`, `y = 1`, `c = 1`: `(3+1+1) mod 4 = 1 = 01₂`. `c_0 = 1`. Bit 0:
`a=1, b=1, c=1` gives sum 1 and carry 1. Bit 1: `a=1, b=0, c=1` gives sum 0 and carry 1. The
sum bits are `01₂`, which matches.

## 5. Adversarial Refutation & Falsification Attempts

- **`w = 0`.** The target `wordBits` over `Fin 0` is empty, and the cost is 0. s3 at `k = 0`
  needs only `c_0 = cin ∈ S`. s4 with `w = 0` works (no element to place). OK.
- **`cin` semantics.** `(BitVec.ofBool c).setWidth w` for `w = 0` is `0#0`, and core's lemma
  only applies at `i < w`, so `w = 0` gives no constraint. For `w ≥ 1` it is zero-extension
  of a 1-bit vector, i.e. the value `c`. Checked in Python for `w = 1..5`. OK.
- **Wrong majority formula.** I considered `(a && b) ^^ ((a ^^ b) && c)` (root blueprint) and
  `(b && c) ^^ (a && (b ^^ c))` (mine, sharing `g1 = b ⊕ c` with the sum `a ⊕ (b ⊕ c)`, whose
  parenthesisation matches `getLsbD_add_add_bool`). Both were verified on all 8 inputs. With
  my choice the sum gate needs no reassociation.
- **Hypothesis completeness of s3.** `hk : k ≤ w` is needed: for `k > w`, `j < k` would allow
  `j ≥ w`, and then `sum_j = false` while `getLsbD_add_add_bool` does not apply, so the
  invariant could fail. With `hk`, every `j < k ≤ w` is in range. In the step, `k + 1 ≤ w`
  gives `k < w` for `getLsbD_add_add_bool` and `⟨k, hkw⟩ : Fin w` for `a_k ∈ wordBits A`.
- **Is `hFA` satisfiable / the right shape for s4?** s4 instantiates `hFA` with exactly the
  statement of s2 (same set literal `{a, b, c}`, same target literal, same cost). Both were
  printed identically by the probe.
- **Set-literal pitfalls.** `{a, b, c}` is `insert a (insert b {c})`, and `rintro f (rfl | rfl | rfl)`
  destructs it. The two-element target is `insert sm {mj}`, with membership by `Or.inl rfl`
  / `Or.inr rfl`. Duplicates (e.g. `a = b`) are harmless for `⊆` reasoning.
- **Cost arithmetic.** s2: `1 + (1 + 1 + 1 + 1) = 5`. s3 step: `5 * k + 5 = 5 * (k + 1)`. Base:
  `0 = 5 * 0`. s4: `5 * w ≤ 5 * w`.

No counterexample found. The statement is the standard ripple-carry bound and the target is
true.

## 6. Freshness & Anti-Recycling Audit

This is the first recorded attempt on this node: §5 and §6 of context.md are empty (an
earlier dispatch wrote this revision but recorded nothing; the probe and the Python checks
were re-run on the retry dispatch and still pass). Neither child recycles a failed subgoal. Neither `synth_fullAdder` nor
`synth_adc_prefix` appears in `get_accessible_nodes`, so there are no name or signature
clashes. No step cites an unproved node. s4 uses only the two new children, and s3 takes
the full adder as a hypothesis rather than citing s2, so s2 and s3 are independent. Sibling
`synth_subWord` might also want a full adder. It can take `synth_fullAdder` as its own
`[LEMMA]` (a DAG edge), but this plan does not depend on it.

## 7. Open Risks

- s2 (E): turning `fun x => Bool.atLeastTwo (a x) (b x) (c x)` into `mj` needs a pointwise
  8-case Bool split. `atLeastTwo` is an `abbrev`, so `simp` may unfold it to
  `a x && b x || a x && c x || b x && c x`. Generalise `a x`, `b x`, `c x` and then use
  `cases … <;> rfl` or `decide`. This is low risk.
- s2: `simp [gf2Interp]` on the `binary` output must reduce `if ↑(0 : Fin 2) = 0` and
  `if ↑(1 : Fin 2) = 0`. The proved `synth_xorConstWord` does exactly this for `.xor`, and
  `.and` is analogous.
- s3: the coercion in `a_k := fun x => (A x).getLsbD ↑(⟨k, hkw⟩ : Fin w)` must be
  definitionally `(A x).getLsbD k` for `⟨⟨k, hkw⟩, rfl⟩` to typecheck. `Fin.val ⟨k, h⟩ = k`
  holds by `rfl`. Low risk.
