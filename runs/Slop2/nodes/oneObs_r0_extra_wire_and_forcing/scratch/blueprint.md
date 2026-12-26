# Blueprint: oneObs_r0_extra_wire_and_forcing
Revision: 1

## 1. Statement
Given `obs` with `DecObsProps11 obs`, a guess map `g_wit : u64 → Fin rs.prod`, a set
`J ⊆ Fin (digitWidth rs)` of 57 digit positions, each copying a seed bit `w_m` with
`m ≥ 5`, `m ≠ a` (`hJ`), a seed bit `a ≥ 5` computed by one gate
`w_a = boolBin isXor₀ (d w) (Y₀ w)` where `d w := digitBits rs (g_wit w) α₀` and `Y₀` is
either an obs bit `o_{i₀}` or `boolBin isXor_o o_p o_q`, and the forcing hypothesis
`hforce1`, prove:
(i) `α₀ ∉ J`; (ii) `digitWidth rs ≤ 58`; (iii) `∀ w, d w = w_a ^^ Y₀ w`.
Notation: `o_i(w) := (obs w).getLsbD i.val`, `w_k := w.getLsbD k.val`,
`B0 := {ofNat 64 r | r < 32}`, `B1 := {allOnes 64 ^^^ ofNat 64 r | r < 32}`.
This is exactly the formal signature; no change.

Calibration: a single short case analysis (about the size of one `Example_1_0.lean`
helper lemma, ~60–90 Lean lines). It uses three pair fields of `DecObsProps11`, the
seed `2^a`, and one application of `hforce1`. It is **one solid lemma**; no decomposition
is planned and none is warranted. All steps are `[ELEM]` with complete proofs below.

## 2. Strategy
Evaluate the gate equation `hval₀` at three kinds of test seeds where all high seed bits
(positions ≥ 5) are known: `B1` points (all high bits 1), `B0` points (all high bits 0),
and `2^a` (only bit `a` set). A `B1` point where `Y₀ = false` (from `pair_00_B1`) kills
the AND case and refutes the right branch of `hforce1`; `B0` points and `2^a` show
`Y₀ = w_a ^^ w_m` is impossible, giving `α₀ ∉ J`. Source: parent blueprint
`nodes/card57_oneObs_impossible/scratch/blueprint.md`, step s2 (Steps 2.1–2.5), re-verified
here; reviewer of the parent approved this child as "true, short".

## 3. Proof

1. [s1] [ELEM] Bit helpers: for `r : Fin 32` and `k : Fin 64` with `5 ≤ k.val`,
   `(ofNat 64 r.val).getLsbD k.val = false` and
   `(allOnes 64 ^^^ ofNat 64 r.val).getLsbD k.val = true`; for `k m : Fin 64`,
   `(twoPow 64 k.val).getLsbD k.val = true` and `m ≠ k → (twoPow 64 k.val).getLsbD m.val = false`.

   Proof. `r.val < 32 = 2^5 ≤ 2^k.val` (`Nat.pow_le_pow_right (by norm_num) hk`), so
   `Nat.testBit_lt_two_pow` gives `r.val.testBit k.val = false`; then
   `BitVec.getLsbD_ofNat : (ofNat n x).getLsbD i = (decide (i < n) && x.testBit i)` gives
   `false`. For the complement: `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`
   (`= decide (k.val < 64) = true` by `k.isLt`), previous fact, `Bool.xor_false` → `true`.
   For `twoPow`: `BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`;
   with `i = j = k.val` and `k.isLt` it is `true`; for `m ≠ k`, `Fin.val_ne_of_ne`
   gives `k.val ≠ m.val`, so `false` (`simp`). These are verbatim copies of
   `ofNat_getLsbD_false_of_lt_two_pow`, `allOnes_xor_ofNat_getLsbD_true`,
   `twoPow_getLsbD_self`, `twoPow_getLsbD_ne` in `Minecraft/Decoration/Example_1_0.lean`
   (lines 67–103); if those are not importable (module/private), reprove locally as
   `private` helpers (3 lines each). All cited Mathlib names confirmed by `#check`.

2. [s2] [ELEM] `hB1 : ∃ r : Fin 32, Y₀ (allOnes 64 ^^^ ofNat 64 r.val) = false`.

   Proof by `hY₀`:
   - `∃ i₀, ∀ w, Y₀ w = o_{i₀}(w)`: take `r` from `hobs.pair_00_B1 i₀ i₀`; its first
     conjunct gives `o_{i₀}(w_r) = false`, rewrite `Y₀`.
   - `∀ w, Y₀ w = boolBin isXor_o o_p(w) o_q(w)`: take `r` from `hobs.pair_00_B1 p q`
     (no `p ≠ q` needed); then `Y₀ w_r = boolBin isXor_o false false = false`
     (`cases isXor_o <;> rfl` after unfolding `boolBin`).

3. [s3] [ELEM] `isXor₀ = true`, hence (iii): `∀ w, d w = (w_a ^^ Y₀ w)`.

   Proof. `cases isXor₀`.
   - `false`: let `r` from s2, `w := allOnes 64 ^^^ ofNat 64 r.val`. By s1 with `k := a`
     (`5 ≤ a.val`), `w_a = true`. `hval₀ w` (unfold `boolBin`, `if false`) gives
     `true = (d w && Y₀ w) = (d w && false) = false` — contradiction (`Bool.and_false`).
   - `true`: `hval₀ w : w_a = (d w ^^ Y₀ w)`. Then
     `d w = (d w ^^ Y₀ w) ^^ Y₀ w = w_a ^^ Y₀ w` (`Bool.xor_assoc`, `Bool.xor_self`,
     `Bool.xor_false`; or `revert`+`decide` on the 2-variable identity
     `∀ x y z : Bool, z = (x ^^ y) → x = (z ^^ y)`).
   Call the result `hd : ∀ w, d w = (w_a ^^ Y₀ w)`.

4. [s4] [ELEM] (i) `α₀ ∉ J`.

   Proof. Assume `hα : α₀ ∈ J`. `hJ α₀ hα` gives `m` with `5 ≤ m.val`, `m ≠ a`,
   `hm : ∀ w, d w = w_m`. Combining with `hd`: `hY : ∀ w, Y₀ w = (w_a ^^ w_m)`
   (from `w_m = w_a ^^ Y₀ w`, solve: `Y₀ w = w_a ^^ w_m`, same Bool identity).
   - (B0 zero) For `r : Fin 32`, `w = ofNat 64 r.val`: s1 gives `w_a = w_m = false`, so
     `Y₀ w = false`.
   - (2^a one) `w = twoPow 64 a.val`: s1 gives `w_a = true`, `w_m = false` (`m ≠ a`), so
     `Y₀ w = true`.
   Case on `hY₀`:
   - `Y₀ = o_{i₀}`: `hobs.pair_11_B0 i₀ i₀` gives `r` with `o_{i₀}(ofNat r) = true`, i.e.
     `Y₀ (ofNat r) = true`, contradicting B0 zero.
   - `Y₀ = boolBin isXor_o o_p o_q`, `cases isXor_o`:
     - `false` (AND): `hobs.pair_11_B0 p q` gives `r` with `o_p = o_q = true` at
       `ofNat r`, so `Y₀ = true && true = true`, contradicting B0 zero.
     - `true` (XOR): `by_cases hpq : p = q`.
       - `p = q`: `subst`; `Y₀ w = (o_p w ^^ o_p w) = false` for all `w` (`Bool.xor_self`);
         at `twoPow 64 a.val` this contradicts `Y₀ = true` (2^a one).
       - `p ≠ q`: `hobs.pair_01_B0 p q hpq` gives `r` with `o_p = false`, `o_q = true` at
         `ofNat r`, so `Y₀ = false ^^ true = true`, contradicting B0 zero.

5. [s5] [ELEM] (ii) `digitWidth rs ≤ 58`.

   Proof. `rcases hforce1 J hJcard with hD | hF`; left: done. Right: take `r` from s2,
   `w := allOnes 64 ^^^ ofNat 64 r.val`, `g := g_wit w`. For each `j ∈ J`, `hJ j hj` gives
   `m` with `5 ≤ m.val` and `digitBits rs g j = w_m = true` (s1). So
   `hF g (fun j hj => …) α₀ hα₀ : d w = false` where `hα₀` is s4. But `hd w` gives
   `d w = w_a ^^ Y₀ w = true ^^ false = true` (s1 with `k := a`; s2). `true = false`,
   contradiction.

6. [s6] [ELEM] Assemble `⟨s4, s5, hd⟩`.

Order of proof in Lean: s1 helpers, s2, s3 (obtain `hd`), s4 (obtain `hα₀`), s5 (uses
`hα₀`), s6. No circuits, no `lin_indep`, no `low_lt5`.

## 4. Supporting Evidence & Positive Test Cases
- `scratch/bool_check.py` (run, output "all Bool identities OK", "bit facts OK"):
  - `boolBin false d false = false` for both `d` (s3 AND case);
  - `z = x ^^ y ⇒ x = z ^^ y` for all 4 `(x,y)` (s3, s4 solving);
  - `boolBin x false false = false` for both `x` (s2);
  - `boolBin false true true = true`, `boolBin true false true = true`,
    `boolBin true t t = false` (s4 branches);
  - for all `r < 32`, `5 ≤ k < 64`: bit `k` of `r` is 0, of `(2^64-1) xor r` is 1;
  - for all `a, m < 64`: bit `m` of `2^a` is `[a = m]`.
- Parent's `verify_oneObs.py` (nodes/card57_oneObs_impossible/scratch) confirmed on
  `decorationObs 1 1`: `pair_00_B1`, `pair_11_B0`, `pair_01_B0` hold for all 4096 pairs
  (0 failures); concrete witnesses e.g. `pair_00_B1 0 0 : r = 1`, `pair_11_B0 0 0 : r = 1`,
  `pair_01_B0 63 0 : r = 3`. (These only matter as sanity; the lemma takes `hobs` abstractly.)
- Mathlib `#check` probe (scratch/probe.lean) VALID: `BitVec.getLsbD_ofNat`,
  `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_twoPow`,
  `Nat.testBit_lt_two_pow`, `Nat.pow_le_pow_right`, `Bool.xor_false`, `Fin.val_ne_of_ne`,
  with the shapes quoted in s1.

## 5. Adversarial Refutation & Falsification Attempts
1. `p = q` in `Y₀ = o_p ^^ o_q` (Y₀ identically false): s2 uses `pair_00_B1 p q`, no
   `p ≠ q` needed; s4 splits `p = q` and refutes at `2^a` (Y₀ would need to be `true`
   there). s5 uses only s2. Covered.
2. `p = q` with AND: `Y₀ = o_p`; `pair_11_B0 p p` still applies (no distinctness). Covered.
3. `m = a` impossible to exploit: `hJ` supplies `m ≠ a`, used exactly at `2^a`.
4. `digitWidth rs = 57`: then `α₀ ∉ J` with `|J| = 57` is impossible by cardinality — but
   that is the parent's concern; our conclusion (ii) `≤ 58` holds regardless, and in that
   case hypotheses are inconsistent which only makes our goal easier. No issue.
5. `hforce1` right branch requires `∀ j ∈ J, digitBits g j = true` for the SAME `g`; we
   use one fixed `w` and `g := g_wit w`, and every `j ∈ J` copies a high seed bit `m ≥ 5`,
   which is 1 on every B1 point. Covered.
6. Could s3's AND case survive if `Y₀` were true on all of B1? It would; that is exactly
   why s2 is needed, and s2 holds by `pair_00_B1` in every branch.
7. Ordering trap: s5 needs `α₀ ∉ J` (s4) to instantiate `e := α₀`; s4 does not depend on s5.

No counterexample found.

## 6. Freshness & Anti-Recycling Audit
No `[LEMMA]` steps; no subgoals proposed. §6 of context is empty (0 prior attempts). No
unproved node is cited. The proof follows the parent's s2 sketch, which is this node's
own plan text.

## 7. Open Risks
- Only formalization friction: Bool rewriting under `boolBin` (`unfold boolBin`, `simp`)
  and `Fin`-coercions in `getLsbD`. If the `Example_1_0` helpers are `private`, the prover
  must restate them locally (s1). No mathematical risk.
