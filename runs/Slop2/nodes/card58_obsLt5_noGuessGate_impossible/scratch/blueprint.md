# Blueprint: card58_obsLt5_noGuessGate_impossible
Revision: 1 (CHECKPOINT: written, self-audit done; NOT yet submitted)

## 1. Statement

The goal is the formal signature in context.md §2 (no `hne` hypothesis is needed). Notation:
* `o_i(w) := (obs w).getLsbD i` and `w_k := w.getLsbD k`.
* `lo_r = ofNat r` with `r < 32`. Every bit `≥ 5` is 0.
* `hi_r = allOnes ^^^ ofNat r`. Every bit `≥ 5` is 1.
* `seed64 r`. Bits `≥ 5` equal `[32 ≤ r]`.
* `2^x = twoPow 64 x`.

**Calibration.** The template is the `G_guess = 0` branch of `mixed_regime_card58_impossible` in
Example_1_0.lean, lines 3461–3536. Our case 5A matches `card58_firstMixedOutput_impossible`
(l. 3284), and case 5B matches `card58_secondGateOutput_impossible` (l. 3353).

What is new at chunk (1,1):
* Two low bits can sit outside S_obs, so 5A needs odd-weight `lin_indep`.
* In 5B, gate 1 has a genuine survivor, `r1 = (o_a ⊕ w_{m0}) ⊕ w_{m0} = o_a = w_a` with `a < 5`. Gate 2 must therefore be analysed too.

I expect 7 separable claims: 3 structural and 4 semantic.

## 2. Strategy
The split is syntax vs semantics. Structural children turn circuit wires into equations over
`u64 → Bool`. Semantic children refute or constrain those equations using only DecObsProps11.

Let `r0 := min' G_mix`. There are two cases:
* **5A.** `r0` is an output `a`. Then `w_a = boolBin isXor w_m Y` (s4, s5).
* **5B.** `r0` is not an output. Then:
  * The counts are forced: `|S_mix| = 2`, `|S_obs| = 4`, `G_mix = univ`, `r0 = 0`, and gates 1 and 2 are outputs `a ≠ b` (s6).
  * Gate 1 forces `a < 5`, `isXor0 = true`, `i0 = a` (s7, CRUX).
  * Gate 2 is refuted (s8).

All `lin_indep` reasoning is isolated in s2. The difficulty is distributed; s7 carries the most cases.

Corrections to the parent's [s5] sketch:
* Gate 1 needs a syntactic guess-use hypothesis, because `o_a ∧ o_a = w_a` survives without it.
* Gate 2 must allow the argument "gate 1 = w_a".
* There is no G_obs shape in 5B.

## 3. Proof

Shared bit facts (B1–B6):
* B1: `twoPow` bit `y` equals `decide (x = y)`.
* B2: bit `k ≥ 5` of `ofNat r` (`r < 32`) is false.
* B3: bit `k ≥ 5` of `hi_r` is true.
* B4: bit `k ≥ 5` of `seed64 r` equals `decide (32 ≤ r)`.
* B5: `low5`.
* B6: an auxiliary index `j ≠ p` (`if p = 0 then 1 else 0`), used to feed `pair_pattern_*` when only one index is wanted.

1. [s1] [LEMMA] noGuessGate_guess_inputs_covered :
   ```lean
   lemma noGuessGate_guess_inputs_covered {D : ℕ} (c : Gf2Circuit (64 + D) 64)
       (hinj : Function.Injective c.outputs) (hGg : (G_guess c).card = 0)
       (hcard : (S_guess c).card = D) :
       ∀ j : Fin D, ∃ m ∈ S_guess c,
         c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)
   ```
   Proof: copy templates S_guess_is_guess_input (l. 2099), guessInput_cover_card_le (l. 2109), and
   S_guess_covers_guess_inputs (l. 2132–2148). The argument is injective image counting plus
   `Finset.eq_univ_of_card`.

2. [s2] [LEMMA] obs11_xor_two_bits_impossible :
   ```lean
   lemma obs11_xor_two_bits_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs) :
       (∀ i a m : Fin 64, a ≠ m →
         ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val)) ∧
       (∀ p q a m : Fin 64, a ≠ m → (5 ≤ a.val ∨ 5 ≤ m.val) →
         ¬ ∀ w : u64, ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val) =
           (w.getLsbD a.val ^^ w.getLsbD m.val))
   ```
   Masks are `M = ⊕ twoPow` terms. By `gf2Dot_xor` and `gf2Dot_unit`, the inner product is the
   XOR of the bits. The weight is `≤ 3` because the filter `⊆ {x,y,z}` (`Finset.card_le_card`,
   `card_le_three`).
   * **Part 1, case (1a): `a, m ≥ 5`.** At `lo_r`, `o_i = 0` for every `r`. This contradicts `pair_pattern_lo i j true true`.
   * **Part 1, case (1b): exactly one of `a, m` is low, call it `l`.** Apply `lin_indep (M(i,l)) false true`. It yields `chi = false`, a contradiction.
   * **Part 1, case (1c): both `a, m` are low.** Apply `lin_indep (M(i,a,m)) false false`. It forces the mask to be 0, but the mask has a set bit:
     * at `m` if `i = a`;
     * at `a` if `i = m`;
     * at `i` otherwise.
   * **Part 2, case (2a): `a, m ≥ 5`.**
     * If `p = q`: at `2^a` we get `0 = 1`.
     * If `p ≠ q`: use `pair_pattern_lo p q true false`.
   * **Part 2, case (2b): exactly one low bit `l`.** Apply `lin_indep (M(p,q,l)) false true`. It yields `chi = false`, a contradiction.

3. [s3] [ELEM] Setup.
   * `hcover := s1 c hinj hGg (hcard58.trans hw.symm)` and `hL := s2 hobs`.
   * `G_mix` is nonempty because `0 < |S_mix| ≤ |G_mix|`.
   * Set `r0 := min'`, with `hr0 := min'_mem` and `hmin := min'_le`.
   * Split on `by_cases ∃ a, c.outputs a = gate r0`.

4. [s4] [LEMMA] card58_noGuess_earliestOut_shape :
   ```lean
   lemma card58_noGuess_earliestOut_shape {obs : u64 → u64} {rs : List ℕ}
       {c : Gf2Circuit (64 + digitWidth rs) 64}
       (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
       (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
       (hobsMix : (S_obs c).card + (S_mix c).card = 6)
       (hmixGe2 : 2 ≤ (S_mix c).card)
       (hmixle : (S_mix c).card ≤ (G_mix c).card)
       (hGg : (G_guess c).card = 0)
       (hcover : ∀ j : Fin (digitWidth rs), ∃ m ∈ S_guess c,
         c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))
       {r0 : Fin c.size} (hr0 : r0 ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r0 ≤ r)
       {a : Fin 64} (ha : c.outputs a = Cslib.Circuits.Wire.gate r0) :
       ∃ (m : Fin 64) (isXor : Bool) (Y : u64 → Bool), a ≠ m ∧
         ((∃ i : Fin 64, ∀ w : u64, Y w = (obs w).getLsbD i.val) ∨
          ((5 ≤ a.val ∨ 5 ≤ m.val) ∧
            ∃ (isXor' : Bool) (p q : Fin 64), ∀ w : u64,
              Y w = boolBin isXor' ((obs w).getLsbD p.val) ((obs w).getLsbD q.val))) ∧
         ∀ w : u64, w.getLsbD a.val = boolBin isXor (w.getLsbD m.val) (Y w)
   ```
   This adapts template l. 3284–3346. The pieces are:
   * `gf2_gate_nonempty_cases` and `earliestMixGate_shape_noGuessGate` (l. 2373, 2767, 2805).
   * The guess argument is `natAdd j`, which `hcover` turns into `w_m`.
   * `a ≠ m` holds by a constructor clash.
   * Branch "obs input": `Y = o_i`.
   * Branch "G_obs gate r'". Counting gives `|G_obs| = 1`, `G_const = ∅`, `|G_mix| = |S_mix| = 2`, and `|S_obs| = 4`. Then:
     * `r' = 0` by `obsGate_before_earliestMix_val_zero` (l. 2834).
     * Gate `r'` has shape `boolBin o_p o_q` by `obsGate_zero_shape` (l. 2855).
     * `a, m ∉ S_obs` and `|{0..4} \ S_obs| = 1`, so `5 ≤ a ∨ 5 ≤ m` (template l. 3312–3325).

5. [s5] [LEMMA] card58_noGuess_earliestOut_semantic :
   ```lean
   lemma card58_noGuess_earliestOut_semantic {obs : u64 → u64} (hobs : DecObsProps11 obs)
       (hxor1 : ∀ i a m : Fin 64, a ≠ m →
         ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val))
       (hxor2 : ∀ p q a m : Fin 64, a ≠ m → (5 ≤ a.val ∨ 5 ≤ m.val) →
         ¬ ∀ w : u64, ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val) =
           (w.getLsbD a.val ^^ w.getLsbD m.val))
       (a m : Fin 64) (ham : a ≠ m) (isXor : Bool) (Y : u64 → Bool)
       (hY : (∃ i : Fin 64, ∀ w : u64, Y w = (obs w).getLsbD i.val) ∨
         ((5 ≤ a.val ∨ 5 ≤ m.val) ∧
           ∃ (isXor' : Bool) (p q : Fin 64), ∀ w : u64,
             Y w = boolBin isXor' ((obs w).getLsbD p.val) ((obs w).getLsbD q.val)))
       (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor (w.getLsbD m.val) (Y w)) : False
   ```
   * **Case `and`:** evaluate at `2^a`.
   * **Case `xor`:** rewrite to `Y = w_a ⊕ w_m`.
     * `Y = o_i`: use hxor1.
     * `Y = o_p ⊕ o_q`: use hxor2.
     * `Y = o_p ∧ o_q`, both `a, m ≥ 5`: at `lo_r`, use `pair_pattern_lo` (with B6 when `p = q`).
     * `Y = o_p ∧ o_q`, one low bit `l`: use `pair_not_imp_hi_b false l p` at `seed64 r`.

6. [s6] [LEMMA] card58_noGuess_allMix_shape :
   ```lean
   lemma card58_noGuess_allMix_shape {obs : u64 → u64} {rs : List ℕ}
       {c : Gf2Circuit (64 + digitWidth rs) 64}
       (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c)
       (hinj : Function.Injective c.outputs)
       (hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)))
       (hobsMix : (S_obs c).card + (S_mix c).card = 6)
       (hmixGe2 : 2 ≤ (S_mix c).card)
       (hcover : ∀ j : Fin (digitWidth rs), ∃ m ∈ S_guess c,
         c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))
       {r0 : Fin c.size} (hr0 : r0 ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r0 ≤ r)
       (hnout : ∀ k : Fin 64, c.outputs k ≠ Cslib.Circuits.Wire.gate r0) :
       ∃ (a b u i0 m0 : Fin 64) (isXor0 isXor1 isXor2 : Bool) (f f' g g' : u64 → Bool),
         a ≠ b ∧ a ∉ S_guess c ∧ b ∉ S_guess c ∧ m0 ∈ S_guess c ∧
         (∀ k : Fin 64, (k = a ∨ k = b ∨ k ∈ S_guess c) → k ≠ u → 5 ≤ k.val) ∧
         ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
           (∃ m ∈ S_guess c, ∀ w : u64, f w = w.getLsbD m.val) ∨
           (∀ w : u64, f w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val))) ∧
         ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
           (∃ m ∈ S_guess c, ∀ w : u64, f' w = w.getLsbD m.val) ∨
           (∀ w : u64, f' w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val))) ∧
         (((∃ m ∈ S_guess c, ∀ w : u64, f w = w.getLsbD m.val) ∨
             (∀ w : u64, f w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val))) ∨
           ((∃ m ∈ S_guess c, ∀ w : u64, f' w = w.getLsbD m.val) ∨
             (∀ w : u64, f' w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val)))) ∧
         (∀ w : u64, w.getLsbD a.val = boolBin isXor1 (f w) (f' w)) ∧
         ((∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
           (∃ m ∈ S_guess c, ∀ w : u64, g w = w.getLsbD m.val) ∨
           (∀ w : u64, g w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val)) ∨
           (∀ w : u64, g w = w.getLsbD a.val)) ∧
         ((∃ i : Fin 64, ∀ w : u64, g' w = (obs w).getLsbD i.val) ∨
           (∃ m ∈ S_guess c, ∀ w : u64, g' w = w.getLsbD m.val) ∨
           (∀ w : u64, g' w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val)) ∨
           (∀ w : u64, g' w = w.getLsbD a.val)) ∧
         (∀ w : u64, w.getLsbD b.val = boolBin isXor2 (g w) (g' w))
   ```
   The proof follows template l. 3493–3523 and 3353–3398:
   * **Counting.** `S_mix_card_add_unused_le {r0}` gives `|S_mix| = 2`, `|G_mix| = 3 = size`, `G_mix = univ`, `|S_obs| = 4`, and `r0 = 0`.
   * **Outputs.** Using `R = {r0, r1}` shows gates 1 and 2 are outputs `a ≠ b`.
   * **Low bit `u`.** `{0..4} \ S_obs = {u}` (`card_sdiff_of_subset`, `card_eq_one`). Every `k ∈ {a,b} ∪ S_guess` lies outside S_obs, so if `k < 5` then `k = u`.
   * **Gate 0.** `gate0_mixed_shape` (l. 2636) together with `hcover` gives gate 0 the shape `boolBin isXor0 o_{i0} w_{m0}`.
   * **Gate 1.** `gate1_mixed_decomp` (l. 2705) classifies its arguments. Guess-use comes from `wireUsesGuess_union_iff` (l. 1947).
   * **Gate 2.** Same as gate 1, plus a 4th argument class: `gate r1` has value `w_a`.

7. [s7] [LEMMA] [CRUX] card58_noGuess_gate1_forces_lowObs :
   ```lean
   lemma card58_noGuess_gate1_forces_lowObs {obs : u64 → u64} (hobs : DecObsProps11 obs)
       (hxor1 : ∀ i a m : Fin 64, a ≠ m →
         ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val))
       (hxor2 : ∀ p q a m : Fin 64, a ≠ m → (5 ≤ a.val ∨ 5 ≤ m.val) →
         ¬ ∀ w : u64, ((obs w).getLsbD p.val ^^ (obs w).getLsbD q.val) =
           (w.getLsbD a.val ^^ w.getLsbD m.val))
       (Sg : Finset (Fin 64)) (a u i0 m0 : Fin 64) (haS : a ∉ Sg) (hm0 : m0 ∈ Sg)
       (hlow : ∀ k : Fin 64, (k = a ∨ k ∈ Sg) → k ≠ u → 5 ≤ k.val)
       (isXor0 isXor1 : Bool) (f f' : u64 → Bool)
       (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
         (∃ m ∈ Sg, ∀ w : u64, f w = w.getLsbD m.val) ∨
         (∀ w : u64, f w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val)))
       (hf' : (∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
         (∃ m ∈ Sg, ∀ w : u64, f' w = w.getLsbD m.val) ∨
         (∀ w : u64, f' w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val)))
       (hguess : ((∃ m ∈ Sg, ∀ w : u64, f w = w.getLsbD m.val) ∨
           (∀ w : u64, f w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val))) ∨
         ((∃ m ∈ Sg, ∀ w : u64, f' w = w.getLsbD m.val) ∨
           (∀ w : u64, f' w = boolBin isXor0 ((obs w).getLsbD i0.val) (w.getLsbD m0.val))))
       (hval : ∀ w : u64, w.getLsbD a.val = boolBin isXor1 (f w) (f' w)) :
       a.val < 5 ∧ isXor0 = true ∧ i0 = a
   ```
   Write `R := boolBin isXor0 o_{i0} w_{m0}`. Two facts follow from `hlow`:
   * (L1) If `a < 5`, every element of Sg is `≥ 5`.
   * (L2) Among distinct elements of `{a} ∪ Sg`, at most one is `< 5`.

   Structure the proof as `by_contra`, a core claim for a guess-using `f`, and `boolBin_comm` to handle the symmetric case.

   **AND cases** (`isXor1 = false`):
   * **A1. Some argument is `B_m`.** At `2^a` the right side is 0.
   * **A2. `R ∧ R`.**
     * `isXor0 = false`: evaluate at `2^a`.
     * `isXor0 = true`: use hxor1.
   * **A3. `R ∧ o_i`.**
     * `isXor0 = false`: evaluate at `2^a`.
     * `a ≥ 5`: use `pair_pattern_hi i j false false`.
     * `a < 5`, `i ≠ a`: use `pair_pattern_lo a i true false`.
     * `a < 5`, `i = a = i0`: at `hi_r`, `(o_a ⊕ 1) ∧ o_a = 0`. This contradicts `pair_pattern_hi a j true false`.
     * `a < 5`, `i = a ≠ i0`: use `pair_pattern_lo a i0 true false`.

   **XOR cases** (`isXor1 = true`):
   * **X1. `B_m ⊕ o_i`.** Use hxor1.
   * **X2. `B ⊕ B`.** Evaluate at `2^a`.
   * **X3. `R ⊕ R`.** Evaluate at `2^a`.
   * **X4. `R ⊕ o_j`.**
     * `isXor0 = true`: use hxor2, with its side condition supplied by L2.
     * `isXor0 = false`, `a ≥ 5`: use `pair_not_imp_hi_b false j i0` at `seed64 r`.
     * `isXor0 = false`, `a < 5`, `j ≠ a`: use `pair_pattern_lo a j true false`.
     * `isXor0 = false`, `a < 5`, `j = a`: then `o_{i0} ∧ w_{m0} = 0`. At `hi_r`, `o_{i0} = 0`, contradicting `pair_pattern_hi`.
   * **X5. `R ⊕ B_{m'}`.**
     * `isXor0 = false`: evaluate at `2^a`.
     * `m0 ≠ m'`, all three bits high: at `lo_r`, `o_{i0} = 0`. Contradiction.
     * `m0 ≠ m'`, exactly one low bit `l`: `o_{i0} = o_l` on `lo_r`.
       * If `i0 ≠ l`: use `pair_pattern_lo`.
       * If `i0 = l`: then `w_{h1} ⊕ w_{h2} = 0`, false at `2^{h1}`.
     * `m0 = m'`, giving `o_{i0} = w_a`:
       * `a ≥ 5`: evaluate at `lo_r`.
       * `a < 5`, `i0 ≠ a`: use `pair_pattern_lo`.
       * **SURVIVOR:** `a < 5`, `isXor0 = true`, `i0 = a`. This contradicts `hcon`.

8. [s8] [LEMMA] card58_noGuess_gate2_impossible :
   ```lean
   lemma card58_noGuess_gate2_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
       (Sg : Finset (Fin 64)) (a b m0 : Fin 64) (ha5 : a.val < 5) (hb5 : 5 ≤ b.val)
       (hbS : b ∉ Sg) (hSg5 : ∀ m ∈ Sg, 5 ≤ m.val) (hm0 : m0 ∈ Sg)
       (isXor2 : Bool) (g g' : u64 → Bool)
       (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
         (∃ m ∈ Sg, ∀ w : u64, g w = w.getLsbD m.val) ∨
         (∀ w : u64, g w = boolBin true ((obs w).getLsbD a.val) (w.getLsbD m0.val)) ∨
         (∀ w : u64, g w = w.getLsbD a.val))
       (hg' : (∃ i : Fin 64, ∀ w : u64, g' w = (obs w).getLsbD i.val) ∨
         (∃ m ∈ Sg, ∀ w : u64, g' w = w.getLsbD m.val) ∨
         (∀ w : u64, g' w = boolBin true ((obs w).getLsbD a.val) (w.getLsbD m0.val)) ∨
         (∀ w : u64, g' w = w.getLsbD a.val))
       (hval : ∀ w : u64, w.getLsbD b.val = boolBin isXor2 (g w) (g' w)) : False
   ```
   First, `w_a = o_a` (low5), so the argument class `w_a` reduces to `O_a`. Values at the test points:

   | point | `w_b` | `B_m` | `R` | `O_p` |
   |---|---|---|---|---|
   | `lo_r` | 0 | 0 | `o_a` | `o_p` |
   | `hi_r` | 1 | 1 | `¬o_a` | `o_p` |
   | `2^b` | 1 | 0 | 0 | — |

   **AND cases:**
   * Some argument is B: evaluate at `2^b`.
   * Some argument is O: use `pair_pattern_hi`.
   * `R ∧ R`: use `pair_pattern_lo a`.

   **XOR cases:**
   * `B ⊕ B`: evaluate at `2^b`.
   * `B ⊕ O_p`: use `pair_pattern_lo p`.
   * `B ⊕ R`: use `pair_pattern_lo a`.
   * `O_p ⊕ O_q`: if `p = q`, evaluate at `2^b`; if `p ≠ q`, use `pair_pattern_lo p q`.
   * `O_p ⊕ R`: if `p = a`, evaluate at `2^b`; otherwise use `pair_pattern_lo p a`.
   * `R ⊕ R`: evaluate at `2^b`.

9. [s9] [ELEM] Combine.
   * **5A:** apply s4, then s5 with `hL.1` and `hL.2`.
   * **5B:** apply s6, then s7, which yields `a < 5`, `isXor0 = true`, `i0 = a`. Then:
     * `a = u`.
     * `b ≥ 5` comes from `hlow b` with `b ≠ a`.
     * Every element of S_guess is `≥ 5`, because `m = u = a` would put `a ∈ S_guess`.
     * After `subst`, `hg` and `hg'` match s8 exactly. Apply s8.

## 4. Supporting Evidence
`scratch/verify_plan.py` passed every check (run 2026-12-26). The model uses obsTable11 on the seeds and symbolic `2^x` points, with unknown obs bits `≥ 5` quantified over all assignments. Results:

| check | cases | result |
|---|---|---|
| low5 on seeds | — | PASS |
| s2 part 1 | 2304 | 0 survivors |
| s2 part 2 | 24576 | 0 survivors |
| side condition of s2 part 2 is necessary | — | confirmed |
| s5 | 137728 | 0 survivors |
| s7 | 1646592 | 30 survivors |
| s8 | 46920 | 0 survivors |

All 30 s7 survivors have `a < 5`, `isXor0 = true`, `i0 = a`, and `{f, f'} = {R, B_{m0}}`.

The counting in s6 has a unique solution: `(size, |S_mix|, |G_mix|) = (3, 2, 3)`.

## 5. Adversarial
These probes were confirmed by the model:
* Dropping hguess: `o_a ∧ o_a = w_a` survives.
* Dropping hlow: `(o_1 ⊕ w_3) ⊕ o_3 = w_1` survives.
* Dropping the s2 side condition: `o_1 ⊕ o_2 = w_1 ⊕ w_2` survives.

All three hypotheses are therefore included and are proven structurally.

Further checks:
* Gate 2 reading gate 1 is covered by the 4th argument class.
* Degenerate index equalities are split explicitly.
* A constant-gate `Y` is excluded in 5A, because the earliest mixed gate's non-guess argument uses obs.

## 6. Freshness
* No prior attempts exist (§6 is empty).
* No unproved sibling is cited.
* All 7 child names are new.

## 7. Open Risks
* **s6 verbosity.** Its conclusion has 23 components, and s9's `obtain` must match their order.
* **s7 branch count.** It has about 20 leaf branches; the risk is bookkeeping only.
* **s2 weight-bound form.** The filter form needs a correct weight bound.
* **`subst` direction in s9.** It may eliminate the wrong variable when unifying `i0` and `a`.
