# Blueprint: card57_allMix_out12_outJ_D58_and_impossible
Revision: 1

## 1. Statement

Formal target (verbatim from context §2):
```lean
theorem card57_allMix_out12_outJ_D58_and_impossible {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64} (W : InvWitness obs rs c)
    {a b i₀ : Fin 64} {α₀ : Fin (digitWidth rs)}
    (hobs : DecObsProps11 obs) (hcsize : c.size = 3) (hGmix : ∀ r : Fin c.size, r ∈ G_mix c)
    (hD : digitWidth rs ≤ 58) (hJcard : (guessInIndices c).card = 57)
    (hJ : ∀ j ∈ guessInIndices c, ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
      ∀ w : u64, W.digit w j = w.getLsbD m.val)
    (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
    (ha_out : c.outputs a = Cslib.Circuits.Wire.gate ⟨1, by omega⟩)
    (hb_out : c.outputs b = Cslib.Circuits.Wire.gate ⟨2, by omega⟩)
    (hα₀ : α₀ ∉ guessInIndices c)
    (hg0 : ∀ w : u64, W.tr w (Cslib.Circuits.Wire.gate ⟨0, by omega⟩) =
      ((obs w).getLsbD i₀.val && W.digit w α₀)) :
    False
```

Plain mathematics. Notation used throughout: for `w : u64`, `w_k := w.getLsbD k.val`,
`o_i(w) := (obs w).getLsbD i.val`, `U(w) := W.digit w α₀`, `J := guessInIndices c`, `D := digitWidth rs`.
Test words: `B0 := {BitVec.ofNat 64 r.val | r : Fin 32}` (all bits `k ≥ 5` are 0),
`B1 := {BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val | r : Fin 32}` (all bits `k ≥ 5` are 1),
`2^k := BitVec.twoPow 64 k.val` (bit `j` is `decide (k = j)`), and `2^a ⊕ 2^b := BitVec.twoPow 64 a.val ^^^ BitVec.twoPow 64 b.val`.

A 3-gate GF(2) circuit with every gate mixed outputs bit `a` at gate 1 and bit `b` at gate 2; gate 0 is
`o_{i₀} ∧ U`; the 57 guess digits in `J` are copies of seed bits `w_m` (`m ≥ 5`, `m ≠ a, b`), and the
only guess digit outside `J` is `α₀` (pigeonhole from `D ≤ 58`), whose value `U` is an arbitrary
function of `w`. We show no such circuit inverts `obs`. No difference from the formal signature.

**Calibration.** This is a finite case analysis on two binary gates over at most five wire classes,
of the same nature and size as the proved sibling `oneObs_r0_extra_wire_and_forcing` plus two of its
companions (`oneObs_r1_and_impossible`, `oneObs_r1_xor_obsAnd_impossible`). It is markedly easier than
the parent: everything is fixed except the two gate operators and their input wires. It separates
naturally into three pure Boolean claims (gate-1 dichotomy, gate-2 refutation in each surviving
branch) plus circuit plumbing that already exists compiled in the parent scaffold. Notably **no use of
`lin_indep`** is needed (all linear cases die on `B0 ∪ {2^b}`), which makes this simpler than the
parent's sketch for s6 suggested.

## 2. Strategy

Separate circuit topology from Boolean reasoning. The glue (s1) uses the parent's compiled
plumbing to turn every wire feeding gate 1 / gate 2 into one of a few explicit *function classes*
(`o_i`, `w_m`, `w_a`, `U`, `o_{i₀} ∧ U`), with the gate-1 mixing hypothesis reduced to "one input of
gate 1 is `o_i` or `o_{i₀} ∧ U`". Then three circuit-free lemmas finish: (s2) gate 1 = `w_a` forces
either **(α)** `U = w_a ⊕ o_{i₁}` or **(β)** `o_{i₀} ∧ U = w_a ⊕ w_m`; (s3) in case α no gate 2 computes
`w_b`; (s4) in case β no gate 2 computes `w_b`. Every refutation evaluates at one explicit test word:
a `B1` point (where all high bits are 1, so `w_a = w_b = 1`) chosen via a `pair_xy_B1` field, a `B0`
point (high bits 0) chosen via `pair_xy_B0`, or one of `2^a`, `2^b`, `2^a ⊕ 2^b`. The difficulty is
distributed over s2–s4 (no `[CRUX]`); the case structure is adapted from the parent blueprint
`nodes/card57_allMix_impossible/scratch/blueprint.md` step s6, simplified (no `lin_indep`, all of s2 on `B1`).

## 3. Proof

### Bit facts used everywhere (proved inline wherever needed; all names probed)
- (F0) For `r : Fin 32`, `k : Fin 64`, `5 ≤ k.val`: `(BitVec.ofNat 64 r.val).getLsbD k.val = false`.
  Proof: `BitVec.getLsbD_ofNat` gives `decide (k < 64) && r.val.testBit k`; `r.val < 32 = 2^5 ≤ 2^k`
  (`Nat.pow_le_pow_right`), so `Nat.testBit_lt_two_pow` gives `false`. (Compiled as `hofNat_false` in
  the parent scaffold.)
- (F1) Same hypotheses: `(BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true`
  (`BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`, F0; compiled as `hallOnes_xor_true`).
- (F2) `(BitVec.twoPow 64 k.val).getLsbD j.val = decide (k.val = j.val)` (`BitVec.getLsbD_twoPow`, `k.isLt`).
  Hence for `k ≠ j` it is `false` and for `j = k` it is `true`.
- (F3) For `a ≠ b`: at `2^a ⊕ 2^b`, bit `a` = bit `b` = `true`, bit `t` = `false` for `t ≠ a, b`
  (`BitVec.getLsbD_xor` + F2).
- Pair fields of `DecObsProps11` (`hobs.pair_11_B0 i j`, `pair_00_B0`, `pair_01_B0 i j (i ≠ j)`,
  `pair_11_B1`, `pair_00_B1`, `pair_01_B1`) each return `r : Fin 32` with two obs bits prescribed at the
  `B0` / `B1` word of `r`. Only `pair_11_B0`, `pair_01_B0`, `pair_11_B1`, `pair_00_B1` are used.

### Steps

1. [s1] [ELEM] Circuit plumbing: classify gate inputs and reduce to s2–s4.

   All ingredients exist **compiled** as `have`s in `nodes/card57_allMix_impossible/proof_scaffold.lean`
   (and in the parent sketch in context §3): `hwire_gate_lt`, `hgf2_nonempty`, `hinput_class`,
   `htr_out`, `htr_obs`, `htr_guess`. Copy them verbatim (with `W` now a hypothesis instead of a `let`;
   `htr_out` is proved from `W.eval_eq` exactly as in the parent).

   (a) **Pigeonhole** `hpig : ∀ j : Fin D, j ∉ J → j = α₀`. Suppose `j ∉ J`, `j ≠ α₀`. Then
   `j ∉ insert α₀ J` (`Finset.mem_insert`), so by `Finset.card_insert_of_notMem` twice,
   `(insert j (insert α₀ J)).card = 57 + 1 + 1 = 59`; but `Finset.card_le_univ` and `Fintype.card_fin`
   give `≤ D ≤ 58`. `omega`.

   (b) **Gate-0 value**: `hg0`. **Gate-1 value**: `W.tr w (gate ⟨1,_⟩) = w_a` by `htr_out w a` and `ha_out`.

   (c) **Classification of a wire `v` with `∀ k, v = gate k → k.val < 1`** (inputs of gate 1).
   Let `f := fun w => W.tr w v`. Then `Cls1 f` holds, where
   `Cls1 f := (∃ i, ∀ w, f w = o_i w) ∨ (∃ m, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w, f w = w_m) ∨ (∀ w, f w = U w) ∨ (∀ w, f w = (o_{i₀} w && U w))`,
   and moreover `wireUsesObs c v → (∃ i, ∀ w, f w = o_i w) ∨ (∀ w, f w = (o_{i₀} w && U w))`.
   Proof by `cases v`:
   - `v = input idx`, `hinput_class idx`:
     - `idx = Fin.castAdd D i`: `htr_obs` gives `f = o_i` (class 1).
     - `idx = Fin.natAdd 64 j`: `htr_guess` gives `f w = W.digit w j`. If `j ∈ J`, `hJ j` gives
       `m` with `5 ≤ m, m ≠ a, m ≠ b, W.digit w j = w_m` (class 2). If `j ∉ J`, `hpig` gives `j = α₀`
       (class 3). In both sub-cases `wireUsesObs c v` is false: `wireSupport_input` makes the support
       `{Fin.natAdd 64 j}`, whose value `64 + j.val ≥ 64` (`Fin.val_natAdd`), contradicting `< 64`.
   - `v = gate k`: `k.val < 1` so `k = ⟨0, _⟩` (`Fin.ext`), and `hg0` gives class 4.

   (d) **Gate 1.** `hGmix ⟨1,_⟩` unfolds (`Finset.mem_filter`) to `wireUsesObs ∧ wireUsesGuess` of
   `gate ⟨1,_⟩`. `hgf2_nonempty ⟨1,_⟩ (Or.inl _)` gives `isXor₁`, wires `u, u'` with gate indices `< 1`,
   `wireSupport (gate 1) = wireSupport u ∪ wireSupport u'`, and the trace equation. With (b):
   `∀ w, w_a = boolBin isXor₁ (W.tr w u) (W.tr w u')`. The obs index `t < 64` in the support of gate 1
   lies in `wireSupport u` or `wireSupport u'` (`Finset.mem_union`), so `u` or `u'` uses obs. If it is `u'`,
   swap using `boolBin isXor x y = boolBin isXor y x` (compiled `hboolBin_comm`). Now apply (c) to `u`
   (obs-using part, giving the 2-way `hf`) and to `u'` (giving the 4-way `hg`) and call **s2** with
   `f := W.tr · u`, `g := W.tr · u'`, `U := fun w => W.digit w α₀`.

   (e) **Gate 2.** `hgf2_nonempty ⟨2,_⟩` (from `hGmix`) gives `isXor₂`, wires `v, v'` with gate indices
   `< 2` and `∀ w, w_b = boolBin isXor₂ (W.tr w v) (W.tr w v')` (via `htr_out w b`, `hb_out`).
   Each of `v, v'` is an input (classified as in (c)), `gate ⟨0,_⟩` (value `o_{i₀} ∧ U`), or
   `gate ⟨1,_⟩` (value `w_a`, by (b)); `k.val < 2` gives `k.val = 0 ∨ k.val = 1`.
   - In case **α** (s2's left disjunct, `i₁`, `hU`): feed **s3**. The class `w_a` is put in s3's
     "`w_m`" class with `m := a` (`5 ≤ a`, `a ≠ b`); `hJ`'s `m` satisfies `5 ≤ m, m ≠ b`.
   - In case **β** (s2's right disjunct, `m`, `hβ`): feed **s4**, where `w_a` is its own class.
   No mixing fact about gate 2 is needed.

2. [s2] [LEMMA] andOut12_gate1_dichotomy : gate 1 equal to `w_a` forces case α or case β.
   ```lean
   theorem andOut12_gate1_dichotomy {obs : u64 → u64} (hobs : DecObsProps11 obs)
       {a b i₀ : Fin 64} (U f g : u64 → Bool) (isXor : Bool) (ha : 5 ≤ a.val)
       (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
         (∀ w : u64, f w = ((obs w).getLsbD i₀.val && U w)))
       (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
         (∀ w : u64, g w = U w) ∨
         (∀ w : u64, g w = ((obs w).getLsbD i₀.val && U w)))
       (heq : ∀ w : u64, w.getLsbD a.val = boolBin isXor (f w) (g w)) :
       (∃ i₁ : Fin 64, ∀ w : u64, U w = (w.getLsbD a.val ^^ (obs w).getLsbD i₁.val)) ∨
       (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ a ∧ m ≠ b ∧
         ∀ w : u64, ((obs w).getLsbD i₀.val && U w) = (w.getLsbD a.val ^^ w.getLsbD m.val))
   ```
   **Proof.** Every refutation is at a `B1` word `w = allOnes ^^^ ofNat r`, where `w_a = true` (F1) and
   every `w_m = true` for `m ≥ 5`. Split `isXor` and the classes (2 × 4 × 2 = 16 cases):
   - `isXor = false` (`boolBin` is `&&`):
     - `f = o_i`: take `r` from `hobs.pair_00_B1 i i` (`o_i(w) = false`): `true = (false && g w) = false`.
     - `f = o_{i₀} ∧ U`: `pair_00_B1 i₀ i₀`: `true = ((false && U w) && g w) = false`.
   - `isXor = true` (`boolBin` is `^^`):
     - `(o_i, o_j)`: `pair_00_B1 i j`: `true = (false ^^ false)`. (Works for `i = j`.)
     - `(o_i, w_m)`: `pair_11_B1 i i`: `true = (true ^^ true) = false` (`w_m = true` by F1, `5 ≤ m`).
     - `(o_i, U)`: **case α** with `i₁ := i`: from `w_a = (o_i ^^ U)` get `U = (w_a ^^ o_i)` (case on the
       three Booleans, or `Bool.xor_comm` + `Bool.xor_assoc` + `Bool.xor_self`).
     - `(o_i, o_{i₀} ∧ U)` and `(o_{i₀} ∧ U, o_i)`: `pair_00_B1 i₀ i`: `true = (false ^^ (false && U))`.
     - `(o_{i₀} ∧ U, w_m)`: **case β** with this `m` (it carries `5 ≤ m, m ≠ a, m ≠ b`): from
       `w_a = (X ^^ w_m)` with `X := o_{i₀} && U` get `X = (w_a ^^ w_m)`.
     - `(o_{i₀} ∧ U, U)`: `pair_11_B1 i₀ i₀`: `true = ((true && U) ^^ U) = false`.
     - `(o_{i₀} ∧ U, o_{i₀} ∧ U)`: `pair_00_B1 i₀ i₀` (any `B1` word works): `true = (X ^^ X) = false`.
   All 16 cases verified mechanically for arbitrary obs (§4, `symbolic_check.py`, `plan_check.py`).
   **Why massively easier than the parent goal:** no circuit, no witness `W`, no `rs`; it is a one-gate,
   16-case Boolean case analysis on `B1` words only.

3. [s3] [LEMMA] andOut12_alpha_gate2_impossible : in case α no gate computes `w_b`.
   ```lean
   theorem andOut12_alpha_gate2_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
       {a b i₀ i₁ : Fin 64} (U f g : u64 → Bool) (isXor : Bool)
       (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
       (hU : ∀ w : u64, U w = (w.getLsbD a.val ^^ (obs w).getLsbD i₁.val))
       (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, f w = w.getLsbD m.val) ∨
         (∀ w : u64, f w = U w) ∨
         (∀ w : u64, f w = ((obs w).getLsbD i₀.val && U w)))
       (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, g w = w.getLsbD m.val) ∨
         (∀ w : u64, g w = U w) ∨
         (∀ w : u64, g w = ((obs w).getLsbD i₀.val && U w)))
       (heq : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) : False
   ```
   **Proof.**
   - **`isXor = false` (AND).** `w_b = f w && g w`, so it suffices to find `w` with `w_b = true`,
     `f w = false` (only `hf` is analysed; `g` arbitrary):
     - `f = o_i`: `B1` word from `pair_00_B1 i i` (`w_b = true` by F1, `o_i = false`).
     - `f = w_m` (`m ≠ b`): `w := 2^b` (`w_b = true`, `w_m = false` by F2).
     - `f = U`: `B1` word from `pair_11_B1 i₁ i₁`: `U = (w_a ^^ o_{i₁}) = (true ^^ true) = false`.
     - `f = o_{i₀} ∧ U`: `B1` word from `pair_00_B1 i₀ i₀`.
   - **`isXor = true` (XOR).** Evaluate only on `S_b := B0 ∪ {2^b}`. On `S_b`: `w_b = false` on `B0`
     (F0, `5 ≤ b`) and `w_b = true` at `2^b` (F2); and `w_a = false` and `w_m = false` for every `m ≥ 5`,
     `m ≠ b` (F0 on `B0`; F2 at `2^b` using `a ≠ b`, `m ≠ b`). Hence on `S_b` each class reduces
     (pointwise, `∀ w ∈ S_b`) to:
     `o_i ↦ o_i`; `w_m ↦ false`; `U ↦ o_{i₁}` (by `hU`); `o_{i₀} ∧ U ↦ Q := o_{i₀} ∧ o_{i₁}`.
     So `w_b` agrees on `S_b` with `F ^^ G`, `F, G ∈ {o_p, false, Q}`, i.e. with one of the shapes
     - (Z) `false` (from `false⊕false`, `Q⊕Q`): contradiction at `2^b` (`true = false`);
     - (P) `o_p` (from `o_p⊕false` either order): `B0` word of `pair_11_B0 p p`: `false = true`;
     - (X) `o_p ^^ o_q`: if `p = q` it is `false` everywhere, contradiction at `2^b`; if `p ≠ q`, `B0`
       word of `pair_01_B0 p q`: `false = (false ^^ true)`;
     - (Q) `o_{i₀} && o_{i₁}` (from `false⊕Q` either order): `B0` word of `pair_11_B0 i₀ i₁`;
     - (QX) `(o_{i₀} && o_{i₁}) ^^ o_l` (from `Q⊕o_l` either order): if `i₀ ≠ l`, `B0` word of
       `pair_01_B0 i₀ l` gives `(false && _) ^^ true = true ≠ false`; if `i₀ = l` and `i₁ ≠ l`,
       `pair_01_B0 i₁ l` gives `(_ && false) ^^ true = true`; if `i₀ = i₁ = l`, the shape is
       `(o_l && o_l) ^^ o_l = false` everywhere, contradiction at `2^b`.
     The 4 × 4 class pairs map to shapes as: `(o_i,o_j)→X`, `(o_i,w_m)→P`, `(o_i,U)→X(i,i₁)`,
     `(o_i,Q)→QX(l=i)`, `(w_m,w_m')→Z`, `(w_m,U)→P(i₁)`, `(w_m,Q)→Q`, `(U,U)→X(i₁,i₁)`, `(U,Q)→QX(l=i₁)`,
     `(Q,Q)→Z`, plus the mirrored orders (identical by `Bool.xor_comm`).
     *Formalization hint:* prove a local reduction `hred : ∀ φ, Cls φ → (∀ r : Fin 32, φ (ofNat r) = shape(ofNat r)) ∧ φ (2^b) = shape(2^b)`
     with `shape ∈ {o_p, false, Q}` as a 3-way disjunction, then do the 3 × 3 split.
   All 256 (i₁ pattern × f × g × op) cases verified for arbitrary obs (§4).
   **Why massively easier:** circuit-free, `U` fully determined by `hU`, one gate, test words only from
   `B0`, `B1`, `2^b`.

4. [s4] [LEMMA] andOut12_beta_gate2_impossible : in case β no gate computes `w_b`.
   ```lean
   theorem andOut12_beta_gate2_impossible {obs : u64 → u64} (hobs : DecObsProps11 obs)
       {a b i₀ m : Fin 64} (U f g : u64 → Bool) (isXor : Bool)
       (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hab : a ≠ b)
       (hm : 5 ≤ m.val) (hma : m ≠ a) (hmb : m ≠ b)
       (hβ : ∀ w : u64, ((obs w).getLsbD i₀.val && U w) = (w.getLsbD a.val ^^ w.getLsbD m.val))
       (hf : (∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
         (∃ m' : Fin 64, 5 ≤ m'.val ∧ m' ≠ a ∧ m' ≠ b ∧ ∀ w : u64, f w = w.getLsbD m'.val) ∨
         (∀ w : u64, f w = w.getLsbD a.val) ∨
         (∀ w : u64, f w = U w) ∨
         (∀ w : u64, f w = ((obs w).getLsbD i₀.val && U w)))
       (hg : (∃ i : Fin 64, ∀ w : u64, g w = (obs w).getLsbD i.val) ∨
         (∃ m' : Fin 64, 5 ≤ m'.val ∧ m' ≠ a ∧ m' ≠ b ∧ ∀ w : u64, g w = w.getLsbD m'.val) ∨
         (∀ w : u64, g w = w.getLsbD a.val) ∨
         (∀ w : u64, g w = U w) ∨
         (∀ w : u64, g w = ((obs w).getLsbD i₀.val && U w)))
       (heq : ∀ w : u64, w.getLsbD b.val = boolBin isXor (f w) (g w)) : False
   ```
   Call a class *non-U* if it is one of `o_i`, `w_{m'}`, `w_a`, `o_{i₀} ∧ U` (classes 1, 2, 3, 5).
   **Proof.**
   - **`isXor = false` (AND).** *Factor fact:* a non-U class `φ` admits `w` with `w_b = true`, `φ w = false`:
     `o_i`: `B1` word of `pair_00_B1 i i`; `w_{m'}`: `2^b` (`m' ≠ b`); `w_a`: `2^b` (`a ≠ b`);
     `o_{i₀} ∧ U`: `2^b`, since `hβ` at `2^b` gives `o_{i₀} ∧ U = (w_a ^^ w_m) = (false ^^ false) = false`.
     If `f` is non-U, apply the factor fact to `f` (`w_b = f && g`); if `f = U` and `g` is non-U, apply it
     to `g` (`Bool.and_comm`). If `f = g = U`, then `w_b = (U && U) = U` for all `w`; `hβ` at `2^a`:
     `o_{i₀} && U(2^a) = o_{i₀} && (2^a)_b = o_{i₀} && false = false`, but RHS `= (true ^^ false) = true`
     (F2: `a ≠ b`, `m ≠ a`).
   - **`isXor = true` (XOR).**
     - *Both non-U.* On `S_b = B0 ∪ {2^b}`: `w_{m'}`, `w_a` vanish (F0, F2 with `m' ≠ b`, `a ≠ b`) and
       `o_{i₀} ∧ U = w_a ^^ w_m` vanishes (`hβ`, `5 ≤ m`, `m ≠ b`). So each non-U class reduces on `S_b` to
       `o_p` or `false`, and `w_b` agrees on `S_b` with shape (Z), (P) or (X) of s3 — refuted exactly as there.
     - *Both U.* `w_b = (U ^^ U) = false`; contradiction at `2^b`.
     - *Exactly one U.* By `Bool.xor_comm` assume `g = U` and `f` non-U; `heq` gives
       `∀ w, U w = (w_b ^^ f w)`. Substitute into `hβ`: `∀ w, (o_{i₀} && (w_b ^^ f w)) = (w_a ^^ w_m)`.
       - `f = o_{i₂}`: `B0` word of `pair_11_B0 i₀ i₂`; there `w_a = w_b = w_m = false` (F0) so
         `(true && (false ^^ true)) = true ≠ false`.
       - `f = w_{m'}` (`m' ≠ a`, `m' ≠ b`): at `2^a`: `w_b = w_{m'} = w_m = false`, `w_a = true`, so
         `(o && (false ^^ false)) = false ≠ (true ^^ false)`.
       - `f = w_a`: at `2^a ⊕ 2^b` (F3; `m ≠ a, b`): `w_a = w_b = true`, `w_m = false`:
         `(o && (true ^^ true)) = false ≠ (true ^^ false) = true`.
       - `f = o_{i₀} ∧ U`: then `U w = (w_b ^^ (o_{i₀} && U w)) = (w_b ^^ w_a ^^ w_m)` by `hβ`. At
         `2^a ⊕ 2^b`: `U = (true ^^ true ^^ false) = false`, so `hβ` gives `false = (true ^^ false) = true`.
   All 162 (f × g × op) cases verified for arbitrary obs (§4).
   **Why massively easier:** circuit-free, one gate, explicit test words; the only freedom is one
   function `U` constrained by `hβ`.

5. [s5] [ELEM] Assembly. In s1(d), s2 yields α or β; s1(e) produces the classes for gate 2 and s3
   (case α) or s4 (case β) returns `False`. Hypothesis bookkeeping: s3 needs `ha hb hab hU`; s4 needs
   `ha hb hab` and `hm hma hmb hβ` from s2's output.

## 4. Supporting Evidence & Positive Test Cases

[EVIDENCE 1] `scratch/symbolic_check.py` (obs-independent). Model: obs indices range over `{0,1,2,3}`
(realises every equality pattern among ≤ 4 symbolic indices), `i₀ = 0`; high-bit labels `a, b, m, m2`.
A case is refuted at a test point iff for every value of the obs bits not fixed by the chosen pair
field, and every value of `U` at that point, the hypotheses fail. Result:
- s2: all 16 shapes × index patterns: exactly the (O i, U) XOR cases survive (→ α, implication
  `U = w_a ⊕ o_i` verified by truth table) and (G0, M) XOR (→ β, `o_{i₀}∧U = w_a ⊕ w_m` verified);
  all others refuted.
- s3: all 256 cases refuted. s4: all 162 cases refuted.
- Negative controls: gate-1 pairs `(w_m, U)` XOR and `(U, U)` AND are NOT pointwise refutable — this
  is exactly why s2 requires one input of gate 1 to be `o_i` or `o_{i₀} ∧ U` (gate-1 mixing).

[EVIDENCE 2] `scratch/plan_check.py`: re-checks the **specific** test word named in §3 for every case
(s2 all on `B1`; s3 AND factors; S_b collapse for s3 and s4; the five S_b shapes Z/P/X/Q/QX with every
index-equality pattern; every s4 case). Output: `PLAN CHECK PASSED`.

[EVIDENCE 3] `scratch/real_obs_check.py` on the bit-exact `decorationObs 1 1` (copied model
`scratch/obsmodel.py`, from the sibling `card57_allMix_gate0Out_D58_impossible`). Test set
`T = B0 ∪ B1 ∪ {2^a, 2^b, 2^a⊕2^b}`; `U` arbitrary pointwise. For `(a,b) ∈ {(5,6),(63,5),(40,33)}` and
`i₀ ∈ {0,9,...,63}`: gate-1 configurations surviving on `T` are exactly the 64 `(o_i, U)` XORs plus
(for some `i₀`) `(o_{i₀}∧U, w_m)` XOR, i.e. α and β; **0 realisable (gate 1, gate 2) pairs**
(`TOTAL REALISABLE 0`), even without a mixing constraint on gate 2.

Small worked instance (s4, `f = w_a` one-U case): `w := 2^a ⊕ 2^b`, `a=5, b=6, m=7`: `w_5 = w_6 = 1`,
`w_7 = 0`; `U = w_b ⊕ w_a = 0`, `hβ`: `o_{i₀} ∧ 0 = 0` vs `w_5 ⊕ w_7 = 1`. Contradiction.

[MATHLIB] `#check` probe (`scratch/probe.lean`, valid): `Finset.card_insert_of_notMem`,
`Finset.card_le_univ`, `Fintype.card_fin`, `BitVec.getLsbD_twoPow` (`= decide (i < w) && decide (i = j)`),
`BitVec.getLsbD_xor`, `BitVec.getLsbD_ofNat`, `BitVec.getLsbD_allOnes`, `Nat.testBit_lt_two_pow`,
`Bool.xor_comm`, `Cslib.Circuits.Program.wireSupport_input`, `inputWires_natAdd`, `inputWires_castAdd`,
`Cslib.Circuits.Program.trace_input`, `Cslib.Circuits.Program.lines_eval`, `Finset.card_le_card`.

## 5. Adversarial Refutation & Falsification Attempts

- [FALSIFY-ATTEMPT 1] Drop the gate-1 mixing reduction: `(w_m, U)` XOR at gate 1 gives
  `U = w_a ⊕ w_m`, which is consistent pointwise (negative control). Avoided: s1(c)/(d) proves the
  obs-using input of gate 1 is `o_i` or gate 0, since guess inputs have support `{natAdd 64 j}` ≥ 64.
- [FALSIFY-ATTEMPT 2] Gate 2 is **not** assumed mixed in s3/s4; the check confirms nothing survives
  without it (so no hidden reliance). `(U, U)` AND at gate 2 in case β dies at `2^a` via `hβ`.
- [FALSIFY-ATTEMPT 3] Index coincidences: `i = j`, `i₁ = i₀`, `p = q`, `l = i₀ = i₁`: each handled
  explicitly (shape X with `p = q` and QX with `i₀ = i₁ = l` are the constant `false`, killed at `2^b`);
  `pair_01_*` is only invoked with a proved inequality.
- [FALSIFY-ATTEMPT 4] `m' = m` in s4 (gate 2 reads the same seed bit as β): allowed, label `m2` vs
  `m` both checked; one-U `f = w_m` uses only `m ≠ a, b`.
- [FALSIFY-ATTEMPT 5] `m = a` in s3's `w_m` class (this is how `w_a` enters): every s3 argument uses only
  `5 ≤ m`, `m ≠ b`. In s4 `w_a` must stay separate because the one-U case `f = w_{m'}` needs `m' ≠ a`
  (at `2^a` with `m' = a` we would get `U = w_b ⊕ w_a = 1` and no contradiction there; the separate
  `w_a` case uses `2^a ⊕ 2^b` instead).
- [FALSIFY-ATTEMPT 6] `D = 57`: impossible since `J ∪ {α₀}` has 58 elements; pigeonhole (s1a) only
  needs `D ≤ 58`. If `D` were 59 the classification would fail (a second free digit) — but `hD` excludes it.
- [FALSIFY-ATTEMPT 7] Is `U` perhaps forced constant so that some case collapses differently? No: the
  real-obs check treats `U` as completely free pointwise and still finds 0 realisable circuits.

## 6. Freshness & Anti-Recycling Audit

§5/§6 of context: 0 prior attempts, no retired decompositions. s2, s3, s4 are new, circuit-free
lemmas, not restatements of any sibling (`card57_allMix_gate0Out_D58_impossible`,
`card57_allMix_out12_inJ_impossible`, `card57_allMix_out12_outJ_D58_xor_impossible` all have different
gate-0 shapes and remain unproved; none is cited or depended upon). §10 proved lemmas do not cover these
Boolean facts. No step cites an unproved node.

## 7. Open Risks

- s1 is tagged `[ELEM]` because its code exists compiled in the parent scaffold; the risk is only
  adaptation (`W` is a binder here, `c.size = 3` given as `hcsize`, `Fin` literals `⟨1, by omega⟩`
  must match `ha_out`'s). If the `Fin c.size` proof terms cause friction, use `Fin.ext` / `rfl`
  (proof irrelevance makes `⟨1, p⟩ = ⟨1, q⟩` definitional).
- `simp` rewrites `getLsbD` to `[·]` notation (noted by the parent prover): `rw` the obs-bit facts
  from the pair fields before calling `simp`.
- In s3/s4 the S_b reduction must be stated pointwise on `B0` words and on `2^b` separately (or with a
  disjunctive membership predicate); a sloppy version that claims `w_a = false` for all `w` is false.
