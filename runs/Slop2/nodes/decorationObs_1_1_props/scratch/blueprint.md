# Blueprint: decorationObs_1_1_props
Revision: 1

## 1. Statement

Target (verbatim from context §2):
```lean
theorem decorationObs_1_1_props : DecObsProps11 (decorationObs 1 1)
```
`DecObsProps11` is the 8-field structure in the parent scaffold's definitions block
(`nodes/decoration_seed_1_1_3_2pow58_impossible/proof_scaffold.lean`, lines 77-114).
Write `obs := decorationObs 1 1`, so `obs w = decorationSeed w 1 1`, and
`T[r] := obs (seed64 r)` for `r : Fin 64`. Then the fields say:

1. `low5`: for every `w` and `j < 5`, bit `j` of `obs w` equals bit `j` of `w`.
2. `lin_indep`: there is no nonzero GF(2) combination of at most 6 of the 66 columns
   `obs_0, ..., obs_63, 1, v_hi` that vanishes on the 64 seeds `seed64 r`. Here `v_hi(r) = [32 ≤ r]`.
3. and 4. `pair_pattern_lo/hi`: any two distinct output bits take all 4 value patterns on the
   seeds `0..31`, and also on the seeds `allOnes ^^^ 0..31`.
5. `pair_not_imp_hi_b`: for all `b, l, i` there is a seed with `o_l ⊕ b ⊕ [32≤r] = 1` and `o_i = 0`.
6. `triple_not_imp_hi`: for all `c, d, i` there is a seed with `o_c ⊕ o_d ⊕ [32≤r] = 1` and `o_i = 0`.
7. `triple_and_xor_not_zero`: for all `i` and `p ≠ q` there is a seed with `o_i = 1` and `o_p ≠ o_q`.
8. `triple_and_sep6`: for all `i, p, q`, either some seed in `seed64` has `o_i = o_p = o_q = 1`, or none of the
   6 seeds `sep6 t` has `o_i = o_p = o_q = 1`.

This plan proves exactly the formal statement. Nothing is weakened.

**Calibration.** This is a finite computational certificate, not a theorem with ideas in it. The direct
template is `decorationSeed_empirical_props : DecObsProps (decorationObs 1 0)` in
`Minecraft/Decoration/Example_1_0.lean` (lines 445-1156, about 700 lines), which compiles in the repo
with the same techniques: `decide +kernel` evaluation of `decorationSeed` on 64 seeds in four
16-seed batches, a dual-basis certificate for `lin_indep`, and `orMaskList` all-ones certificates for
the `∀∃` table facts. The `(1,1)` version is the same size or a little easier for `lin_indep`,
because the `(1,1)` observation matrix is invertible. That means no non-pivot columns, so there is no
`u62Cert` case analysis. It is a little larger for the table facts: three facts have two free indices
(4096 passes each) instead of one (64 passes). The work splits into four separable pieces:
evaluation, linear algebra, table bit facts, and the 6 `sep6` evaluations. A short algebraic `low5`
argument and the transport/assembly stay inline.

## 2. Strategy

Use proof by reflection on precomputed tables. Store `obsTable11[r] = decorationObs 1 1 (seed64 r)`
and `sep6Obs11[t] = decorationObs 1 1 (sep6 t)` as literal `Vector u64` tables. These tables are the
only place `decorationSeed` is evaluated: `obsTable11_eq` and `sep6Obs11_eq` check them by
`decide +kernel`. Every other field is first proved about the table alone (`obsTable11_lin_indep`,
`obsTable11_bit_facts`) and then moved to `decorationObs 1 1` by rewriting with the evaluation
lemmas. `low5` comes from the existing 2-adic lemma `decorationSeed_xor_mask_setWidth` at `k = 0`,
since the mask is `16·1 + 16·1 = 32`, whose bits `0..4` are all zero.

The difficulty is spread out, so there is no `[CRUX]`. Each child is a bounded mechanical adaptation
of a block of `Example_1_0.lean`. The only real risk is kernel time in `[s5]`; mitigations are in
Section 7.

## 3. Proof

### Shared definitions this node adds (definitions block of this node's scaffold)

These two tables are needed by the child statements and must go in the definitions block. Values were
computed by `scratch/verify_props11.py` from a Python port of `Minecraft/Reference.lean`. They agree
with the parent's `findings.md`.

```lean
/-- `obsTable11[r] = decorationObs 1 1 (seed64 r)` for `r = 0, …, 63`. -/
def obsTable11 : Vector u64 64 := #v[
  0xa7b093feab808800#64, 0x85f052765e32b1c1#64, 0xff4313730d9dcc62#64, 0x736ccb7d7e8c6843#64,
  0x2e6a36b6793d3444#64, 0x091f2922fdff7f85#64, 0xdc7e808089bf2326#64, 0x4374c503d90300e7#64,
  0x36b962794f64c488#64, 0xbe946b917436a709#64, 0xa0437bb400f8106a#64, 0x01e793f8011880ab#64,
  0xc911bc4a6b27370c#64, 0xc56dd6371458f08d#64, 0x5e8c79d871d5c9ce#64, 0x0e407956f71fad4f#64,
  0x59de1881162451f0#64, 0xc8f0f26a1f03fe71#64, 0xfa640f7194df72f2#64, 0xca11a811d11d6f53#64,
  0x424e9d2193efe074#64, 0x3f8008200984dcd5#64, 0xf2964b94f96d1096#64, 0x6a848e6b4a16eb97#64,
  0x75865ae21d468258#64, 0x5a866b6fe41f3099#64, 0x86d80a8b1ca8de5a#64, 0x06b295b2357f131b#64,
  0xd789af144512dfbc#64, 0x9899503d364de9bd#64, 0x8a379409942efade#64, 0xfe791cea328539bf#64,
  0x047c8f328c29847f#64, 0x7c9a31040fd6ef9e#64, 0xc2d175876a55ff3d#64, 0x9b481da7e8f78e1c#64,
  0x465cff9cecc7b0bb#64, 0x05abec49f791e7da#64, 0x4f805b8075a0e3d9#64, 0xb991f682c5371918#64,
  0x6f5e0941f1ba3337#64, 0x8a7a0566e34fb376#64, 0xaa49a43528f8e055#64, 0x483efee328fcce74#64,
  0x27bd9e28200d5993#64, 0x4d64ec363ca0df32#64, 0x5c8c3796a6f2c871#64, 0xc02643747a280a70#64,
  0x748a3353a0d8be8f#64, 0x1d14c2dd2a858b2e#64, 0x4329c50e47b906cd#64, 0x5d3120b7d592cacc#64,
  0x41e9c91fa9007fab#64, 0x2c5e65e3a8a51cca#64, 0xef242f8fe5b3db49#64, 0xda0f97327e675988#64,
  0x9e80149f0cc32287#64, 0xc938f0824f0c84a6#64, 0xe959d6ac40814c05#64, 0x2eb31e808e0f8404#64,
  0x06ab6ce64afa1c23#64, 0xa62bc97d417672e2#64, 0xa97ffd06835b10e1#64, 0xaeb59e2ee1f8a540#64
]

/-- `sep6Obs11[t] = decorationObs 1 1 (sep6 t)` for `t = 0, …, 5`. -/
def sep6Obs11 : Vector u64 6 := #v[
  0x683842ecc1def541#64, 0xc62127be0350b560#64, 0xc6c4a914500d5020#64,
  0x91b99eb6655a9da1#64, 0x8e353bdc39ec48a0#64, 0xc8b15c3c21af2b83#64
]
```
(`seed64` and `sep6` are already in the inherited parent definitions block.)

### Steps

1. [s1] [ELEM] decorationObs11_low5 : `∀ (w : u64) (j : ℕ), j < 5 → (decorationObs 1 1 w).getLsbD j = w.getLsbD j`.

   This copies `decorationObs_xor16_low5` and `decorationObs_low_lt4` from `Example_1_0.lean`
   (lines 615-635), with mask `32` in place of `16`.
   - `h := decorationSeed_xor_mask_setWidth w 1 1 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)`.
     Its hypotheses are `2 ^ 0 ∣ (1 : u64).toNat`. Since `2 ^ 0` reduces to `1`, `Nat.one_dvd _` closes
     them, exactly as in the template. Its type is
     `(decorationSeed w 1 1 ^^^ (16 * 1 + 16 * 1)).setWidth (0 + 5) = w.setWidth (0 + 5)`.
   - `hm : (16 * 1 + 16 * 1 : u64) = 32#64 := by decide`, then `rw [hm] at h`.
   - `hb := congrArg (fun v => v.getLsbD j) h`. With `hj5 : j < 0 + 5` from `omega`,
     `simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true, Bool.true_and] at hb`
     leaves `((decorationSeed w 1 1).getLsbD j ^^ (32#64).getLsbD j) = w.getLsbD j`.
   - `h32 : ∀ j : Fin 5, (32#64 : u64).getLsbD j.val = false := by decide`. This holds because
     `32 = 0b100000` has bits 0-4 clear. Rewrite with `h32 ⟨j, hj⟩` and `Bool.xor_false`.
   - `decorationObs 1 1 w` is definitionally `decorationSeed w 1 1` (`@[expose] def`), so `exact hb`
     works, or use `show` first.

2. [s2] [LEMMA] obsTable11_eq : `∀ r : Fin 64, decorationObs 1 1 (seed64 r) = obsTable11[r]`.

   Proof sketch: copy `obsTable_eq_00_16 … obsTable_eq_48_64` and `obsTable_eq` from
   `Example_1_0.lean`, lines 556-601. Define the batch index
   `obsBatchIdx11 (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 := ⟨base + r.val, _⟩`.
   Prove four lemmas
   `∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 base _ r)) = obsTable11[obsBatchIdx11 base _ r]`
   for `base ∈ {0, 16, 32, 48}`, each by `decide +kernel`. Then case-split `r.val < 16 / < 32 / < 48`,
   rewrite `r = obsBatchIdx11 base _ ⟨r.val - base, _⟩` with `Fin.ext` and `omega`, and apply the
   batch lemma. No `native_decide`, and no `bv_decide` on `mix64`. This is a closed numeric
   evaluation, the same cost as the `(1,0)` batches that already compile in the repo. If a 16-batch
   is too slow, use 8 batches of 8.

   Why it is much easier than the goal: it is one closed numeric identity per seed, with no
   quantifier alternation and no reasoning.

3. [s3] [LEMMA] sep6Obs11_eq : `∀ t : Fin 6, decorationObs 1 1 (sep6 t) = sep6Obs11[t]`.

   Proof sketch: `decide +kernel` (6 evaluations). The parent's prover already checked
   `decorationObs 1 1 (sep6 t)` in-kernel in about 16 s (parent `scratch/prover_log.md`, `[SEARCH]`
   line). If needed, split into `t < 3` and `t ≥ 3` with the batch-index trick. Easier than the
   goal for the same reason as `[s2]`.

4. [s4] [LEMMA] obsTable11_lin_indep : `∀ (mask : u64) (c1 chi : Bool), (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card + c1.toNat + chi.toNat ≤ 6 → (∀ r : Fin 64, (gf2InnerProduct mask obsTable11[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) → mask = 0 ∧ c1 = false ∧ chi = false`.

   **Proof sketch (full-rank dual basis).** This adapts `Example_1_0.lean` lines 859-1098 and is
   simpler, because the matrix `T` (rows `obsTable11[r]`) is invertible over GF(2).

   *Private data* for this child, named with an `11` suffix to avoid clashes:
   - `dualRows11 : Vector u64 64` with exactly these values:
     ```lean
     def dualRows11 : Vector u64 64 := #v[
       0xba52f6a28a82a2a8#64, 0xef602b6b412691f0#64, 0xd3df82cb98ca8530#64, 0x7b7a1590293ff150#64,
       0x174c4f98e955fb79#64, 0x4049e743876b188c#64, 0xce82eb7e62947ae6#64, 0xe03cdd22ba9808d3#64,
       0x9c39c030a3479a71#64, 0xba2f16a631180685#64, 0x57d29982df8f2363#64, 0x8e66277318101a21#64,
       0x1619bc32511c61cb#64, 0x469729814df8d6c1#64, 0x1900e525507db034#64, 0x772b61fff9ecc55f#64,
       0xc4c10c14fab8ecda#64, 0x4b6c678f06a3837f#64, 0xd7624c22531386b8#64, 0x2c8b72b8317a8c8e#64,
       0x75bee269aaff69ce#64, 0x56a83c9aac909e1c#64, 0x695c44fde5ee6609#64, 0x65f890fcf84f8d76#64,
       0x1d7edc95ef6f7551#64, 0x4860f5b21d78c3fa#64, 0xb5934bca19bc2a94#64, 0xb97c140f10b3afdc#64,
       0xd2a75fc1ca151be2#64, 0x7822c9b0e40bc4e0#64, 0x323bae3c0a9810f0#64, 0x6a6c21dd4f1cc436#64,
       0xaea71b72d9e039f9#64, 0x2ce3215333c5d367#64, 0x47ab549142facfd0#64, 0xe7dbb3c93f61d11c#64,
       0xe2c268b9d44d658c#64, 0x9d6d5341c9f9f1e0#64, 0xd52ba30bd7d60299#64, 0x5d1bb42cc37c4517#64,
       0xe92161a37208a570#64, 0x336eaf092893f805#64, 0xc664da5086e1beff#64, 0xb33d07a4560cd89d#64,
       0x40323f7914d01d50#64, 0x077ca57f72fdc6c2#64, 0x870476b3662d592a#64, 0x95ac5803458b5b4a#64,
       0x6fe3780bd4867b27#64, 0x11a063f389c7c2c5#64, 0xb4d59f43561c35c2#64, 0x8b39719bf4053f8f#64,
       0xefab0f4b94d6e464#64, 0x768f87ba0373f06f#64, 0x5594bc7d1f500342#64, 0x65418b74e41edeff#64,
       0x2e04dd4d9cb1377a#64, 0x2a0677fb6dc95a0a#64, 0x062246c7bab9bd73#64, 0xebc6e2c5e235f619#64,
       0xfacdd8e4d561a3a0#64, 0xbf5b96314fdd204d#64, 0x8a8b532792a41ad7#64, 0x575a39f46b277434#64
     ]
     ```
     Meaning: bit `r` of `dualRows11[j]` says whether row `r` is used. XOR of the selected rows
     `obsTable11[r]` is the unit vector `e_j = BitVec.twoPow 64 j`.
   - `onesMask11 : u64 := 0x3f5b2c08dc204ae4#64`, where bit `j` is `⟨dualRows11[j], allOnes⟩`.
   - `vHiMask11 : u64 := 0x7128f21c65f8eef5#64`, where bit `j` is `⟨dualRows11[j], obsVHi11⟩`.
   - `obsVHi11 : u64 := 0xffffffff00000000#64`. Bit `r` is `[32 ≤ r]`.
   - `obsRowCombAux11 (d : u64) : ℕ → List u64 → u64 → u64`, defined like `obsRowCombAux`
     (`| _, [], acc => acc | r, x :: xs, acc => obsRowCombAux11 d (r+1) xs (acc ^^^ if d.getLsbD r then x else 0#64)`).

   *Kernel certificates* (`decide +kernel`):
   - (C1) `∀ j : Fin 64, obsRowCombAux11 dualRows11[j] 0 obsTable11.toList 0#64 = BitVec.twoPow 64 j.val`.
   - (C2) `∀ j : Fin 64, gf2InnerProduct dualRows11[j] (BitVec.allOnes 64) = onesMask11.getLsbD j.val`.
   - (C3) `∀ j : Fin 64, gf2InnerProduct dualRows11[j] obsVHi11 = vHiMask11.getLsbD j.val`.
   - (C4) `∀ k : Fin 64, obsVHi11.getLsbD k.val = decide (32 ≤ k.val)`.

   *Swap lemma.* Copy `obsLin_swap_step`, `obsLin_swap_list` and `obsLin_swap` verbatim, renaming
   `obsTable → obsTable11`, `obsVHi → obsVHi11` and `obsRowCombAux → obsRowCombAux11`. Also copy
   the helpers they use: `obsTable_toList_length`, `obsTable_toList_getElem?` and
   `obs_gf2Dot_ite_right`. The statement is: if `hrow : ∀ r, (⟨mask, T[r]⟩ ^^ c1 ^^ (chi && [32≤r])) = false`,
   then for every `d : u64`,
   `(gf2InnerProduct mask (obsRowCombAux11 d 0 obsTable11.toList 0#64) ^^ (c1 && gf2DotAux 64 d allOnes) ^^ (chi && gf2DotAux 64 d obsVHi11)) = false`.
   Mathematically this is the XOR of the row equations selected by `d`. The step uses
   `gf2Dot_xor_right` and `gf2Dot_zero_right`, both public in `CircuitIR`. Do **not** use
   `gf2Dot_comm`: it is not public and the probe reports "Unknown identifier".

   *Readout.* Fix `j : Fin 64` and apply the swap with `d = dualRows11[j]`. Rewrite with
   (C1) `j`. Then `gf2Dot_unit_right mask j` turns `gf2InnerProduct mask (twoPow 64 j)` into
   `mask.getLsbD j`. (C2) and (C3) handle the other terms, using that `gf2InnerProduct d v` is
   `gf2DotAux 64 d v` by definition, as in the template's `hC2/hC3`. Result:
   `(mask.getLsbD j ^^ (c1 && onesMask11.getLsbD j) ^^ (chi && vHiMask11.getLsbD j)) = false`, i.e.

   **(KEY)** `mask.getLsbD j = ((c1 && onesMask11.getLsbD j) ^^ (chi && vHiMask11.getLsbD j))`,
   for every `j : Fin 64`. The step is `bool_eq_xor_of_xor3_false`, or `revert; decide` on the
   3-variable Bool identity.

   *Weight witnesses.* `weight_ge7 (mask : u64) (t : Finset (Fin 64)) (hcard : t.card = 7) (h : ∀ x ∈ t, mask.getLsbD x.val = true) : 7 ≤ (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card`,
   proved by `hcard ▸ Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x hx⟩)`.
   The bit facts below are each checked by `decide`:
   - `onesMask11` has bits `{2,5,6,7,9,11,14}` set (weight 28).
   - `vHiMask11` has bits `{0,2,4,5,6,7,9}` set (weight 35).
   - `onesMask11 ^^^ vHiMask11 = 0x4e73de14b9d8a411` has bits `{0,4,10,13,15,19,20}` set (weight 31).

   *Case split* on `c1, chi`:
   - `false, false`: KEY gives `mask.getLsbD j = false` for every `j`. Conclude `mask = 0` with
     `BitVec.eq_of_getLsbD_eq`: for `i < 64` take `j = ⟨i, hi⟩` and use `BitVec.getLsbD_zero`.
     `c1 = false` and `chi = false` are `rfl`.
   - `true, false`: KEY gives `mask.getLsbD x = onesMask11.getLsbD x = true` for `x ∈ {2,5,6,7,9,11,14}`,
     so the weight is at least 7. `hcard` becomes `card + 1 + 0 ≤ 6`, and `omega` closes it.
   - `false, true`: the same with `vHiMask11` and `{0,2,4,5,6,7,9}`. `hcard` becomes `card + 0 + 1 ≤ 6`.
   - `true, true`: KEY gives `mask.getLsbD x = (onesMask11 ^^^ vHiMask11).getLsbD x` (`BitVec.getLsbD_xor`),
     true on `{0,4,10,13,15,19,20}`. `hcard` becomes `card + 1 + 1 ≤ 6`.

   Why it is much easier than the goal: it involves no `decorationSeed`, only linear algebra on a
   literal table, and it removes the non-pivot cases of the `(1,0)` template.

5. [s5] [LEMMA] obsTable11_bit_facts : the conjunction of the six table facts below (exact Lean statement):
   ```lean
   theorem obsTable11_bit_facts :
     (∀ (i j : Fin 64) (bi bj : Bool), i ≠ j → ∃ r : Fin 64, r.val < 32 ∧
        (obsTable11[r]).getLsbD i.val = bi ∧ (obsTable11[r]).getLsbD j.val = bj) ∧
     (∀ (i j : Fin 64) (bi bj : Bool), i ≠ j → ∃ r : Fin 64, 32 ≤ r.val ∧
        (obsTable11[r]).getLsbD i.val = bi ∧ (obsTable11[r]).getLsbD j.val = bj) ∧
     (∀ (b : Bool) (l i : Fin 64), ∃ r : Fin 64,
        ((obsTable11[r]).getLsbD l.val ^^ b ^^ decide (32 ≤ r.val)) = true ∧
        (obsTable11[r]).getLsbD i.val = false) ∧
     (∀ (c d i : Fin 64), ∃ r : Fin 64,
        ((obsTable11[r]).getLsbD c.val ^^ (obsTable11[r]).getLsbD d.val ^^
          decide (32 ≤ r.val)) = true ∧
        (obsTable11[r]).getLsbD i.val = false) ∧
     (∀ (i p q : Fin 64), p ≠ q → ∃ r : Fin 64,
        (obsTable11[r]).getLsbD i.val = true ∧
        (obsTable11[r]).getLsbD p.val ≠ (obsTable11[r]).getLsbD q.val) ∧
     (∀ (i p q : Fin 64),
        (∃ r : Fin 64, (obsTable11[r]).getLsbD i.val = true ∧
          (obsTable11[r]).getLsbD p.val = true ∧ (obsTable11[r]).getLsbD q.val = true) ∨
        (∀ t : Fin 6, ¬ ((sep6Obs11[t]).getLsbD i.val = true ∧
          (sep6Obs11[t]).getLsbD p.val = true ∧ (sep6Obs11[t]).getLsbD q.val = true)))
   ```

   **Proof sketch (orMaskList reflection).** Copy from `Example_1_0.lean` lines 647-723, renaming
   with an `11` suffix.
   - `orMaskList11 (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) : ℕ → List u64 → u64`: rows `x` at index
     `r` with `p r x` contribute `f r x` by OR.
   - *Soundness* (`exists_of_getLsbD_orMaskList`, verbatim): a set bit `q` of
     `orMaskList11 p f r xs` gives `k, x` with `xs[k]? = some x`, `p (r+k) x`, and `(f (r+k) x).getLsbD q`.
   - *Table soundness* (`exists_of_orMask_eq_allOnes`, generalized to a single bit): if
     `(orMaskList11 p f 0 obsTable11.toList).getLsbD q = true` then
     `∃ r : Fin 64, p r.val obsTable11[r] = true ∧ (f r.val obsTable11[r]).getLsbD q = true`.
     The proof is the template's, using `Vector.length_toList`, `List.getElem?_eq_getElem`,
     `Vector.getElem_toList` and `List.getElem?_eq_none`.
   - *Completeness* (new; needed only for the `sep6` disjunct): for all `xs r k x q`, if
     `xs[k]? = some x`, `p (r+k) x = true` and `(f (r+k) x).getLsbD q = true`, then
     `(orMaskList11 p f r xs).getLsbD q = true`. Proof: induction on `xs` generalizing `r k`.
     `nil` is impossible (`xs[k]? = none`). For `cons y ys`: if `k = 0` then `x = y`, `p r y = true`,
     and the `if` takes the `then` branch, so `BitVec.getLsbD_or` gives the left disjunct. If
     `k = k'+1`, the IH at `r+1, k'` (with `r + (k'+1) = (r+1) + k'` by `omega`) gives the bit of
     the tail. In both branches of the `if`, the tail is OR-ed in or returned unchanged, so the bit
     survives.

   *Kernel certificates* (`decide +kernel`; `T := obsTable11.toList`, `S := sep6Obs11.toList`):
   - (P) pair patterns, 512 passes:
     `∀ (hi : Bool) (i : Fin 64) (bi bj : Bool), orMaskList11 (fun r x => (decide (32 ≤ r) == hi) && (x.getLsbD i.val == bi)) (fun _ x => if bj then x else ~~~x) 0 T ||| BitVec.twoPow 64 i.val = BitVec.allOnes 64`.
   - (N) `∀ (b : Bool) (l : Fin 64), orMaskList11 (fun r x => x.getLsbD l.val ^^ b ^^ decide (32 ≤ r)) (fun _ x => ~~~x) 0 T = BitVec.allOnes 64` (128 passes).
   - (T1) `∀ c d : Fin 64, orMaskList11 (fun r x => x.getLsbD c.val ^^ x.getLsbD d.val ^^ decide (32 ≤ r)) (fun _ x => ~~~x) 0 T = BitVec.allOnes 64` (4096 passes).
   - (T2) `∀ p q : Fin 64, p ≠ q → orMaskList11 (fun _ x => x.getLsbD p.val != x.getLsbD q.val) (fun _ x => x) 0 T = BitVec.allOnes 64` (4032 passes).
   - (T3) `∀ i p : Fin 64, orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x) 0 S &&& ~~~(orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x) 0 T) = 0#64` (4096 passes over 64 + 6 rows).

   For (T1)-(T3), split the outer index into batches if one `decide +kernel` is slow. For example,
   use four lemmas `∀ c : Fin 16, ∀ d : Fin 64, …(obsBatchIdx11 base _ c)…` and recombine them with
   the case split from `[s2]`.

   *Extraction of each conjunct* (`q : Fin 64` a target bit; "bit `q` of allOnes is true" is
   `BitVec.getLsbD_allOnes` with `q.isLt`):
   - Conjuncts 1 and 2 (`hi := false`, resp. `true`): take bit `j` of (P) at `(hi, i, bi, bj)`.
     The RHS bit is true. Bit `j` of `twoPow 64 i` is `decide (i.val = j.val) = false` since `i ≠ j`
     (`BitVec.getLsbD_twoPow` and `Fin.val_injective`), so by `BitVec.getLsbD_or` bit `j` of the
     orMask is true. Table soundness gives `r` with
     `(decide (32 ≤ r.val) == hi) = true`, which yields `r.val < 32`, resp. `32 ≤ r.val`, after
     `cases hi` and `simp`. It also gives `(obsTable11[r].getLsbD i == bi) = true`, i.e. the bit
     equals `bi` (`beq_iff_eq`), and `(if bj then x else ~~~x).getLsbD j = true`. With `cases bj`:
     for `bj = true` this is `x.getLsbD j = true`. For `bj = false`, `BitVec.getLsbD_not` with
     `j.isLt` gives `x.getLsbD j = false`.
   - Conjunct 3: bit `i` of (N) at `(b, l)`. Soundness gives the predicate verbatim and
     `(~~~x).getLsbD i = true`, hence `x.getLsbD i = false` (template lemma `getLsbD_eq_false_of_not`).
   - Conjunct 4: bit `i` of (T1) at `(c, d)`, extracted the same way as conjunct 3.
   - Conjunct 5: bit `i` of (T2) at `(p, q)` with `p ≠ q`. The predicate `(a != b) = true` gives
     `a ≠ b` (`bne_iff_ne`), and `f = id` gives `x.getLsbD i = true`.
   - Conjunct 6: fix `i p q` and let `m64 := orMaskList11 (…i p…) (fun _ x => x) 0 T`.
     Case on `m64.getLsbD q.val`.
     - `true`: table soundness gives `r` with `(x_i && x_p) = true` (`Bool.and_eq_true`) and
       `x_q = true`, so take the left disjunct.
     - `false`: take the right disjunct. Suppose `t : Fin 6` has all three bits true on
       `sep6Obs11[t]`. Completeness, with `xs = S`, `k = t.val`, `x = sep6Obs11[t]`, and
       `S[t]? = some sep6Obs11[t]` (the same `Vector.getElem_toList` argument), gives
       `m6.getLsbD q = true`. Bit `q` of (T3) gives `(m6.getLsbD q && !m64.getLsbD q) = false`
       (`BitVec.getLsbD_and`, `BitVec.getLsbD_not`, `BitVec.getLsbD_zero`). Then
       `(true && !false) = false` is a contradiction.

   Why it is much easier than the goal: it involves no `decorationSeed` and no linear algebra. It
   is six closed Boolean facts about one literal 64-row table, discharged by reflection.

6. [s6] [ELEM] Assembly: `decorationObs_1_1_props`.

   `refine ⟨?low5, ?lin, ?plo, ?phi, ?nimp, ?tnimp, ?txor, ?tsep⟩`. Obtain
   `⟨F1, F2, F3, F4, F5, F6⟩ := obsTable11_bit_facts`. Two rewriting facts are copied from the
   template (lines 603-609):
   `seed64_of_lt32 (r : Fin 64) (hr : r.val < 32) : BitVec.ofNat 64 r.val = seed64 r := by simp [seed64, hr]`
   and `seed64_of_ge32 (r : Fin 64) (hr : 32 ≤ r.val) : BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32) = seed64 r := by simp [seed64, show ¬ r.val < 32 by omega]`.
   - low5: `exact decorationObs11_low5` (`[s1]`).
   - lin_indep: `intro mask c1 chi hcard h; refine obsTable11_lin_indep mask c1 chi hcard (fun r => ?_); have := h r; rw [obsTable11_eq r] at this; exact this`.
   - pair_pattern_lo: `intro i j bi bj hij; obtain ⟨r, hr, h1, h2⟩ := F1 i j bi bj hij; refine ⟨⟨r.val, hr⟩, ?_⟩`.
     The goal mentions `decorationObs 1 1 (BitVec.ofNat 64 r.val)`. Use `show` with the value
     `(⟨r.val, hr⟩ : Fin 32).val = r.val`, then `rw [seed64_of_lt32 r hr, obsTable11_eq]` and
     `exact ⟨h1, h2⟩`. This is the template's `pair_and_not_zero_B0` block.
   - pair_pattern_hi: `obtain ⟨r, hr, h1, h2⟩ := F2 i j bi bj hij; refine ⟨⟨r.val - 32, by omega⟩, ?_⟩`,
     then `show` with `BitVec.ofNat 64 (r.val - 32)`, `rw [seed64_of_ge32 r hr, obsTable11_eq]`, and
     `exact ⟨h1, h2⟩`. This is the template's `not_one_B1_16` block.
   - pair_not_imp_hi_b, triple_not_imp_hi, triple_and_xor_not_zero:
     `intro …; simp only [obsTable11_eq]; exact F3 b l i` (resp. `F4 c d i`, `F5 i p q hpq`). The
     template does this for `pair_not_imp_hi`. `simp only` rewrites under the `∃` binder because
     `obsTable11_eq` is a `∀ r` equation.
   - triple_and_sep6: `intro i p q; simp only [obsTable11_eq, sep6Obs11_eq]; exact F6 i p q`.

## 4. Supporting Evidence & Positive Test Cases

Everything below was produced by `scratch/verify_props11.py`. It is a standalone Python port of
`Minecraft/Reference.lean` (`mix64`, `xSetSeed`, `next64`, `nextLongJ` with sign extension,
`decorationSeed`). It checks the real function and also the exact certificate semantics
(`orMaskList` with index offsets, `obsRowCombAux`, `gf2InnerProduct`). Result: **TOTAL FAILURES: 0**.

- **Tables.** Recomputing `decorationObs 1 1 (seed64 r)` for `r = 0..63` reproduces `obsTable11`
  exactly. `decorationObs 1 1 (sep6 t)` reproduces `sep6Obs11`. Samples:

  | seed | obs | low 5 of seed / obs |
  |---|---|---|
  | `0x0` (r=0) | `0xa7b093feab808800` | `00000 / 00000` |
  | `0x1` (r=1) | `0x85f052765e32b1c1` | `00001 / 00001` |
  | `0x10` (r=16) | `0x59de1881162451f0` | `10000 / 10000` |
  | `0xffffffffffffffff` (r=32) | `0x047c8f328c29847f` | `11111 / 11111` |
  | `0xaaaaaaaaaaaaaaa1` (sep6 0) | `0x683842ecc1def541` | `00001 / 00001` |

- **low5.** `(16·1 + 16·1) mod 2^64 = 32`, and `32 & 0x1f = 0`. Python checked 20 000 random seeds and
  the edge seeds `0`, `2^64−1`, `1`, `2^63` plus the 64 table seeds: `(obs w ⊕ w) & 0x1f = 0` every
  time.
- **lin_indep.** An independent Gaussian elimination finds `T` has full rank 64, and its inverse
  equals `dualRows11` exactly. (C1) holds for all 64 `j`: the XOR of the selected rows is `2^j`.
  (C2) gives `onesMask11 = 0x3f5b2c08dc204ae4` (weight 28). (C3) gives
  `vHiMask11 = 0x7128f21c65f8eef5` (weight 35). Their XOR is `0x4e73de14b9d8a411` (weight 31).
  Sanity check of KEY: for each `(c1, chi)`, the mask `c1·onesMask11 ⊕ chi·vHiMask11` really
  satisfies all 64 row equations, so the readout is tight. These are the only dependencies, with
  total weights 29, 36 and 33, all `> 6`. Independently, exhaustive search over all masks of
  weight ≤ 3 combined with every `(c1, chi)` of total weight ≤ 6 (174 979 cases) finds no
  dependency. The three 7-bit witness sets were checked bit by bit.
- **Certificates.** (P) 512 passes, (N) 128 passes, (T1) 4096 passes, (T2) 4032 passes and (T3) 4096
  passes, all evaluated with the exact Lean `orMaskList` semantics. Every pass gives the claimed
  value.
- **Fields by brute force** on the real `obs`, independent of the certificates:
  - pair_pattern_lo/hi: all `64·63·4` cases on both halves.
  - pair_not_imp_hi_b: all `2·64·64` cases.
  - triple_not_imp_hi: all `64³` cases.
  - triple_and_xor_not_zero: all `64·64·63` cases.
  - triple_and_sep6: all `64³` triples, 0 bad.

  Exactly 7 unordered triples have `o_i ∧ o_p ∧ o_q ≡ 0` on `seed64`:
  `(1,22,56), (5,55,61), (10,25,50), (22,35,56), (27,35,49), (45,54,60), (54,55,61)`. Each one is
  also all-zero on the 6 `sep6` seeds.

## 5. Adversarial Refutation & Falsification Attempts

1. *The `low5` mask might not vanish mod 32.* `16·1 + 16·1 = 32 = 2^5`, so the low 5 bits are 0.
   With `k = 0`, `decorationSeed_xor_mask_setWidth` needs only `2^0 ∣ 1`, which holds. Python also
   checked 20k random seeds. Not refuted.
2. *`pair_pattern` when `i = j`.* The field requires `i ≠ j`, and certificate (P) ORs in `twoPow i`
   exactly to avoid needing bit `i` (patterns with `bi ≠ bj` cannot occur when `i = j`). The
   extraction only reads bits `j ≠ i`. Not an issue.
3. *`triple_not_imp_hi` with `c = d`.* The predicate becomes `[32 ≤ r]`, so the field needs, for each
   `i`, an upper seed with `o_i = 0`. (T1) includes the diagonal `c = d` (all 4096 pairs), and
   Python confirms it. Not refuted.
4. *`triple_and_xor_not_zero` with `p = q`.* The field excludes it. On the diagonal the (T2) orMask
   would be `0`, so (T2) must also carry `p ≠ q →`, and it does.
5. *`triple_and_sep6` with repeated indices* (`i = p`, `p = q`, all equal). Then the condition is
   about one or two bits. The brute force ran over all `64³` ordered triples, including repeats,
   with 0 failures. For repeats like `(i, i, i)`, the left disjunct holds because every bit is set
   on some row.
6. *`lin_indep` weight boundary.* Weight exactly 6 with `c1 = chi = false`: KEY forces `mask = 0`
   regardless of weight, so it is fine. Weight 5 with `c1 = chi = true`: KEY forces
   `mask = onesMask ⊕ vHiMask` (weight 31), contradiction. The bound `≤ 6` is far from the true
   minimum of 29, so there is no fragility.
7. *Parse of `^^` chains.* `a ^^ b ^^ c` is left-associative `(a ^^ b) ^^ c`, and the certificates
   are evaluated by `decide` on the same syntax. To make the assembly transport purely syntactic,
   the `[s5]` statement copies each field's text with `obs (seed64 r)` replaced by `obsTable11[r]`.
   The certificate predicates differ only in using `r : ℕ` instead of `r.val`. Soundness
   instantiates `r := r.val`, so `p r.val obsTable11[r]` matches the field syntactically up to
   beta reduction (`simpa` / `exact` handle this, as in the template).
8. *`gf2Dot_comm` used by template-derived code.* It is not public; the probe says
   `Unknown identifier gf2Dot_comm`. The plan uses only the public `gf2Dot_xor_right`,
   `gf2Dot_unit_right` and `gf2Dot_zero_right`, which the probe resolves with the expected shapes.

## 6. Freshness & Anti-Recycling Audit

- §6 (prior decompositions) and §9 (subtree ledger) of the context are empty. This node has no
  failed or retired subgoals to recycle.
- No step cites an unproved sibling. `[s2]`–`[s5]` are fresh children of this node. `[s1]` and `[s6]`
  cite only repo/Mathlib lemmas confirmed by `scratch/probe.lean`: `decorationSeed_xor_mask_setWidth`,
  `gf2Dot_xor_right`, `gf2Dot_unit_right`, `gf2Dot_zero_right`, `BitVec.getLsbD_*`,
  `BitVec.eq_of_getLsbD_eq`, `Vector.getElem_toList`, `List.getElem?_*` and `Finset.card_le_card`.
- None of the four children restates the goal. Each removes a different component: decorationSeed
  evaluation (`[s2]`, `[s3]`), GF(2) linear algebra (`[s4]`), and Boolean table search (`[s5]`).
- Name hygiene: all child-private helpers get an `11` suffix (`orMaskList11`, `obsRowCombAux11`,
  `dualRows11`, `obsVHi11`, `obsBatchIdx11`, …). This avoids clashes when children are assembled
  into one file. `[s2]` and `[s5]` both want a batch-index helper, so `[s5]` should call its own
  `obsBatchIdx11'` or inline the `Fin` arithmetic.

## 7. Open Risks

1. **Kernel time of (T1)–(T3) in `[s5]`.** About 4096 orMask passes × 64 rows ≈ 262k row steps per
   certificate, each a handful of GMP-accelerated `Nat` bit operations plus `decide` overhead. The
   largest certificate already in the repo is 64 passes (`obsTable_mask_not_imp_hi`), so there is
   no direct timing evidence for 4096. Mitigation, in order:
   (a) batch the outer index into 4 (or 8, or 16) lemmas via a batch-index helper;
   (b) use symmetry to halve the passes: `c ≤ d` for T1, `p < q` for T2, `i ≤ p` for T3, plus a
       swap argument through `Bool.xor_comm` / `Bool.and_comm` / `ne_comm` in the extraction;
   (c) as a last resort, one lemma per value of the outer index (64 tiny `decide +kernel` lemmas,
       generated uniformly).
   `native_decide` and raising `maxHeartbeats` file-wide are forbidden.
2. **Kernel time of `[s2]`/`[s3]`.** The same computation as the `(1,0)` batches, which compile.
   `sep6` was already checked in-kernel by the parent's prover (16 s).
3. **Template drift.** `Example_1_0.lean` is a `module` file whose lemmas are not `public`, so the
   children must re-create (copy) the helpers. They cannot import them.
