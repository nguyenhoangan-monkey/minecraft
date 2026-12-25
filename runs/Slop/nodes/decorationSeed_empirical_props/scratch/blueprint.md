# Blueprint: decorationSeed_empirical_props
Revision: 1

## 1. Statement

Target (verbatim, `Minecraft/Slop.lean` line 204 and the parent scaffold):
```lean
theorem decorationSeed_empirical_props : DecObsProps (decorationObs 1 0)
```
In words, `o(w) := decorationSeed w 1 0` satisfies all ten fields of `DecObsProps`:
- `low_lt4`, `low_eq4`: for every `w`, bits 0–3 of `o(w)` equal those of `w`, and bit 4 is `!w[4]`.
- `lin_indep`: on the 64 test seeds `seed64 r` (`r < 32`: `BitVec.ofNat 64 r`; `r ≥ 32`: `allOnes ^^^ ofNat (r-32)`),
  no nonzero GF(2) combination of at most 6 of the 66 "columns" `o_0, …, o_63, 1, v_hi` vanishes. (`v_hi(r) = [32 ≤ r]`.)
- 7 finite single-bit / pairwise facts about the 64 values `o(seed64 r)` (`not_zero_B0_16`, `not_one_B1_16`,
  `not_one_B0_hi16`, `ne_w4_B0`, `pair_not_imp_hi`, `pair_not_imp_w4`, `pair_and_not_zero_B0`).

No change to the formal signature. Note the elaboration facts that matter (checked with `#check @DecObsProps.mk`):
in `lin_indep` the expression parses as `((gf2InnerProduct mask (obs (seed64 r)) ^^ c1) ^^ (chi && decide (32 ≤ r.val))) = false`.

**Important context fact for the prover.** In the proof-graph scaffold, `gf2DotAux` / `gf2InnerProduct` are *local copies*
defined in the immutable context (`Minecraft.Computability.CircuitIR` is NOT imported there), so the CircuitIR lemmas
`gf2Dot_xor_right`, `gf2Dot_zero_right`, `gf2Dot_unit_right` are **not available**. Every gf2 helper this plan uses is
re-proved below by a 3-line induction from the defining equations
`gf2DotAux 0 u v = false`, `gf2DotAux (k+1) u v = Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)`,
`gf2InnerProduct u v = gf2DotAux m u v`. Give the helpers non-clashing names (prefix `obs_`), because in the final
`Minecraft/Slop.lean` (which does import CircuitIR) the names `gf2Dot_*` are taken. Also `obsTable`, `dualRows`, `u62Cert`,
`u65Cert` are NOT in the scaffold; they must be added in `-- [START_DEFINITIONS]` (step s1).

**Calibration.** This is a *certificate-checking* lemma, not a theorem with ideas: comparable to `missMask_eq` in
`Minecraft/Decoration/Naive.lean` (kernel `decide` over 512 `decorationSeed` evaluations) plus a 64×64 GF(2)
inverse-matrix certificate. The only mathematics is the linear-algebra transfer in `lin_indep` (dual basis ⇒ any
dependency is a combination of the two null vectors, which have weight ≥ 29). It separates cleanly into four
independent claims: (a) the 64 concrete evaluations, (b) the linear-algebra certificate on the table, (c) four
single-bit table facts, (d) three pairwise table facts; plus inline glue. Four children is right for this.

## 2. Strategy

Replace the function `o` by its 64 values once: `obsTable_eq : ∀ r, decorationObs 1 0 (seed64 r) = obsTable[r]`
(kernel `decide`; the only place `decorationSeed` is ever evaluated). Every field except the low-bit ones then becomes a
closed statement about the constant `obsTable : Vector u64 64`, decided by the kernel — except `lin_indep`, which
quantifies over 2^66 combinations and is instead proved by a **dual-basis certificate**: 64 explicit row vectors
`dualRows[j]` with `Σ_r dualRows[j][r]·col_c[r] = [c = piv j]` on the 64 pivot columns and `= u62[j]`, `u65[j]` on the two
non-pivot columns. Summing the hypothesis rows against `dualRows[j]` (a GF(2) sum swap, proved by induction on the row
count) shows every dependency `a` satisfies `a_piv(j) = a_62·u62[j] ⊕ a_65·u65[j]`, so a nonzero dependency has weight
≥ 29 > 6. The low bits come from the existing theorem `decorationSeed_xor_mask_setWidth` at `k = 0`.
Data source: the precomputed tables in `Minecraft/Slop.lean` lines 148–191 (independently re-verified in §4).

## 3. Proof

1. [s1] [ELEM] Definitions. In `-- [START_DEFINITIONS]` copy **verbatim** from `Minecraft/Slop.lean` (lines 147–191)
   the four constants `obsTable : Vector u64 64`, `dualRows : Vector u64 64`, `u62Cert : u64 := 0x213b40f2cde1868a#64`,
   `u65Cert : u64 := 0xfdfbb20107d94f3c#64`. (Do not retype the hex words; copy the blocks.) The children's
   statements mention only `obsTable`; `dualRows`, `u62Cert`, `u65Cert` are used inside s3's proof.

2. [s2] [LEMMA] obsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = obsTable[r]

   Lean statement to put in `-- [START_SUBGOALS]`:
   ```lean
   lemma obsTable_eq : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = obsTable[r]
   ```
   *Proof sketch.* Pure computation, 64 closed equalities of `u64` literals:
   `set_option maxRecDepth 100000 in` … `intro r; fin_cases r <;> decide +kernel` (fallback: plain `decide`,
   exactly as `missMask_eq` in `Naive.lean`, which already kernel-evaluates `decorationSeed` 512 times; if one
   theorem is too slow, split into four lemmas `∀ r : Fin 64, 16*q ≤ r.val → r.val < 16*(q+1) → …`, each by
   `intro r h1 h2; fin_cases r <;> first | omega | decide +kernel`).
   `decorationObs 1 0 w` is `decorationSeed w 1 0` by `@[expose] def` (kernel unfolds it). `seed64 ⟨n,_⟩` reduces by
   `Nat.decLt`. Never `native_decide`; never `bv_decide` (raw 64-bit multiplications).
   The statement uses `decorationObs 1 0 (seed64 r)` (not `decorationSeed`) so that it rewrites the goals of s7
   syntactically.

3. [s3] [LEMMA] [CRUX] obsTable_lin_indep : for all `mask : u64`, `c1 chi : Bool`, if `popcount(mask) + c1.toNat + chi.toNat ≤ 6` and `gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r)) = false` for every `r : Fin 64`, then `mask = 0 ∧ c1 = false ∧ chi = false`.

   Lean statement:
   ```lean
   lemma obsTable_lin_indep : ∀ (mask : u64) (c1 chi : Bool),
       (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
         c1.toNat + chi.toNat ≤ 6 →
       (∀ r : Fin 64,
         (gf2InnerProduct mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
       mask = 0 ∧ c1 = false ∧ chi = false
   ```
   *Full proof.* Notation: `O_r := obsTable[r]`, `x[i] := x.getLsbD i`, `⟨u,v⟩ := gf2InnerProduct u v`.

   **(3a) Local definitions** (inside s3's node, in its definitions block):
   ```lean
   def obsVHi : u64 := 0xffffffff00000000#64            -- bit k is decide (32 ≤ k)
   def obsDualPiv (j : Fin 64) : u64 :=
     if j.val < 62 then BitVec.twoPow 64 j.val
     else if j.val = 62 then BitVec.twoPow 64 63 else 0#64
   def obsRowComb (d : u64) : ℕ → u64            -- XOR of the rows O_r selected by d, r < k
     | 0 => 0#64
     | k + 1 => obsRowComb d k ^^^
         (if h : k < 64 then (if d.getLsbD k then obsTable[k] else 0#64) else 0#64)
   ```
   Pivot layout: the 66 columns are `col_c[r] = O_r[c]` (c < 64), `col_64 = 1` (all ones), `col_65 = v_hi`.
   Pivot columns `piv j = j` (j < 62), `piv 62 = 63`, `piv 63 = 64`; non-pivot columns 62 and 65.
   Then `(obsRowComb d 64)[c] = Σ_r d[r]·O_r[c] = ⟨d, col_c⟩` for c < 64, `⟨d, allOnes⟩ = ⟨d, col_64⟩`,
   `⟨d, obsVHi⟩ = ⟨d, col_65⟩`.

   **(3b) gf2 helpers** (each a direct induction on `k`; `n` general or `n = 64`):
   - `obs_dotAux_zero_right : gf2DotAux k m 0#n = false` — step: `simp [gf2DotAux, ih]` (`BitVec.getLsbD_zero`).
   - `obs_dotAux_xor_right : gf2DotAux k m (a ^^^ b) = (gf2DotAux k m a ^^ gf2DotAux k m b)` — step: unfold,
     `BitVec.getLsbD_xor`, then the Bool identity `(x ^^ y) ^^ (p && (q ^^ s)) = (x ^^ (p && q)) ^^ (y ^^ (p && s))`
     (close by `revert`-ing the five Bools and `decide`, as CircuitIR's `gf2Dot_xor` does).
   - `obs_dotAux_ite_right : gf2DotAux k m (if b then a else 0#n) = (b && gf2DotAux k m a)` — `cases b` + zero lemma.
   - `obs_dot_twoPow_right (m : u64) (i : ℕ) (hi : i < 64) : gf2InnerProduct m (BitVec.twoPow 64 i) = m.getLsbD i` —
     prove `∀ k ≤ 64, gf2DotAux k m (twoPow 64 i) = (decide (i < k) && m.getLsbD i)` by induction on `k`, using
     `BitVec.getLsbD_twoPow : (twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))` and splitting `i = k`
     vs `i ≠ k` (`decide (i < k+1) = (decide (i < k) || decide (i = k))`, omega); then take `k = 64`, `decide (i<64)=true`.
   - `obs_vHi_getLsbD : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val)` — `decide`.
   (All `gf2InnerProduct u v` occurrences unfold to `gf2DotAux 64 u v` by `rfl`/`unfold gf2InnerProduct`.)

   **(3c) Certificate checks** (closed statements, `decide +kernel`; ≈ 64·64 XORs of literals each):
   - `C1 : ∀ j : Fin 64, obsRowComb dualRows[j] 64 = obsDualPiv j ^^^ (if u62Cert.getLsbD j.val then BitVec.twoPow 64 62 else 0#64)`
   - `C2 : ∀ j : Fin 64, gf2InnerProduct dualRows[j] (BitVec.allOnes 64) = decide (j.val = 63)`
   - `C3 : ∀ j : Fin 64, gf2InnerProduct dualRows[j] obsVHi = u65Cert.getLsbD j.val`
   (Verified in Python, §4 E3, with exactly these definitions and the LSB-first bit convention.)

   **(3d) Sum swap** (the only real argument). Fix `mask c1 chi` and the row hypothesis
   `hrow : ∀ r : Fin 64, (⟨mask, O_r⟩ ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false`. For every `d : u64` and
   every `k ≤ 64`:
   $$S_k(d) := \langle mask, \mathrm{rowComb}(d,k)\rangle \oplus (c_1 \wedge \mathrm{gf2DotAux}\,k\,d\,\mathbf 1) \oplus (chi \wedge \mathrm{gf2DotAux}\,k\,d\,v_{hi}) = \mathsf{false}.$$
   Induction on `k`.
   - `k = 0`: `rowComb d 0 = 0#64`, `⟨mask, 0⟩ = gf2DotAux 64 mask 0 = false` (zero helper), and
     `gf2DotAux 0 _ _ = false` by definition. So `S_0 = false ^^ (c1 && false) ^^ (chi && false) = false`.
   - `k → k+1` with `k + 1 ≤ 64` (so `hk : k < 64`): write `A := ⟨mask, rowComb d k⟩`, `B := gf2DotAux k d 1`,
     `C := gf2DotAux k d v_hi`, `D := d[k]`, `E := ⟨mask, O_k⟩`, `h := decide (32 ≤ k)`. Then
     - `rowComb d (k+1) = rowComb d k ^^^ (if D then O_k else 0)` (`dif_pos hk`), so by the xor and ite helpers
       `⟨mask, rowComb d (k+1)⟩ = A ^^ (D && E)`;
     - `gf2DotAux (k+1) d 1 = B ^^ (D && true)` (`BitVec.getLsbD_allOnes`, `k < 64`);
     - `gf2DotAux (k+1) d v_hi = C ^^ (D && h)` (`obs_vHi_getLsbD ⟨k,hk⟩`).
     IH: `A ^^ (c1 && B) ^^ (chi && C) = false`. Row `hrow ⟨k, hk⟩`: `E ^^ c1 ^^ (chi && h) = false`
     (`obsTable[(⟨k,hk⟩ : Fin 64)]` and `obsTable[k]` agree: `Fin.getElem_fin`/`rfl`).
     Goal: `(A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h))) = false`.
     This is the Bool tautology (8 variables, checked exhaustively, §4 E8)
     `∀ A B C D E c1 chi h : Bool, (A ^^ (c1 && B) ^^ (chi && C)) = false → (E ^^ c1 ^^ (chi && h)) = false →
        ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false` — prove by `decide`
     and apply. (Mathematically: the new term is `D·(E ⊕ c1 ⊕ chi·h) = D·0`.)

   **(3e) Key equations.** For each `j : Fin 64`, apply (3d) with `d = dualRows[j]`, `k = 64`; rewrite
   `gf2DotAux 64 x y = gf2InnerProduct x y` (rfl), then C1, C2, C3, then the xor/ite/twoPow helpers on
   `⟨mask, obsDualPiv j ^^^ (if u62[j] then twoPow 64 62 else 0)⟩ = ⟨mask, obsDualPiv j⟩ ^^ (u62[j] && mask[62])`:
   $$\mathrm{key}_j:\ (\langle mask, \mathrm{dualPiv}\,j\rangle \oplus (u62[j] \wedge mask[62])) \oplus (c_1 \wedge [j = 63]) \oplus (chi \wedge u65[j]) = \mathsf{false}.$$
   Specialise:
   - `hlow : ∀ t : Fin 64, t.val < 62 → mask.getLsbD t.val = ((u62Cert.getLsbD t.val && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD t.val))`
     (`dualPiv t = twoPow 64 t`, so `⟨mask, ·⟩ = mask[t]`; `[t = 63] = false`; then `x ^^ y ^^ false ^^ z = false → x = y ^^ z`).
   - `h63 : mask.getLsbD 63 = ((u62Cert.getLsbD 62 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 62))` (j = 62, `dualPiv 62 = twoPow 64 63`).
   - `hc1 : c1 = ((u62Cert.getLsbD 63 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 63))` (j = 63, `dualPiv 63 = 0#64`, `⟨mask,0⟩ = false`).

   **(3f) Weight case split** on `(mask[62], chi)` (`cases h62 : mask.getLsbD 62 <;> cases chi`):
   - `(false, false)`: `hlow` gives `mask[t] = false` for `t < 62`, `h62` gives bit 62, `h63` gives bit 63 (all
     `u·false`, `false·u` vanish). So `mask = 0` by `BitVec.eq_of_getLsbD_eq` (split `t < 62 | t = 62 | t = 63`, omega).
     `hc1` gives `c1 = false`; `chi = false` by the case. Done.
   - `(true, false)`: `hlow t` reads `mask[t] = u62[t]`. Let `S := {1, 3, 7, 9, 10, 15, 16} : Finset (Fin 64)`;
     `u62Cert` has bit 1 at each (§4 E6). So `S ⊆ univ.filter (mask.getLsbD · = true)` (each membership:
     `rw [hlow t (by decide), h62]` then the closed Bool is `decide`d), `S.card = 7` (`decide`/`rfl`),
     `Finset.card_le_card` ⇒ `7 ≤ card`, contradicting `card + c1.toNat + chi.toNat ≤ 6` (omega).
   - `(false, true)`: `mask[t] = u65[t]`; `S := {2, 3, 4, 5, 8, 9, 10}` (all set in `u65Cert`). Same contradiction.
   - `(true, true)`: `mask[t] = u62[t] ^^ u65[t]`; `S := {1, 2, 4, 5, 7, 8, 11}` (all set in `u62Cert ^^^ u65Cert`). Same.
   (In fact the forced dependencies have weights exactly 29, 37, 36 — §4 E4 — far above 6; 7 witnesses suffice.)

4. [s4] [LEMMA] obsTable_bit_facts : the four single-bit table facts (B0[:16] not all 0, B1[:16] not all 1, B0[16:32] not all 1, column ≠ w4 on B0).

   Lean statement:
   ```lean
   lemma obsTable_bit_facts :
       (∀ i : Fin 64, ∃ r : Fin 64, r.val < 16 ∧ (obsTable[r]).getLsbD i.val = true) ∧
       (∀ i : Fin 64, ∃ r : Fin 64, 32 ≤ r.val ∧ r.val < 48 ∧ (obsTable[r]).getLsbD i.val = false) ∧
       (∀ i : Fin 64, ∃ r : Fin 64, 16 ≤ r.val ∧ r.val < 32 ∧ (obsTable[r]).getLsbD i.val = false) ∧
       (∀ i : Fin 64, ∃ r : Fin 64, r.val < 32 ∧ (obsTable[r]).getLsbD i.val ≠ (seed64 r).getLsbD 4)
   ```
   *Proof sketch.* Closed decidable statement (instances confirmed by `#check inferInstance`, §4 E9):
   `refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel` (with `set_option maxRecDepth 100000 in` if needed). Cost: ≤ 64·64
   `getLsbD` evaluations on literals per conjunct. Fallback if `decide` is slow: prove the transposed column table
   `cols : Vector u64 64`, `cols[i].getLsbD r = obsTable[r].getLsbD i` once by `decide`, and decide the bitmask forms
   `(cols[i] &&& 0xffff#64) ≠ 0` etc.

5. [s5] [LEMMA] obsTable_pair_facts : the three pairwise table facts.

   Lean statement:
   ```lean
   lemma obsTable_pair_facts :
       (∀ l i : Fin 64, ∃ r : Fin 64,
         ((obsTable[r]).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
           (obsTable[r]).getLsbD i.val = false) ∧
       (∀ l i : Fin 64, ∃ r : Fin 64,
         ((obsTable[r]).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
           (obsTable[r]).getLsbD i.val = false) ∧
       (∀ i j : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
         (obsTable[r]).getLsbD i.val = true ∧ (obsTable[r]).getLsbD j.val = true)
   ```
   *Proof sketch.* `refine ⟨?_, ?_, ?_⟩ <;> decide +kernel`. Cost: 4096 pairs per conjunct; the `∃ r : Fin 64`
   instance searches `r = 0, 1, …` and short-circuits; the worst first witness is at `r = 40` (§4 E5), typical
   `r ≤ 3`, so ≈ 10^4–10^5 cheap evaluations. Same column-bitmask fallback as s4
   (`((cols[l] ^^^ vHi) &&& ~~~cols[i]) ≠ 0`, then extract a set bit).

6. [s6] [ELEM] Low bits (`low_lt4`, `low_eq4`). Fix `w`. `decorationObs 1 0 w = decorationSeed w 1 0` (unfold the
   `@[expose] def`). Let
   `hlow := decorationSeed_xor_mask_setWidth w 1 0 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)`
   (exactly as in `Naive.lean` line 23; `2 ^ 0 ∣ _` is `1 ∣ _` definitionally):
   `BitVec.setWidth (0 + 5) (decorationSeed w 1 0 ^^^ (16 * 1 + 16 * 0)) = BitVec.setWidth (0 + 5) w`.
   For `j < 5`, apply `congrArg (·.getLsbD j)` and `simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor]` to get
   `(decide (j < 5) && (o[j] ^^ M[j])) = (decide (j < 5) && w[j])` with `M := (16 * 1 + 16 * 0 : u64)`.
   `M[j]` is a closed Bool: `M[0] = M[1] = M[2] = M[3] = false`, `M[4] = true` (`decide`; `M = 16#64`).
   - `low_lt4`: `intro w j hj; interval_cases j` and in each case the equation reads `o[j] ^^ false = w[j]`.
   - `low_eq4`: the equation at `j = 4` reads `o[4] ^^ true = w[4]`, i.e. `o[4] = !w[4]`
     (`Bool.xor_true`, then `cases` on the two Bools or `simp` with `Bool.not_eq_eq_eq_not`).
   (This is the same computation as `decorationCandidate_world` in `Naive.lean`; §4 E2 confirms `(o ⊕ w) mod 32 = 16`.)

7. [s7] [ELEM] Assembly: `refine ⟨low_lt4, low_eq4, ?lin, ?f1, ?f2, ?f3, ?f4, ?p1, ?p2, ?p3⟩` with
   `obtain ⟨T1, T2, T3, T4⟩ := obsTable_bit_facts`, `obtain ⟨P1, P2, P3⟩ := obsTable_pair_facts`, and the seed
   normalisations (each `simp [seed64, show … by omega]`, since `seed64 r = if r.val < 32 then … else …`):
   - `hs_lo (r : Fin 64) (h : r.val < 32) : BitVec.ofNat 64 r.val = seed64 r`;
   - `hs_hi (r : Fin 64) (h : 32 ≤ r.val) : BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32) = seed64 r`.
   Fields:
   - `lin_indep`: `intro mask c1 chi hcard h; exact obsTable_lin_indep mask c1 chi hcard (fun r => by rw [← obsTable_eq r]; exact h r)`.
   - `not_zero_B0_16`: `intro i; obtain ⟨r, hr, hb⟩ := T1 i; refine ⟨⟨r.val, hr⟩, ?_⟩`; goal
     `(decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val = true`; `rw [hs_lo r (by omega), obsTable_eq]; exact hb`.
   - `not_one_B1_16`: `obtain ⟨r, h1, h2, hb⟩ := T2 i`; witness `⟨r.val - 32, by omega⟩ : Fin 16`;
     `rw [hs_hi r h1, obsTable_eq]; exact hb`.
   - `not_one_B0_hi16`: `obtain ⟨r, h1, h2, hb⟩ := T3 i`; witness `⟨r.val - 16, by omega⟩`; rewrite
     `16 + (r.val - 16) = r.val` (omega), then `hs_lo r h2`, `obsTable_eq`.
   - `ne_w4_B0`: `obtain ⟨r, hr, hb⟩ := T4 i`; witness `⟨r.val, hr⟩ : Fin 32`; rewrite both occurrences of
     `BitVec.ofNat 64 r.val` with `hs_lo r hr`, then `obsTable_eq`; `exact hb`.
   - `pair_not_imp_hi`, `pair_not_imp_w4`: `intro l i; simp only [obsTable_eq]; exact P1 l i` (resp. `P2 l i`) —
     the goal contains `decorationObs 1 0 (seed64 r)` under `∃ r`, which `simp only [obsTable_eq]` rewrites to `obsTable[r]`.
   - `pair_and_not_zero_B0`: `obtain ⟨r, hr, h1, h2⟩ := P3 i j`; witness `⟨r.val, hr⟩ : Fin 32`;
     `rw [hs_lo r hr, obsTable_eq]; exact ⟨h1, h2⟩`.

## 4. Supporting Evidence & Positive Test Cases

All numbers from `scratch/verify.py` and `scratch/verify2.py` (this node), which re-implement `decorationSeed`
independently from `Minecraft/Reference.lean` (xSetSeed/mix64/next64/nextLongJ with sign extension) and parse the
hex tables directly out of `Minecraft/Slop.lean`.

- **E1 (s2).** All 64 entries: `decorationSeed(seed64 r, 1, 0) == obsTable[r]` — exact match. Samples:
  r=0 → `0xa2ca487ccbc22d70`, r=1 → `0x1a7acb25988f2031`, r=32 (w = all ones) → `0x86924210c0dd642f`,
  r=63 (w = allOnes ^ 31) → `0xff8ff0aedf20a330`.
- **E2 (s6).** `(o(w) ⊕ w) mod 32 = 16` on 2000 random 64-bit seeds and on all 64 table seeds
  (e.g. r=0: `0x…70 ⊕ 0x00 = 0x10`; r=33: `0x…2e ⊕ 0x…fe`, low 5 bits `0x0e ⊕ 0x1e = 0x10`).
- **E3 (s3, C1–C3).** For all 64 j: `rowComb(dualRows[j]) = dualPiv(j) ⊕ (u62[j] ? 2^62 : 0)`,
  `parity(dualRows[j]) = [j = 63]`, `parity(dualRows[j] & 0xffffffff00000000) = u65[j]`. All hold.
- **E4 (s3 cross-check).** Independent Gaussian elimination on the 64×66 matrix `[col_0..col_63, 1, v_hi]`:
  rank 64, nullity 2, nonzero null-vector weights `[29, 36, 37]`. Popcounts: `u62` 28, `u65` 36, `u62^u65` 34
  (+1, +1, +2 for the non-pivot columns themselves) — consistent with C1–C3.
- **E5 (s4, s5).** All seven table facts hold with 0 failures (64 indices / 4096 pairs each).
  Worst-case first witness index for the pair facts: 41, 29, 28 (1-based), so the `∃ r` search is short.
- **E6 (s3f witnesses).** Bits below 62: `u62` has 28 set, first seven `[1,3,7,9,10,15,16]`; `u65` has 34, first
  seven `[2,3,4,5,8,9,10]`; `u62^u65` has 32, first seven `[1,2,4,5,7,8,11]`. Checked: in each nonzero case
  `(m62 ∧ u62[t]) ⊕ (chi ∧ u65[t]) = 1` at all seven t, and all t < 62.
- **E7.** No dependency among ≤ 3 of the 66 columns (brute force, 66 + 2145 + 45760 = 47 971 subsets) — consistent with min weight 29.
- **E8 (s3d step).** The 8-variable Bool tautology holds in all 256 assignments.
- **E9 (Lean).** `#check` probe confirmed: `decorationSeed_xor_mask_setWidth` (shape above), `BitVec.getLsbD_setWidth`,
  `BitVec.getLsbD_xor`, `BitVec.getLsbD_twoPow`, `BitVec.getLsbD_allOnes`, `BitVec.eq_of_getLsbD_eq`,
  `Finset.card_le_card`, `Nat.one_dvd`, `obsTable[(5 : Fin 64)]` elaborates, and `Decidable` instances exist for
  `∃ r : Fin 64, r.val < 16 ∧ obsTable[r].getLsbD 3 = true`, for the nested `∀ l i, ∃ r` pair statements and for
  `∀` over 8 Bools. Forced weights per case (E6 script): 29, 37, 36.

## 5. Adversarial Refutation & Falsification Attempts

1. **Is the table right?** Recomputed from scratch with an independent Python port; all 64 match (E1). The port
   is anchored to the Lean definition (sign-extended 32-bit halves, `|1`, `16*X*a + 16*Z*b`, xor with world).
   If the port were wrong, E1 would have to fail on 64 random-looking 64-bit words — it does not.
2. **Bit-order conventions of the certificate.** The parent described `dualRows` via `colVec`; I re-derived the
   certificate in the *row-combination* form actually used by the proof (C1) and verified that form directly (E3),
   with bit r of a `u64` = `getLsbD r` = `(x >> r) & 1`. A transposed convention would have failed E3.
3. **Off-by-one in the pivot map.** `piv 62 = 63` and `piv 63 = 64 (all-ones)`: encoded as `dualPiv 62 = twoPow 63`,
   `dualPiv 63 = 0` together with C2 `⟨D_j, 1⟩ = [j = 63]`. E3 checks exactly this.
4. **Boundary of the weight bound.** `lin_indep` needs weight ≤ 6; minimum nonzero dependency weight is 29 (E4).
   Using 7 explicit witnesses below 62 avoids any `Finset.card` evaluation of a 64-bit filter.
5. **Parsing of `^^` vs `&&`.** `&&` binds tighter than `^^`, and `^^` is left-associative: the hypothesis is
   `(dot ^^ c1) ^^ (chi && hi)`. The s3d tautology was checked with this bracketing.
6. **Fin 16 / Fin 32 witnesses vs Fin 64 table index.** Table facts use `r : Fin 64` plus range bounds, so no
   `getElem` side goals arise; the assembly converts with `⟨r.val - 32, _⟩` etc. and the `16 + (r - 16) = r`
   rewrite. Checked: TF2 range [32,48) ↔ B1[:16] (`seed64 r = allOnes ^^^ ofNat (r-32)`), TF3 range [16,32) ↔
   `ofNat (16 + r')`.
7. **`ne_w4_B0` RHS.** The field compares with `(BitVec.ofNat 64 r).getLsbD 4`, not `seed64`. After `hs_lo` both
   sides become `seed64 r`, matching TF4. For r < 32 this bit is `r.testBit 4`; E5 used that.
8. **Kernel cost.** Precedent `missMask_eq` (Naive.lean) evaluates 512 `decorationSeed`s with plain `decide`; s2
   needs 64. s4/s5 involve only literal `getLsbD`s. No `native_decide`, no `bv_decide` anywhere.
9. **Name clash at assembly.** Helpers named `obs_*` so the plan also compiles inside `Minecraft/Slop.lean`,
   where CircuitIR's `gf2Dot_*` exist. (In Slop.lean they could be replaced by `gf2Dot_xor_right`,
   `gf2Dot_zero_right`, `gf2Dot_unit_right`, which have the same content.)

No counterexample found; the target is true on all evidence.

## 6. Freshness & Anti-Recycling Audit

- First planning pass on this node (0 proof attempts, 0 decomposition attempts, no §6 history, no §9 ledger,
  no own `findings.md`). Parent blueprint `[s4]` was the starting point; this plan confirms its data and
  sharpens it: (i) table facts are stated with `Fin 64` indices to avoid side goals, (ii) the dual certificate is
  restated in the row-combination form the proof actually needs and re-verified, (iii) the gf2 helpers are
  re-proved because the scaffold does not import CircuitIR.
- No child recycles a failed subgoal; no step cites an unproved node. The four children (`obsTable_eq`,
  `obsTable_lin_indep`, `obsTable_bit_facts`, `obsTable_pair_facts`) are new names. The only cited results are the
  proved repository theorem `decorationSeed_xor_mask_setWidth` and core/Mathlib `BitVec`/`Finset` lemmas.

## 7. Open Risks

- **s2 kernel time.** If `fin_cases r <;> decide +kernel` over 64 seeds is too slow in one declaration, split into
  four 16-seed lemmas (recipe in s2). `decide +kernel` adds no axiom (it is `of_decide_eq_true rfl` checked by the
  kernel); `native_decide` is forbidden.
- **s4/s5 `decide` elaboration.** If plain `decide` times out in the elaborator, use `decide +kernel`; if still too
  slow, use the transposed column table + bitmask fallback described in s4.
- **s3 rewriting friction.** `obsTable[(⟨k,hk⟩ : Fin 64)]` vs `obsTable[k]` (by `Fin.getElem_fin` / `rfl`), and
  `gf2InnerProduct = gf2DotAux 64` (by `rfl`). Neither is mathematical; both are definitional.
