# Blueprint: card57_obs_pair_highBits
Revision: 1

## 1. Statement

Target (verbatim from the briefing, §2):

```lean
theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val)
```

In words: write $o_i(w)$ for `(obs w).getLsbD i` and $w_k$ for `w.getLsbD k`. If `obs`
satisfies `DecObsProps`, then no XOR of two observation bits $o_{i_0}\oplus o_{i_1}$ equals, for
every state $w$, the XOR $w_a\oplus w_b$ of two **distinct** high state bits $a,b\ge4$.
No difference from the formal signature. (`i₀ = i₁` is allowed and must be handled.)

Fields of `DecObsProps` used (definition in the root scaffold
`nodes/decoration_seed_3_2pow58_impossible/proof_scaffold.lean`, lines 21-46, identical in
`Minecraft.Slop`; shapes `#check`-confirmed):
- `low_eq4 : ∀ w, (obs w).getLsbD 4 = !(w.getLsbD 4)`
- `lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card + c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64, (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false`
  (`&&` binds tighter than `^^`; `^^` is left-associative.)

Local definitions in the shared definitions block (not Mathlib, not CircuitIR — the scaffold does
not import `Minecraft.Computability.CircuitIR`, so `gf2Dot_xor`/`gf2Dot_unit` are **not** in scope):
```lean
def gf2DotAux {m : ℕ} : ℕ → BitVec m → BitVec m → Bool
  | 0, _, _ => false
  | k + 1, u, v => Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)
def gf2InnerProduct {m : ℕ} (u v : BitVec m) : Bool := gf2DotAux m u v
def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)
```

**Calibration.** This is one solid lemma: a three-way case split, each case a single application
of a `DecObsProps` field to an explicit witness/mask. Comparable in difficulty to a textbook
"evaluate a linear identity on a spanning family" exercise; harder than the sibling
`card57_obs_and_highBit` (one witness) because it needs the GF(2) linearity of `gf2InnerProduct`.
The only genuinely separable pieces are the two inner-product facts and one bit fact about `seed64`;
I split those off as three tiny independent children (they are generic and reusable) and keep the
case analysis as the `[ELEM]` body.

## 2. Strategy

On the 64 test states `seed64 r`, every bit $k\ge5$ equals $d_r := [r\ge32]$, and bit 4 equals
$\lnot o_4$ by `low_eq4`. Hence the supposed identity $o_{i_0}\oplus o_{i_1}=w_a\oplus w_b$ becomes,
on those states, a GF(2)-linear relation among at most three observation bits, the constant 1 and
$d_r$ — exactly the kind of relation `lin_indep` forbids (weight budget 6). If $a,b\ge5$ the relation
is $o_{i_0}\oplus o_{i_1}=0$ with mask $e_{i_0}\oplus e_{i_1}\ne0$; if one of them is 4 the relation is
$o_{i_0}\oplus o_{i_1}\oplus o_4\oplus1\oplus d_r=0$, forcing `c1 = true` which `lin_indep` refutes.
The degenerate case $i_0=i_1$ is killed by the single state $w=2^a$. No crux: the difficulty is a
routine distributed case analysis; the only non-trivial machinery (linearity of the local
`gf2InnerProduct`) is split into children s1, s2, copied from `Minecraft/Computability/CircuitIR.lean`.
(Mechanism taken from the parent blueprint `nodes/mixed_regime_card57_impossible/scratch/blueprint.md`
step s3, re-verified here.)

## 3. Proof

### Notation / bit facts (all closed by `simp`/`rw` with the `#check`-confirmed lemmas)
- (BF4) for `a k : ℕ`, `a < 64`: `(BitVec.twoPow 64 a).getLsbD k = decide (a = k)`.
  From `BitVec.getLsbD_twoPow : (BitVec.twoPow w i).getLsbD j = (decide (i < w) && decide (i = j))`
  and `decide (a < 64) = true`.
- (BF0) `(0 : u64).getLsbD k = false` (`BitVec.getLsbD_zero`, after `BitVec.ofNat_eq_ofNat` if needed; `simp` does it).
- `Fin.val_ne_of_ne : i ≠ j → i.val ≠ j.val`.

### Steps

1. [s1] [LEMMA] pairHB_gf2Dot_xor : for every `m` and `u v z : BitVec m`, `gf2InnerProduct (u ^^^ v) z = (gf2InnerProduct u z ^^ gf2InnerProduct v z)`.

   ```lean
   theorem pairHB_gf2Dot_xor {m : ℕ} (u v z : BitVec m) :
       gf2InnerProduct (u ^^^ v) z = (gf2InnerProduct u z ^^ gf2InnerProduct v z)
   ```
   Proof sketch (verbatim adaptation of `gf2Dot_xor`, `Minecraft/Computability/CircuitIR.lean`
   lines 38-48, which is proved there for the identical definition). Show the stronger
   `∀ k, gf2DotAux k (u ^^^ v) z = (gf2DotAux k u z ^^ gf2DotAux k v z)` and specialise `k := m`
   (`gf2InnerProduct` unfolds to `gf2DotAux m`). Induction on `k`:
   - `k = 0`: both sides `false` (`rfl`: `false = false ^^ false` reduces).
   - `k+1`: unfold `gf2DotAux`, rewrite with IH and `BitVec.getLsbD_xor`; the goal is the Bool identity
     `(A ^^ B) ^^ ((c ^^ d) && e) = (A ^^ (c && e)) ^^ (B ^^ (d && e))`, true for all 32 assignments
     (`decide` on `∀ A B c d e : Bool, …`, as in CircuitIR). Distributivity of `&&` over `^^` plus
     associativity/commutativity of `^^`.

2. [s2] [LEMMA] pairHB_gf2Dot_twoPow : for every `n`, `z : BitVec n` and `idx : Fin n`, `gf2InnerProduct (BitVec.twoPow n idx.val) z = z.getLsbD idx.val`.

   ```lean
   theorem pairHB_gf2Dot_twoPow {n : ℕ} (z : BitVec n) (idx : Fin n) :
       gf2InnerProduct (BitVec.twoPow n idx.val) z = z.getLsbD idx.val
   ```
   Proof sketch (verbatim adaptation of `gf2Dot_unit`, CircuitIR lines 50-66). Prove the invariant
   `∀ k ≤ n, gf2DotAux k (twoPow n idx) z = if idx.val < k then z.getLsbD idx.val else false`
   by induction on `k`; then at `k = n` the `if` is true because `idx.val < n` (`ite_eq_left`/`if_pos idx.isLt`).
   - `k = 0`: LHS `false`, RHS `if idx < 0 …` = `false` (`simp [gf2DotAux]`).
   - `k+1` with `k+1 ≤ n`: `(twoPow n idx).getLsbD k = decide (idx.val = k)` (BF4 form, `k < n`).
     Unfold: LHS `= IH-value ^^ (decide (idx = k) && z_k)`.
     If `idx.val = k`: IH value is `false` (since `¬ k < k`), so LHS `= z_k = z_idx`, and RHS
     `= z_idx` since `idx < k+1`. If `idx.val ≠ k`: the new term is `false`, LHS = IH value
     `= if idx < k …`, and `idx < k+1 ↔ idx < k` (omega), so RHS agrees.

3. [s3] [LEMMA] pairHB_seed64_getLsbD_high : for `r : Fin 64` and `5 ≤ k < 64`, `(seed64 r).getLsbD k = decide (32 ≤ r.val)`.

   ```lean
   theorem pairHB_seed64_getLsbD_high (r : Fin 64) (k : ℕ) (hk5 : 5 ≤ k) (hk : k < 64) :
       (seed64 r).getLsbD k = decide (32 ≤ r.val)
   ```
   Proof sketch. `have h2k : 32 ≤ 2 ^ k := (by norm_num : 32 = 2^5) ▸ Nat.pow_le_pow_right (by norm_num) hk5`.
   Unfold `seed64`, split on `r.val < 32`.
   - `r < 32`: `(BitVec.ofNat 64 r).getLsbD k = (decide (k < 64) && r.testBit k)` (`BitVec.getLsbD_ofNat`);
     `r.testBit k = false` by `Nat.testBit_lt_two_pow` with `r < 32 ≤ 2^k`. So LHS `= false`, and
     `decide (32 ≤ r) = false` since `r < 32`.
   - `r ≥ 32`: `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes` (`= decide (k < 64) = true`),
     `BitVec.getLsbD_ofNat`, and `(r-32).testBit k = false` since `r - 32 < 32 ≤ 2^k` (omega for
     `r - 32 < 32` from `r < 64`). So LHS `= true ^^ false = true = decide (32 ≤ r)`.

4. [s4] [ELEM] Main proof. `intro i₀ i₁ a b ha hb hab h`, where
   `h : ∀ w, (o_{i₀}(w) ^^ o_{i₁}(w)) = (w_a ^^ w_b)`. Let `hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab`.
   Case split on `i₀ = i₁`, then on `a.val = 4`, `b.val = 4`, else.

   **Case A: `i₀ = i₁`** (`subst`). Specialise `h (BitVec.twoPow 64 a.val)`. LHS `= x ^^ x = false`
   (`Bool.xor_self`). RHS: by BF4, bit `a` is `decide (a = a) = true`, bit `b` is
   `decide (a.val = b.val) = false` (by `hab'`), so RHS `= true ^^ false = true`. `false = true`,
   contradiction. (`simp [BitVec.getLsbD_twoPow, a.isLt, hab'] at this` should close it.)

   From here `hi : i₀ ≠ i₁`, hence `hi' : i₀.val ≠ i₁.val`.

   **Case B: `5 ≤ a.val` and `5 ≤ b.val`** (i.e. `a.val ≠ 4`, `b.val ≠ 4`, with `ha, hb`; omega).
   Put `mask := BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val`.
   Apply `hobs.lin_indep mask false false hweight hrel` and get `hmask : mask = 0`.
   - `hweight`: `(univ.filter (fun i => mask.getLsbD i.val = true)).card + false.toNat + false.toNat ≤ 6`.
     Show `univ.filter … ⊆ {i₀, i₁}`: for `i` in the filter, `mask.getLsbD i = (decide (i₀.val = i.val) ^^ decide (i₁.val = i.val)) = true`
     (`BitVec.getLsbD_xor`, BF4), so `i₀.val = i.val` or `i₁.val = i.val` (if both decides were
     false the XOR is false), hence `i = i₀ ∨ i = i₁` by `Fin.ext`, i.e. `i ∈ {i₀, i₁}` (`Finset.mem_insert`,
     `Finset.mem_singleton`). Then `Finset.card_le_card` and `Finset.card_le_two` give card `≤ 2`;
     `Bool.toNat_false` twice; `omega`.
   - `hrel`: fix `r`, set `w := seed64 r`, `d := decide (32 ≤ r.val)`.
     `gf2InnerProduct mask (obs w) = (gf2InnerProduct (twoPow i₀) (obs w) ^^ gf2InnerProduct (twoPow i₁) (obs w))`
     by s1, `= (o_{i₀}(w) ^^ o_{i₁}(w))` by s2 (with `idx := i₀`, `idx := i₁`),
     `= (w_a ^^ w_b)` by `h w`, `= (d ^^ d)` by s3 at `k := a.val` (`5 ≤ a`, `a.isLt`) and `k := b.val`,
     `= false` (`Bool.xor_self`). So the expression is `false ^^ false ^^ (false && d) = false` (`simp`).
   - Contradiction: `congrArg (fun x : u64 => x.getLsbD i₀.val) hmask` gives
     `mask.getLsbD i₀ = (0 : u64).getLsbD i₀`. LHS `= decide (i₀ = i₀) ^^ decide (i₁.val = i₀.val) = true ^^ false = true`
     (BF4, `hi'.symm`); RHS `= false` (BF0). `simp [mask, BitVec.getLsbD_twoPow, hi'] at this` /
     `Bool.true_ne_false`.

   **Case C: `a.val = 4`** (then `5 ≤ b.val` since `a.val ≠ b.val` and `4 ≤ b`; omega).
   Let `f4 : Fin 64 := ⟨4, by decide⟩` and
   `mask := BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 4`
   (parsed `(t₀ ^^^ t₁) ^^^ t₄`; note `f4.val = 4` definitionally, so s2 applies with `idx := f4`).
   Apply `hobs.lin_indep mask true true hweight hrel` and take the second component
   `hc1 : true = false`, which is the contradiction (`Bool.true_ne_false` / `cases`).
   - `hweight`: filter `⊆ {i₀, i₁, f4}` exactly as in Case B (the bit of `mask` at `i` is
     `decide (i₀ = i) ^^ decide (i₁ = i) ^^ decide (4 = i)`; if it is `true`, one of the three decides is
     `true`). `Finset.card_le_card` + `Finset.card_le_three`: card `≤ 3`; `Bool.toNat_true` twice;
     `3 + 1 + 1 = 5 ≤ 6`, omega. (When `4 ∈ {i₀,i₁}` the real weight is 1; the bound `≤ 3` still holds.)
   - `hrel`: fix `r`, `w := seed64 r`, `d := decide (32 ≤ r.val)`, `x₀ := o_{i₀}(w)`, `x₁ := o_{i₁}(w)`,
     `y := o_4(w) = (obs w).getLsbD 4`.
     * Inner product: s1 twice, s2 three times: `gf2InnerProduct mask (obs w) = ((x₀ ^^ x₁) ^^ y)`.
     * `h w` with `a.val = 4` (rewrite `a.val` to `4`): `(x₀ ^^ x₁) = (w.getLsbD 4 ^^ w.getLsbD b.val)`.
     * `hobs.low_eq4 w : y = !(w.getLsbD 4)`, so `w.getLsbD 4 = !y` (`Bool.not_not`, or case on `w.getLsbD 4`).
     * s3 at `k := b.val`: `w.getLsbD b.val = d`.
     * Hence `x₀ ^^ x₁ = (!y ^^ d)` and the expression is `((!y ^^ d) ^^ y) ^^ true ^^ (true && d)`.
       This is `false` for all `y d : Bool` (`cases y <;> cases d <;> rfl`; checked in §4).
     Practical route: `generalize` the four Bools `x₀ x₁ y (w.getLsbD 4)` after collecting the facts
     `hxy : (x₀ ^^ x₁) = (w4 ^^ d)`, `hy : y = !w4`, then `subst`/`rw` and `cases w4 <;> cases d <;> simp_all`
     (or `revert … ; decide`).

   **Case D: `b.val = 4`** (then `5 ≤ a.val`). Identical to Case C with the roles of `a` and `b`
   swapped: first restate `h' : ∀ w, (o_{i₀} ^^ o_{i₁}) = (w_b ^^ w_a)` using `Bool.xor_comm` on the RHS,
   then run Case C's argument with `(b, a)` in place of `(a, b)`. (Alternatively, run Case C on
   `h` directly: the RHS becomes `w_a ^^ w_4 = d ^^ !y`, and the same `cases` closes it.)
   To avoid duplicating the text, the prover may first prove Case C as a local
   `have key : ∀ p q : Fin 64, p.val = 4 → 5 ≤ q.val → (∀ w, (o_{i₀} ^^ o_{i₁}) = (w_p ^^ w_q)) → False`
   and apply it to `(a, b, h)` and to `(b, a, h')`.

   Exhaustiveness: `i₀ = i₁` or not; if not, from `4 ≤ a`, `4 ≤ b`, `a.val ≠ b.val`: either
   `a.val = 4` (C), or `b.val = 4` (D), or both `≥ 5` (B). (omega.)

## 4. Supporting Evidence & Positive Test Cases

`scratch/test_cases.py` (all assertions pass):
- **BF5 / s3**: for all `r < 64` and `5 ≤ k < 64`, bit `k` of `seed64 r` equals `[r ≥ 32]` (exhaustive, 3776 checks).
- Bit 4 of `seed64 r` is *not* constant: it is `0` for `r ∈ [0,16) ∪ [48,64)` and `1` for `r ∈ [16,48)`.
  This is why the case `a = 4` cannot be treated like Case B and needs `low_eq4`.
- **BF4**: `twoPow a` has bit `k` iff `a = k` (exhaustive, 4096 checks).
- **s1/s2 (IP1/IP2)**: 2000 random 64-bit triples: `dot(u^w, v) = dot(u,v) ^ dot(w,v)`, `dot(e_i, v) = v_i`.
- **Case C identity**: over all 16 assignments of `(x₀,x₁,y,d)` with `x₀⊕x₁ = ¬y⊕d`, the relation
  `(x₀⊕x₁⊕y)⊕1⊕(1∧d) = 0`. Concretely: `y=0,d=0`: `x₀⊕x₁=1`, `1⊕0⊕1⊕0 = 0`; `y=0,d=1`: `x₀⊕x₁=0`,
  `0⊕0⊕1⊕1=0`; `y=1,d=0`: `x₀⊕x₁=0`, `0⊕1⊕1⊕0=0`; `y=1,d=1`: `x₀⊕x₁=1`, `1⊕1⊕1⊕1=0`.
- **Case B identity**: `x₀⊕x₁ = d⊕d = 0` gives relation `0⊕0⊕(0∧d) = 0`.
- **Weights**: `|e_{i₀}⊕e_{i₁}⊕e_4| ≤ 3` for all `i₀,i₁ < 64`; `e_{i₀}⊕e_{i₁} ≠ 0` whenever `i₀ ≠ i₁`.
- **On the real observation function** (parent node's `scratch/test_cases.py`, using `obsTable` from
  `Minecraft/Slop.lean`): the conclusion holds for all `i₀ ≠ i₁` and the representative pairs
  `(a,b) ∈ {(5,6),(4,5)}` (on `seed64` all bits ≥ 5 coincide, so these represent all pairs).
- `#check` probe (`scratch/probe.lean`, against `Minecraft.Slop`, compiles clean): all four statements
  (s1, s2, s3, target) elaborate as `Prop`; confirmed shapes of `DecObsProps.lin_indep`,
  `DecObsProps.low_eq4`, `BitVec.getLsbD_twoPow`, `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes`,
  `BitVec.getLsbD_ofNat`, `BitVec.getLsbD_zero`, `Nat.testBit_lt_two_pow`, `Nat.pow_le_pow_right`,
  `Finset.card_le_card`, `Finset.card_le_two`, `Finset.card_le_three`, `Finset.mem_insert`,
  `Finset.mem_singleton`, `Finset.mem_filter`, `Fin.val_ne_of_ne`, `Bool.xor_self`, `Bool.xor_comm`,
  `Bool.true_xor`, `Bool.not_xor`, `Bool.toNat_true`, `Bool.toNat_false`.

## 5. Adversarial Refutation & Falsification Attempts

- **Drop `a ≠ b`**: with `a = b` and `i₀ = i₁` both sides are identically `false`, so the claim is
  false; the hypothesis is genuinely used (Case A and Cases C/D's `5 ≤ other`).
- **Drop `4 ≤ a, b`**: for `a, b < 4`, `low_lt4` gives `o_a = w_a`, `o_b = w_b`, so `i₀ := a, i₁ := b`
  satisfies the identity. The bound is necessary; our proof uses it only to put `a, b` in `{4} ∪ [5,64)`.
- **`i₀ = i₁`**: mask `e_{i₀}⊕e_{i₁} = 0`, so `lin_indep` would give nothing in Case B — handled
  separately by Case A (state `2^a`). In Case C with `i₀ = i₁` the argument still works (c1 contradiction),
  but Case A already covers it, so no subtlety.
- **`4 ∈ {i₀, i₁}` in Case C**: mask may collapse to `e_{i₁}` (weight 1) or even more; the inner
  product is still `x₀⊕x₁⊕y` by linearity (s1/s2 apply to the syntactic mask regardless of
  cancellation), and the weight bound `≤ 3` still holds. Not a problem.
- **Case B with `i₀, i₁ ∈ {0..3}` or `= 4`**: no special role; mask nonzero because `i₀ ≠ i₁`.
- **Precedence trap in `lin_indep`**: displayed as `ip ^^ c1 ^^ chi && decide …`; since `&&` (35)
  binds tighter than `^^` (33), it is `(ip ^^ c1) ^^ (chi && decide …)`, which is what s4 computes.
- **`a = 4` but `b = 4`**: impossible by `a ≠ b`.
- **Could `lin_indep`'s weight be miscounted** (filter over `Fin 64` with `mask.getLsbD i.val`)?
  The subset argument only needs: bit true ⇒ `i ∈ {i₀,i₁(,4)}`; proven from BF4 + XOR case analysis.
No counterexample found.

## 6. Freshness & Anti-Recycling Audit

- §5/§6 of context: 0 prior attempts, no retired decompositions, no failed subgoals.
- s1, s2 are fresh restatements of CircuitIR's `gf2Dot_xor` / `gf2Dot_unit` for the scaffold's local
  `gf2InnerProduct` (needed because CircuitIR is not imported); no node in `get_accessible_nodes` states
  them. s3 is fresh (no accessible node states it).
- No step cites an unproved sibling. Proved lemmas in §10 are not needed.

## 7. Open Risks

- s4 Case C's final Bool step: after rewriting, the goal contains `w.getLsbD 4` and
  `(obs w).getLsbD 4` with `!`; if `rw [hobs.low_eq4]` fires in the wrong place, use `generalize`
  on the Bools first. Low risk (purely Boolean, 4 cases).
- s4 weight bounds: the filter is over `Finset.univ : Finset (Fin 64)` with a decidable `= true`
  predicate; the subset proof needs `simp` to turn `mask.getLsbD i.val` into decides. If `simp`
  normalises `decide (i₀.val = i.val)` to `i₀.val = i.val` or `i₀ = i`, the `Fin.ext` step adapts. Low risk.
- s2's invariant proof depends on `simp` behaviour with `ite`; CircuitIR's proof is verbatim available
  and compiles under the same toolchain for the identical definition.
