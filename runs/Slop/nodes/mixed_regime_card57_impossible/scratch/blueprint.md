# Blueprint: mixed_regime_card57_impossible
Revision: 1

## 1. Statement

Target (verbatim from the briefing, §2):

```lean
theorem mixed_regime_card57_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (hpos : 0 < rs.prod) (hle : rs.prod ≤ 2 ^ 58)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size = 3)
    (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hguessCard : (S_guess c).card = 57)
    (hmixCard : (S_mix c).card = 3)
    (hGmix : (G_mix c).card = 3)
    (hGconst : (G_const c).card = 0)
    (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 0)
    (hforce : digitWidth rs ≤ 58 ∨
      ∀ g : Fin rs.prod, (∀ j ∈ guessInIndices c, digitBits rs g j = true) →
        ∀ e : Fin (digitWidth rs), e ∉ guessInIndices c → digitBits rs g e = false) :
    False
```

In words. Write $D=\mathsf{digitWidth}\,rs$; the circuit reads $64+D$ input wires: obs wires
$o_i = (\mathsf{obs}\,w)_i$ ($i<64$, wire index $i$ = `Fin.castAdd D i`) and guess wires
$u_j = \mathsf{digitBits}\,rs\,g\,j$ (wire index `Fin.natAdd 64 j`). It has exactly 3 gates, all
three "mixed" (support contains an obs wire and a guess wire), every output bit $k$ must equal
$w_k$ when fed $(\mathsf{obs}\,w, g(w))$ for a suitable guess $g(w)$, outputs $0..3$ are obs-only,
57 outputs are guess-only and 3 outputs are mixed. We must show this configuration is impossible.
We use only the hypotheses `hobs, hsize, hinv, hinj, hobsSet, hguessCard, hmixCard, hGguess, hforce`;
`hpos, hle, hGmix, hGconst, hGobs` are not needed (harmless).

**Proof-graph scope warning.** In the proof-graph scaffold (`nodes/decoration_seed_3_2pow58_impossible/proof_scaffold.lean`)
the imports are `Minecraft.Decoration.Definition`, `Minecraft.Decoration.SeedSpace`,
`Minecraft.Computability.Reconstructor`, `Minecraft.Computability.Unranker` only. `gf2InnerProduct`
is a *local* definition there (identical to CircuitIR's), so `gf2Dot_xor` / `gf2Dot_unit` are **not**
in scope. Step s3 therefore re-proves the two inner-product facts it needs (proofs copied from
`Minecraft/Computability/CircuitIR.lean` lines 38-70, which are shown verbatim to work on the same definition).
`Cslib.Circuits` is not opened: write `Cslib.Circuits.Wire.gate`, `Cslib.Circuits.Program`, etc.

**Calibration.** This is a finite, explicit case analysis: comparable to one hard step of a
circuit lower-bound exercise (the parent sketched it in ~25 lines, `[s7]` of the parent blueprint).
Mathematically it splits into: (i) three pure facts about `DecObsProps` (each a 1-2 seed-family
evaluation), (ii) one generic structural fact about Gf2 programs (each gate is a constant or a
binary xor/and of earlier wires), (iii) one Finset-cardinality fact about the output classes, and
(iv) three small Boolean case analyses (gate 0, gate 1, final closing). The difficulty is mostly
formal bookkeeping, so I split it into 8 small children plus an elementary assembly.

## 2. Strategy

Fix a guess choice $g:\mathrm{u64}\to\mathrm{Fin}\;rs.\mathrm{prod}$ from `hinv`; then every wire
has a *semantic value* as a function of $w$: $o_i(w)$, $U(w,j):=\mathsf{digitBits}\,rs\,(g\,w)\,j$,
and each gate $r$ equals $w_{x_r}$ where $x_r\ge4$ is the output bit it carries. Every guess wire
$j\in J:=\mathsf{guessInIndices}\,c$ equals some $w_m$ with $m\ge4$. The idea (from the parent
blueprint `[s7]`, `nodes/decoration_seed_3_2pow58_impossible/scratch/blueprint.md`) is that the two
earliest gates must be XORs that each consume an "extra" guess wire $\alpha\notin J$, giving
$U(w,\alpha_0)=w_a\oplus o_{i_0}(w)$ and $U(w,\alpha_1)=w_b\oplus Z_1(w)$. The forcing disjunction
then closes: either there is at most one extra wire ($\alpha_0=\alpha_1$, eliminate it, contradict
a `DecObsProps` field) or all-ones on $J$ forces $U(w,\alpha_0)=0$ on $B_1[{:}16]$, forcing
$o_{i_0}\equiv1$ there, contradicting `not_one_B1_16`. The difficulty is distributed (no `[CRUX]`):
the formal weight is in s4 (program structure) and s7 (gate-1 case table).

Dependency shape: s1, s2, s3, s4, s5, s6, s7, s8 are mutually independent (s6/s7/s8 take the
conclusions of s1-s3 as *hypotheses*, so no child cites a sibling); s9 (assembly, `[ELEM]`) uses all.

## 3. Proof

### Notation used throughout
- $w_k :=$ `w.getLsbD k`, $o_i(w) :=$ `(obs w).getLsbD i`.
- $B_0 := \{\texttt{BitVec.ofNat 64 r} : r<32\}$, $B_0[{:}16]$: $r<16$; $B_1[{:}16] := \{\texttt{BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r} : r<16\}$.
- **Bit facts** (each child re-derives the ones it needs; all are one-line `simp` computations):
  - (BF1) $r<32,\ 5\le k$: `(BitVec.ofNat 64 r).getLsbD k = false`. Proof: `BitVec.getLsbD_ofNat` gives `decide (k<64) && r.testBit k`; `Nat.testBit_lt_two_pow` with $r<32=2^5\le2^k$ (`Nat.pow_le_pow_right`).
  - (BF2) $r<16,\ 4\le k$: same, `(BitVec.ofNat 64 r).getLsbD k = false` ($r<16=2^4\le 2^k$).
  - (BF3) $r<16,\ 4\le k<64$: `(BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r).getLsbD k = true`. Proof: `BitVec.getLsbD_xor`, `BitVec.getLsbD_allOnes` (= `decide (k<64)` = true), BF2.
  - (BF4) $a,k<64$: `(BitVec.twoPow 64 a).getLsbD k = decide (a = k)` (`BitVec.getLsbD_twoPow`: `decide (a<64) && decide (a=k)`).
  - (BF5) $r:\mathrm{Fin}\,64,\ 5\le k<64$: `(seed64 r).getLsbD k = decide (32 ≤ r.val)`. Proof: unfold `seed64`; if $r<32$ it is BF1 and `decide (32 ≤ r) = false`; otherwise BF3-style: `true ^^ (r-32).testBit k = true ^^ false` since $r-32<32\le2^k$.

### Steps

1. [s1] [LEMMA] card57_obs_and_highBit : for `obs : u64 → u64` with `hobs : DecObsProps obs`, `∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool, ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val`.

   ```lean
   theorem card57_obs_and_highBit (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val
   ```
   Proof sketch. Intro `i x hx Y h`. `obtain ⟨r, hr⟩ := hobs.not_one_B1_16 i`, so with
   `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val` we have `(obs w).getLsbD i = false`.
   Specialize `h w`: LHS `= (false && Y w) = false`. RHS `= w.getLsbD x = true` by BF3 ($r<16$, $4\le x<64$).
   `false = true` closes. (Mechanism: on $B_1[{:}16]$ every bit $\ge4$ is 1, so an AND producing such a bit
   forces $o_i\equiv1$ there.)

2. [s2] [LEMMA] card57_obs_eq_highBits : for `obs` with `DecObsProps obs`, no obs bit equals a single high bit $w_p$ ($p\ge4$), and no obs bit equals $w_p\oplus w_q$ for distinct $p,q\ge4$.

   ```lean
   theorem card57_obs_eq_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
       (∀ (i p : Fin 64), 4 ≤ p.val →
          ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val) ∧
       (∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
          ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
   ```
   Proof sketch (restriction to $B_0$, where bits $\ge5$ vanish).
   - Part 1, `h : ∀ w, o_i(w) = w_p`.
     - If `p.val = 4`: `obtain ⟨r, hr⟩ := hobs.ne_w4_B0 i` (`r : Fin 32`), `hr : o_i(ofNat r) ≠ (ofNat r).getLsbD 4`; but `h (ofNat r)` rewrites (with `p.val = 4`) to equality. Contradiction.
     - If `5 ≤ p.val`: `obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i` (`r : Fin 16`), `hr : o_i(ofNat r) = true`; `h (ofNat r)` gives `o_i(ofNat r) = (ofNat r).getLsbD p = false` (BF2). Contradiction.
   - Part 2, `h : ∀ w, o_i(w) = w_p ^^ w_q`, `p ≠ q`, both $\ge4$. Three cases:
     - `p.val = 4` (so `q.val ≥ 5` because `p ≠ q` via `Fin.ext`): `obtain ⟨r, hr⟩ := hobs.ne_w4_B0 i`; `h (ofNat r)` gives `o_i = (ofNat r)_4 ^^ (ofNat r)_q = (ofNat r)_4 ^^ false` (BF1, $r<32$) `= (ofNat r)_4`, contradicting `hr`.
     - `q.val = 4`: symmetric (`(ofNat r)_p = false` by BF1, `false ^^ x = x`).
     - both `≥ 5`: `obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i`; `h (ofNat r)` gives `o_i = false ^^ false = false` (BF2), contradicting `hr : o_i = true`.

3. [s3] [LEMMA] card57_obs_pair_highBits : for `obs` with `DecObsProps obs`, no XOR of two obs bits equals $w_a\oplus w_b$ for distinct $a,b\ge4$.

   ```lean
   theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
       ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
         ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
           (w.getLsbD a.val ^^ w.getLsbD b.val)
   ```
   Proof sketch. Intro everything and `h`.
   - **Inner-product facts (prove inline; `gf2Dot_*` are not in scope in the proof graph).**
     (IP1) `gf2InnerProduct (u ^^^ v) z = (gf2InnerProduct u z ^^ gf2InnerProduct v z)` and
     (IP2) `gf2InnerProduct (BitVec.twoPow 64 idx.val) z = z.getLsbD idx.val` for `idx : Fin 64`.
     Proofs: copy `gf2Dot_xor` and `gf2Dot_unit` from `Minecraft/Computability/CircuitIR.lean`
     (induction on the `gf2DotAux` fuel `k`; for IP1 the step is the Bool identity
     `(a ^^ b) ^^ ((c ^^ d) && e) = (a ^^ (c && e)) ^^ (b ^^ (d && e))` closed by `decide`; for IP2 the
     invariant is `gf2DotAux k (twoPow n idx) z = if idx < k then z.getLsbD idx else false` for `k ≤ n`).
   - **Case i₀ = i₁.** `h (BitVec.twoPow 64 a.val)`: LHS `= x ^^ x = false`; RHS `= true ^^ decide (a = b) = true` (BF4, `a ≠ b` as naturals by `Fin.val_ne_of_ne`). Contradiction. From now on `i₀ ≠ i₁`.
   - **Case 5 ≤ a, 5 ≤ b.** Let `mask := BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val`. Apply
     `hobs.lin_indep mask false false`:
     - weight: `{i | mask.getLsbD i = true} ⊆ {i₀, i₁}` (if `i ∉ {i₀,i₁}`, both twoPow bits are `false` by BF4), so card `≤ 2` (`Finset.card_le_card`, `Finset.card_le_two`/`card_insert_le`), total `≤ 2 + 0 + 0 ≤ 6`.
     - relation: for every `r : Fin 64`, by IP1, IP2 the inner product is `o_{i₀}(seed64 r) ^^ o_{i₁}(seed64 r)`; by `h (seed64 r)` this equals `(seed64 r)_a ^^ (seed64 r)_b = d ^^ d = false` where `d = decide (32 ≤ r)` (BF5 twice). So the expression `false ^^ false ^^ (false && _) = false`.
     - conclusion `mask = 0`. But `mask.getLsbD i₀ = true ^^ decide (i₁ = i₀) = true` (BF4, `i₀ ≠ i₁`) while `(0#64).getLsbD i₀ = false`. Contradiction.
   - **Case a = 4 (so 5 ≤ b).** Let `mask := twoPow i₀ ^^^ twoPow i₁ ^^^ twoPow 4`. Apply `hobs.lin_indep mask true true`:
     - weight: bits of mask lie in `{i₀, i₁, 4}`, card `≤ 3` (`Finset.card_le_three`), total `≤ 3 + 1 + 1 = 5 ≤ 6`.
     - relation, fix `r`, `w := seed64 r`, `d := decide (32 ≤ r)`: inner product `= o_{i₀} ^^ o_{i₁} ^^ o_4` (IP1 twice, IP2 thrice). By `hobs.low_eq4 w`: `o_4 = !w_4`, i.e. `w_4 = !o_4`. By BF5 `w_b = d`. `h w`: `o_{i₀} ^^ o_{i₁} = !o_4 ^^ d`. Then the expression is `(!o_4 ^^ d ^^ o_4) ^^ true ^^ (true && d)`, which is `false` for all Bool values (check by `cases o_4 <;> cases d <;> rfl` after substitution).
     - conclusion gives `true = false` (the `c1` component). Contradiction.
   - **Case b = 4 (so 5 ≤ a).** Identical with `a`,`b` swapped (`h` composed with `Bool.xor_comm` on the RHS).
   (Exhaustive since `a ≠ b`, both `≥ 4`: either both `≥ 5`, or exactly one is `4`.)

4. [s4] [LEMMA] card57_gf2_gate_cases : every gate of a Gf2 program is either a constant with empty support, or an xor/and of two wires that are inputs or strictly earlier gates, with support the union of theirs.

   ```lean
   theorem card57_gf2_gate_cases {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) :
       (p.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
         ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
       ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n g),
         (∀ k : Fin g, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
         (∀ k : Fin g, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
         p.wireSupport (Cslib.Circuits.Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
         ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
           (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
            else (p.trace gf2Interp x v && p.trace gf2Interp x v'))
   ```
   Proof sketch. Let `L := p.lines r` (Cslib `Program.lines`).
   - (Order) Prove by induction on `p` (generalizing nothing but `r`): `∀ r (arg) (k : Fin g), (p.lines r).wires arg = .gate k → k.val < r.val`.
     `empty`: `r : Fin 0` is absurd. `gate p line` (count `g+1`): split `r` with `Fin.lastCases`.
     For `r = Fin.last g`: `Program.lines_gate_last` gives `line.mapWires Wire.Renaming.castSucc.apply`, so by `Line.mapWires_wires`, `Wire.Renaming.castSucc_apply` the wire is `(line.wires arg).castSucc`; case the original wire: `input i ↦ input i` (`Wire.castSucc_input`, not a gate), `gate j ↦ gate j.castSucc` (`Wire.castSucc_gate`), so `k = j.castSucc` and `k.val = j.val < g = (Fin.last g).val`.
     For `r = r'.castSucc`: `Program.lines_gate_castSucc` gives `((p.lines r').wires arg).castSucc`; if that original is `gate j` then IH gives `j.val < r'.val`, and `k.val = j.val < r'.val = r'.castSucc.val`.
   - (Value) `Program.lines_eval p gf2Interp x r : (p.lines r).eval gf2Interp x (p.eval gf2Interp x) = p.eval gf2Interp x r`. Unfolding `Line.eval` and `Program.trace` (`trace = Wire.elim x (p.eval i x)`, so `p.trace i x ∘ L.wires` is literally `Wire.elim x (p.eval i x) ∘ L.wires`) this reads `gf2Interp L.op (p.trace gf2Interp x ∘ L.wires) = p.trace gf2Interp x (.gate r)` (the right side is `rfl`).
   - (Support) The same lemma with interpretation `supportInterpretation gf2Sig n` and inputs `fun i => {i}`: since `p.wireSupport = p.trace (supportInterpretation _ _) (fun i => {i})`, it reads `p.wireSupport (.gate r) = Finset.univ.biUnion (fun arg => p.wireSupport (L.wires arg))`.
   - State the three facts for `L` (with `∀ x` in the value fact), then `generalize p.lines r = L at *`, `obtain ⟨op, wires⟩ := L`, `cases op`:
     - `const b`: arity 0, `Finset.univ : Finset (Fin 0) = ∅`, biUnion `= ∅`; `gf2Interp (.const b) _ = b`. Left disjunct.
     - `xor`: right disjunct with `isXor := true`, `v := wires 0`, `v' := wires 1`; biUnion over `Fin 2` equals `wireSupport (wires 0) ∪ wireSupport (wires 1)` (`ext t; simp [Fin.exists_fin_two]`); value `gf2Interp .xor y = y 0 ^^ y 1`; order from (Order) at `arg = 0, 1`.
     - `and`: same with `isXor := false`, `gf2Interp .and y = y 0 && y 1`.

5. [s5] [LEMMA] card57_output_structure : combinatorial structure of the output classes.

   ```lean
   theorem card57_output_structure {D : ℕ} (c : Gf2Circuit (64 + D) 64) (hsize : c.size = 3)
       (hinj : Function.Injective c.outputs)
       (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
       (hguessCard : (S_guess c).card = 57)
       (hmixCard : (S_mix c).card = 3)
       (hGguess : (G_guess c).card = 0) :
       (∀ r : Fin c.size, ∃ x : Fin 64, 4 ≤ x.val ∧
           c.outputs x = Cslib.Circuits.Wire.gate r ∧
           wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
           wireUsesGuess c (Cslib.Circuits.Wire.gate r)) ∧
       (∀ j ∈ guessInIndices c, ∃ m : Fin 64, 4 ≤ m.val ∧
           c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∧
       57 ≤ (guessInIndices c).card
   ```
   Proof sketch.
   - (Input wires are never mixed.) For `ι : Fin (64+D)`, `c.program.wireSupport (.input ι) = {ι}` (`Program.wireSupport_input`), so `wireUsesObs c (.input ι) ↔ ι.val < 64` and `wireUsesGuess c (.input ι) ↔ 64 ≤ ι.val`; they cannot both hold.
   - (Index ≥ 4 for anything that uses a guess.) If `wireUsesGuess c (c.outputs k)` then `k ∉ S_obs c` (membership in `S_obs` requires `¬wireUsesGuess`), so `k ∉ {0,1,2,3}` by `hobsSet`, i.e. `4 ≤ k.val` (`decide`/`omega` over `Fin 64` after `simp`).
   - Part 1. Let `T := (S_mix c).image c.outputs`. By `Finset.card_image_of_injective` and `hinj`, `T.card = 3`. Every element of `T` is a gate wire: if `c.outputs k = .input ι` with `k ∈ S_mix c` then the input wire would be mixed, impossible. So `T ⊆ Finset.univ.image Cslib.Circuits.Wire.gate` (the gates of `Fin c.size`), whose card is `c.size = 3` (`card_image_of_injective`, `Wire.gate` injective by `Wire.gate.inj`; `Finset.card_fin`, `hsize`). By `Finset.eq_of_subset_of_card_le`, `T = univ.image gate`. Hence for every `r` there is `x ∈ S_mix c` with `c.outputs x = .gate r`; `x ∈ S_mix` gives `wireUsesObs c (c.outputs x) ∧ wireUsesGuess c (c.outputs x)`, i.e. the two support facts for `.gate r`, and `4 ≤ x.val` by the previous bullet.
   - Part 2. `j ∈ guessInIndices c` unfolds (`Finset.mem_filter`) to `∃ m, c.outputs m = .input (Fin.natAdd 64 j)`. That input wire uses a guess (`(Fin.natAdd 64 j).val = 64 + j ≥ 64`, `Fin.val_natAdd`), so `4 ≤ m.val`.
   - Part 3. For `k ∈ S_guess c`: `c.outputs k` is not a gate (if `= .gate r`, then `r ∈ G_guess c` by definition — `¬wireUsesObs ∧ wireUsesGuess` — contradicting `hGguess` via `Finset.card_eq_zero`), so it is `.input ι` with `64 ≤ ι.val`; put `j k := ⟨ι.val - 64, _⟩ : Fin D`, so that `c.outputs k = .input (Fin.natAdd 64 (j k))` (`Fin.ext`, `omega`) and `j k ∈ guessInIndices c`. The map `k ↦ j k` is injective on `S_guess c` (equal `j` ⇒ equal outputs ⇒ equal `k` by `hinj`). `Finset.card_le_card_of_injOn` gives `57 = (S_guess c).card ≤ (guessInIndices c).card`. (The parent's integration code — `hSguess_input`/`hJcard` in `context.md` §3 — contains exactly this argument in compiling Lean; reuse it.)

6. [s6] [LEMMA] card57_gate0_extra : a mixed first gate `o_i op u_j = w_a` forces an extra guess wire `α₀ ∉ J` with `u_{α₀} = w_a ⊕ o_{i₀}`.

   ```lean
   theorem card57_gate0_extra (obs : u64 → u64) {D : ℕ}
       (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
       (hTwo : ∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
         ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
       (J : Finset (Fin D)) (U : u64 → Fin D → Bool) (a : Fin 64) (ha : 4 ≤ a.val)
       (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧ ∀ w : u64, U w j = w.getLsbD m.val)
       (isXor : Bool) (i : Fin 64) (j : Fin D)
       (hval : ∀ w : u64, w.getLsbD a.val =
         (if isXor then ((obs w).getLsbD i.val ^^ U w j)
          else ((obs w).getLsbD i.val && U w j))) :
       ∃ i₀ : Fin 64, ∃ α₀ : Fin D, α₀ ∉ J ∧
         ∀ w : u64, U w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val)
   ```
   Proof sketch. `cases isXor`.
   - `false` (AND): `hAnd i a ha (fun w => U w j) (fun w => (hval w).symm)` is `False`.
   - `true` (XOR): `hval w : w_a = o_i ^^ U w j`. `by_cases hj : j ∈ J`.
     - `j ∈ J`: get `m, hm4, hma, hmU`. Then `∀ w, o_i(w) = w_a ^^ w_m` (from `w_a = o_i ^^ w_m`; Bool identity `x = y ^^ z → y = x ^^ z`, by `cases` on the three Bools). `hTwo i a m ha hm4 (Ne.symm hma)` gives `False`.
     - `j ∉ J`: take `i₀ := i`, `α₀ := j`; `U w j = w_a ^^ o_i(w)` from `w_a = o_i ^^ U w j` (Bool identity `x = y ^^ z → z = x ^^ y`).

7. [s7] [LEMMA] card57_gate1_extra : a mixed second gate (arguments among obs inputs, guess inputs, and gate 0 whose value is `w_a`) forces an extra guess wire `α₁ ∉ J` with `u_{α₁} = w_b ⊕ o_{i₁}` or `u_{α₁} = w_b ⊕ w_a`.

   ```lean
   theorem card57_gate1_extra (obs : u64 → u64) {D : ℕ}
       (hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
         ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val)
       (hTwo : ∀ (i p q : Fin 64), 4 ≤ p.val → 4 ≤ q.val → p ≠ q →
         ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD p.val ^^ w.getLsbD q.val))
       (J : Finset (Fin D)) (U : u64 → Fin D → Bool) (a b : Fin 64)
       (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
       (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ b ∧ ∀ w : u64, U w j = w.getLsbD m.val)
       (V : u64 → Option (Fin 64 ⊕ Fin D) → Bool)
       (hVnone : ∀ w : u64, V w none = w.getLsbD a.val)
       (hVobs : ∀ (w : u64) (i : Fin 64), V w (some (Sum.inl i)) = (obs w).getLsbD i.val)
       (hVguess : ∀ (w : u64) (j : Fin D), V w (some (Sum.inr j)) = U w j)
       (isXor : Bool) (d d' : Option (Fin 64 ⊕ Fin D))
       (hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨ (∃ i, d' = some (Sum.inl i)))
       (hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨ (∃ j, d' = some (Sum.inr j)))
       (hval : ∀ w : u64, w.getLsbD b.val =
         (if isXor then (V w d ^^ V w d') else (V w d && V w d'))) :
       ∃ α₁ : Fin D, α₁ ∉ J ∧
         ((∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
          (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val)))
   ```
   Descriptor meaning: `none` = gate 0 (value $w_a$; it uses both obs and guess), `some (inl i)` = obs wire $o_i$, `some (inr j)` = guess wire $u_j$.
   Helper facts: (T1) for `p : Fin 64`, `p ≠ b`: `(BitVec.twoPow 64 b.val).getLsbD p.val = false` and `(BitVec.twoPow 64 b.val).getLsbD b.val = true` (BF4).
   Proof sketch. `cases isXor`.
   - **AND (`false`)**: `hval w : w_b = V d && V d'`. Case on `hobsUse`:
     - `d = none`: at `w := twoPow 64 b`, `w_b = true` but `V d = w_a = false` (T1, `a ≠ b`), so `true = false && _`. Contradiction.
     - `d' = none`: symmetric (`_ && false = false`).
     - `d = some (inl i)`: `hAnd i b hb (fun w => V w d') (fun w => by rw [← hVobs]; exact (hval w).symm)`.
     - `d' = some (inl i)`: same after `Bool.and_comm`.
   - **XOR (`true`)**: `hval w : w_b = V d ^^ V d'`. Case on `d`, `d'` ∈ {`none`, `some (inl _)`, `some (inr j)`}, and for `inr j` on `j ∈ J`. Call `some (inr j)` with `j ∉ J` *extra*, and call `none` or `some (inr j)` with `j ∈ J` a *W-argument* with index `p` (`p := a` for `none`; `p := m` from `hJ` for `j ∈ J`), so that `V w · = w_p` with `4 ≤ p`, `p ≠ b`.
     1. `d = some (inr α)`, `α ∉ J`:
        - `d' = some (inr _)`: `hobsUse` fails (all four disjuncts are false by `Option.some_ne_none`, `Sum.inr_ne_inl`/injectivity). Contradiction.
        - `d' = some (inl i₁)`: `U w α = w_b ^^ o_{i₁}(w)` from `w_b = U w α ^^ o_{i₁}` (identity `x = y ^^ z → y = x ^^ z`). Left disjunct, `α₁ := α`.
        - `d' = none`: `U w α = w_b ^^ w_a` from `w_b = U w α ^^ w_a`. Right disjunct.
     2. `d' = some (inr α)`, `α ∉ J`, `d` not extra: symmetric to 1 (use `Bool.xor_comm` in `hval`); if `d = some (inr _)` then `hobsUse` fails.
     3. Neither argument is extra:
        - both `some (inl _)`: `hguessUse` fails. Contradiction.
        - both W-arguments with indices `p, q` (both `≠ b`): at `w := twoPow 64 b`: `true = false ^^ false`. Contradiction.
        - one `some (inl i)`, other a W-argument with index `p` (`4 ≤ p`, `p ≠ b`): `∀ w, o_i(w) = w_b ^^ w_p`; `hTwo i b p hb hp (Ne.symm hpb)` gives `False`.
     (These 3 groups cover all 9 shapes of `(d, d')` with the `J`-split.)

8. [s8] [LEMMA] card57_close : the two extra-wire equations together with the forcing disjunction are contradictory.

   ```lean
   theorem card57_close (obs : u64 → u64) {D : ℕ}
       (hOne : ∀ (i p : Fin 64), 4 ≤ p.val →
         ¬ ∀ w : u64, (obs w).getLsbD i.val = w.getLsbD p.val)
       (hPair : ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
         ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
           (w.getLsbD a.val ^^ w.getLsbD b.val))
       (hB1 : ∀ i : Fin 64, ∃ r : Fin 16,
         (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false)
       (J : Finset (Fin D)) (hJcard : 57 ≤ J.card) (U : u64 → Fin D → Bool)
       (hJ : ∀ j ∈ J, ∃ m : Fin 64, 4 ≤ m.val ∧ ∀ w : u64, U w j = w.getLsbD m.val)
       (a b : Fin 64) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b)
       (i₀ : Fin 64) (α₀ α₁ : Fin D) (hα₀ : α₀ ∉ J) (hα₁ : α₁ ∉ J)
       (h0 : ∀ w : u64, U w α₀ = (w.getLsbD a.val ^^ (obs w).getLsbD i₀.val))
       (h1 : (∃ i₁ : Fin 64, ∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ (obs w).getLsbD i₁.val)) ∨
             (∀ w : u64, U w α₁ = (w.getLsbD b.val ^^ w.getLsbD a.val)))
       (hforce : D ≤ 58 ∨
         ∀ w : u64, (∀ j ∈ J, U w j = true) → ∀ e : Fin D, e ∉ J → U w e = false) :
       False
   ```
   Proof sketch. `rcases hforce with hD | hF`.
   - **Case A (`D ≤ 58`).** `Jᶜ.card = Fintype.card (Fin D) - J.card = D - J.card ≤ 58 - 57 = 1` (`Finset.card_compl`, `Fintype.card_fin`, `omega`). `α₀, α₁ ∈ Jᶜ` (`Finset.mem_compl`), so `α₀ = α₁` (`Finset.card_le_one.mp`). Substituting, `∀ w, w_a ^^ o_{i₀}(w) = U w α₀ = U w α₁`.
     - `h1` right: `w_a ^^ o_{i₀} = w_b ^^ w_a` ⇒ `o_{i₀}(w) = w_b` (cancel `w_a`; Bool identity by `cases`). `hOne i₀ b hb` gives `False`.
     - `h1` left with `i₁`: `w_a ^^ o_{i₀} = w_b ^^ o_{i₁}` ⇒ `o_{i₀} ^^ o_{i₁} = w_a ^^ w_b` (Bool identity). `hPair i₀ i₁ a b ha hb hab` gives `False`.
   - **Case B (forcing).** `obtain ⟨r, hr⟩ := hB1 i₀`, `w := BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val`. For `j ∈ J`, `hJ` gives `m ≥ 4` with `U w j = w_m = true` (BF3; `m.val < 64`). So `hF w _ α₀ hα₀ : U w α₀ = false`. By `h0 w`: `false = w_a ^^ o_{i₀}(w) = true ^^ false = true` (BF3 for `w_a`, `hr` for `o_{i₀}`). Contradiction. (`h1`, `hα₁`, `hab` unused in this case.)

9. [s9] [ELEM] Assembly of the target from s1-s8.

   Write `D := digitWidth rs`, `J := guessInIndices c`.
   1. `choose g hg using hinv` — `g : u64 → Fin rs.prod`, `hg w : BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (g w))) = w`. Put `X w := inputWires rs (obs w) (g w)` and `U w j := digitBits rs (g w) j`.
   2. (Output bits.) `hbit : ∀ w (k : Fin 64), c.program.trace gf2Interp (X w) (c.outputs k) = w.getLsbD k.val`: from `congrArg (·.getLsbD k.val) (hg w)` and `simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte]` (exactly as in the parent integration code, context §3), with `Cslib.Circuits.Circuit.eval` unfolding to `c.program.trace _ _ ∘ c.outputs`.
   3. (Input values.) For `i : Fin 64`: `X w (Fin.castAdd D i) = (obs w).getLsbD i.val` (`inputWires_castAdd`; `RawBits.toBits` on `BitVec 64` is `id`, close by `rfl`). For `j : Fin D`: `X w (Fin.natAdd 64 j) = U w j` (`inputWires_natAdd`). And `c.program.trace gf2Interp (X w) (.input ι) = X w ι` (`Program.trace_input`).
   4. Obtain `⟨hgates, hJm, hJcard⟩ := card57_output_structure c hsize hinj hobsSet hguessCard hmixCard hGguess`.
   5. Let `r₀ r₁ : Fin c.size := ⟨0, by omega⟩, ⟨1, by omega⟩` (using `hsize`). From `hgates r₀`: `a, ha, hoa, hO₀, hG₀`; from `hgates r₁`: `b, hb, hob, _, _`. `a ≠ b`: else `.gate r₀ = .gate r₁`, so `r₀ = r₁` (`Wire.gate.inj`), false on values. Gate values: `∀ w, c.program.trace gf2Interp (X w) (.gate r₀) = w_a` (rewrite `← hoa`, `hbit w a`), similarly `= w_b` for `r₁`.
   6. `hJ` data: for `j ∈ J`, `hJm j` gives `m` with `4 ≤ m` and `c.outputs m = .input (Fin.natAdd 64 j)`; then `U w j = w_m` by `hbit w m` and step 3; `m ≠ a` and `m ≠ b` because `c.outputs m` is an input wire while `c.outputs a`, `c.outputs b` are gate wires (`Wire.noConfusion` / `cases`). This yields the three `hJ` shapes needed by s6, s7, s8.
   7. Obs facts: `hAnd := card57_obs_and_highBit obs hobs`, `⟨hOne, hTwo⟩ := card57_obs_eq_highBits obs hobs`, `hPair := card57_obs_pair_highBits obs hobs`, `hB1 := hobs.not_one_B1_16`.
   8. **Gate 0.** `rcases card57_gf2_gate_cases c.program r₀ with ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩`.
      - Constant: `hO₀ : ∃ t ∈ c.program.wireSupport (.gate r₀), t.val < 64` contradicts `hemp`.
      - Binary: `v` is not a gate (`hvlt k rfl : k.val < 0`), so `v = .input ι`; likewise `v' = .input ι'`. Use `Fin.addCases` on `ι`, `ι'` (val of `Fin.castAdd D i` is `i < 64`, of `Fin.natAdd 64 j` is `64 + j ≥ 64`: `Fin.val_castAdd`, `Fin.val_natAdd`). With `hsupp` and `Program.wireSupport_input`, `hO₀` says one of `ι, ι'` is `< 64`, `hG₀` says one is `≥ 64`:
        - `(castAdd i, castAdd i')`: contradicts `hG₀`; `(natAdd j, natAdd j')`: contradicts `hO₀`.
        - `(castAdd i, natAdd j)`: `htr` + step 3 + step 5 give `∀ w, w_a = if isXor then (o_i ^^ U w j) else (o_i && U w j)`. Apply s6.
        - `(natAdd j, castAdd i)`: same after `Bool.xor_comm` / `Bool.and_comm` inside the `if` (`cases isXor <;> simp [Bool.xor_comm, Bool.and_comm]`). Apply s6.
      Result: `i₀, α₀, hα₀, h0`.
   9. **Gate 1.** `rcases card57_gf2_gate_cases c.program r₁ with ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩`; constant branch as before (contradicts `wireUsesObs (.gate r₁)` from `hgates r₁`). Binary: for each of `v, v'` build a descriptor `e : Option (Fin 64 ⊕ Fin D)` with three properties
      (D1) `∀ w, c.program.trace gf2Interp (X w) v = V w e`,
      (D2) `(∃ t ∈ c.program.wireSupport v, t.val < 64) → e = none ∨ ∃ i, e = some (Sum.inl i)`,
      (D3) `(∃ t ∈ c.program.wireSupport v, 64 ≤ t.val) → e = none ∨ ∃ j, e = some (Sum.inr j)`,
      where `V w e := e.elim (w.getLsbD a.val) (Sum.elim (fun i => (obs w).getLsbD i.val) (fun j => U w j))` (so `hVnone, hVobs, hVguess` hold by `rfl`). Construction: if `v = .gate k` then `k.val < 1` so `k = r₀` (`Fin.ext`), take `e := none` (D1 by step 5; D2, D3 trivially left). If `v = .input (Fin.castAdd D i)`, take `some (inl i)` (D1 by step 3; D3 vacuous since the support is `{castAdd i}` with value `< 64`). If `v = .input (Fin.natAdd 64 j)`, take `some (inr j)` (D2 vacuous). Then `hobsUse`/`hguessUse` follow from `wireUsesObs/Guess c (.gate r₁)`, `hsupp` (`Finset.mem_union`) and (D2)/(D3); `hval` from `htr`, (D1) and the gate-value of `r₁`. Apply s7: `α₁, hα₁, h1`.
   10. **Close.** `hforce' : D ≤ 58 ∨ ∀ w, (∀ j ∈ J, U w j = true) → ∀ e, e ∉ J → U w e = false` is `hforce.imp id (fun h w => h (g w))`. Apply `card57_close obs hOne hPair hB1 J hJcard U hJ' a b ha hb hab i₀ α₀ α₁ hα₀ hα₁ h0 h1 hforce'`.

## 4. Supporting Evidence & Positive Test Cases

All computations below were done by `scratch/test_cases.py` using the 64-entry `obsTable` from
`Minecraft/Slop.lean` (`obsTable[r] = decorationSeed (seed64 r) 1 0`, cross-checked by the parent).

**Bit facts BF1-BF5** (exhaustively over the stated ranges): all `assert`s pass —
`bit(r,k)=0` for `r<32, 5≤k<64`; `bit(r,k)=0` for `r<16, 4≤k<64`; `bit(M^r,k)=1` for `r<16, 4≤k<64`
(`M = 2^64-1`); `bit(seed64 r, k) = [r ≥ 32]` for all `r<64, 5≤k<64`.

**The three obs facts on the real observation function** (instances of s1-s3 conclusions, checked
directly on the seed families, i.e. on the data the `DecObsProps` fields come from):

| claim | quantifier range | witness family | result |
|---|---|---|---|
| s1: `o_i && Y ≠ w_x` (`x ≥ 4`) — needs some `r<16` with `o_i(B1 r)=0` | all 64 `i` | `B1[:16]` | holds for all `i` (max #ones of any `o_i` on `B1[:16]` is 12 of 16) |
| s2 part 1: `o_i ≠ w_p` (`p ≥ 4`) | 64 × 60 pairs | `B0` | holds |
| s2 part 2: `o_i ≠ w_p ⊕ w_q` (`p≠q≥4`) | 64 × 60 × {4,5} (on `B0` all bits ≥5 coincide) | `B0` | holds |
| s3: `o_{i₀}⊕o_{i₁} ≠ w_a⊕w_b`, `i₀≠i₁` | 64×63 pairs × {(5,6),(4,5)} (on seed64 all bits ≥5 coincide, so these two represent all `(a,b)`) | `seed64` | holds |

Also: min over `i` of #`{r<16 : o_i(ofNat r)=1}` is 1 (so `not_zero_B0_16` holds but tightly — the
plan uses it only through `DecObsProps`, never through a numeric margin).

**Re-verification (resumed dispatch, same revision).** `scratch/test_cases.py` re-run: `s1 True s2a True
s2b True s3 True`. A `#check` probe (`scratch/probe.lean`, compiled clean against `Minecraft.Slop`) confirmed
the exact shapes of every Cslib/Mathlib name used in s4, s5, s9: `Program.lines`, `Program.lines_eval`,
`Program.lines_gate_last`, `Program.lines_gate_castSucc`, `Program.wireSupport` (definitionally
`program.trace (supportInterpretation σ n) (fun i => {i})`, with `supportInterpretation σ n _ s =
Finset.univ.biUnion s`), `Program.wireSupport_input`, `Program.trace_input`, `Line.mapWires_wires`,
`Wire.Renaming.castSucc_apply`, `Wire.castSucc_input`, `Wire.castSucc_gate`, `Wire.gate.inj`,
`Wire.input.inj`, `inputWires_castAdd`, `inputWires_natAdd`, `BitVec.getLsbD_ofFnLE`,
`BitVec.getLsbD_twoPow`, `BitVec.getLsbD_allOnes`, `BitVec.getLsbD_xor`, `BitVec.getLsbD_ofNat`,
`Nat.testBit_lt_two_pow`, `Finset.card_le_card_of_injOn`, `Finset.eq_of_subset_of_card_le`,
`Finset.card_compl`, `Finset.card_le_one`, `Finset.card_le_three`, `Finset.card_image_of_injective`.
`gf2Sig.Arity` is `0` for `const _` and `2` for `xor`/`and`; `gf2Interp` is `b`, `x 0 ^^ x 1`, `x 0 && x 1`
(`Minecraft/Computability/Unranker.lean` lines 59-73), as s4 assumes.
Bool check for s3 case `a = 4`: with `o_{i₀} ^^ o_{i₁} = !o_4 ^^ d`, the lin_indep expression is
`(!o_4 ^^ d ^^ o_4) ^^ true ^^ (true && d) = (true ^^ d) ^^ true ^^ d = false` for all `o_4, d`.

**Hand-worked instance of s4.** Program with one line `xor(input 3, input 70)` over `n = 64+D`, `D ≥ 7`:
`lines 0 = ⟨xor, ![input 3, input 70]⟩` (castSucc does not change input wires); support
`= {3} ∪ {70}`; value `x 3 ^^ x 70`. Mixed, matches the right disjunct with `isXor = true`.
A const line `⟨const true, Fin.elim0⟩` has support `univ(Fin 0).biUnion _ = ∅` and value `true`.

**Hand-worked instance of s6/s8 logic.** Suppose gate 0 = `o_7 ^^ u_{α}` carries output `a = 9`.
If `α ∈ J` with `u_α = w_{12}`, then `o_7 = w_9 ⊕ w_{12}`, which is `0` on all of `B0[:16]`; but the
table has `o_7(ofNat r) = 1` for some `r<16` (s2 check). If `α ∉ J` and forcing holds, at
`w = M ^ 5` (in `B1[:16]`) every `J`-wire reads `w_m = 1`, forcing `u_α = 0`, hence
`o_7(w) = w_9 = 1`; over all 16 such `w` this would make `o_7 ≡ 1` on `B1[:16]`, false by the s1 check.

**Case A cardinality.** `D = 58`, `|J| = 57`: `Jᶜ` has exactly one element, so `α₀ = α₁`.
`D = 57`, `|J| = 57`: `Jᶜ = ∅`, so `α₀ ∈ Jᶜ` is already impossible; the Lean proof does not need to
distinguish these, because `Jᶜ.card ≤ 1` plus `α₀, α₁ ∈ Jᶜ` gives `α₀ = α₁` via `Finset.card_le_one`
in both cases. (`|J| > D` cannot happen since `J ⊆ Fin D`; `omega` only needs `Jᶜ.card = D - J.card`
and `57 ≤ J.card`, `D ≤ 58`.)

## 5. Adversarial Refutation & Falsification Attempts

1. **Is the target secretly satisfiable?** The hypotheses are meant to be contradictory. I tried to
   build a satisfying circuit by hand: gate 0 must be `o_i ⊕ u_α` with `u_α = w_a ⊕ o_i` — this
   is realizable only if `w ↦ w_a ⊕ o_i(w)` is a digit bit of the guess, which is fine in isolation.
   The obstruction is global: with `D ≤ 58` there is one spare digit bit, so gates 0 and 1 share it,
   and with `D ≥ 59` the capacity bound forces all-ones blocks to zero their extra bit. No escape found.
2. **Gate 1 reading gate 0 twice.** `xor(gate0, gate0)` is syntactically mixed (gate 0 is mixed);
   value `0`, so `w_b ≡ 0`, refuted at `twoPow b`. `and(gate0, gate0) = w_a = w_b`, refuted at
   `twoPow b` (AND branch, `d = none`). Both covered in s7.
3. **Gate 0 with both inputs equal** (`xor(o_i, o_i)`): support `{i}` is not mixed — excluded by
   `hO₀ ∧ hG₀` in s9.8. Same for `(u_j, u_j)`.
4. **Gate 1 = `u_α ⊕ u_β`, both extra.** Not obs-using: `hobsUse` fails. Covered (s7 group 1).
5. **Gate 1 = `u_j ⊕ gate0` with `j ∈ J`**: `w_b = w_m ⊕ w_a`, refuted at `twoPow b` (both W-arguments; needs `m ≠ b` and `a ≠ b`, both provided). Covered.
6. **`i₀ = i₁` in Case A** (`o_{i₀} ⊕ o_{i₀} = 0 = w_a ⊕ w_b`): handled inside s3 by `twoPow a`.
7. **Bit 4 subtleties.** An output index can be 4 (since `S_obs = {0,1,2,3}`, bit 4 is guess or mixed).
   `w_4` on `B0` is not constant, which is why s2 uses `ne_w4_B0` when an index is 4, and s3 uses
   `low_eq4` + `c1 = true` when an index is 4. On `B1[:16]` bit 4 is 1 (r < 16), so s1/s8-Case B
   are uniform for `x ≥ 4`. Checked numerically (Section 4).
8. **`D` small.** If `D < 57`, `57 ≤ |J| ≤ D` is false — s5 Part 3 still proves `57 ≤ |J|` from
   the hypotheses, so the hypotheses are simply contradictory earlier; no case of the plan divides by
   or subtracts on `D` except `D - J.card` in s8, done with truncated subtraction and `omega`.
9. **Order of gates.** I rely on gate 0 reading only inputs and gate 1 reading only inputs or gate 0.
   This is exactly the "earlier" clause of s4, which holds because `Program.gate` only lets a line
   reference `Fin gateCount` prior gates (verified in `Cslib/.../Program.lean`: `Program.gate :
   Program σ n g → Line σ n g → Program σ n (g+1)`, and `lines` widens via `Wire.Renaming.castSucc`).
10. **Scope of `gf2Dot_*`.** Caught that the proof-graph scaffold lacks `Minecraft.Computability.CircuitIR`;
   s3 re-proves IP1/IP2 for the local `gf2InnerProduct` (identical definition, so CircuitIR's proofs transfer).
11. **`hforce` in the target is about all `g : Fin rs.prod`** — specializing to `g w` is legitimate
   (s9.10). Case B never needs gate 1.

## 6. Freshness & Anti-Recycling Audit

- Revision 1 of this node; §5 shows 0 proof and 0 decomposition attempts, §6 and §9 are empty,
  and no `findings.md` existed for this node. No retired subgoals exist to recycle.
- No step cites an unproved sibling. The siblings `decorationSeed_empirical_props`,
  `obsOnly_gate_bounds`, `mixed_regime_card58_impossible` are not used at all;
  `DecObsProps` is a hypothesis of the target. Proved siblings (`digitBits_allOnes_forcing` etc.)
  are not needed (`hforce` is already a hypothesis).
- Children s6, s7, s8 take the conclusions of s1, s2, s3 as explicit hypotheses (`hAnd`, `hOne`,
  `hTwo`, `hPair`, `hB1`), so no child depends on another child; only the s9 assembly combines them.
- All child names carry the `card57_` prefix to avoid accidental statement clashes in the DAG.

## 7. Open Risks

- **s4 dependent-type handling.** `generalize p.lines r = L at *` must happen after the three facts
  about `p.lines r` are stated; the `cases op` then needs `gf2Sig.Arity` to reduce (`gf2Sig` is an
  `abbrev`, `Arity` is defined by pattern matching, so `Fin (gf2Sig.Arity .xor)` reduces to `Fin 2`).
  If `generalize` is awkward, alternative: `rcases h : p.lines r with ⟨op, wires⟩` and rewrite `h` into
  the three facts.
- **s9.9 descriptor construction** is the longest elementary part (≈ 40 lines). If it proves
  unwieldy the prover may package it as a local `have desc : ∀ v : Wire _ c.size, (∀ k, v = .gate k → k.val < 1) → ∃ e, D1 ∧ D2 ∧ D3`.
- **s3 Bool normalisation**: the final per-seed identity is a 2-variable Bool tautology after
  rewriting `h`, `low_eq4`, BF5; if `simp` leaves it in an odd form, `cases` on the remaining Bools
  plus `decide` closes it.
- **s5 Part 1** relies on `Finset.eq_of_subset_of_card_le` with the image of `Wire.gate`; the
  `DecidableEq (Wire _ _)` instance exists (`deriving DecidableEq` in `Wire.lean`).
