-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.CircuitIR
-- import Batteries.Data.BitVec.Lemmas
-- import Init.Data.Vector.Lemmas

/-!
# Proof Plan: `decoration_seed_1_1_3_2pow58_impossible` (`(1, 1)`, `G = 3`)

Two-layer kernel-checked strategy: coordinate-independent discharging (Layer 1)
+ reflected `Bool` witness certification (Layer 2).
Hard constraints: NO unverified scripts, NO `native_decide`, NO extra axioms,
NO brute-force 3-gate circuit enumeration in `decide`, and NO unfolding `mix64`
/ `xoroshiro128++` into `bv_decide`. Confirm axiom-free with `#print axioms`.

Reuse `(1, 0)` infrastructure: `ConcreteUFast → Gf2Circuit` (size `≤ 3`),
`Program.wireSupport`, mixed-radix `digitBits` bijectivity (`rs.prod = 2 ^ M`),
and all-ones capacity forcing (`rs.prod ≤ 2 ^ (M + 1)`).
Key difference from `(1, 0)`: `(1, 0)` spent 2 gates on `o_4 = !w_4`, whereas
`(1, 1)` gives `o_0..o_4 = w_0..w_4` for free (0 gates), leaving all 3 gates
available for general 3-gate obs-only/mixed formulas and opening `|S_guess| = 56`.

## Layer 1: Symbolic Discharging & Minimal `DecObsProps` (Coordinate-Independent)
Parameterize by abstract `obs : u64 → u64` satisfying minimal `DecObsProps obs`
(zero mention of `decorationSeed`, `1`, or concrete seeds):

1. **Exploit wire/gate symmetry:** Use `xor`/`and` commutativity and dead or
   constant-gate elimination (via `wlog` / small helpers, not heavy quotients)
   to avoid redundant case splits.
2. **Discharge via cardinality & fiber bounds:** Use wire-support partitions
   (`G_const`, `G_obs`, `G_guess`, `G_mix`; `S_obs`, `S_guess`, `S_mix`) and
   mixed-radix `rs.prod = 2 ^ M` / `rs.prod ≤ 2 ^ (M + 1)` bounds across
   `|S_guess| ∈ {56, 57, 58}` without per-topology enumeration.
3. **Freeze guess wires:** When a surviving allocation forces a guess bijection
   or freezes mixed gates, collapse onto a pure `obs`-only target bit `k ≥ 5`
   (handling general 3-gate obs-only formulas or a single `AND`/`XOR`
   implication invariant).
4. **Minimize `DecObsProps`:** Keep only strictly necessary, primitive
   non-degeneracy properties of `obs` (for future uniform reuse over
   `WorldBorder`). Prefer stronger Layer 1 lemmas over extra predicates, and
   factor shared helpers (gate ordering, GF(2) inner-product linearity).

## Layer 2: Reflected Reducibility (`decorationSeed · 1 1` Only)
Isolate all `decorationSeed · 1 1` reasoning at the end of the file to discharge
`DecObsProps (decorationSeed · 1 1)`:
- **Proof by reflection:** Small concrete `u64` witness tables + computable
  `Bool` checkers + soundness lemmas (`check = true → Prop`), verified in-kernel
  via `rfl` / `decide` / `decide +kernel`.
- **Algebraic `lin_indep` certificate:** Certify GF(2) linear independence via
  an explicit dual/inverse matrix (`V_inv` on concrete seeds), not low-weight
  mask enumeration.
-/

/-- Both-odd `G = 3` lower bound: Layer 1 discharges 3-gate circuits
(`o_0..o_4 = w_0..w_4` free, `|S_guess| ≥ 56`) to a minimal `DecObsProps obs`;
Layer 2 verifies `DecObsProps (decorationSeed · 1 1)` in-kernel by reflection. -/
def boolBin (isXor x y : Bool) : Bool :=
  if isXor then (x ^^ y) else (x && y)

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

def sep6 (t : Fin 6) : u64 :=
  match t with
  | ⟨0, _⟩ => 0xaaaaaaaaaaaaaaa1#64
  | ⟨1, _⟩ => 0xccccccccccccccc0#64
  | ⟨2, _⟩ => 0xf0f0f0f0f0f0f0e0#64
  | ⟨3, _⟩ => 0xff00ff00ff00ff01#64
  | ⟨4, _⟩ => 0xffff0000ffff0000#64
  | ⟨5, _⟩ => 0xffffffff00000003#64

structure DecObsProps11 (obs : u64 → u64) : Prop where
  low5 : ∀ (w : u64) (j : ℕ), j < 5 → (obs w).getLsbD j = w.getLsbD j
  lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
      c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64,
      (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false
  pair_pattern_lo : ∀ (i j : Fin 64) (bi bj : Bool), i ≠ j →
    ∃ r : Fin 32,
      (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
      (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = bj
  pair_pattern_hi : ∀ (i j : Fin 64) (bi bj : Bool), i ≠ j →
    ∃ r : Fin 32,
      (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
      (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD j.val = bj
  pair_not_imp_hi_b : ∀ (b : Bool) (l i : Fin 64),
    ∃ r : Fin 64,
      ((obs (seed64 r)).getLsbD l.val ^^ b ^^ decide (32 ≤ r.val)) = true ∧
      (obs (seed64 r)).getLsbD i.val = false
  triple_not_imp_hi : ∀ (c d i : Fin 64),
    ∃ r : Fin 64,
      ((obs (seed64 r)).getLsbD c.val ^^ (obs (seed64 r)).getLsbD d.val ^^
        decide (32 ≤ r.val)) = true ∧
      (obs (seed64 r)).getLsbD i.val = false
  triple_and_xor_not_zero : ∀ (i p q : Fin 64), p ≠ q →
    ∃ r : Fin 64,
      (obs (seed64 r)).getLsbD i.val = true ∧
      (obs (seed64 r)).getLsbD p.val ≠ (obs (seed64 r)).getLsbD q.val
  triple_and_sep6 : ∀ (i p q : Fin 64),
    (∃ r : Fin 64,
      (obs (seed64 r)).getLsbD i.val = true ∧
      (obs (seed64 r)).getLsbD p.val = true ∧
      (obs (seed64 r)).getLsbD q.val = true) ∨
    (∀ t : Fin 6,
      ¬ ((obs (sep6 t)).getLsbD i.val = true ∧
         (obs (sep6 t)).getLsbD p.val = true ∧
         (obs (sep6 t)).getLsbD q.val = true))

def trueBits (rs : List ℕ) (g : Fin rs.prod) : Finset (Fin (digitWidth rs)) :=
  Finset.univ.filter (fun e : Fin (digitWidth rs) => digitBits rs g e = true)

abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

def G_const {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬ wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬ wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧
    wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def S_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ ¬ wireUsesGuess c (c.outputs k))

def S_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    ¬ wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def S_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop :=
  ∀ w : u64, ∃ g : Fin rs.prod,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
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

/-- Inverse of the GF(2) matrix with rows `obsTable11[r]`: bit `r` of `dualRows11[j]` says
whether row `r` is selected, and the XOR of the selected rows is the unit vector `e_j`. -/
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

/-- The column `v_hi` of the test matrix: bit `r` is set exactly when `32 ≤ r`. -/
def obsVHi11 : u64 := 0xffffffff00000000#64

/-- Bit `j` is the GF(2) inner product of `dualRows11[j]` with the all-ones column: the
coefficient of the constant column `1` in dual coordinate `j` (weight 28). -/
def onesMask11 : u64 := 0x3f5b2c08dc204ae4#64

/-- Bit `j` is the GF(2) inner product of `dualRows11[j]` with `obsVHi11`: the coefficient
of the `v_hi` column in dual coordinate `j` (weight 35). -/
def vHiMask11 : u64 := 0x7128f21c65f8eef5#64

/-- XOR of the remaining table rows selected by `d`, walking `xs` from index `r`. -/
def obsRowCombAux11 (d : u64) : ℕ → List u64 → u64 → u64
  | _, [], acc => acc
  | r, x :: xs, acc =>
    obsRowCombAux11 d (r + 1) xs (acc ^^^ if d.getLsbD r then x else 0#64)

/-- OR the rows of `xs` (indexed from `r`) that satisfy `p`, after transforming each selected
row by `f`. A set bit of the result is witnessed by some selected row, so one pass over the
table replaces a nested `∀ i, ∃ r` search. -/
def orMaskList11 (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) : ℕ → List u64 → u64
  | _, [] => 0#64
  | r, x :: xs =>
    if p r x then f r x ||| orMaskList11 p f (r + 1) xs else orMaskList11 p f (r + 1) xs

/-- The seed index `base + r` of a 16-wide batch. -/
def obsBatchIdx11 (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 :=
  ⟨base + r.val, by have := r.isLt; omega⟩
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
/-- Kernel certificate for `triple_not_imp_hi` (4096 passes): for every pair `c, d`, the
complements of the table rows `r` with `o_c ⊕ o_d ⊕ [32 ≤ r] = 1` OR to all ones, i.e. every
output bit `i` is clear on some such row. Proved by `decide +kernel` as a standalone
declaration (inside a tactic proof its kernel work exceeds the declaration's heartbeats). -/
lemma obsTable11_cert_triple_not_imp_hi : ∀ c d : Fin 64,
    orMaskList11 (fun r x => x.getLsbD c.val ^^ x.getLsbD d.val ^^ decide (32 ≤ r))
      (fun _ x => ~~~x) 0 obsTable11.toList = BitVec.allOnes 64 := sorry

/-- Kernel certificate for `triple_and_xor_not_zero` (4032 passes): for `p ≠ q`, the table
rows with `o_p ≠ o_q` OR to all ones, i.e. every output bit `i` is set on some such row. -/
lemma obsTable11_cert_triple_and_xor : ∀ p q : Fin 64, p ≠ q →
    orMaskList11 (fun _ x => x.getLsbD p.val != x.getLsbD q.val) (fun _ x => x)
      0 obsTable11.toList = BitVec.allOnes 64 := sorry

/-- Kernel certificate for `triple_and_sep6` (4096 passes): every bit `q` that is set on a
`sep6` row having bits `i, p` set is also set on a table row having bits `i, p` set. -/
lemma obsTable11_cert_triple_and_sep6 : ∀ i p : Fin 64,
    orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
      0 sep6Obs11.toList &&&
    ~~~(orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
      0 obsTable11.toList) = 0#64 := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem decorationObs_1_1_props : DecObsProps11 (decorationObs 1 1) :=
by
  /- ### The 70 concrete evaluations of `decorationSeed · 1 1` (the only place it is run). -/
  have hb00 : ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 0 (by decide) r)) =
      obsTable11[obsBatchIdx11 0 (by decide) r] := by
    decide +kernel
  have hb16 : ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 16 (by decide) r)) =
      obsTable11[obsBatchIdx11 16 (by decide) r] := by
    decide +kernel
  have hb32 : ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 32 (by decide) r)) =
      obsTable11[obsBatchIdx11 32 (by decide) r] := by
    decide +kernel
  have hb48 : ∀ r : Fin 16, decorationObs 1 1 (seed64 (obsBatchIdx11 48 (by decide) r)) =
      obsTable11[obsBatchIdx11 48 (by decide) r] := by
    decide +kernel
  have hT : ∀ r : Fin 64, decorationObs 1 1 (seed64 r) = obsTable11[r] := by
    intro r
    by_cases h16 : r.val < 16
    · have hr : r = obsBatchIdx11 0 (by decide) ⟨r.val, h16⟩ := Fin.ext (by simp [obsBatchIdx11])
      rw [hr]
      exact hb00 ⟨r.val, h16⟩
    · by_cases h32 : r.val < 32
      · have hr : r = obsBatchIdx11 16 (by decide) ⟨r.val - 16, by omega⟩ :=
          Fin.ext (by simp [obsBatchIdx11]; omega)
        rw [hr]
        exact hb16 ⟨r.val - 16, by omega⟩
      · by_cases h48 : r.val < 48
        · have hr : r = obsBatchIdx11 32 (by decide) ⟨r.val - 32, by omega⟩ :=
            Fin.ext (by simp [obsBatchIdx11]; omega)
          rw [hr]
          exact hb32 ⟨r.val - 32, by omega⟩
        · have hr : r = obsBatchIdx11 48 (by decide) ⟨r.val - 48, by omega⟩ :=
            Fin.ext (by simp [obsBatchIdx11]; omega)
          rw [hr]
          exact hb48 ⟨r.val - 48, by omega⟩
  have hS : ∀ t : Fin 6, decorationObs 1 1 (sep6 t) = sep6Obs11[t] := by
    decide +kernel
  /- ### Generic bit facts. -/
  have ones_bit : ∀ q : Fin 64, (BitVec.allOnes 64).getLsbD q.val = true := by
    intro q
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true q.isLt
  have not_bit : ∀ (v : u64) (q : Fin 64), (~~~v).getLsbD q.val = true → v.getLsbD q.val = false := by
    intro v q h
    rw [BitVec.getLsbD_not, decide_eq_true q.isLt, Bool.true_and] at h
    simpa using h
  have xor3 : ∀ a b c : Bool, ((a ^^ b) ^^ c) = false → a = (b ^^ c) := by
    decide
  /- ### `orMaskList11` reflection: soundness and completeness. -/
  have T_len : obsTable11.toList.length = 64 := Vector.length_toList
  have T_get : ∀ k : Fin 64, obsTable11.toList[k.val]? = some obsTable11[k] := by
    intro k
    rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact k.isLt),
      Vector.getElem_toList]
    rfl
  have S_get : ∀ t : Fin 6, sep6Obs11.toList[t.val]? = some sep6Obs11[t] := by
    intro t
    rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact t.isLt),
      Vector.getElem_toList]
    rfl
  -- A set bit of the OR comes from some selected row.
  have om_sound : ∀ (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) (i r : ℕ) (xs : List u64),
      (orMaskList11 p f r xs).getLsbD i = true →
      ∃ (k : ℕ) (x : u64), xs[k]? = some x ∧ p (r + k) x = true ∧
        (f (r + k) x).getLsbD i = true := by
    intro p f i r xs h
    induction xs generalizing r with
    | nil => simp [orMaskList11] at h
    | cons x xs ih =>
      cases hp : p r x
      · simp only [orMaskList11, hp, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨k, y, hget, hp', hf'⟩ := ih (r + 1) h
        refine ⟨k + 1, y, by simpa using hget, ?_, ?_⟩
        · rw [show r + (k + 1) = r + 1 + k by omega]
          exact hp'
        · rw [show r + (k + 1) = r + 1 + k by omega]
          exact hf'
      · simp only [orMaskList11, hp, ↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true] at h
        rcases h with hx | hrest
        · exact ⟨0, x, by simp, by simpa using hp, by simpa using hx⟩
        · obtain ⟨k, y, hget, hp', hf'⟩ := ih (r + 1) hrest
          refine ⟨k + 1, y, by simpa using hget, ?_, ?_⟩
          · rw [show r + (k + 1) = r + 1 + k by omega]
            exact hp'
          · rw [show r + (k + 1) = r + 1 + k by omega]
            exact hf'
  -- A set bit of a selected row survives in the OR.
  have om_complete : ∀ (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) (i : ℕ) (xs : List u64)
      (r k : ℕ) (x : u64), xs[k]? = some x → p (r + k) x = true →
      (f (r + k) x).getLsbD i = true → (orMaskList11 p f r xs).getLsbD i = true := by
    intro p f i xs
    induction xs with
    | nil =>
      intro r k x hget
      simp at hget
    | cons y ys ih =>
      intro r k x hget hp hf
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [Nat.add_zero] at hp hf
        simp [orMaskList11, hp, hf]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hget
        have htail := ih (r + 1) k x hget
          (by rw [show r + 1 + k = r + (k + 1) by omega]; exact hp)
          (by rw [show r + 1 + k = r + (k + 1) by omega]; exact hf)
        cases hpy : p r y <;> simp [orMaskList11, hpy, htail]
  -- On the 64-row table, a set bit gives a selected row index `r : Fin 64`.
  have T_sound : ∀ (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) (q : ℕ),
      (orMaskList11 p f 0 obsTable11.toList).getLsbD q = true →
      ∃ r : Fin 64, p r.val obsTable11[r] = true ∧ (f r.val obsTable11[r]).getLsbD q = true := by
    intro p f q hi
    obtain ⟨k, x, hget, hp, hf⟩ := om_sound p f q 0 obsTable11.toList hi
    have hk64 : k < 64 := by
      by_contra hge
      have hnone : obsTable11.toList[k]? = none :=
        List.getElem?_eq_none (by rw [T_len]; omega)
      rw [hnone] at hget
      cases hget
    have hx : x = obsTable11[(⟨k, hk64⟩ : Fin 64)] :=
      Option.some.inj (hget.symm.trans (T_get ⟨k, hk64⟩))
    subst hx
    exact ⟨⟨k, hk64⟩, by simpa using hp, by simpa using hf⟩
  have T_ones : ∀ (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64),
      orMaskList11 p f 0 obsTable11.toList = BitVec.allOnes 64 → ∀ q : Fin 64,
      ∃ r : Fin 64, p r.val obsTable11[r] = true ∧
        (f r.val obsTable11[r]).getLsbD q.val = true := by
    intro p f h q
    apply T_sound
    rw [h]
    exact ones_bit q
  /- ### Table certificates (`decide +kernel`). -/
  have cP : ∀ (hi : Bool) (i : Fin 64) (bi bj : Bool),
      orMaskList11 (fun r x => (decide (32 ≤ r) == hi) && (x.getLsbD i.val == bi))
        (fun _ x => if bj then x else ~~~x) 0 obsTable11.toList |||
        BitVec.twoPow 64 i.val = BitVec.allOnes 64 := by
    decide +kernel
  have cN : ∀ (b : Bool) (l : Fin 64),
      orMaskList11 (fun r x => x.getLsbD l.val ^^ b ^^ decide (32 ≤ r)) (fun _ x => ~~~x)
        0 obsTable11.toList = BitVec.allOnes 64 := by
    decide +kernel
  have cT1 := obsTable11_cert_triple_not_imp_hi
  have cT2 := obsTable11_cert_triple_and_xor
  have cT3 := obsTable11_cert_triple_and_sep6
  /- ### Linear independence: dual-basis certificate. -/
  have vhi_bit : ∀ k : Fin 64, obsVHi11.getLsbD k.val = decide (32 ≤ k.val) := by
    decide +kernel
  have cC1 : ∀ j : Fin 64,
      obsRowCombAux11 dualRows11[j] 0 obsTable11.toList 0#64 = BitVec.twoPow 64 j.val := by
    decide +kernel
  have cC2 : ∀ j : Fin 64,
      gf2InnerProduct dualRows11[j] (BitVec.allOnes 64) = onesMask11.getLsbD j.val := by
    decide +kernel
  have cC3 : ∀ j : Fin 64, gf2InnerProduct dualRows11[j] obsVHi11 = vHiMask11.getLsbD j.val := by
    decide +kernel
  have dot_ite : ∀ (m a : u64) (b : Bool),
      gf2InnerProduct m (if b then a else 0#64) = (b && gf2InnerProduct m a) := by
    intro m a b
    cases b
    · simp [gf2Dot_zero_right]
    · simp
  -- Adding one selected row keeps the combined equation zero: the new term is
  -- `D · (E ⊕ c1 ⊕ chi · h) = D · 0`.
  have swap_step : ∀ A B C D E c1 chi h : Bool,
      (A ^^ (c1 && B) ^^ (chi && C)) = false → (E ^^ c1 ^^ (chi && h)) = false →
      ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
    decide
  -- XOR of the row equations selected by `d`, peeled one table row at a time.
  have swap_list : ∀ (mask : u64) (c1 chi : Bool),
      (∀ r : Fin 64,
        (gf2InnerProduct mask obsTable11[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
      ∀ (d : u64) (r : ℕ) (xs : List u64) (acc : u64),
        r + xs.length = 64 → xs = obsTable11.toList.drop r →
        (gf2InnerProduct mask acc ^^ (c1 && gf2DotAux r d (BitVec.allOnes 64)) ^^
          (chi && gf2DotAux r d obsVHi11)) = false →
        (gf2InnerProduct mask (obsRowCombAux11 d r xs acc) ^^
          (c1 && gf2DotAux 64 d (BitVec.allOnes 64)) ^^
          (chi && gf2DotAux 64 d obsVHi11)) = false := by
    intro mask c1 chi hrow d r xs
    induction xs generalizing r with
    | nil =>
      intro acc hlen _ hacc
      have hr : r = 64 := hlen
      subst hr
      exact hacc
    | cons x xs ih =>
      intro acc hlen hdrop hacc
      have hr : r < 64 := by
        rw [List.length_cons] at hlen
        omega
      have hx : x = obsTable11[(⟨r, hr⟩ : Fin 64)] := by
        have h0 : (x :: xs)[0]? = some x := rfl
        have hdrop0 : (obsTable11.toList.drop r)[0]? = obsTable11.toList[r]? := by
          rw [List.getElem?_drop, Nat.add_zero]
        rw [hdrop] at h0
        exact Option.some.inj (h0.symm.trans (hdrop0.trans (T_get ⟨r, hr⟩)))
      have hdrop' : xs = obsTable11.toList.drop (r + 1) := by
        have := congrArg List.tail hdrop
        rw [List.tail_drop] at this
        exact this
      have e2 : gf2DotAux (r + 1) d (BitVec.allOnes 64) =
          (gf2DotAux r d (BitVec.allOnes 64) ^^ (d.getLsbD r && true)) := by
        show (gf2DotAux r d (BitVec.allOnes 64) ^^
            (d.getLsbD r && (BitVec.allOnes 64).getLsbD r)) = _
        rw [BitVec.getLsbD_allOnes, decide_eq_true hr]
      have e3 : gf2DotAux (r + 1) d obsVHi11 =
          (gf2DotAux r d obsVHi11 ^^ (d.getLsbD r && decide (32 ≤ r))) := by
        show (gf2DotAux r d obsVHi11 ^^ (d.getLsbD r && obsVHi11.getLsbD r)) = _
        rw [vhi_bit ⟨r, hr⟩]
      have hacc' :
          (gf2InnerProduct mask (acc ^^^ if d.getLsbD r then x else 0#64) ^^
            (c1 && gf2DotAux (r + 1) d (BitVec.allOnes 64)) ^^
            (chi && gf2DotAux (r + 1) d obsVHi11)) = false := by
        rw [e2, e3, gf2Dot_xor_right, dot_ite, hx]
        exact swap_step _ _ _ _ _ _ _ _ hacc (hrow ⟨r, hr⟩)
      have hlen' : r + 1 + xs.length = 64 := by
        rw [List.length_cons] at hlen
        omega
      exact ih (r + 1) (acc ^^^ if d.getLsbD r then x else 0#64) hlen' hdrop' hacc'
  -- Dual-basis readout: every coordinate of a dependence is fixed by `c1` and `chi`.
  have key : ∀ (mask : u64) (c1 chi : Bool),
      (∀ r : Fin 64,
        (gf2InnerProduct mask obsTable11[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
      ∀ j : Fin 64, mask.getLsbD j.val =
        ((c1 && onesMask11.getLsbD j.val) ^^ (chi && vHiMask11.getLsbD j.val)) := by
    intro mask c1 chi hrow j
    have hs := swap_list mask c1 chi hrow dualRows11[j] 0 obsTable11.toList 0#64
      (by rw [Nat.zero_add, T_len]) List.drop_zero.symm
      (by simp only [gf2DotAux, gf2Dot_zero_right, Bool.and_false, Bool.xor_false])
    have hC2 : gf2DotAux 64 dualRows11[j] (BitVec.allOnes 64) = onesMask11.getLsbD j.val :=
      cC2 j
    have hC3 : gf2DotAux 64 dualRows11[j] obsVHi11 = vHiMask11.getLsbD j.val := cC3 j
    rw [cC1 j, hC2, hC3, gf2Dot_unit_right mask j] at hs
    exact xor3 _ _ _ hs
  -- Seven set bits of a word that `mask` agrees with force weight at least 7.
  have wt : ∀ (v : u64) (t : Finset (Fin 64)), t.card = 7 → (∀ x ∈ t, v.getLsbD x.val = true) →
      7 ≤ (Finset.univ.filter (fun i : Fin 64 => v.getLsbD i.val = true)).card := by
    intro v t hcard h
    exact hcard ▸ Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x hx⟩
  have hOnes : ∀ x ∈ ({2, 5, 6, 7, 9, 11, 14} : Finset (Fin 64)),
      onesMask11.getLsbD x.val = true := by
    decide +kernel
  have hVHi : ∀ x ∈ ({0, 2, 4, 5, 6, 7, 9} : Finset (Fin 64)),
      vHiMask11.getLsbD x.val = true := by
    decide +kernel
  have hBoth : ∀ x ∈ ({0, 4, 10, 13, 15, 19, 20} : Finset (Fin 64)),
      (onesMask11.getLsbD x.val ^^ vHiMask11.getLsbD x.val) = true := by
    decide +kernel
  /- ### Extraction of the table facts. -/
  have F12 : ∀ (hi : Bool) (i j : Fin 64) (bi bj : Bool), i ≠ j →
      ∃ r : Fin 64, decide (32 ≤ r.val) = hi ∧
        (obsTable11[r]).getLsbD i.val = bi ∧ (obsTable11[r]).getLsbD j.val = bj := by
    intro hi i j bi bj hij
    have h1 := congrArg (fun v => v.getLsbD j.val) (cP hi i bi bj)
    have htw : (BitVec.twoPow 64 i.val).getLsbD j.val = false := by
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [BitVec.getLsbD_twoPow]
      simp [hv]
    simp only [BitVec.getLsbD_or, htw, Bool.or_false, ones_bit j] at h1
    obtain ⟨r, hp, hf⟩ := T_sound _ _ _ h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨r, hp.1, hp.2, ?_⟩
    cases bj
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf
      exact not_bit _ _ hf
    · simp only [↓reduceIte] at hf
      exact hf
  /- ### Assembly. -/
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- low5: the mask `16 * 1 + 16 * 1 = 32` has bits `0..4` clear.
    intro w j hj
    have h := decorationSeed_xor_mask_setWidth w 1 1 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
    have hm : (16 * 1 + 16 * 1 : u64) = 32#64 := by decide +kernel
    rw [hm] at h
    have hb := congrArg (fun v => v.getLsbD j) h
    have hj5 : j < 0 + 5 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true,
      Bool.true_and] at hb
    have h32 : ∀ j : Fin 5, (32#64 : u64).getLsbD j.val = false := by decide +kernel
    rw [h32 ⟨j, hj⟩, Bool.xor_false] at hb
    exact hb
  · -- lin_indep
    intro mask c1 chi hcard h
    have hrow : ∀ r : Fin 64,
        (gf2InnerProduct mask obsTable11[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false := by
      intro r
      have := h r
      rw [hT r] at this
      exact this
    have hk := key mask c1 chi hrow
    cases c1 <;> cases chi
    · refine ⟨?_, rfl, rfl⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [hk ⟨i, hi⟩]
      simp
    · exfalso
      have h7 := wt mask {0, 2, 4, 5, 6, 7, 9} (by decide +kernel)
        (fun x hx => by rw [hk x]; simpa using hVHi x hx)
      simp only [Bool.toNat_true, Bool.toNat_false] at hcard
      omega
    · exfalso
      have h7 := wt mask {2, 5, 6, 7, 9, 11, 14} (by decide +kernel)
        (fun x hx => by rw [hk x]; simpa using hOnes x hx)
      simp only [Bool.toNat_true, Bool.toNat_false] at hcard
      omega
    · exfalso
      have h7 := wt mask {0, 4, 10, 13, 15, 19, 20} (by decide +kernel)
        (fun x hx => by rw [hk x]; simpa using hBoth x hx)
      simp only [Bool.toNat_true, Bool.toNat_false] at hcard
      omega
  · -- pair_pattern_lo
    intro i j bi bj hij
    obtain ⟨r, h0, h1, h2⟩ := F12 false i j bi bj hij
    have hr : r.val < 32 := by
      have := of_decide_eq_false h0
      omega
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 1 (BitVec.ofNat 64 r.val)).getLsbD i.val = bi ∧
      (decorationObs 1 1 (BitVec.ofNat 64 r.val)).getLsbD j.val = bj
    rw [show BitVec.ofNat 64 r.val = seed64 r by simp [seed64, hr], hT]
    exact ⟨h1, h2⟩
  · -- pair_pattern_hi
    intro i j bi bj hij
    obtain ⟨r, h0, h1, h2⟩ := F12 true i j bi bj hij
    have hr : 32 ≤ r.val := of_decide_eq_true h0
    refine ⟨⟨r.val - 32, by omega⟩, ?_⟩
    show (decorationObs 1 1 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32))).getLsbD i.val
        = bi ∧
      (decorationObs 1 1 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32))).getLsbD j.val = bj
    rw [show BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32) = seed64 r by
      simp [seed64, show ¬ r.val < 32 by omega], hT]
    exact ⟨h1, h2⟩
  · -- pair_not_imp_hi_b
    intro b l i
    obtain ⟨r, hp, hf⟩ := T_ones _ _ (cN b l) i
    refine ⟨r, ?_⟩
    rw [hT r]
    exact ⟨hp, not_bit _ _ hf⟩
  · -- triple_not_imp_hi
    intro c d i
    obtain ⟨r, hp, hf⟩ := T_ones _ _ (cT1 c d) i
    refine ⟨r, ?_⟩
    rw [hT r]
    exact ⟨hp, not_bit _ _ hf⟩
  · -- triple_and_xor_not_zero
    intro i p q hpq
    obtain ⟨r, hp, hf⟩ := T_ones _ _ (cT2 p q hpq) i
    refine ⟨r, ?_⟩
    rw [hT r]
    exact ⟨hf, bne_iff_ne.mp hp⟩
  · -- triple_and_sep6
    intro i p q
    cases hm : (orMaskList11 (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
        0 obsTable11.toList).getLsbD q.val with
    | true =>
      left
      obtain ⟨r, hp, hf⟩ := T_sound _ _ _ hm
      simp only [Bool.and_eq_true] at hp
      refine ⟨r, ?_⟩
      rw [hT r]
      exact ⟨hp.1, hp.2, hf⟩
    | false =>
      right
      intro t
      rw [hS t]
      rintro ⟨h1, h2, h3⟩
      have hc := om_complete (fun _ x => x.getLsbD i.val && x.getLsbD p.val) (fun _ x => x)
        q.val sep6Obs11.toList 0 t.val sep6Obs11[t] (S_get t)
        (show (sep6Obs11[t].getLsbD i.val && sep6Obs11[t].getLsbD p.val) = true by rw [h1, h2]; rfl)
        h3
      have h3' := congrArg (fun v => v.getLsbD q.val) (cT3 i p)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hc, hm] at h3'
      simp at h3'
-- [END_PROOF]