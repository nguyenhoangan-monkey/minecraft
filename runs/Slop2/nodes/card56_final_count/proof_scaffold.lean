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


def sep6Obs11 : Vector u64 6 := #v[
  0x683842ecc1def541#64, 0xc62127be0350b560#64, 0xc6c4a914500d5020#64,
  0x91b99eb6655a9da1#64, 0x8e353bdc39ec48a0#64, 0xc8b15c3c21af2b83#64
]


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


def obsVHi11 : u64 := 0xffffffff00000000#64


def onesMask11 : u64 := 0x3f5b2c08dc204ae4#64


def vHiMask11 : u64 := 0x7128f21c65f8eef5#64


def obsRowCombAux11 (d : u64) : ℕ → List u64 → u64 → u64
  | _, [], acc => acc
  | r, x :: xs, acc =>
    obsRowCombAux11 d (r + 1) xs (acc ^^^ if d.getLsbD r then x else 0#64)


def orMaskList11 (p : ℕ → u64 → Bool) (f : ℕ → u64 → u64) : ℕ → List u64 → u64
  | _, [] => 0#64
  | r, x :: xs =>
    if p r x then f r x ||| orMaskList11 p f (r + 1) xs else orMaskList11 p f (r + 1) xs


def obsBatchIdx11 (base : ℕ) (hbase : base + 16 ≤ 64) (r : Fin 16) : Fin 64 :=
  ⟨base + r.val, by have := r.isLt; omega⟩
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card56_final_count {obs : u64 → u64} (hobs : DecObsProps11 obs) {rs : List ℕ}
    (hprod : rs.prod ≤ 2 ^ 58)
    (hsupp : ∀ g : Fin rs.prod,
      2 ^ (trueBits rs g).card ≤ rs.prod ∧
      ((trueBits rs g).card < digitWidth rs → 2 ^ (trueBits rs g).card < rs.prod))
    (G : u64 → Fin rs.prod) (Sg : Finset (Fin 64)) (hSgcard : Sg.card = 56)
    (hSg5 : ∀ k ∈ Sg, 5 ≤ k.val)
    (J : Finset (Fin (digitWidth rs))) (hJcard : J.card = 56)
    (hJ : ∀ j ∈ J, ∃ k ∈ Sg, ∀ w : u64, digitBits rs (G w) j = w.getLsbD k.val)
    (hcov : ∀ k ∈ Sg, ∃ j : Fin (digitWidth rs), ∀ w : u64,
      digitBits rs (G w) j = w.getLsbD k.val)
    (a b e : Fin 64) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (he : 5 ≤ e.val)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (haS : a ∉ Sg) (hbS : b ∉ Sg) (heS : e ∉ Sg)
    (α0 α1 α2 : Fin (digitWidth rs)) (hα0 : α0 ∉ J) (hα1 : α1 ∉ insert α0 J)
    (hα2 : α2 ∉ insert α1 (insert α0 J)) (i0 : Fin 64)
    (h0 : ∀ w : u64, digitBits rs (G w) α0 = (w.getLsbD a.val ^^ (obs w).getLsbD i0.val))
    (h1 : (∃ i1 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α1 = (w.getLsbD b.val ^^ (obs w).getLsbD i1.val)) ∨
      (∀ w : u64, digitBits rs (G w) α1 = (w.getLsbD b.val ^^ w.getLsbD a.val)))
    (h2 : (∃ i2 : Fin 64, ∀ w : u64,
        digitBits rs (G w) α2 = (w.getLsbD e.val ^^ (obs w).getLsbD i2.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD a.val)) ∨
      (∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD b.val))) :
    False :=
by
  classical
  -- Seed facts: lower seeds `r < 32` vanish at every bit `≥ 5`; upper seeds are `1` there.
  have SF1 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
    intro k hk r
    have hr : r.val < 2 ^ k.val :=
      lt_of_lt_of_le r.isLt (le_trans (by norm_num : 32 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by norm_num) hk))
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hr, Bool.and_false]
  have SF2 : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 32,
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD k.val = true := by
    intro k hk r
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, SF1 k hk r]
    simp [k.isLt]
  -- Every index has a distinct partner, so the pair-pattern fields apply to a single index.
  have partner : ∀ i : Fin 64, ∃ i' : Fin 64, i ≠ i' := by
    intro i
    by_cases h : i.val = 0
    · exact ⟨1, fun h' => by rw [h'] at h; simp at h⟩
    · exact ⟨0, fun h' => h (by rw [h']; rfl)⟩
  -- Width count: `J` and the three fresh digits give `59 ≤ digitWidth rs`.
  have hD : 59 ≤ digitWidth rs := by
    have h3 : (insert α2 (insert α1 (insert α0 J))).card = 59 := by
      rw [Finset.card_insert_of_notMem hα2, Finset.card_insert_of_notMem hα1,
        Finset.card_insert_of_notMem hα0, hJcard]
    have := Finset.card_le_univ (insert α2 (insert α1 (insert α0 J)))
    rw [Fintype.card_fin] at this
    omega
  -- Capacity count: a guess with 58 true digits contradicts `hsupp` and `rs.prod ≤ 2 ^ 58`.
  have capacity : ∀ (g : Fin rs.prod) (T : Finset (Fin (digitWidth rs))), T.card = 58 →
      (∀ j ∈ T, digitBits rs g j = true) → False := by
    intro g T hT hTtrue
    have hsub : T ⊆ trueBits rs g := by
      intro j hj
      simp only [trueBits, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hTtrue j hj
    have hn : 58 ≤ (trueBits rs g).card := hT ▸ Finset.card_le_card hsub
    obtain ⟨hs1, hs2⟩ := hsupp g
    have hle : (trueBits rs g).card ≤ 58 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hs1.trans hprod)
    have heq : (trueBits rs g).card = 58 := by omega
    have hlt := hs2 (by omega)
    rw [heq] at hlt
    exact absurd (lt_of_lt_of_le hlt hprod) (lt_irrefl _)
  -- Upper seed: an upper seed clearing both obs bits makes `β`, `α0` and all of `J` true.
  have upper : ∀ (x : Fin 64), 5 ≤ x.val → ∀ (β : Fin (digitWidth rs)) (i : Fin 64),
      (∀ w : u64, digitBits rs (G w) β = (w.getLsbD x.val ^^ (obs w).getLsbD i.val)) →
      ∃ w : u64, ∀ j ∈ insert β (insert α0 J), digitBits rs (G w) j = true := by
    intro x hx β i hβ
    obtain ⟨r, hr0, hri⟩ : ∃ r : Fin 32,
        (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i0.val = false ∧
        (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false := by
      by_cases hne : i0 = i
      · subst hne
        obtain ⟨i', hi'⟩ := partner i0
        obtain ⟨r, hr, -⟩ := hobs.pair_pattern_hi i0 i' false false hi'
        exact ⟨r, hr, hr⟩
      · exact hobs.pair_pattern_hi i0 i false false hne
    refine ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hβ, SF2 x hx r, hri]
      rfl
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [h0, SF2 a ha r, hr0]
      rfl
    · obtain ⟨k, hk, hkj⟩ := hJ j hj
      rw [hkj, SF2 k (hSg5 k hk) r]
  rcases h1 with ⟨i1, h1⟩ | h1
  · -- Case A: `α1` carries an obs bit.
    obtain ⟨w, hw⟩ := upper b hb α1 i1 h1
    have hT : (insert α1 (insert α0 J)).card = 58 := by
      rw [Finset.card_insert_of_notMem hα1, Finset.card_insert_of_notMem hα0, hJcard]
    exact capacity (G w) _ hT hw
  rcases h2 with ⟨i2, h2⟩ | h2
  · -- Case B: `α2` carries an obs bit.
    have hα2' : α2 ∉ insert α0 J := fun h => hα2 (Finset.mem_insert_of_mem h)
    obtain ⟨w, hw⟩ := upper e he α2 i2 h2
    have hT : (insert α2 (insert α0 J)).card = 58 := by
      rw [Finset.card_insert_of_notMem hα2', Finset.card_insert_of_notMem hα0, hJcard]
    exact capacity (G w) _ hT hw
  -- Case C: `α1` and `α2` are pure seed functionals; pigeonhole on 58 pure coordinates.
  obtain ⟨x, hx, h2x⟩ : ∃ x : Fin 64, (x = a ∨ x = b) ∧
      ∀ w : u64, digitBits rs (G w) α2 = (w.getLsbD e.val ^^ w.getLsbD x.val) := by
    rcases h2 with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨b, Or.inr rfl, h⟩
  have hx5 : 5 ≤ x.val := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
  choose jk hjk using hcov
  obtain ⟨P, hP⟩ : ∃ P : Fin rs.prod → ({k // k ∈ Sg} → Bool) × Bool × Bool,
      ∀ g, P g = (fun k => digitBits rs g (jk k.1 k.2), digitBits rs g α1,
        digitBits rs g α2) := ⟨_, fun _ => rfl⟩
  have hcardC : Fintype.card (({k // k ∈ Sg} → Bool) × Bool × Bool) = 2 ^ 58 := by
    simp [Fintype.card_prod, Fintype.card_bool, hSgcard]
  -- `P` is surjective: build a seed hitting any prescribed pure coordinates.
  have hsurj : Function.Surjective P := by
    rintro ⟨y, e1, e2⟩
    obtain ⟨w, hwbit⟩ : ∃ w : u64, ∀ k : Fin 64, w.getLsbD k.val =
        (if hk : k ∈ Sg then y ⟨k, hk⟩ else if k = b then e1
          else if k = e then (if x = b then (e2 ^^ e1) else e2) else false) := by
      refine ⟨BitVec.ofFnLE (fun k : Fin 64 => if hk : k ∈ Sg then y ⟨k, hk⟩ else if k = b then e1
          else if k = e then (if x = b then (e2 ^^ e1) else e2) else false), ?_⟩
      intro k
      simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte, Fin.eta]
    have hwa : w.getLsbD a.val = false := by
      rw [hwbit]
      simp [haS, hab, hae]
    have hwb : w.getLsbD b.val = e1 := by
      rw [hwbit]
      simp [hbS]
    have hwe : w.getLsbD e.val = (if x = b then (e2 ^^ e1) else e2) := by
      rw [hwbit]
      simp [heS, Ne.symm hbe]
    have hwk : ∀ (k : Fin 64) (hk : k ∈ Sg), w.getLsbD k.val = y ⟨k, hk⟩ := by
      intro k hk
      rw [hwbit]
      simp [hk]
    refine ⟨G w, ?_⟩
    rw [hP]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext ⟨k, hk⟩
      rw [hjk k hk w, hwk k hk]
    · rw [h1 w, hwb, hwa, Bool.xor_false]
    · rw [h2x w, hwe]
      rcases hx with hxa | hxb
      · rw [hxa, hwa]
        simp [hab]
      · rw [hxb, hwb]
        simp
  -- Surjective onto a type of size `2 ^ 58 ≥ rs.prod`, hence injective.
  have hinjP : Function.Injective P := by
    have hle := Fintype.card_le_of_surjective P hsurj
    rw [Fintype.card_fin, hcardC] at hle
    have hcard : Fintype.card (Fin rs.prod) =
        Fintype.card (({k // k ∈ Sg} → Bool) × Bool × Bool) := by
      rw [Fintype.card_fin, hcardC]
      omega
    exact ((Fintype.bijective_iff_surjective_and_card P).mpr ⟨hsurj, hcard⟩).1
  -- All lower seeds have the same pure coordinates (all zero).
  have hlow : ∀ r : Fin 32, P (G (BitVec.ofNat 64 r.val)) = (fun _ => false, false, false) := by
    intro r
    rw [hP]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext k
      rw [hjk k.1 k.2, SF1 _ (hSg5 _ k.2) r]
    · rw [h1, SF1 b hb r, SF1 a ha r]
      rfl
    · rw [h2x, SF1 e he r, SF1 x hx5 r]
      rfl
  -- Two lower seeds differing in `o_{i0}` collide, but `α0` separates them.
  obtain ⟨i', hi'⟩ := partner i0
  obtain ⟨r0, hr0, -⟩ := hobs.pair_pattern_lo i0 i' false false hi'
  obtain ⟨r1, hr1, -⟩ := hobs.pair_pattern_lo i0 i' true true hi'
  have hGeq : G (BitVec.ofNat 64 r0.val) = G (BitVec.ofNat 64 r1.val) :=
    hinjP ((hlow r0).trans (hlow r1).symm)
  have e0 := h0 (BitVec.ofNat 64 r0.val)
  have e1 := h0 (BitVec.ofNat 64 r1.val)
  rw [SF1 a ha r0, hr0] at e0
  rw [SF1 a ha r1, hr1, ← hGeq, e0] at e1
  exact absurd e1 (by decide)
-- [END_PROOF]