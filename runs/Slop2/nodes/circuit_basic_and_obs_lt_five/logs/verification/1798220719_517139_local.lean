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
def obsXorList {α : Type} (o : α → Fin 64 → Bool) (L : List (Fin 64)) (b : Bool) (x : α) :
    Bool :=
  L.foldr (fun i acc => o x i ^^ acc) b


def GateOver {α : Type} (Arg : (α → Bool) → Prop) (F : α → Bool) : Prop :=
  (∃ b : Bool, ∀ x, F x = b) ∨
  ∃ (isXor : Bool) (u v : α → Bool), Arg u ∧ Arg v ∧ ∀ x, F x = boolBin isXor (u x) (v x)


def ObsShapeA {α : Type} (o : α → Fin 64 → Bool) (G : α → Bool) : Prop :=
  (∃ b : Bool, ∀ x, G x = b) ∨
  (∃ p q : Fin 64, ∀ x, G x = (o x p ^^ o x q)) ∨
  (∃ p : Fin 64, ∀ x, o x p = false → G x = false)


def ObsShapeB {α : Type} (o : α → Fin 64 → Bool) (F0 F1 : α → Bool) : Prop :=
  ObsShapeA o F1 ∨ ∃ i : Fin 64, ∀ x, F1 x = (o x i ^^ F0 x)


def ObsShape3 {α : Type} (o : α → Fin 64 → Bool) (F : α → Bool) : Prop :=
  (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 4 ∧ ∀ x, F x = obsXorList o L b x) ∨
  (∃ (a : Fin 64) (L : List (Fin 64)) (b : Bool),
      (L.length ≤ 1 ∨ (L.length = 2 ∧ b = false)) ∧
      ∀ x, o x a = false → F x = obsXorList o L b x) ∨
  (∃ a a' : Fin 64, ∀ x, o x a = false → o x a' = false → F x = false)
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem circuit_basic_and_obs_lt_five {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (hobs : DecObsProps11 obs) (hsize : c.size ≤ 3) (hinv : CircuitInverts obs rs c) :
    Function.Injective c.outputs ∧
    (∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty) ∧
    2 ^ (S_guess c).card ≤ rs.prod ∧
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧
    (S_mix c).card ≤ (G_mix c).card ∧
    S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) :=
by
  classical
  
  have hinv' : ∀ w : u64, ∃ g : Fin rs.prod,
      BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w := hinv
  choose g hg using hinv'
  have htr : ∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) = w.getLsbD k.val := by
    intro w k
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hg w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  
  have hinj : Function.Injective c.outputs := by
    intro k₁ k₂ heq
    by_contra hk
    have h1 := htr (BitVec.twoPow 64 k₁.val) k₁
    have h2 := htr (BitVec.twoPow 64 k₁.val) k₂
    rw [heq, h2] at h1
    have hv : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
    simp at h1
    omega
  have hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty := by
    intro k
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hc := Cslib.Circuits.Program.trace_congr c.program gf2Interp
      (inputWires rs (obs 0#64) (g 0#64))
      (inputWires rs (obs (BitVec.allOnes 64)) (g (BitVec.allOnes 64))) (c.outputs k)
      (by intro i hi; rw [hemp] at hi; exact absurd hi (Finset.notMem_empty i))
    rw [htr, htr, BitVec.getLsbD_zero, BitVec.getLsbD_allOnes] at hc
    simp at hc
  
  have hcap : 2 ^ (S_guess c).card ≤ rs.prod := by
    let Ψ : Fin rs.prod → (S_guess c → Bool) := fun g' k =>
      c.program.trace gf2Interp (inputWires rs 0#64 g') (c.outputs k.val)
    have hsurj : Function.Surjective Ψ := by
      intro f
      let w : u64 := BitVec.ofFnLE fun k : Fin 64 => if h : k ∈ S_guess c then f ⟨k, h⟩ else false
      refine ⟨g w, funext fun ⟨k, hk⟩ => ?_⟩
      have hnobs : ¬ wireUsesObs c (c.outputs k) := by
        have hk' := hk
        simp only [S_guess, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
        exact hk'.1
      have hindep : c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) =
          c.program.trace gf2Interp (inputWires rs 0#64 (g w)) (c.outputs k) := by
        apply Cslib.Circuits.Program.trace_congr
        intro i hi
        have hi64 : 64 ≤ i.val := by
          by_contra hlt
          exact hnobs ⟨i, hi, by omega⟩
        have hi' : i = Fin.natAdd 64 (⟨i.val - 64, by omega⟩ : Fin (digitWidth rs)) :=
          Fin.ext (by simp [Fin.natAdd]; omega)
        rw [hi', inputWires_natAdd, inputWires_natAdd]
      show c.program.trace gf2Interp (inputWires rs 0#64 (g w)) (c.outputs k) = f ⟨k, hk⟩
      rw [← hindep, htr, BitVec.getLsbD_ofFnLE, dite_eq_left k.isLt, dite_eq_left hk]
    have hcard := Fintype.card_le_of_surjective Ψ hsurj
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard
  
  have hsum : (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 := by
    have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 64)))
      (fun k => wireUsesObs c (c.outputs k))
    have e2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 64)).filter (fun k => wireUsesObs c (c.outputs k)))
      (fun k => wireUsesGuess c (c.outputs k))
    have e3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 64)).filter (fun k => ¬wireUsesObs c (c.outputs k)))
      (fun k => wireUsesGuess c (c.outputs k))
    simp only [Finset.filter_filter] at e2 e3
    have hempty : (Finset.univ : Finset (Fin 64)).filter
        (fun k => ¬wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ ⟨hno, hng⟩
      obtain ⟨i, hi⟩ := hne k
      by_cases hlt : i.val < 64
      · exact hno ⟨i, hi, hlt⟩
      · exact hng ⟨i, hi, by omega⟩
    rw [hempty, Finset.card_empty] at e3
    rw [Finset.card_univ, Fintype.card_fin] at e1
    unfold S_obs S_guess S_mix
    omega
  have hmix : (S_mix c).card ≤ (G_mix c).card := by
    have hmaps : Set.MapsTo c.outputs (S_mix c : Set (Fin 64))
        (↑((G_mix c).image (Cslib.Circuits.Wire.gate (inputCount := 64 + digitWidth rs))) :
          Set (Cslib.Circuits.Wire (64 + digitWidth rs) c.size)) := by
      intro k hk
      rw [Finset.mem_coe] at hk
      simp only [S_mix, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_coe, Finset.mem_image]
      cases hok : c.outputs k with
      | input idx =>
        rw [hok] at hk
        obtain ⟨⟨i, hi, hlt⟩, ⟨i', hi', hge⟩⟩ := hk
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi hi'
        subst hi
        subst hi'
        omega
      | gate r =>
        rw [hok] at hk
        refine ⟨r, ?_, rfl⟩
        simp only [G_mix, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
    have hle := Finset.card_le_card_of_injOn c.outputs hmaps (fun a _ b _ h => hinj h)
    rwa [Finset.card_image_of_injective _ (fun a b h => Cslib.Circuits.Wire.gate.inj h)] at hle
  
  obtain ⟨o, ho⟩ : ∃ o : u64 → Fin 64 → Bool, ∀ w i, o w i = (obs w).getLsbD i.val :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin c.size → u64 → Bool, ∀ j w,
      T j w = c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Cslib.Circuits.Wire.gate j) :=
    ⟨_, fun _ _ => rfl⟩
  
  have hA_of_gate : ∀ F0 : u64 → Bool,
      GateOver (fun u => ∃ i : Fin 64, u = fun w => o w i) F0 → ObsShapeA o F0 := by
    rintro F0 (⟨b, hb⟩ | ⟨isXor, u, v, ⟨p, rfl⟩, ⟨q, rfl⟩, h⟩)
    · exact Or.inl ⟨b, hb⟩
    · cases isXor
      · exact Or.inr (Or.inr ⟨p, fun w hw => by simp [h, boolBin, hw]⟩)
      · exact Or.inr (Or.inl ⟨p, q, fun w => by simp [h, boolBin]⟩)
  
  have hB_of_gate : ∀ F0 F1 : u64 → Bool, ObsShapeA o F0 →
      GateOver (fun u => (∃ i : Fin 64, u = fun w => o w i) ∨ u = F0) F1 → ObsShapeB o F0 F1 := by
    rintro F0 F1 hA (⟨b, hb⟩ | ⟨isXor, u, v, hu, hv, h⟩)
    · exact Or.inl (Or.inl ⟨b, hb⟩)
    · rcases hu with ⟨i, rfl⟩ | hu <;> rcases hv with ⟨j, rfl⟩ | hv
      · cases isXor
        · exact Or.inl (Or.inr (Or.inr ⟨i, fun w hw => by simp [h, boolBin, hw]⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨i, j, fun w => by simp [h, boolBin]⟩))
      · rw [hv] at h
        cases isXor
        · exact Or.inl (Or.inr (Or.inr ⟨i, fun w hw => by simp [h, boolBin, hw]⟩))
        · exact Or.inr ⟨i, fun w => by simp [h, boolBin]⟩
      · rw [hu] at h
        cases isXor
        · exact Or.inl (Or.inr (Or.inr ⟨j, fun w hw => by simp [h, boolBin, hw]⟩))
        · exact Or.inr ⟨j, fun w => by simp [h, boolBin, Bool.xor_comm]⟩
      · rw [hu, hv] at h
        cases isXor
        · have hF : F1 = F0 := funext fun w => by simp [h, boolBin]
          rw [hF]
          exact Or.inl hA
        · exact Or.inl (Or.inl ⟨false, fun w => by simp [h, boolBin]⟩)
  
  have hS_of_A : ∀ G : u64 → Bool, ObsShapeA o G → ObsShape3 o G := by
    rintro G (⟨b, hb⟩ | ⟨p, q, hpq⟩ | ⟨p, hp⟩)
    · exact Or.inl ⟨[], b, by simp, fun w => by simp [obsXorList, hb]⟩
    · exact Or.inl ⟨[p, q], false, by simp, fun w => by simp [obsXorList, hpq]⟩
    · exact Or.inr (Or.inr ⟨p, p, fun w hw _ => hp w hw⟩)
  have hS_of_B : ∀ F0 F1 : u64 → Bool, ObsShapeA o F0 → ObsShapeB o F0 F1 → ObsShape3 o F1 := by
    rintro F0 F1 hA (hB | ⟨i, hi⟩)
    · exact hS_of_A F1 hB
    · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
      · exact Or.inl ⟨[i], b0, by simp, fun w => by simp [obsXorList, hi, h0]⟩
      · exact Or.inl ⟨[i, p, q], false, by simp, fun w => by simp [obsXorList, hi, h0]⟩
      · exact Or.inr (Or.inl ⟨p, [i], false, Or.inl (by simp),
          fun w hw => by simp [obsXorList, hi, h0 w hw]⟩)
  
  have hS_and : ∀ F0 F1 u v : u64 → Bool, ObsShapeA o F0 → ObsShapeB o F0 F1 →
      ((∃ i : Fin 64, u = fun w => o w i) ∨ u = F0 ∨ u = F1) →
      ((∃ i : Fin 64, v = fun w => o w i) ∨ v = F0 ∨ v = F1) →
      ObsShape3 o (fun w => u w && v w) := by
    intro F0 F1 u v hA hB hu hv
    rcases hu with ⟨a, rfl⟩ | hu
    · exact Or.inr (Or.inr ⟨a, a, fun w hw _ => by simp [hw]⟩)
    rcases hv with ⟨a, rfl⟩ | hv
    · exact Or.inr (Or.inr ⟨a, a, fun w hw _ => by simp [hw]⟩)
    have h01 : ObsShape3 o (fun w => F0 w && F1 w) := by
      rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
      · cases b0
        · exact Or.inl ⟨[], false, by simp, fun w => by simp [obsXorList, h0]⟩
        · have hF : (fun w => F0 w && F1 w) = F1 := funext fun w => by simp [h0]
          rw [hF]
          exact hS_of_B F0 F1 (Or.inl ⟨true, h0⟩) hB
      · exact Or.inr (Or.inr ⟨p, q, fun w hp hq => by simp [h0, hp, hq]⟩)
      · exact Or.inr (Or.inr ⟨p, p, fun w hp _ => by simp [h0 w hp]⟩)
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · have hF : (fun w => F0 w && F0 w) = F0 := funext fun w => Bool.and_self _
      rw [hF]
      exact hS_of_A F0 hA
    · exact h01
    · have hF : (fun w => F1 w && F0 w) = fun w => F0 w && F1 w :=
        funext fun w => Bool.and_comm _ _
      rw [hF]
      exact h01
    · have hF : (fun w => F1 w && F1 w) = F1 := funext fun w => Bool.and_self _
      rw [hF]
      exact hS_of_B F0 F1 hA hB
  
  have hS_xor : ∀ F0 F1 u v : u64 → Bool, ObsShapeA o F0 → ObsShapeB o F0 F1 →
      ((∃ i : Fin 64, u = fun w => o w i) ∨ u = F0 ∨ u = F1) →
      ((∃ i : Fin 64, v = fun w => o w i) ∨ v = F0 ∨ v = F1) →
      ObsShape3 o (fun w => u w ^^ v w) := by
    intro F0 F1 u v hA hB hu hv
    have hO0 : ∀ m : Fin 64, ObsShape3 o (fun w => o w m ^^ F0 w) := by
      intro m
      rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
      · exact Or.inl ⟨[m], b0, by simp, fun w => by simp [obsXorList, h0]⟩
      · exact Or.inl ⟨[m, p, q], false, by simp, fun w => by simp [obsXorList, h0]⟩
      · exact Or.inr (Or.inl ⟨p, [m], false, Or.inl (by simp),
          fun w hw => by simp [obsXorList, h0 w hw]⟩)
    have hO1 : ∀ m : Fin 64, ObsShape3 o (fun w => o w m ^^ F1 w) := by
      intro m
      rcases hB with (⟨b1, h1⟩ | ⟨i, j, h1⟩ | ⟨a, h1⟩) | ⟨i, h1⟩
      · exact Or.inl ⟨[m], b1, by simp, fun w => by simp [obsXorList, h1]⟩
      · exact Or.inl ⟨[m, i, j], false, by simp, fun w => by simp [obsXorList, h1]⟩
      · exact Or.inr (Or.inl ⟨a, [m], false, Or.inl (by simp),
          fun w hw => by simp [obsXorList, h1 w hw]⟩)
      · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
        · exact Or.inl ⟨[m, i], b0, by simp, fun w => by simp [obsXorList, h1, h0]⟩
        · exact Or.inl ⟨[m, i, p, q], false, by simp, fun w => by simp [obsXorList, h1, h0]⟩
        · exact Or.inr (Or.inl ⟨p, [m, i], false, Or.inr ⟨by simp, rfl⟩,
            fun w hw => by simp [obsXorList, h1, h0 w hw]⟩)
    have h01 : ObsShape3 o (fun w => F0 w ^^ F1 w) := by
      rcases hB with (⟨b1, h1⟩ | ⟨i, j, h1⟩ | ⟨a, h1⟩) | ⟨i, h1⟩
      · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
        · exact Or.inl ⟨[], b0 ^^ b1, by simp, fun w => by simp [obsXorList, h0, h1]⟩
        · exact Or.inl ⟨[p, q], b1, by simp, fun w => by simp [obsXorList, h0, h1]⟩
        · exact Or.inr (Or.inl ⟨p, [], b1, Or.inl (by simp),
            fun w hw => by simp [obsXorList, h0 w hw, h1]⟩)
      · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
        · exact Or.inl ⟨[i, j], b0, by simp, fun w => by
            simp [obsXorList, h0, h1, Bool.xor_comm, Bool.xor_left_comm]⟩
        · exact Or.inl ⟨[p, q, i, j], false, by simp, fun w => by simp [obsXorList, h0, h1]⟩
        · exact Or.inr (Or.inl ⟨p, [i, j], false, Or.inr ⟨by simp, rfl⟩,
            fun w hw => by simp [obsXorList, h0 w hw, h1]⟩)
      · rcases hA with ⟨b0, h0⟩ | ⟨p, q, h0⟩ | ⟨p, h0⟩
        · exact Or.inr (Or.inl ⟨a, [], b0, Or.inl (by simp),
            fun w hw => by simp [obsXorList, h0, h1 w hw]⟩)
        · exact Or.inr (Or.inl ⟨a, [p, q], false, Or.inr ⟨by simp, rfl⟩,
            fun w hw => by simp [obsXorList, h0, h1 w hw]⟩)
        · exact Or.inr (Or.inr ⟨a, p, fun w ha hp => by simp [h0 w hp, h1 w ha]⟩)
      · exact Or.inl ⟨[i], false, by simp, fun w => by
          simp only [h1]; cases F0 w <;> simp [obsXorList]⟩
    rcases hu with ⟨m, rfl⟩ | hu | hu <;> rcases hv with ⟨m', rfl⟩ | hv | hv
    · exact Or.inl ⟨[m, m'], false, by simp, fun w => by simp [obsXorList]⟩
    · rw [hv]; exact hO0 m
    · rw [hv]; exact hO1 m
    · rw [hu]
      have hF : (fun w => F0 w ^^ o w m') = fun w => o w m' ^^ F0 w :=
        funext fun w => Bool.xor_comm _ _
      rw [hF]; exact hO0 m'
    · rw [hu, hv]; exact Or.inl ⟨[], false, by simp, fun w => by simp [obsXorList]⟩
    · rw [hu, hv]; exact h01
    · rw [hu]
      have hF : (fun w => F1 w ^^ o w m') = fun w => o w m' ^^ F1 w :=
        funext fun w => Bool.xor_comm _ _
      rw [hF]; exact hO1 m'
    · rw [hu, hv]
      have hF : (fun w => F1 w ^^ F0 w) = fun w => F0 w ^^ F1 w :=
        funext fun w => Bool.xor_comm _ _
      rw [hF]; exact h01
    · rw [hu, hv]; exact Or.inl ⟨[], false, by simp, fun w => by simp [obsXorList]⟩
  
  have hwire_lt : ∀ {n m : ℕ} (p : Cslib.Circuits.Program gf2Sig n m) (r : Fin m) a
      (j : Fin m), (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r := by
    intro n m p
    induction p with
    | empty => intro r; exact r.elim0
    | @gate m q line ih =>
      intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (m + 1),
            l = line.mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (m + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < Fin.last m := by
          rintro _ rfl a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply (line.wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : line.wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_last j'
        exact key _ (Cslib.Circuits.Program.lines_gate_last q line)
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (m + 1),
            l = (q.lines r').mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (m + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < r'.castSucc := by
          rintro _ rfl a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : (q.lines r').wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
        exact key _ (Cslib.Circuits.Program.lines_gate_castSucc q line r')
  
  have htrace_gate : ∀ (x : Fin (64 + digitWidth rs) → Bool) (r : Fin c.size),
      c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        gf2Interp (c.program.lines r).op
          (fun a => c.program.trace gf2Interp x ((c.program.lines r).wires a)) := by
    intro x r
    show c.program.eval gf2Interp x r = _
    rw [← Cslib.Circuits.Program.lines_eval]; rfl
  have hsupp_gate : ∀ r : Fin c.size,
      c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
        Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
    intro r
    show c.program.eval _ _ r = _
    rw [← Cslib.Circuits.Program.lines_eval]; rfl
  have hgate_cases : ∀ r : Fin c.size,
      (∃ b : Bool, ∀ x, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
      ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
        (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k < r) ∧
        (∀ k : Fin c.size, v' = Cslib.Circuits.Wire.gate k → k < r) ∧
        c.program.wireSupport v ⊆ c.program.wireSupport (Cslib.Circuits.Wire.gate r) ∧
        c.program.wireSupport v' ⊆ c.program.wireSupport (Cslib.Circuits.Wire.gate r) ∧
        ∀ x, c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
          boolBin isXor (c.program.trace gf2Interp x v) (c.program.trace gf2Interp x v') := by
    intro r
    have hs := hsupp_gate r
    have hv := fun x => htrace_gate x r
    have ho : ∀ a (k : Fin c.size),
        (c.program.lines r).wires a = Cslib.Circuits.Wire.gate k → k < r :=
      fun a k h => hwire_lt c.program r a k h
    generalize c.program.lines r = L at hs hv ho
    obtain ⟨op, ws⟩ := L
    cases op with
    | const b => exact Or.inl ⟨b, fun x => (hv x).trans rfl⟩
    | xor =>
      refine Or.inr ⟨true, ws 0, ws 1, ho 0, ho 1, ?_, ?_, fun x => (hv x).trans rfl⟩
      · rw [hs]; exact fun t ht => Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ht⟩
      · rw [hs]; exact fun t ht => Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ht⟩
    | and =>
      refine Or.inr ⟨false, ws 0, ws 1, ho 0, ho 1, ?_, ?_, fun x => (hv x).trans rfl⟩
      · rw [hs]; exact fun t ht => Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, ht⟩
      · rw [hs]; exact fun t ht => Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, ht⟩
  
  have hobs_wire : ∀ (idx : Fin (64 + digitWidth rs)) (h : idx.val < 64),
      (fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w))
        (Cslib.Circuits.Wire.input idx)) = fun w => o w ⟨idx.val, h⟩ := by
    intro idx h
    funext w
    rw [Cslib.Circuits.Program.trace_input, ho]
    exact inputWires_castAdd rs (obs w) (g w) ⟨idx.val, h⟩
  
  have hstep : ∀ r : Fin c.size, ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r) →
      GateOver (fun u => (∃ i : Fin 64, u = fun w => o w i) ∨
        ∃ j : Fin c.size, j < r ∧ ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate j) ∧ u = T j)
        (T r) := by
    intro r hr
    rcases hgate_cases r with ⟨b, hb⟩ | ⟨isXor, v, v', hvlt, hv'lt, hvs, hv's, htrv⟩
    · exact Or.inl ⟨b, fun w => by rw [hT]; exact hb _⟩
    · have harg : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          (∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k < r) →
          c.program.wireSupport u ⊆ c.program.wireSupport (Cslib.Circuits.Wire.gate r) →
          (∃ i : Fin 64, (fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u) =
            fun w => o w i) ∨
          ∃ j : Fin c.size, j < r ∧ ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate j) ∧
            (fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u) = T j := by
        intro u hult hsub
        cases u with
        | input idx =>
          have hmem : idx ∈ c.program.wireSupport (Cslib.Circuits.Wire.gate r) :=
            hsub (by rw [Cslib.Circuits.Program.wireSupport_input]; exact Finset.mem_singleton_self idx)
          have hlt : idx.val < 64 := by
            by_contra hge
            exact hr ⟨idx, hmem, by omega⟩
          exact Or.inl ⟨⟨idx.val, hlt⟩, hobs_wire idx hlt⟩
        | gate j =>
          refine Or.inr ⟨j, hult j rfl, fun ⟨t, ht, hge⟩ => hr ⟨t, hsub ht, hge⟩, ?_⟩
          funext w
          exact (hT j w).symm
      exact Or.inr ⟨isXor, _, _, harg v hvlt hvs, harg v' hv'lt hv's,
        fun w => by rw [hT]; exact htrv _⟩
  have hmono : ∀ (P Q : (u64 → Bool) → Prop) (F : u64 → Bool), (∀ u, P u → Q u) →
      GateOver P F → GateOver Q F := by
    rintro P Q F hPQ (⟨b, hb⟩ | ⟨isXor, u, v, hu, hv, h⟩)
    · exact Or.inl ⟨b, hb⟩
    · exact Or.inr ⟨isXor, u, v, hPQ u hu, hPQ v hv, h⟩
  
  have hshape : ∀ r : Fin c.size, ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r) →
      ObsShape3 o (T r) := by
    intro r hr
    obtain ⟨Tg, hTg⟩ : ∃ Tg : Fin c.size → u64 → Bool, ∀ j,
        Tg j = if wireUsesGuess c (Cslib.Circuits.Wire.gate j) then (fun _ => false) else T j :=
      ⟨_, fun _ => rfl⟩
    have hTg_free : ∀ j, ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate j) → Tg j = T j :=
      fun j hj => by rw [hTg, ite_eq_right hj]
    have hTg_used : ∀ j, wireUsesGuess c (Cslib.Circuits.Wire.gate j) → Tg j = fun _ => false :=
      fun j hj => by rw [hTg, ite_eq_left hj]
    have hA0 : ∀ j : Fin c.size, j.val = 0 → ObsShapeA o (Tg j) := by
      intro j hj0
      by_cases hf : wireUsesGuess c (Cslib.Circuits.Wire.gate j)
      · rw [hTg_used j hf]
        exact Or.inl ⟨false, fun _ => rfl⟩
      · rw [hTg_free j hf]
        refine hA_of_gate _ (hmono _ _ _ ?_ (hstep j hf))
        rintro u (hu | ⟨j', hj', -, -⟩)
        · exact hu
        · exact absurd (Fin.lt_def.mp hj') (by omega)
    have hB1 : ∀ j0 j1 : Fin c.size, j0.val = 0 → j1.val = 1 →
        ObsShapeB o (Tg j0) (Tg j1) := by
      intro j0 j1 h0 h1
      by_cases hf : wireUsesGuess c (Cslib.Circuits.Wire.gate j1)
      · rw [hTg_used j1 hf]
        exact Or.inl (Or.inl ⟨false, fun _ => rfl⟩)
      · rw [hTg_free j1 hf]
        refine hB_of_gate _ _ (hA0 j0 h0) (hmono _ _ _ ?_ (hstep j1 hf))
        rintro u (hu | ⟨j', hj', hfj', rfl⟩)
        · exact Or.inl hu
        · have hj'0 : j' = j0 := Fin.ext (by have := Fin.lt_def.mp hj'; omega)
          rw [hj'0] at hfj' ⊢
          exact Or.inr (hTg_free j0 hfj').symm
    have hr3 : r.val < 3 := lt_of_lt_of_le r.isLt hsize
    have hrlt := r.isLt
    have key : ∃ F0 F1 : u64 → Bool, ObsShapeA o F0 ∧ ObsShapeB o F0 F1 ∧
        GateOver (fun u => (∃ i : Fin 64, u = fun w => o w i) ∨ u = F0 ∨ u = F1) (T r) := by
      rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h | h | h
      · refine ⟨fun _ => false, fun _ => false, Or.inl ⟨false, fun _ => rfl⟩,
          Or.inl (Or.inl ⟨false, fun _ => rfl⟩), hmono _ _ _ ?_ (hstep r hr)⟩
        rintro u (hu | ⟨j', hj', -, -⟩)
        · exact Or.inl hu
        · exact absurd (Fin.lt_def.mp hj') (by omega)
      · obtain ⟨j0, h0⟩ : ∃ j0 : Fin c.size, j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
        refine ⟨Tg j0, fun _ => false, hA0 j0 h0, Or.inl (Or.inl ⟨false, fun _ => rfl⟩),
          hmono _ _ _ ?_ (hstep r hr)⟩
        rintro u (hu | ⟨j', hj', hfj', rfl⟩)
        · exact Or.inl hu
        · have hj'0 : j' = j0 := Fin.ext (by have := Fin.lt_def.mp hj'; omega)
          rw [hj'0] at hfj' ⊢
          exact Or.inr (Or.inl (hTg_free j0 hfj').symm)
      · obtain ⟨j0, h0⟩ : ∃ j0 : Fin c.size, j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
        obtain ⟨j1, h1⟩ : ∃ j1 : Fin c.size, j1.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
        refine ⟨Tg j0, Tg j1, hA0 j0 h0, hB1 j0 j1 h0 h1, hmono _ _ _ ?_ (hstep r hr)⟩
        rintro u (hu | ⟨j', hj', hfj', rfl⟩)
        · exact Or.inl hu
        · have hj'v := Fin.lt_def.mp hj'
          rcases (by omega : j'.val = 0 ∨ j'.val = 1) with h' | h'
          · rw [show j' = j0 from Fin.ext (by omega)] at hfj' ⊢
            exact Or.inr (Or.inl (hTg_free j0 hfj').symm)
          · rw [show j' = j1 from Fin.ext (by omega)] at hfj' ⊢
            exact Or.inr (Or.inr (hTg_free j1 hfj').symm)
    obtain ⟨F0, F1, hA, hB, hG⟩ := key
    rcases hG with ⟨b, hb⟩ | ⟨isXor, u, v, hu, hv, huv⟩
    · exact Or.inl ⟨[], b, by simp, fun w => by simp [obsXorList, hb]⟩
    · cases isXor
      · have hF : T r = fun w => u w && v w := funext fun w => by simp [huv, boolBin]
        rw [hF]
        exact hS_and F0 F1 u v hA hB hu hv
      · have hF : T r = fun w => u w ^^ v w := funext fun w => by simp [huv, boolBin]
        rw [hF]
        exact hS_xor F0 F1 u v hA hB hu hv
  
  have hlo : ∀ k : Fin 64, 5 ≤ k.val → ∀ n : ℕ, n < 32 →
      (BitVec.ofNat 64 n).getLsbD k.val = false := by
    intro k hk n hn
    have h2 : n < 2 ^ k.val :=
      lt_of_lt_of_le hn (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow h2, Bool.and_false]
  have hhi : ∀ k : Fin 64, 5 ≤ k.val → ∀ n : ℕ, n < 32 →
      (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 n).getLsbD k.val = true := by
    intro k hk n hn
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, hlo k hk n hn, decide_eq_true k.isLt,
      Bool.xor_false]
  have hseed : ∀ k : Fin 64, 5 ≤ k.val → ∀ r : Fin 64,
      (seed64 r).getLsbD k.val = decide (32 ≤ r.val) := by
    intro k hk r
    unfold seed64
    split_ifs with h
    · rw [hlo k hk _ h]
      exact (decide_eq_false (by omega)).symm
    · rw [hhi k hk _ (by omega)]
      exact (decide_eq_true (by omega)).symm
  
  have hmask : ∀ L : List (Fin 64), ∃ m : u64,
      (Finset.univ.filter (fun t : Fin 64 => m.getLsbD t.val = true)).card ≤ L.length ∧
      ∀ (w : u64) (b : Bool), (gf2InnerProduct m (obs w) ^^ b) = obsXorList o L b w := by
    intro L
    induction L with
    | nil => exact ⟨0#64, by simp, fun w b => by simp [obsXorList]⟩
    | cons i L ih =>
      obtain ⟨m, hmw, hmd⟩ := ih
      refine ⟨BitVec.twoPow 64 i.val ^^^ m, ?_, fun w b => ?_⟩
      · calc _ ≤ (insert i (Finset.univ.filter
                (fun t : Fin 64 => m.getLsbD t.val = true))).card := by
              apply Finset.card_le_card
              intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor,
                BitVec.getLsbD_twoPow] at ht
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hti : t = i
              · exact Or.inl hti
              · right
                have hne' : i.val ≠ t.val := fun h => hti (Fin.ext h.symm)
                simpa [hne'] using ht
          _ ≤ L.length + 1 := (Finset.card_insert_le _ _).trans (by omega)
      · show (gf2InnerProduct (BitVec.twoPow 64 i.val ^^^ m) (obs w) ^^ b) =
          (o w i ^^ obsXorList o L b w)
        rw [gf2Dot_xor, gf2Dot_unit, Bool.xor_assoc, hmd, ho]
  
  have hrefute : ∀ k : Fin 64, 5 ≤ k.val → ¬ ObsShape3 o (fun w => w.getLsbD k.val) := by
    intro k hk hS
    have hhi_seed : ∀ a a' : Fin 64, ∃ w : u64,
        o w a = false ∧ o w a' = false ∧ w.getLsbD k.val = true := by
      intro a a'
      obtain ⟨j, hja, hj⟩ : ∃ j : Fin 64, j ≠ a ∧ (a' = a ∨ a' = j) := by
        by_cases h : a' = a
        · obtain ⟨j, hj⟩ := exists_ne a
          exact ⟨j, hj, Or.inl h⟩
        · exact ⟨a', h, Or.inr rfl⟩
      obtain ⟨r, hra, hrj⟩ := hobs.pair_pattern_hi a j false false (Ne.symm hja)
      refine ⟨BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val, by rw [ho]; exact hra, ?_,
        hhi k hk r.val r.isLt⟩
      rw [ho]
      rcases hj with h | h <;> rw [h] <;> assumption
    have hlo_seed : ∀ a : Fin 64, ∃ w : u64, o w a = false ∧ w.getLsbD k.val = false := by
      intro a
      obtain ⟨j, hja⟩ := exists_ne a
      obtain ⟨r, hra, -⟩ := hobs.pair_pattern_lo a j false false (Ne.symm hja)
      exact ⟨BitVec.ofNat 64 r.val, by rw [ho]; exact hra, hlo k hk r.val r.isLt⟩
    rcases hS with ⟨L, b, hL, hF⟩ | ⟨a, L, b, hLb, hF⟩ | ⟨a, a', hF⟩
    · 
      obtain ⟨m, hmw, hmd⟩ := hmask L
      have hz : ∀ r : Fin 64, (gf2InnerProduct m (obs (seed64 r)) ^^ b ^^
          (true && decide (32 ≤ r.val))) = false := by
        intro r
        have h1 : (seed64 r).getLsbD k.val = obsXorList o L b (seed64 r) := hF (seed64 r)
        rw [← hmd, hseed k hk r] at h1
        rw [Bool.true_and, h1, Bool.xor_self]
      have hwt : (Finset.univ.filter (fun i : Fin 64 => m.getLsbD i.val = true)).card +
          b.toNat + true.toNat ≤ 6 := by
        have := Bool.toNat_le b
        have h1 : true.toNat = 1 := rfl
        omega
      exact Bool.noConfusion (hobs.lin_indep m b true hwt hz).2.2
    · 
      rcases L with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, L⟩⟩⟩
      · cases b
        · obtain ⟨w, hwa, -, hwk⟩ := hhi_seed a a
          have h1 : w.getLsbD k.val = obsXorList o [] false w := hF w hwa
          rw [hwk] at h1
          exact Bool.noConfusion h1
        · obtain ⟨w, hwa, hwk⟩ := hlo_seed a
          have h1 : w.getLsbD k.val = obsXorList o [] true w := hF w hwa
          rw [hwk] at h1
          exact Bool.noConfusion h1
      · obtain ⟨r, h1, h2⟩ := hobs.pair_not_imp_hi_b b c1 a
        have h3 : (seed64 r).getLsbD k.val = obsXorList o [c1] b (seed64 r) :=
          hF (seed64 r) (by rw [ho]; exact h2)
        rw [hseed k hk r] at h3
        simp only [obsXorList, List.foldr_cons, List.foldr_nil, ho] at h3
        rw [h3] at h1
        simp at h1
      · have hb : b = false := by simpa using hLb
        subst hb
        obtain ⟨r, h1, h2⟩ := hobs.triple_not_imp_hi c1 c2 a
        have h3 : (seed64 r).getLsbD k.val = obsXorList o [c1, c2] false (seed64 r) :=
          hF (seed64 r) (by rw [ho]; exact h2)
        rw [hseed k hk r] at h3
        simp only [obsXorList, List.foldr_cons, List.foldr_nil, ho, Bool.xor_false] at h3
        rw [h3] at h1
        simp at h1
      · exfalso
        rcases hLb with h | ⟨h, -⟩ <;> simp only [List.length_cons] at h <;> omega
    · 
      obtain ⟨w, hwa, hwa', hwk⟩ := hhi_seed a a'
      have h1 : w.getLsbD k.val = false := hF w hwa hwa'
      rw [hwk] at h1
      exact Bool.noConfusion h1
  
  have hobsSub : S_obs c ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 64)) := by
    intro k hk
    by_contra hk5
    have hk5' : 5 ≤ k.val := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk5
      omega
    simp only [S_obs, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨-, hng⟩ := hk
    apply hrefute k hk5'
    have hfun : (fun w : u64 => w.getLsbD k.val) =
        fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) :=
      funext fun w => (htr w k).symm
    rw [hfun]
    cases hok : c.outputs k with
    | input idx =>
      rw [hok] at hng
      have hmem : idx ∈ c.program.wireSupport (Cslib.Circuits.Wire.input idx) := by
        rw [Cslib.Circuits.Program.wireSupport_input]
        exact Finset.mem_singleton_self _
      have hlt : idx.val < 64 := by
        by_contra hge
        exact hng ⟨idx, hmem, by omega⟩
      rw [hobs_wire idx hlt]
      exact Or.inl ⟨[⟨idx.val, hlt⟩], false, by simp, fun w => by simp [obsXorList]⟩
    | gate r =>
      rw [hok] at hng
      have hTr : T r = fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w))
          (Cslib.Circuits.Wire.gate r) := funext (hT r)
      rw [← hTr]
      exact hshape r hng
  exact ⟨hinj, hne, hcap, hsum, hmix, hobsSub⟩
-- [END_PROOF]