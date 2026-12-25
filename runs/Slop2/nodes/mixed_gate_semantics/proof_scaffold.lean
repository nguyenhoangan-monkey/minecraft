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
theorem mixed_gate_semantics {obs : u64 → u64} {rs : List ℕ}
    {c : Gf2Circuit (64 + digitWidth rs) 64}
    (G : u64 → Fin rs.prod)
    (hG : ∀ w : u64, BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (G w))) = w)
    (out : Fin c.size → Fin 64)
    (hout : ∀ r : Fin c.size, c.outputs (out r) = Cslib.Circuits.Wire.gate r)
    (r : Fin c.size) (hr : r ∈ G_mix c) :
    ∃ (isXor : Bool) (f f' : u64 → Bool),
      (∀ w : u64, w.getLsbD (out r).val = boolBin isXor (f w) (f' w)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f w = digitBits rs (G w) j)) ∧
      ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64, f' w = digitBits rs (G w) j)) ∧
      (((∃ i : Fin 64, ∀ w : u64, f w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f w = w.getLsbD (out q).val)) ∨
       ((∃ i : Fin 64, ∀ w : u64, f' w = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64, f' w = w.getLsbD (out q).val))) :=
by
  classical
  -- Topological order: a program line only reads strictly earlier gates.
  have wire_lt : ∀ {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) a (j : Fin g),
      (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r := by
    intro n g p
    induction p with
    | empty => intro r; exact r.elim0
    | @gate g q line ih =>
      intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (g + 1),
            l = line.mapWires (Cslib.Circuits.Wire.Renaming.castSucc).apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < Fin.last g := by
          rintro _ rfl a j h
          change (Cslib.Circuits.Wire.Renaming.castSucc).apply (line.wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : line.wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_last j'
        exact key _ (Cslib.Circuits.Program.lines_gate_last q line)
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig n (g + 1),
            l = (q.lines r').mapWires (Cslib.Circuits.Wire.Renaming.castSucc).apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < r'.castSucc := by
          rintro _ rfl a j h
          change (Cslib.Circuits.Wire.Renaming.castSucc).apply ((q.lines r').wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : (q.lines r').wires a with
          | input _ => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h; subst h
            exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
        exact key _ (Cslib.Circuits.Program.lines_gate_castSucc q line r')
  -- Gate `r` uses an observation input.
  have hO : wireUsesObs c (Cslib.Circuits.Wire.gate r) := (Finset.mem_filter.mp hr).2.1
  -- Every output wire evaluates to the corresponding bit of `w` (the circuit inverts `obs`).
  have T1 : ∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (c.outputs k) =
        w.getLsbD k.val := by
    intro w k
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hG w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  -- Support and value of gate `r` through its program line.
  have hs : c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
    show c.program.eval _ _ r = _
    rw [← Cslib.Circuits.Program.lines_eval]
    rfl
  have hv : ∀ x : Fin (64 + digitWidth rs) → Bool,
      c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        gf2Interp (c.program.lines r).op
          (fun a => c.program.trace gf2Interp x ((c.program.lines r).wires a)) := by
    intro x
    show c.program.eval gf2Interp x r = _
    rw [← Cslib.Circuits.Program.lines_eval]
    rfl
  have ho : ∀ a (k : Fin c.size), (c.program.lines r).wires a = Cslib.Circuits.Wire.gate k →
      k.val < r.val :=
    fun a k h => wire_lt c.program r a k h
  -- Each earlier wire is an observation bit, a guess digit, or an earlier gate output bit.
  have classify : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k.val < r.val) →
      ((∃ i : Fin 64, ∀ w : u64,
          c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u = (obs w).getLsbD i.val) ∨
        (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64,
          c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u = w.getLsbD (out q).val) ∨
        (∃ j : Fin (digitWidth rs), ∀ w : u64,
          c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u = digitBits rs (G w) j)) ∧
      (wireUsesObs c u →
        ((∃ i : Fin 64, ∀ w : u64,
            c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u = (obs w).getLsbD i.val) ∨
          (∃ q : Fin c.size, q.val < r.val ∧ ∀ w : u64,
            c.program.trace gf2Interp (inputWires rs (obs w) (G w)) u =
              w.getLsbD (out q).val))) := by
    intro u hu
    cases u with
    | input ι =>
      by_cases h : ι.val < 64
      · obtain ⟨i, rfl⟩ : ∃ i : Fin 64, ι = Fin.castAdd (digitWidth rs) i :=
          ⟨⟨ι.val, h⟩, Fin.ext (by simp)⟩
        have hval : ∀ w : u64,
            c.program.trace gf2Interp (inputWires rs (obs w) (G w))
              (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) =
              (obs w).getLsbD i.val := by
          intro w
          rw [Cslib.Circuits.Program.trace_input, inputWires_castAdd]
          rfl
        exact ⟨Or.inl ⟨i, hval⟩, fun _ => Or.inl ⟨i, hval⟩⟩
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j :=
          ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp; omega)⟩
        have hval : ∀ w : u64,
            c.program.trace gf2Interp (inputWires rs (obs w) (G w))
              (Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) = digitBits rs (G w) j := by
          intro w
          rw [Cslib.Circuits.Program.trace_input, inputWires_natAdd]
        refine ⟨Or.inr (Or.inr ⟨j, hval⟩), fun hU => ?_⟩
        exfalso
        obtain ⟨t, ht, hlt⟩ := hU
        rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at ht
        subst ht
        rw [Fin.val_natAdd] at hlt
        omega
    | gate q =>
      have hq : q.val < r.val := hu q rfl
      have hval : ∀ w : u64,
          c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (Cslib.Circuits.Wire.gate q) =
            w.getLsbD (out q).val := by
        intro w
        rw [← hout q]
        exact T1 w (out q)
      exact ⟨Or.inr (Or.inl ⟨q, hq, hval⟩), fun _ => Or.inr ⟨q, hq, hval⟩⟩
  -- Case on the operation of gate `r`.
  generalize c.program.lines r = L at hs hv ho
  obtain ⟨op, ws⟩ := L
  have hbi2 : ∀ (ws : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size)
      (t : Fin (64 + digitWidth rs)),
      t ∈ Finset.univ.biUnion (fun a : Fin 2 => c.program.wireSupport (ws a)) →
        t ∈ c.program.wireSupport (ws 0) ∨ t ∈ c.program.wireSupport (ws 1) := by
    intro ws t ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    obtain ⟨a, ha⟩ := ht
    match a, ha with
    | ⟨0, _⟩, ha => exact Or.inl ha
    | ⟨1, _⟩, ha => exact Or.inr ha
  have hobs2 : ∀ (ws' : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
        Finset.univ.biUnion (fun a : Fin 2 => c.program.wireSupport (ws' a)) →
      wireUsesObs c (ws' 0) ∨ wireUsesObs c (ws' 1) := by
    intro ws' hs'
    obtain ⟨t, ht, hlt⟩ := hO
    rw [hs'] at ht
    rcases hbi2 ws' t ht with h0 | h1
    · exact Or.inl ⟨t, h0, hlt⟩
    · exact Or.inr ⟨t, h1, hlt⟩
  cases op with
  | const b =>
    exfalso
    obtain ⟨t, ht, -⟩ := hO
    rw [hs] at ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    obtain ⟨a, -⟩ := ht
    exact Fin.elim0 a
  | xor =>
    obtain ⟨A0, O0⟩ := classify (ws 0) (ho 0)
    obtain ⟨A1, O1⟩ := classify (ws 1) (ho 1)
    refine ⟨true,
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 0),
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 1),
      fun w => ?_, A0, A1, (hobs2 ws hs).imp O0 O1⟩
    rw [← T1 w (out r), hout r, hv]
    rfl
  | and =>
    obtain ⟨A0, O0⟩ := classify (ws 0) (ho 0)
    obtain ⟨A1, O1⟩ := classify (ws 1) (ho 1)
    refine ⟨false,
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 0),
      fun w => c.program.trace gf2Interp (inputWires rs (obs w) (G w)) (ws 1),
      fun w => ?_, A0, A1, (hobs2 ws hs).imp O0 O1⟩
    rw [← T1 w (out r), hout r, hv]
    rfl
-- [END_PROOF]