-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker
set_option maxHeartbeats 4000000
def gf2DotAux {m : ℕ} : ℕ → BitVec m → BitVec m → Bool
  | 0, _, _ => false
  | k + 1, u, v => Bool.xor (gf2DotAux k u v) (u.getLsbD k && v.getLsbD k)

def gf2InnerProduct {m : ℕ} (u v : BitVec m) : Bool :=
  gf2DotAux m u v

def seed64 (r : Fin 64) : u64 :=
  if r.val < 32 then BitVec.ofNat 64 r.val
  else BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32)

structure DecObsProps (obs : u64 → u64) : Prop where
  low_lt4 : ∀ (w : u64) (j : ℕ), j < 4 → (obs w).getLsbD j = w.getLsbD j
  low_eq4 : ∀ (w : u64), (obs w).getLsbD 4 = !(w.getLsbD 4)
  lin_indep : ∀ (mask : u64) (c1 chi : Bool),
    (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card +
      c1.toNat + chi.toNat ≤ 6 →
    (∀ r : Fin 64,
      (gf2InnerProduct mask (obs (seed64 r)) ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false) →
    mask = 0 ∧ c1 = false ∧ chi = false
  not_zero_B0_16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true
  not_one_B1_16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)).getLsbD i.val = false
  not_one_B0_hi16 : ∀ i : Fin 64, ∃ r : Fin 16,
    (obs (BitVec.ofNat 64 (16 + r.val))).getLsbD i.val = false
  ne_w4_B0 : ∀ i : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val ≠ (BitVec.ofNat 64 r.val).getLsbD 4
  pair_not_imp_hi : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((obs (seed64 r)).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
    (obs (seed64 r)).getLsbD i.val = false
  pair_not_imp_w4 : ∀ l i : Fin 64, ∃ r : Fin 64,
    ((obs (seed64 r)).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
    (obs (seed64 r)).getLsbD i.val = false
  pair_and_not_zero_B0 : ∀ i j : Fin 64, ∃ r : Fin 32,
    (obs (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
    (obs (BitVec.ofNat 64 r.val)).getLsbD j.val = true

abbrev wireUsesObs {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, i.val < 64

abbrev wireUsesGuess {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (v : Cslib.Circuits.Wire (64 + D) c.size) : Prop :=
  ∃ i ∈ c.program.wireSupport v, 64 ≤ i.val

def G_const {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧ ¬wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧ ¬wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    ¬wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def G_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin c.size) :=
  Finset.univ.filter (fun r =>
    wireUsesObs c (Cslib.Circuits.Wire.gate r) ∧ wireUsesGuess c (Cslib.Circuits.Wire.gate r))

def S_obs {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ ¬wireUsesGuess c (c.outputs k))

def S_guess {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    ¬wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def S_mix {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin 64) :=
  Finset.univ.filter (fun k =>
    wireUsesObs c (c.outputs k) ∧ wireUsesGuess c (c.outputs k))

def guessInIndices {D : ℕ} (c : Gf2Circuit (64 + D) 64) : Finset (Fin D) :=
  Finset.univ.filter (fun j : Fin D =>
    ∃ k : Fin 64, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))

def CircuitInverts (obs : u64 → u64) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) : Prop :=
  ∀ w : u64, ∃ g : Fin rs.prod,
    BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) g)) = w
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
/-- Precomputed outputs `decorationSeed (seed64 r) 1 0` for `r = 0, ..., 63`. -/
def obsTable : Vector u64 64 := #v[
  0xa2ca487ccbc22d70#64, 0x1a7acb25988f2031#64, 0xb9029ab86e03caf2#64, 0x3244ef938e0877d3#64,
  0xc5cab0f7b09e01d4#64, 0x052afa155a9af4f5#64, 0x79d66ac581442e36#64, 0xa110cf8a48606d57#64,
  0xbf748c1d9d462418#64, 0xca0a42aec704fc59#64, 0x8994ffb9af7b0eba#64, 0x00bcd488fa6b57fb#64,
  0x25fc2626027a909c#64, 0xa36390267e3beb9d#64, 0x975a92b0e69352de#64, 0x0bea66823d9c3b3f#64,
  0x96e84b78196c64c0#64, 0xb5bec11394ff9481#64, 0x289ceb2a341c32e2#64, 0xd076f252aa2f85c3#64,
  0xae2311d03951de44#64, 0x3b49a917c14c5ba5#64, 0xe90c493ea4a9fd66#64, 0x70878e87e04318e7#64,
  0x4d3fd27ec46dce28#64, 0x74b024dabf7eabc9#64, 0xb73500673334a50a#64, 0xb95b8146f0cc65ab#64,
  0x00eab765dd80382c#64, 0x301cebeedf8227ed#64, 0xf508a539c55f294e#64, 0x6ea258fc642f320f#64,
  0x86924210c0dd642f#64, 0x8c9284be7f0acd2e#64, 0x49a55a7fb6eba0cd#64, 0x2ba9aa3029145aac#64,
  0xe323dfc57a9ea0ab#64, 0x5f818c9dee3751aa#64, 0x3f713cb54cdcf6e9#64, 0xa010fd05b1a56d68#64,
  0xf38cd2dff28514a7#64, 0x6ed932c772c2fb06#64, 0xfcadfce9182ca485#64, 0xba0e2323dcc303c4#64,
  0xd72eb50f1fa38863#64, 0xff6086f6d2e905a2#64, 0x898bdf8de690c421#64, 0x305835ca6d2c28e0#64,
  0x01dbff45dcd1f9bf#64, 0x5b44a05d31e2b7de#64, 0xf5123e072805fc9d#64, 0x2c655e2e3c28349c#64,
  0xa6e1461095b0d45b#64, 0xbe4484f5c0fc6e1a#64, 0xf6b6dd4c13fd1a39#64, 0xcde1cefdae4a8578#64,
  0x1e1a8dafb8977ef7#64, 0x2eb000002d374416#64, 0x35e9d0ad6b5bdab5#64, 0x23103565f5a92714#64,
  0x42446519561e32b3#64, 0x6ca8df1657505cd2#64, 0xd13e3270def7b5f1#64, 0xff8ff0aedf20a330#64
]

/-- Explicit 64×64 GF(2) inverse rows for pivot columns `[0..61, 63, 64]` of `[obsTable, 1, v_hi]`. -/
def dualRows : Vector u64 64 := #v[
  0x1e660dc4a1f290b2#64, 0x8618758e9640ee6b#64, 0x0623d29f715ca1ed#64, 0x535bbfd09ca675cf#64,
  0x5a73723c9f2adf40#64, 0xad394cda9b6d6c19#64, 0xa0e0b9b700b38a22#64, 0xbeef185191f6f12b#64,
  0x3699f989d1107385#64, 0xa9b0ec107e8daf5e#64, 0xa0e9b72ddd7140d7#64, 0xd7f602356ebb641a#64,
  0x8b2432d61f80f57b#64, 0x1e42fa632118a969#64, 0xd636d872ae2fd065#64, 0x4af34d917cb77480#64,
  0x3aea72306906cb21#64, 0xa109a9e0d72007dd#64, 0x6ecdcddc8172226c#64, 0x30a6d363fafba6f0#64,
  0xbbc2aa9f2d5c8536#64, 0x678714c2d317fc5b#64, 0x30143b1b2c6fa2a7#64, 0x8e9a4f4dbd86ff53#64,
  0xdfda231b5ff440fd#64, 0x0ed99105b36ac987#64, 0xaa2b9ebec029c565#64, 0x57574b4df13dacc3#64,
  0x33d2f21fe74d2f4a#64, 0x972e8b94293648c2#64, 0xf1226f67530d49a5#64, 0x307dd03b9d20f984#64,
  0xc3730ae2176325b4#64, 0x61069052d6148d83#64, 0x90c92ae3cce72f0d#64, 0x220c7706c57df018#64,
  0x45336233846e30a8#64, 0xb232519ad1d08f06#64, 0x0bcea1b0104952d0#64, 0x3d08c1191a1c6e75#64,
  0xd783f70324c77000#64, 0x545785f93f9ef1c7#64, 0x6723834faffc93b7#64, 0x484eba83d4c557d3#64,
  0x19d9f2a0ad3c0974#64, 0x47ba381a7a9dfddd#64, 0x994810d3d274d9a1#64, 0x2c431ad10cabfb1f#64,
  0x38b51a449c94a26e#64, 0x7cd56e9fa2c560de#64, 0x37e577031a5dc9eb#64, 0xffaa163a3f262299#64,
  0x6a84cd95646f6458#64, 0x931b95ae017e66e8#64, 0xedf9dc8262781ccd#64, 0x436bc455b6fa65e1#64,
  0x1a47075733c38a35#64, 0xe9aa065258780a0e#64, 0xaa1f3e37dc45231e#64, 0xd00810c34c41eb63#64,
  0xff2168bd136fd586#64, 0x3d3ac04d67290d48#64, 0x109472011f82d6a4#64, 0x26071bdaf11f5e7a#64
]

/-- Dual-basis coordinates of non-pivot column 62 (popcount 28; total nullspace weight 29). -/
def u62Cert : u64 := 0x213b40f2cde1868a#64

/-- Dual-basis coordinates of non-pivot column 65 (popcount 36; total weight 37). -/
def u65Cert : u64 := 0xfdfbb20107d94f3c#64

/-- The column `v_hi` of the test matrix: bit `r` is set exactly when `32 ≤ r`. -/
def obsVHi : u64 := 0xffffffff00000000#64

/-- What the dual row `dualRows[j]` extracts from the 64 table columns: the unit vector of the
pivot column `j` (for `j < 62`), of column `63` (for `j = 62`), and nothing for `j = 63`, whose
pivot is the all-ones column. -/
def obsDualPiv (j : Fin 64) : u64 :=
  if j.val < 62 then BitVec.twoPow 64 j.val
  else if j.val = 62 then BitVec.twoPow 64 63 else 0#64

/-- XOR of the table rows `obsTable[r]` selected by the bits of `d`, over `r < k`. -/
def obsRowComb (d : u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => obsRowComb d k ^^^
      (if h : k < 64 then (if d.getLsbD k then obsTable[k] else 0#64) else 0#64)
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem decorationSeed_empirical_props : DecObsProps (decorationObs 1 0) :=
by
  -- The 64 concrete evaluations: the only place `decorationSeed` is computed.
  have hTab : ∀ r : Fin 64, decorationObs 1 0 (seed64 r) = obsTable[r] := by
    set_option maxRecDepth 100000 in decide +kernel
  have hs_lo : ∀ r : Fin 64, r.val < 32 → BitVec.ofNat 64 r.val = seed64 r := by
    intro r hr
    simp [seed64, hr]
  have hs_hi : ∀ r : Fin 64, 32 ≤ r.val →
      BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32) = seed64 r := by
    intro r hr
    simp [seed64, show ¬ r.val < 32 by omega]
  /- Low bits: by `decorationSeed_xor_mask_setWidth` at `k = 0`, the low five bits of
  `decorationSeed w 1 0 ^^^ 16` are those of `w`. -/
  have hlow5 : ∀ (w : u64) (j : ℕ), j < 5 →
      ((decorationObs 1 0 w).getLsbD j ^^ (16#64 : u64).getLsbD j) = w.getLsbD j := by
    intro w j hj
    have h := decorationSeed_xor_mask_setWidth w 1 0 (k := 0) (Nat.one_dvd _) (Nat.one_dvd _)
    have hm : (16 * 1 + 16 * 0 : u64) = 16#64 := by decide
    rw [hm] at h
    have hb := congrArg (fun v => v.getLsbD j) h
    have hj5 : j < 0 + 5 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hj5, decide_true,
      Bool.true_and] at hb
    exact hb
  have h16 : ∀ j : Fin 5, (16#64 : u64).getLsbD j.val = decide (j.val = 4) := by decide
  /- Finite facts about the table. -/
  have T1 : ∀ i : Fin 64, ∃ r : Fin 64, r.val < 16 ∧ (obsTable[r]).getLsbD i.val = true := by
    set_option maxRecDepth 100000 in decide +kernel
  have T2 : ∀ i : Fin 64, ∃ r : Fin 64, 32 ≤ r.val ∧ r.val < 48 ∧
      (obsTable[r]).getLsbD i.val = false := by
    set_option maxRecDepth 100000 in decide +kernel
  have T3 : ∀ i : Fin 64, ∃ r : Fin 64, 16 ≤ r.val ∧ r.val < 32 ∧
      (obsTable[r]).getLsbD i.val = false := by
    set_option maxRecDepth 100000 in decide +kernel
  have T4 : ∀ i : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
      (obsTable[r]).getLsbD i.val ≠ (seed64 r).getLsbD 4 := by
    set_option maxRecDepth 100000 in decide +kernel
  have P1 : ∀ l i : Fin 64, ∃ r : Fin 64,
      ((obsTable[r]).getLsbD l.val ^^ decide (32 ≤ r.val)) = true ∧
        (obsTable[r]).getLsbD i.val = false := by
    set_option maxRecDepth 100000 in decide +kernel
  have P2 : ∀ l i : Fin 64, ∃ r : Fin 64,
      ((obsTable[r]).getLsbD l.val ^^ (seed64 r).getLsbD 4) = true ∧
        (obsTable[r]).getLsbD i.val = false := by
    set_option maxRecDepth 100000 in decide +kernel
  have P3 : ∀ i j : Fin 64, ∃ r : Fin 64, r.val < 32 ∧
      (obsTable[r]).getLsbD i.val = true ∧ (obsTable[r]).getLsbD j.val = true := by
    set_option maxRecDepth 100000 in decide +kernel
  /- GF(2) inner-product helpers, each by induction on the number of summed coordinates. -/
  have dot_zero : ∀ (k : ℕ) (m : u64), gf2DotAux k m 0#64 = false := by
    intro k m
    induction k with
    | zero => rfl
    | succ k ih => simp [gf2DotAux, ih]
  have dot_xor : ∀ (k : ℕ) (m a b : u64),
      gf2DotAux k m (a ^^^ b) = (gf2DotAux k m a ^^ gf2DotAux k m b) := by
    intro k m a b
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [gf2DotAux, ih, BitVec.getLsbD_xor]
      generalize gf2DotAux k m a = x
      generalize gf2DotAux k m b = y
      generalize m.getLsbD k = p
      generalize a.getLsbD k = q
      generalize b.getLsbD k = s
      revert x y p q s
      decide
  have dot_ite : ∀ (k : ℕ) (m a : u64) (b : Bool),
      gf2DotAux k m (if b then a else 0#64) = (b && gf2DotAux k m a) := by
    intro k m a b
    cases b <;> simp [dot_zero]
  have dot_two : ∀ (m : u64) (i k : ℕ), i < 64 →
      gf2DotAux k m (BitVec.twoPow 64 i) = (decide (i < k) && m.getLsbD i) := by
    intro m i k hi
    induction k with
    | zero => simp [gf2DotAux]
    | succ k ih =>
      simp only [gf2DotAux, ih, BitVec.getLsbD_twoPow, hi, decide_true, Bool.true_and]
      rcases Nat.lt_trichotomy i k with h | h | h
      · simp [h, show i < k + 1 by omega, show i ≠ k by omega]
      · subst h; simp
      · simp [show ¬ i < k by omega, show ¬ i < k + 1 by omega, show i ≠ k by omega]
  have hvhi : ∀ k : Fin 64, obsVHi.getLsbD k.val = decide (32 ≤ k.val) := by decide
  /- Dual-basis certificate, checked by the kernel. -/
  have C1 : ∀ j : Fin 64, obsRowComb dualRows[j] 64 =
      obsDualPiv j ^^^ (if u62Cert.getLsbD j.val then BitVec.twoPow 64 62 else 0#64) := by
    set_option maxRecDepth 100000 in decide +kernel
  have C2 : ∀ j : Fin 64, gf2DotAux 64 dualRows[j] (BitVec.allOnes 64) = decide (j.val = 63) := by
    set_option maxRecDepth 100000 in decide +kernel
  have C3 : ∀ j : Fin 64, gf2DotAux 64 dualRows[j] obsVHi = u65Cert.getLsbD j.val := by
    set_option maxRecDepth 100000 in decide +kernel
  have hp62 : obsDualPiv 62 = BitVec.twoPow 64 63 := by decide
  have hp63 : obsDualPiv 63 = 0#64 := by decide
  /- The one step of the sum swap: adding row `k` (weighted by `D`) keeps the sum zero,
  because the added term is `D * (E ^^ c1 ^^ chi * h) = D * 0`. -/
  have taut : ∀ A B C D E c1 chi h : Bool,
      (A ^^ (c1 && B) ^^ (chi && C)) = false → (E ^^ c1 ^^ (chi && h)) = false →
      ((A ^^ (D && E)) ^^ (c1 && (B ^^ (D && true))) ^^ (chi && (C ^^ (D && h)))) = false := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- low_lt4
    intro w j hj
    have h := hlow5 w j (by omega)
    have hb := h16 ⟨j, by omega⟩
    simp only [show j ≠ 4 by omega, decide_false] at hb
    rw [hb, Bool.xor_false] at h
    exact h
  · -- low_eq4
    intro w
    have h := hlow5 w 4 (by omega)
    have hb := h16 ⟨4, by omega⟩
    simp only [decide_true] at hb
    rw [hb, Bool.xor_true] at h
    rw [← h, Bool.not_not]
  · -- lin_indep
    intro mask c1 chi hcard h
    have hrow : ∀ r : Fin 64,
        (gf2DotAux 64 mask obsTable[r] ^^ c1 ^^ (chi && decide (32 ≤ r.val))) = false := by
      intro r
      have := h r
      rw [hTab r] at this
      exact this
    /- Sum swap: XOR-ing the row equations selected by `d` (rows `r < k`). -/
    have swap : ∀ (d : u64) (k : ℕ), k ≤ 64 →
        (gf2DotAux 64 mask (obsRowComb d k) ^^ (c1 && gf2DotAux k d (BitVec.allOnes 64)) ^^
          (chi && gf2DotAux k d obsVHi)) = false := by
      intro d k hk
      induction k with
      | zero => simp [obsRowComb, gf2DotAux]
      | succ k ih =>
        have hk' : k < 64 := by omega
        have e1 : obsRowComb d (k + 1) =
            obsRowComb d k ^^^ (if d.getLsbD k then obsTable[k] else 0#64) := by
          simp only [obsRowComb, hk', ↓reduceDIte]
        have e2 : gf2DotAux (k + 1) d (BitVec.allOnes 64) =
            (gf2DotAux k d (BitVec.allOnes 64) ^^ (d.getLsbD k && true)) := by
          show (gf2DotAux k d (BitVec.allOnes 64) ^^
              (d.getLsbD k && (BitVec.allOnes 64).getLsbD k)) = _
          rw [BitVec.getLsbD_allOnes]
          simp [hk']
        have e3 : gf2DotAux (k + 1) d obsVHi =
            (gf2DotAux k d obsVHi ^^ (d.getLsbD k && decide (32 ≤ k))) := by
          show (gf2DotAux k d obsVHi ^^ (d.getLsbD k && obsVHi.getLsbD k)) = _
          rw [hvhi ⟨k, hk'⟩]
        rw [e1, e2, e3, dot_xor, dot_ite]
        exact taut _ _ _ _ _ _ _ _ (ih (by omega)) (hrow ⟨k, hk'⟩)
    /- Key equations from the certificate. -/
    have key : ∀ j : Fin 64,
        ((gf2DotAux 64 mask (obsDualPiv j) ^^ (u62Cert.getLsbD j.val && mask.getLsbD 62)) ^^
          (c1 && decide (j.val = 63)) ^^ (chi && u65Cert.getLsbD j.val)) = false := by
      intro j
      have hs := swap dualRows[j] 64 le_rfl
      rw [C1 j, C2 j, C3 j, dot_xor, dot_ite, dot_two mask 62 64 (by omega)] at hs
      simpa using hs
    have hlow : ∀ t : Fin 64, t.val < 62 → mask.getLsbD t.val =
        ((u62Cert.getLsbD t.val && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD t.val)) := by
      intro t ht
      have hk := key t
      simp only [obsDualPiv, ht, ↓reduceIte, dot_two mask t.val 64 (by omega), t.isLt,
        decide_true, Bool.true_and, show t.val ≠ 63 by omega, decide_false, Bool.and_false,
        Bool.xor_false] at hk
      generalize mask.getLsbD t.val = x at hk ⊢
      generalize (u62Cert.getLsbD t.val && mask.getLsbD 62) = y at hk ⊢
      generalize (chi && u65Cert.getLsbD t.val) = z at hk ⊢
      revert x y z
      decide
    have h63 : mask.getLsbD 63 =
        ((u62Cert.getLsbD 62 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 62)) := by
      have hk := key 62
      rw [hp62, dot_two mask 63 64 (by omega)] at hk
      revert hk
      generalize mask.getLsbD 63 = x
      generalize mask.getLsbD 62 = y
      cases chi <;> cases c1 <;> cases x <;> cases y <;> decide
    have hc1 : c1 = ((u62Cert.getLsbD 63 && mask.getLsbD 62) ^^ (chi && u65Cert.getLsbD 63)) := by
      have hk := key 63
      rw [hp63, dot_zero] at hk
      revert hk
      generalize mask.getLsbD 62 = y
      cases chi <;> cases c1 <;> cases y <;> decide
    /- Weight bound: agreeing with a vector of weight ≥ 7 below bit 62 forces weight ≥ 7. -/
    have hweight : ∀ V : u64,
        7 ≤ (Finset.univ.filter (fun t : Fin 64 => t.val < 62 ∧ V.getLsbD t.val = true)).card →
        (∀ t : Fin 64, t.val < 62 → mask.getLsbD t.val = V.getLsbD t.val) →
        7 ≤ (Finset.univ.filter (fun i : Fin 64 => mask.getLsbD i.val = true)).card := by
      intro V hV hm
      refine le_trans hV (Finset.card_le_card ?_)
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [hm t ht.1]
      exact ht.2
    cases h62 : mask.getLsbD 62 <;> cases chi
    · -- the only solution with free coordinates zero is the trivial one
      refine ⟨?_, ?_, rfl⟩
      · apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [show (0 : u64) = 0#64 from rfl, BitVec.getLsbD_zero]
        by_cases hi62 : i < 62
        · rw [hlow ⟨i, hi⟩ hi62, h62]
          simp
        · rcases (show i = 62 ∨ i = 63 by omega) with rfl | rfl
          · exact h62
          · rw [h63, h62]
            simp
      · rw [hc1, h62]
        simp
    · exfalso
      have h7 := hweight u65Cert (by decide +kernel) (fun t ht => by
        rw [hlow t ht, h62]; simp)
      simp only [Bool.toNat_true] at hcard
      omega
    · exfalso
      have h7 := hweight u62Cert (by decide +kernel) (fun t ht => by
        rw [hlow t ht, h62]; simp)
      simp only [Bool.toNat_false] at hcard
      omega
    · exfalso
      have h7 := hweight (u62Cert ^^^ u65Cert) (by decide +kernel) (fun t ht => by
        rw [hlow t ht, h62, BitVec.getLsbD_xor]; simp)
      simp only [Bool.toNat_true] at hcard
      omega
  · -- not_zero_B0_16
    intro i
    obtain ⟨r, hr, hb⟩ := T1 i
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val = true
    rw [hs_lo r (by omega), hTab]
    exact hb
  · -- not_one_B1_16
    intro i
    obtain ⟨r, h1, h2, hb⟩ := T2 i
    refine ⟨⟨r.val - 32, by omega⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 (r.val - 32))).getLsbD i.val
      = false
    rw [hs_hi r h1, hTab]
    exact hb
  · -- not_one_B0_hi16
    intro i
    obtain ⟨r, h1, h2, hb⟩ := T3 i
    refine ⟨⟨r.val - 16, by omega⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 (16 + (r.val - 16)))).getLsbD i.val = false
    rw [show 16 + (r.val - 16) = r.val by omega, hs_lo r h2, hTab]
    exact hb
  · -- ne_w4_B0
    intro i
    obtain ⟨r, hr, hb⟩ := T4 i
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val ≠
      (BitVec.ofNat 64 r.val).getLsbD 4
    rw [hs_lo r hr, hTab]
    exact hb
  · -- pair_not_imp_hi
    intro l i
    simp only [hTab]
    exact P1 l i
  · -- pair_not_imp_w4
    intro l i
    simp only [hTab]
    exact P2 l i
  · -- pair_and_not_zero_B0
    intro i j
    obtain ⟨r, hr, h1, h2⟩ := P3 i j
    refine ⟨⟨r.val, hr⟩, ?_⟩
    show (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD i.val = true ∧
      (decorationObs 1 0 (BitVec.ofNat 64 r.val)).getLsbD j.val = true
    rw [hs_lo r hr, hTab]
    exact ⟨h1, h2⟩
-- [END_PROOF]