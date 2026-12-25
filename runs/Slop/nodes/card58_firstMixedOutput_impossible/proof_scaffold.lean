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


def u62Cert : u64 := 0x213b40f2cde1868a#64


def u65Cert : u64 := 0xfdfbb20107d94f3c#64


def obsVHi : u64 := 0xffffffff00000000#64


def obsDualPiv (j : Fin 64) : u64 :=
  if j.val < 62 then BitVec.twoPow 64 j.val
  else if j.val = 62 then BitVec.twoPow 64 63 else 0#64


def obsRowComb (d : u64) : ℕ → u64
  | 0 => 0#64
  | k + 1 => obsRowComb d k ^^^
      (if h : k < 64 then (if d.getLsbD k then obsTable[k] else 0#64) else 0#64)
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
-- Add any new helper definitions or lemmas here (no notation, attributes, 'open', or 'variable').
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
theorem card57_gf2_gate_cases {n g : ℕ} (p : Cslib.Circuits.Program gf2Sig n g) (r : Fin g) :
    (p.wireSupport (Cslib.Circuits.Wire.gate r) = ∅ ∧
      ∃ b : Bool, ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) = b) ∨
    ∃ (isXor : Bool) (v v' : Cslib.Circuits.Wire n g),
      (∀ k : Fin g, v = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      (∀ k : Fin g, v' = Cslib.Circuits.Wire.gate k → k.val < r.val) ∧
      p.wireSupport (Cslib.Circuits.Wire.gate r) = p.wireSupport v ∪ p.wireSupport v' ∧
      ∀ x : Fin n → Bool, p.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
        (if isXor then (p.trace gf2Interp x v ^^ p.trace gf2Interp x v')
         else (p.trace gf2Interp x v && p.trace gf2Interp x v')) := sorry

theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val) := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card58_firstMixedOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hcount : (S_obs c).card + (S_mix c).card = 6)
    (hobsSub : S_obs c ⊆ ({0, 1, 2, 3} : Finset (Fin 64)))
    (hsum3 : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card ≤ 3)
    (hGguess : (G_guess c).card = 0) (hGmix2 : 2 ≤ (G_mix c).card)
    (hmixle : (S_mix c).card ≤ (G_mix c).card)
    (r₀ : Fin c.size) (hr₀ : r₀ ∈ G_mix c) (hmin : ∀ r ∈ G_mix c, r₀ ≤ r)
    (a : Fin 64) (ha : c.outputs a = .gate r₀) : False :=
by
  classical
  ------------------------------------------------------------------
  -- Bit facts about the probe words `ofNat r` and `seed64 r`.
  ------------------------------------------------------------------
  -- (BF1/BF3) a small number has no bit at or above `e`
  have bf_hi : ∀ (n k e : ℕ), n < 2 ^ e → e ≤ k → (BitVec.ofNat 64 n).getLsbD k = false := by
    intro n k e hn hk
    rw [BitVec.getLsbD_ofNat,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hk))]
    simp
  -- (SF1) every bit `k ≥ 5` of `seed64 r` records whether `r` is in the upper half
  have sf1 : ∀ (r : Fin 64) (k : ℕ), 5 ≤ k → k < 64 →
      (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
    intro r k hk5 hk
    unfold seed64
    split_ifs with h
    · rw [bf_hi r.val k 5 (by norm_num; omega) hk5]
      simp; omega
    · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes,
        bf_hi (r.val - 32) k 5 (by norm_num; omega) hk5]
      simp [hk]; omega
  -- (BF4) `16 + r` has bit 4 set when `r < 16`
  have bf4 : ∀ r : ℕ, r < 16 → (BitVec.ofNat 64 (16 + r)).getLsbD 4 = true := by
    intro r hr
    rw [BitVec.getLsbD_ofNat]
    have h := Nat.testBit_two_pow_add_eq r 4
    have h2 : r.testBit 4 = false := Nat.testBit_lt_two_pow (by norm_num; omega)
    rw [h2] at h
    have h3 : (16 + r).testBit 4 = true := by simpa using h
    simp [h3]
  ------------------------------------------------------------------
  -- (s6) An obs bit is never `w_a ^^ w_m` when one of `a, m` is at least 4.
  ------------------------------------------------------------------
  have obs_xor_rel : ∀ (i a m : Fin 64), (4 ≤ a.val ∨ 4 ≤ m.val) →
      ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    -- the case `l < 4 ≤ h`: bit `l` of `w` is the obs bit `l`, so a pair field applies
    have hlowhi : ∀ (i l h : Fin 64), l.val < 4 → 4 ≤ h.val →
        ¬ ∀ w : u64, (obs w).getLsbD i.val = (w.getLsbD l.val ^^ w.getLsbD h.val) := by
      intro i l h hl hh H
      by_cases h4 : h.val = 4
      · obtain ⟨r, hr1, hr2⟩ := hobs.pair_not_imp_w4 l i
        have := H (seed64 r)
        rw [hr2, ← hobs.low_lt4 _ _ hl, h4, hr1] at this
        exact Bool.false_ne_true this
      · obtain ⟨r, hr1, hr2⟩ := hobs.pair_not_imp_hi l i
        have := H (seed64 r)
        rw [hr2, ← hobs.low_lt4 _ _ hl, sf1 r h.val (by omega) h.isLt, hr1] at this
        exact Bool.false_ne_true this
    intro i a m hpos H
    by_cases ha : 4 ≤ a.val
    · by_cases hm : 4 ≤ m.val
      · -- both high: on `ofNat r` with `r < 16` the right side vanishes but the obs bit does not
        obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
        have := H (BitVec.ofNat 64 r.val)
        rw [hr, bf_hi r.val a.val 4 (lt_of_lt_of_le r.isLt (by norm_num)) ha,
          bf_hi r.val m.val 4 (lt_of_lt_of_le r.isLt (by norm_num)) hm] at this
        exact Bool.noConfusion this
      · exact hlowhi i m a (by omega) ha (fun w => by rw [H w, Bool.xor_comm])
    · exact hlowhi i a m (by omega) (by omega) H
  ------------------------------------------------------------------
  -- (s8) The AND of two obs bits is never `w_a ^^ w_m` for distinct `a, m ≥ 4`.
  ------------------------------------------------------------------
  have obs_and_rel : ∀ (i j a m : Fin 64), a ≠ m → 4 ≤ a.val → 4 ≤ m.val →
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
        (w.getLsbD a.val ^^ w.getLsbD m.val) := by
    -- the case `a = 4 < 5 ≤ h`: on `ofNat (16 + r)` the right side is `true`, the left `false`
    have h4hi : ∀ (i j h : Fin 64), 5 ≤ h.val →
        ¬ ∀ w : u64, ((obs w).getLsbD i.val && (obs w).getLsbD j.val) =
          (w.getLsbD 4 ^^ w.getLsbD h.val) := by
      intro i j h hh H
      obtain ⟨r, hr⟩ := hobs.not_one_B0_hi16 i
      have := H (BitVec.ofNat 64 (16 + r.val))
      rw [hr, bf4 r.val r.isLt, bf_hi (16 + r.val) h.val 5 (by norm_num; omega) hh] at this
      exact Bool.noConfusion this
    intro i j a m ham ha hm H
    by_cases ha5 : 5 ≤ a.val
    · by_cases hm5 : 5 ≤ m.val
      · -- both at least 5: on `ofNat r` with `r < 32` the right side vanishes, the left is `true`
        obtain ⟨r, hr1, hr2⟩ := hobs.pair_and_not_zero_B0 i j
        have := H (BitVec.ofNat 64 r.val)
        rw [hr1, hr2, bf_hi r.val a.val 5 (lt_of_lt_of_le r.isLt (by norm_num)) ha5,
          bf_hi r.val m.val 5 (lt_of_lt_of_le r.isLt (by norm_num)) hm5] at this
        exact Bool.noConfusion this
      · have hm4 : m.val = 4 := by omega
        exact h4hi i j a ha5 (fun w => by rw [H w, Bool.xor_comm, hm4])
    · have ha4 : a.val = 4 := by omega
      have hm5 : 5 ≤ m.val := by
        have : a.val ≠ m.val := fun h => ham (Fin.ext h)
        omega
      exact h4hi i j m hm5 (fun w => by rw [H w, ha4])
  ------------------------------------------------------------------
  -- (s3) On the inversion witness, output `k` evaluates to `w_k`, obs input `i` to `o_i(w)`.
  ------------------------------------------------------------------
  have witness_bits : ∀ w : u64, ∃ x : Fin (64 + digitWidth rs) → Bool,
      (∀ k : Fin 64, c.program.trace gf2Interp x (c.outputs k) = w.getLsbD k.val) ∧
      (∀ i : Fin 64, x (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val) := by
    intro w
    obtain ⟨g, hg⟩ := hinv w
    refine ⟨inputWires rs (obs w) g, ?_, ?_⟩
    · intro k
      have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) hg
      simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
      simpa [Cslib.Circuits.Circuit.eval, Function.comp_apply] using hbit
    · intro i
      rw [inputWires_castAdd]
      rfl
  ------------------------------------------------------------------
  -- (s2) With no guess-only gate, every guess input is the wire of a guess-only output.
  ------------------------------------------------------------------
  have hGg0 : G_guess c = ∅ := Finset.card_eq_zero.mp hGguess
  have guess_cover : ∀ j : Fin (digitWidth rs), ∃ m ∈ S_guess c,
      c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
    -- each guess-only output is a guess input wire (a gate would lie in `G_guess = ∅`)
    have hSin : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
        c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
      intro k hk
      have hmem := (Finset.mem_filter.mp hk).2
      cases hok : c.outputs k with
      | gate r =>
        exfalso
        have hr : r ∈ G_guess c := by
          rw [G_guess, Finset.mem_filter]
          rw [hok] at hmem
          exact ⟨Finset.mem_univ r, hmem⟩
        rw [hGg0] at hr
        exact Finset.notMem_empty r hr
      | input idx =>
        obtain ⟨i, hi, hge⟩ := hmem.2
        rw [hok, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi
        subst hi
        refine ⟨⟨i.val - 64, by omega⟩, ?_⟩
        congr 1
        apply Fin.ext
        simp [Fin.natAdd]
        omega
    -- injective outputs give `digitWidth rs` distinct guess inputs among `digitWidth rs` slots
    intro j
    obtain ⟨m, hm, hj⟩ := Finset.surj_on_of_inj_on_of_card_le (t := Finset.univ)
      (fun k hk => (hSin k hk).choose) (fun _ _ => Finset.mem_univ _)
      (fun k₁ k₂ hk₁ hk₂ heq => hinj (by
        rw [(hSin k₁ hk₁).choose_spec, (hSin k₂ hk₂).choose_spec, heq]))
      (by rw [Finset.card_univ, Fintype.card_fin, hguessD]) j (Finset.mem_univ j)
    refine ⟨m, hm, ?_⟩
    rw [(hSin m hm).choose_spec, ← hj]
  ------------------------------------------------------------------
  -- (F1) no gate below `r₀` reads a guess input
  ------------------------------------------------------------------
  have hprev : ∀ k : Fin c.size, k < r₀ → ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate k) := by
    intro k hk hg
    by_cases ho : wireUsesObs c (Cslib.Circuits.Wire.gate k)
    · have hkm : k ∈ G_mix c := by
        rw [G_mix, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ho, hg⟩
      exact absurd (hmin k hkm) (not_le.mpr hk)
    · have hkg : k ∈ G_guess c := by
        rw [G_guess, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ho, hg⟩
      rw [hGg0] at hkg
      exact Finset.notMem_empty _ hkg
  have hr₀' := (Finset.mem_filter.mp hr₀).2
  ------------------------------------------------------------------
  -- (s4) `r₀ = u_j op Y` with `Y` an obs input or an earlier obs-only gate
  ------------------------------------------------------------------
  have hshape : ∃ (isXor : Bool) (j : Fin (digitWidth rs))
      (Y : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
      ((∃ i : Fin 64, Y = Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) ∨
        ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = Cslib.Circuits.Wire.gate r') ∧
      ∀ x : Fin (64 + digitWidth rs) → Bool,
        c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r₀) =
          (if isXor then (x (Fin.natAdd 64 j) ^^ c.program.trace gf2Interp x Y)
           else (x (Fin.natAdd 64 j) && c.program.trace gf2Interp x Y)) := by
    rcases card57_gf2_gate_cases c.program r₀ with ⟨hemp, -⟩ |
        ⟨isXor, v, v', hv, hv', hsupp, htr⟩
    · obtain ⟨i, hi, -⟩ := hr₀'.1
      rw [hemp] at hi
      exact absurd hi (Finset.notMem_empty _)
    -- the argument for an ordered pair `(u, u')` with the guess index in `supp u`
    have key : ∀ (u u' : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
        (∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k.val < r₀.val) →
        (∀ k : Fin c.size, u' = Cslib.Circuits.Wire.gate k → k.val < r₀.val) →
        c.program.wireSupport (Cslib.Circuits.Wire.gate r₀) =
          c.program.wireSupport u ∪ c.program.wireSupport u' →
        (∀ x : Fin (64 + digitWidth rs) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r₀) =
            (if isXor then (c.program.trace gf2Interp x u ^^ c.program.trace gf2Interp x u')
             else (c.program.trace gf2Interp x u && c.program.trace gf2Interp x u'))) →
        (∃ idx ∈ c.program.wireSupport u, 64 ≤ idx.val) →
        ∃ (j : Fin (digitWidth rs)) (Y : Cslib.Circuits.Wire (64 + digitWidth rs) c.size),
          ((∃ i : Fin 64, Y = Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) ∨
            ∃ r' : Fin c.size, r' < r₀ ∧ r' ∈ G_obs c ∧ Y = Cslib.Circuits.Wire.gate r') ∧
          ∀ x : Fin (64 + digitWidth rs) → Bool,
            c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r₀) =
              (if isXor then (x (Fin.natAdd 64 j) ^^ c.program.trace gf2Interp x Y)
               else (x (Fin.natAdd 64 j) && c.program.trace gf2Interp x Y)) := by
      intro u u' hu hu' hsupp htr ⟨idx, hidx, hge⟩
      -- a wire below `r₀` carrying a guess index must be that guess input itself
      have hu_eq : u = Cslib.Circuits.Wire.input idx := by
        cases u with
        | input i =>
          rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hidx
          rw [hidx]
        | gate k => exact absurd ⟨idx, hidx, hge⟩ (hprev k (hu k rfl))
      subst hu_eq
      -- the obs index of `r₀` therefore sits in `supp u'`
      obtain ⟨i₀, hi₀, hlt⟩ := hr₀'.1
      rw [hsupp, Finset.mem_union] at hi₀
      have hi₀' : i₀ ∈ c.program.wireSupport u' := by
        rcases hi₀ with h | h
        · rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at h
          rw [h] at hlt
          omega
        · exact h
      have hidxeq : Fin.natAdd 64 (⟨idx.val - 64, by omega⟩ : Fin (digitWidth rs)) = idx :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      refine ⟨⟨idx.val - 64, by omega⟩, u', ?_, fun x => ?_⟩
      · cases u' with
        | input i₁ =>
          left
          rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi₀'
          subst hi₀'
          exact ⟨⟨i₀.val, hlt⟩, rfl⟩
        | gate k =>
          right
          refine ⟨k, hu' k rfl, ?_, rfl⟩
          rw [G_obs, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨i₀, hi₀', hlt⟩, hprev k (hu' k rfl)⟩
      · rw [htr x, Cslib.Circuits.Program.trace_input, hidxeq]
    obtain ⟨idx, hidx, hge⟩ := hr₀'.2
    rw [hsupp, Finset.mem_union] at hidx
    rcases hidx with h | h
    · obtain ⟨j, Y, hY, htrY⟩ := key v v' hv hv' hsupp htr ⟨idx, h, hge⟩
      exact ⟨isXor, j, Y, hY, htrY⟩
    · have htr' : ∀ x : Fin (64 + digitWidth rs) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r₀) =
            (if isXor then (c.program.trace gf2Interp x v' ^^ c.program.trace gf2Interp x v)
             else (c.program.trace gf2Interp x v' && c.program.trace gf2Interp x v)) := by
        intro x
        rw [htr x]
        cases isXor
        · exact Bool.and_comm _ _
        · exact Bool.xor_comm _ _
      obtain ⟨j, Y, hY, htrY⟩ :=
        key v' v hv' hv (by rw [hsupp, Finset.union_comm]) htr' ⟨idx, h, hge⟩
      exact ⟨isXor, j, Y, hY, htrY⟩
  ------------------------------------------------------------------
  -- (s9) Combination.
  ------------------------------------------------------------------
  -- (F2) shape of `r₀`, (F3) its guess input is a guess-only output `m`
  obtain ⟨isXor, j, Y, hY, htr⟩ := hshape
  obtain ⟨m, hmS, hm⟩ := guess_cover j
  -- (F4) class membership of `a` and `m`
  have haO : a ∉ S_obs c := by
    intro h
    rw [S_obs, Finset.mem_filter, ha] at h
    exact h.2.2 hr₀'.2
  have hmO : m ∉ S_obs c := by
    intro h
    rw [S_obs, Finset.mem_filter] at h
    rw [S_guess, Finset.mem_filter] at hmS
    exact hmS.2.1 h.2.1
  have ham : a ≠ m := by
    intro h
    rw [h, hm] at ha
    cases ha
  have hamv : a.val ≠ m.val := fun h => ham (Fin.ext h)
  -- (F5) main identity on the inversion witness: `w_a = w_m op T`
  have hmain : ∀ w : u64, ∃ x : Fin (64 + digitWidth rs) → Bool,
      (∀ i : Fin 64, x (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val) ∧
      w.getLsbD a.val = (if isXor then (w.getLsbD m.val ^^ c.program.trace gf2Interp x Y)
        else (w.getLsbD m.val && c.program.trace gf2Interp x Y)) := by
    intro w
    obtain ⟨x, hout, hin⟩ := witness_bits w
    refine ⟨x, hin, ?_⟩
    have h1 : x (Fin.natAdd 64 j) = w.getLsbD m.val := by
      rw [← hout m, hm, Cslib.Circuits.Program.trace_input]
    rw [← hout a, ha, htr x, h1]
  -- (F6) counting
  have hSobs3 : 3 ≤ (S_obs c).card := by omega
  have h4 : ({0, 1, 2, 3} : Finset (Fin 64)).card = 4 := by decide
  have hmem4 : ∀ k : Fin 64, k.val < 4 → k ∈ ({0, 1, 2, 3} : Finset (Fin 64)) := by
    decide
  cases isXor with
  | false =>
    -- `and` dies at `w = twoPow a`: left side `true`, right side `false && T`
    obtain ⟨x, -, h⟩ := hmain (BitVec.twoPow 64 a.val)
    simp [a.isLt] at h
    exact hamv h.1.symm
  | true =>
    rcases hY with ⟨i, rfl⟩ | ⟨r', hr'lt, hr'O, rfl⟩
    · -- `Y` is an obs input: `o_i = w_a ^^ w_m`, and `a, m` cannot both be low
      have hpos : 4 ≤ a.val ∨ 4 ≤ m.val := by
        by_contra hcon
        push Not at hcon
        have hsub : insert a (insert m (S_obs c)) ⊆ ({0, 1, 2, 3} : Finset (Fin 64)) := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hmem4 _ (by omega)
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hmem4 _ (by omega)
          exact hobsSub hk
        have haM : a ∉ insert m (S_obs c) := by
          rw [Finset.mem_insert, not_or]; exact ⟨ham, haO⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem haM, Finset.card_insert_of_notMem hmO, h4] at hcard
        omega
      apply obs_xor_rel i a m hpos
      intro w
      obtain ⟨x, hin, h⟩ := hmain w
      simp only [↓reduceIte, Cslib.Circuits.Program.trace_input, hin] at h
      rw [h, Bool.xor_comm (w.getLsbD m.val), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · -- `Y` is an obs-only gate `r'`: then `S_obs = {0,1,2,3}` and `r'` reads two obs inputs
      have hGo1 : 1 ≤ (G_obs c).card := Finset.card_pos.mpr ⟨r', hr'O⟩
      have hGo : (G_obs c).card = 1 := by omega
      have hGc : (G_const c).card = 0 := by omega
      have hSeq : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)) :=
        Finset.eq_of_subset_of_card_le hobsSub (by omega)
      have hlow : ∀ k : Fin 64, k ∉ S_obs c → 4 ≤ k.val := by
        intro k hk
        by_contra hlt
        apply hk
        rw [hSeq]
        exact hmem4 k (by omega)
      have ha4 := hlow a haO
      have hm4 := hlow m hmO
      have hGc0 : G_const c = ∅ := Finset.card_eq_zero.mp hGc
      -- nothing lies below `r'`: such a gate would be a second obs-only gate
      have hbot : ∀ k : Fin c.size, ¬ k < r' := by
        intro k hk
        have hng := hprev k (lt_trans hk hr'lt)
        have ho : wireUsesObs c (Cslib.Circuits.Wire.gate k) := by
          by_contra ho
          have hkc : k ∈ G_const c := by
            rw [G_const, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ho, hng⟩
          rw [hGc0] at hkc
          exact Finset.notMem_empty _ hkc
        have hkO : k ∈ G_obs c := by
          rw [G_obs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ho, hng⟩
        have hkr : k = r' := Finset.card_le_one.mp (le_of_eq hGo) k hkO r' hr'O
        rw [hkr] at hk
        exact lt_irrefl _ hk
      -- (s5) `r' = o_p op' o_q`
      have hr'' := (Finset.mem_filter.mp hr'O).2
      have hobsGate : ∃ (isXor : Bool) (p q : Fin 64), ∀ x : Fin (64 + digitWidth rs) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r') =
            (if isXor then (x (Fin.castAdd (digitWidth rs) p) ^^ x (Fin.castAdd (digitWidth rs) q))
             else (x (Fin.castAdd (digitWidth rs) p) && x (Fin.castAdd (digitWidth rs) q))) := by
        rcases card57_gf2_gate_cases c.program r' with ⟨hemp, -⟩ |
            ⟨isXor, v, v', hv, hv', hsupp, htr⟩
        · obtain ⟨i, hi, -⟩ := hr''.1
          rw [hemp] at hi
          exact absurd hi (Finset.notMem_empty _)
        -- each operand is an input wire (no gate below `r'`) and not a guess input
        have hin : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
            (∀ k : Fin c.size, u = Cslib.Circuits.Wire.gate k → k.val < r'.val) →
            c.program.wireSupport u ⊆ c.program.wireSupport (Cslib.Circuits.Wire.gate r') →
            ∃ p : Fin 64, ∀ x : Fin (64 + digitWidth rs) → Bool,
              c.program.trace gf2Interp x u = x (Fin.castAdd (digitWidth rs) p) := by
          intro u hu hsub
          cases u with
          | gate k => exact absurd (hu k rfl) (hbot k)
          | input idx =>
            have hidx : idx.val < 64 := by
              by_contra hge
              push Not at hge
              apply hr''.2
              refine ⟨idx, hsub ?_, hge⟩
              rw [Cslib.Circuits.Program.wireSupport_input]
              exact Finset.mem_singleton_self _
            refine ⟨⟨idx.val, hidx⟩, fun x => ?_⟩
            rw [Cslib.Circuits.Program.trace_input]
            rfl
        obtain ⟨p, hp⟩ := hin v hv (by rw [hsupp]; exact Finset.subset_union_left)
        obtain ⟨q, hq⟩ := hin v' hv' (by rw [hsupp]; exact Finset.subset_union_right)
        exact ⟨isXor, p, q, fun x => by rw [htr x, hp x, hq x]⟩
      obtain ⟨isXor', p, q, htr'⟩ := hobsGate
      cases isXor' with
      | true =>
        apply card57_obs_pair_highBits obs hobs p q a m ha4 hm4 ham
        intro w
        obtain ⟨x, hin, h⟩ := hmain w
        simp only [↓reduceIte, htr' x, hin] at h
        rw [h, Bool.xor_comm (w.getLsbD m.val), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      | false =>
        apply obs_and_rel p q a m ham ha4 hm4
        intro w
        obtain ⟨x, hin, h⟩ := hmain w
        simp only [↓reduceIte, Bool.false_eq_true, htr' x, hin] at h
        rw [h, Bool.xor_comm (w.getLsbD m.val), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
-- [END_PROOF]