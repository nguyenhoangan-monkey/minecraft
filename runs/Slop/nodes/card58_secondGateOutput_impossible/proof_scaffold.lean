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
theorem card58_secondGateOutput_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGguess : (G_guess c).card = 0)
    (r₀ r₁ : Fin c.size) (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1)
    (hr₀mix : r₀ ∈ G_mix c) (hr₁mix : r₁ ∈ G_mix c)
    (a : Fin 64) (ha : c.outputs a = .gate r₁) : False :=
by
  classical
  -- Fix one guess per word; every wire now has a semantic value as a function of `w`.
  choose g hg using hinv
  -- Output bit `k` of the circuit, fed `(obs w, g w)`, is `w_k`.
  have hbit : ∀ (w : u64) (k : Fin 64),
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) =
        w.getLsbD k.val := by
    intro w k
    have h := congrArg (fun bv : u64 => bv.getLsbD k.val) (hg w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at h
    exact h
  -- Values of the input wires.
  have hobsIn : ∀ (w : u64) (i : Fin 64),
      inputWires rs (obs w) (g w) (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val := by
    intro w i
    rw [inputWires_castAdd]
    rfl
  have hguessIn : ∀ (w : u64) (j : Fin (digitWidth rs)),
      inputWires rs (obs w) (g w) (Fin.natAdd 64 j) = digitBits rs (g w) j :=
    fun w j => inputWires_natAdd _ _ _ _
  have hsupp_in : ∀ ι : Fin (64 + digitWidth rs),
      c.program.wireSupport (Cslib.Circuits.Wire.input ι) = {ι} :=
    fun ι => Cslib.Circuits.Program.wireSupport_input _ _
  -- Every input index is an obs index or a guess index.
  have hsplit : ∀ ι : Fin (64 + digitWidth rs),
      (∃ i : Fin 64, ι = Fin.castAdd (digitWidth rs) i) ∨
        ∃ j : Fin (digitWidth rs), ι = Fin.natAdd 64 j := by
    intro ι
    by_cases h : ι.val < 64
    · exact Or.inl ⟨⟨ι.val, h⟩, Fin.ext (by simp)⟩
    · exact Or.inr ⟨⟨ι.val - 64, by omega⟩, Fin.ext (by simp; omega)⟩
  -- An output that uses a guess bit is not one of the obs-only outputs `0, 1, 2, 3`.
  have hhigh : ∀ k : Fin 64, wireUsesGuess c (c.outputs k) → 4 ≤ k.val := by
    intro k hk
    by_contra hlt
    have hmem : k ∈ S_obs c := by
      rw [hobsSet]
      have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
      rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
    exact (Finset.mem_filter.mp hmem).2.2 hk
  obtain ⟨hO₀, hG₀⟩ := (Finset.mem_filter.mp hr₀mix).2
  obtain ⟨hO₁, hG₁⟩ := (Finset.mem_filter.mp hr₁mix).2
  have ha4 : 4 ≤ a.val := hhigh a (by rw [ha]; exact hG₁)
  -- Gate 1 carries `w_a`.
  have hgv1 : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Cslib.Circuits.Wire.gate r₁) = w.getLsbD a.val := by
    intro w
    rw [← ha]
    exact hbit w a
  -- Since no gate is guess-only, every guess-only output is a guess input wire.
  have hSguess_input : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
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
      rw [Finset.card_eq_zero.mp hGguess] at hr
      exact Finset.notMem_empty r hr
    | input idx =>
      have hwg : wireUsesGuess c (Cslib.Circuits.Wire.input idx) := by
        rw [← hok]; exact hmem.2
      obtain ⟨i, hi, hge⟩ := hwg
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi
      subst hi
      refine ⟨⟨i.val - 64, by omega⟩, ?_⟩
      congr 1
      apply Fin.ext
      simp [Fin.natAdd]
      omega
  -- There are `digitWidth rs` such outputs, all distinct, so they read every guess input.
  have hcov : ∀ j : Fin (digitWidth rs), ∃ k ∈ S_guess c,
      c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
    intro j
    obtain ⟨k, hk, hjk⟩ := Finset.surj_on_of_inj_on_of_card_le
      (s := S_guess c) (t := (Finset.univ : Finset (Fin (digitWidth rs))))
      (fun k hk => (hSguess_input k hk).choose) (fun _ _ => Finset.mem_univ _)
      (fun k₁ k₂ hk₁ hk₂ heq => hinj (by
        rw [(hSguess_input k₁ hk₁).choose_spec, (hSguess_input k₂ hk₂).choose_spec, heq]))
      (by rw [Finset.card_univ, Fintype.card_fin, hguessD]) j (Finset.mem_univ j)
    exact ⟨k, hk, by rw [hjk]; exact (hSguess_input k hk).choose_spec⟩
  -- Hence every guess value is a high bit `w_m` with `m ≠ a`.
  have hU : ∀ j : Fin (digitWidth rs), ∃ m : Fin 64, 4 ≤ m.val ∧ m ≠ a ∧
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD m.val := by
    intro j
    obtain ⟨m, hm, hmo⟩ := hcov j
    refine ⟨m, hhigh m (Finset.mem_filter.mp hm).2.2, ?_, ?_⟩
    · rintro rfl
      rw [ha] at hmo
      cases hmo
    · intro w
      rw [← hbit w m, hmo, Cslib.Circuits.Program.trace_input, hguessIn]
  -- Bits of the two kinds of test words.
  have htw : ∀ k : Fin 64, (BitVec.twoPow 64 a.val).getLsbD k.val = decide (a.val = k.val) := by
    intro k
    simp [eq_comm]
  have htwa : (BitVec.twoPow 64 a.val).getLsbD a.val = true := by
    rw [htw a]; simp
  have hb0 : ∀ (r : Fin 16) (k : Fin 64), 4 ≤ k.val →
      (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
    intro r k hk
    have hlt : r.val < 2 ^ k.val :=
      calc r.val < 16 := r.isLt
        _ = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k.val := Nat.pow_le_pow_right (by norm_num) hk
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow hlt]
    simp
  have hUtw : ∀ j : Fin (digitWidth rs),
      digitBits rs (g (BitVec.twoPow 64 a.val)) j = false := by
    intro j
    obtain ⟨m, _, hma, hm⟩ := hU j
    rw [hm, htw m, decide_eq_false_iff_not]
    exact fun h => hma (Fin.ext h.symm)
  have hUb0 : ∀ (j : Fin (digitWidth rs)) (r : Fin 16),
      digitBits rs (g (BitVec.ofNat 64 r.val)) j = false := by
    intro j r
    obtain ⟨m, hm4, _, hm⟩ := hU j
    rw [hm]
    exact hb0 r m hm4
  -- The AND lemma: an obs bit AND anything is never a high bit (zero on `allOnes ^^^ ofNat r`).
  have hAnd : ∀ (i x : Fin 64), 4 ≤ x.val → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD x.val := by
    intro i x hx Y h
    obtain ⟨r, hr⟩ := hobs.not_one_B1_16 i
    have hlt : r.val < 2 ^ x.val :=
      calc r.val < 16 := r.isLt
        _ = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ x.val := Nat.pow_le_pow_right (by norm_num) hx
    have hw : (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val).getLsbD x.val = true := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat,
        Nat.testBit_lt_two_pow hlt]
      simp [x.isLt]
    have hspec := h (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r.val)
    rw [hr, hw, Bool.false_and] at hspec
    exact Bool.false_ne_true hspec
  have hPair := card57_obs_pair_highBits obs hobs
  -- Gate 0 reads two inputs, one obs and one guess.
  obtain ⟨isXor₀, i₀, j₀, hg0⟩ : ∃ (isXor₀ : Bool) (i₀ : Fin 64) (j₀ : Fin (digitWidth rs)),
      ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
          (Cslib.Circuits.Wire.gate r₀) =
        (if isXor₀ then ((obs w).getLsbD i₀.val ^^ digitBits rs (g w) j₀)
         else ((obs w).getLsbD i₀.val && digitBits rs (g w) j₀)) := by
    rcases card57_gf2_gate_cases c.program r₀ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hO₀
      rw [hemp] at ht
      simp at ht
    · obtain ⟨ι, rfl⟩ : ∃ ι, v = Cslib.Circuits.Wire.input ι := by
        cases v with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hvlt k rfl) (by omega)
      obtain ⟨ι', rfl⟩ : ∃ ι', v' = Cslib.Circuits.Wire.input ι' := by
        cases v' with
        | input ι => exact ⟨ι, rfl⟩
        | gate k => exact absurd (hv'lt k rfl) (by omega)
      simp only [wireUsesObs, wireUsesGuess, hsupp, hsupp_in] at hO₀ hG₀
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases hsplit ι' with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · -- two obs inputs: the gate uses no guess
        exfalso
        obtain ⟨t, ht, hge⟩ := hG₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hge <;> omega
      · exact ⟨isXor, i, j', fun w => by
          rw [htr]
          simp only [Cslib.Circuits.Program.trace_input, hobsIn, hguessIn]⟩
      · exact ⟨isXor, i', j, fun w => by
          rw [htr]
          simp only [Cslib.Circuits.Program.trace_input, hobsIn, hguessIn]
          cases isXor <;> simp [Bool.xor_comm, Bool.and_comm]⟩
      · -- two guess inputs: the gate uses no obs
        exfalso
        obtain ⟨t, ht, hlt⟩ := hO₀
        simp only [Finset.mem_union, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at hlt
  -- Gate 1: describe each argument as gate 0 (`none`), an obs wire, or a guess wire.
  let V : u64 → Option (Fin 64 ⊕ Fin (digitWidth rs)) → Bool := fun w e =>
    e.elim (c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Cslib.Circuits.Wire.gate r₀))
      (Sum.elim (fun i => (obs w).getLsbD i.val) (fun j => digitBits rs (g w) j))
  have hVo : ∀ (w : u64) (i : Fin 64), V w (some (Sum.inl i)) = (obs w).getLsbD i.val :=
    fun _ _ => rfl
  have hVg : ∀ (w : u64) (j : Fin (digitWidth rs)),
      V w (some (Sum.inr j)) = digitBits rs (g w) j := fun _ _ => rfl
  -- Gate 0 on the test words: it vanishes unless it is an XOR, and then it is the obs bit.
  have hGtw : V (BitVec.twoPow 64 a.val) none =
      (isXor₀ && (obs (BitVec.twoPow 64 a.val)).getLsbD i₀.val) := by
    show c.program.trace gf2Interp _ _ = _
    rw [hg0, hUtw]
    cases isXor₀ <;> simp
  have hGb0 : ∀ r : Fin 16, V (BitVec.ofNat 64 r.val) none =
      (isXor₀ && (obs (BitVec.ofNat 64 r.val)).getLsbD i₀.val) := by
    intro r
    show c.program.trace gf2Interp _ _ = _
    rw [hg0, hUb0]
    cases isXor₀ <;> simp
  have desc : ∀ v : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ k : Fin c.size, v = Cslib.Circuits.Wire.gate k → k.val < r₁.val) →
      ∃ e : Option (Fin 64 ⊕ Fin (digitWidth rs)),
        (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v = V w e) ∧
        ((∃ t ∈ c.program.wireSupport v, t.val < 64) → e = none ∨ ∃ i, e = some (Sum.inl i)) ∧
        ((∃ t ∈ c.program.wireSupport v, 64 ≤ t.val) → e = none ∨ ∃ j, e = some (Sum.inr j)) := by
    intro v hv
    cases v with
    | gate k =>
      have hk : k = r₀ := Fin.ext (by have := hv k rfl; omega)
      rw [hk]
      exact ⟨none, fun w => rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    | input ι =>
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨some (Sum.inl i), fun w => ?_, fun _ => Or.inr ⟨i, rfl⟩, fun h => ?_⟩
        · show c.program.trace gf2Interp _ _ = (obs w).getLsbD i.val
          rw [Cslib.Circuits.Program.trace_input, hobsIn]
        · exfalso
          obtain ⟨t, ht, hge⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hge
          omega
      · refine ⟨some (Sum.inr j), fun w => ?_, fun h => ?_, fun _ => Or.inr ⟨j, rfl⟩⟩
        · show c.program.trace gf2Interp _ _ = digitBits rs (g w) j
          rw [Cslib.Circuits.Program.trace_input, hguessIn]
        · exfalso
          obtain ⟨t, ht, hlt⟩ := h
          rw [hsupp_in, Finset.mem_singleton] at ht
          subst ht
          simp at hlt
  rcases card57_gf2_gate_cases c.program r₁ with
    ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
  · obtain ⟨t, ht, _⟩ := hO₁
    rw [hemp] at ht
    simp at ht
  obtain ⟨d, hd1, hd2, hd3⟩ := desc v hvlt
  obtain ⟨d', hd1', hd2', hd3'⟩ := desc v' hv'lt
  have hobsUse : d = none ∨ d' = none ∨ (∃ i, d = some (Sum.inl i)) ∨
      (∃ i, d' = some (Sum.inl i)) := by
    obtain ⟨t, ht, hlt⟩ := hO₁
    rw [hsupp, Finset.mem_union] at ht
    rcases ht with ht | ht
    · rcases hd2 ⟨t, ht, hlt⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases hd2' ⟨t, ht, hlt⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  have hguessUse : d = none ∨ d' = none ∨ (∃ j, d = some (Sum.inr j)) ∨
      (∃ j, d' = some (Sum.inr j)) := by
    obtain ⟨t, ht, hge⟩ := hG₁
    rw [hsupp, Finset.mem_union] at ht
    rcases ht with ht | ht
    · rcases hd3 ⟨t, ht, hge⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases hd3' ⟨t, ht, hge⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  have hval : ∀ w : u64, w.getLsbD a.val =
      (if isXor then (V w d ^^ V w d') else (V w d && V w d')) := by
    intro w
    rw [← hgv1 w, htr, hd1, hd1']
  -- The case table on the shape of gate 1.
  cases isXor
  · -- gate 1 is an AND
    have hv : ∀ w : u64, w.getLsbD a.val = (V w d && V w d') :=
      fun w => by rw [hval w]; rfl
    rcases d with _ | (i | j)
    · rcases d' with _ | (i' | j')
      · -- gate 0 AND gate 0 = gate 0
        cases isXor₀
        · have h := hv (BitVec.twoPow 64 a.val)
          rw [hGtw, htwa] at h
          simp at h
        · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i₀
          have h := hv (BitVec.ofNat 64 r.val)
          rw [hGb0, hb0 r a ha4, hr] at h
          simp at h
      · exact hAnd i' a ha4 (fun w => V w none) (fun w => by
          rw [Bool.and_comm]; exact (hv w).symm)
      · have h := hv (BitVec.twoPow 64 a.val)
        rw [hVg, hUtw, htwa] at h
        simp at h
    · exact hAnd i a ha4 (fun w => V w d') (fun w => (hv w).symm)
    · have h := hv (BitVec.twoPow 64 a.val)
      rw [hVg, hUtw, htwa] at h
      simp at h
  · -- gate 1 is an XOR
    have hv : ∀ w : u64, w.getLsbD a.val = (V w d ^^ V w d') :=
      fun w => by rw [hval w]; rfl
    -- gate 0 XOR an obs bit, with gate 0 an XOR: reduces to the pair lemma
    have hpairCase : ∀ i' : Fin 64, isXor₀ = true →
        (∀ w : u64, w.getLsbD a.val = (V w none ^^ (obs w).getLsbD i'.val)) → False := by
      intro i' hx hw
      obtain ⟨m₀, hm₀4, hm₀a, hm₀⟩ := hU j₀
      apply hPair i₀ i' a m₀ ha4 hm₀4 (Ne.symm hm₀a)
      intro w
      have h := hw w
      have hg : V w none = ((obs w).getLsbD i₀.val ^^ w.getLsbD m₀.val) := by
        show c.program.trace gf2Interp _ _ = _
        simp only [hg0, hx, hm₀, ↓reduceIte]
      rw [hg] at h
      rw [h]
      cases (obs w).getLsbD i₀.val <;> cases (obs w).getLsbD i'.val <;>
        cases w.getLsbD m₀.val <;> rfl
    rcases d with _ | (i | j) <;> rcases d' with _ | (i' | j')
    · -- gate 0 XOR gate 0 = 0
      have h := hv (BitVec.twoPow 64 a.val)
      rw [Bool.xor_self, htwa] at h
      simp at h
    · -- gate 0 XOR obs
      cases isXor₀
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i'
        have h := hv (BitVec.ofNat 64 r.val)
        rw [hGb0, hVo, hb0 r a ha4, hr] at h
        simp at h
      · exact hpairCase i' rfl (fun w => by rw [hv w, hVo])
    · -- gate 0 XOR guess
      cases isXor₀
      · have h := hv (BitVec.twoPow 64 a.val)
        rw [hGtw, hVg, hUtw, htwa] at h
        simp at h
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i₀
        have h := hv (BitVec.ofNat 64 r.val)
        rw [hGb0, hVg, hUb0, hb0 r a ha4, hr] at h
        simp at h
    · -- obs XOR gate 0
      cases isXor₀
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
        have h := hv (BitVec.ofNat 64 r.val)
        rw [hGb0, hVo, hb0 r a ha4, hr] at h
        simp at h
      · exact hpairCase i rfl (fun w => by rw [hv w, hVo, Bool.xor_comm])
    · -- obs XOR obs: no guess use
      simp at hguessUse
    · -- obs XOR guess
      obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
      have h := hv (BitVec.ofNat 64 r.val)
      rw [hVo, hVg, hUb0, hb0 r a ha4, hr] at h
      simp at h
    · -- guess XOR gate 0
      cases isXor₀
      · have h := hv (BitVec.twoPow 64 a.val)
        rw [hGtw, hVg, hUtw, htwa] at h
        simp at h
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i₀
        have h := hv (BitVec.ofNat 64 r.val)
        rw [hGb0, hVg, hUb0, hb0 r a ha4, hr] at h
        simp at h
    · -- guess XOR obs
      obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i'
      have h := hv (BitVec.ofNat 64 r.val)
      rw [hVo, hVg, hUb0, hb0 r a ha4, hr] at h
      simp at h
    · -- guess XOR guess: no obs use
      simp at hobsUse
-- [END_PROOF]