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
-- Optional. Leave this block empty to prove the goal directly.
-- To decompose instead, declare each subgoal here as a lemma ending in
-- `:= sorry`. They become axioms you may cite in the proof below, and
-- each one is dispatched as its own node.
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card57_obs_pair_highBits (obs : u64 → u64) (hobs : DecObsProps obs) :
    ∀ (i₀ i₁ a b : Fin 64), 4 ≤ a.val → 4 ≤ b.val → a ≠ b →
      ¬ ∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD a.val ^^ w.getLsbD b.val) :=
by
  intro i₀ i₁ a b ha hb hab h
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  -- GF(2) linearity of the inner product in its first argument.
  have dotXor : ∀ u v z : u64,
      gf2InnerProduct (u ^^^ v) z = (gf2InnerProduct u z ^^ gf2InnerProduct v z) := by
    intro u v z
    suffices ∀ k, gf2DotAux k (u ^^^ v) z = Bool.xor (gf2DotAux k u z) (gf2DotAux k v z) from
      this 64
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [gf2DotAux, ih, BitVec.getLsbD_xor]
      exact (by decide : ∀ a b c d e : Bool,
        Bool.xor (Bool.xor a b) (Bool.xor c d && e) =
          Bool.xor (Bool.xor a (c && e)) (Bool.xor b (d && e))) _ _ _ _ _
  -- The inner product with a unit vector reads off one bit.
  have dotUnit : ∀ (z : u64) (p : ℕ), p < 64 →
      gf2InnerProduct (BitVec.twoPow 64 p) z = z.getLsbD p := by
    intro z p hp
    suffices ∀ k ≤ 64, gf2DotAux k (BitVec.twoPow 64 p) z =
        if p < k then z.getLsbD p else false by
      exact (this 64 (Nat.le_refl 64)).trans (ite_eq_left hp)
    intro k
    induction k with
    | zero => intro _; simp [gf2DotAux]
    | succ k ih =>
      intro hk
      have hbit : (BitVec.twoPow 64 p).getLsbD k = decide (p = k) := by
        simp [show k < 64 by omega]
        exact eq_comm
      simp only [gf2DotAux, ih (by omega), hbit]
      by_cases h' : p = k
      · rw [h']; simp
      · simp [h', show p < k + 1 ↔ p < k by omega]
  -- On the test states, every bit at position ≥ 5 is the indicator of `32 ≤ r`.
  have seedHigh : ∀ (r : Fin 64) (k : ℕ), 5 ≤ k → k < 64 →
      (seed64 r).getLsbD k = decide (32 ≤ r.val) := by
    intro r k hk5 hk
    have h2k : 32 ≤ 2 ^ k :=
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk5
    have hr64 := r.isLt
    unfold seed64
    split_ifs with hr
    · rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (by omega : r.val < 2 ^ k)]
      simp only [Bool.and_false]
      symm
      simpa using hr
    · rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat,
        Nat.testBit_lt_two_pow (by omega : r.val - 32 < 2 ^ k)]
      simp only [hk, decide_true, Bool.and_false, Bool.xor_false]
      symm
      simpa using (by omega : 32 ≤ r.val)
  -- Case A: `i₀ = i₁`, killed by the single state `2 ^ a`.
  by_cases hi : i₀ = i₁
  · subst hi
    have := h (BitVec.twoPow 64 a.val)
    simp [BitVec.getLsbD_twoPow, hab'] at this
    exact hab' this.symm
  have hi' : i₀.val ≠ i₁.val := Fin.val_ne_of_ne hi
  -- Case C/D: one of the two high bits is bit 4, which `low_eq4` ties to `obs` bit 4.
  have key : ∀ p q : Fin 64, p.val = 4 → 5 ≤ q.val →
      (∀ w : u64, ((obs w).getLsbD i₀.val ^^ (obs w).getLsbD i₁.val) =
        (w.getLsbD p.val ^^ w.getLsbD q.val)) → False := by
    intro p q hp4 hq5 hpq
    have hweight : (Finset.univ.filter (fun i : Fin 64 =>
        (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^ BitVec.twoPow 64 4).getLsbD i.val
          = true)).card ≤ 3 := by
      calc _ ≤ ({i₀, i₁, ⟨4, by decide⟩} : Finset (Fin 64)).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor,
              BitVec.getLsbD_twoPow] at hi
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hne
            push_neg at hne
            have h0 : i₀.val ≠ i.val := fun e => hne.1 (Fin.ext e.symm)
            have h1 : i₁.val ≠ i.val := fun e => hne.2.1 (Fin.ext e.symm)
            have h4 : (4 : ℕ) ≠ i.val := fun e => hne.2.2 (Fin.ext e.symm)
            simp [h0, h1, h4] at hi
        _ ≤ 3 := Finset.card_le_three
    have hrel : ∀ r : Fin 64,
        (gf2InnerProduct (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val ^^^
            BitVec.twoPow 64 4) (obs (seed64 r)) ^^ true ^^
          (true && decide (32 ≤ r.val))) = false := by
      intro r
      have e1 := hpq (seed64 r)
      rw [hp4, seedHigh r q.val hq5 q.isLt] at e1
      have e2 := hobs.low_eq4 (seed64 r)
      rw [dotXor, dotXor, dotUnit _ _ i₀.isLt, dotUnit _ _ i₁.isLt, dotUnit _ 4 (by norm_num),
        e1, e2]
      generalize (seed64 r).getLsbD 4 = A
      generalize decide (32 ≤ r.val) = B
      revert A B
      decide
    have := (hobs.lin_indep _ true true (by simp only [Bool.toNat_true]; omega) hrel).2.1
    exact absurd this (by decide)
  by_cases ha4 : a.val = 4
  · exact key a b ha4 (by omega) h
  by_cases hb4 : b.val = 4
  · exact key b a hb4 (by omega) (fun w => by rw [h w, Bool.xor_comm])
  -- Case B: both high bits are ≥ 5, so they agree on every test state.
  have hweight : (Finset.univ.filter (fun i : Fin 64 =>
      (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val).getLsbD i.val = true)).card ≤ 2 := by
    calc _ ≤ ({i₀, i₁} : Finset (Fin 64)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_xor,
            BitVec.getLsbD_twoPow] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hne
          push_neg at hne
          have h0 : i₀.val ≠ i.val := fun e => hne.1 (Fin.ext e.symm)
          have h1 : i₁.val ≠ i.val := fun e => hne.2 (Fin.ext e.symm)
          simp [h0, h1] at hi
      _ ≤ 2 := Finset.card_le_two
  have hrel : ∀ r : Fin 64,
      (gf2InnerProduct (BitVec.twoPow 64 i₀.val ^^^ BitVec.twoPow 64 i₁.val) (obs (seed64 r)) ^^
        false ^^ (false && decide (32 ≤ r.val))) = false := by
    intro r
    rw [dotXor, dotUnit _ _ i₀.isLt, dotUnit _ _ i₁.isLt, h,
      seedHigh r a.val (by omega) a.isLt, seedHigh r b.val (by omega) b.isLt]
    simp
  have hmask := (hobs.lin_indep _ false false (by simp only [Bool.toNat_false]; omega) hrel).1
  have := congrArg (fun x : u64 => x.getLsbD i₀.val) hmask
  simp [BitVec.getLsbD_twoPow, hi'.symm] at this
  exact hi' this
-- [END_PROOF]