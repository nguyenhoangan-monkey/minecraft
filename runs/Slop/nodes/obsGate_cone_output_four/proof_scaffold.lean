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
theorem obsGate_small_cone_shapes {D : ℕ} (c : Gf2Circuit (64 + D) 64) (r : Fin c.size)
    (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    (∃ (L : List (Fin 64)) (b : Bool), L.length ≤ 3 ∧
        (b = true → ∃ s ∈ G_const c, s < r) ∧
        ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            L.foldr (fun i acc => x (Fin.castAdd D i) ^^ acc) b) ∨
    (∃ (i : Fin 64) (Y : (Fin (64 + D) → Bool) → Bool), ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            (x (Fin.castAdd D i) && Y x)) ∨
    (∃ (i j l : Fin 64), ∀ x : Fin (64 + D) → Bool,
          c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate r) =
            ((x (Fin.castAdd D i) && x (Fin.castAdd D j)) ^^ x (Fin.castAdd D l))) := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem obsGate_cone_output_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 4 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Cslib.Circuits.Wire.gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r :=
by
  -- GF(2) inner product facts (local copies of `gf2Dot_zero/xor/unit`).
  have hdot0 : ∀ v : u64, gf2InnerProduct (0#64) v = false := by
    intro v
    suffices ∀ n, gf2DotAux n (0#64) v = false from this 64
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [gf2DotAux, ih]
  have hdotxor : ∀ u w v : u64,
      gf2InnerProduct (u ^^^ w) v = (gf2InnerProduct u v ^^ gf2InnerProduct w v) := by
    intro u w v
    suffices ∀ n, gf2DotAux n (u ^^^ w) v = (gf2DotAux n u v ^^ gf2DotAux n w v) from this 64
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [gf2DotAux, ih, BitVec.getLsbD_xor]
      exact (by decide : ∀ a b c d e : Bool,
        Bool.xor (Bool.xor a b) (Bool.xor c d && e) =
          Bool.xor (Bool.xor a (c && e)) (Bool.xor b (d && e))) _ _ _ _ _
  have hdotunit : ∀ (v : u64) (idx : Fin 64),
      gf2InnerProduct (BitVec.twoPow 64 idx.val) v = v.getLsbD idx.val := by
    intro v idx
    suffices ∀ n ≤ 64, gf2DotAux n (BitVec.twoPow 64 idx.val) v =
        if idx.val < n then v.getLsbD idx.val else false by
      exact (this 64 (Nat.le_refl 64)).trans (ite_eq_left idx.isLt)
    intro n
    induction n with
    | zero => intro _; simp [gf2DotAux]
    | succ n ih =>
      intro hn
      have hbit : (BitVec.twoPow 64 idx.val).getLsbD n = decide (idx.val = n) := by
        simp [show n < 64 by omega]
        exact eq_comm
      simp only [gf2DotAux, ih (by omega), hbit]
      by_cases h' : idx.val = n
      · rw [h']; simp
      · simp [h', show idx.val < n + 1 ↔ idx.val < n by omega]
  -- (Sd) every bit `j ≥ 5` of a seed `seed64 r` is the high flag `32 ≤ r`.
  have hSd : ∀ (s : Fin 64) (j : ℕ), 5 ≤ j → j < 64 →
      (seed64 s).getLsbD j = decide (32 ≤ s.val) := by
    intro s j hj5 hj64
    have h32 : (32 : ℕ) ≤ 2 ^ j :=
      calc (32 : ℕ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj5
    unfold seed64
    split_ifs with h
    · have ht : s.val.testBit j = false := Nat.testBit_lt_two_pow (by omega)
      simp [BitVec.getLsbD_ofNat, ht]
      omega
    · have hs := s.isLt
      have ht : (s.val - 32).testBit j = false := Nat.testBit_lt_two_pow (by omega)
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, ht]
      have h32s : 32 ≤ s.val := by omega
      simp [hj64, h32s]
  -- The mask of a list of obs indices: `mask L = ⊕_{i ∈ L} e_i`, kept opaque.
  obtain ⟨mask, hmask_nil, hmask_cons⟩ : ∃ mask : List (Fin 64) → u64, mask [] = 0#64 ∧
      ∀ (i : Fin 64) (L : List (Fin 64)), mask (i :: L) = BitVec.twoPow 64 i.val ^^^ mask L :=
    ⟨fun L => L.foldr (fun i m => BitVec.twoPow 64 i.val ^^^ m) 0#64, rfl, fun _ _ => rfl⟩
  -- (M1) its inner product reproduces the affine fold.
  have hM1 : ∀ (L : List (Fin 64)) (b : Bool) (v : u64),
      (gf2InnerProduct (mask L) v ^^ b) = L.foldr (fun i acc => v.getLsbD i.val ^^ acc) b := by
    intro L b v
    induction L with
    | nil => rw [hmask_nil, hdot0]; simp
    | cons i L ih => rw [hmask_cons, hdotxor, hdotunit, Bool.xor_assoc, ih, List.foldr_cons]
  -- (M2) its weight is at most the length of the list.
  have hM2 : ∀ L : List (Fin 64),
      (Finset.univ.filter (fun t : Fin 64 => (mask L).getLsbD t.val = true)).card ≤
        L.length := by
    intro L
    induction L with
    | nil =>
      rw [hmask_nil]
      simp
    | cons i L ih =>
      calc _ ≤ (insert i (Finset.univ.filter (fun t : Fin 64 =>
              (mask L).getLsbD t.val = true))).card := by
            apply Finset.card_le_card
            intro t ht
            rw [Finset.mem_filter, hmask_cons, BitVec.getLsbD_xor] at ht
            rw [Finset.mem_insert, Finset.mem_filter]
            by_cases hti : i = t
            · exact Or.inl hti.symm
            · right
              refine ⟨Finset.mem_univ t, ?_⟩
              have hne : i.val ≠ t.val := fun h => hti (Fin.ext h)
              have h2 : (BitVec.twoPow 64 i.val).getLsbD t.val = false := by
                rw [BitVec.getLsbD_twoPow]
                simp [hne]
              rw [h2, Bool.false_xor] at ht
              exact ht.2
        _ ≤ _ := (Finset.card_insert_le _ _).trans (by simp only [List.length_cons]; omega)
  -- (E1) an obs-affine form of length ≤ 3 equals the high bit `w_k` only for `k = 4`, `b = true`.
  have hE1 : ∀ (L : List (Fin 64)), L.length ≤ 3 → ∀ b : Bool,
      (∀ w : u64, L.foldr (fun i acc => (obs w).getLsbD i.val ^^ acc) b = w.getLsbD k.val) →
      k.val = 4 ∧ b = true := by
    intro L hL b h
    by_cases h5 : 5 ≤ k.val
    · exfalso
      have hw := hM2 L
      have hb1 : b.toNat ≤ 1 := by cases b <;> decide
      have hli := hobs.lin_indep (mask L) b true
        (by simp only [Bool.toNat_true]; omega)
        (by
          intro s
          rw [hM1 L b (obs (seed64 s)), h (seed64 s), hSd s k.val h5 k.isLt]
          simp)
      exact absurd hli.2.2 (by simp)
    · have hk4 : k.val = 4 := by omega
      refine ⟨hk4, ?_⟩
      let i4 : Fin 64 := ⟨4, by norm_num⟩
      have hw := hM2 (i4 :: L)
      simp only [List.length_cons] at hw
      have hb1 : (!b).toNat ≤ 1 := by cases b <;> decide
      have hli := hobs.lin_indep (mask (i4 :: L)) (!b) false
        (by simp only [Bool.toNat_false]; omega)
        (by
          intro s
          have e1 := hM1 L b (obs (seed64 s))
          rw [h (seed64 s), hk4] at e1
          rw [hmask_cons, hdotxor, hdotunit (obs (seed64 s)) i4]
          have h4 : (obs (seed64 s)).getLsbD i4.val = !((seed64 s).getLsbD 4) :=
            hobs.low_eq4 (seed64 s)
          rw [h4]
          revert e1
          generalize gf2InnerProduct (mask L) (obs (seed64 s)) = X
          generalize (seed64 s).getLsbD 4 = W
          cases X <;> cases b <;> cases W <;> simp)
      have hb := hli.2.1
      cases b <;> simp_all
  -- (E2) `o_i && Y` never equals a high bit.
  have hE2 : ∀ (i : Fin 64) (Y : u64 → Bool),
      ¬ ∀ w : u64, ((obs w).getLsbD i.val && Y w) = w.getLsbD k.val := by
    intro i Y h
    obtain ⟨r₀, hr₀⟩ := hobs.not_one_B1_16 i
    have h16 : (16 : ℕ) ≤ 2 ^ k.val :=
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k.val := Nat.pow_le_pow_right (by norm_num) hk
    have ht : r₀.val.testBit k.val = false := Nat.testBit_lt_two_pow (by omega)
    have hbit : (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r₀.val).getLsbD k.val = true := by
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, ht]
      simp [k.isLt]
    have hW := h (BitVec.allOnes 64 ^^^ BitVec.ofNat 64 r₀.val)
    rw [hr₀, hbit, Bool.false_and] at hW
    exact Bool.false_ne_true hW
  -- (E3) `(o_i && o_j) ^^ o_l` never equals a high bit.
  have hE3 : ∀ (i j l : Fin 64),
      ¬ ∀ w : u64, (((obs w).getLsbD i.val && (obs w).getLsbD j.val) ^^ (obs w).getLsbD l.val)
        = w.getLsbD k.val := by
    intro i j l h
    by_cases h5 : 5 ≤ k.val
    · obtain ⟨s, hs1, hs2⟩ := hobs.pair_not_imp_hi l i
      have hw := h (seed64 s)
      rw [hs2, hSd s k.val h5 k.isLt, Bool.false_and, Bool.false_xor] at hw
      rw [hw] at hs1
      simp at hs1
    · have hk4 : k.val = 4 := by omega
      obtain ⟨s, hs1, hs2⟩ := hobs.pair_not_imp_w4 l i
      have hw := h (seed64 s)
      rw [hs2, hk4, Bool.false_and, Bool.false_xor] at hw
      rw [hw] at hs1
      simp at hs1
  -- Glue: evaluate gate `r` along a chosen inverting guess.
  obtain ⟨gw, hgw⟩ : ∃ gw : u64 → Fin rs.prod, ∀ w : u64,
      BitVec.ofFnLE (c.eval gf2Interp (inputWires rs (obs w) (gw w))) = w :=
    ⟨fun w => (hinv w).choose, fun w => (hinv w).choose_spec⟩
  have hH : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (gw w))
      (Cslib.Circuits.Wire.gate r) = w.getLsbD k.val := by
    intro w
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hgw w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    rw [← hbit, ← hout]
    rfl
  have hraw : ∀ o : u64, RawBits.toBits o = o := fun _ => rfl
  have hIN : ∀ (w : u64) (i : Fin 64),
      inputWires rs (obs w) (gw w) (Fin.castAdd (digitWidth rs) i) = (obs w).getLsbD i.val := by
    intro w i
    rw [inputWires_castAdd, hraw]
  rcases obsGate_small_cone_shapes c r hr hsmall with ⟨L, b, hL, hb, hf⟩ | ⟨i, Y, hf⟩ |
      ⟨i, j, l, hf⟩
  · obtain ⟨hk4, hbt⟩ := hE1 L hL b (fun w => by
      rw [← hH w, hf]
      simp only [hIN])
    exact ⟨hk4, hb hbt⟩
  · exact absurd (fun w => by rw [← hH w, hf, hIN]) (hE2 i (fun w => Y (inputWires rs (obs w) (gw w))))
  · exact absurd (fun w => by rw [← hH w, hf, hIN, hIN, hIN]) (hE3 i j l)
-- [END_PROOF]