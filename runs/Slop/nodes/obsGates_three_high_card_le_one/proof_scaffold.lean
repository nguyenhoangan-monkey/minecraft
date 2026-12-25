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
theorem obsGate_cone_output_four (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 4 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Cslib.Circuits.Wire.gate r) (hr : r ∈ G_obs c)
    (hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < r)).card ≤ 1) :
    k.val = 4 ∧ ∃ s ∈ G_const c, s < r := sorry

theorem obsGate_after_w4_not_high (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (k : Fin 64) (hk : 5 ≤ k.val) (r : Fin c.size)
    (hout : c.outputs k = Cslib.Circuits.Wire.gate r)
    (hr : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    (hargs : ∀ a (j : Fin c.size), (c.program.lines r).wires a = Cslib.Circuits.Wire.gate j →
      c.outputs 4 = Cslib.Circuits.Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b) :
    False := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem obsGates_three_high_card_le_one (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hsize : c.size ≤ 3)
    (hinv : CircuitInverts obs rs c) (hinj : Function.Injective c.outputs)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input i → i.val < 64 → k.val < 4)
    (h3 : 3 ≤ (G_const c).card + (G_obs c).card) :
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ 1 :=
by
  set T := (S_obs c).filter (fun k => 4 ≤ k.val) with hT
  -- s6: every high obs-only output is an obs-only gate; an obs input routed to a bit `≥ 4`
  -- is excluded by `hlow`.
  have hTgate : ∀ k ∈ T, ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
    have hmem := (Finset.mem_filter.mp hkS).2
    cases hok : c.outputs k with
    | input i =>
      exfalso
      rw [hok] at hmem
      obtain ⟨⟨i', hi', hlt⟩, _⟩ := hmem
      rw [Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hi'
      subst hi'
      have := hlow k i' hok hlt
      omega
    | gate r =>
      rw [hok] at hmem
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩
  -- s1(ii): the support of a gate is the union of the supports of its arguments.
  have hsupp : ∀ r : Fin c.size, c.program.wireSupport (Cslib.Circuits.Wire.gate r) =
      Finset.univ.biUnion (fun a => c.program.wireSupport ((c.program.lines r).wires a)) := by
    intro r
    show c.program.eval _ _ r = _
    rw [← Cslib.Circuits.Program.lines_eval]
    rfl
  -- s1(iii): a line only reads strictly earlier gates.
  have hord : ∀ {g : ℕ} (p : Cslib.Circuits.Program gf2Sig (64 + digitWidth rs) g)
      (r : Fin g) a (j : Fin g), (p.lines r).wires a = Cslib.Circuits.Wire.gate j → j < r := by
    intro g p
    induction p with
    | empty => intro r; exact r.elim0
    | @gate g q line ih =>
      intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig (64 + digitWidth rs) (g + 1),
            l = line.mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < Fin.last g := by
          intro l hl
          subst hl
          intro a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply (line.wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : line.wires a with
          | input i => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h
            simp [Cslib.Circuits.Wire.castSucc] at h
            subst h
            exact Fin.castSucc_lt_last j'
        exact key _ (Cslib.Circuits.Program.lines_gate_last q line)
      · have key : ∀ l : Cslib.Circuits.Line gf2Sig (64 + digitWidth rs) (g + 1),
            l = (q.lines r').mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply →
            ∀ a (j : Fin (g + 1)), l.wires a = Cslib.Circuits.Wire.gate j → j < r'.castSucc := by
          intro l hl
          subst hl
          intro a j h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply ((q.lines r').wires a) = _ at h
          rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at h
          cases hw : (q.lines r').wires a with
          | input i => rw [hw] at h; simp [Cslib.Circuits.Wire.castSucc] at h
          | gate j' =>
            rw [hw] at h
            simp [Cslib.Circuits.Wire.castSucc] at h
            subst h
            exact Fin.castSucc_lt_castSucc_iff.mpr (ih r' a j' hw)
        exact key _ (Cslib.Circuits.Program.lines_gate_castSucc q line r')
  -- s7: two distinct high obs-only outputs on gates `ra < rb` are impossible.
  have key : ∀ (ka kb : Fin 64) (ra rb : Fin c.size), ka ∈ T → kb ∈ T → ka ≠ kb →
      c.outputs ka = Cslib.Circuits.Wire.gate ra → c.outputs kb = Cslib.Circuits.Wire.gate rb →
      ra ∈ G_obs c → rb ∈ G_obs c → ra < rb → False := by
    intro ka kb ra rb hka hkb hkab houta houtb hra hrb hlt
    have hlt' : ra.val < rb.val := hlt
    have hrb3 : rb.val < 3 := lt_of_lt_of_le rb.isLt hsize
    -- (b) at most one const/obs gate precedes `ra`, since `ra.val ≤ 1`.
    have hsmall : ((G_const c ∪ G_obs c).filter (fun s => s < ra)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs s' hs'
      have h1 : s.val < ra.val := (Finset.mem_filter.mp hs).2
      have h2 : s'.val < ra.val := (Finset.mem_filter.mp hs').2
      exact Fin.ext (by omega)
    -- (c) the lower gate is the bit-4 output, preceded by a constant gate `κ`.
    obtain ⟨hka4, κ, hκ, hκlt⟩ := obsGate_cone_output_four obs hobs rs c hinv ka
      (Finset.mem_filter.mp hka).2 ra houta hra hsmall
    have hκlt' : κ.val < ra.val := hκlt
    -- (d) index pinning.
    have hκ0 : κ.val = 0 := by omega
    have hra1 : ra.val = 1 := by omega
    have hrb2 : rb.val = 2 := by omega
    -- (e) the other bit is at least 5.
    have hkb5 : 5 ≤ kb.val := by
      have h4 : 4 ≤ kb.val := (Finset.mem_filter.mp hkb).2
      by_contra hcon
      exact hkab (Fin.ext (by omega))
    -- (f) gate `κ = 0` has empty support, so it is a literal `const` line.
    have hκconst : ∃ b, (c.program.lines κ).op = Gf2Op.const b := by
      have hκmem := (Finset.mem_filter.mp hκ).2
      have hall : ∀ a : Fin (gf2Sig.Arity (c.program.lines κ).op), False := by
        intro a
        cases hw : (c.program.lines κ).wires a with
        | input i =>
          have hi : i ∈ c.program.wireSupport (Cslib.Circuits.Wire.gate κ) := by
            rw [hsupp κ, Finset.mem_biUnion]
            refine ⟨a, Finset.mem_univ a, ?_⟩
            rw [hw, Cslib.Circuits.Program.wireSupport_input]
            exact Finset.mem_singleton_self i
          by_cases hi64 : i.val < 64
          · exact hκmem.1 ⟨i, hi, hi64⟩
          · exact hκmem.2 ⟨i, hi, by omega⟩
        | gate j =>
          have hj : j.val < κ.val := hord c.program κ a j hw
          omega
      revert hall
      generalize (c.program.lines κ).op = op
      intro hall
      cases op with
      | const b => exact ⟨b, rfl⟩
      | xor => exact (hall ⟨0, Nat.zero_lt_two⟩).elim
      | and => exact (hall ⟨0, Nat.zero_lt_two⟩).elim
    -- (g) every gate argument of `rb` is the bit-4 output gate or the const gate.
    have hargs : ∀ a (j : Fin c.size), (c.program.lines rb).wires a = Cslib.Circuits.Wire.gate j →
        c.outputs 4 = Cslib.Circuits.Wire.gate j ∨ ∃ b, (c.program.lines j).op = Gf2Op.const b := by
      intro a j hj
      have hjlt : j.val < rb.val := hord c.program rb a j hj
      by_cases hj1 : j.val = 1
      · left
        have hjra : j = ra := Fin.ext (by omega)
        have hka' : ka = 4 := Fin.ext (by rw [hka4]; rfl)
        rw [← hka', houta, hjra]
      · right
        have hjκ : j = κ := Fin.ext (by omega)
        rw [hjκ]
        exact hκconst
    -- (h) the second gate cannot output a bit `≥ 5`.
    exact obsGate_after_w4_not_high obs hobs rs c hinv kb hkb5 rb houtb
      (Finset.mem_filter.mp hrb).2.2 hargs
  -- s8: conclude.
  rw [Finset.card_le_one]
  intro k₁ hk₁ k₂ hk₂
  by_contra hne12
  obtain ⟨r₁, hr₁, ho₁⟩ := hTgate k₁ hk₁
  obtain ⟨r₂, hr₂, ho₂⟩ := hTgate k₂ hk₂
  rcases lt_trichotomy r₁ r₂ with h | h | h
  · exact key k₁ k₂ r₁ r₂ hk₁ hk₂ hne12 ho₁ ho₂ hr₁ hr₂ h
  · subst h
    exact hne12 (hinj (ho₁.trans ho₂.symm))
  · exact key k₂ k₁ r₂ r₁ hk₂ hk₁ (Ne.symm hne12) ho₂ ho₁ hr₂ hr₁ h
-- [END_PROOF]