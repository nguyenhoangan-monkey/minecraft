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
-- [END_SUBGOALS]

-- [START_PROOF]
theorem card58_oneGuessGate_impossible (obs : u64 → u64) (hobs : DecObsProps obs)
    (rs : List ℕ) (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3} : Finset (Fin 64)))
    (hGconst : (G_const c).card = 0) (hGobs : (G_obs c).card = 0)
    (hGguess : (G_guess c).card = 1) (hGmix : (G_mix c).card = 2)
    (hhit : ∀ r ∈ G_mix c, ∃ k, c.outputs k = .gate r) : False :=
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
  -- A guess input read by an output carries that output bit.
  have hU_out : ∀ (k : Fin 64) (j : Fin (digitWidth rs)),
      c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) →
      ∀ w : u64, digitBits rs (g w) j = w.getLsbD k.val := by
    intro k j hk w
    rw [← hbit w k, hk, Cslib.Circuits.Program.trace_input, hguessIn]
  /- Gate classes: no constant and no obs-only gates, a single guess-only gate `γ`.
  So a gate reading no obs input is `γ`, and a gate reading an obs input is mixed. -/
  have hGc : G_const c = ∅ := Finset.card_eq_zero.mp hGconst
  have hGo : G_obs c = ∅ := Finset.card_eq_zero.mp hGobs
  obtain ⟨γ, hγeq⟩ := Finset.card_eq_one.mp hGguess
  have hγmem : γ ∈ G_guess c := by rw [hγeq]; exact Finset.mem_singleton_self γ
  have hγO : ¬ wireUsesObs c (Cslib.Circuits.Wire.gate γ) := (Finset.mem_filter.mp hγmem).2.1
  have hγG : wireUsesGuess c (Cslib.Circuits.Wire.gate γ) := (Finset.mem_filter.mp hγmem).2.2
  have hnoObs : ∀ r : Fin c.size, ¬ wireUsesObs c (Cslib.Circuits.Wire.gate r) → r = γ := by
    intro r hO
    by_cases hG : wireUsesGuess c (Cslib.Circuits.Wire.gate r)
    · have hr : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO, hG⟩
      rw [hγeq] at hr
      exact Finset.mem_singleton.mp hr
    · have hr : r ∈ G_const c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO, hG⟩
      rw [hGc] at hr
      exact absurd hr (Finset.notMem_empty r)
  have hObsMix : ∀ r : Fin c.size, wireUsesObs c (Cslib.Circuits.Wire.gate r) → r ∈ G_mix c := by
    intro r hO
    by_cases hG : wireUsesGuess c (Cslib.Circuits.Wire.gate r)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO, hG⟩
    · have hr : r ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO, hG⟩
      rw [hGo] at hr
      exact absurd hr (Finset.notMem_empty r)
  /- Shape of `γ`: its two arguments are guess inputs `u_p`, `u_q`. An earlier gate would be
  mixed (it is not `γ`), and an obs input would make `γ` read obs. -/
  obtain ⟨isXor, p, q, hγval⟩ : ∃ (isXor : Bool) (p q : Fin (digitWidth rs)), ∀ w : u64,
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Cslib.Circuits.Wire.gate γ) =
        (if isXor then (digitBits rs (g w) p ^^ digitBits rs (g w) q)
         else (digitBits rs (g w) p && digitBits rs (g w) q)) := by
    rcases card57_gf2_gate_cases c.program γ with
      ⟨hemp, _⟩ | ⟨isXor, v, v', hvlt, hv'lt, hsupp, htr⟩
    · obtain ⟨t, ht, _⟩ := hγG
      rw [hemp] at ht
      simp at ht
    · have arg : ∀ t : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
          (∀ k : Fin c.size, t = Cslib.Circuits.Wire.gate k → k.val < γ.val) →
          c.program.wireSupport t ⊆ c.program.wireSupport (Cslib.Circuits.Wire.gate γ) →
          ∃ j : Fin (digitWidth rs), t = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
        intro t htlt hsub
        cases t with
        | gate k =>
          exfalso
          have hk : k ≠ γ := by
            intro h
            have := htlt k rfl
            rw [h] at this
            omega
          have hkO : wireUsesObs c (Cslib.Circuits.Wire.gate k) := by
            by_contra hn
            exact hk (hnoObs k hn)
          obtain ⟨i, hi, hlt⟩ := hkO
          exact hγO ⟨i, hsub hi, hlt⟩
        | input ι =>
          rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · exfalso
            apply hγO
            refine ⟨Fin.castAdd (digitWidth rs) i, hsub ?_, ?_⟩
            · rw [hsupp_in]
              exact Finset.mem_singleton_self _
            · simp
          · exact ⟨j, rfl⟩
      obtain ⟨p, rfl⟩ := arg v hvlt (by rw [hsupp]; exact Finset.subset_union_left)
      obtain ⟨q, rfl⟩ := arg v' hv'lt (by rw [hsupp]; exact Finset.subset_union_right)
      refine ⟨isXor, p, q, fun w => ?_⟩
      rw [htr]
      simp only [Cslib.Circuits.Program.trace_input, hguessIn]
  /- Coverage: outputs in `T` that are guess inputs hit at least `|T|` distinct guess inputs,
  because `c.outputs` and `j ↦ input (natAdd 64 j)` are both injective. -/
  have hι : Function.Injective (fun j : Fin (digitWidth rs) =>
      (Cslib.Circuits.Wire.input (Fin.natAdd 64 j) :
        Cslib.Circuits.Wire (64 + digitWidth rs) c.size)) := by
    intro j j' h
    have h' := congrArg Fin.val (Cslib.Circuits.Wire.input.inj h)
    simp only [Fin.val_natAdd] at h'
    exact Fin.ext (by omega)
  have hcov : ∀ T : Finset (Fin 64),
      (∀ k ∈ T, ∃ j : Fin (digitWidth rs),
        c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) →
      T.card ≤ (Finset.univ.filter (fun j : Fin (digitWidth rs) =>
        ∃ k ∈ T, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))).card := by
    intro T hT
    calc T.card = (T.image c.outputs).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.univ.filter (fun j : Fin (digitWidth rs) =>
            ∃ k ∈ T, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j))).image
            (fun j : Fin (digitWidth rs) =>
              (Cslib.Circuits.Wire.input (Fin.natAdd 64 j) :
                Cslib.Circuits.Wire (64 + digitWidth rs) c.size))).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, hj⟩ := hT k hk
          exact Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, hj⟩, hj.symm⟩
      _ = _ := Finset.card_image_of_injective _ hι
  -- Guess-only outputs are guess inputs or the gate `γ`.
  have hSg' : ∀ k ∈ S_guess c,
      (∃ j : Fin (digitWidth rs), c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) ∨
        c.outputs k = Cslib.Circuits.Wire.gate γ := by
    intro k hk
    obtain ⟨hkO, hkG⟩ := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | gate r =>
      right
      rw [hok] at hkO
      rw [hnoObs r hkO]
    | input ι =>
      left
      rw [hok] at hkO
      rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exfalso
        apply hkO
        refine ⟨Fin.castAdd (digitWidth rs) i, ?_, ?_⟩
        · rw [hsupp_in]
          exact Finset.mem_singleton_self _
        · simp
      · exact ⟨j, rfl⟩
  /- Step Z: if all guess-only output bits of `w` vanish, then so does every guess input and
  the gate `γ`. -/
  have hZ : ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
      (∀ j : Fin (digitWidth rs), digitBits rs (g w) j = false) ∧
      c.program.trace gf2Interp (inputWires rs (obs w) (g w))
        (Cslib.Circuits.Wire.gate γ) = false := by
    intro w hw
    by_cases hγout : ∃ k₀, c.outputs k₀ = Cslib.Circuits.Wire.gate γ
    · /- `γ` is the output `k₀`: the other guess-only outputs cover all guess inputs but at
      most one, and the identity `x_{k₀} = u_p op u_q` pins the uncovered one to `w_{k₀}`. -/
      obtain ⟨k₀, hk₀⟩ := hγout
      have hk₀S : k₀ ∈ S_guess c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hk₀]
        exact ⟨hγO, hγG⟩
      have hγw : ∀ x : u64, c.program.trace gf2Interp (inputWires rs (obs x) (g x))
          (Cslib.Circuits.Wire.gate γ) = x.getLsbD k₀.val := by
        intro x
        rw [← hk₀]
        exact hbit x k₀
      have hTin : ∀ k ∈ (S_guess c).erase k₀, ∃ j : Fin (digitWidth rs),
          c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
        intro k hk
        obtain ⟨hne, hkS⟩ := Finset.mem_erase.mp hk
        rcases hSg' k hkS with h | h
        · exact h
        · exact absurd (hinj (h.trans hk₀.symm)) hne
      have hTcard : ((S_guess c).erase k₀).card + 1 = digitWidth rs := by
        rw [Finset.card_erase_of_mem hk₀S]
        have := Finset.card_pos.mpr ⟨k₀, hk₀S⟩
        omega
      have hle := hcov _ hTin
      obtain ⟨Cov, hCov⟩ : ∃ Cov : Finset (Fin (digitWidth rs)),
          Cov = Finset.univ.filter (fun j : Fin (digitWidth rs) =>
            ∃ k ∈ (S_guess c).erase k₀,
              c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) := ⟨_, rfl⟩
      rw [← hCov] at hle
      have hunc : (Finset.univ \ Cov).card ≤ 1 := by
        rw [Finset.card_univ_sdiff, Fintype.card_fin]
        omega
      have hC : ∀ j ∈ Cov, ∃ m ∈ S_guess c, m ≠ k₀ ∧
          ∀ x : u64, digitBits rs (g x) j = x.getLsbD m.val := by
        intro j hj
        rw [hCov] at hj
        obtain ⟨m, hmT, hm⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨hne, hmS⟩ := Finset.mem_erase.mp hmT
        exact ⟨m, hmS, hne, hU_out m j hm⟩
      have hCw : ∀ j ∈ Cov, digitBits rs (g w) j = false := by
        intro j hj
        obtain ⟨m, hmS, -, hm⟩ := hC j hj
        rw [hm w]
        exact hw m hmS
      have hek₀ : (BitVec.twoPow 64 k₀.val).getLsbD k₀.val = true := by
        simp
      have hCe : ∀ j ∈ Cov, digitBits rs (g (BitVec.twoPow 64 k₀.val)) j = false := by
        intro j hj
        obtain ⟨m, -, hne, hm⟩ := hC j hj
        rw [hm, BitVec.getLsbD_twoPow]
        have : k₀.val ≠ m.val := fun h => hne (Fin.ext h).symm
        simp [this]
      have hwk₀ : w.getLsbD k₀.val = false := hw k₀ hk₀S
      refine ⟨fun j => ?_, by rw [hγw w]; exact hwk₀⟩
      by_cases hj : j ∈ Cov
      · exact hCw j hj
      · have hall : ∀ j', j' ≠ j → j' ∈ Cov := by
          intro j' hne
          by_contra hj'
          exact hne (Finset.card_le_one.mp hunc j'
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj'⟩) j
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩))
        have hide := hγval (BitVec.twoPow 64 k₀.val)
        have hidw := hγval w
        rw [hγw, hek₀] at hide
        rw [hγw, hwk₀] at hidw
        by_cases hp : p = j <;> by_cases hq : q = j
        · rw [hp, hq] at hide hidw
          cases isXor
          · simpa using hidw.symm
          · simp at hide
        · rw [hp, hCe q (hall q hq)] at hide
          rw [hp, hCw q (hall q hq)] at hidw
          cases isXor
          · simp at hide
          · simpa using hidw.symm
        · rw [hq, hCe p (hall p hp)] at hide
          rw [hq, hCw p (hall p hp)] at hidw
          cases isXor
          · simp at hide
          · simpa using hidw.symm
        · rw [hCe p (hall p hp), hCe q (hall q hq)] at hide
          cases isXor <;> simp at hide
    · -- `γ` is not an output: all `D` guess-only outputs are guess inputs and cover them all.
      push Not at hγout
      have hSin : ∀ k ∈ S_guess c, ∃ j : Fin (digitWidth rs),
          c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
        intro k hk
        rcases hSg' k hk with h | h
        · exact h
        · exact absurd h (hγout k)
      have hle := hcov _ hSin
      obtain ⟨Cov, hCov⟩ : ∃ Cov : Finset (Fin (digitWidth rs)),
          Cov = Finset.univ.filter (fun j : Fin (digitWidth rs) =>
            ∃ k ∈ S_guess c, c.outputs k = Cslib.Circuits.Wire.input (Fin.natAdd 64 j)) :=
        ⟨_, rfl⟩
      rw [← hCov, hguessD] at hle
      have huniv : Cov = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := Finset.card_le_univ Cov
        rw [Fintype.card_fin] at this ⊢
        omega
      have hall : ∀ j, digitBits rs (g w) j = false := by
        intro j
        have hj : j ∈ Cov := by rw [huniv]; exact Finset.mem_univ j
        rw [hCov] at hj
        obtain ⟨k, hk, hkj⟩ := (Finset.mem_filter.mp hj).2
        rw [hU_out k j hkj w]
        exact hw k hk
      refine ⟨hall, ?_⟩
      rw [hγval w, hall p, hall q]
      cases isXor <;> rfl
  /- Main step: the earliest mixed gate `r₀` is an output `a ≥ 4` of the form `o_i op Y`
  with `Y` guess-side. -/
  have hne : (G_mix c).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₀, hr₀, hmin⟩ : ∃ r₀ ∈ G_mix c, ∀ r ∈ G_mix c, r₀ ≤ r :=
    ⟨(G_mix c).min' hne, Finset.min'_mem _ hne, fun r hr => Finset.min'_le _ r hr⟩
  obtain ⟨a, ha⟩ := hhit r₀ hr₀
  have hr₀O : wireUsesObs c (Cslib.Circuits.Wire.gate r₀) := (Finset.mem_filter.mp hr₀).2.1
  have hr₀G : wireUsesGuess c (Cslib.Circuits.Wire.gate r₀) := (Finset.mem_filter.mp hr₀).2.2
  have h4 : ∀ k : Fin 64, k ∉ S_obs c → 4 ≤ k.val := by
    intro k hk
    rw [hobsSet] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk
    simp at hk
    omega
  have haObs : a ∉ S_obs c := by
    intro h
    have h' := (Finset.mem_filter.mp h).2.2
    rw [ha] at h'
    exact h' hr₀G
  have haG : a ∉ S_guess c := by
    intro h
    have h' := (Finset.mem_filter.mp h).2.1
    rw [ha] at h'
    exact h' hr₀O
  have ha4 : 4 ≤ a.val := h4 a haObs
  have hk4 : ∀ k ∈ S_guess c, 4 ≤ k.val := fun k hk =>
    h4 k (fun h => (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp h).2.1)
  have hka : ∀ k ∈ S_guess c, k ≠ a := fun k hk h => haG (h ▸ hk)
  have hva : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Cslib.Circuits.Wire.gate r₀) = w.getLsbD a.val := by
    intro w
    rw [← ha]
    exact hbit w a
  rcases card57_gf2_gate_cases c.program r₀ with
    ⟨hemp, _⟩ | ⟨isXor', v, v', hvlt, hv'lt, hsupp, htr⟩
  · obtain ⟨t, ht, _⟩ := hr₀O
    rw [hemp] at ht
    simp at ht
  · /- Each argument of `r₀` is an obs input, or guess-side: it reads no obs input and
    vanishes under Step Z. An earlier gate is not mixed (minimality), hence it is `γ`. -/
    have desc : ∀ t : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
        (∀ k : Fin c.size, t = Cslib.Circuits.Wire.gate k → k.val < r₀.val) →
        (∃ i : Fin 64, t = Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) ∨
        ((¬ ∃ i ∈ c.program.wireSupport t, i.val < 64) ∧
          ∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) →
            c.program.trace gf2Interp (inputWires rs (obs w) (g w)) t = false) := by
      intro t ht
      cases t with
      | gate k =>
        right
        have hk : k = γ := by
          apply hnoObs
          intro hO
          have h1 : r₀.val ≤ k.val := hmin k (hObsMix k hO)
          have h2 := ht k rfl
          omega
        rw [hk]
        exact ⟨hγO, fun w hw => (hZ w hw).2⟩
      | input ι =>
        rcases hsplit ι with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · right
          refine ⟨?_, fun w hw => ?_⟩
          · rintro ⟨i, hi, hlt⟩
            rw [hsupp_in, Finset.mem_singleton] at hi
            subst hi
            simp at hlt
          · rw [Cslib.Circuits.Program.trace_input, hguessIn]
            exact (hZ w hw).1 j
    have hobsIn' : ∀ (i : Fin 64) (w : u64),
        c.program.trace gf2Interp (inputWires rs (obs w) (g w))
          (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)) = (obs w).getLsbD i.val := by
      intro i w
      rw [Cslib.Circuits.Program.trace_input, hobsIn]
    have hnoG : ∀ i : Fin 64, ¬ ∃ t ∈ c.program.wireSupport
        (Cslib.Circuits.Wire.input (Fin.castAdd (digitWidth rs) i)), 64 ≤ t.val := by
      rintro i ⟨t, ht, hge⟩
      rw [hsupp_in, Finset.mem_singleton] at ht
      subst ht
      simp at hge
      omega
    /- `w_a = o_i op Y` with `Y` vanishing under Step Z is impossible: `and` fails at
    `w = twoPow 64 a`, `xor` fails at the word of `B0[:16]` where `o_i` is set. -/
    have key : ∀ (i : Fin 64) (Y : u64 → Bool),
        (∀ w : u64, (∀ k ∈ S_guess c, w.getLsbD k.val = false) → Y w = false) →
        (∀ w : u64, w.getLsbD a.val =
          (if isXor' then ((obs w).getLsbD i.val ^^ Y w)
           else ((obs w).getLsbD i.val && Y w))) → False := by
      intro i Y hY hval
      cases isXor'
      · have hZa : ∀ k ∈ S_guess c, (BitVec.twoPow 64 a.val).getLsbD k.val = false := by
          intro k hk
          rw [BitVec.getLsbD_twoPow]
          have : a.val ≠ k.val := fun h => hka k hk (Fin.ext h).symm
          simp [this]
        have h := hval (BitVec.twoPow 64 a.val)
        rw [hY _ hZa] at h
        simp at h
      · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
        have hBF : ∀ k : Fin 64, 4 ≤ k.val →
            (BitVec.ofNat 64 r.val).getLsbD k.val = false := by
          intro k hk
          rw [BitVec.getLsbD_ofNat]
          have hlt : r.val < 2 ^ k.val :=
            lt_of_lt_of_le r.isLt
              (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))
          simp [Nat.testBit_lt_two_pow hlt]
        have h := hval (BitVec.ofNat 64 r.val)
        rw [hY _ (fun k hk => hBF k (hk4 k hk)), hBF a ha4, hr] at h
        simp at h
    rcases desc v hvlt with ⟨i, rfl⟩ | ⟨hvO, hvZ⟩ <;>
      rcases desc v' hv'lt with ⟨i', rfl⟩ | ⟨hv'O, hv'Z⟩
    · -- two obs inputs: `r₀` would read no guess input
      obtain ⟨t, ht, hge⟩ := hr₀G
      rw [hsupp, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exact hnoG i ⟨t, ht, hge⟩
      · exact hnoG i' ⟨t, ht, hge⟩
    · exact key i (fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v') hv'Z
        (fun w => by rw [← hva w, htr, hobsIn'])
    · exact key i' (fun w => c.program.trace gf2Interp (inputWires rs (obs w) (g w)) v) hvZ
        (fun w => by
          rw [← hva w, htr, hobsIn']
          cases isXor' <;> simp [Bool.xor_comm, Bool.and_comm])
    · -- two guess-side arguments: `r₀` would read no obs input
      obtain ⟨t, ht, hlt⟩ := hr₀O
      rw [hsupp, Finset.mem_union] at ht
      rcases ht with ht | ht
      · exact hvO ⟨t, ht, hlt⟩
      · exact hv'O ⟨t, ht, hlt⟩
-- [END_PROOF]