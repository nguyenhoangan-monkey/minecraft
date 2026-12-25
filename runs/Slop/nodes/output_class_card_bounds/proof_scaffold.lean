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
theorem output_class_card_bounds {D : ℕ} (c : Gf2Circuit (64 + D) 64)
    (hinj : Function.Injective c.outputs)
    (hne : ∀ k : Fin 64, (c.program.wireSupport (c.outputs k)).Nonempty)
    (hlow : ∀ (k : Fin 64) (i : Fin (64 + D)), c.outputs k = Cslib.Circuits.Wire.input i →
      i.val < 64 → k.val < 4) :
    (S_obs c).card + (S_guess c).card + (S_mix c).card = 64 ∧
    (S_mix c).card ≤ (G_mix c).card ∧
    ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ (G_obs c).card ∧
    (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card ∧
    (∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r) ∧
    (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size :=
by
  classical
  -- An input wire has singleton support, so it uses observed bits iff its index is `< 64`
  -- and guess bits iff its index is `≥ 64`.
  have hin_obs : ∀ idx : Fin (64 + D),
      wireUsesObs c (Cslib.Circuits.Wire.input idx) ↔ idx.val < 64 := by
    intro idx
    simp [wireUsesObs, Cslib.Circuits.Program.wireSupport_input]
  have hin_guess : ∀ idx : Fin (64 + D),
      wireUsesGuess c (Cslib.Circuits.Wire.input idx) ↔ 64 ≤ idx.val := by
    intro idx
    simp [wireUsesGuess, Cslib.Circuits.Program.wireSupport_input]
  -- A mixed output cannot be an input wire, so it is a mixed gate.
  have hmixShape : ∀ k ∈ S_mix c, ∃ r ∈ G_mix c, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, hin_obs, hin_guess] at hmem
      omega
    | gate r =>
      rw [hok] at hmem
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩
  -- An observation-only output is an observed input or an obs-only gate.
  have hobsShape : ∀ k ∈ S_obs c, (∃ i : Fin 64,
      c.outputs k = Cslib.Circuits.Wire.input (Fin.castAdd D i)) ∨
      ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    have hmem := (Finset.mem_filter.mp hk).2
    cases hok : c.outputs k with
    | input idx =>
      rw [hok, hin_obs, hin_guess] at hmem
      left
      exact ⟨⟨idx.val, by omega⟩, rfl⟩
    | gate r =>
      rw [hok] at hmem
      exact Or.inr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩, rfl⟩
  -- If every gate of `S` sits at a gate of `G`, injectivity of `c.outputs` bounds `|S| ≤ |G|`.
  have hinject : ∀ (S : Finset (Fin 64)) (G : Finset (Fin c.size)),
      (∀ k ∈ S, ∃ r ∈ G, c.outputs k = Cslib.Circuits.Wire.gate r) → S.card ≤ G.card := by
    intro S G hSG
    have hsub : S.image c.outputs ⊆ G.image Cslib.Circuits.Wire.gate := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r, hr, hout⟩ := hSG k hk
      exact Finset.mem_image.mpr ⟨r, hr, hout.symm⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ (fun a b h => Cslib.Circuits.Wire.gate.inj h)] at hcard
  -- Conjunct 6: the four gate classes partition all gates (split by obs, then by guess).
  have hG : (G_const c).card + (G_obs c).card + (G_guess c).card + (G_mix c).card = c.size := by
    have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c.size)))
      (fun r => wireUsesObs c (Cslib.Circuits.Wire.gate r))
    have e2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin c.size)).filter
        (fun r => wireUsesObs c (Cslib.Circuits.Wire.gate r)))
      (fun r => wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    have e3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin c.size)).filter
        (fun r => ¬wireUsesObs c (Cslib.Circuits.Wire.gate r)))
      (fun r => wireUsesGuess c (Cslib.Circuits.Wire.gate r))
    simp only [Finset.filter_filter] at e2 e3
    rw [Finset.card_univ, Fintype.card_fin] at e1
    unfold G_const G_obs G_guess G_mix
    omega
  -- Conjunct 1: with nonempty supports, every output uses obs or guess bits, so the three
  -- output classes cover all 64 outputs.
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
  -- Conjunct 2: mixed outputs inject into mixed gates.
  have hmix : (S_mix c).card ≤ (G_mix c).card := hinject _ _ hmixShape
  -- Conjunct 5: a high obs-only output cannot be an obs input (by `hlow`), so it is a `G_obs` gate.
  have hTgate : ∀ k ∈ (S_obs c).filter (fun k => 4 ≤ k.val),
      ∃ r ∈ G_obs c, c.outputs k = Cslib.Circuits.Wire.gate r := by
    intro k hk
    obtain ⟨hkS, hk4⟩ := Finset.mem_filter.mp hk
    rcases hobsShape k hkS with ⟨i, hi⟩ | hgate
    · exfalso
      have hlt := hlow k (Fin.castAdd D i) hi (by simp)
      omega
    · exact hgate
  -- Conjunct 3: `c.outputs` maps the high obs-only outputs injectively into `G_obs` gates.
  have hT : ((S_obs c).filter (fun k => 4 ≤ k.val)).card ≤ (G_obs c).card :=
    hinject _ _ hTgate
  -- Conjunct 4: split `S_obs` at bit 4; the low part sits inside the four bits below 4.
  have hobsT : (S_obs c).card ≤ 4 + ((S_obs c).filter (fun k => 4 ≤ k.val)).card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := S_obs c)
      (fun k : Fin 64 => 4 ≤ k.val)
    have hsub : (S_obs c).filter (fun k : Fin 64 => ¬ 4 ≤ k.val) ⊆
        Finset.univ.filter (fun k : Fin 64 => k.val < 4) := by
      intro k hk
      have := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩
    have hlow4 : (Finset.univ.filter (fun k : Fin 64 => k.val < 4)).card = 4 := by
      rw [Fin.card_filter_val_lt]; rfl
    have := Finset.card_le_card hsub
    omega
  exact ⟨hsum, hmix, hT, hobsT, hTgate, hG⟩
-- [END_PROOF]