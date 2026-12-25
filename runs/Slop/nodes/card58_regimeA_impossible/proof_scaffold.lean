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
theorem card58_regimeA_impossible (obs : u64 → u64) (hobs : DecObsProps obs) (rs : List ℕ)
    (c : Gf2Circuit (64 + digitWidth rs) 64) (hinv : CircuitInverts obs rs c)
    (hinj : Function.Injective c.outputs) (hguessD : (S_guess c).card = digitWidth rs)
    (hobsSet : S_obs c = ({0, 1, 2, 3, 4} : Finset (Fin 64)))
    (hGobs : (G_obs c).card = 1) (hGguess : (G_guess c).card = 0)
    (hGmix : (G_mix c).card = 1) (hSmix : (S_mix c).card = 1) : False :=
by
  classical
  -- Step 1: the inverting guess and the values it forces on output and obs-input wires.
  choose g hg using hinv
  have hout : ∀ (k : Fin 64) (w : u64),
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (c.outputs k) = w.getLsbD k.val := by
    intro k w
    have hbit := congrArg (fun bv : u64 => bv.getLsbD k.val) (hg w)
    simp only [BitVec.getLsbD_ofFnLE, k.isLt, ↓reduceDIte] at hbit
    exact hbit
  have hobsIn : ∀ (i : Fin (64 + digitWidth rs)), i.val < 64 → ∀ w : u64,
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Cslib.Circuits.Wire.input i) =
        (obs w).getLsbD i.val := by
    intro i hi w
    rw [Cslib.Circuits.Program.trace_input]
    have hi' : i = Fin.castAdd (digitWidth rs) (⟨i.val, hi⟩ : Fin 64) := Fin.ext rfl
    rw [hi', inputWires_castAdd]
    rfl
  have hsupIn : ∀ i : Fin (64 + digitWidth rs),
      c.program.wireSupport (Cslib.Circuits.Wire.input i) = {i} :=
    fun i => Cslib.Circuits.Program.wireSupport_input _ i
  -- Step 2: the singleton classes.
  obtain ⟨rm, hrm⟩ := Finset.card_eq_one.mp hGmix
  obtain ⟨ro, hro⟩ := Finset.card_eq_one.mp hGobs
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hSmix
  have hGg : G_guess c = ∅ := Finset.card_eq_zero.mp hGguess
  have h5 : ∀ k : Fin 64, k ∉ S_obs c → 5 ≤ k.val := by
    have hlow : ∀ k : Fin 64, k ∉ ({0, 1, 2, 3, 4} : Finset (Fin 64)) → 5 ≤ k.val := by decide
    intro k hk
    rw [hobsSet] at hk
    exact hlow k hk
  have hgateGuess : ∀ r : Fin c.size, wireUsesGuess c (Cslib.Circuits.Wire.gate r) → r = rm := by
    intro r hr
    by_cases ho : wireUsesObs c (Cslib.Circuits.Wire.gate r)
    · have hmem : r ∈ G_mix c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hr⟩
      rw [hrm] at hmem
      exact Finset.mem_singleton.mp hmem
    · have hmem : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hr⟩
      rw [hGg] at hmem
      exact absurd hmem (Finset.notMem_empty _)
  have hgateObs : ∀ r : Fin c.size, wireUsesObs c (Cslib.Circuits.Wire.gate r) →
      ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate r) → r = ro := by
    intro r ho hng
    have hmem : r ∈ G_obs c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hng⟩
    rw [hro] at hmem
    exact Finset.mem_singleton.mp hmem
  -- Step 3: the mixed output `b` is the wire of the mixed gate `rm`, and `b ≥ 5`.
  have hbmem : b ∈ S_mix c := by rw [hb]; exact Finset.mem_singleton_self b
  obtain ⟨hbO, hbG⟩ := (Finset.mem_filter.mp hbmem).2
  have hbout : c.outputs b = Cslib.Circuits.Wire.gate rm := by
    cases hob : c.outputs b with
    | input idx =>
      exfalso
      rw [hob] at hbO hbG
      obtain ⟨i, hi, hlt⟩ := hbO
      obtain ⟨i', hi', hge⟩ := hbG
      rw [hsupIn, Finset.mem_singleton] at hi hi'
      subst hi hi'
      omega
    | gate r =>
      rw [hob] at hbG
      rw [hgateGuess r hbG]
  have hb5 : 5 ≤ b.val := h5 b (fun h => (Finset.mem_filter.mp h).2.2 hbG)
  -- Step 4: output 4 is not an obs input, so it is the obs gate `ro`, whose value is `w_4`.
  have h4mem : (4 : Fin 64) ∈ S_obs c := by rw [hobsSet]; decide
  have h4val : ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w))
      (Cslib.Circuits.Wire.gate ro) = w.getLsbD 4 := by
    obtain ⟨h4O, h4G⟩ := (Finset.mem_filter.mp h4mem).2
    cases ho4 : c.outputs 4 with
    | input idx =>
      exfalso
      rw [ho4] at h4O
      obtain ⟨i, hi, hlt⟩ := h4O
      rw [hsupIn, Finset.mem_singleton] at hi
      subst hi
      obtain ⟨r, hr⟩ := hobs.ne_w4_B0 ⟨i.val, hlt⟩
      apply hr
      have h := hout 4 (BitVec.ofNat 64 r.val)
      rw [ho4, hobsIn i hlt] at h
      exact h
    | gate r =>
      rw [ho4] at h4O h4G
      obtain rfl := hgateObs r h4O h4G
      intro w
      have h := hout 4 w
      rw [ho4] at h
      exact h
  -- Step 5: every guess input wire is the output wire of some guess-only output (pigeonhole).
  have hcover : ∀ j : Fin (digitWidth rs), ∃ m ∈ S_guess c,
      c.outputs m = Cslib.Circuits.Wire.input (Fin.natAdd 64 j) := by
    have hsub : (S_guess c).image c.outputs ⊆
        (Finset.univ : Finset (Fin (digitWidth rs))).image
          (fun j => (Cslib.Circuits.Wire.input (Fin.natAdd 64 j) :
            Cslib.Circuits.Wire (64 + digitWidth rs) c.size)) := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hmO, hmG⟩ := (Finset.mem_filter.mp hm).2
      cases hom : c.outputs m with
      | input idx =>
        rw [hom] at hmG
        obtain ⟨i, hi, hge⟩ := hmG
        rw [hsupIn, Finset.mem_singleton] at hi
        subst hi
        refine Finset.mem_image.mpr ⟨⟨i.val - 64, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1
        exact Fin.ext (by simp [Fin.natAdd]; omega)
      | gate r =>
        exfalso
        rw [hom] at hmO hmG
        have hmem : r ∈ G_guess c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmO, hmG⟩
        rw [hGg] at hmem
        exact Finset.notMem_empty _ hmem
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, hguessD]
      exact Finset.card_image_le.trans (by simp))
    intro j
    have hj : (Cslib.Circuits.Wire.input (Fin.natAdd 64 j) :
        Cslib.Circuits.Wire (64 + digitWidth rs) c.size) ∈ (S_guess c).image c.outputs := by
      rw [heq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    obtain ⟨m, hm, hmj⟩ := Finset.mem_image.mp hj
    exact ⟨m, hm, hmj⟩
  -- Step 6: a gate read by line `r` of a program is strictly earlier than `r`.
  have hord : ∀ {n gc : ℕ} (p : Cslib.Circuits.Program gf2Sig n gc) (r j : Fin gc),
      (∃ k, (p.lines r).wires k = Cslib.Circuits.Wire.gate j) → j.val < r.val := by
    intro n gc p
    induction p with
    | empty => intro r; exact r.elim0
    | gate p line ih =>
      intro r j hj
      induction r using Fin.lastCases with
      | last =>
        rw [Cslib.Circuits.Program.lines_gate_last] at hj
        obtain ⟨k, hk⟩ := hj
        change Cslib.Circuits.Wire.Renaming.castSucc.apply (line.wires k) = _ at hk
        rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at hk
        cases hlk : line.wires k with
        | input i => rw [hlk, Cslib.Circuits.Wire.castSucc_input] at hk; cases hk
        | gate j' =>
          rw [hlk, Cslib.Circuits.Wire.castSucc_gate] at hk
          cases hk
          simp
      | cast r =>
        rw [Cslib.Circuits.Program.lines_gate_castSucc] at hj
        obtain ⟨k, hk⟩ := hj
        change Cslib.Circuits.Wire.Renaming.castSucc.apply ((p.lines r).wires k) = _ at hk
        rw [Cslib.Circuits.Wire.Renaming.castSucc_apply] at hk
        cases hlk : (p.lines r).wires k with
        | input i => rw [hlk, Cslib.Circuits.Wire.castSucc_input] at hk; cases hk
        | gate j' =>
          rw [hlk, Cslib.Circuits.Wire.castSucc_gate] at hk
          cases hk
          simpa using ih r j' ⟨k, hlk⟩
  -- Step 7: classification of a wire feeding the mixed gate.
  have hclass : ∀ u : Cslib.Circuits.Wire (64 + digitWidth rs) c.size,
      (∀ j : Fin c.size, u = Cslib.Circuits.Wire.gate j → j.val < rm.val) →
      (¬ wireUsesObs c u ∧ ∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ b ∧
          ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u = w.getLsbD m.val) ∨
      (¬ wireUsesGuess c u ∧ (wireUsesObs c u →
          (∃ i : Fin 64, ∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u =
              (obs w).getLsbD i.val) ∨
          (∀ w : u64, c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u = w.getLsbD 4))) := by
    intro u hu
    cases u with
    | input idx =>
      by_cases hidx : idx.val < 64
      · right
        refine ⟨?_, fun _ => Or.inl ⟨⟨idx.val, hidx⟩, fun w => hobsIn idx hidx w⟩⟩
        rintro ⟨i, hi, hge⟩
        rw [hsupIn, Finset.mem_singleton] at hi
        subst hi
        omega
      · left
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, hlt⟩
          rw [hsupIn, Finset.mem_singleton] at hi
          subst hi
          omega
        · obtain ⟨m, hmS, hm⟩ := hcover ⟨idx.val - 64, by omega⟩
          have hidx' : Fin.natAdd 64 (⟨idx.val - 64, by omega⟩ : Fin (digitWidth rs)) = idx :=
            Fin.ext (by simp [Fin.natAdd]; omega)
          rw [hidx'] at hm
          refine ⟨m, h5 m ?_, ?_, fun w => ?_⟩
          · intro hmO
            exact (Finset.mem_filter.mp hmS).2.1 (Finset.mem_filter.mp hmO).2.1
          · intro hmb
            rw [hmb, hbout] at hm
            cases hm
          · rw [← hm]; exact hout m w
    | gate j =>
      have hj := hu j rfl
      have hnG : ¬ wireUsesGuess c (Cslib.Circuits.Wire.gate j) := by
        intro h
        have := hgateGuess j h
        subst this
        omega
      right
      refine ⟨hnG, fun hO => Or.inr ?_⟩
      obtain rfl := hgateObs j hO hnG
      exact h4val
  -- Step 8: the Boolean identities `w_b = w_m op Y` are refuted by single test words.
  have hbit_twoPow : ∀ k : ℕ, (BitVec.twoPow 64 b.val).getLsbD k = decide (b.val = k) := by
    intro k; simp [BitVec.getLsbD_twoPow, b.isLt]
  have hbit_low : ∀ (r : Fin 16) (k : ℕ), 4 ≤ k → (BitVec.ofNat 64 r.val).getLsbD k = false := by
    intro r k hk
    rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow, Bool.and_false]
    calc r.val < 16 := r.isLt
      _ = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hcloseAnd : ∀ m : Fin 64, m ≠ b → ∀ Y : u64 → Bool,
      ¬ ∀ w : u64, w.getLsbD b.val = (w.getLsbD m.val && Y w) := by
    intro m hmb Y h
    have hne : b.val ≠ m.val := fun e => hmb (Fin.ext e).symm
    have h' := h (BitVec.twoPow 64 b.val)
    simp only [hbit_twoPow] at h'
    simp [hne] at h'
  have hcloseXor : ∀ m : Fin 64, 5 ≤ m.val → m ≠ b → ∀ Y : u64 → Bool,
      ((∃ i : Fin 64, ∀ w : u64, Y w = (obs w).getLsbD i.val) ∨ (∀ w : u64, Y w = w.getLsbD 4)) →
      ¬ ∀ w : u64, w.getLsbD b.val = (w.getLsbD m.val ^^ Y w) := by
    intro m hm5 hmb Y hY h
    rcases hY with ⟨i, hi⟩ | h4
    · obtain ⟨r, hr⟩ := hobs.not_zero_B0_16 i
      have h' := h (BitVec.ofNat 64 r.val)
      rw [hbit_low r _ (by omega), hbit_low r _ (by omega), hi, hr] at h'
      simp at h'
    · have hne : b.val ≠ m.val := fun e => hmb (Fin.ext e).symm
      have hne4 : b.val ≠ 4 := by omega
      have h' := h (BitVec.twoPow 64 b.val)
      rw [h4] at h'
      simp only [hbit_twoPow] at h'
      simp [hne, hne4] at h'
  -- Step 9: one wire of the mixed gate is a guess input, the other supplies the obs dependence.
  have hfinish : ∀ (u0 u1 : Cslib.Circuits.Wire (64 + digitWidth rs) c.size)
      (op : Bool → Bool → Bool), (op = Bool.xor ∨ op = Bool.and) →
      (∀ j : Fin c.size, u0 = Cslib.Circuits.Wire.gate j → j.val < rm.val) →
      (∀ j : Fin c.size, u1 = Cslib.Circuits.Wire.gate j → j.val < rm.val) →
      (wireUsesObs c u0 ∨ wireUsesObs c u1) → (wireUsesGuess c u0 ∨ wireUsesGuess c u1) →
      (∀ w : u64, w.getLsbD b.val =
        op (c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u0)
          (c.program.trace gf2Interp (inputWires rs (obs w) (g w)) u1)) → False := by
    intro u0 u1 op hop h0 h1 hO hG hrel
    rcases hclass u0 h0 with ⟨hn0, m, hm5, hmb, hm⟩ | ⟨hn0, hy0⟩ <;>
      rcases hclass u1 h1 with ⟨hn1, m', hm5', hmb', hm'⟩ | ⟨hn1, hy1⟩
    · rcases hO with h | h
      · exact hn0 h
      · exact hn1 h
    · have hY := hy1 (hO.resolve_left hn0)
      rcases hop with rfl | rfl
      · exact hcloseXor m hm5 hmb _ hY (fun w => by rw [hrel w, hm w])
      · exact hcloseAnd m hmb _ (fun w => by rw [hrel w, hm w])
    · have hY := hy0 (hO.resolve_right hn1)
      rcases hop with rfl | rfl
      · exact hcloseXor m' hm5' hmb' _ hY (fun w => by rw [hrel w, hm' w, Bool.xor_comm])
      · exact hcloseAnd m' hmb' _ (fun w => by rw [hrel w, hm' w, Bool.and_comm])
    · rcases hG with h | h
      · exact hn0 h
      · exact hn1 h
  -- Step 10: decompose the mixed gate `rm` through its line.
  have hsplit2 : ∀ (wires : Fin 2 → Cslib.Circuits.Wire (64 + digitWidth rs) c.size)
      (Q : Fin (64 + digitWidth rs) → Prop),
      (∃ i ∈ Finset.univ.biUnion (fun k => c.program.wireSupport (wires k)), Q i) →
      (∃ i ∈ c.program.wireSupport (wires 0), Q i) ∨ (∃ i ∈ c.program.wireSupport (wires 1), Q i) := by
    intro wires Q ⟨i, hi, hq⟩
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hi
    fin_cases k
    · exact Or.inl ⟨i, hk, hq⟩
    · exact Or.inr ⟨i, hk, hq⟩
  have hrmMem : rm ∈ G_mix c := by rw [hrm]; exact Finset.mem_singleton_self _
  obtain ⟨hrmO, hrmG⟩ := (Finset.mem_filter.mp hrmMem).2
  have hbV : ∀ w : u64, w.getLsbD b.val =
      c.program.trace gf2Interp (inputWires rs (obs w) (g w)) (Cslib.Circuits.Wire.gate rm) := by
    intro w; rw [← hbout]; exact (hout b w).symm
  have hval : ∀ x : Fin (64 + digitWidth rs) → Bool,
      c.program.trace gf2Interp x (Cslib.Circuits.Wire.gate rm) =
        gf2Interp (c.program.lines rm).op
          (fun k => c.program.trace gf2Interp x ((c.program.lines rm).wires k)) :=
    fun x => (c.program.lines_eval gf2Interp x rm).symm
  have hsupp : c.program.wireSupport (Cslib.Circuits.Wire.gate rm) =
      Finset.univ.biUnion (fun k => c.program.wireSupport ((c.program.lines rm).wires k)) :=
    (c.program.lines_eval _ _ rm).symm
  have hordrm : ∀ j, (∃ k, (c.program.lines rm).wires k = Cslib.Circuits.Wire.gate j) →
      j.val < rm.val := hord c.program rm
  change ∃ i ∈ c.program.wireSupport (Cslib.Circuits.Wire.gate rm), i.val < 64 at hrmO
  change ∃ i ∈ c.program.wireSupport (Cslib.Circuits.Wire.gate rm), 64 ≤ i.val at hrmG
  rw [hsupp] at hrmO hrmG
  generalize c.program.lines rm = L at hval hrmO hrmG hordrm
  obtain ⟨op, wires⟩ := L
  cases op with
  | const bb =>
    obtain ⟨i, hi, -⟩ := hrmO
    obtain ⟨k, -, -⟩ := Finset.mem_biUnion.mp hi
    exact k.elim0
  | xor =>
    exact hfinish (wires 0) (wires 1) Bool.xor (Or.inl rfl)
      (fun j hj => hordrm j ⟨0, hj⟩) (fun j hj => hordrm j ⟨1, hj⟩)
      (hsplit2 wires _ hrmO) (hsplit2 wires _ hrmG) (fun w => (hbV w).trans (hval _))
  | and =>
    exact hfinish (wires 0) (wires 1) Bool.and (Or.inr rfl)
      (fun j hj => hordrm j ⟨0, hj⟩) (fun j hj => hordrm j ⟨1, hj⟩)
      (hsplit2 wires _ hrmO) (hsplit2 wires _ hrmG) (fun w => (hbV w).trans (hval _))
-- [END_PROOF]