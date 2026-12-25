-- [START_IMMUTABLE_CONTEXT]
import Minecraft.Decoration.Definition
import Minecraft.Decoration.SeedSpace
import Minecraft.Computability.Reconstructor
import Minecraft.Computability.Unranker
set_option maxHeartbeats 4000000

/-!
# Context & Guidance for Proving the Uniform 3-Gate Lower Bound

A complete proof for the fixed coordinate pair `(chunkX, chunkZ) = (1, 0)`
(`¬ DecorationSeedTheorem 1 0 3 (2 ^ 58)`) establishes a clean architecture you can
reuse as a template:
- LUT-to-GF(2) simulation (`ConcreteUFast → Gf2Circuit` of size `≤ 3`),
- Syntactic wire-support partitioning (`Program.wireSupport` into const / obs / guess / mixed),
- Mixed-radix `digitBits` bijectivity (`rs.prod = 2 ^ M`) and all-ones capacity forcing
  (`rs.prod ≤ 2 ^ (M + 1)`),
- An abstract observation interface (`DecObsProps obs`) that decouples the cryptographic
  properties of `decorationSeed` from the circuit lower bound.

When moving from `(1, 0)` to general `(chunkX, chunkZ)` with `NotEvenChunkCoords`,
keep three structural differences in mind:
1. **Keep the `DecObsProps` separation.** Cleanly separate the circuit + mixed-radix
   lower bound from the arithmetic/cryptographic properties of `decorationSeed · chunkX chunkZ`.
2. **Both-odd `(chunkX, chunkZ)` gives 5 free obs bits (`o_0..o_4 = w_0..w_4`).**
   Unlike `(1, 0)` (where `o_4 = !w_4` costs 2 gates), when both coordinates are odd
   `16 * (chunkX + chunkZ)` has bit 4 = `0`, leaving all 3 gates free for obs-only and
   mixed combinations — so the circuit case analysis and mixed-radix forcing bounds must
   be strengthened beyond `(1, 0)` (including general 3-gate obs-only formulas and the
   `|S_guess| = 56` regime).
3. **Do NOT try to copy-paste the finite 64-seed `decide` trick to universal `(chunkX, chunkZ)`.**
   Evaluating `decorationSeed` on 64 concrete seeds via `decide` only certifies a *fixed*
   `(chunkX, chunkZ)`. Proving the observation properties uniformly over `WorldBorder`
   (or unrestricted `u64 × u64`) requires a fundamentally different uniform argument over
   `(16 * chunkX * a(w) + 16 * chunkZ * b(w)) ^^^ w`. If you hit a genuine mathematical
   barrier on uniform certification, report it clearly rather than spinning on naive
   `decide` / `bv_decide` attempts.
-/

/-- Stepping Stone 1 (isolates the harder "both odd" circuit combinatorics):
When `chunkX = 1, chunkZ = 1`, `o_0..o_4 = w_0..w_4` with 0 gates, leaving all
3 gates free for obs-only/mixed combinations (including `|S_guess| = 56`), while
still permitting a finite seed certificate for `decorationSeed · 1 1`. -/
-- [END_IMMUTABLE_CONTEXT]

-- [START_DEFINITIONS]
def seedBot (k : Fin 32) : u64 :=
  BitVec.ofNat 64 k.val

def seedTop (k : Fin 32) : u64 :=
  (BitVec.allOnes 64 <<< 5) ||| BitVec.ofNat 64 k.val

def seed64 (s : Fin 64) : u64 :=
  if h : s.val < 32 then seedBot ⟨s.val, h⟩
  else seedTop ⟨s.val - 32, by omega⟩

def obsVec64 (obs : u64 → u64) (i : Fin 64) : u64 :=
  BitVec.ofFnLE fun s : Fin 64 => (obs (seed64 s)).getLsbD i.val

def targetVec64 : u64 :=
  BitVec.ofFnLE fun s : Fin 64 => decide (32 ≤ s.val)

structure DecObsProps (obs : u64 → u64) : Prop where
  low5 : ∀ (w : u64) (j : Fin 5), (obs w).getLsbD j.val = w.getLsbD j.val
  pair_surj_top : ∀ (a b : Fin 64), a ≠ b → ∀ (p q : Bool),
    ∃ k : Fin 32, (obs (seedTop k)).getLsbD a.val = p ∧ (obs (seedTop k)).getLsbD b.val = q
  pair_surj_bot : ∀ (a b : Fin 64), a ≠ b → ∀ (p q : Bool),
    ∃ k : Fin 32, (obs (seedBot k)).getLsbD a.val = p ∧ (obs (seedBot k)).getLsbD b.val = q
  subcube_nonconst_top : ∀ (b : Fin 5) (a : Fin 64), a.val ≠ b.val → ∀ (p : Bool),
    ∃ k : Fin 32, (seedTop k).getLsbD b.val = true ∧ (obs (seedTop k)).getLsbD a.val = p
  no_small_affine64 : ∀ (S : Finset (Fin 64)), S.card ≤ 4 → ∀ (c useT : Bool),
    (S.Nonempty ∨ c = true ∨ useT = true) →
    S.fold (· ^^^ · : u64 → u64 → u64) (0 : u64) (obsVec64 obs) ^^^
      (if c then BitVec.allOnes 64 else 0) ^^^
      (if useT then targetVec64 else 0) ≠ 0
  no_quad_xor_target64 : ∀ (a b c d : Fin 64),
    ((obsVec64 obs a &&& obsVec64 obs b) ^^^ obsVec64 obs c ^^^ obsVec64 obs d) ≠ targetVec64
  no_xor_imply : ∀ (j m : Fin 64), 5 ≤ j.val → 5 ≤ m.val → j ≠ m →
    ∀ (a : Fin 64) (p : Bool),
    ∃ w : u64, w.getLsbD j.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD a.val = p

def allOnesFiber (rs : List Nat) (S : Finset (Fin (digitWidth rs))) : Finset (Fin rs.prod) :=
  Finset.univ.filter fun g => ∀ i ∈ S, digitBits rs g i = true

def isLocallyMixed {n g : Nat} (p : Cslib.Circuits.Program gf2Sig n g)
    (isObs : Fin n → Prop) (ℓ : Fin g) : Prop :=
  ∃ (a : Fin (gf2Sig.Arity (p.lines ℓ).op)) (x : Fin n),
    (p.lines ℓ).wires a = Cslib.Circuits.Wire.input x ∧ isObs x
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
lemma decObsProps_1_1 : DecObsProps (decorationObs 1 1) := sorry

lemma mixedRadix_allOnes_fiber_structure
    (rs : List Nat) (S : Finset (Fin (digitWidth rs)))
    (hsurj : Function.Surjective fun g : Fin rs.prod => fun i : S => digitBits rs g i.1) :
    let F₁ := allOnesFiber rs S
    let k := F₁.card
    1 ≤ k ∧
    2 ^ S.card * k ≤ rs.prod ∧
    (∀ B : Nat, rs.prod = 2 ^ B → digitWidth rs = B ∧ 2 ^ S.card * k = 2 ^ B) ∧
    (k = 1 → ∀ g ∈ F₁, ∀ d : Fin (digitWidth rs), d ∉ S → digitBits rs g d = false) ∧
    (k = 2 → ∃ d₁ : Fin (digitWidth rs), d₁ ∉ S ∧
      ∀ g ∈ F₁, ∀ d : Fin (digitWidth rs), d ∉ S → d ≠ d₁ → digitBits rs g d = false) ∧
    (k = 3 → ∃ d₁ d₂ : Fin (digitWidth rs), d₁ ≠ d₂ ∧ d₁ ∉ S ∧ d₂ ∉ S ∧
      ∀ g ∈ F₁,
        (∀ d : Fin (digitWidth rs), d ∉ S → d ≠ d₁ → d ≠ d₂ → digitBits rs g d = false) ∧
        ¬ (digitBits rs g d₁ = true ∧ digitBits rs g d₂ = true)) := sorry

lemma no_three_gate_single_bit_match
    (obs : u64 → u64) (hobs : DecObsProps obs)
    {n g : Nat} (hg : g ≤ 3)
    (p : Cslib.Circuits.Program gf2Sig n g)
    (out : Cslib.Circuits.Wire n g)
    (jStar : Fin 64) (hj : 5 ≤ jStar.val)
    (env : u64 → Fin n → Bool)
    (henv : ∀ x ∈ p.wireSupport out,
      (∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ jStar ∧ ∀ w : u64, env w x = w.getLsbD m.val)) :
    ¬ (∀ w : u64, p.trace gf2Interp (env w) out = w.getLsbD jStar.val) := sorry

lemma no_three_gate_m57_k2_obstruction
    (obs : u64 → u64) (hobs : DecObsProps obs)
    {n g : Nat} (hg : g ≤ 3)
    (p : Cslib.Circuits.Program gf2Sig n g)
    (ℓ₁ ℓ₂ : Fin g) (hℓ : ℓ₁ ≠ ℓ₂)
    (j₁ j₂ : Fin 64) (hj₁ : 5 ≤ j₁.val) (hj₂ : 5 ≤ j₂.val) (hj : j₁ ≠ j₂)
    (env : u64 → Fin n → Bool)
    (hrec₁ : ∀ w : u64, p.trace gf2Interp (env w) (.gate ℓ₁) = w.getLsbD j₁.val)
    (hrec₂ : ∀ w : u64, p.trace gf2Interp (env w) (.gate ℓ₂) = w.getLsbD j₂.val)
    (isObs : Fin n → Prop)
    (hobsEnv : ∀ x, isObs x → ∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val)
    (hguess₁ : ∃ x ∈ p.wireSupport (.gate ℓ₁), ¬ isObs x)
    (hguess₂ : ∃ x ∈ p.wireSupport (.gate ℓ₂), ¬ isObs x)
    (hcase :
      ((∀ x, ¬ isObs x →
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
         (∀ k : Fin 32, env (seedTop k) x = false)) ∧
       ((∃ x ∈ p.wireSupport (.gate ℓ₁), isObs x) ∨ (∃ x ∈ p.wireSupport (.gate ℓ₂), isObs x))) ∨
      (∃ e : u64 → Bool, ∀ x, ¬ isObs x →
         (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
         (∀ w : u64, env w x = e w))) :
    False := sorry

lemma no_three_gate_k3_obstruction
    (obs : u64 → u64) (hobs : DecObsProps obs)
    {n : Nat}
    (p : Cslib.Circuits.Program gf2Sig n 3)
    (j : Fin 3 → Fin 64) (hj_inj : Function.Injective j)
    (env : u64 → Fin n → Bool)
    (isObs : Fin n → Prop)
    (hrec : ∀ (w : u64) (ℓ : Fin 3), p.trace gf2Interp (env w) (.gate ℓ) = w.getLsbD (j ℓ).val)
    (hobsEnv : ∀ x, isObs x → ∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val)
    (hguess : ∀ ℓ : Fin 3, ∃ x ∈ p.wireSupport (.gate ℓ), ¬ isObs x)
    (hcase :
      (∃ bStar : Fin 5,
        (∀ ℓ : Fin 3, 5 ≤ (j ℓ).val ∨ (j ℓ).val = bStar.val) ∧
        (((∃ ℓ' : Fin 3, (j ℓ').val = bStar.val) ∧
          (∀ x, ¬ isObs x →
            (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
            (∀ k : Fin 32, env (seedTop k) x = false)) ∧
          (∀ ℓ : Fin 3, isLocallyMixed p isObs ℓ)) ∨
         ((∀ ℓ : Fin 3, 5 ≤ (j ℓ).val) ∧
          (∀ x, ¬ isObs x →
            (∃ m : Fin 64, (5 ≤ m.val ∨ m.val = bStar.val) ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
            (∀ k : Fin 32, (seedTop k).getLsbD bStar.val = true → env (seedTop k) x = false)) ∧
          (∃ (a : Fin (gf2Sig.Arity (p.lines 0).op)) (x : Fin n),
            (p.lines 0).wires a = Cslib.Circuits.Wire.input x ∧ isObs x ∧
            ∃ idx : Fin 64, idx.val ≠ bStar.val ∧ ∀ w : u64, env w x = (obs w).getLsbD idx.val)) ∨
         (∃ e : u64 → Bool, ∀ x, ¬ isObs x →
            (∃ m : Fin 64, (5 ≤ m.val ∨ m.val = bStar.val) ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
            (∀ w : u64, env w x = e w)))) ∨
      ((∀ ℓ : Fin 3, 5 ≤ (j ℓ).val) ∧
        (((∃ ℓ₁ ℓ₂ : Fin 3, ℓ₁ ≠ ℓ₂ ∧ isLocallyMixed p isObs ℓ₁ ∧ isLocallyMixed p isObs ℓ₂) ∧
          (∃ e₁ e₂ : u64 → Bool,
            (∀ k : Fin 32, ¬ (e₁ (seedTop k) = true ∧ e₂ (seedTop k) = true)) ∧
            ∀ x, ¬ isObs x →
              (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
              (∀ w : u64, env w x = e₁ w) ∨
              (∀ w : u64, env w x = e₂ w) ∨
              (∀ k : Fin 32, env (seedTop k) x = false))) ∨
         ((∃ ℓ₀ : Fin 3, isLocallyMixed p isObs ℓ₀) ∧
          (∃ e₁ e₂ : u64 → Bool, ∀ x, ¬ isObs x →
            (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
            (∀ w : u64, env w x = e₁ w) ∨
            (∀ w : u64, env w x = e₂ w)))))) :
    False := sorry
-- [END_SUBGOALS]

-- [START_PROOF]
theorem decoration_seed_1_1_3_2pow58_impossible :
    ¬ DecorationSeedTheorem 1 1 3 (2 ^ 58) :=
by
  classical
  rintro ⟨N, hN, R, hdec⟩
  have hufast : ConcreteUFast u64 3 N 64 R.reconstruct :=
    circuitDecoder_bitVec_iff.mp hdec
  obtain ⟨rs, hrs, c, hc_size, heval⟩ := concreteUFast_gf2Fast hufast
  have hrs_le : rs.prod ≤ 2 ^ 58 := hrs.le.trans hN
  let obs : u64 → u64 := decorationObs 1 1
  have hobs : DecObsProps obs := decObsProps_1_1
  let D : Nat := digitWidth rs
  let witness : u64 → Fin rs.prod := fun w => (R.witness w).cast hrs.symm
  let env : u64 → Fin (64 + D) → Bool := fun w => inputWires rs (obs w) (witness w)
  let isObs : Fin (64 + D) → Prop := fun x => x.val < 64
  have hrec : ∀ (w : u64) (j : Fin 64),
      c.program.trace gf2Interp (env w) (c.outputs j) = w.getLsbD j.val := by
    intro w j
    have h1 := congrArg (fun v : u64 => v.getLsbD j.val) (heval (obs w) (witness w))
    rw [BitVec.getLsbD_ofFnLE] at h1
    simp only [j.isLt, ↓reduceDIte] at h1
    have hcast : (witness w).cast hrs = R.witness w := by
      ext
      rfl
    rw [hcast, R.complete w] at h1
    exact h1
  have hobsEnv : ∀ x : Fin (64 + D), isObs x →
      ∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val := by
    intro x hx
    let i : Fin 64 := ⟨x.val, hx⟩
    refine ⟨i, fun w => ?_⟩
    have hx' : x = Fin.castAdd D i := Fin.ext rfl
    rw [hx']
    exact inputWires_castAdd rs (obs w) (witness w) i
  have hguessEnv : ∀ (x : Fin (64 + D)) (hx : ¬ isObs x),
      ∃ d : Fin D, x = Fin.natAdd 64 d ∧ ∀ w : u64, env w x = digitBits rs (witness w) d := by
    intro x hx
    have hge : 64 ≤ x.val := Nat.not_lt.mp hx
    let d : Fin D := ⟨x.val - 64, by omega⟩
    have hx' : x = Fin.natAdd 64 d := by
      ext
      simp [d]
      omega
    exact ⟨d, hx', fun w => by rw [hx']; exact inputWires_natAdd rs (obs w) (witness w) d⟩
  -- Output injectivity
  have hout_inj : Function.Injective c.outputs := by
    intro j₁ j₂ hjeq
    by_contra hne
    let w : u64 := BitVec.twoPow 64 j₁.val
    have h1 := hrec w j₁
    have h2 := hrec w j₂
    rw [hjeq] at h1
    have hw1 : w.getLsbD j₁.val = true := by
      simp [w, j₁.isLt]
    have hw2 : w.getLsbD j₂.val = false := by
      have hval : j₂.val ≠ j₁.val := fun hv => hne (Fin.ext hv.symm)
      simp [w, hval]
    rw [hw1] at h1
    rw [hw2] at h2
    exact Bool.noConfusion (h1.symm.trans h2)
  -- Helper: seedTop has all bits ≥ 5 set to true
  have hseedTop_hi : ∀ (k : Fin 32) (m : Fin 64), 5 ≤ m.val → (seedTop k).getLsbD m.val = true := by
    intro k m hm
    simp only [seedTop, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    have hlt : m.val < 64 := m.isLt
    have hsub : m.val - 5 < 64 := by omega
    simp [hlt, hm, hsub]
  -- Four-way syntactic partition of Fin 64
  let J_obs : Finset (Fin 64) :=
    Finset.univ.filter fun j => ∀ x ∈ c.program.wireSupport (c.outputs j), isObs x
  let J_dir : Finset (Fin 64) :=
    Finset.univ.filter fun j => ∃ d : Fin D, c.outputs j = Cslib.Circuits.Wire.input (Fin.natAdd 64 d)
  let J_gate : Finset (Fin 64) :=
    Finset.univ.filter fun j =>
      (∃ ℓ : Fin c.size, c.outputs j = Cslib.Circuits.Wire.gate ℓ) ∧
      (∃ x ∈ c.program.wireSupport (c.outputs j), ¬ isObs x)
  let J_pgate : Finset (Fin 64) :=
    J_gate.filter fun j => ∀ x ∈ c.program.wireSupport (c.outputs j), ¬ isObs x
  let J_mixed : Finset (Fin 64) :=
    J_gate.filter fun j => ∃ x ∈ c.program.wireSupport (c.outputs j), isObs x
  let J_guess : Finset (Fin 64) := J_dir ∪ J_pgate
  have hdisj_obs_dir : Disjoint J_obs J_dir := by
    rw [Finset.disjoint_left]
    intro j hj_obs hj_dir
    simp only [J_obs, J_dir, Finset.mem_filter, Finset.mem_univ, true_and] at hj_obs hj_dir
    obtain ⟨d, hd⟩ := hj_dir
    have hmem : Fin.natAdd 64 d ∈ c.program.wireSupport (c.outputs j) := by
      rw [hd, Cslib.Circuits.Program.wireSupport_input]
      simp
    have hlt := hj_obs _ hmem
    simp [isObs] at hlt
  have hdisj_obs_gate : Disjoint J_obs J_gate := by
    rw [Finset.disjoint_left]
    intro j hj_obs hj_gate
    simp only [J_obs, J_gate, Finset.mem_filter, Finset.mem_univ, true_and] at hj_obs hj_gate
    obtain ⟨_, x, hx, hnot⟩ := hj_gate
    exact hnot (hj_obs x hx)
  have hdisj_dir_gate : Disjoint J_dir J_gate := by
    rw [Finset.disjoint_left]
    intro j hj_dir hj_gate
    simp only [J_dir, J_gate, Finset.mem_filter, Finset.mem_univ, true_and] at hj_dir hj_gate
    obtain ⟨d, hd⟩ := hj_dir
    obtain ⟨⟨ℓ, hℓ⟩, _⟩ := hj_gate
    rw [hd] at hℓ
    cases hℓ
  have hunion_all : J_obs ∪ J_dir ∪ J_gate = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    cases hout : c.outputs j with
    | input x =>
      by_cases hx : isObs x
      · left; left
        simp only [J_obs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro y hy
        rw [hout, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hy
        exact hy ▸ hx
      · left; right
        simp only [J_dir, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨d, hd, _⟩ := hguessEnv x hx
        exact ⟨d, hout.trans (congrArg Cslib.Circuits.Wire.input hd)⟩
    | gate ℓ =>
      by_cases hall : ∀ x ∈ c.program.wireSupport (c.outputs j), isObs x
      · left; left
        simp only [J_obs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hall
      · right
        push Not at hall
        simp only [J_gate, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨ℓ, hout⟩, hall⟩
  have hcard_sum : J_obs.card + J_dir.card + J_gate.card = 64 := by
    have hdisj12 : Disjoint (J_obs ∪ J_dir) J_gate :=
      Finset.disjoint_union_left.mpr ⟨hdisj_obs_gate, hdisj_dir_gate⟩
    have h1 := Finset.card_union_of_disjoint hdisj12
    have h2 := Finset.card_union_of_disjoint hdisj_obs_dir
    rw [hunion_all] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hgate_part : J_pgate.card + J_mixed.card = J_gate.card := by
    have hdisj : Disjoint J_pgate J_mixed := by
      rw [Finset.disjoint_left]
      intro j hp hm
      simp only [J_pgate, J_mixed, Finset.mem_filter] at hp hm
      obtain ⟨_, x, hx, hxo⟩ := hm
      exact hp.2 x hx hxo
    have hunion : J_pgate ∪ J_mixed = J_gate := by
      ext j
      simp only [J_pgate, J_mixed, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hj
        by_cases hex : ∃ x ∈ c.program.wireSupport (c.outputs j), isObs x
        · exact Or.inr ⟨hj, hex⟩
        · push Not at hex
          exact Or.inl ⟨hj, hex⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hdisj_dir_pgate : Disjoint J_dir J_pgate :=
    hdisj_dir_gate.mono_right (Finset.filter_subset _ _)
  have hcard_guess : J_guess.card = J_dir.card + J_pgate.card :=
    Finset.card_union_of_disjoint hdisj_dir_pgate
  -- Gate count bound: J_gate.card ≤ c.size ≤ 3
  let gateOf : (j : Fin 64) → j ∈ J_gate → Fin c.size := fun j hj =>
    ((Finset.mem_filter.mp hj).2.1).choose
  have hgateOf_spec : ∀ j (hj : j ∈ J_gate),
      c.outputs j = Cslib.Circuits.Wire.gate (gateOf j hj) := fun j hj =>
    ((Finset.mem_filter.mp hj).2.1).choose_spec
  have hgateOf_inj : ∀ j₁ (h₁ : j₁ ∈ J_gate) j₂ (h₂ : j₂ ∈ J_gate),
      gateOf j₁ h₁ = gateOf j₂ h₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ heq
    apply hout_inj
    rw [hgateOf_spec j₁ h₁, hgateOf_spec j₂ h₂, heq]
  have hK_le_size : J_gate.card ≤ c.size := by
    let img : Finset (Fin c.size) := J_gate.attach.image fun j => gateOf j.1 j.2
    have hcard_eq : img.card = J_gate.card := by
      rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (hgateOf_inj a.1 a.2 b.1 b.2 hab)),
        Finset.card_attach]
    calc J_gate.card = img.card := hcard_eq.symm
      _ ≤ (Finset.univ : Finset (Fin c.size)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = c.size := by simp
  -- Obs-pure bound: J_obs ⊆ {0, 1, 2, 3, 4} via s4
  let Low5 : Finset (Fin 64) := Finset.univ.filter fun j : Fin 64 => j.val < 5
  have hLow5_card : Low5.card = 5 := by decide
  have hJobs_sub : J_obs ⊆ Low5 := by
    intro j hj
    simp only [Low5, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hge' : 5 ≤ j.val := Nat.not_lt.mp hge
    have hmem : ∀ x ∈ c.program.wireSupport (c.outputs j), isObs x :=
      (Finset.mem_filter.mp hj).2
    have henv : ∀ x ∈ c.program.wireSupport (c.outputs j),
        (∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j ∧ ∀ w : u64, env w x = w.getLsbD m.val) :=
      fun x hx => Or.inl (hobsEnv x (hmem x hx))
    exact no_three_gate_single_bit_match obs hobs hc_size c.program (c.outputs j) j hge' env henv
      (fun w => hrec w j)
  have hJobs_le : J_obs.card ≤ 5 := hLow5_card ▸ Finset.card_le_card hJobs_sub
  -- Pure-guess counting bound: J_guess.card ≤ 58
  have hguess_indep : ∀ j ∈ J_guess, ∀ (w : u64),
      c.program.trace gf2Interp (inputWires rs (0 : u64) (witness w)) (c.outputs j) = w.getLsbD j.val := by
    intro j hj w
    rw [← hrec w j]
    apply Cslib.Circuits.Program.trace_congr
    intro x hx
    have hnot : ¬ isObs x := by
      rcases Finset.mem_union.mp hj with hdir | hpg
      · obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hdir).2
        rw [hd, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hx
        rw [hx]
        simp [isObs]
      · exact (Finset.mem_filter.mp hpg).2 x hx
    obtain ⟨d, hd, _⟩ := hguessEnv x hnot
    dsimp only [env]
    rw [hd, inputWires_natAdd, inputWires_natAdd]
  have hsurj_guess : Function.Surjective
      (fun g : Fin rs.prod => fun j : J_guess =>
        c.program.trace gf2Interp (inputWires rs (0 : u64) g) (c.outputs j.1)) := by
    intro α
    let w : u64 := BitVec.ofFnLE fun j : Fin 64 => if h : j ∈ J_guess then α ⟨j, h⟩ else false
    refine ⟨witness w, funext fun j => ?_⟩
    dsimp only
    rw [hguess_indep j.1 j.2 w, BitVec.getLsbD_ofFnLE]
    simp [j.1.isLt, j.2]
  have hguess_pow_le : 2 ^ J_guess.card ≤ rs.prod := by
    have hcard := Fintype.card_le_of_surjective _ hsurj_guess
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hcard
  have hguess_le_58 : J_guess.card ≤ 58 := by
    have hpow : 2 ^ J_guess.card ≤ 2 ^ 58 := hguess_pow_le.trans hrs_le
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  -- Direct-guess wire bijection between J_dir and S_dir
  let dOf : (j : Fin 64) → j ∈ J_dir → Fin D := fun j hj =>
    (Finset.mem_filter.mp hj).2.choose
  have hdOf_spec : ∀ j (hj : j ∈ J_dir),
      c.outputs j = Cslib.Circuits.Wire.input (Fin.natAdd 64 (dOf j hj)) := fun j hj =>
    (Finset.mem_filter.mp hj).2.choose_spec
  have hdOf_inj : ∀ j₁ (h₁ : j₁ ∈ J_dir) j₂ (h₂ : j₂ ∈ J_dir),
      dOf j₁ h₁ = dOf j₂ h₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ heq
    apply hout_inj
    rw [hdOf_spec j₁ h₁, hdOf_spec j₂ h₂, heq]
  have hdOf_eval : ∀ j (hj : j ∈ J_dir) (w : u64),
      digitBits rs (witness w) (dOf j hj) = w.getLsbD j.val := by
    intro j hj w
    have h := hrec w j
    rw [hdOf_spec j hj, Cslib.Circuits.Program.trace_input] at h
    simpa [env, inputWires_natAdd] using h
  let S_dir : Finset (Fin D) := J_dir.attach.image fun j => dOf j.1 j.2
  have hS_card : S_dir.card = J_dir.card := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (hdOf_inj a.1 a.2 b.1 b.2 hab)),
      Finset.card_attach]
  have hS_inv : ∀ d ∈ S_dir, ∃ (m : Fin 64) (hm : m ∈ J_dir),
      dOf m hm = d ∧ ∀ w : u64, digitBits rs (witness w) d = w.getLsbD m.val := by
    intro d hd
    obtain ⟨⟨m, hm⟩, _, hdm⟩ := Finset.mem_image.mp hd
    exact ⟨m, hm, hdm, fun w => by rw [← hdm]; exact hdOf_eval m hm w⟩
  -- Surjectivity onto S_dir → apply s3 (mixedRadix_allOnes_fiber_structure)
  have hsurj_S : Function.Surjective (fun g : Fin rs.prod => fun i : S_dir => digitBits rs g i.1) := by
    intro β
    let w : u64 := BitVec.ofFnLE fun m : Fin 64 =>
      if hm : m ∈ J_dir then
        β ⟨dOf m hm, Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, rfl⟩⟩
      else false
    refine ⟨witness w, funext fun ⟨d, hd⟩ => ?_⟩
    dsimp only
    obtain ⟨m, hm, hdm, hmeval⟩ := hS_inv d hd
    rw [hmeval w, BitVec.getLsbD_ofFnLE]
    simp only [m.isLt, ↓reduceDIte, hm]
    congr 1
    exact Subtype.ext hdm
  obtain ⟨hk_pos, hcap, hpow2, hk1, hk2, hk3⟩ :=
    mixedRadix_allOnes_fiber_structure rs S_dir hsurj_S
  let F₁ : Finset (Fin rs.prod) := allOnesFiber rs S_dir
  let k : Nat := F₁.card
  change 1 ≤ k at hk_pos
  change 2 ^ S_dir.card * k ≤ rs.prod at hcap
  rw [hS_card] at hcap
  -- Helper: DAG property of Program.lines
  have hlines_gate_lt : ∀ {σ : Cslib.Circuits.Signature} {n g : Nat}
      (q : Cslib.Circuits.Program σ n g) (ℓ : Fin g) (a : Fin (σ.Arity (q.lines ℓ).op))
      (ℓ' : Fin g), (q.lines ℓ).wires a = Cslib.Circuits.Wire.gate ℓ' → ℓ'.val < ℓ.val := by
    intro σ n g q
    induction q with
    | empty => intro ℓ; exact ℓ.elim0
    | gate q line ih =>
      intro ℓ
      refine Fin.lastCases ?_ (fun ℓ₀ => ?_) ℓ
      · have hline : (q.gate line).lines (Fin.last _) =
            line.mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply := by
          simp [Cslib.Circuits.Program.lines]
        intro a ℓ' hwire
        revert a hwire
        rw [hline]
        intro a hwire
        change Cslib.Circuits.Wire.Renaming.castSucc.apply (line.wires a) =
          Cslib.Circuits.Wire.gate ℓ' at hwire
        cases hlw : line.wires a with
        | input x =>
          rw [hlw] at hwire
          simp [Cslib.Circuits.Wire.Renaming.apply, Cslib.Circuits.Wire.elim] at hwire
        | gate r =>
          rw [hlw] at hwire
          simp [Cslib.Circuits.Wire.Renaming.castSucc, Cslib.Circuits.Wire.Renaming.apply,
            Cslib.Circuits.Wire.elim] at hwire
          rw [← hwire]
          exact r.isLt
      · have hline : (q.gate line).lines ℓ₀.castSucc =
            (q.lines ℓ₀).mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply := by
          simp [Cslib.Circuits.Program.lines]
        intro a ℓ' hwire
        revert a hwire
        rw [hline]
        intro a hwire
        change Cslib.Circuits.Wire.Renaming.castSucc.apply ((q.lines ℓ₀).wires a) =
          Cslib.Circuits.Wire.gate ℓ' at hwire
        cases hlw : (q.lines ℓ₀).wires a with
        | input x =>
          rw [hlw] at hwire
          simp [Cslib.Circuits.Wire.Renaming.apply, Cslib.Circuits.Wire.elim] at hwire
        | gate r =>
          rw [hlw] at hwire
          simp [Cslib.Circuits.Wire.Renaming.castSucc, Cslib.Circuits.Wire.Renaming.apply,
            Cslib.Circuits.Wire.elim] at hwire
          rw [← hwire]
          exact ih ℓ₀ a r hlw
  -- Arithmetic case split on (J_dir.card, J_obs.card, J_gate.card)
  have hM_le : J_dir.card ≤ 58 := by omega
  have hK_le : J_gate.card ≤ 3 := hK_le_size.trans hc_size
  have hcases :
      J_dir.card = 58 ∨
      (J_dir.card = 57 ∧ J_obs.card = 5 ∧ J_gate.card = 2) ∨
      (J_dir.card = 57 ∧ J_obs.card = 4 ∧ J_gate.card = 3) ∨
      (J_dir.card = 56 ∧ J_obs.card = 5 ∧ J_gate.card = 3) := by omega
  rcases hcases with hM58 | ⟨hM57, hO5, hK2⟩ | ⟨hM57, hO4, hK3⟩ | ⟨hM56, hO5, hK3⟩
  · -- Case 1: M = 58 -> discharge via s4 (no_three_gate_single_bit_match)
    have hrs_eq : rs.prod = 2 ^ 58 := by
      have hge : 2 ^ 58 ≤ rs.prod := by
        calc 2 ^ 58 = 2 ^ 58 * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ J_dir.card * k := by rw [hM58]; exact Nat.mul_le_mul_left _ hk_pos
          _ ≤ rs.prod := hcap
      exact le_antisymm hrs_le hge
    have hD58 : D = 58 := (hpow2 58 hrs_eq).1
    have hS_univ : S_dir = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [hS_card, hM58, hD58]
    -- Find jStar ∈ J_gate with 5 ≤ jStar.val
    let Hi59 : Finset (Fin 64) := Finset.univ.filter fun j : Fin 64 => 5 ≤ j.val
    have hHi59_card : Hi59.card = 59 := by decide
    have hex_jStar : ∃ jStar ∈ J_gate, 5 ≤ jStar.val := by
      by_contra hnone
      push Not at hnone
      have hsub : Hi59 ⊆ J_dir := by
        intro j hj
        have hj5 : 5 ≤ j.val := (Finset.mem_filter.mp hj).2
        have huniv : j ∈ J_obs ∪ J_dir ∪ J_gate := hunion_all ▸ Finset.mem_univ j
        rcases Finset.mem_union.mp huniv with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have hlt : j.val < 5 := (Finset.mem_filter.mp (hJobs_sub h1)).2
            omega
          · exact h2
        · exact absurd (hnone j h3) (by omega)
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨jStar, hjStar_gate, hjStar_hi⟩ := hex_jStar
    have henv58 : ∀ x ∈ c.program.wireSupport (c.outputs jStar),
        (∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val) ∨
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ jStar ∧ ∀ w : u64, env w x = w.getLsbD m.val) := by
      intro x _
      by_cases hx : isObs x
      · exact Or.inl (hobsEnv x hx)
      · obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
        have hdS : d ∈ S_dir := hS_univ ▸ Finset.mem_univ d
        obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
        have hm_ne : m ≠ jStar := by
          intro heq
          subst heq
          exact Finset.disjoint_left.mp hdisj_dir_gate hm_dir hjStar_gate
        by_cases hm5 : m.val < 5
        · left
          refine ⟨m, fun w => ?_⟩
          rw [hdeval w, hmeval w]
          exact (hobs.low5 w ⟨m.val, hm5⟩).symm
        · right
          exact ⟨m, Nat.not_lt.mp hm5, hm_ne, fun w => (hdeval w).trans (hmeval w)⟩
    exact no_three_gate_single_bit_match obs hobs hc_size c.program (c.outputs jStar)
      jStar hjStar_hi env henv58 (fun w => hrec w jStar)
  · -- Case 2: M = 57, |J_obs| = 5, K = 2 -> discharge via s5 (no_three_gate_m57_k2_obstruction)
    have hJobs_eq : J_obs = Low5 :=
      Finset.eq_of_subset_of_card_le hJobs_sub (by omega)
    have hhi_of_not_obs : ∀ m : Fin 64, m ∉ J_obs → 5 ≤ m.val := by
      intro m hm
      rw [hJobs_eq] at hm
      simp only [Low5, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      exact hm
    have hdir_hi : ∀ m ∈ J_dir, 5 ≤ m.val := fun m hm =>
      hhi_of_not_obs m (Finset.disjoint_right.mp hdisj_obs_dir hm)
    have hgate_hi : ∀ m ∈ J_gate, 5 ≤ m.val := fun m hm =>
      hhi_of_not_obs m (Finset.disjoint_right.mp hdisj_obs_gate hm)
    obtain ⟨j₁, j₂, hj_ne, hJgate_eq⟩ := Finset.card_eq_two.mp hK2
    have hj₁_mem : j₁ ∈ J_gate := hJgate_eq ▸ Finset.mem_insert_self j₁ {j₂}
    have hj₂_mem : j₂ ∈ J_gate := hJgate_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
    have hj₁_hi : 5 ≤ j₁.val := hgate_hi j₁ hj₁_mem
    have hj₂_hi : 5 ≤ j₂.val := hgate_hi j₂ hj₂_mem
    let ℓ₁ : Fin c.size := gateOf j₁ hj₁_mem
    let ℓ₂ : Fin c.size := gateOf j₂ hj₂_mem
    have hℓ_ne : ℓ₁ ≠ ℓ₂ := fun h => hj_ne (hgateOf_inj j₁ hj₁_mem j₂ hj₂_mem h)
    have hrec₁ : ∀ w : u64, c.program.trace gf2Interp (env w) (.gate ℓ₁) = w.getLsbD j₁.val := by
      intro w
      rw [← hgateOf_spec j₁ hj₁_mem]
      exact hrec w j₁
    have hrec₂ : ∀ w : u64, c.program.trace gf2Interp (env w) (.gate ℓ₂) = w.getLsbD j₂.val := by
      intro w
      rw [← hgateOf_spec j₂ hj₂_mem]
      exact hrec w j₂
    have hguess₁ : ∃ x ∈ c.program.wireSupport (.gate ℓ₁), ¬ isObs x := by
      rw [← hgateOf_spec j₁ hj₁_mem]
      exact (Finset.mem_filter.mp hj₁_mem).2.2
    have hguess₂ : ∃ x ∈ c.program.wireSupport (.gate ℓ₂), ¬ isObs x := by
      rw [← hgateOf_spec j₂ hj₂_mem]
      exact (Finset.mem_filter.mp hj₂_mem).2.2
    have hk_le2 : k ≤ 2 := by
      have h1 : 2 ^ 57 * k ≤ 2 ^ 57 * 2 := by
        calc 2 ^ 57 * k = 2 ^ J_dir.card * k := by rw [hM57]
          _ ≤ rs.prod := hcap
          _ ≤ 2 ^ 58 := hrs_le
          _ = 2 ^ 57 * 2 := by norm_num
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    have hk_cases : k = 1 ∨ k = 2 := by omega
    have hseedTop_F1 : ∀ t : Fin 32, witness (seedTop t) ∈ F₁ := by
      intro t
      simp only [F₁, allOnesFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      intro d hdS
      obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
      rw [hmeval (seedTop t)]
      exact hseedTop_hi t m (hdir_hi m hm_dir)
    rcases hk_cases with hk_eq1 | hk_eq2
    · -- Subcase k = 1
      have hmixed_pos : 1 ≤ J_mixed.card := by omega
      obtain ⟨jm, hjm⟩ := Finset.card_pos.mp (by omega : 0 < J_mixed.card)
      have hjm_gate : jm ∈ J_gate := (Finset.mem_filter.mp hjm).1
      have hjm_obs : ∃ x ∈ c.program.wireSupport (c.outputs jm), isObs x :=
        (Finset.mem_filter.mp hjm).2
      have hmix_or :
          (∃ x ∈ c.program.wireSupport (.gate ℓ₁), isObs x) ∨
          (∃ x ∈ c.program.wireSupport (.gate ℓ₂), isObs x) := by
        rw [hJgate_eq, Finset.mem_insert, Finset.mem_singleton] at hjm_gate
        rcases hjm_gate with hjm1 | hjm2
        · left
          rw [hjm1] at hjm_obs
          rwa [← hgateOf_spec j₁ hj₁_mem]
        · right
          rw [hjm2] at hjm_obs
          rwa [← hgateOf_spec j₂ hj₂_mem]
      have hnonobs : ∀ x, ¬ isObs x →
          (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
          (∀ t : Fin 32, env (seedTop t) x = false) := by
        intro x hx
        obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
        by_cases hdS : d ∈ S_dir
        · left
          obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
          have hm1 : m ≠ j₁ := fun h =>
            Finset.disjoint_left.mp hdisj_dir_gate hm_dir (h ▸ hj₁_mem)
          have hm2 : m ≠ j₂ := fun h =>
            Finset.disjoint_left.mp hdisj_dir_gate hm_dir (h ▸ hj₂_mem)
          exact ⟨m, hdir_hi m hm_dir, hm1, hm2, fun w => (hdeval w).trans (hmeval w)⟩
        · right
          intro t
          rw [hdeval (seedTop t)]
          exact hk1 hk_eq1 (witness (seedTop t)) (hseedTop_F1 t) d hdS
      exact no_three_gate_m57_k2_obstruction obs hobs hc_size c.program ℓ₁ ℓ₂ hℓ_ne
        j₁ j₂ hj₁_hi hj₂_hi hj_ne env hrec₁ hrec₂ isObs hobsEnv hguess₁ hguess₂
        (Or.inl ⟨hnonobs, hmix_or⟩)
    · -- Subcase k = 2 -> rs.prod = 2 ^ 58, unique d₁ ∉ S_dir
      have hrs_eq : rs.prod = 2 ^ 58 := by
        have hge : 2 ^ 58 ≤ rs.prod := by
          calc 2 ^ 58 = 2 ^ 57 * 2 := by norm_num
            _ = 2 ^ J_dir.card * k := by rw [hM57, hk_eq2]
            _ ≤ rs.prod := hcap
        exact le_antisymm hrs_le hge
      have hD58 : D = 58 := (hpow2 58 hrs_eq).1
      have hdiff_card : (Finset.univ \ S_dir).card = 1 := by
        rw [Finset.card_sdiff]
        simp [hS_card, hM57, hD58]
      obtain ⟨d₁, hd₁_eq⟩ := Finset.card_eq_one.mp hdiff_card
      let e : u64 → Bool := fun w => digitBits rs (witness w) d₁
      have hnonobs : ∀ x, ¬ isObs x →
          (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
          (∀ w : u64, env w x = e w) := by
        intro x hx
        obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
        by_cases hdS : d ∈ S_dir
        · left
          obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
          have hm1 : m ≠ j₁ := fun h =>
            Finset.disjoint_left.mp hdisj_dir_gate hm_dir (h ▸ hj₁_mem)
          have hm2 : m ≠ j₂ := fun h =>
            Finset.disjoint_left.mp hdisj_dir_gate hm_dir (h ▸ hj₂_mem)
          exact ⟨m, hdir_hi m hm_dir, hm1, hm2, fun w => (hdeval w).trans (hmeval w)⟩
        · right
          have hd_mem : d ∈ Finset.univ \ S_dir := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdS⟩
          rw [hd₁_eq, Finset.mem_singleton] at hd_mem
          subst hd_mem
          exact hdeval
      exact no_three_gate_m57_k2_obstruction obs hobs hc_size c.program ℓ₁ ℓ₂ hℓ_ne
        j₁ j₂ hj₁_hi hj₂_hi hj_ne env hrec₁ hrec₂ isObs hobsEnv hguess₁ hguess₂
        (Or.inr ⟨e, hnonobs⟩)
  · -- Case 3: M = 57, |J_obs| = 4, K = 3 -> discharge via s6 (Case 3 branches)
    have hsize3 : c.size = 3 := by omega
    have hK3_main : ∀ (g : Nat) (p : Cslib.Circuits.Program gf2Sig (64 + D) g)
        (outs : Fin 64 → Cslib.Circuits.Wire (64 + D) g),
        g = 3 →
        (∀ w j, p.trace gf2Interp (env w) (outs j) = w.getLsbD j.val) →
        Function.Injective outs →
        (∀ j ∈ J_gate, (∃ ℓ : Fin g, outs j = .gate ℓ) ∧ ∃ x ∈ p.wireSupport (outs j), ¬ isObs x) →
        False := by
      rintro _ p outs rfl hrec_p hout_p hgate_p
      -- Build bijection j : Fin 3 → Fin 64 with outs (j ℓ) = .gate ℓ
      let gOf : (m : Fin 64) → m ∈ J_gate → Fin 3 := fun m hm => (hgate_p m hm).1.choose
      have hgOf_spec : ∀ m (hm : m ∈ J_gate), outs m = .gate (gOf m hm) :=
        fun m hm => (hgate_p m hm).1.choose_spec
      have hgOf_inj : ∀ m₁ (h₁ : m₁ ∈ J_gate) m₂ (h₂ : m₂ ∈ J_gate),
          gOf m₁ h₁ = gOf m₂ h₂ → m₁ = m₂ := by
        intro m₁ h₁ m₂ h₂ heq
        apply hout_p
        rw [hgOf_spec m₁ h₁, hgOf_spec m₂ h₂, heq]
      have hgOf_surj : ∀ ℓ : Fin 3, ∃ (m : Fin 64) (hm : m ∈ J_gate), gOf m hm = ℓ := by
        let img : Finset (Fin 3) := J_gate.attach.image fun m => gOf m.1 m.2
        have himg_eq : img = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (hgOf_inj a.1 a.2 b.1 b.2 hab)),
            Finset.card_attach, hK3]
          simp
        intro ℓ
        have hmem : ℓ ∈ img := himg_eq ▸ Finset.mem_univ ℓ
        obtain ⟨⟨m, hm⟩, _, hml⟩ := Finset.mem_image.mp hmem
        exact ⟨m, hm, hml⟩
      let j : Fin 3 → Fin 64 := fun ℓ => (hgOf_surj ℓ).choose
      have hj_mem : ∀ ℓ : Fin 3, j ℓ ∈ J_gate := fun ℓ => (hgOf_surj ℓ).choose_spec.choose
      have hj_out : ∀ ℓ : Fin 3, outs (j ℓ) = .gate ℓ := by
        intro ℓ
        have h1 := hgOf_spec (j ℓ) (hj_mem ℓ)
        have h2 : gOf (j ℓ) (hj_mem ℓ) = ℓ := (hgOf_surj ℓ).choose_spec.choose_spec
        rwa [h2] at h1
      have hj_inj : Function.Injective j := by
        intro ℓ₁ ℓ₂ heq
        have h := congrArg outs heq
        rw [hj_out ℓ₁, hj_out ℓ₂] at h
        exact Cslib.Circuits.Wire.gate.inj h
      have hrec3 : ∀ (w : u64) (ℓ : Fin 3),
          p.trace gf2Interp (env w) (.gate ℓ) = w.getLsbD (j ℓ).val := by
        intro w ℓ
        rw [← hj_out ℓ]
        exact hrec_p w (j ℓ)
      have hguess3 : ∀ ℓ : Fin 3, ∃ x ∈ p.wireSupport (.gate ℓ), ¬ isObs x := by
        intro ℓ
        rw [← hj_out ℓ]
        exact (hgate_p (j ℓ) (hj_mem ℓ)).2
      -- Find unique bStar : Fin 5 outside J_obs
      have hdiff_low : (Low5 \ J_obs).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJobs_sub, hLow5_card, hO4]
      obtain ⟨b64, hb64_eq⟩ := Finset.card_eq_one.mp hdiff_low
      have hb64_mem : b64 ∈ Low5 \ J_obs := hb64_eq ▸ Finset.mem_singleton_self b64
      have hb64_lt5 : b64.val < 5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb64_mem).1).2
      have hb64_not_obs : b64 ∉ J_obs := (Finset.mem_sdiff.mp hb64_mem).2
      let bStar : Fin 5 := ⟨b64.val, hb64_lt5⟩
      have hnot_obs_cases : ∀ m : Fin 64, m ∉ J_obs → 5 ≤ m.val ∨ m.val = bStar.val := by
        intro m hm
        by_cases hm5 : 5 ≤ m.val
        · exact Or.inl hm5
        · right
          have hmL : m ∈ Low5 \ J_obs :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_le.mp hm5⟩, hm⟩
          rw [hb64_eq, Finset.mem_singleton] at hmL
          simp [bStar, hmL]
      have hj_cases : ∀ ℓ : Fin 3, 5 ≤ (j ℓ).val ∨ (j ℓ).val = bStar.val := fun ℓ =>
        hnot_obs_cases (j ℓ) (Finset.disjoint_right.mp hdisj_obs_gate (hj_mem ℓ))
      have hdir_cases : ∀ m ∈ J_dir, 5 ≤ m.val ∨ m.val = bStar.val := fun m hm =>
        hnot_obs_cases m (Finset.disjoint_right.mp hdisj_obs_dir hm)
      have hdir_ne_j : ∀ m ∈ J_dir, ∀ ℓ : Fin 3, m ≠ j ℓ := fun m hm ℓ heq =>
        Finset.disjoint_left.mp hdisj_dir_gate hm (heq ▸ hj_mem ℓ)
      -- k ∈ {1, 2}
      have hk_le2 : k ≤ 2 := by
        have h1 : 2 ^ 57 * k ≤ 2 ^ 57 * 2 := by
          calc 2 ^ 57 * k = 2 ^ J_dir.card * k := by rw [hM57]
            _ ≤ rs.prod := hcap
            _ ≤ 2 ^ 58 := hrs_le
            _ = 2 ^ 57 * 2 := by norm_num
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with hk_eq1 | hk_eq2
      · -- Subcase k = 1: rs.prod ≠ 2 ^ 58
        have hrs_ne : rs.prod ≠ 2 ^ 58 := by
          intro heq
          have h2 : 2 ^ S_dir.card * k = 2 ^ 58 := (hpow2 58 heq).2
          rw [hS_card, hM57, hk_eq1] at h2
          norm_num at h2
        -- Triangular locally-guess surjectivity: 2 ^ (57 + n_lg) ≤ rs.prod
        let G_lg : Finset (Fin 3) := Finset.univ.filter fun ℓ => ¬ isLocallyMixed p isObs ℓ
        have htri_le : 2 ^ (57 + G_lg.card) ≤ rs.prod := by
          -- Define triangular evaluator F : Fin rs.prod → Fin 3 → Bool
          let evalStep : Fin rs.prod → (ℓ : Fin 3) → ((ℓ' : Fin 3) → ℓ'.val < ℓ.val → Bool) → Bool :=
            fun g ℓ prev =>
              if isLocallyMixed p isObs ℓ then false
              else gf2Interp (p.lines ℓ).op fun a =>
                match hw : (p.lines ℓ).wires a with
                | .input x => if hx : x.val < 64 then false else digitBits rs g ⟨x.val - 64, by omega⟩
                | .gate ℓ' => prev ℓ' (hlines_gate_lt p ℓ a ℓ' hw)
          let F : Fin rs.prod → Fin 3 → Bool := fun g =>
            fun ℓ => WellFounded.fix (InvImage.wf Fin.val Nat.lt_wfRel.wf)
              (fun ℓ' rec => evalStep g ℓ' (fun r hr => rec r hr)) ℓ
          have hF_eq : ∀ g ℓ, F g ℓ = evalStep g ℓ (fun r _ => F g r) := fun g ℓ =>
            WellFounded.fix_eq _ _ ℓ
          let J_lg : Finset (Fin 64) := G_lg.image j
          have hJlg_card : J_lg.card = G_lg.card := Finset.card_image_of_injective _ hj_inj
          have hdisj_dir_lg : Disjoint J_dir J_lg := by
            rw [Finset.disjoint_right]
            intro m hm
            obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.disjoint_right.mp hdisj_dir_gate (hj_mem ℓ)
          let U : Finset (Fin 64) := J_dir ∪ J_lg
          have hU_card : U.card = 57 + G_lg.card := by
            rw [Finset.card_union_of_disjoint hdisj_dir_lg, hM57, hJlg_card]
          have hsurj_U : Function.Surjective (fun g : Fin rs.prod => fun m : U =>
              if hm : m.1 ∈ J_dir then digitBits rs g (dOf m.1 hm)
              else F g ((Finset.mem_image.mp ((Finset.mem_union.mp m.2).resolve_left hm)).choose)) := by
            intro β
            let w : u64 := BitVec.ofFnLE fun m : Fin 64 => if hm : m ∈ U then β ⟨m, hm⟩ else false
            have hF_match : ∀ (ℓ : Fin 3), F (witness w) ℓ = w.getLsbD (j ℓ).val := by
              intro ℓ
              induction ℓ using (InvImage.wf Fin.val Nat.lt_wfRel.wf).induction with
              | h ℓ ih =>
                rw [hF_eq]
                dsimp only [evalStep]
                by_cases hmix : isLocallyMixed p isObs ℓ
                · simp only [hmix, ↓reduceIte]
                  have hnotU : j ℓ ∉ U := by
                    intro hmem
                    rcases Finset.mem_union.mp hmem with hdir | hlg
                    · exact hdir_ne_j (j ℓ) hdir ℓ rfl
                    · obtain ⟨ℓ', hℓ'lg, hjeq⟩ := Finset.mem_image.mp hlg
                      have hℓeq : ℓ' = ℓ := hj_inj hjeq
                      subst hℓeq
                      exact (Finset.mem_filter.mp hℓ'lg).2 hmix
                  simp [w, (j ℓ).isLt, hnotU]
                · simp only [hmix, ↓reduceIte]
                  rw [← hrec3 w ℓ]
                  change _ = p.eval gf2Interp (env w) ℓ
                  rw [← Cslib.Circuits.Program.lines_eval p gf2Interp (env w) ℓ]
                  dsimp only [Cslib.Circuits.Line.eval]
                  congr 1
                  funext a
                  simp only [Function.comp_apply]
                  split
                  next x hw =>
                    have hnotObs : ¬ isObs x := fun hxo => hmix ⟨a, x, hw, hxo⟩
                    have hnotLt : ¬ x.val < 64 := hnotObs
                    simp only [hnotLt, ↓reduceDIte, hw, Cslib.Circuits.Wire.elim]
                    obtain ⟨d, hd, hdeval⟩ := hguessEnv x hnotObs
                    rw [hdeval w]
                    congr 1
                    ext
                    simp [hd]
                  next ℓ' hw =>
                    simp only [hw, Cslib.Circuits.Wire.elim]
                    have hlt : ℓ'.val < ℓ.val := hlines_gate_lt p ℓ a ℓ' hw
                    have hih := ih ℓ' hlt
                    rw [hih, ← hrec3 w ℓ']
                    rfl
            refine ⟨witness w, funext fun ⟨m, hmU⟩ => ?_⟩
            by_cases hm : m ∈ J_dir
            · simp only [hm, ↓reduceDIte, hdOf_eval m hm w, w, BitVec.getLsbD_ofFnLE, m.isLt, hmU]
            · simp only [hm, ↓reduceDIte]
              have hspec := (Finset.mem_image.mp ((Finset.mem_union.mp hmU).resolve_left hm)).choose_spec
              rw [hF_match, hspec.2, BitVec.getLsbD_ofFnLE]
              simp [m.isLt, hmU]
          have hcard := Fintype.card_le_of_surjective _ hsurj_U
          simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hU_card] using hcard
        have hGlg_zero : G_lg.card = 0 := by
          by_contra hne
          have hge1 : 1 ≤ G_lg.card := Nat.pos_of_ne_zero hne
          have h58 : 2 ^ 58 ≤ rs.prod :=
            (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 58 ≤ 57 + G_lg.card)).trans htri_le
          exact hrs_ne (le_antisymm hrs_le h58)
        by_cases hb_gate : ∃ ℓ' : Fin 3, (j ℓ').val = bStar.val
        · -- Subcase 3A: bStar ∈ J_gate
          obtain ⟨ℓb, hℓb⟩ := hb_gate
          have hdir_hi : ∀ m ∈ J_dir, 5 ≤ m.val := by
            intro m hm
            rcases hdir_cases m hm with h5 | heq
            · exact h5
            · exfalso
              exact hdir_ne_j m hm ℓb (Fin.ext (heq.trans hℓb.symm))
          have hseedTop_F1 : ∀ t : Fin 32, witness (seedTop t) ∈ F₁ := by
            intro t
            simp only [F₁, allOnesFiber, Finset.mem_filter, Finset.mem_univ, true_and]
            intro d hdS
            obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
            rw [hmeval (seedTop t)]
            exact hseedTop_hi t m (hdir_hi m hm_dir)
          have hnonobs : ∀ x, ¬ isObs x →
              (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
              (∀ t : Fin 32, env (seedTop t) x = false) := by
            intro x hx
            obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
            by_cases hdS : d ∈ S_dir
            · left
              obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
              exact ⟨m, hdir_hi m hm_dir, hdir_ne_j m hm_dir, fun w => (hdeval w).trans (hmeval w)⟩
            · right
              intro t
              rw [hdeval (seedTop t)]
              exact hk1 hk_eq1 (witness (seedTop t)) (hseedTop_F1 t) d hdS
          have hall_mix : ∀ ℓ : Fin 3, isLocallyMixed p isObs ℓ := by
            intro ℓ
            by_contra hnot
            have hmem : ℓ ∈ G_lg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            have hpos : 0 < G_lg.card := Finset.card_pos.mpr ⟨ℓ, hmem⟩
            omega
          exact no_three_gate_k3_obstruction obs hobs p j hj_inj env isObs hrec3 hobsEnv hguess3
            (Or.inl ⟨bStar, hj_cases, Or.inl ⟨⟨ℓb, hℓb⟩, hnonobs, hall_mix⟩⟩)
        · -- Subcase 3B: bStar ∈ J_dir
          push Not at hb_gate
          have hj_hi : ∀ ℓ : Fin 3, 5 ≤ (j ℓ).val := by
            intro ℓ
            rcases hj_cases ℓ with h5 | heq
            · exact h5
            · exact absurd heq (hb_gate ℓ)
          have hb64_dir : b64 ∈ J_dir := by
            have huniv : b64 ∈ J_obs ∪ J_dir ∪ J_gate := hunion_all ▸ Finset.mem_univ b64
            rcases Finset.mem_union.mp huniv with h12 | h3
            · exact (Finset.mem_union.mp h12).resolve_left hb64_not_obs
            · exfalso
              obtain ⟨ℓ, hℓ⟩ := hgate_p b64 h3 |>.1
              have heq : b64 = j ℓ := hout_p (hℓ.trans (hj_out ℓ).symm)
              exact hb_gate ℓ (by rw [← heq])
          let dStar : Fin D := dOf b64 hb64_dir
          have hdStar_eval : ∀ w : u64, digitBits rs (witness w) dStar = w.getLsbD bStar.val :=
            fun w => hdOf_eval b64 hb64_dir w
          have hsub_F1 : ∀ t : Fin 32, (seedTop t).getLsbD bStar.val = true → witness (seedTop t) ∈ F₁ := by
            intro t ht
            simp only [F₁, allOnesFiber, Finset.mem_filter, Finset.mem_univ, true_and]
            intro d hdS
            obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
            rw [hmeval (seedTop t)]
            rcases hdir_cases m hm_dir with h5 | heq
            · exact hseedTop_hi t m h5
            · rw [heq]; exact ht
          have hnonobs : ∀ x, ¬ isObs x →
              (∃ m : Fin 64, (5 ≤ m.val ∨ m.val = bStar.val) ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧
                ∀ w : u64, env w x = w.getLsbD m.val) ∨
              (∀ t : Fin 32, (seedTop t).getLsbD bStar.val = true → env (seedTop t) x = false) := by
            intro x hx
            obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
            by_cases hdS : d ∈ S_dir
            · left
              obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
              exact ⟨m, hdir_cases m hm_dir, hdir_ne_j m hm_dir, fun w => (hdeval w).trans (hmeval w)⟩
            · right
              intro t ht
              rw [hdeval (seedTop t)]
              exact hk1 hk_eq1 (witness (seedTop t)) (hsub_F1 t ht) d hdS
          -- Prove Gate 0 has a direct obs input x with idx.val ≠ bStar.val
          have hgate0_obs : ∃ (a : Fin (gf2Sig.Arity (p.lines 0).op)) (x : Fin (64 + D)),
              (p.lines 0).wires a = .input x ∧ isObs x ∧
              ∃ idx : Fin 64, idx.val ≠ bStar.val ∧ ∀ w : u64, env w x = (obs w).getLsbD idx.val := by
            by_contra hnone
            push Not at hnone
            let f0 : Fin rs.prod → Bool := fun g =>
              gf2Interp (p.lines 0).op fun a =>
                match (p.lines 0).wires a with
                | .input x => if hx : x.val < 64 then digitBits rs g dStar
                              else digitBits rs g ⟨x.val - 64, by omega⟩
                | .gate _ => false
            have hf0_match : ∀ w : u64, f0 (witness w) = w.getLsbD (j 0).val := by
              intro w
              rw [← hrec3 w 0]
              change f0 (witness w) = p.eval gf2Interp (env w) 0
              rw [← Cslib.Circuits.Program.lines_eval p gf2Interp (env w) 0]
              dsimp only [f0, Cslib.Circuits.Line.eval]
              congr 1
              funext a
              simp only [Function.comp_apply]
              cases hw : (p.lines 0).wires a with
              | input x =>
                simp only [Cslib.Circuits.Wire.elim]
                by_cases hx : x.val < 64
                · simp only [hx, ↓reduceDIte]
                  obtain ⟨idx, hidx⟩ := hobsEnv x hx
                  have hidx_eq : idx.val = bStar.val := by
                    by_contra hne
                    obtain ⟨w₀, hw₀⟩ := hnone a x hw hx idx hne
                    exact hw₀ (hidx w₀)
                  rw [hidx w, hidx_eq, hobs.low5 w bStar, hdStar_eval w]
                · simp only [hx, ↓reduceDIte]
                  obtain ⟨d, hd, hdeval⟩ := hguessEnv x hx
                  rw [hdeval w]
                  congr 1
                  ext
                  simp [hd]
              | gate ℓ' =>
                exfalso
                have hlt := hlines_gate_lt p 0 a ℓ' hw
                simp at hlt
            let U0 : Finset (Fin 64) := insert (j 0) J_dir
            have hj0_not_dir : j 0 ∉ J_dir := fun h => hdir_ne_j (j 0) h 0 rfl
            have hU0_card : U0.card = 58 := by
              rw [Finset.card_insert_of_notMem hj0_not_dir, hM57]
            have hsurj0 : Function.Surjective (fun g : Fin rs.prod => fun m : U0 =>
                if hm : m.1 ∈ J_dir then digitBits rs g (dOf m.1 hm) else f0 g) := by
              intro β
              let w : u64 := BitVec.ofFnLE fun m : Fin 64 => if hm : m ∈ U0 then β ⟨m, hm⟩ else false
              refine ⟨witness w, funext fun ⟨m, hmU⟩ => ?_⟩
              by_cases hm : m ∈ J_dir
              · simp only [hm, ↓reduceDIte, hdOf_eval m hm w, w, BitVec.getLsbD_ofFnLE, m.isLt, hmU]
              · have hm0 : m = j 0 := (Finset.mem_insert.mp hmU).resolve_right hm
                simp only [hm, ↓reduceDIte, hf0_match w, ← hm0, w, BitVec.getLsbD_ofFnLE, m.isLt, hmU]
            have hcard := Fintype.card_le_of_surjective _ hsurj0
            have h58 : 2 ^ 58 ≤ rs.prod := by
              simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hU0_card] using hcard
            exact hrs_ne (le_antisymm hrs_le h58)
          exact no_three_gate_k3_obstruction obs hobs p j hj_inj env isObs hrec3 hobsEnv hguess3
            (Or.inl ⟨bStar, hj_cases, Or.inr (Or.inl ⟨hj_hi, hnonobs, hgate0_obs⟩)⟩)
      · -- Subcase k = 2 -> rs.prod = 2 ^ 58, unique d₁ ∉ S_dir
        have hrs_eq : rs.prod = 2 ^ 58 := by
          have hge : 2 ^ 58 ≤ rs.prod := by
            calc 2 ^ 58 = 2 ^ 57 * 2 := by norm_num
              _ = 2 ^ J_dir.card * k := by rw [hM57, hk_eq2]
              _ ≤ rs.prod := hcap
          exact le_antisymm hrs_le hge
        have hD58 : D = 58 := (hpow2 58 hrs_eq).1
        have hdiff_card : (Finset.univ \ S_dir).card = 1 := by
          rw [Finset.card_sdiff]
          simp [hS_card, hM57, hD58]
        obtain ⟨d₁, hd₁_eq⟩ := Finset.card_eq_one.mp hdiff_card
        let e : u64 → Bool := fun w => digitBits rs (witness w) d₁
        have hnonobs : ∀ x, ¬ isObs x →
            (∃ m : Fin 64, (5 ≤ m.val ∨ m.val = bStar.val) ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧
              ∀ w : u64, env w x = w.getLsbD m.val) ∨
            (∀ w : u64, env w x = e w) := by
          intro x hx
          obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
          by_cases hdS : d ∈ S_dir
          · left
            obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
            exact ⟨m, hdir_cases m hm_dir, hdir_ne_j m hm_dir, fun w => (hdeval w).trans (hmeval w)⟩
          · right
            have hd_mem : d ∈ Finset.univ \ S_dir := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdS⟩
            rw [hd₁_eq, Finset.mem_singleton] at hd_mem
            subst hd_mem
            exact hdeval
        exact no_three_gate_k3_obstruction obs hobs p j hj_inj env isObs hrec3 hobsEnv hguess3
          (Or.inl ⟨bStar, hj_cases, Or.inr (Or.inr ⟨e, hnonobs⟩)⟩)
    exact hK3_main c.size c.program c.outputs hsize3 hrec hout_inj
      (fun m hm => (Finset.mem_filter.mp hm).2)
  · -- Case 4: M = 56, |J_obs| = 5, K = 3 -> discharge via s6 (Case 4 branches)
    have hsize3 : c.size = 3 := by omega
    have hJobs_eq : J_obs = Low5 :=
      Finset.eq_of_subset_of_card_le hJobs_sub (by omega)
    have hhi_of_not_obs : ∀ m : Fin 64, m ∉ J_obs → 5 ≤ m.val := by
      intro m hm
      rw [hJobs_eq] at hm
      simp only [Low5, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      exact hm
    have hdir_hi : ∀ m ∈ J_dir, 5 ≤ m.val := fun m hm =>
      hhi_of_not_obs m (Finset.disjoint_right.mp hdisj_obs_dir hm)
    have hgate_hi : ∀ m ∈ J_gate, 5 ≤ m.val := fun m hm =>
      hhi_of_not_obs m (Finset.disjoint_right.mp hdisj_obs_gate hm)
    have hseedTop_F1 : ∀ t : Fin 32, witness (seedTop t) ∈ F₁ := by
      intro t
      simp only [F₁, allOnesFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      intro d hdS
      obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
      rw [hmeval (seedTop t)]
      exact hseedTop_hi t m (hdir_hi m hm_dir)
    have hK3_main4 : ∀ (g : Nat) (p : Cslib.Circuits.Program gf2Sig (64 + D) g)
        (outs : Fin 64 → Cslib.Circuits.Wire (64 + D) g),
        g = 3 →
        (∀ w j, p.trace gf2Interp (env w) (outs j) = w.getLsbD j.val) →
        Function.Injective outs →
        (∀ j ∈ J_gate, (∃ ℓ : Fin g, outs j = .gate ℓ) ∧ ∃ x ∈ p.wireSupport (outs j), ¬ isObs x) →
        False := by
      rintro _ p outs rfl hrec_p hout_p hgate_p
      let gOf : (m : Fin 64) → m ∈ J_gate → Fin 3 := fun m hm => (hgate_p m hm).1.choose
      have hgOf_spec : ∀ m (hm : m ∈ J_gate), outs m = .gate (gOf m hm) :=
        fun m hm => (hgate_p m hm).1.choose_spec
      have hgOf_inj : ∀ m₁ (h₁ : m₁ ∈ J_gate) m₂ (h₂ : m₂ ∈ J_gate),
          gOf m₁ h₁ = gOf m₂ h₂ → m₁ = m₂ := by
        intro m₁ h₁ m₂ h₂ heq
        apply hout_p
        rw [hgOf_spec m₁ h₁, hgOf_spec m₂ h₂, heq]
      have hgOf_surj : ∀ ℓ : Fin 3, ∃ (m : Fin 64) (hm : m ∈ J_gate), gOf m hm = ℓ := by
        let img : Finset (Fin 3) := J_gate.attach.image fun m => gOf m.1 m.2
        have himg_eq : img = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (hgOf_inj a.1 a.2 b.1 b.2 hab)),
            Finset.card_attach, hK3]
          simp
        intro ℓ
        have hmem : ℓ ∈ img := himg_eq ▸ Finset.mem_univ ℓ
        obtain ⟨⟨m, hm⟩, _, hml⟩ := Finset.mem_image.mp hmem
        exact ⟨m, hm, hml⟩
      let j : Fin 3 → Fin 64 := fun ℓ => (hgOf_surj ℓ).choose
      have hj_mem : ∀ ℓ : Fin 3, j ℓ ∈ J_gate := fun ℓ => (hgOf_surj ℓ).choose_spec.choose
      have hj_out : ∀ ℓ : Fin 3, outs (j ℓ) = .gate ℓ := by
        intro ℓ
        have h1 := hgOf_spec (j ℓ) (hj_mem ℓ)
        have h2 : gOf (j ℓ) (hj_mem ℓ) = ℓ := (hgOf_surj ℓ).choose_spec.choose_spec
        rwa [h2] at h1
      have hj_inj : Function.Injective j := by
        intro ℓ₁ ℓ₂ heq
        have h := congrArg outs heq
        rw [hj_out ℓ₁, hj_out ℓ₂] at h
        exact Cslib.Circuits.Wire.gate.inj h
      have hrec3 : ∀ (w : u64) (ℓ : Fin 3),
          p.trace gf2Interp (env w) (.gate ℓ) = w.getLsbD (j ℓ).val := by
        intro w ℓ
        rw [← hj_out ℓ]
        exact hrec_p w (j ℓ)
      have hguess3 : ∀ ℓ : Fin 3, ∃ x ∈ p.wireSupport (.gate ℓ), ¬ isObs x := by
        intro ℓ
        rw [← hj_out ℓ]
        exact (hgate_p (j ℓ) (hj_mem ℓ)).2
      have hj_hi : ∀ ℓ : Fin 3, 5 ≤ (j ℓ).val := fun ℓ => hgate_hi (j ℓ) (hj_mem ℓ)
      have hdir_ne_j : ∀ m ∈ J_dir, ∀ ℓ : Fin 3, m ≠ j ℓ := fun m hm ℓ heq =>
        Finset.disjoint_left.mp hdisj_dir_gate hm (heq ▸ hj_mem ℓ)
      -- Triangular locally-guess surjectivity: 2 ^ (56 + G_lg.card) ≤ rs.prod
      let G_lg : Finset (Fin 3) := Finset.univ.filter fun ℓ => ¬ isLocallyMixed p isObs ℓ
      have htri_le : 2 ^ (56 + G_lg.card) ≤ rs.prod := by
        let evalStep : Fin rs.prod → (ℓ : Fin 3) → ((ℓ' : Fin 3) → ℓ'.val < ℓ.val → Bool) → Bool :=
          fun g ℓ prev =>
            if isLocallyMixed p isObs ℓ then false
            else gf2Interp (p.lines ℓ).op fun a =>
              match hw : (p.lines ℓ).wires a with
              | .input x => if hx : x.val < 64 then false else digitBits rs g ⟨x.val - 64, by omega⟩
              | .gate ℓ' => prev ℓ' (hlines_gate_lt p ℓ a ℓ' hw)
        let F : Fin rs.prod → Fin 3 → Bool := fun g =>
          fun ℓ => WellFounded.fix (InvImage.wf Fin.val Nat.lt_wfRel.wf)
            (fun ℓ' rec => evalStep g ℓ' (fun r hr => rec r hr)) ℓ
        have hF_eq : ∀ g ℓ, F g ℓ = evalStep g ℓ (fun r _ => F g r) := fun g ℓ =>
          WellFounded.fix_eq _ _ ℓ
        let J_lg : Finset (Fin 64) := G_lg.image j
        have hJlg_card : J_lg.card = G_lg.card := Finset.card_image_of_injective _ hj_inj
        have hdisj_dir_lg : Disjoint J_dir J_lg := by
          rw [Finset.disjoint_right]
          intro m hm
          obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.disjoint_right.mp hdisj_dir_gate (hj_mem ℓ)
        let U : Finset (Fin 64) := J_dir ∪ J_lg
        have hU_card : U.card = 56 + G_lg.card := by
          rw [Finset.card_union_of_disjoint hdisj_dir_lg, hM56, hJlg_card]
        have hsurj_U : Function.Surjective (fun g : Fin rs.prod => fun m : U =>
            if hm : m.1 ∈ J_dir then digitBits rs g (dOf m.1 hm)
            else F g ((Finset.mem_image.mp ((Finset.mem_union.mp m.2).resolve_left hm)).choose)) := by
          intro β
          let w : u64 := BitVec.ofFnLE fun m : Fin 64 => if hm : m ∈ U then β ⟨m, hm⟩ else false
          have hF_match : ∀ (ℓ : Fin 3), F (witness w) ℓ = w.getLsbD (j ℓ).val := by
            intro ℓ
            induction ℓ using (InvImage.wf Fin.val Nat.lt_wfRel.wf).induction with
            | h ℓ ih =>
              rw [hF_eq]
              dsimp only [evalStep]
              by_cases hmix : isLocallyMixed p isObs ℓ
              · simp only [hmix, ↓reduceIte]
                have hnotU : j ℓ ∉ U := by
                  intro hmem
                  rcases Finset.mem_union.mp hmem with hdir | hlg
                  · exact hdir_ne_j (j ℓ) hdir ℓ rfl
                  · obtain ⟨ℓ', hℓ'lg, hjeq⟩ := Finset.mem_image.mp hlg
                    have hℓeq : ℓ' = ℓ := hj_inj hjeq
                    subst hℓeq
                    exact (Finset.mem_filter.mp hℓ'lg).2 hmix
                simp [w, (j ℓ).isLt, hnotU]
              · simp only [hmix, ↓reduceIte]
                rw [← hrec3 w ℓ]
                change _ = p.eval gf2Interp (env w) ℓ
                rw [← Cslib.Circuits.Program.lines_eval p gf2Interp (env w) ℓ]
                dsimp only [Cslib.Circuits.Line.eval]
                congr 1
                funext a
                simp only [Function.comp_apply]
                split
                next x hw =>
                  have hnotObs : ¬ isObs x := fun hxo => hmix ⟨a, x, hw, hxo⟩
                  have hnotLt : ¬ x.val < 64 := hnotObs
                  simp only [hnotLt, ↓reduceDIte, hw, Cslib.Circuits.Wire.elim]
                  obtain ⟨d, hd, hdeval⟩ := hguessEnv x hnotObs
                  rw [hdeval w]
                  congr 1
                  ext
                  simp [hd]
                next ℓ' hw =>
                  simp only [hw, Cslib.Circuits.Wire.elim]
                  have hlt : ℓ'.val < ℓ.val := hlines_gate_lt p ℓ a ℓ' hw
                  have hih := ih ℓ' hlt
                  rw [hih, ← hrec3 w ℓ']
                  rfl
          refine ⟨witness w, funext fun ⟨m, hmU⟩ => ?_⟩
          by_cases hm : m ∈ J_dir
          · simp only [hm, ↓reduceDIte, hdOf_eval m hm w, w, BitVec.getLsbD_ofFnLE, m.isLt, hmU]
          · simp only [hm, ↓reduceDIte]
            have hspec := (Finset.mem_image.mp ((Finset.mem_union.mp hmU).resolve_left hm)).choose_spec
            rw [hF_match, hspec.2, BitVec.getLsbD_ofFnLE]
            simp [m.isLt, hmU]
        have hcard := Fintype.card_le_of_surjective _ hsurj_U
        simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hU_card] using hcard
      have hGlg_le2 : G_lg.card ≤ 2 := by
        have hpow : 2 ^ (56 + G_lg.card) ≤ 2 ^ 58 := htri_le.trans hrs_le
        have hle := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
        omega
      -- k ∈ {1, 2, 3, 4}
      have hk_le4 : k ≤ 4 := by
        have h1 : 2 ^ 56 * k ≤ 2 ^ 56 * 4 := by
          calc 2 ^ 56 * k = 2 ^ J_dir.card * k := by rw [hM56]
            _ ≤ rs.prod := hcap
            _ ≤ 2 ^ 58 := hrs_le
            _ = 2 ^ 56 * 4 := by norm_num
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      by_cases hk4 : k = 4
      · -- Subcase k = 4 -> rs.prod = 2 ^ 58, exact two extra bits d₁ ≠ d₂
        have hrs_eq : rs.prod = 2 ^ 58 := by
          have hge : 2 ^ 58 ≤ rs.prod := by
            calc 2 ^ 58 = 2 ^ 56 * 4 := by norm_num
              _ = 2 ^ J_dir.card * k := by rw [hM56, hk4]
              _ ≤ rs.prod := hcap
          exact le_antisymm hrs_le hge
        have hD58 : D = 58 := (hpow2 58 hrs_eq).1
        have hdiff_card : (Finset.univ \ S_dir).card = 2 := by
          rw [Finset.card_sdiff]
          simp [hS_card, hM56, hD58]
        obtain ⟨d₁, d₂, _, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
        have hex_mix : ∃ ℓ₀ : Fin 3, isLocallyMixed p isObs ℓ₀ := by
          have hpos : 0 < (Finset.univ \ G_lg).card := by
            rw [Finset.card_sdiff]
            simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_pos.mp hpos
          have hnot : ℓ₀ ∉ G_lg := (Finset.mem_sdiff.mp hℓ₀).2
          exact ⟨ℓ₀, by simpa [G_lg] using hnot⟩
        let e₁ : u64 → Bool := fun w => digitBits rs (witness w) d₁
        let e₂ : u64 → Bool := fun w => digitBits rs (witness w) d₂
        have hnonobs : ∀ x, ¬ isObs x →
            (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
            (∀ w : u64, env w x = e₁ w) ∨
            (∀ w : u64, env w x = e₂ w) := by
          intro x hx
          obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
          by_cases hdS : d ∈ S_dir
          · left
            obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
            exact ⟨m, hdir_hi m hm_dir, hdir_ne_j m hm_dir, fun w => (hdeval w).trans (hmeval w)⟩
          · right
            have hd_mem : d ∈ Finset.univ \ S_dir := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdS⟩
            rw [hdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hd_mem
            rcases hd_mem with rfl | rfl
            · exact Or.inl hdeval
            · exact Or.inr hdeval
        exact no_three_gate_k3_obstruction obs hobs p j hj_inj env isObs hrec3 hobsEnv hguess3
          (Or.inr ⟨hj_hi, Or.inr ⟨hex_mix, e₁, e₂, hnonobs⟩⟩)
      · -- Subcase k ∈ {1, 2, 3}: rs.prod ≠ 2 ^ 58, so G_lg.card ≤ 1, ≥ 2 locally-mixed gates
        have hrs_ne : rs.prod ≠ 2 ^ 58 := by
          intro heq
          have h2 := (hpow2 58 heq).2
          rw [hS_card, hM56] at h2
          have h4 : 2 ^ 56 * k = 2 ^ 56 * 4 := by
            calc 2 ^ 56 * k = 2 ^ 58 := h2
              _ = 2 ^ 56 * 4 := by norm_num
          exact hk4 (Nat.eq_of_mul_eq_mul_left (by positivity) h4)
        have hGlg_le1 : G_lg.card ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ G_lg.card := by omega
          have h58 : 2 ^ 58 ≤ rs.prod :=
            (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 58 ≤ 56 + G_lg.card)).trans htri_le
          exact hrs_ne (le_antisymm hrs_le h58)
        have hmix2 : ∃ ℓ₁ ℓ₂ : Fin 3, ℓ₁ ≠ ℓ₂ ∧ isLocallyMixed p isObs ℓ₁ ∧ isLocallyMixed p isObs ℓ₂ := by
          have hgt1 : 1 < (Finset.univ \ G_lg).card := by
            rw [Finset.card_sdiff]
            simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne⟩ := Finset.one_lt_card.mp hgt1
          refine ⟨ℓ₁, ℓ₂, hne, ?_, ?_⟩
          · simpa [G_lg] using (Finset.mem_sdiff.mp hℓ₁).2
          · simpa [G_lg] using (Finset.mem_sdiff.mp hℓ₂).2
        have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        have hex_e : ∃ e₁ e₂ : u64 → Bool,
            (∀ t : Fin 32, ¬ (e₁ (seedTop t) = true ∧ e₂ (seedTop t) = true)) ∧
            ∀ x, ¬ isObs x →
              (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
              (∀ w : u64, env w x = e₁ w) ∨
              (∀ w : u64, env w x = e₂ w) ∨
              (∀ t : Fin 32, env (seedTop t) x = false) := by
          rcases hk123 with hk_eq1 | hk_eq2 | hk_eq3
          · refine ⟨fun _ => false, fun _ => false, fun _ h => Bool.noConfusion h.1, ?_⟩
            intro x hx
            obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
            by_cases hdS : d ∈ S_dir
            · left
              obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
              exact ⟨m, hdir_hi m hm_dir, hdir_ne_j m hm_dir, fun w => (hdeval w).trans (hmeval w)⟩
            · right; right; right
              intro t
              rw [hdeval (seedTop t)]
              exact hk1 hk_eq1 (witness (seedTop t)) (hseedTop_F1 t) d hdS
          · obtain ⟨d₁, _, hd₁_dead⟩ := hk2 hk_eq2
            refine ⟨fun w => digitBits rs (witness w) d₁, fun _ => false,
              fun _ h => Bool.noConfusion h.2, ?_⟩
            intro x hx
            obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
            by_cases hdS : d ∈ S_dir
            · left
              obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
              exact ⟨m, hdir_hi m hm_dir, hdir_ne_j m hm_dir, fun w => (hdeval w).trans (hmeval w)⟩
            · by_cases hd1 : d = d₁
              · subst hd1
                exact Or.inr (Or.inl hdeval)
              · right; right; right
                intro t
                rw [hdeval (seedTop t)]
                exact hd₁_dead (witness (seedTop t)) (hseedTop_F1 t) d hdS hd1
          · obtain ⟨d₁, d₂, _, _, _, hd12_spec⟩ := hk3 hk_eq3
            refine ⟨fun w => digitBits rs (witness w) d₁, fun w => digitBits rs (witness w) d₂,
              fun t => (hd12_spec (witness (seedTop t)) (hseedTop_F1 t)).2, ?_⟩
            intro x hx
            obtain ⟨d, _, hdeval⟩ := hguessEnv x hx
            by_cases hdS : d ∈ S_dir
            · left
              obtain ⟨m, hm_dir, _, hmeval⟩ := hS_inv d hdS
              exact ⟨m, hdir_hi m hm_dir, hdir_ne_j m hm_dir, fun w => (hdeval w).trans (hmeval w)⟩
            · by_cases hd1 : d = d₁
              · subst hd1
                exact Or.inr (Or.inl hdeval)
              · by_cases hd2 : d = d₂
                · subst hd2
                  exact Or.inr (Or.inr (Or.inl hdeval))
                · right; right; right
                  intro t
                  rw [hdeval (seedTop t)]
                  exact (hd12_spec (witness (seedTop t)) (hseedTop_F1 t)).1 d hdS hd1 hd2
        exact no_three_gate_k3_obstruction obs hobs p j hj_inj env isObs hrec3 hobsEnv hguess3
          (Or.inr ⟨hj_hi, Or.inl ⟨hmix2, hex_e⟩⟩)
    exact hK3_main4 c.size c.program c.outputs hsize3 hrec hout_inj
      (fun m hm => (Finset.mem_filter.mp hm).2)
-- [END_PROOF]