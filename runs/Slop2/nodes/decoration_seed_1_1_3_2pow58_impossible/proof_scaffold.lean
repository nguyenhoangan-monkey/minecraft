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
  if h : s.val < 32 then seedBot ⟨s.val, h⟩ else seedTop ⟨s.val - 32, by omega⟩

def obsVec64 (obs : u64 → u64) (i : Fin 64) : u64 :=
  BitVec.ofFnLE fun s : Fin 64 => (obs (seed64 s)).getLsbD i.val

def targetVec64 : u64 :=
  BitVec.ofFnLE fun s : Fin 64 => decide (32 ≤ s.val)

structure DecObsProps (obs : u64 → u64) : Prop where
  low5 :
    ∀ (w : u64) (j : Fin 5), (obs w).getLsbD j.val = w.getLsbD j.val
  pair_surj_top :
    ∀ (a b : Fin 64), a ≠ b → ∀ (p q : Bool),
      ∃ k : Fin 32, (obs (seedTop k)).getLsbD a.val = p ∧ (obs (seedTop k)).getLsbD b.val = q
  pair_surj_bot :
    ∀ (a b : Fin 64), a ≠ b → ∀ (p q : Bool),
      ∃ k : Fin 32, (obs (seedBot k)).getLsbD a.val = p ∧ (obs (seedBot k)).getLsbD b.val = q
  subcube_nonconst_top :
    ∀ (b : Fin 5) (a : Fin 64), a.val ≠ b.val → ∀ p : Bool,
      ∃ k : Fin 32, (seedTop k).getLsbD b.val = true ∧ (obs (seedTop k)).getLsbD a.val = p
  no_small_affine64 :
    ∀ (S : Finset (Fin 64)) (c useT : Bool),
      S.card ≤ 4 →
      (S.Nonempty ∨ c = true ∨ useT = true) →
      S.fold (HXor.hXor : u64 → u64 → u64) 0 (obsVec64 obs) ^^^
        (if c then BitVec.allOnes 64 else 0) ^^^
        (if useT then targetVec64 else 0) ≠ 0
  no_quad_xor_target64 :
    ∀ (a b c d : Fin 64),
      (obsVec64 obs a &&& obsVec64 obs b) ^^^ obsVec64 obs c ^^^ obsVec64 obs d ≠ targetVec64
  no_xor_imply :
    ∀ (j m : Fin 64), 5 ≤ j.val → 5 ≤ m.val → j ≠ m → ∀ (a : Fin 64) (p : Bool),
      ∃ w : u64, w.getLsbD j.val ≠ w.getLsbD m.val ∧ (obs w).getLsbD a.val = p

def allOnesFiber (rs : List Nat) (S : Finset (Fin (digitWidth rs))) : Finset (Fin rs.prod) :=
  Finset.univ.filter fun g => ∀ i ∈ S, digitBits rs g i = true

def isLocallyMixed {n g : Nat} (p : Cslib.Circuits.Program gf2Sig n g)
    (isObs : Fin n → Prop) (ℓ : Fin g) : Prop :=
  ∃ (a : Fin (gf2Sig.Arity (p.lines ℓ).op)) (x : Fin n),
    (p.lines ℓ).wires a = .input x ∧ isObs x
-- [END_DEFINITIONS]

-- [START_SUBGOALS]
lemma decObsProps_1_1 : DecObsProps (decorationObs 1 1) := sorry

lemma mixedRadix_allOnes_fiber_structure (rs : List Nat)
    (S : Finset (Fin (digitWidth rs)))
    (hsurj : Function.Surjective fun g : Fin rs.prod => fun i : S => digitBits rs g i.1) :
    let F₁ := allOnesFiber rs S
    let k := F₁.card
    (1 ≤ k ∧
      (∀ v : S → Bool,
        k ≤ (Finset.univ.filter fun g : Fin rs.prod =>
          (fun i : S => digitBits rs g i.1) = v).card) ∧
      2 ^ S.card * k ≤ rs.prod) ∧
    (∀ B : Nat, rs.prod = 2 ^ B →
      digitWidth rs = B ∧
      (∀ r ∈ rs, r = 2 ^ Nat.clog 2 r) ∧
      Function.Bijective (digitBits rs) ∧
      k = 2 ^ (B - S.card)) ∧
    (k = 1 → ∀ g ∈ F₁, ∀ d : Fin (digitWidth rs), d ∉ S → digitBits rs g d = false) ∧
    (k = 2 → ∃ d₁ : Fin (digitWidth rs), d₁ ∉ S ∧
      ∀ g ∈ F₁, ∀ d : Fin (digitWidth rs), d ∉ S → d ≠ d₁ → digitBits rs g d = false) ∧
    (k = 3 → ∃ d₁ d₂ : Fin (digitWidth rs), d₁ ≠ d₂ ∧ d₁ ∉ S ∧ d₂ ∉ S ∧
      ∀ g ∈ F₁,
        (∀ d : Fin (digitWidth rs), d ∉ S → d ≠ d₁ → d ≠ d₂ → digitBits rs g d = false) ∧
        ¬ (digitBits rs g d₁ = true ∧ digitBits rs g d₂ = true)) ∧
    (k = 4 → ∃ d₁ d₂ : Fin (digitWidth rs), d₁ ≠ d₂ ∧ d₁ ∉ S ∧ d₂ ∉ S ∧
      ∀ g ∈ F₁, ∀ d : Fin (digitWidth rs), d ∉ S → d ≠ d₁ → d ≠ d₂ → digitBits rs g d = false) := sorry

lemma no_three_gate_single_bit_match
    (obs : u64 → u64) (hobs : DecObsProps obs)
    (n g : Nat) (hg : g ≤ 3) (p : Cslib.Circuits.Program gf2Sig n g)
    (out : Cslib.Circuits.Wire n g) (jStar : Fin 64) (hjStar : 5 ≤ jStar.val)
    (env : u64 → Fin n → Bool)
    (henv : ∀ x ∈ p.wireSupport out,
      (∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val) ∨
      (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ jStar ∧ ∀ w : u64, env w x = w.getLsbD m.val)) :
    ¬ (∀ w : u64, p.trace gf2Interp (env w) out = w.getLsbD jStar.val) := sorry

lemma no_three_gate_m57_k2_obstruction
    (obs : u64 → u64) (hobs : DecObsProps obs)
    (n g : Nat) (hg : g ≤ 3) (p : Cslib.Circuits.Program gf2Sig n g)
    (ℓ₁ ℓ₂ : Fin g) (hℓ : ℓ₁ ≠ ℓ₂)
    (j₁ j₂ : Fin 64) (hj₁ : 5 ≤ j₁.val) (hj₂ : 5 ≤ j₂.val) (hj : j₁ ≠ j₂)
    (env : u64 → Fin n → Bool)
    (hrec₁ : ∀ w : u64, p.trace gf2Interp (env w) (.gate ℓ₁) = w.getLsbD j₁.val)
    (hrec₂ : ∀ w : u64, p.trace gf2Interp (env w) (.gate ℓ₂) = w.getLsbD j₂.val)
    (isObs : Fin n → Prop)
    (hobs_wire : ∀ x, isObs x → ∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val)
    (hcase :
      ((∀ x, ¬ isObs x →
          (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
          (∀ k : Fin 32, env (seedTop k) x = false)) ∧
        ((∃ x ∈ p.wireSupport (.gate ℓ₁), isObs x) ∨
         (∃ x ∈ p.wireSupport (.gate ℓ₂), isObs x)))
      ∨
      (∃ e : u64 → Bool, ∀ x, ¬ isObs x →
        (∃ m : Fin 64, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ ∧ ∀ w : u64, env w x = w.getLsbD m.val) ∨
        (∀ w : u64, env w x = e w))) :
    False := sorry

lemma no_three_gate_k3_obstruction
    (obs : u64 → u64) (hobs : DecObsProps obs)
    (n : Nat) (p : Cslib.Circuits.Program gf2Sig n 3)
    (j : Fin 3 → Fin 64) (hj_inj : Function.Injective j)
    (env : u64 → Fin n → Bool) (isObs : Fin n → Prop)
    (hrec : ∀ w : u64, ∀ ℓ : Fin 3, p.trace gf2Interp (env w) (.gate ℓ) = w.getLsbD (j ℓ).val)
    (hobs_wire : ∀ x, isObs x → ∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val)
    (hguess : ∀ ℓ : Fin 3, ∃ x ∈ p.wireSupport (.gate ℓ), ¬ isObs x)
    (hregime :
      (∃ bStar : Fin 5,
        (∀ ℓ : Fin 3, 5 ≤ (j ℓ).val ∨ (j ℓ).val = bStar.val) ∧
        (((∃ ℓ' : Fin 3, (j ℓ').val = bStar.val) ∧
          (∀ x, ¬ isObs x →
            (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧
              ∀ w : u64, env w x = w.getLsbD m.val) ∨
            (∀ k : Fin 32, env (seedTop k) x = false)) ∧
          (∀ ℓ : Fin 3, ∃ x ∈ p.wireSupport (.gate ℓ), isObs x))
         ∨
         ((∀ ℓ' : Fin 3, (j ℓ').val ≠ bStar.val) ∧
          (∀ x, ¬ isObs x →
            (∃ m : Fin 64, (5 ≤ m.val ∨ m.val = bStar.val) ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧
              ∀ w : u64, env w x = w.getLsbD m.val) ∨
            (∀ k : Fin 32, (seedTop k).getLsbD bStar.val = true → env (seedTop k) x = false)) ∧
          (∃ x ∈ p.wireSupport (.gate 0), isObs x ∧
            ∃ a : Fin 64, a.val ≠ bStar.val ∧ ∀ w : u64, env w x = (obs w).getLsbD a.val))
         ∨
         (∃ e : u64 → Bool, ∀ x, ¬ isObs x →
           (∃ m : Fin 64, (5 ≤ m.val ∨ m.val = bStar.val) ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧
             ∀ w : u64, env w x = w.getLsbD m.val) ∨
           (∀ w : u64, env w x = e w))))
      ∨
      ((∀ ℓ : Fin 3, 5 ≤ (j ℓ).val) ∧
       (((∃ ℓ₁ ℓ₂ : Fin 3, ℓ₁ ≠ ℓ₂ ∧ isLocallyMixed p isObs ℓ₁ ∧ isLocallyMixed p isObs ℓ₂) ∧
         (∃ e₁ e₂ : u64 → Bool,
           (∀ k : Fin 32, ¬ (e₁ (seedTop k) = true ∧ e₂ (seedTop k) = true)) ∧
           ∀ x, ¬ isObs x →
             (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧
               ∀ w : u64, env w x = w.getLsbD m.val) ∨
             (∀ w : u64, env w x = e₁ w) ∨
             (∀ w : u64, env w x = e₂ w) ∨
             (∀ k : Fin 32, env (seedTop k) x = false)))
        ∨
        ((∃ ℓ₁ : Fin 3, isLocallyMixed p isObs ℓ₁) ∧
         (∃ e₁ e₂ : u64 → Bool, ∀ x, ¬ isObs x →
           (∃ m : Fin 64, 5 ≤ m.val ∧ (∀ ℓ : Fin 3, m ≠ j ℓ) ∧
             ∀ w : u64, env w x = w.getLsbD m.val) ∨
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
  have hgf2 : Gf2Fast u64 3 N 64 R.reconstruct :=
    concreteUFast_gf2Fast (circuitDecoder_bitVec_iff.mp hdec)
  obtain ⟨rs, hrs, c, hc_size, hc_eval⟩ := hgf2
  cases c with | @mk sz prog outs =>
  dsimp only [Cslib.Circuits.Circuit.size, Cslib.Circuits.Circuit.eval,
    Cslib.Circuits.Circuit.program, Cslib.Circuits.Circuit.outputs] at hc_size hc_eval
  let obs : u64 → u64 := decorationObs 1 1
  have hobs : DecObsProps obs := decObsProps_1_1
  let D : Nat := digitWidth rs
  let witness : u64 → Fin rs.prod := fun w => (R.witness w).cast hrs.symm
  let env : u64 → Fin (64 + D) → Bool := fun w => inputWires rs (obs w) (witness w)
  let isObs : Fin (64 + D) → Prop := fun x => x.val < 64
  have hrs_le : rs.prod ≤ 2 ^ 58 := hrs.symm ▸ hN
  have hseedTop_hi : ∀ (r : Fin 32) {i : Nat}, 5 ≤ i → i < 64 → (seedTop r).getLsbD i = true := by
    intro r i hi5 hi64
    rw [seedTop, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    simp [hi64, show ¬ i < 5 by omega, show i - 5 < 64 by omega]
  have hrec_all : ∀ (w : u64) (j : Fin 64),
      prog.trace gf2Interp (env w) (outs j) = w.getLsbD j.val := by
    intro w j
    have heq := hc_eval (obs w) (witness w)
    have hcomp : R.reconstruct (obs w) ((witness w).cast hrs) = w := by
      simpa [witness, obs] using R.complete w
    rw [hcomp] at heq
    have hbit := congrArg (fun v : u64 => v.getLsbD j.val) heq
    simpa [BitVec.getLsbD_ofFnLE, j.isLt, env] using hbit
  have hobs_wire : ∀ x : Fin (64 + D), isObs x →
      ∃ i : Fin 64, ∀ w : u64, env w x = (obs w).getLsbD i.val := by
    intro x hx
    let i : Fin 64 := ⟨x.val, hx⟩
    have hx_eq : x = Fin.castAdd D i := Fin.ext rfl
    refine ⟨i, fun w => ?_⟩
    rw [hx_eq]
    exact inputWires_castAdd rs (obs w) (witness w) i
  have hnonobs_eq : ∀ x : Fin (64 + D), ¬ isObs x →
      ∃ d : Fin D, x = Fin.natAdd 64 d ∧ ∀ w : u64, env w x = digitBits rs (witness w) d := by
    intro x hx
    have hge : 64 ≤ x.val := by omega
    let d : Fin D := ⟨x.val - 64, by omega⟩
    have hx_eq : x = Fin.natAdd 64 d := Fin.ext (by simp [Fin.natAdd, d]; omega)
    refine ⟨d, hx_eq, fun w => ?_⟩
    rw [hx_eq]
    exact inputWires_natAdd rs (obs w) (witness w) d
  have hout_inj : Function.Injective outs := by
    intro j₁ j₂ heq
    by_contra hne
    have h1 := hrec_all (BitVec.twoPow 64 j₁.val) j₁
    have h2 := hrec_all (BitVec.twoPow 64 j₁.val) j₂
    rw [heq] at h1
    have hbits := h1.symm.trans h2
    simp [j₁.isLt] at hbits
    exact hne (Fin.ext hbits.symm)
  -- Four-way syntactic partition of Fin 64
  let J_obs : Finset (Fin 64) :=
    Finset.univ.filter fun j => ∀ x ∈ prog.wireSupport (outs j), isObs x
  let J_dir : Finset (Fin 64) :=
    Finset.univ.filter fun j => ∃ d : Fin D, outs j = .input (Fin.natAdd 64 d)
  let J_pgate : Finset (Fin 64) :=
    Finset.univ.filter fun j =>
      (∃ ℓ : Fin sz, outs j = .gate ℓ) ∧
      (∃ x ∈ prog.wireSupport (outs j), ¬ isObs x) ∧
      (∀ x ∈ prog.wireSupport (outs j), ¬ isObs x)
  let J_mixed : Finset (Fin 64) :=
    Finset.univ.filter fun j =>
      (∃ ℓ : Fin sz, outs j = .gate ℓ) ∧
      (∃ x ∈ prog.wireSupport (outs j), ¬ isObs x) ∧
      (∃ x ∈ prog.wireSupport (outs j), isObs x)
  let J_gate : Finset (Fin 64) := J_pgate ∪ J_mixed
  let J_guess : Finset (Fin 64) := J_dir ∪ J_pgate
  have hmem_Jgate : ∀ j : Fin 64, j ∈ J_gate ↔
      (∃ ℓ : Fin sz, outs j = .gate ℓ) ∧ (∃ x ∈ prog.wireSupport (outs j), ¬ isObs x) := by
    intro j
    simp only [J_gate, Finset.mem_union, J_pgate, J_mixed, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : ∀ x ∈ prog.wireSupport (outs j), ¬ isObs x
      · exact Or.inl ⟨h1, h2, h3⟩
      · push Not at h3
        exact Or.inr ⟨h1, h2, h3⟩
  have hdisj_obs_dir : Disjoint J_obs J_dir := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    obtain ⟨d, hd⟩ := (Finset.mem_filter.mp h2).2
    have hobsj := (Finset.mem_filter.mp h1).2 (Fin.natAdd 64 d)
      (by rw [hd, Cslib.Circuits.Program.wireSupport_input]; simp)
    simp [isObs, Fin.natAdd] at hobsj
  have hdisj_obs_gate : Disjoint J_obs J_gate := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    obtain ⟨_, x, hx, hnx⟩ := (hmem_Jgate j).mp h2
    exact hnx ((Finset.mem_filter.mp h1).2 x hx)
  have hdisj_dir_gate : Disjoint J_dir J_gate := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    obtain ⟨d, hd⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨⟨ℓ, hℓ⟩, _⟩ := (hmem_Jgate j).mp h2
    rw [hd] at hℓ
    cases hℓ
  have hdisj_pgate_mixed : Disjoint J_pgate J_mixed := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    obtain ⟨_, _, hall⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, _, x, hx, hox⟩ := (Finset.mem_filter.mp h2).2
    exact hall x hx hox
  have hdisj_dir_pgate : Disjoint J_dir J_pgate :=
    hdisj_dir_gate.mono_right Finset.subset_union_left
  have hunion_univ : J_obs ∪ (J_dir ∪ J_gate) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hout : outs j with x | ℓ
    · by_cases hx : isObs x
      · left
        simp only [J_obs, Finset.mem_filter, Finset.mem_univ, true_and, hout,
          Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton]
        rintro _ rfl
        exact hx
      · right; left
        obtain ⟨d, hdx, _⟩ := hnonobs_eq x hx
        simp only [J_dir, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨d, hout.trans (congrArg Cslib.Circuits.Wire.input hdx)⟩
    · by_cases hall : ∀ x ∈ prog.wireSupport (outs j), isObs x
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall⟩
      · right; right
        push Not at hall
        exact (hmem_Jgate j).mpr ⟨⟨ℓ, hout⟩, hall⟩
  have hcard_sum : J_obs.card + J_dir.card + J_gate.card = 64 := by
    have h1 : (J_obs ∪ (J_dir ∪ J_gate)).card = 64 := by
      rw [hunion_univ, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_obs_dir, hdisj_obs_gate⟩),
      Finset.card_union_of_disjoint hdisj_dir_gate] at h1
    omega
  have hJgate_card : J_gate.card = J_pgate.card + J_mixed.card :=
    Finset.card_union_of_disjoint hdisj_pgate_mixed
  have hJguess_card : J_guess.card = J_dir.card + J_pgate.card :=
    Finset.card_union_of_disjoint hdisj_dir_pgate
  -- Obs-pure bound: J_obs ⊆ {0, 1, 2, 3, 4} via s4
  let low5Set : Finset (Fin 64) := Finset.univ.filter fun j => j.val < 5
  have hlow5_card : low5Set.card = 5 := by decide
  have hJobs_sub : J_obs ⊆ low5Set := by
    intro j hj
    simp only [low5Set, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    have hj5 : 5 ≤ j.val := by omega
    have hj_obs : ∀ x ∈ prog.wireSupport (outs j), isObs x := (Finset.mem_filter.mp hj).2
    exact no_three_gate_single_bit_match obs hobs (64 + D) sz hc_size prog (outs j) j hj5 env
      (fun x hx => Or.inl (hobs_wire x (hj_obs x hx)))
      (fun w => hrec_all w j)
  have hJobs_card_le : J_obs.card ≤ 5 :=
    (Finset.card_le_card hJobs_sub).trans hlow5_card.le
  -- K ≤ sz ≤ 3 via output injectivity
  have hJgate_le_sz : J_gate.card ≤ sz := by
    have hinj : Function.Injective (fun j : J_gate => Classical.choose ((hmem_Jgate j.1).mp j.2).1) := by
      intro a b hEq
      dsimp only at hEq
      have ha := Classical.choose_spec ((hmem_Jgate a.1).mp a.2).1
      have hb := Classical.choose_spec ((hmem_Jgate b.1).mp b.2).1
      rw [hEq] at ha
      exact Subtype.ext (hout_inj (ha.trans hb.symm))
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe, Fintype.card_fin] using hcard
  -- Direct-guess wire set S_dir and bijection with J_dir
  let S_dir : Finset (Fin D) :=
    Finset.univ.filter fun d => ∃ j : Fin 64, outs j = .input (Fin.natAdd 64 d)
  have hSdir_card : S_dir.card = J_dir.card := by
    symm
    refine Finset.card_bij (fun j hj => Classical.choose (Finset.mem_filter.mp hj).2) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, Classical.choose_spec (Finset.mem_filter.mp hj).2⟩
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 := Classical.choose_spec (Finset.mem_filter.mp hj₁).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp hj₂).2
      rw [hEq] at h1
      exact hout_inj (h1.trans h2.symm)
    · intro d hd
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hd).2
      have hj_dir : j ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ j, d, hj⟩
      refine ⟨j, hj_dir, ?_⟩
      have hspec := Classical.choose_spec (Finset.mem_filter.mp hj_dir).2
      have hwire : Fin.natAdd 64 d = Fin.natAdd 64 (Classical.choose (Finset.mem_filter.mp hj_dir).2) :=
        Cslib.Circuits.Wire.input.inj (hj.symm.trans hspec)
      exact (Fin.ext (by
        have := congrArg Fin.val hwire
        simp [Fin.natAdd] at this
        omega)).symm
  have hdir_bit : ∀ {j : Fin 64} {d : Fin D}, outs j = .input (Fin.natAdd 64 d) →
      ∀ w : u64, digitBits rs (witness w) d = w.getLsbD j.val := by
    intro j d hjd w
    have h := hrec_all w j
    rw [hjd, Cslib.Circuits.Program.trace_input] at h
    simpa [env, inputWires_natAdd] using h
  -- Pure-guess surjectivity: 2 ^ J_guess.card ≤ rs.prod
  have hguess_indep : ∀ j ∈ J_guess, ∀ w : u64,
      prog.trace gf2Interp (inputWires rs (0 : u64) (witness w)) (outs j) = w.getLsbD j.val := by
    intro j hj w
    have hnoobs : ∀ x ∈ prog.wireSupport (outs j), ¬ isObs x := by
      rcases Finset.mem_union.mp hj with hdir | hpg
      · obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hdir).2
        intro x hx
        rw [hd, Cslib.Circuits.Program.wireSupport_input, Finset.mem_singleton] at hx
        subst hx
        simp [isObs, Fin.natAdd]
      · exact (Finset.mem_filter.mp hpg).2.2.2
    rw [← hrec_all w j]
    refine Cslib.Circuits.Program.trace_congr prog gf2Interp _ _ (outs j) fun x hx => ?_
    obtain ⟨d, hdx, _⟩ := hnonobs_eq x (hnoobs x hx)
    rw [hdx]
    simp [env, inputWires_natAdd]
  have hguess_surj : Function.Surjective
      (fun g : Fin rs.prod => fun j : J_guess => prog.trace gf2Interp (inputWires rs (0 : u64) g) (outs j.1)) := by
    intro α
    let w : u64 := BitVec.ofFnLE fun j : Fin 64 => if hj : j ∈ J_guess then α ⟨j, hj⟩ else false
    refine ⟨witness w, funext fun ⟨j, hj⟩ => ?_⟩
    dsimp only
    rw [hguess_indep j hj w]
    simp [w, j.isLt, hj]
  have hpow_guess_le : 2 ^ J_guess.card ≤ rs.prod := by
    have hc := Fintype.card_le_of_surjective _ hguess_surj
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] using hc
  have hJguess_le_58 : J_guess.card ≤ 58 := by
    by_contra hgt
    have hge : 59 ≤ J_guess.card := by omega
    have hpow : 2 ^ 59 ≤ 2 ^ J_guess.card := Nat.pow_le_pow_right (by omega) hge
    have : 2 ^ 59 ≤ 2 ^ 58 := hpow.trans (hpow_guess_le.trans hrs_le)
    omega
  -- Direct-guess surjectivity onto S_dir → apply s3
  have hSdir_surj : Function.Surjective
      (fun g : Fin rs.prod => fun i : S_dir => digitBits rs g i.1) := by
    intro v
    let w : u64 := BitVec.ofFnLE fun j : Fin 64 =>
      if hj : ∃ d : Fin D, outs j = .input (Fin.natAdd 64 d) then
        v ⟨Classical.choose hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, Classical.choose_spec hj⟩⟩
      else false
    refine ⟨witness w, funext fun ⟨d, hd⟩ => ?_⟩
    dsimp only
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hd).2
    rw [hdir_bit hj w]
    have hex : ∃ d' : Fin D, outs j = .input (Fin.natAdd 64 d') := ⟨d, hj⟩
    have hspec := Classical.choose_spec hex
    have hdeq : Classical.choose hex = d := by
      have hw := Cslib.Circuits.Wire.input.inj (hspec.symm.trans hj)
      have hv := congrArg Fin.val hw
      simp [Fin.natAdd] at hv
      exact Fin.ext (by omega)
    simp only [w, BitVec.getLsbD_ofFnLE, j.isLt, ↓reduceDIte, hex]
    congr 1
    exact Subtype.ext hdeq
  have hfiber := mixedRadix_allOnes_fiber_structure rs S_dir hSdir_surj
  set F₁ := allOnesFiber rs S_dir
  set k := F₁.card
  obtain ⟨⟨hk_pos, _, hcap⟩, hpow2, hk1, hk2, hk3, _⟩ := hfiber
  rw [hSdir_card] at hcap hpow2
  -- Exhaustive arithmetic split on M = J_dir.card ∈ {56, 57, 58}
  have hM_range : J_dir.card = 58 ∨ (J_dir.card = 57 ∧ J_obs.card = 5 ∧ J_gate.card = 2) ∨
      (J_dir.card = 57 ∧ J_obs.card = 4 ∧ J_gate.card = 3) ∨
      (J_dir.card = 56 ∧ J_obs.card = 5 ∧ J_gate.card = 3) := by
    omega
  -- Helper: witness of a seed matching all J_dir bits = true lands in F₁
  have hwit_mem_F1 : ∀ w : u64, (∀ m ∈ J_dir, w.getLsbD m.val = true) → witness w ∈ F₁ := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd => ?_⟩
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
    rw [hdir_bit hm w]
    exact hw m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩)
  -- Helper: when rs.prod < 2^58, J_guess.card < 58
  have hJguess_lt_58 : rs.prod < 2 ^ 58 → J_guess.card < 58 := by
    intro hlt
    by_contra hge
    have h58 : 58 ≤ J_guess.card := by omega
    have := (Nat.pow_le_pow_right (by omega) h58).trans hpow_guess_le
    omega
  rcases hM_range with hM58 | ⟨hM57, hO5, hK2⟩ | ⟨hM57, hO4, hK3⟩ | ⟨hM56, hO5, hK3⟩
  · -- CASE 1: M = 58
    have hrs58 : rs.prod = 2 ^ 58 := by
      have : 2 ^ 58 ≤ 2 ^ 58 * k := Nat.le_mul_of_pos_right _ hk_pos
      rw [hM58] at hcap
      omega
    obtain ⟨hD58, _, _, _⟩ := hpow2 58 hrs58
    have hSdir_univ : ∀ d : Fin D, d ∈ S_dir := by
      have hcard_eq : S_dir.card = (Finset.univ : Finset (Fin D)).card := by
        rw [hSdir_card, hM58, Finset.card_univ, Fintype.card_fin]
        exact hD58.symm
      have heq : S_dir = Finset.univ := Finset.eq_univ_of_card S_dir (by rw [hSdir_card, hM58, Fintype.card_fin]; exact hD58.symm)
      intro d; rw [heq]; exact Finset.mem_univ d
    -- Find a high bit jStar ∈ J_gate (5 ≤ jStar.val)
    have hex_jStar : ∃ jStar ∈ J_gate, 5 ≤ jStar.val := by
      by_contra hnone
      push Not at hnone
      have hhi_sub : (Finset.univ \ low5Set) ⊆ J_dir := by
        intro j hj
        have hj_nlow : ¬ j.val < 5 := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, low5Set, Finset.mem_filter, true_and] at hj
          exact hj
        have hmem := hunion_univ ▸ Finset.mem_univ j
        rcases Finset.mem_union.mp hmem with h1 | h23
        · exact absurd (Finset.mem_filter.mp (hJobs_sub h1)).2 hj_nlow
        · rcases Finset.mem_union.mp h23 with h2 | h3
          · exact h2
          · exact absurd (hnone j h3) (by omega)
      have hhi_card : (Finset.univ \ low5Set).card = 59 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hlow5_card]
      have := Finset.card_le_card hhi_sub
      omega
    obtain ⟨jStar, hjStar_gate, hjStar5⟩ := hex_jStar
    refine no_three_gate_single_bit_match obs hobs (64 + D) sz hc_size prog (outs jStar)
      jStar hjStar5 env (fun x _ => ?_) (fun w => hrec_all w jStar)
    by_cases hx : isObs x
    · exact Or.inl (hobs_wire x hx)
    · obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
      obtain ⟨m, hm⟩ := (Finset.mem_filter.mp (hSdir_univ d)).2
      have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
      have hm_ne : m ≠ jStar := fun h =>
        Finset.disjoint_left.mp hdisj_dir_gate hm_dir (h ▸ hjStar_gate)
      by_cases hm5 : m.val < 5
      · left
        refine ⟨m, fun w => ?_⟩
        rw [hdx w, hdir_bit hm w, hobs.low5 w ⟨m.val, hm5⟩]
      · right
        exact ⟨m, by omega, hm_ne, fun w => (hdx w).trans (hdir_bit hm w)⟩
  · -- CASE 2: M = 57, |J_obs| = 5, K = 2
    have hJobs_eq : J_obs = low5Set :=
      Finset.eq_of_subset_of_card_le hJobs_sub (by rw [hO5, hlow5_card])
    have hhi_of_nobs : ∀ j : Fin 64, j ∉ J_obs → 5 ≤ j.val := by
      intro j hj
      rw [hJobs_eq] at hj
      simp only [low5Set, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    obtain ⟨j₁, j₂, hj_ne, hJgate_eq⟩ := Finset.card_eq_two.mp hK2
    have hj₁_gate : j₁ ∈ J_gate := by rw [hJgate_eq]; simp
    have hj₂_gate : j₂ ∈ J_gate := by rw [hJgate_eq]; simp
    have hj₁_5 : 5 ≤ j₁.val := hhi_of_nobs j₁ (fun h => Finset.disjoint_left.mp hdisj_obs_gate h hj₁_gate)
    have hj₂_5 : 5 ≤ j₂.val := hhi_of_nobs j₂ (fun h => Finset.disjoint_left.mp hdisj_obs_gate h hj₂_gate)
    obtain ⟨⟨ℓ₁, hℓ₁⟩, _⟩ := (hmem_Jgate j₁).mp hj₁_gate
    obtain ⟨⟨ℓ₂, hℓ₂⟩, _⟩ := (hmem_Jgate j₂).mp hj₂_gate
    have hℓ_ne : ℓ₁ ≠ ℓ₂ := fun h => hj_ne (hout_inj (hℓ₁.trans (h ▸ hℓ₂.symm)))
    have hrec₁ : ∀ w : u64, prog.trace gf2Interp (env w) (.gate ℓ₁) = w.getLsbD j₁.val :=
      fun w => hℓ₁ ▸ hrec_all w j₁
    have hrec₂ : ∀ w : u64, prog.trace gf2Interp (env w) (.gate ℓ₂) = w.getLsbD j₂.val :=
      fun w => hℓ₂ ▸ hrec_all w j₂
    have hdir_hi : ∀ m ∈ J_dir, 5 ≤ m.val ∧ m ≠ j₁ ∧ m ≠ j₂ := by
      intro m hm
      refine ⟨hhi_of_nobs m (fun h => Finset.disjoint_left.mp hdisj_obs_dir h hm),
        fun h => Finset.disjoint_left.mp hdisj_dir_gate hm (h ▸ hj₁_gate),
        fun h => Finset.disjoint_left.mp hdisj_dir_gate hm (h ▸ hj₂_gate)⟩
    have hk_le2 : k ≤ 2 := by
      rw [hM57] at hcap
      have : 2 ^ 57 * k ≤ 2 ^ 57 * 2 := by
        calc 2 ^ 57 * k ≤ rs.prod := hcap
        _ ≤ 2 ^ 58 := hrs_le
        _ = 2 ^ 57 * 2 := by norm_num
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with hk_eq1 | hk_eq2
    · -- Subcase k = 1
      have hrs_lt : rs.prod < 2 ^ 58 := by
        by_contra hge
        have hrs58 : rs.prod = 2 ^ 58 := by omega
        obtain ⟨_, _, _, hk2'⟩ := hpow2 58 hrs58
        rw [hM57] at hk2'
        omega
      have hpg0 : J_pgate.card = 0 := by
        have := hJguess_lt_58 hrs_lt
        omega
      have hj₁_mixed : j₁ ∈ J_mixed := by
        rcases Finset.mem_union.mp hj₁_gate with hpg | hmx
        · exact absurd (Finset.card_pos.mpr ⟨j₁, hpg⟩) (by omega)
        · exact hmx
      have hex_obs₁ : ∃ x ∈ prog.wireSupport (.gate ℓ₁), isObs x := by
        simpa [hℓ₁] using (Finset.mem_filter.mp hj₁_mixed).2.2.2
      refine no_three_gate_m57_k2_obstruction obs hobs (64 + D) sz hc_size prog ℓ₁ ℓ₂ hℓ_ne
        j₁ j₂ hj₁_5 hj₂_5 hj_ne env hrec₁ hrec₂ isObs hobs_wire (Or.inl ⟨?_, Or.inl hex_obs₁⟩)
      intro x hx
      obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
      by_cases hd : d ∈ S_dir
      · left
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
        have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
        obtain ⟨hm5, hm1, hm2⟩ := hdir_hi m hm_dir
        exact ⟨m, hm5, hm1, hm2, fun w => (hdx w).trans (hdir_bit hm w)⟩
      · right
        intro r
        rw [hdx (seedTop r)]
        refine hk1 hk_eq1 (witness (seedTop r)) ?_ d hd
        exact hwit_mem_F1 (seedTop r) fun m hm => hseedTop_hi r (hdir_hi m hm).1 m.isLt
    · -- Subcase k = 2
      have hrs58 : rs.prod = 2 ^ 58 := by
        have hcap' : 2 ^ 57 * 2 ≤ rs.prod := by simpa [hM57, k, hk_eq2] using hcap
        have : 2 ^ 57 * 2 = 2 ^ 58 := by norm_num
        omega
      obtain ⟨hD58, _, _, _⟩ := hpow2 58 hrs58
      have hcomp_card : (Finset.univ \ S_dir).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hSdir_card, hM57]
        omega
      obtain ⟨d₁, hd₁_eq⟩ := Finset.card_eq_one.mp hcomp_card
      refine no_three_gate_m57_k2_obstruction obs hobs (64 + D) sz hc_size prog ℓ₁ ℓ₂ hℓ_ne
        j₁ j₂ hj₁_5 hj₂_5 hj_ne env hrec₁ hrec₂ isObs hobs_wire
        (Or.inr ⟨fun w => digitBits rs (witness w) d₁, ?_⟩)
      intro x hx
      obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
      by_cases hd : d ∈ S_dir
      · left
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
        have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
        obtain ⟨hm5, hm1, hm2⟩ := hdir_hi m hm_dir
        exact ⟨m, hm5, hm1, hm2, fun w => (hdx w).trans (hdir_bit hm w)⟩
      · right
        have hd_eq : d = d₁ := by
          have hmem : d ∈ Finset.univ \ S_dir := Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hd⟩
          rw [hd₁_eq, Finset.mem_singleton] at hmem
          exact hmem
        intro w
        rw [hdx w, hd_eq]
  · -- CASE 3: M = 57, |J_obs| = 4, K = 3
    have hsz3 : sz = 3 := by omega
    subst hsz3
    -- Build bijective j : Fin 3 → Fin 64 onto J_gate with outs (j ℓ) = .gate ℓ
    have hgate_surj : ∀ ℓ : Fin 3, ∃ m ∈ J_gate, outs m = .gate ℓ := by
      let gmap : J_gate → Fin 3 := fun m => Classical.choose ((hmem_Jgate m.1).mp m.2).1
      have hginj : Function.Injective gmap := by
        intro a b hEq
        dsimp only [gmap] at hEq
        have ha := Classical.choose_spec ((hmem_Jgate a.1).mp a.2).1
        have hb := Classical.choose_spec ((hmem_Jgate b.1).mp b.2).1
        rw [hEq] at ha
        exact Subtype.ext (hout_inj (ha.trans hb.symm))
      have hgsurj : Function.Surjective gmap :=
        Finite.injective_iff_surjective_of_equiv
          (Fintype.equivOfCardEq (by simp [Fintype.card_coe, hK3])) |>.mp hginj
      intro ℓ
      obtain ⟨⟨m, hm⟩, hEq⟩ := hgsurj ℓ
      exact ⟨m, hm, by rw [← hEq]; exact Classical.choose_spec ((hmem_Jgate m).mp hm).1⟩
    let j : Fin 3 → Fin 64 := fun ℓ => Classical.choose (hgate_surj ℓ)
    have hj_gate : ∀ ℓ : Fin 3, j ℓ ∈ J_gate := fun ℓ => (Classical.choose_spec (hgate_surj ℓ)).1
    have hj_outs : ∀ ℓ : Fin 3, outs (j ℓ) = .gate ℓ := fun ℓ => (Classical.choose_spec (hgate_surj ℓ)).2
    have hj_inj : Function.Injective j := by
      intro a b hEq
      have h := (hj_outs a).symm.trans ((congrArg outs hEq).trans (hj_outs b))
      exact Cslib.Circuits.Wire.gate.inj h
    have hrec3 : ∀ (w : u64) (ℓ : Fin 3), prog.trace gf2Interp (env w) (.gate ℓ) = w.getLsbD (j ℓ).val :=
      fun w ℓ => (hj_outs ℓ) ▸ hrec_all w (j ℓ)
    have hguess3 : ∀ ℓ : Fin 3, ∃ x ∈ prog.wireSupport (.gate ℓ), ¬ isObs x :=
      fun ℓ => (hj_outs ℓ) ▸ ((hmem_Jgate (j ℓ)).mp (hj_gate ℓ)).2
    -- Find unique bStar : Fin 5 outside J_obs
    have hsdiff_card : (low5Set \ J_obs).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJobs_sub, hlow5_card, hO4]
    obtain ⟨b64, hb64_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hb64_mem : b64 ∈ low5Set \ J_obs := by rw [hb64_eq]; simp
    have hb64_lt5 : b64.val < 5 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb64_mem).1).2
    let bStar : Fin 5 := ⟨b64.val, hb64_lt5⟩
    have hnobs_range : ∀ m : Fin 64, m ∉ J_obs → 5 ≤ m.val ∨ m.val = bStar.val := by
      intro m hm
      by_cases hlt : m.val < 5
      · right
        have hmem : m ∈ low5Set \ J_obs :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩, hm⟩
        rw [hb64_eq, Finset.mem_singleton] at hmem
        exact congrArg Fin.val hmem
      · left; omega
    have hj_range : ∀ ℓ : Fin 3, 5 ≤ (j ℓ).val ∨ (j ℓ).val = bStar.val :=
      fun ℓ => hnobs_range (j ℓ) (fun h => Finset.disjoint_left.mp hdisj_obs_gate h (hj_gate ℓ))
    have hdir_prop : ∀ m ∈ J_dir, (5 ≤ m.val ∨ m.val = bStar.val) ∧ ∀ ℓ : Fin 3, m ≠ j ℓ := by
      intro m hm
      exact ⟨hnobs_range m (fun h => Finset.disjoint_left.mp hdisj_obs_dir h hm),
        fun ℓ hEq => Finset.disjoint_left.mp hdisj_dir_gate hm (hEq ▸ hj_gate ℓ)⟩
    have hk_le2 : k ≤ 2 := by
      rw [hM57] at hcap
      have : 2 ^ 57 * k ≤ 2 ^ 57 * 2 := by
        calc 2 ^ 57 * k ≤ rs.prod := hcap
        _ ≤ 2 ^ 58 := hrs_le
        _ = 2 ^ 57 * 2 := by norm_num
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with hk_eq1 | hk_eq2
    · -- Subcase k = 1
      have hrs_lt : rs.prod < 2 ^ 58 := by
        by_contra hge
        have hrs58 : rs.prod = 2 ^ 58 := by omega
        obtain ⟨_, _, _, hk2'⟩ := hpow2 58 hrs58
        rw [hM57] at hk2'
        omega
      have hpg0 : J_pgate.card = 0 := by
        have := hJguess_lt_58 hrs_lt
        omega
      by_cases hb_gate : ∃ ℓ' : Fin 3, (j ℓ').val = bStar.val
      · -- Subcase A: bStar ∈ J_gate
        have hdir_hi5 : ∀ m ∈ J_dir, 5 ≤ m.val := by
          intro m hm
          rcases (hdir_prop m hm).1 with h5 | hb
          · exact h5
          · obtain ⟨ℓ', hℓ'⟩ := hb_gate
            exact absurd (Fin.ext (hb.trans hℓ'.symm)) ((hdir_prop m hm).2 ℓ')
        refine no_three_gate_k3_obstruction obs hobs (64 + D) prog j hj_inj env isObs
          hrec3 hobs_wire hguess3 (Or.inl ⟨bStar, hj_range, Or.inl ⟨hb_gate, ?_, ?_⟩⟩)
        · intro x hx
          obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
          by_cases hd : d ∈ S_dir
          · left
            obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
            have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
            exact ⟨m, hdir_hi5 m hm_dir, (hdir_prop m hm_dir).2, fun w => (hdx w).trans (hdir_bit hm w)⟩
          · right
            intro r
            rw [hdx (seedTop r)]
            refine hk1 hk_eq1 (witness (seedTop r)) ?_ d hd
            exact hwit_mem_F1 (seedTop r) fun m hm => hseedTop_hi r (hdir_hi5 m hm) m.isLt
        · intro ℓ
          have hmx : j ℓ ∈ J_mixed := by
            rcases Finset.mem_union.mp (hj_gate ℓ) with hpg | hmx
            · exact absurd (Finset.card_pos.mpr ⟨j ℓ, hpg⟩) (by omega)
            · exact hmx
          simpa [hj_outs ℓ] using (Finset.mem_filter.mp hmx).2.2.2
      · -- Subcase B: bStar ∉ J_gate, hence bStar ∈ J_dir
        push Not at hb_gate
        have hb64_dir : b64 ∈ J_dir := by
          have hmem := hunion_univ ▸ Finset.mem_univ b64
          rcases Finset.mem_union.mp hmem with h1 | h23
          · exact absurd h1 (Finset.mem_sdiff.mp hb64_mem).2
          · rcases Finset.mem_union.mp h23 with h2 | h3
            · exact h2
            · obtain ⟨⟨ℓ, hℓ⟩, _⟩ := (hmem_Jgate b64).mp h3
              have hEq : j ℓ = b64 := hout_inj ((hj_outs ℓ).trans hℓ.symm)
              exact absurd (congrArg Fin.val hEq) (hb_gate ℓ)
        obtain ⟨d_b, hd_b⟩ := (Finset.mem_filter.mp hb64_dir).2
        have hex_other_obs : ∃ x ∈ prog.wireSupport (.gate 0), isObs x ∧
            ∃ a : Fin 64, a.val ≠ bStar.val ∧ ∀ w : u64, env w x = (obs w).getLsbD a.val := by
          by_contra hnone
          push Not at hnone
          -- Every wire in wireSupport (.gate 0) depends ONLY on witness w!
          let env0 : Fin rs.prod → Fin (64 + D) → Bool := fun g x =>
            if hx : isObs x then digitBits rs g d_b
            else digitBits rs g ⟨x.val - 64, by omega⟩
          have hgate0_indep : ∀ w : u64,
              prog.trace gf2Interp (env0 (witness w)) (.gate 0) = w.getLsbD (j 0).val := by
            intro w
            rw [← hrec3 w 0]
            refine Cslib.Circuits.Program.trace_congr prog gf2Interp _ _ (.gate 0) fun x hx => ?_
            by_cases hox : isObs x
            · obtain ⟨a, ha⟩ := hobs_wire x hox
              have hab : a.val = bStar.val := by
                by_contra hne
                obtain ⟨w', hw'⟩ := hnone x hx hox a hne
                exact hw' (ha w')
              have ha_eq : a = b64 := Fin.ext hab
              simp only [env0, hox, ↓reduceDIte]
              rw [ha w, ha_eq, hdir_bit hd_b w]
              exact (hobs.low5 w bStar).symm
            · obtain ⟨d, hdx, hdw⟩ := hnonobs_eq x hox
              simp only [env0, hox, ↓reduceDIte]
              rw [hdw w]
              congr 1
              apply Fin.ext
              have := congrArg Fin.val hdx
              simp [Fin.natAdd] at this
              change x.val - 64 = d.val
              omega
          let J58 : Finset (Fin 64) := insert (j 0) J_dir
          have hj0_ndir : j 0 ∉ J_dir := fun h =>
            Finset.disjoint_left.mp hdisj_dir_gate h (hj_gate 0)
          have hJ58_card : J58.card = 58 := by
            rw [Finset.card_insert_of_notMem hj0_ndir, hM57]
          have hsurj58 : Function.Surjective
              (fun g : Fin rs.prod => fun m : J58 =>
                if hm : m.1 ∈ J_dir then digitBits rs g (Classical.choose (Finset.mem_filter.mp hm).2)
                else prog.trace gf2Interp (env0 g) (.gate 0)) := by
            intro α
            let w : u64 := BitVec.ofFnLE fun b : Fin 64 => if hb : b ∈ J58 then α ⟨b, hb⟩ else false
            refine ⟨witness w, funext fun ⟨m, hm⟩ => ?_⟩
            by_cases hmd : m ∈ J_dir
            · simp only [hmd, ↓reduceDIte]
              rw [hdir_bit (Classical.choose_spec (Finset.mem_filter.mp hmd).2) w]
              simp [w, m.isLt, hm]
            · simp only [hmd, ↓reduceDIte]
              have hm0 : m = j 0 := by
                rcases Finset.mem_insert.mp hm with rfl | h2
                · rfl
                · exact absurd h2 hmd
              rw [hgate0_indep w, ← hm0]
              simp [w, m.isLt, hm]
          have hpow58 := Fintype.card_le_of_surjective _ hsurj58
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin,
            hJ58_card] at hpow58
          omega
        refine no_three_gate_k3_obstruction obs hobs (64 + D) prog j hj_inj env isObs
          hrec3 hobs_wire hguess3 (Or.inl ⟨bStar, hj_range, Or.inr (Or.inl ⟨hb_gate, ?_, hex_other_obs⟩)⟩)
        intro x hx
        obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
        by_cases hd : d ∈ S_dir
        · left
          obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
          have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
          exact ⟨m, (hdir_prop m hm_dir).1, (hdir_prop m hm_dir).2, fun w => (hdx w).trans (hdir_bit hm w)⟩
        · right
          intro r hrb
          rw [hdx (seedTop r)]
          refine hk1 hk_eq1 (witness (seedTop r)) ?_ d hd
          refine hwit_mem_F1 (seedTop r) fun m hm => ?_
          rcases (hdir_prop m hm).1 with h5 | hb
          · exact hseedTop_hi r h5 m.isLt
          · rw [hb]; exact hrb
    · -- Subcase k = 2
      have hrs58 : rs.prod = 2 ^ 58 := by
        have hcap' : 2 ^ 57 * 2 ≤ rs.prod := by simpa [hM57, k, hk_eq2] using hcap
        have : 2 ^ 57 * 2 = 2 ^ 58 := by norm_num
        omega
      obtain ⟨hD58, _, _, _⟩ := hpow2 58 hrs58
      have hcomp_card : (Finset.univ \ S_dir).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hSdir_card, hM57]
        omega
      obtain ⟨d₁, hd₁_eq⟩ := Finset.card_eq_one.mp hcomp_card
      refine no_three_gate_k3_obstruction obs hobs (64 + D) prog j hj_inj env isObs
        hrec3 hobs_wire hguess3
        (Or.inl ⟨bStar, hj_range, Or.inr (Or.inr ⟨fun w => digitBits rs (witness w) d₁, ?_⟩)⟩)
      intro x hx
      obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
      by_cases hd : d ∈ S_dir
      · left
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
        have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
        exact ⟨m, (hdir_prop m hm_dir).1, (hdir_prop m hm_dir).2, fun w => (hdx w).trans (hdir_bit hm w)⟩
      · right
        have hd_eq : d = d₁ := by
          have hmem : d ∈ Finset.univ \ S_dir := Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hd⟩
          rw [hd₁_eq, Finset.mem_singleton] at hmem
          exact hmem
        intro w
        rw [hdx w, hd_eq]
  · -- CASE 4: M = 56, |J_obs| = 5, K = 3
    have hsz3 : sz = 3 := by omega
    subst hsz3
    have hJobs_eq : J_obs = low5Set :=
      Finset.eq_of_subset_of_card_le hJobs_sub (by rw [hO5, hlow5_card])
    have hhi_of_nobs : ∀ m : Fin 64, m ∉ J_obs → 5 ≤ m.val := by
      intro m hm
      rw [hJobs_eq] at hm
      simp only [low5Set, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      omega
    have hgate_surj : ∀ ℓ : Fin 3, ∃ m ∈ J_gate, outs m = .gate ℓ := by
      let gmap : J_gate → Fin 3 := fun m => Classical.choose ((hmem_Jgate m.1).mp m.2).1
      have hginj : Function.Injective gmap := by
        intro a b hEq
        dsimp only [gmap] at hEq
        have ha := Classical.choose_spec ((hmem_Jgate a.1).mp a.2).1
        have hb := Classical.choose_spec ((hmem_Jgate b.1).mp b.2).1
        rw [hEq] at ha
        exact Subtype.ext (hout_inj (ha.trans hb.symm))
      have hgsurj : Function.Surjective gmap :=
        Finite.injective_iff_surjective_of_equiv
          (Fintype.equivOfCardEq (by simp [Fintype.card_coe, hK3])) |>.mp hginj
      intro ℓ
      obtain ⟨⟨m, hm⟩, hEq⟩ := hgsurj ℓ
      exact ⟨m, hm, by rw [← hEq]; exact Classical.choose_spec ((hmem_Jgate m).mp hm).1⟩
    let j : Fin 3 → Fin 64 := fun ℓ => Classical.choose (hgate_surj ℓ)
    have hj_gate : ∀ ℓ : Fin 3, j ℓ ∈ J_gate := fun ℓ => (Classical.choose_spec (hgate_surj ℓ)).1
    have hj_outs : ∀ ℓ : Fin 3, outs (j ℓ) = .gate ℓ := fun ℓ => (Classical.choose_spec (hgate_surj ℓ)).2
    have hj_inj : Function.Injective j := by
      intro a b hEq
      exact Cslib.Circuits.Wire.gate.inj ((hj_outs a).symm.trans ((congrArg outs hEq).trans (hj_outs b)))
    have hrec3 : ∀ (w : u64) (ℓ : Fin 3), prog.trace gf2Interp (env w) (.gate ℓ) = w.getLsbD (j ℓ).val :=
      fun w ℓ => (hj_outs ℓ) ▸ hrec_all w (j ℓ)
    have hguess3 : ∀ ℓ : Fin 3, ∃ x ∈ prog.wireSupport (.gate ℓ), ¬ isObs x :=
      fun ℓ => (hj_outs ℓ) ▸ ((hmem_Jgate (j ℓ)).mp (hj_gate ℓ)).2
    have hj_hi5 : ∀ ℓ : Fin 3, 5 ≤ (j ℓ).val :=
      fun ℓ => hhi_of_nobs (j ℓ) (fun h => Finset.disjoint_left.mp hdisj_obs_gate h (hj_gate ℓ))
    have hdir_hi5 : ∀ m ∈ J_dir, 5 ≤ m.val ∧ ∀ ℓ : Fin 3, m ≠ j ℓ := by
      intro m hm
      exact ⟨hhi_of_nobs m (fun h => Finset.disjoint_left.mp hdisj_obs_dir h hm),
        fun ℓ hEq => Finset.disjoint_left.mp hdisj_dir_gate hm (hEq ▸ hj_gate ℓ)⟩
    -- Acyclicity of prog.lines for any program
    have hlines_lt_gen : ∀ {g : Nat} (p : Cslib.Circuits.Program gf2Sig (64 + D) g) (ℓ : Fin g)
        (a : Fin (gf2Sig.Arity (p.lines ℓ).op)) (ℓ' : Fin g),
        (p.lines ℓ).wires a = .gate ℓ' → ℓ'.val < ℓ.val := by
      intro g p
      induction p with
      | empty => intro ℓ; exact ℓ.elim0
      | gate q line ih =>
        intro ℓ
        refine Fin.lastCases ?_ (fun i => ?_) ℓ
        · intro a ℓ' h
          have heq : (q.gate line).lines (Fin.last _) =
              line.mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply := by simp
          revert a h
          rw [heq]
          intro a h
          dsimp only [Cslib.Circuits.Line.mapWires] at a h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply (line.wires a) = .gate ℓ' at h
          rcases hw : line.wires a with x | g'
          · rw [hw] at h; cases h
          · rw [hw] at h
            have hg' : g'.castSucc = ℓ' := Cslib.Circuits.Wire.gate.inj h
            rw [← hg']
            exact g'.isLt
        · intro a ℓ' h
          have heq : (q.gate line).lines i.castSucc =
              (q.lines i).mapWires Cslib.Circuits.Wire.Renaming.castSucc.apply := by simp
          revert a h
          rw [heq]
          intro a h
          dsimp only [Cslib.Circuits.Line.mapWires] at a h
          change Cslib.Circuits.Wire.Renaming.castSucc.apply ((q.lines i).wires a) = .gate ℓ' at h
          rcases hw : (q.lines i).wires a with x | g'
          · rw [hw] at h; cases h
          · rw [hw] at h
            have hg' : g'.castSucc = ℓ' := Cslib.Circuits.Wire.gate.inj h
            rw [← hg']
            exact ih i a g' hw
    -- Triangular locally-guess surjectivity: 2 ^ (56 + L_lg.card) ≤ rs.prod
    let L_lg : Finset (Fin 3) := Finset.univ.filter fun ℓ => ¬ isLocallyMixed prog isObs ℓ
    have htri : ∀ ℓ ∈ L_lg, ∃ (opt : Option (Fin 3)) (φ : Fin rs.prod → Bool),
        (∀ ℓ', opt = some ℓ' → ℓ'.val < ℓ.val) ∧
        ∀ w : u64, (w.getLsbD (j ℓ).val ^^ match opt with | none => false | some ℓ' => w.getLsbD (j ℓ').val) =
          φ (witness w) := by
      intro ℓ hℓ
      have hnlm : ¬ isLocallyMixed prog isObs ℓ := (Finset.mem_filter.mp hℓ).2
      have hwire_eval : ∀ (w : u64) (u : Cslib.Circuits.Wire (64 + D) 3),
          Cslib.Circuits.Wire.elim (env w) (prog.eval gf2Interp (env w)) u =
            match u with | .input x => env w x | .gate ℓ' => w.getLsbD (j ℓ').val := by
        intro w u
        cases u with
        | input x => rfl
        | gate ℓ' => exact hrec3 w ℓ'
      have hline_eval0 : ∀ w : u64,
          (prog.lines ℓ).eval gf2Interp (env w) (prog.eval gf2Interp (env w)) = w.getLsbD (j ℓ).val := by
        intro w
        rw [Cslib.Circuits.Program.lines_eval]
        exact hrec3 w ℓ
      have hline_lt : ∀ (a : Fin (gf2Sig.Arity (prog.lines ℓ).op)) (ℓ' : Fin 3),
          (prog.lines ℓ).wires a = .gate ℓ' → ℓ'.val < ℓ.val :=
        hlines_lt_gen prog ℓ
      have hline_nonobs : ∀ (a : Fin (gf2Sig.Arity (prog.lines ℓ).op)) (x : Fin (64 + D)),
          (prog.lines ℓ).wires a = .input x → ¬ isObs x := by
        intro a x hax hox
        exact hnlm ⟨a, x, hax, hox⟩
      revert hline_eval0 hline_lt hline_nonobs
      cases hline : prog.lines ℓ with
      | mk op ws =>
        intro hline_eval0 hline_lt hline_nonobs
        cases op with
        | const b =>
          exfalso
          have h0 := hline_eval0 (0#64)
          have h1 := hline_eval0 (BitVec.allOnes 64)
          simp only [Cslib.Circuits.Line.eval, gf2Interp, BitVec.getLsbD_zero,
            BitVec.getLsbD_allOnes, (j ℓ).isLt, decide_true] at h0 h1
          exact Bool.false_ne_true (h0.symm.trans h1)
        | and =>
          have heq_and : ∀ w : u64,
              (Cslib.Circuits.Wire.elim (env w) (prog.eval gf2Interp (env w)) (ws 0) &&
               Cslib.Circuits.Wire.elim (env w) (prog.eval gf2Interp (env w)) (ws 1)) =
                w.getLsbD (j ℓ).val := fun w => hline_eval0 w
          rcases hw0 : ws 0 with x0 | ℓ0
          · rcases hw1 : ws 1 with x1 | ℓ1
            · obtain ⟨d0, _, hd0⟩ := hnonobs_eq x0 (hline_nonobs 0 x0 hw0)
              obtain ⟨d1, _, hd1⟩ := hnonobs_eq x1 (hline_nonobs 1 x1 hw1)
              refine ⟨none, fun g => digitBits rs g d0 && digitBits rs g d1,
                (fun _ h => by cases h), fun w => ?_⟩
              have h := heq_and w
              rw [hw0, hw1, hwire_eval, hwire_eval] at h
              dsimp only at h
              rw [hd0 w, hd1 w] at h
              simpa using h.symm
            · exfalso
              have hlt : ℓ1.val < ℓ.val := hline_lt 1 ℓ1 hw1
              have hne : j ℓ1 ≠ j ℓ := fun h => by have := hj_inj h; omega
              have h := heq_and (BitVec.twoPow 64 (j ℓ).val)
              rw [hwire_eval, hwire_eval, hw1] at h
              simp [(j ℓ).isLt] at h
              exact hne (Fin.ext h.2)
          · exfalso
            have hlt : ℓ0.val < ℓ.val := hline_lt 0 ℓ0 hw0
            have hne : j ℓ0 ≠ j ℓ := fun h => by have := hj_inj h; omega
            have h := heq_and (BitVec.twoPow 64 (j ℓ).val)
            rw [hw0, hwire_eval] at h
            simp [(j ℓ).isLt] at h
            exact hne (Fin.ext h.1)
        | xor =>
          have heq_xor : ∀ w : u64,
              (Cslib.Circuits.Wire.elim (env w) (prog.eval gf2Interp (env w)) (ws 0) ^^
               Cslib.Circuits.Wire.elim (env w) (prog.eval gf2Interp (env w)) (ws 1)) =
                w.getLsbD (j ℓ).val := fun w => hline_eval0 w
          rcases hw0 : ws 0 with x0 | ℓ0
          · rcases hw1 : ws 1 with x1 | ℓ1
            · obtain ⟨d0, _, hd0⟩ := hnonobs_eq x0 (hline_nonobs 0 x0 hw0)
              obtain ⟨d1, _, hd1⟩ := hnonobs_eq x1 (hline_nonobs 1 x1 hw1)
              refine ⟨none, fun g => digitBits rs g d0 ^^ digitBits rs g d1,
                (fun _ h => by cases h), fun w => ?_⟩
              have h := heq_xor w
              rw [hw0, hw1, hwire_eval, hwire_eval] at h
              dsimp only at h
              rw [hd0 w, hd1 w] at h
              simpa using h.symm
            · obtain ⟨d0, _, hd0⟩ := hnonobs_eq x0 (hline_nonobs 0 x0 hw0)
              have hlt : ℓ1.val < ℓ.val := hline_lt 1 ℓ1 hw1
              refine ⟨some ℓ1, fun g => digitBits rs g d0,
                (fun _ h => by cases h; exact hlt), fun w => ?_⟩
              have h := heq_xor w
              rw [hw0, hw1, hwire_eval, hwire_eval] at h
              dsimp only at h
              rw [hd0 w] at h
              dsimp only
              rw [← h]
              cases digitBits rs (witness w) d0 <;> cases w.getLsbD (j ℓ1).val <;> rfl
          · rcases hw1 : ws 1 with x1 | ℓ1
            · obtain ⟨d1, _, hd1⟩ := hnonobs_eq x1 (hline_nonobs 1 x1 hw1)
              have hlt : ℓ0.val < ℓ.val := hline_lt 0 ℓ0 hw0
              refine ⟨some ℓ0, fun g => digitBits rs g d1,
                (fun _ h => by cases h; exact hlt), fun w => ?_⟩
              have h := heq_xor w
              rw [hw0, hw1, hwire_eval, hwire_eval] at h
              dsimp only at h
              rw [hd1 w] at h
              dsimp only
              rw [← h]
              cases w.getLsbD (j ℓ0).val <;> cases digitBits rs (witness w) d1 <;> rfl
            · exfalso
              have hlt0 : ℓ0.val < ℓ.val := hline_lt 0 ℓ0 hw0
              have hlt1 : ℓ1.val < ℓ.val := hline_lt 1 ℓ1 hw1
              have hne0 : j ℓ0 ≠ j ℓ := fun h => by have := hj_inj h; omega
              have hne1 : j ℓ1 ≠ j ℓ := fun h => by have := hj_inj h; omega
              have h := heq_xor (BitVec.twoPow 64 (j ℓ).val)
              rw [hw0, hw1, hwire_eval, hwire_eval] at h
              dsimp only at h
              simp [(j ℓ).isLt] at h
              exact h ⟨fun h0 => absurd (Fin.ext h0) hne0, fun h1 => absurd (Fin.ext h1) hne1⟩
    -- Extract triangular functions and prove 2 ^ (56 + L_lg.card) ≤ rs.prod
    let optOf : (ℓ : Fin 3) → ℓ ∈ L_lg → Option (Fin 3) := fun ℓ hℓ => Classical.choose (htri ℓ hℓ)
    let φOf : (ℓ : Fin 3) → ℓ ∈ L_lg → Fin rs.prod → Bool :=
      fun ℓ hℓ => Classical.choose (Classical.choose_spec (htri ℓ hℓ))
    have hopt_lt : ∀ (ℓ : Fin 3) (hℓ : ℓ ∈ L_lg) (ℓ' : Fin 3),
        optOf ℓ hℓ = some ℓ' → ℓ'.val < ℓ.val :=
      fun ℓ hℓ => (Classical.choose_spec (Classical.choose_spec (htri ℓ hℓ))).1
    have hφ_eq : ∀ (ℓ : Fin 3) (hℓ : ℓ ∈ L_lg) (w : u64),
        (w.getLsbD (j ℓ).val ^^ match optOf ℓ hℓ with | none => false | some ℓ' => w.getLsbD (j ℓ').val) =
          φOf ℓ hℓ (witness w) :=
      fun ℓ hℓ => (Classical.choose_spec (Classical.choose_spec (htri ℓ hℓ))).2
    have htri_surj : Function.Surjective
        (fun g : Fin rs.prod =>
          (fun m : J_dir => digitBits rs g (Classical.choose (Finset.mem_filter.mp m.2).2),
           fun ℓ : L_lg => φOf ℓ.1 ℓ.2 g)) := by
      rintro ⟨α, β⟩
      let v0 : Bool := if h0 : (0 : Fin 3) ∈ L_lg then β ⟨0, h0⟩ else false
      let v1 : Bool :=
        if h1 : (1 : Fin 3) ∈ L_lg then
          β ⟨1, h1⟩ ^^ match optOf 1 h1 with | none => false | some _ => v0
        else false
      let v2 : Bool :=
        if h2 : (2 : Fin 3) ∈ L_lg then
          β ⟨2, h2⟩ ^^ match optOf 2 h2 with
            | none => false
            | some ℓ' => if ℓ' = 0 then v0 else v1
        else false
      let w : u64 := BitVec.ofFnLE fun b : Fin 64 =>
        if hb : b ∈ J_dir then α ⟨b, hb⟩
        else if b = j 0 then v0
        else if b = j 1 then v1
        else if b = j 2 then v2
        else false
      have hw_dir : ∀ (m : Fin 64) (hm : m ∈ J_dir), w.getLsbD m.val = α ⟨m, hm⟩ := by
        intro m hm
        simp [w, m.isLt, hm]
      have hw_j0 : w.getLsbD (j 0).val = v0 := by
        have hnd : j 0 ∉ J_dir := fun h => Finset.disjoint_left.mp hdisj_dir_gate h (hj_gate 0)
        simp [w, (j 0).isLt, hnd]
      have hw_j1 : w.getLsbD (j 1).val = v1 := by
        have hnd : j 1 ∉ J_dir := fun h => Finset.disjoint_left.mp hdisj_dir_gate h (hj_gate 1)
        have h10 : j 1 ≠ j 0 := fun h => by have := hj_inj h; omega
        simp [w, (j 1).isLt, hnd, h10]
      have hw_j2 : w.getLsbD (j 2).val = v2 := by
        have hnd : j 2 ∉ J_dir := fun h => Finset.disjoint_left.mp hdisj_dir_gate h (hj_gate 2)
        have h20 : j 2 ≠ j 0 := fun h => by have := hj_inj h; omega
        have h21 : j 2 ≠ j 1 := fun h => by have := hj_inj h; omega
        simp [w, (j 2).isLt, hnd, h20, h21]
      refine ⟨witness w, Prod.ext ?_ ?_⟩
      · funext ⟨m, hm⟩
        dsimp only
        rw [hdir_bit (Classical.choose_spec (Finset.mem_filter.mp hm).2) w, hw_dir m hm]
      · funext ⟨ℓ, hℓ⟩
        dsimp only
        rw [← hφ_eq ℓ hℓ w]
        have hℓ_cases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by fin_cases ℓ <;> simp
        rcases hℓ_cases with rfl | rfl | rfl
        · have hopt0 : optOf 0 hℓ = none := by
            cases h : optOf 0 hℓ with
            | none => rfl
            | some ℓ' => have := hopt_lt 0 hℓ ℓ' h; omega
          rw [hw_j0, hopt0]
          simp [v0, hℓ]
        · rw [hw_j1]
          cases h : optOf 1 hℓ with
          | none => simp [v1, hℓ, h]
          | some ℓ' =>
            have hlt := hopt_lt 1 hℓ ℓ' h
            have hℓ'0 : ℓ' = 0 := Fin.ext (by omega)
            subst hℓ'0
            simp only [v1, hℓ, ↓reduceDIte, h, hw_j0]
            cases β ⟨1, hℓ⟩ <;> cases v0 <;> rfl
        · rw [hw_j2]
          cases h : optOf 2 hℓ with
          | none => simp [v2, hℓ, h]
          | some ℓ' =>
            have hlt := hopt_lt 2 hℓ ℓ' h
            have hcases : ℓ' = 0 ∨ ℓ' = 1 := by
              have hval : ℓ'.val = 0 ∨ ℓ'.val = 1 := by omega
              rcases hval with h0 | h1
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext h1)
            rcases hcases with rfl | rfl
            · simp only [v2, hℓ, ↓reduceDIte, h, ↓reduceIte, hw_j0]
              cases β ⟨2, hℓ⟩ <;> cases v0 <;> rfl
            · simp only [v2, hℓ, ↓reduceDIte, h, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hw_j1]
              cases β ⟨2, hℓ⟩ <;> cases v1 <;> rfl
    have hpow_tri : 2 ^ (56 + L_lg.card) ≤ rs.prod := by
      have hc := Fintype.card_le_of_surjective _ htri_surj
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Fintype.card_fin, hM56] at hc
      rwa [← Nat.pow_add] at hc
    have hLlg_le2 : L_lg.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ L_lg.card := by omega
      have : 2 ^ 59 ≤ 2 ^ 58 :=
        (Nat.pow_le_pow_right (by omega) (by omega : 59 ≤ 56 + L_lg.card)).trans
          (hpow_tri.trans hrs_le)
      omega
    have hlm_ge1 : ∃ ℓ₁ : Fin 3, isLocallyMixed prog isObs ℓ₁ := by
      have hcard_lm : (Finset.univ \ L_lg).card ≥ 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨ℓ₁, hℓ₁⟩ := Finset.card_pos.mp hcard_lm
      have hnot : ℓ₁ ∉ L_lg := (Finset.mem_sdiff.mp hℓ₁).2
      simp only [L_lg, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact ⟨ℓ₁, hnot⟩
    have hlm_ge2 : rs.prod < 2 ^ 58 →
        ∃ ℓ₁ ℓ₂ : Fin 3, ℓ₁ ≠ ℓ₂ ∧ isLocallyMixed prog isObs ℓ₁ ∧ isLocallyMixed prog isObs ℓ₂ := by
      intro hrs_lt
      have hLlg_le1 : L_lg.card ≤ 1 := by
        by_contra hgt
        have : 2 ^ 58 ≤ rs.prod :=
          (Nat.pow_le_pow_right (by omega) (by omega : 58 ≤ 56 + L_lg.card)).trans hpow_tri
        omega
      have hcard_lm : 2 ≤ (Finset.univ \ L_lg).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ L_lg).card)
      have h1 : isLocallyMixed prog isObs ℓ₁ := by
        have hn := (Finset.mem_sdiff.mp hℓ₁).2
        simpa [L_lg] using hn
      have h2 : isLocallyMixed prog isObs ℓ₂ := by
        have hn := (Finset.mem_sdiff.mp hℓ₂).2
        simpa [L_lg] using hn
      exact ⟨ℓ₁, ℓ₂, hne, h1, h2⟩
    have hk_le4 : k ≤ 4 := by
      rw [hM56] at hcap
      have : 2 ^ 56 * k ≤ 2 ^ 56 * 4 := by
        calc 2 ^ 56 * k ≤ rs.prod := hcap
        _ ≤ 2 ^ 58 := hrs_le
        _ = 2 ^ 56 * 4 := by norm_num
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have htop_F1 : ∀ r : Fin 32, witness (seedTop r) ∈ F₁ :=
      fun r => hwit_mem_F1 (seedTop r) fun m hm => hseedTop_hi r (hdir_hi5 m hm).1 m.isLt
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with hk_eq1 | hk_eq2 | hk_eq3 | hk_eq4
    · -- k = 1
      have hrs_lt : rs.prod < 2 ^ 58 := by
        by_contra hge
        obtain ⟨_, _, _, hk4'⟩ := hpow2 58 (by omega)
        rw [hM56] at hk4'; omega
      refine no_three_gate_k3_obstruction obs hobs (64 + D) prog j hj_inj env isObs
        hrec3 hobs_wire hguess3
        (Or.inr ⟨hj_hi5, Or.inl ⟨hlm_ge2 hrs_lt, fun _ => false, fun _ => false,
          fun _ h => by simp at h, ?_⟩⟩)
      intro x hx
      obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
      by_cases hd : d ∈ S_dir
      · left
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
        have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
        exact ⟨m, (hdir_hi5 m hm_dir).1, (hdir_hi5 m hm_dir).2, fun w => (hdx w).trans (hdir_bit hm w)⟩
      · right; right; right
        intro r
        rw [hdx (seedTop r)]
        exact hk1 hk_eq1 (witness (seedTop r)) (htop_F1 r) d hd
    · -- k = 2
      have hrs_lt : rs.prod < 2 ^ 58 := by
        by_contra hge
        obtain ⟨_, _, _, hk4'⟩ := hpow2 58 (by omega)
        rw [hM56] at hk4'; omega
      obtain ⟨d₁, _, hd₁_rest⟩ := hk2 hk_eq2
      refine no_three_gate_k3_obstruction obs hobs (64 + D) prog j hj_inj env isObs
        hrec3 hobs_wire hguess3
        (Or.inr ⟨hj_hi5, Or.inl ⟨hlm_ge2 hrs_lt,
          fun w => digitBits rs (witness w) d₁, fun _ => false,
          fun _ h => by simp at h, ?_⟩⟩)
      intro x hx
      obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
      by_cases hd : d ∈ S_dir
      · left
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
        have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
        exact ⟨m, (hdir_hi5 m hm_dir).1, (hdir_hi5 m hm_dir).2, fun w => (hdx w).trans (hdir_bit hm w)⟩
      · by_cases hd1 : d = d₁
        · right; left; intro w; rw [hdx w, hd1]
        · right; right; right
          intro r; rw [hdx (seedTop r)]
          exact hd₁_rest (witness (seedTop r)) (htop_F1 r) d hd hd1
    · -- k = 3
      have hrs_lt : rs.prod < 2 ^ 58 := by
        by_contra hge
        obtain ⟨_, _, _, hk4'⟩ := hpow2 58 (by omega)
        rw [hM56] at hk4'; omega
      obtain ⟨d₁, d₂, _, _, _, hd12_rest⟩ := hk3 hk_eq3
      refine no_three_gate_k3_obstruction obs hobs (64 + D) prog j hj_inj env isObs
        hrec3 hobs_wire hguess3
        (Or.inr ⟨hj_hi5, Or.inl ⟨hlm_ge2 hrs_lt,
          fun w => digitBits rs (witness w) d₁, fun w => digitBits rs (witness w) d₂,
          fun r => (hd12_rest (witness (seedTop r)) (htop_F1 r)).2, ?_⟩⟩)
      intro x hx
      obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
      by_cases hd : d ∈ S_dir
      · left
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
        have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
        exact ⟨m, (hdir_hi5 m hm_dir).1, (hdir_hi5 m hm_dir).2, fun w => (hdx w).trans (hdir_bit hm w)⟩
      · by_cases hd1 : d = d₁
        · right; left; intro w; rw [hdx w, hd1]
        · by_cases hd2 : d = d₂
          · right; right; left; intro w; rw [hdx w, hd2]
          · right; right; right
            intro r; rw [hdx (seedTop r)]
            exact (hd12_rest (witness (seedTop r)) (htop_F1 r)).1 d hd hd1 hd2
    · -- k = 4
      have hrs58 : rs.prod = 2 ^ 58 := by
        have hcap' : 2 ^ 56 * 4 ≤ rs.prod := by simpa [hM56, k, hk_eq4] using hcap
        have : 2 ^ 56 * 4 = 2 ^ 58 := by norm_num
        omega
      obtain ⟨hD58, _, _, _⟩ := hpow2 58 hrs58
      have hcomp_card : (Finset.univ \ S_dir).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hSdir_card, hM56]
        omega
      obtain ⟨d₁, d₂, _, hd12_eq⟩ := Finset.card_eq_two.mp hcomp_card
      refine no_three_gate_k3_obstruction obs hobs (64 + D) prog j hj_inj env isObs
        hrec3 hobs_wire hguess3
        (Or.inr ⟨hj_hi5, Or.inr ⟨hlm_ge1,
          fun w => digitBits rs (witness w) d₁, fun w => digitBits rs (witness w) d₂, ?_⟩⟩)
      intro x hx
      obtain ⟨d, _, hdx⟩ := hnonobs_eq x hx
      by_cases hd : d ∈ S_dir
      · left
        obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hd).2
        have hm_dir : m ∈ J_dir := Finset.mem_filter.mpr ⟨Finset.mem_univ m, d, hm⟩
        exact ⟨m, (hdir_hi5 m hm_dir).1, (hdir_hi5 m hm_dir).2, fun w => (hdx w).trans (hdir_bit hm w)⟩
      · have hmem : d ∈ ({d₁, d₂} : Finset (Fin D)) := by
          rw [← hd12_eq]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hd⟩
        rcases Finset.mem_insert.mp hmem with rfl | hmem2
        · right; left; intro w; exact hdx w
        · rw [Finset.mem_singleton] at hmem2
          right; right; intro w; rw [hdx w, hmem2]
-- [END_PROOF]
