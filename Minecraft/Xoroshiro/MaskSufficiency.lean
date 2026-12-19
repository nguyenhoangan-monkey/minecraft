module

public import Minecraft.Xoroshiro.LinearCarry
public import Minecraft.Xoroshiro.Definition
import all Minecraft.Xoroshiro.LinearCarry
import all Minecraft.Xoroshiro.SlackConservation
import all Minecraft.Xoroshiro.CarryCircuit
import Mathlib.Tactic.Lemma

-- If a 39-bit linear-carry solution exists at all,
-- then a 39-bit `BitVec 768` mask exists too.
-- In every bit in the two-round trace is represented as a list of bits
-- telling you which basis bits are XORed together to produce that wire.
-- For xoroshiroSystem, there are 768 trace rows over 384 basis columns:
-- the 128 seed bits plus four 64-bit carry registers.
--
-- We want to see why this mask of 768 is sufficient for us to cover all
-- possible non-pruning, global solutions to the problem.

public theorem circuit_check_gives_haveToGuess
    (circ : Circuit) (h : circ.check xoroshiroSystem = true) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ circ.guesses.length) :=
  haveToGuessXTimes_of_checkedCircuit xoroshiroModel circ h

lemma xoroshiroSystem_wf : SystemWellFormed xoroshiroSystem := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_⟩
  · simp only [xoroshiroSystem, regIndices, List.mem_append, List.mem_range'] at hr ⊢; omega
  · simp only [xoroshiroSystem, regIndices, List.mem_append, List.mem_range'_1] at hr ⊢; omega
  · simp only [xoroshiroSystem, List.mem_append, or_assoc]
    rintro rel (h | h | h | h) <;>
      (simp only [carryChain, List.mem_cons, List.mem_map, List.mem_range] at h
       rcases h with rfl | ⟨k, hk, rfl⟩ <;> simp [carryWiresInRange]; omega)

lemma solvesNamedIndices_of_obs_equiv (sys : ArxGf2System) {gs₁ gs₂ : List Nat}
    (hlt : ∀ r ∈ gs₁, r < sys.nRows)
    (heq : ∀ r, (r ∈ sys.obs ∨ r ∈ gs₁) ↔ (r ∈ sys.obs ∨ r ∈ gs₂))
    (hsol : SolvesNamedIndices sys gs₂) :
    SolvesNamedIndices sys gs₁ := by
  obtain ⟨_, rels, W, htrace, htarg⟩ := hsol
  have hset : (↑(sys.obs.toFinset.image (seedCarryVector sys)) : Set (TraceVec sys)) ∪
        ↑(gs₁.toFinset.image (seedCarryVector sys)) =
      ↑(sys.obs.toFinset.image (seedCarryVector sys)) ∪
        ↑(gs₂.toFinset.image (seedCarryVector sys)) := by
    simp only [← Finset.coe_union, ← Finset.image_union]
    refine congrArg (fun s : Finset Nat => (↑(s.image (seedCarryVector sys)) : Set (TraceVec sys))) ?_
    ext r; simpa using heq r
  exact ⟨hlt, rels, W, by rwa [hset], htarg⟩

def maskBitPos (r : Nat) : Nat := (11 - r / 64) * 64 + r % 64

def listToMask : List Nat → Mask
  | [] => 0#768
  | r :: rs => BitVec.twoPow 768 (maskBitPos r) ||| listToMask rs

lemma getLsbD_listToMask (rs : List Nat) (j : Nat) :
    (listToMask rs).getLsbD j = true ↔ ∃ r ∈ rs, maskBitPos r = j := by
  induction rs with
  | nil => simp [listToMask]
  | cons r rest ih =>
    have hr : maskBitPos r < 768 := by unfold maskBitPos; omega
    simp [listToMask, ih, BitVec.getLsbD_twoPow, hr]

lemma mem_maskGuessIndices_listToMask {gs : List Nat}
    (hgs : ∀ r ∈ gs, r < 768) (r : Nat) :
    r ∈ guessesFromMask (listToMask gs) ↔ r ∈ gs ∧ r / 64 ≠ 7 ∧ r / 64 ≠ 11 := by
  simp only [guessesFromMask, List.mem_filter, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, ne_eq, getLsbD_listToMask]
  constructor
  · rintro ⟨hr, ⟨h7, h11⟩, x, hx, hEq⟩
    have hxr : x = r := by have := hgs x hx; unfold maskBitPos at hEq; omega
    exact ⟨hxr ▸ hx, h7, h11⟩
  · rintro ⟨hr, h7, h11⟩
    exact ⟨hgs r hr, ⟨h7, h11⟩, r, hr, rfl⟩

lemma solvesLCS_to_mask (k : Nat) (G : Finset (TraceVec xoroshiroSystem))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    ∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask m) ∧
      (guessesFromMask m).length ≤ k := by
  obtain ⟨gs, hlen, hnamed⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem xoroshiroSystem_wf G hsol
  have hmem := mem_maskGuessIndices_listToMask hnamed.1
  refine ⟨listToMask gs, solvesNamedIndices_of_obs_equiv xoroshiroSystem
    (fun r hr => hnamed.1 r ((hmem r).mp hr).1)
    (fun r => by
      rw [hmem r]
      refine ⟨Or.imp_right And.left, ?_⟩
      rintro (h | hr)
      · exact Or.inl h
      · by_cases hobs : r / 64 = 7 ∨ r / 64 = 11
        · left; simp only [xoroshiroSystem, regIndices, List.mem_append, List.mem_range'_1]; omega
        · exact Or.inr ⟨hr, fun h => hobs (Or.inl h), fun h => hobs (Or.inr h)⟩)
    hnamed, ?_⟩
  have hcard_eq : (guessesFromMask (listToMask gs)).length =
      (guessesFromMask (listToMask gs)).toFinset.card :=
    (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
  have hle : (guessesFromMask (listToMask gs)).toFinset.card ≤ gs.toFinset.card :=
    Finset.card_le_card fun r hr => List.mem_toFinset.mpr ((hmem r).mp (List.mem_toFinset.mp hr)).1
  have := List.toFinset_card_le gs; omega

lemma iff_and_iff_of_cycle {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) (h3 : R → P) :
    (P ↔ Q) ∧ (Q ↔ R) :=
  ⟨⟨h1, h3 ∘ h2⟩, ⟨h2, h1 ∘ h3⟩⟩

lemma solvesLCS_of_checkedCircuit (sys : ArxGf2System) {k : Nat}
    (circ : Circuit) (hcheck : circ.check sys = true) (hlen : circ.guesses.length ≤ k) :
    ∃ G : Finset (TraceVec sys), G.card ≤ k ∧ SolvesLCS sys G :=
  let ⟨_, hsol⟩ := linearCarry_of_checkedCircuit sys circ hcheck
  ⟨circ.guesses.toFinset.image (seedCarryVector sys),
    Finset.card_image_le.trans ((List.toFinset_card_le _).trans hlen), hsol⟩

lemma padNamedGuesses_xoroshiro {gs : List Nat} {k : Nat} (hlen : gs.length ≤ k)
    (hnamed : SolvesNamedIndices xoroshiroSystem gs) :
    ∃ gs' : List Nat, gs'.length = k ∧ SolvesNamedIndices xoroshiroSystem gs' := by
  have h448 : 448 ∈ xoroshiroSystem.obs := by simp [xoroshiroSystem, regIndices, List.mem_range']
  refine ⟨gs ++ List.replicate (k - gs.length) 448, by simp [Nat.add_sub_of_le hlen],
    solvesNamedIndices_of_obs_equiv xoroshiroSystem
      (fun r hr => by
        rcases List.mem_append.mp hr with hr | hr
        · exact hnamed.1 r hr
        · rw [(List.mem_replicate.mp hr).2]; decide)
      (fun r => by simp only [List.mem_append, List.mem_replicate]; grind) hnamed⟩

public theorem xoroshiroMaskSufficiency (k : Nat) :
    ((∃ G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)),
      G.card ≤ k ∧ SolvesLCS xoroshiroSystem G) ↔
    (∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask m) ∧
      (guessesFromMask m).length ≤ k)) ∧
    ((∃ m : Mask,
      SolvesNamedIndices xoroshiroSystem (guessesFromMask m) ∧
      (guessesFromMask m).length ≤ k) ↔
    (∃ circ : Circuit,
      circ.check xoroshiroSystem = true ∧ circ.guesses.length ≤ k)) := by
  refine iff_and_iff_of_cycle (fun ⟨G, hcard, hsol⟩ => solvesLCS_to_mask k G hcard hsol) ?_ ?_
  · rintro ⟨m, hsol, hlen⟩
    obtain ⟨circ, hgs, hcheck⟩ :=
      checkedCircuit_of_linearCarry xoroshiroSystem xoroshiroSystem_wf _ hsol
    exact ⟨circ, hcheck, hgs ▸ hlen⟩
  · rintro ⟨circ, hcheck, hlen⟩
    exact solvesLCS_of_checkedCircuit xoroshiroSystem circ hcheck hlen

public theorem haveToGuessXTimes_of_solvesLCS
    (k : Nat) (G : Finset (Fin xoroshiroSystem.nCols → (ZMod 2)))
    (hcard : G.card ≤ k) (hsol : SolvesLCS xoroshiroSystem G) :
    HaveToGuessXTimes From2NextLongs (AstXoro) (2 ^ k) := by
  obtain ⟨gs, hlen, hnamed⟩ :=
    named_mask_optimal_of_linear_guess xoroshiroSystem xoroshiroSystem_wf G hsol
  obtain ⟨gs', hlen', hsol'⟩ := padNamedGuesses_xoroshiro (hlen.trans hcard) hnamed
  obtain ⟨circ, hgs, hcheck⟩ :=
    checkedCircuit_of_linearCarry xoroshiroSystem xoroshiroSystem_wf gs' hsol'
  simpa [hgs, hlen'] using circuit_check_gives_haveToGuess circ hcheck
