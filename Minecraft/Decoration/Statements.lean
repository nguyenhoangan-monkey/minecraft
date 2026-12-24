module

public import Minecraft.Decoration.Definition
import Minecraft.Decoration.FiberParityObstruction
import Minecraft.Decoration.High59Lift
import Minecraft.Decoration.Naive
public import Minecraft.Decoration.OddOddBits
public import Minecraft.Decoration.Reduction10

/- black box proof -/
public theorem decoration_seed_2adic_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 2 ((2 : ℝ) ^ (59 : ℕ)) := by
  intro chunkX chunkZ
  exact ⟨fun N decode => ConcreteUFast u64 2 N 64 decode, rfl, 2 ^ 59, by positivity,
    by norm_num, decorationInversion chunkX chunkZ, decorationCandidate_concreteUFast chunkX chunkZ⟩

public theorem decoration_seed_minus_1_proof :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ chunkX chunkZ : u64,
        DecorationSeedTheorem chunkX chunkZ 317 ((2 : ℝ) ^ ((59 : ℝ) - ε)) := by
  obtain ⟨ε, hε, hN⟩ :=
    exists_eps_of_lt_rpow (x := ((2 ^ 59 - 1 : ℕ) : ℝ)) (t := 59) (by norm_num) (by norm_num)
  refine ⟨ε, hε, fun chunkX chunkZ => ?_⟩
  exact ⟨fun N d => ConcreteUFast u64 317 N 64 d, rfl, 2 ^ 59 - 1, by norm_num, hN.le,
    decorationAlmostInversion chunkX chunkZ,
    decorationAlmostInversion_concreteUFast chunkX chunkZ⟩

/- why white box proof is so fucking hard -/
public theorem decoration_seed_of_high59_unranker_proof (chunkX chunkZ : u64) {budget maxGates : Nat}
    (hfit : budget + (if ((16 : u64) * chunkX + (16 : u64) * chunkZ).getLsbD 4 then 2 else 0) ≤
      maxGates)
    (hunrank : High59Unranker chunkX chunkZ budget) :
    DecorationSeedTheorem chunkX chunkZ maxGates ((2 : ℝ) ^ (58 : ℕ)) := by
  exact decoration_seed_of_high59_unranker chunkX chunkZ hfit hunrank

public theorem decoration_seed_even_even_proof :
    ∀ chunkX chunkZ : u64,
      2 ∣ chunkX.toNat → 2 ∣ chunkZ.toNat →
        DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) :=
  fun chunkX chunkZ => decoration_seed_even_even chunkX chunkZ

public theorem decorationSeed_1_0_norm_proof (w : u64) :
    decorationSeed w 1 0 = (16 : u64) * ((mixedParityNormMultipliers w).1) ^^^ w := by
  exact decorationSeed_1_0_norm w

public theorem high59_eq_obs_xor_multAHi59_proof (w : u64) :
    w.extractLsb' 5 59 =
      (decorationSeed w 1 0).extractLsb' 5 59 ^^^ multAHi59 w := by
  exact high59_eq_obs_xor_multAHi59 w

public theorem high59Unranker_of_multAHi59_proof (budget : Nat)
    (rs : List Nat) (cA : LUTCircuit (64 + digitWidth rs) 59)
    (hpos : 0 < rs.prod) (hN : rs.prod ≤ 2 ^ 58)
    (hcost : cA.program.cost affineLUTCost + 59 ≤ budget)
    (hcA : ∀ world : u64, ∃ g : Fin rs.prod,
      BitVec.ofFnLE (cA.eval affineLUTInterp
        (inputWires rs (decorationSeed world 1 0) g)) = multAHi59 world) :
    High59Unranker 1 0 budget := by
  exact high59Unranker_of_multAHi59 budget rs cA hpos hN hcost hcA

public theorem multAHi59_of_high59Unranker_proof (budget : Nat) :
    High59Unranker 1 0 budget →
    ∃ (rs : List Nat) (cA : LUTCircuit (64 + digitWidth rs) 59),
      0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
      cA.program.cost affineLUTCost ≤ budget + 59 ∧
      ∀ world : u64, ∃ g : Fin rs.prod,
        BitVec.ofFnLE (cA.eval affineLUTInterp
          (inputWires rs (decorationSeed world 1 0) g)) = multAHi59 world := by
  exact multAHi59_of_high59Unranker budget

public theorem eq_of_D_eq_of_high59_eq_proof {w₁ w₂ : u64}
    (hD : decorationSeed w₁ 1 0 = decorationSeed w₂ 1 0)
    (hhigh : w₁.extractLsb' 5 59 = w₂.extractLsb' 5 59) :
    w₁ = w₂ := by
  exact eq_of_D_eq_of_high59_eq hD hhigh

public theorem high59Unranker_iff_mem_attainableImage_proof (chunkX chunkZ : u64) (budget : Nat) :
    High59Unranker chunkX chunkZ budget ↔
      ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
        0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧
        cHigh.program.cost affineLUTCost ≤ budget ∧
        ∀ world : u64,
          world.extractLsb' 5 59 ∈ attainableImage rs cHigh (decorationSeed world chunkX chunkZ) := by
  exact high59Unranker_iff_mem_attainableImage chunkX chunkZ budget

public theorem exists_colliding_pair_diff_parity_proof (m : BitVec 59) (hm : m ≠ 0) :
    ∃ w₁ w₂ : u64,
      decorationSeed w₁ 1 0 = decorationSeed w₂ 1 0 ∧
      w₁ ≠ w₂ ∧
      gf2InnerProduct m (w₁.extractLsb' 5 59) ≠ gf2InnerProduct m (w₂.extractLsb' 5 59) := by
  exact exists_colliding_pair_diff_parity m hm

public theorem no_function_of_D_computes_parity_proof (m : BitVec 59) (hm : m ≠ 0) :
    ¬ ∃ f : u64 → Bool, ∀ w : u64, f (decorationSeed w 1 0) =
      gf2InnerProduct m (w.extractLsb' 5 59) := by
  exact no_function_of_D_computes_parity m hm

public theorem no_lutCircuit64_computes_parity_proof (m : BitVec 59) (hm : m ≠ 0) :
    ¬ ∃ c : LUTCircuit 64 1, ∀ w : u64,
        c.eval affineLUTInterp (fun i => (decorationSeed w 1 0).getLsbD i) 0 =
          gf2InnerProduct m (w.extractLsb' 5 59) := by
  exact no_lutCircuit64_computes_parity m hm

public theorem no_unit_guess_unranker_proof :
    ¬ ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
      rs.prod ≤ 1 ∧
      ∀ world : u64, ∃ g : Fin rs.prod,
        BitVec.ofFnLE (cHigh.eval affineLUTInterp
          (inputWires rs (decorationSeed world 1 0) g)) = world.extractLsb' 5 59 := by
  exact no_unit_guess_unranker

public theorem high59Unranker_output_parity_must_vary_proof (budget : Nat)
    (h : High59Unranker 1 0 budget) (m : BitVec 59) (hm : m ≠ 0) :
    ∃ (rs : List Nat) (cHigh : LUTCircuit (64 + digitWidth rs) 59),
      0 < rs.prod ∧ rs.prod ≤ 2 ^ 58 ∧ cHigh.program.cost affineLUTCost ≤ budget ∧
      (∃ o : u64, ∃ g₁ g₂ : Fin rs.prod,
        gf2InnerProduct m (BitVec.ofFnLE (cHigh.eval affineLUTInterp (inputWires rs o g₁))) ≠
        gf2InnerProduct m (BitVec.ofFnLE (cHigh.eval affineLUTInterp (inputWires rs o g₂)))) ∧
      ¬ (∃ b : u64 → Bool, ∀ o : u64, ∀ g : Fin rs.prod,
          gf2InnerProduct m (BitVec.ofFnLE (cHigh.eval affineLUTInterp (inputWires rs o g))) = b o) := by
  exact high59Unranker_output_parity_must_vary budget h m hm

public theorem unranker_function_parity_must_vary_proof (N : Nat) (F : u64 → Fin N → BitVec 59)
    (hF : ∀ world : u64, ∃ g : Fin N,
      F (decorationSeed world 1 0) g = world.extractLsb' 5 59)
    (m : BitVec 59) (hm : m ≠ 0) :
    ∃ o : u64, ∃ g₁ g₂ : Fin N,
      gf2InnerProduct m (F o g₁) ≠ gf2InnerProduct m (F o g₂) := by
  exact unranker_function_parity_must_vary N F hF m hm

public theorem odd_odd_low5_proof (world chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    (decorationSeed world chunkX chunkZ).setWidth 5 = world.setWidth 5 := by
  exact odd_odd_low5 world chunkX chunkZ hx hz

public theorem odd_odd_bit5_proof (world chunkX chunkZ : u64)
    (hx : chunkX.getLsbD 0 = true) (hz : chunkZ.getLsbD 0 = true) :
    world.getLsbD 5 =
      ((decorationSeed world chunkX chunkZ).getLsbD 5 ^^
        !(chunkX.getLsbD 1 ^^ chunkZ.getLsbD 1) ^^
        oddOddRngBit1Parity world) := by
  exact odd_odd_bit5 world chunkX chunkZ hx hz

/- holy grail -/
public theorem decoration_seed_odd_chunk_proof :
    ∀ chunkX chunkZ : u64,
      DecorationSeedTheorem chunkX chunkZ 4096 ((2 : ℝ) ^ (58 : ℕ)) := by
  sorry
